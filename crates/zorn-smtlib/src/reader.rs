//! Cutting a stream into commands.
//!
//! A tool can send a command and wait for the answer before it sends the next
//! one. So a command has to be handed on as soon as its last parenthesis is here.

use std::io::{self, BufRead};

use crate::command::Error;
use crate::lexer::Lexer;

/// Reads one command after the other.
pub struct Reader<R> {
    input: R,
    buffer: String,
    /// The part of the buffer before this byte was handed out.
    start: usize,
    /// The line of that byte, from 1.
    line: usize,
    /// The column of that byte, from 1.
    column: usize,
}

/// One command, and where it starts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Chunk {
    /// The text of the command. Blanks and comments before it are included.
    pub text: String,
    /// The line of the first character, from 1.
    pub line: usize,
    /// The column of the first character, from 1.
    pub column: usize,
}

impl Chunk {
    /// What is wrong with the command as a whole.
    pub fn error(&self, message: String) -> Error {
        let mut lexer = Lexer::new(&self.text);
        let at = lexer.open().map_or(0, |()| lexer.at);
        let (line, column) = self.position(at);
        Error { line, column, message }
    }

    /// The line and the column of a byte of the text.
    pub(crate) fn position(&self, at: usize) -> (usize, usize) {
        advance((self.line, self.column), &self.text[..at])
    }
}

/// Where a text ends that starts at `from`.
fn advance((line, column): (usize, usize), text: &str) -> (usize, usize) {
    match text.rfind('\n') {
        Some(last) => {
            let lines = text.bytes().filter(|&byte| byte == b'\n').count();
            (line + lines, text[last + 1..].chars().count() + 1)
        }
        None => (line, column + text.chars().count()),
    }
}

/// Where the scan is, between two pieces of input.
#[derive(Clone, Copy, PartialEq)]
enum Inside {
    Nothing,
    Comment,
    Symbol,
    String,
}

impl<R: BufRead> Reader<R> {
    /// Read commands from here.
    pub fn new(input: R) -> Reader<R> {
        Reader { input, buffer: String::new(), start: 0, line: 1, column: 1 }
    }

    /// The next command, or nothing at the end. If the text ends inside a command,
    /// the rest comes out as it is.
    pub fn next_chunk(&mut self) -> io::Result<Option<Chunk>> {
        let (mut at, mut depth, mut inside) = (self.start, 0_usize, Inside::Nothing);
        loop {
            while let Some(&byte) = self.buffer.as_bytes().get(at) {
                at += 1;
                inside = match (inside, byte) {
                    (Inside::Nothing, b';') => Inside::Comment,
                    (Inside::Nothing, b'|') => Inside::Symbol,
                    (Inside::Nothing, b'"') => Inside::String,
                    (Inside::Nothing, b'(') => {
                        depth += 1;
                        Inside::Nothing
                    }
                    (Inside::Nothing, b')') if depth <= 1 => return Ok(Some(self.cut(at))),
                    (Inside::Nothing, b')') => {
                        depth -= 1;
                        Inside::Nothing
                    }
                    (Inside::Comment, b'\n') | (Inside::Symbol, b'|') | (Inside::String, b'"') => {
                        Inside::Nothing
                    }
                    (inside, _) => inside,
                };
            }
            // Only here, so that a long line with many commands is moved once.
            self.buffer.drain(..self.start);
            at -= std::mem::take(&mut self.start);
            if self.read_line()? == 0 {
                let is_blank = self.buffer.lines().all(|line| {
                    let line = line.trim_start();
                    line.is_empty() || line.starts_with(';')
                });
                let rest = self.cut(self.buffer.len());
                return Ok((!is_blank).then_some(rest));
            }
        }
    }

    /// Read one more line. Returns the number of its bytes.
    fn read_line(&mut self) -> io::Result<usize> {
        let mut line = Vec::new();
        let len = self.input.read_until(b'\n', &mut line)?;
        for part in line.utf8_chunks() {
            self.buffer.push_str(part.valid());
            // Old files have comments and names in other encodings. Each byte becomes a
            // character that is free for private use, so different names stay different.
            let private = |&byte: &u8| char::from_u32(0xF700 + u32::from(byte));
            self.buffer.extend(part.invalid().iter().filter_map(private));
        }
        Ok(len)
    }

    fn cut(&mut self, end: usize) -> Chunk {
        let text = self.buffer[self.start..end].to_string();
        self.start = end;
        let chunk = Chunk { text, line: self.line, column: self.column };
        (self.line, self.column) = chunk.position(chunk.text.len());
        chunk
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn commands_come_one_by_one_with_their_place() {
        let text = "; first (\n(a (b)) (c \")\" |)|)\n  (d)\n; end\n";
        let mut reader = Reader::new(text.as_bytes());
        let mut chunks = Vec::new();
        while let Some(chunk) = reader.next_chunk().unwrap() {
            chunks.push((chunk.text, chunk.line, chunk.column));
        }
        let expected = [
            ("; first (\n(a (b))".to_string(), 1, 1),
            (" (c \")\" |)|)".to_string(), 2, 8),
            ("\n  (d)".to_string(), 2, 20),
        ];
        assert_eq!(chunks, expected);
    }

    #[test]
    fn an_error_points_at_the_parenthesis() {
        let mut reader = Reader::new("(a)\n; comment\n  (b)".as_bytes());
        reader.next_chunk().unwrap();
        let error = reader.next_chunk().unwrap().unwrap().error("wrong".into());
        assert_eq!(error.to_string(), "3:3: wrong");
    }

    #[test]
    fn bytes_that_are_not_utf_8_stay_different() {
        let mut reader = Reader::new(&b"(a |\xe9| |\xe8| \xc3\xa9)"[..]);
        let text = reader.next_chunk().unwrap().unwrap().text;
        assert_eq!(text, "(a |\u{f7e9}| |\u{f7e8}| \u{e9})");
    }

    #[test]
    fn an_unfinished_command_comes_out_at_the_end() {
        let mut reader = Reader::new("(a (b)\n".as_bytes());
        assert_eq!(reader.next_chunk().unwrap().unwrap().text, "(a (b)\n");
        assert_eq!(reader.next_chunk().unwrap(), None);
    }
}
