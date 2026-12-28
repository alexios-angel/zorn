//! Cutting a stream into commands.
//!
//! A tool can send a command and wait for the answer before it sends the next
//! one. So a command has to be handed on as soon as its last parenthesis is here.

use std::io::{self, BufRead};

use logos::Logos;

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

/// What tells where a list ends. Every text consists of such pieces.
#[derive(Logos, Clone, Copy, PartialEq, Eq, Debug)]
enum Piece {
    #[token("(")]
    Open,
    #[token(")")]
    Close,
    #[regex(r"[ \t\r\n]+")]
    #[regex(r";[^\n]*", allow_greedy = true)]
    Blank,
    /// Parentheses don't count between quotation marks and between bars.
    #[regex(r#"[^ \t\r\n();|"]+"#)]
    #[regex(r#""[^"]*""#)]
    #[regex(r"\|[^|]*\|")]
    Word,
    /// A string or a symbol that has no end in this text.
    #[regex(r#""[^"]*"#)]
    #[regex(r"\|[^|]*")]
    Unfinished,
}

/// The words and the lists that a text consists of, without looking into the lists. Comments
/// are left out. If the last list has no end, it is the rest of the text.
pub fn items(text: &str) -> impl Iterator<Item = &str> {
    let mut pieces = Piece::lexer(text);
    std::iter::from_fn(move || next_item(&mut pieces))
}

fn next_item<'t>(pieces: &mut logos::Lexer<'t, Piece>) -> Option<&'t str> {
    let mut piece = pieces.find(|piece| *piece != Ok(Piece::Blank));
    let start = pieces.span().start;
    let (mut depth, mut end) = (0, start);
    while let Some(Ok(kind)) = piece {
        match kind {
            Piece::Blank if depth == 0 => break,
            Piece::Open => depth += 1,
            Piece::Close => depth -= 1,
            _ => {}
        }
        end = pieces.span().end;
        if kind == Piece::Close && depth == 0 {
            break;
        }
        piece = pieces.next();
    }
    (start < end).then(|| &pieces.source()[start..end])
}

impl<R: BufRead> Reader<R> {
    /// Read commands from here.
    pub fn new(input: R) -> Reader<R> {
        Reader { input, buffer: String::new(), start: 0, line: 1, column: 1 }
    }

    /// The next command, or nothing at the end. If the text ends inside a command,
    /// the rest comes out as it is.
    pub fn next_chunk(&mut self) -> io::Result<Option<Chunk>> {
        let (mut at, mut depth) = (self.start, 0);
        loop {
            if let Some(end) = self.find_end(&mut at, &mut depth) {
                return Ok(Some(self.cut(end)));
            }
            // Only here, so that a long line with many commands is moved once.
            self.buffer.drain(..self.start);
            at -= std::mem::take(&mut self.start);
            if !self.read_on(at)? {
                let is_blank = items(&self.buffer).next().is_none();
                let rest = self.cut(self.buffer.len());
                return Ok((!is_blank).then_some(rest));
            }
        }
    }

    /// Look for the end of the command, from this byte on and inside of so many lists. If it
    /// isn't there yet, both say where to go on.
    fn find_end(&self, at: &mut usize, depth: &mut usize) -> Option<usize> {
        let mut pieces = Piece::lexer(&self.buffer[*at..]);
        while let Some(Ok(piece)) = pieces.next() {
            match piece {
                Piece::Open => *depth += 1,
                Piece::Close if *depth <= 1 => return Some(*at + pieces.span().end),
                Piece::Close => *depth -= 1,
                Piece::Unfinished => break,
                Piece::Blank | Piece::Word => {}
            }
        }
        // That is the start of what is unfinished, or the end of the text.
        *at += pieces.span().start;
        None
    }

    /// Read one more line, or enough of them to end the string or the symbol that starts at
    /// this byte. Returns whether there was enough to read.
    fn read_on(&mut self, at: usize) -> io::Result<bool> {
        let sign = self.buffer[at..].chars().next();
        loop {
            let known = self.buffer.len();
            if self.read_line()? == 0 {
                return Ok(false);
            }
            if sign.is_none_or(|sign| self.buffer[known..].contains(sign)) {
                return Ok(true);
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
        let text = "; first (\n(a (b)) (c\r\")\" |)|)\n  (d)\n; end\n";
        let mut reader = Reader::new(text.as_bytes());
        let mut chunks = Vec::new();
        while let Some(chunk) = reader.next_chunk().unwrap() {
            chunks.push((chunk.text, chunk.line, chunk.column));
        }
        let expected = [
            ("; first (\n(a (b))".to_string(), 1, 1),
            (" (c\r\")\" |)|)".to_string(), 2, 8),
            ("\n  (d)".to_string(), 2, 20),
        ];
        assert_eq!(chunks, expected);
    }

    #[test]
    fn texts_over_several_lines_stay_whole() {
        let command = "(set-info :source |\n)\n| \"b |\n)\n \"\"\n)\" ; c)\n)";
        let mut reader = Reader::new(command.as_bytes());
        assert_eq!(reader.next_chunk().unwrap().unwrap().text, command);
        assert_eq!(reader.next_chunk().unwrap(), None);
    }

    /// It would take half an hour to start again with each line.
    #[test]
    fn a_long_symbol_is_read_once() {
        let command = format!("(a |{}|)", "one line\n".repeat(1_000_000));
        let mut reader = Reader::new(command.as_bytes());
        assert_eq!(reader.next_chunk().unwrap().unwrap().text, command);
    }

    #[test]
    fn a_text_is_split_into_words_and_lists() {
        let split = |text| items(text).collect::<Vec<_>>();
        let text = "; (\n sat\r\n(a (b) \")\" |)| ;)\n) x:\"(y z\" (c)(d)\n";
        let expected = ["sat", "(a (b) \")\" |)| ;)\n)", "x:\"(y z\"", "(c)", "(d)"];
        assert_eq!(split(text), expected);
        assert_eq!(split("a (b \"c) d"), ["a", "(b \"c) d"]);
        assert_eq!(split(" ;"), [""; 0]);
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
