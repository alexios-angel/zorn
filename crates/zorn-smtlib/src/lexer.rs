//! Splitting text into tokens.

/// The smallest parts of SMT-LIB.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Token<'t> {
    Open,
    Close,
    /// A symbol, without the bars if it had them.
    Symbol(&'t str),
    /// `:name`, without the colon.
    Keyword(&'t str),
    Numeral(&'t str),
    Decimal(&'t str),
    /// The digits after `#x`.
    Hex(&'t str),
    /// The digits after `#b`.
    Binary(&'t str),
    /// The text between the quotation marks. Two of them stand for one.
    String(&'t str),
}

/// What is wrong, and where: at which byte of the text.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Wrong {
    pub(crate) at: usize,
    pub(crate) message: String,
}

pub(crate) type Result<T> = std::result::Result<T, Wrong>;

/// Reads tokens from a text.
#[derive(Clone)]
pub(crate) struct Lexer<'t> {
    text: &'t str,
    /// Where the next token is looked for.
    next: usize,
    /// Where the last token started.
    pub(crate) at: usize,
}

fn is_symbol_char(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || b"~!@$%^&*_-+=<>.?/".contains(&byte) || byte >= 0x80
}

impl<'t> Lexer<'t> {
    pub(crate) fn new(text: &'t str) -> Lexer<'t> {
        Lexer { text, next: 0, at: 0 }
    }

    /// An error at the last token.
    pub(crate) fn wrong<T>(&self, message: impl Into<String>) -> Result<T> {
        Err(Wrong { at: self.at, message: message.into() })
    }

    /// The text from a byte to the end of the last token.
    pub(crate) fn text_from(&self, start: usize) -> &'t str {
        &self.text[start..self.next]
    }

    fn skip_blanks(&mut self) {
        let bytes = self.text.as_bytes();
        while let Some(&byte) = bytes.get(self.next) {
            match byte {
                b' ' | b'\t' | b'\r' | b'\n' => self.next += 1,
                b';' => {
                    let rest = &bytes[self.next..];
                    let end = rest.iter().position(|&byte| byte == b'\n');
                    self.next = end.map_or(bytes.len(), |end| self.next + end);
                }
                _ => return,
            }
        }
    }

    /// The bytes from the current place for which `belongs` holds.
    fn take(&mut self, belongs: impl Fn(u8) -> bool) -> &'t str {
        let rest = &self.text[self.next..];
        let len = rest.bytes().position(|byte| !belongs(byte)).unwrap_or(rest.len());
        self.next += len;
        &rest[..len]
    }

    /// The text up to the next `end`, which is skipped.
    fn take_until(&mut self, end: char, what: &str) -> Result<&'t str> {
        let rest = &self.text[self.next..];
        let Some(len) = rest.find(end) else { return self.wrong(format!("{what} has no end")) };
        self.next += len + 1;
        Ok(&rest[..len])
    }

    /// The next token, or nothing at the end of the text.
    pub(crate) fn next(&mut self) -> Result<Option<Token<'t>>> {
        self.skip_blanks();
        self.at = self.next;
        let Some(&first) = self.text.as_bytes().get(self.next) else { return Ok(None) };
        let token = match first {
            b'(' | b')' => {
                self.next += 1;
                if first == b'(' { Token::Open } else { Token::Close }
            }
            b'|' => {
                self.next += 1;
                Token::Symbol(self.take_until('|', "this symbol")?)
            }
            b'"' => self.string()?,
            b':' => {
                self.next += 1;
                Token::Keyword(self.take(is_symbol_char))
            }
            b'#' => self.digits_after_hash()?,
            b'0'..=b'9' => self.number()?,
            byte if is_symbol_char(byte) => Token::Symbol(self.take(is_symbol_char)),
            _ => {
                let found = self.text[self.next..].chars().next().expect("there is a byte");
                return self.wrong(format!("unexpected character {found:?}"));
            }
        };
        Ok(Some(token))
    }

    fn string(&mut self) -> Result<Token<'t>> {
        let start = self.next + 1;
        self.next = start;
        loop {
            self.take_until('"', "this string")?;
            if self.text.as_bytes().get(self.next) != Some(&b'"') {
                return Ok(Token::String(&self.text[start..self.next - 1]));
            }
            self.next += 1;
        }
    }

    fn digits_after_hash(&mut self) -> Result<Token<'t>> {
        self.next += 1;
        let word = self.take(is_symbol_char);
        let all = |is_digit: fn(u8) -> bool| word.len() > 1 && word.bytes().skip(1).all(is_digit);
        match word.bytes().next() {
            Some(b'x') if all(|byte| byte.is_ascii_hexdigit()) => Ok(Token::Hex(&word[1..])),
            Some(b'b') if all(|byte| matches!(byte, b'0' | b'1')) => Ok(Token::Binary(&word[1..])),
            _ => self.wrong(format!("#{word} is neither hexadecimal nor binary")),
        }
    }

    fn number(&mut self) -> Result<Token<'t>> {
        let start = self.next;
        self.take(|byte| byte.is_ascii_digit());
        let is_decimal = self.text[self.next..].starts_with('.');
        if is_decimal {
            self.next += 1;
            self.take(|byte| byte.is_ascii_digit());
        }
        if !self.take(is_symbol_char).is_empty() {
            return self.wrong(format!("{} is not a number", &self.text[start..self.next]));
        }
        let number = &self.text[start..self.next];
        Ok(if is_decimal { Token::Decimal(number) } else { Token::Numeral(number) })
    }

    /// The next token. The text must not end here.
    pub(crate) fn expect(&mut self) -> Result<Token<'t>> {
        match self.next()? {
            Some(token) => Ok(token),
            None => self.wrong("the text ends too early"),
        }
    }

    pub(crate) fn open(&mut self) -> Result<()> {
        match self.expect()? {
            Token::Open => Ok(()),
            _ => self.wrong("expected an opening parenthesis"),
        }
    }

    pub(crate) fn close(&mut self) -> Result<()> {
        match self.expect()? {
            Token::Close => Ok(()),
            _ => self.wrong("expected a closing parenthesis"),
        }
    }

    pub(crate) fn symbol(&mut self) -> Result<&'t str> {
        match self.expect()? {
            Token::Symbol(name) => Ok(name),
            _ => self.wrong("expected a symbol"),
        }
    }

    /// A number that fits into 32 bits.
    pub(crate) fn number_u32(&mut self) -> Result<u32> {
        match self.expect()? {
            Token::Numeral(digits) => match digits.parse() {
                Ok(number) => Ok(number),
                Err(_) => self.wrong(format!("{digits} is too large here")),
            },
            _ => self.wrong("expected a number"),
        }
    }

    /// Whether the next token is this one. If so, it is skipped.
    pub(crate) fn skip_if(&mut self, token: Token<'_>) -> Result<bool> {
        let before = self.clone();
        let found = self.next()? == Some(token);
        if !found {
            *self = before;
        }
        Ok(found)
    }

    /// Skip one complete expression, and return its text.
    pub(crate) fn skip_expression(&mut self) -> Result<&'t str> {
        let mut depth = 0;
        let mut start = None;
        loop {
            let token = self.expect()?;
            let start = *start.get_or_insert(self.at);
            match token {
                Token::Open => depth += 1,
                Token::Close if depth == 0 => return self.wrong("expected an expression"),
                Token::Close => depth -= 1,
                _ => {}
            }
            if depth == 0 {
                return Ok(self.text_from(start));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_kinds_of_tokens() {
        let mut lexer =
            Lexer::new("(a |b c| ; comment\n :key 12 1.50 #xAf #b01 \"say \"\"hi\"\"\")");
        let mut tokens = Vec::new();
        while let Some(token) = lexer.next().unwrap() {
            tokens.push(token);
        }
        use Token::*;
        let text = String("say \"\"hi\"\"");
        let expected = [
            Open,
            Symbol("a"),
            Symbol("b c"),
            Keyword("key"),
            Numeral("12"),
            Decimal("1.50"),
            Hex("Af"),
            Binary("01"),
            text,
            Close,
        ];
        assert_eq!(tokens, expected);
    }

    #[test]
    fn errors_say_what_and_where() {
        let error = |text| {
            let mut lexer = Lexer::new(text);
            loop {
                match lexer.next() {
                    Ok(Some(_)) => {}
                    Ok(None) => panic!("no error in {text}"),
                    Err(wrong) => return (wrong.at, wrong.message),
                }
            }
        };
        assert_eq!(error("(a |b"), (3, "this symbol has no end".into()));
        assert_eq!(error("#xg"), (0, "#xg is neither hexadecimal nor binary".into()));
        assert_eq!(error("a 12ab"), (2, "12ab is not a number".into()));
        assert_eq!(error("a ["), (2, "unexpected character '['".into()));
    }

    #[test]
    fn expressions_are_skipped_whole() {
        let mut lexer = Lexer::new(" (a (b) \")\") c");
        assert_eq!(lexer.skip_expression().unwrap(), "(a (b) \")\")");
        assert_eq!(lexer.skip_expression().unwrap(), "c");
    }
}
