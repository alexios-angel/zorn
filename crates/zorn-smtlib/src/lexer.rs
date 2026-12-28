//! Splitting text into tokens.

use logos::Logos;

/// The smallest parts of SMT-LIB.
///
/// The longest pattern that fits counts, and among equally long ones that with the highest
/// priority. Those with a priority below 3 only fit where nothing better does.
#[derive(Logos, Clone, Copy, PartialEq, Eq, Debug)]
#[logos(error(Wrong, unexpected))]
#[logos(skip r"[ \t\r\n]+")]
#[logos(skip(r";[^\n]*", allow_greedy = true))]
#[logos(subpattern letter = r"[0-9a-zA-Z~!@$%\^&*_\-+=<>.?/\x{80}-\x{10FFFF}]")]
pub(crate) enum Token<'t> {
    #[token("(")]
    Open,
    #[token(")")]
    Close,
    /// A symbol, without the bars if it had them.
    #[regex(r"(?&letter)+", priority = 1)]
    #[regex(r"\|[^|]*\|", |tokens| inside(tokens, 1, 1))]
    #[regex(r"\|[^|]*", |tokens| wrong(tokens, "this symbol has no end"))]
    Symbol(&'t str),
    /// `:name`, without the colon.
    #[regex(r":(?&letter)*", |tokens| inside(tokens, 1, 0))]
    Keyword(&'t str),
    #[regex(r"[0-9]+", priority = 3)]
    Numeral(&'t str),
    #[regex(r"[0-9]+\.[0-9]*", priority = 3)]
    #[regex(r"[0-9](?&letter)*", not_a_number, priority = 2)]
    Decimal(&'t str),
    /// The digits after `#x`.
    #[regex(r"#x[0-9a-fA-F]+", |tokens| inside(tokens, 2, 0), priority = 3)]
    #[regex(r"#(?&letter)*", not_digits, priority = 2)]
    Hex(&'t str),
    /// The digits after `#b`.
    #[regex(r"#b[01]+", |tokens| inside(tokens, 2, 0), priority = 3)]
    Binary(&'t str),
    /// The text between the quotation marks. Two of them stand for one.
    #[regex(r#""([^"]|"")*""#, |tokens| inside(tokens, 1, 1))]
    #[regex(r#""([^"]|"")*"#, |tokens| wrong(tokens, "this string has no end"))]
    String(&'t str),
}

/// What is wrong, and where: at which byte of the text.
#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub(crate) struct Wrong {
    pub(crate) at: usize,
    pub(crate) message: String,
}

pub(crate) type Result<T> = std::result::Result<T, Wrong>;

type Tokens<'t> = logos::Lexer<'t, Token<'t>>;

/// The text of a token without this many bytes at the start and at the end.
fn inside<'t>(tokens: &Tokens<'t>, start: usize, end: usize) -> &'t str {
    let text = tokens.slice();
    &text[start..text.len() - end]
}

/// Refuse a token.
fn wrong<'t>(tokens: &Tokens<'t>, message: impl Into<String>) -> Result<&'t str> {
    Err(Wrong { at: tokens.span().start, message: message.into() })
}

fn not_a_number<'t>(tokens: &mut Tokens<'t>) -> Result<&'t str> {
    wrong(tokens, format!("{} is not a number", tokens.slice()))
}

fn not_digits<'t>(tokens: &mut Tokens<'t>) -> Result<&'t str> {
    wrong(tokens, format!("{} is neither hexadecimal nor binary", tokens.slice()))
}

fn unexpected<'t>(tokens: &mut Tokens<'t>) -> Wrong {
    let found = tokens.slice().chars().next().unwrap_or_default();
    Wrong { at: tokens.span().start, message: format!("unexpected character {found:?}") }
}

/// Reads tokens from a text.
#[derive(Clone)]
pub(crate) struct Lexer<'t> {
    tokens: Tokens<'t>,
    /// Where the last token started.
    pub(crate) at: usize,
}

impl<'t> Lexer<'t> {
    pub(crate) fn new(text: &'t str) -> Lexer<'t> {
        Lexer { tokens: Token::lexer(text), at: 0 }
    }

    /// An error at the last token.
    pub(crate) fn wrong<T>(&self, message: impl Into<String>) -> Result<T> {
        Err(Wrong { at: self.at, message: message.into() })
    }

    /// The text from a byte to the end of the last token.
    pub(crate) fn text_from(&self, start: usize) -> &'t str {
        &self.tokens.source()[start..self.tokens.span().end]
    }

    /// The next token, or nothing at the end of the text.
    pub(crate) fn next(&mut self) -> Result<Option<Token<'t>>> {
        let token = self.tokens.next().transpose();
        self.at = self.tokens.span().start;
        token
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
            Lexer::new("(é|b c|\r\n:key 12 1.50 #xAf #b01 \"say \"\"hi\"\"\"); comment");
        let mut tokens = Vec::new();
        while let Some(token) = lexer.next().unwrap() {
            tokens.push(token);
        }
        use Token::*;
        let text = String("say \"\"hi\"\"");
        let expected = [
            Open,
            Symbol("é"),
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
