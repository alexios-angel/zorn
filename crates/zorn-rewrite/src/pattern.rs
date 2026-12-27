//! Reading the text of a rule.
//!
//! The texts come from the table and are checked by the tests, so a mistake in one
//! stops the program with a message.

use zorn_term::Op;

use crate::rules::RuleText;

/// How many different letters a rule may use, of each kind.
pub(crate) const MAX_LETTERS: usize = 6;

/// A rule of the table, ready for use. Letters are numbered in the order in which
/// they appear.
pub(crate) struct Rule {
    pub(crate) name: &'static str,
    pub(crate) pattern: Pattern,
    pub(crate) result: Pattern,
    pub(crate) conditions: Vec<Condition>,
}

/// What a term must look like, or how to build one.
#[derive(Debug)]
pub(crate) enum Pattern {
    /// Any term.
    Any(usize),
    /// Any bit-vector value.
    Value(usize),
    /// 0, 1 or -1, with the width that fits.
    Number(i32),
    /// The same with a given width.
    Bits(i32, Number),
    Apply {
        op: Op,
        params: Vec<Number>,
        args: Vec<Pattern>,
    },
}

/// A number that is computed, such as the place of a bit.
#[derive(Debug)]
pub(crate) enum Number {
    Known(i64),
    Letter(usize),
    Add(Box<(Number, Number)>),
    Subtract(Box<(Number, Number)>),
    Remainder(Box<(Number, Number)>),
    /// Something about the term of this letter.
    Of(Property, usize),
}

/// What can be asked about a term. All but the first are about values.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Property {
    Width,
    Value,
    Log2,
    Runs,
    Zeros,
    Ones,
    LowZeros,
}

#[derive(Debug)]
pub(crate) enum Condition {
    Less(Number, Number),
    AtMost(Number, Number),
    Equal(Number, Number),
    /// The terms of these two letters can't be equal.
    Differ(usize, usize),
    /// The term of the first letter was made before the other one.
    Before(usize, usize),
}

/// A piece of text: one word, or a list in parentheses.
enum Piece<'t> {
    Word(&'t str),
    List(Vec<Piece<'t>>),
}

impl<'t> Piece<'t> {
    fn read(words: &mut impl Iterator<Item = &'t str>) -> Option<Piece<'t>> {
        match words.next()? {
            "(" => {
                let mut list = Vec::new();
                while let Some(piece) = Piece::read(words) {
                    list.push(piece);
                }
                Some(Piece::List(list))
            }
            ")" => None,
            word => Some(Piece::Word(word)),
        }
    }

    fn from_text(text: &'t str) -> Piece<'t> {
        let mut words = text
            .split_inclusive(['(', ')', ' ', '\n'])
            .flat_map(|part| {
                let end = part.len() - usize::from(part.ends_with(['(', ')', ' ', '\n']));
                [&part[..end], part[end..].trim()]
            })
            .filter(|word| !word.is_empty());
        Piece::read(&mut words).expect("a rule needs a text")
    }
}

/// The letters of one rule.
#[derive(Default)]
struct Letters {
    terms: Vec<char>,
    numbers: Vec<char>,
}

fn place(letters: &mut Vec<char>, letter: char) -> usize {
    letters.iter().position(|&other| other == letter).unwrap_or_else(|| {
        letters.push(letter);
        assert!(letters.len() <= MAX_LETTERS, "a rule has too many letters");
        letters.len() - 1
    })
}

impl Letters {
    fn pattern(&mut self, piece: &Piece<'_>) -> Pattern {
        let list = match piece {
            Piece::Word("true") => return Pattern::apply(Op::True),
            Piece::Word("false") => return Pattern::apply(Op::False),
            Piece::Word(word) => return self.word(word),
            Piece::List(list) => list,
        };
        let Piece::Word(name) = &list[0] else { panic!("expected an operator") };
        if *name == "bits" {
            let Piece::Word(number) = &list[1] else { panic!("expected 0, 1 or -1") };
            return Pattern::Bits(number.parse().expect("a number"), self.number(&list[2]));
        }
        let op = Op::from_name(name).unwrap_or_else(|| panic!("unknown operator {name}"));
        let (params, args) = list[1..].split_at(op.num_params());
        let params = params.iter().map(|param| self.number(param)).collect();
        let args = args.iter().map(|arg| self.pattern(arg)).collect();
        Pattern::Apply { op, params, args }
    }

    fn word(&mut self, word: &str) -> Pattern {
        let mut chars = word.chars();
        match (chars.next().expect("not empty"), chars.next()) {
            ('#', Some(letter)) => Pattern::Value(place(&mut self.terms, letter)),
            (letter @ ('a'..='h' | 's'..='z'), None) => {
                Pattern::Any(place(&mut self.terms, letter))
            }
            _ => Pattern::Number(word.parse().unwrap_or_else(|_| panic!("unknown word {word}"))),
        }
    }

    fn number(&mut self, piece: &Piece<'_>) -> Number {
        let list = match piece {
            Piece::Word(word) => {
                return match word.parse() {
                    Ok(number) => Number::Known(number),
                    Err(_) => {
                        let letter = word.chars().next().expect("not empty");
                        assert!(word.len() == 1 && ('i'..='n').contains(&letter), "{word}");
                        Number::Letter(place(&mut self.numbers, letter))
                    }
                };
            }
            Piece::List(list) => list,
        };
        let Piece::Word(name) = &list[0] else { panic!("expected a function") };
        let mut pair = || Box::new((self.number(&list[1]), self.number(&list[2])));
        let property = match *name {
            "+" => return Number::Add(pair()),
            "-" => return Number::Subtract(pair()),
            "mod" => return Number::Remainder(pair()),
            "width" => Property::Width,
            "value" => Property::Value,
            "log2" => Property::Log2,
            "runs" => Property::Runs,
            "zeros" => Property::Zeros,
            "ones" => Property::Ones,
            "low-zeros" => Property::LowZeros,
            other => panic!("unknown function {other}"),
        };
        Number::Of(property, self.letter(&list[1]))
    }

    fn letter(&mut self, piece: &Piece<'_>) -> usize {
        match self.pattern(piece) {
            Pattern::Any(letter) | Pattern::Value(letter) => letter,
            other => panic!("expected a letter, not {other:?}"),
        }
    }

    fn conditions(&mut self, piece: &Piece<'_>, conditions: &mut Vec<Condition>) {
        let Piece::List(list) = piece else { panic!("expected a condition") };
        let Piece::Word(name) = &list[0] else { panic!("expected a condition") };
        conditions.push(match *name {
            "and" => {
                list[1..].iter().for_each(|piece| self.conditions(piece, conditions));
                return;
            }
            "<" => Condition::Less(self.number(&list[1]), self.number(&list[2])),
            "<=" => Condition::AtMost(self.number(&list[1]), self.number(&list[2])),
            "=" => Condition::Equal(self.number(&list[1]), self.number(&list[2])),
            "differ" => Condition::Differ(self.letter(&list[1]), self.letter(&list[2])),
            "before" => Condition::Before(self.letter(&list[1]), self.letter(&list[2])),
            other => panic!("unknown condition {other}"),
        });
    }
}

/// Read a formula about the letters in a list, which are numbered in this order.
pub(crate) fn claim(names: &str, text: &str) -> Pattern {
    let mut letters = Letters::default();
    let Piece::List(names) = Piece::from_text(names) else { panic!("expected a list") };
    names.iter().for_each(|name| _ = letters.letter(name));
    letters.pattern(&Piece::from_text(text))
}

impl Pattern {
    fn apply(op: Op) -> Pattern {
        Pattern::Apply { op, params: Vec::new(), args: Vec::new() }
    }
}

impl Rule {
    pub(crate) fn new(&(name, pattern, result, condition): &'static RuleText) -> Rule {
        let mut letters = Letters::default();
        let pattern = letters.pattern(&Piece::from_text(pattern));
        let known = (letters.terms.len(), letters.numbers.len());
        let result = letters.pattern(&Piece::from_text(result));
        let mut conditions = Vec::new();
        if !condition.is_empty() {
            letters.conditions(&Piece::from_text(condition), &mut conditions);
        }
        let used = (letters.terms.len(), letters.numbers.len());
        assert!(known == used, "{name} uses a letter that isn't in its pattern");
        Rule { name, pattern, result, conditions }
    }

    /// The operator of the terms that the rule is for.
    pub(crate) fn op(&self) -> Op {
        let Pattern::Apply { op, .. } = self.pattern else {
            panic!("{} is for every term", self.name)
        };
        op
    }
}
