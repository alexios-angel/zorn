//! Reading datatypes: their declarations, `match`, and constructors that need a sort.

use std::cell::RefCell;
use std::rc::Rc;

use rustc_hash::FxHashMap;
use zorn_term::{Constructor, Function, NewConstructor, Op, Role, Sort, SortKind, Term, Terms};

use crate::command::{Command, Script};
use crate::lexer::{Lexer, Result, Token};
use crate::names::{Meaning, SortMeaning};
use crate::term::TermReader;

/// How many datatypes one declaration may lead to. A list of lists of lists, and so on, would
/// lead to endlessly many.
const MAX_DATATYPES: usize = 1000;

/// Datatypes that were declared together.
#[derive(Default)]
pub(crate) struct Family {
    members: Vec<Member>,
    /// The sorts that the members are for some arguments.
    sorts: RefCell<FxHashMap<(usize, Vec<Sort>), Sort>>,
}

/// One datatype as it was written.
#[derive(Default)]
struct Member {
    name: String,
    params: Vec<String>,
    /// Each constructor with its fields, and the text of their sorts.
    constructors: Vec<(String, Vec<(String, String)>)>,
}

/// A constructor, a field or a tester of a datatype with parameters.
#[derive(Clone)]
pub(crate) struct Generic {
    family: Rc<Family>,
    member: usize,
    role: Role,
}

impl Script {
    /// `(name (constructors))` after `declare-datatype`, or `((names) (datatypes))` after
    /// `declare-datatypes`.
    pub(crate) fn declare_datatypes(
        &mut self,
        terms: &mut Terms,
        lexer: &mut Lexer<'_>,
        are_many: bool,
    ) -> Result<Command> {
        let (names_before, sorts_before) = (self.names.len(), self.sorts.len());
        let result = self.read_datatypes(terms, lexer, are_many);
        if result.is_err() {
            terms.forget_unfinished_datatypes();
            self.names.forget(names_before);
            self.sorts.forget(sorts_before);
        }
        result.map(|()| Command::Done)
    }

    fn read_datatypes(
        &mut self,
        terms: &mut Terms,
        lexer: &mut Lexer<'_>,
        are_many: bool,
    ) -> Result<()> {
        let mut names = Vec::new();
        if are_many {
            lexer.open()?;
            while !lexer.skip_if(Token::Close)? {
                lexer.open()?;
                let name = self.new_sort_name(lexer)?;
                names.push((name.to_string(), Some(lexer.number_u32()? as usize)));
                lexer.close()?;
            }
            lexer.open()?;
        } else {
            names.push((self.new_sort_name(lexer)?.to_string(), None));
        }
        let mut members = Vec::new();
        for (name, arity) in names {
            let member = self.member(lexer, name)?;
            if arity.is_some_and(|arity| arity != member.params.len()) {
                return lexer.wrong(format!("{} takes another number of sorts", member.name));
            }
            members.push(member);
        }
        if are_many {
            lexer.close()?;
        }
        lexer.close()?;
        let family = Rc::new(Family { members, ..Family::default() });
        for (place, member) in family.members.iter().enumerate() {
            if self.sorts.get(&member.name).is_some() {
                return lexer.wrong(format!("{} has a meaning already", member.name));
            }
            self.sorts.add(&member.name, SortMeaning::Datatype(Rc::clone(&family), place));
        }
        (0..family.members.len())
            .try_for_each(|member| self.name_all(terms, lexer, &family, member))
    }

    /// `((constructors))`, or `(par (names) ((constructors)))`.
    fn member(&self, lexer: &mut Lexer<'_>, name: String) -> Result<Member> {
        let mut member = Member { name, ..Member::default() };
        lexer.open()?;
        let has_params = lexer.skip_if(Token::Symbol("par"))?;
        if has_params {
            lexer.open()?;
            while !lexer.skip_if(Token::Close)? {
                member.params.push(lexer.symbol()?.to_string());
            }
            lexer.open()?;
        }
        while !lexer.skip_if(Token::Close)? {
            member.constructors.push(self.constructor(lexer)?);
        }
        if has_params {
            lexer.close()?;
        }
        if member.constructors.is_empty() {
            return lexer.wrong("a datatype needs a constructor");
        }
        Ok(member)
    }

    /// `(name (field sort) ...)`, or only the name.
    fn constructor(&self, lexer: &mut Lexer<'_>) -> Result<(String, Vec<(String, String)>)> {
        let mut fields = Vec::new();
        if !lexer.skip_if(Token::Open)? {
            return Ok((self.new_name(lexer)?.to_string(), fields));
        }
        let name = self.new_name(lexer)?.to_string();
        while !lexer.skip_if(Token::Close)? {
            lexer.open()?;
            let field = self.new_name(lexer)?.to_string();
            fields.push((field, lexer.skip_expression()?.to_string()));
            lexer.close()?;
        }
        Ok((name, fields))
    }

    fn refuse_known(&self, lexer: &Lexer<'_>, name: &str) -> Result<()> {
        match self.names.get(name) {
            Some(_) => lexer.wrong(format!("{name} has a meaning already")),
            None => Ok(()),
        }
    }

    /// Give the functions of a datatype their names.
    fn name_all(
        &mut self,
        terms: &mut Terms,
        lexer: &mut Lexer<'_>,
        family: &Rc<Family>,
        member: usize,
    ) -> Result<()> {
        let Member { params, constructors, .. } = &family.members[member];
        let sort = match params.is_empty() {
            true => Some(self.reader(terms, lexer).datatype(family, member, &[])?),
            false => None,
        };
        for (place, (name, fields)) in constructors.iter().enumerate() {
            let fields = fields.iter().enumerate();
            let fields = fields.map(|(number, (name, _))| (name, Role::Field(place, number)));
            for (name, role) in [(name, Role::Constructor(place))].into_iter().chain(fields) {
                self.refuse_known(lexer, name)?;
                let generic = || Generic { family: Rc::clone(family), member, role };
                let meaning = sort.map_or_else(
                    || Meaning::Generic(generic()),
                    |sort| Meaning::Function(function_of(terms, sort, role)),
                );
                self.names.add(name, meaning);
            }
        }
        Ok(())
    }
}

/// The function with this role for one datatype.
fn function_of(terms: &Terms, sort: Sort, role: Role) -> Function {
    let constructor = |place: usize| &terms.constructors(sort)[place];
    match role {
        Role::Constructor(place) => constructor(place).function,
        Role::Field(place, number) => constructor(place).fields[number],
        Role::Tester(place) => constructor(place).tester,
    }
}

impl TermReader<'_, '_> {
    /// The sort that a datatype is for these arguments.
    pub(crate) fn datatype(
        &mut self,
        family: &Rc<Family>,
        member: usize,
        args: &[Sort],
    ) -> Result<Sort> {
        let Member { name, params, constructors } = &family.members[member];
        if params.len() != args.len() {
            return self.lexer.wrong(format!("{name} takes another number of sorts"));
        }
        let key = (member, args.to_vec());
        if let Some(&sort) = family.sorts.borrow().get(&key) {
            return Ok(sort);
        }
        if family.sorts.borrow().len() == MAX_DATATYPES {
            return self
                .lexer
                .wrong(format!("{name} leads to more than {MAX_DATATYPES} datatypes"));
        }
        let sort = self.terms.new_datatype(name, args);
        family.sorts.borrow_mut().insert(key, sort);
        let mut new: Vec<NewConstructor> = Vec::new();
        for (name, fields) in constructors {
            let mut read = |(name, text): &(String, String)| {
                Ok((name.clone(), self.sort_from(text, params, args)?))
            };
            let fields = fields.iter().map(&mut read).collect::<Result<_>>()?;
            new.push((name.clone(), fields));
        }
        self.terms.set_constructors(sort, &new);
        let result = self.terms.finish_datatypes();
        result.or_else(|error| self.lexer.wrong(error)).map(|()| sort)
    }

    /// The function that a name of a datatype with parameters stands for, for arguments of these
    /// sorts.
    pub(crate) fn generic_function(
        &mut self,
        generic: &Generic,
        args: &[Term],
    ) -> std::result::Result<Function, String> {
        let Generic { family, member, role } = generic;
        let args: Vec<Sort> = args.iter().map(|&arg| self.terms.sort(arg)).collect();
        let Role::Constructor(place) = *role else {
            let is_it = |&&sort: &&Sort| self.is_member(generic, sort);
            let sort = args.first().filter(is_it).ok_or("this needs a term of the datatype")?;
            return Ok(function_of(self.terms, *sort, *role));
        };
        let known = self.inferred(&family.members[*member], place, &args)?;
        let sort = self.datatype(family, *member, &known).map_err(|wrong| wrong.message)?;
        Ok(function_of(self.terms, sort, *role))
    }

    /// What the parameters of a datatype are, if a constructor takes arguments of these sorts.
    fn inferred(
        &self,
        Member { name, params, constructors }: &Member,
        place: usize,
        args: &[Sort],
    ) -> std::result::Result<Vec<Sort>, String> {
        let (constructor, fields) = &constructors[place];
        let mut found = vec![None; params.len()];
        for ((_, text), &sort) in fields.iter().zip(args) {
            infer(self.terms, &mut Lexer::new(text), params, sort, &mut found)
                .map_err(|wrong| wrong.message)?;
        }
        found.into_iter().collect::<Option<Vec<Sort>>>().ok_or_else(|| {
            format!("nothing says which {name} this is; write (as {constructor} sort)")
        })
    }

    /// The function that a name of a datatype with parameters stands for, for this datatype.
    pub(crate) fn qualified_function(&self, generic: &Generic, sort: Sort) -> Option<Function> {
        self.is_member(generic, sort).then(|| function_of(self.terms, sort, generic.role))
    }

    fn is_member(&self, Generic { family, member, .. }: &Generic, sort: Sort) -> bool {
        let sorts = family.sorts.borrow();
        sorts.iter().any(|((place, _), &known)| place == member && known == sort)
    }

    /// `(_ is constructor)`, after the word `is`.
    pub(crate) fn tester(&mut self) -> Result<Meaning> {
        let name = self.lexer.symbol()?;
        self.lexer.close()?;
        match self.names.get(name) {
            Some(Meaning::Function(function)) => {
                if let Some(Role::Constructor(place)) = self.terms.role(*function) {
                    let sort = self.terms.signature(*function).result;
                    let tester = function_of(self.terms, sort, Role::Tester(place));
                    return Ok(Meaning::Function(tester));
                }
            }
            Some(Meaning::Generic(generic)) => {
                if let Role::Constructor(place) = generic.role {
                    let role = Role::Tester(place);
                    return Ok(Meaning::Generic(Generic { role, ..generic.clone() }));
                }
            }
            _ => {}
        }
        self.lexer.wrong(format!("{name} isn't a constructor"))
    }

    /// A pattern of `match`. Returns the place of the constructor that it is for, if it isn't
    /// for all, and binds its variables.
    pub(crate) fn case(&mut self, subject: Term) -> Result<Option<usize>> {
        let has_args = self.lexer.skip_if(Token::Open)?;
        let name = self.lexer.symbol()?;
        let sort = self.terms.sort(subject);
        let is_it = |one: &Constructor| *self.terms.signature(one.function).name == *name;
        let Some(place) = self.terms.constructors(sort).iter().position(is_it) else {
            if has_args {
                return self.lexer.wrong(format!("{name} isn't a constructor of this datatype"));
            }
            self.names.add(name, Meaning::Term(subject));
            return Ok(None);
        };
        let fields = self.terms.constructors(sort)[place].fields.clone();
        let mut vars = Vec::new();
        while has_args && !self.lexer.skip_if(Token::Close)? {
            vars.push(self.lexer.symbol()?);
        }
        if vars.len() != fields.len() {
            return self.lexer.wrong(format!("{name} takes {} arguments", fields.len()));
        }
        for (var, &field) in vars.into_iter().zip(&fields) {
            let term = self.terms.apply(field, &[subject]).expect("a field takes the datatype");
            self.names.add(var, Meaning::Term(term));
        }
        Ok(Some(place))
    }

    /// The term for all cases of a `match`: the first one that fits decides.
    pub(crate) fn matched(
        &mut self,
        subject: Term,
        cases: &[(Option<usize>, Term)],
    ) -> std::result::Result<Term, String> {
        let constructors = self.terms.constructors(self.terms.sort(subject)).to_vec();
        let is_there = |place| cases.iter().any(|&(case, _)| case.is_none() || case == Some(place));
        if let Some(missing) = (0..constructors.len()).find(|&place| !is_there(place)) {
            let name = &self.terms.signature(constructors[missing].function).name;
            return Err(format!("there is no case for {name}"));
        }
        // Nothing else is left for the last one.
        let (&(_, last), others) = cases.split_last().expect("there is a case");
        others.iter().rev().try_fold(last, |rest, &(case, result)| {
            let Some(place) = case else { return Ok(result) };
            let test = self.terms.apply(constructors[place].tester, &[subject])?;
            self.terms.add(Op::Ite, &[], &[test, result, rest])
        })
    }

    /// What a field gives, if a model said what it gives for other constructors.
    pub(crate) fn with_open_field(&mut self, term: Term) -> std::result::Result<Term, String> {
        let Some(name) = self.terms.open_field_name(term) else { return Ok(term) };
        let Some(Meaning::Macro(definition)) = self.names.get(&name).cloned() else {
            return Ok(term);
        };
        let Some(Role::Field(place, _)) = self.terms.role_of(term) else { return Ok(term) };
        let args = self.terms.args(term).to_vec();
        let tester = self.terms.constructors(self.terms.sort(args[0]))[place].tester;
        let is_right = self.terms.apply(tester, &args)?;
        let otherwise = self.expand(&definition, &args)?;
        self.terms.add(Op::Ite, &[], &[is_right, term, otherwise])
    }
}

/// Find out what the parameters in the text of a sort have to be, for it to be this sort.
fn infer(
    terms: &Terms,
    lexer: &mut Lexer<'_>,
    params: &[String],
    sort: Sort,
    found: &mut [Option<Sort>],
) -> Result<()> {
    if !lexer.skip_if(Token::Open)? {
        let name = lexer.symbol()?;
        if let Some(place) = params.iter().position(|param| param == name) {
            found[place].get_or_insert(sort);
        }
        return Ok(());
    }
    let name = lexer.symbol()?;
    let parts = match terms.sort_kind(sort) {
        SortKind::Array { index, element } if name == "Array" => vec![*index, *element],
        SortKind::Uninterpreted { name: other, args }
        | SortKind::Datatype { name: other, args, .. }
            if **other == *name =>
        {
            args.to_vec()
        }
        // It has no parameters in it, or the function won't fit.
        _ => return Ok(()),
    };
    parts.into_iter().try_for_each(|part| infer(terms, lexer, params, part, found))
}
