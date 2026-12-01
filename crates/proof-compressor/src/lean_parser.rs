#![allow(dead_code)]

use crate::anti_unification::Term;
use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LeanExpr {
    Var(String),
    Num(i64),
    // Unary operator: grad, laplacian, norm, neg, int
    Unary(String, Box<LeanExpr>),
    // Binary operator: +, -, *, /, =, <=, >=, etc.
    Binary(String, Box<LeanExpr>, Box<LeanExpr>),
    // General application: f(arg1, arg2, ...)
    App(String, Vec<LeanExpr>),
    // Quantifier / Binder: ∀ (vars : Type), body
    Forall(Vec<String>, Box<LeanExpr>),
}

impl fmt::Display for LeanExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LeanExpr::Var(v) => write!(f, "{}", v),
            LeanExpr::Num(n) => write!(f, "{}", n),
            LeanExpr::Unary(op, inner) => write!(f, "({} {})", op, inner),
            LeanExpr::Binary(op, left, right) => write!(f, "({} {} {})", op, left, right),
            LeanExpr::App(head, args) => {
                write!(f, "({}", head)?;
                for a in args {
                    write!(f, " {}", a)?;
                }
                write!(f, ")")
            }
            LeanExpr::Forall(vars, body) => {
                write!(f, "(forall ({}) {})", vars.join(" "), body)
            }
        }
    }
}

impl LeanExpr {
    /// Converts a parsed Lean expression into an S-expression string compatible with egg
    pub fn to_egg_sexpr(&self) -> String {
        match self {
            LeanExpr::Var(v) => v.clone(),
            LeanExpr::Num(n) => n.to_string(),
            LeanExpr::Unary(op, inner) => {
                let egg_op = match op.as_str() {
                    "∇" | "grad" => "grad",
                    "Δ" | "laplacian" => "laplacian",
                    "∫" | "int" => "int",
                    "‖" | "norm" => "norm",
                    _ => op.as_str(),
                };
                format!("({} {})", egg_op, inner.to_egg_sexpr())
            }
            LeanExpr::Binary(op, left, right) => {
                let egg_op = match op.as_str() {
                    "+" => "+",
                    "-" => "-",
                    "*" => "*",
                    "/" => "/",
                    _ => op.as_str(),
                };
                format!("({} {} {})", egg_op, left.to_egg_sexpr(), right.to_egg_sexpr())
            }
            LeanExpr::App(head, args) => {
                if args.is_empty() {
                    head.clone()
                } else if args.len() == 1 {
                    format!("(app {} {})", head, args[0].to_egg_sexpr())
                } else {
                    let mut curr = format!("(app {} {})", head, args[0].to_egg_sexpr());
                    for a in &args[1..] {
                        curr = format!("(app {} {})", curr, a.to_egg_sexpr());
                    }
                    curr
                }
            }
            LeanExpr::Forall(_, body) => body.to_egg_sexpr(),
        }
    }

    /// Converts a parsed Lean expression into a Term for anti-unification (Stitch)
    pub fn to_anti_unify_term(&self) -> Term {
        match self {
            LeanExpr::Var(v) => Term::Var(v.clone()),
            LeanExpr::Num(n) => Term::Const(n.to_string()),
            LeanExpr::Unary(op, inner) => {
                Term::Apply(op.clone(), vec![inner.to_anti_unify_term()])
            }
            LeanExpr::Binary(op, left, right) => {
                Term::Apply(op.clone(), vec![left.to_anti_unify_term(), right.to_anti_unify_term()])
            }
            LeanExpr::App(head, args) => {
                let term_args = args.iter().map(|a| a.to_anti_unify_term()).collect();
                Term::Apply(head.clone(), term_args)
            }
            LeanExpr::Forall(vars, body) => {
                Term::Apply("forall".to_string(), vec![
                    Term::Const(vars.join(",")),
                    body.to_anti_unify_term(),
                ])
            }
        }
    }
}

/// Tokenizer for mathematical statements in Lean 4
#[derive(Debug, Clone, PartialEq)]
enum Token {
    Forall,
    Colon,
    Comma,
    LParen,
    RParen,
    Eq,
    Le,
    Ge,
    Plus,
    Minus,
    Mul,
    Div,
    Ident(String),
    Number(i64),
}

pub struct LeanParser;

impl LeanParser {
    fn tokenize(input: &str) -> Vec<Token> {
        let mut tokens = Vec::new();
        let chars: Vec<char> = input.chars().collect();
        let mut i = 0;

        while i < chars.len() {
            let c = chars[i];
            if c.is_whitespace() {
                i += 1;
                continue;
            }

            match c {
                '∀' => { tokens.push(Token::Forall); i += 1; }
                ':' => { tokens.push(Token::Colon); i += 1; }
                ',' => { tokens.push(Token::Comma); i += 1; }
                '(' => { tokens.push(Token::LParen); i += 1; }
                ')' => { tokens.push(Token::RParen); i += 1; }
                '=' => { tokens.push(Token::Eq); i += 1; }
                '≤' => { tokens.push(Token::Le); i += 1; }
                '≥' => { tokens.push(Token::Ge); i += 1; }
                '+' => { tokens.push(Token::Plus); i += 1; }
                '-' => { tokens.push(Token::Minus); i += 1; }
                '*' => { tokens.push(Token::Mul); i += 1; }
                '/' => { tokens.push(Token::Div); i += 1; }
                _ if c.is_digit(10) => {
                    let mut num = 0i64;
                    while i < chars.len() && chars[i].is_digit(10) {
                        num = num * 10 + chars[i].to_digit(10).unwrap() as i64;
                        i += 1;
                    }
                    tokens.push(Token::Number(num));
                }
                _ if c.is_alphabetic() || c == '_' || c == '∇' || c == 'Δ' || c == '∫' || c == '‖' || c == '⟪' || c == '⟫' => {
                    let mut ident = String::new();
                    while i < chars.len() && (chars[i].is_alphanumeric() || chars[i] == '_' || chars[i] == '\'' || chars[i] == '²' || chars[i] == '⁴') {
                        ident.push(chars[i]);
                        i += 1;
                    }
                    if ident.is_empty() {
                        ident.push(c);
                        i += 1;
                    }
                    tokens.push(Token::Ident(ident));
                }
                _ => {
                    // Skip unsupported single punctuation
                    i += 1;
                }
            }
        }
        tokens
    }

    /// Parses a Lean mathematical statement into a LeanExpr AST
    pub fn parse(input: &str) -> Result<LeanExpr, String> {
        let clean = input.trim();

        // If it starts with '∀', extract binder and body FIRST
        if clean.starts_with('∀') {
            let after_forall = clean.trim_start_matches('∀').trim();
            if let Some(comma_pos) = after_forall.find(',') {
                let binder_str = after_forall[..comma_pos].trim();
                let body_str = after_forall[comma_pos + 1..].trim();
                let body_expr = Self::parse(body_str)?;
                return Ok(LeanExpr::Forall(vec![binder_str.to_string()], Box::new(body_expr)));
            }
        }

        // If it is an equality A = B: split by ' = '
        if let Some(eq_pos) = clean.find(" = ") {
            let left_str = &clean[..eq_pos];
            let right_str = &clean[eq_pos + 3..];
            let left_expr = Self::parse_simple_expr(left_str)?;
            let right_expr = Self::parse_simple_expr(right_str)?;
            return Ok(LeanExpr::Binary("=".to_string(), Box::new(left_expr), Box::new(right_expr)));
        }

        Self::parse_simple_expr(clean)
    }

    fn parse_simple_expr(s: &str) -> Result<LeanExpr, String> {
        let s = s.trim();
        if s.is_empty() {
            return Ok(LeanExpr::Num(0));
        }

        // Check additive operations (+, -)
        if let Some((left, op, right)) = Self::find_binary_split(s, &['+', '-']) {
            let l = Self::parse_simple_expr(left)?;
            let r = Self::parse_simple_expr(right)?;
            return Ok(LeanExpr::Binary(op.to_string(), Box::new(l), Box::new(r)));
        }

        // Check multiplicative operations (*, /)
        if let Some((left, op, right)) = Self::find_binary_split(s, &['*', '/']) {
            let l = Self::parse_simple_expr(left)?;
            let r = Self::parse_simple_expr(right)?;
            return Ok(LeanExpr::Binary(op.to_string(), Box::new(l), Box::new(r)));
        }

        // Numbers
        if let Ok(n) = s.parse::<i64>() {
            return Ok(LeanExpr::Num(n));
        }

        // Parentheses
        if s.starts_with('(') && s.ends_with(')') {
            return Self::parse_simple_expr(&s[1..s.len() - 1]);
        }

        // Function call: B(u, v, w) or grad(u)
        if let Some(paren_pos) = s.find('(') {
            if s.ends_with(')') {
                let func_name = s[..paren_pos].trim();
                let args_str = &s[paren_pos + 1..s.len() - 1];
                let args: Vec<LeanExpr> = args_str
                    .split(',')
                    .map(|arg| Self::parse_simple_expr(arg.trim()).unwrap_or(LeanExpr::Var(arg.trim().to_string())))
                    .collect();
                return Ok(LeanExpr::App(func_name.to_string(), args));
            }
        }

        // Default: atomic variable
        Ok(LeanExpr::Var(s.to_string()))
    }

    fn find_binary_split<'a>(s: &'a str, ops: &[char]) -> Option<(&'a str, char, &'a str)> {
        let mut depth = 0;
        let chars: Vec<(usize, char)> = s.char_indices().collect();

        // Search from right to left for left-associativity
        for i in (0..chars.len()).rev() {
            let (_, c) = chars[i];
            if c == ')' || c == '}' || c == ']' {
                depth += 1;
            } else if c == '(' || c == '{' || c == '[' {
                depth -= 1;
            } else if depth == 0 && ops.contains(&c) {
                let idx = chars[i].0;
                let left = s[..idx].trim();
                let right = s[idx + c.len_utf8()..].trim();
                if !left.is_empty() && !right.is_empty() {
                    return Some((left, c, right));
                }
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parse_simple_arithmetic() {
        let expr = LeanParser::parse("a * (b - c) + a * c").unwrap();
        let egg_sexpr = expr.to_egg_sexpr();
        assert_eq!(egg_sexpr, "(+ (* a (- b c)) (* a c))");
    }

    #[test]
    fn test_parse_equality_statement() {
        let expr = LeanParser::parse("a + 0 = a").unwrap();
        match expr {
            LeanExpr::Binary(op, left, right) => {
                assert_eq!(op, "=");
                assert_eq!(left.to_egg_sexpr(), "(+ a 0)");
                assert_eq!(right.to_egg_sexpr(), "a");
            }
            _ => panic!("Expected equality binary expression"),
        }
    }

    #[test]
    fn test_parse_functional_call() {
        let expr = LeanParser::parse("B(u, v, w)").unwrap();
        let term = expr.to_anti_unify_term();
        assert_eq!(
            term,
            Term::Apply("B".to_string(), vec![Term::Var("u".into()), Term::Var("v".into()), Term::Var("w".into())])
        );
    }
}
