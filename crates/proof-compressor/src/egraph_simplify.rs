use egg::*;

// Define language for Lean mathematical and equational expressions
define_language! {
    pub enum LeanMath {
        // Literals and variables
        Num(i32),
        Symbol(Symbol),

        // Arithmetic operators
        "+" = Add([Id; 2]),
        "-" = Sub([Id; 2]),
        "*" = Mul([Id; 2]),
        "/" = Div([Id; 2]),

        // Functional operators commonly found in PDE / Analysis proofs
        "grad" = Grad(Id),
        "laplacian" = Laplacian(Id),
        "norm" = Norm(Id),
        "inner" = Inner([Id; 2]),
        "int" = Integral(Id),
        "app" = App([Id; 2]),
    }
}

pub struct EGraphSimplifier {
    rules: Vec<Rewrite<LeanMath, ()>>,
}

impl EGraphSimplifier {
    pub fn new() -> Self {
        let rules: Vec<Rewrite<LeanMath, ()>> = vec![
            // Additive identities
            rewrite!("add-zero-right"; "(+ ?a 0)" => "?a"),
            rewrite!("add-zero-left"; "(+ 0 ?a)" => "?a"),
            rewrite!("comm-add"; "(+ ?a ?b)" => "(+ ?b ?a)"),
            rewrite!("assoc-add"; "(+ (+ ?a ?b) ?c)" => "(+ ?a (+ ?b ?c))"),

            // Multiplicative identities
            rewrite!("mul-one-right"; "(* ?a 1)" => "?a"),
            rewrite!("mul-one-left"; "(* 1 ?a)" => "?a"),
            rewrite!("mul-zero-right"; "(* ?a 0)" => "0"),
            rewrite!("mul-zero-left"; "(* 0 ?a)" => "0"),
            rewrite!("comm-mul"; "(* ?a ?b)" => "(* ?b ?a)"),
            rewrite!("assoc-mul"; "(* (* ?a ?b) ?c)" => "(* ?a (* ?b ?c))"),

            // Subtraction cancellations
            rewrite!("sub-self"; "(- ?a ?a)" => "0"),
            rewrite!("sub-zero"; "(- ?a 0)" => "?a"),
            rewrite!("add-sub-cancel"; "(- (+ ?a ?b) ?b)" => "?a"),
            rewrite!("sub-add-cancel"; "(+ (- ?a ?b) ?b)" => "?a"),

            // Distributivity and algebraic expansion
            rewrite!("distrib-mul-add"; "(* ?a (+ ?b ?c))" => "(+ (* ?a ?b) (* ?a ?c))"),
            rewrite!("factor-mul-add"; "(+ (* ?a ?b) (* ?a ?c))" => "(* ?a (+ ?b ?c))"),
            rewrite!("distrib-mul-sub"; "(* ?a (- ?b ?c))" => "(- (* ?a ?b) (* ?a ?c))"),
            rewrite!("factor-mul-sub"; "(- (* ?a ?b) (* ?a ?c))" => "(* ?a (- ?b ?c))"),
            rewrite!("expand-sub-add"; "(+ (- ?a ?b) ?b)" => "?a"),
            rewrite!("cancel-distrib"; "(+ (- (* ?a ?b) (* ?a ?c)) (* ?a ?c))" => "(* ?a ?b)"),

            // Operator linearity in Analysis
            rewrite!("grad-add"; "(grad (+ ?a ?b))" => "(+ (grad ?a) (grad ?b))"),
            rewrite!("laplacian-add"; "(laplacian (+ ?a ?b))" => "(+ (laplacian ?a) (laplacian ?b))"),
            rewrite!("int-add"; "(int (+ ?a ?b))" => "(+ (int ?a) (int ?b))"),
        ];

        Self { rules }
    }

    /// Simplifies a symbolic expression string (in s-expression format) using equality saturation.
    /// Returns the minimal extracted expression and the initial vs final size.
    pub fn simplify(&self, expr_str: &str) -> Result<(String, usize, usize), String> {
        let expr: RecExpr<LeanMath> = expr_str.parse().map_err(|e| format!("Parse error in '{}': {:?}", expr_str, e))?;
        let initial_size = expr.as_ref().len();

        let runner = Runner::default()
            .with_expr(&expr)
            .with_iter_limit(30)
            .with_node_limit(8_000)
            .run(&self.rules);

        let root = runner.roots[0];
        let extractor = Extractor::new(&runner.egraph, AstSize);
        let (best_cost, best_expr) = extractor.find_best(root);

        Ok((best_expr.to_string(), initial_size, best_cost))
    }

    /// Verifies if two mathematical expressions LHS and RHS are proved equal via equality saturation.
    /// Returns (are_equivalent, best_canonical_form).
    pub fn verify_equivalence(&self, lhs_sexpr: &str, rhs_sexpr: &str) -> Result<(bool, String), String> {
        let lhs_expr: RecExpr<LeanMath> = lhs_sexpr.parse().map_err(|e| format!("Parse error in LHS '{}': {:?}", lhs_sexpr, e))?;
        let rhs_expr: RecExpr<LeanMath> = rhs_sexpr.parse().map_err(|e| format!("Parse error in RHS '{}': {:?}", rhs_sexpr, e))?;

        let mut egraph = EGraph::<LeanMath, ()>::default();
        let lhs_id = egraph.add_expr(&lhs_expr);
        let rhs_id = egraph.add_expr(&rhs_expr);

        let runner = Runner::default()
            .with_egraph(egraph)
            .with_iter_limit(20)
            .with_node_limit(5_000)
            .run(&self.rules);

        let lhs_canon = runner.egraph.find(lhs_id);
        let rhs_canon = runner.egraph.find(rhs_id);
        let is_equivalent = lhs_canon == rhs_canon;

        let extractor = Extractor::new(&runner.egraph, AstSize);
        let (_, best_expr) = extractor.find_best(lhs_canon);

        Ok((is_equivalent, best_expr.to_string()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_additive_identity_simplification() {
        let simplifier = EGraphSimplifier::new();
        let (simplified, init, final_sz) = simplifier.simplify("(+ x 0)").unwrap();
        assert_eq!(simplified, "x");
        assert!(final_sz < init);
    }

    #[test]
    fn test_algebraic_detour_cancellation() {
        let simplifier = EGraphSimplifier::new();
        let (simplified, init, final_sz) = simplifier.simplify("(* (- (+ x 0) (- y y)) 1)").unwrap();
        assert_eq!(simplified, "x");
        assert_eq!(final_sz, 1);
        assert!(init > 5);
    }

    #[test]
    fn test_real_distributivity_equivalence() {
        let simplifier = EGraphSimplifier::new();
        // LHS: a * (b - c) + a * c
        // RHS: a * b
        // step_03_routine_algebraic_distrib from sample_dag
        let (is_eq, canon) = simplifier.verify_equivalence("(+ (* a (- b c)) (* a c))", "(* a b)").unwrap();
        assert!(is_eq, "Egg must prove distributivity cancellation algebraically");
        assert_eq!(canon, "(* a b)");
    }
}
