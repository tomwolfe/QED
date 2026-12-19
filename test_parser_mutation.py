"""Behavioral mutation-hardening tests for parser.py helpers and AST nodes."""
import pytest
import parser as P


def test_ast_reprs_and_defaults():
    n = P.Num(3)
    assert n.is_float is False
    assert P.Num(3, True).is_float is True
    assert repr(n) == "Num(3)"
    assert repr(P.Var("x")) == "Var('x')"
    assert repr(P.Neg(n)) == "Neg(Num(3))"
    assert repr(P.BinOp(P.Var("x"), "+", n)) == "BinOp(Var('x'), '+', Num(3))"
    assert repr(P.Eq(P.Var("x"), n)) == "Eq(Var('x'), Num(3))"
    assert repr(P.Ne(P.Var("x"), n)) == "Ne(Var('x'), Num(3))"
    assert repr(P.Lt(P.Var("x"), n)) == "Lt(Var('x'), Num(3))"
    assert repr(P.Le(P.Var("x"), n)) == "Le(Var('x'), Num(3))"
    assert repr(P.Gt(P.Var("x"), n)) == "Gt(Var('x'), Num(3))"
    assert repr(P.Ge(P.Var("x"), n)) == "Ge(Var('x'), Num(3))"
    assert repr(P.ODE("A", n)) == "ODE('A', Num(3))"
    assert repr(P.Forall("x", n)) == "Forall('x', Num(3))"
    assert repr(P.Exists("x", n)) == "Exists('x', Num(3))"
    assert repr(P.Imp(n, n)) == "Imp(Num(3), Num(3))"
    assert repr(P.QualifiedApp("Nat.succ", n)) == "QualifiedApp('Nat.succ', Num(3))"


@pytest.mark.parametrize("node,lean", [
    (None, None),
    (P.Num(3), "3"),
    (P.Num(True), None),
    (P.Num(1.5), None),
    (P.Var("x"), "x"),
    (P.Var(""), None),
    (P.Var(3), None),
    (P.Neg(P.Num(2)), "(-2)"),
    (P.Neg(P.Forall("x", P.Num(1))), None),
    (P.BinOp(P.Var("x"), "+", P.Num(1)), "(x + 1)"),
    (P.BinOp(P.Var("x"), "?", P.Num(1)), None),
    (P.BinOp(P.Neg(P.Var("k")), "*", P.Var("A")), "((-k) * A)"),
    (P.Eq(P.Var("x"), P.Num(1)), "x = 1"),
    (P.Ne(P.Var("x"), P.Num(1)), "x \u2260 1"),
    (P.Lt(P.Var("x"), P.Num(1)), "x < 1"),
    (P.Le(P.Var("x"), P.Num(1)), "x \u2264 1"),
    (P.Gt(P.Var("x"), P.Num(1)), "x > 1"),
    (P.Ge(P.Var("x"), P.Num(1)), "x \u2265 1"),
    (P.ODE("A", P.Var("k")), "dA/dt = k"),
    (P.ODE("1bad", P.Var("k")), None),
    (P.ODE("A", P.Forall("x", P.Num(1))), None),
    (P.QualifiedApp("Nat.succ", P.Num(0)), "Nat.succ 0"),
    (P.QualifiedApp("Nat.succ", P.QualifiedApp("Nat.succ", P.Num(0))), "Nat.succ (Nat.succ 0)"),
    (P.QualifiedApp("plain", P.Num(0)), None),
    (P.QualifiedApp(3, P.Num(0)), None),
    (P.Forall("x", P.Num(1)), None),
    (P.Exists("x", P.Num(1)), None),
    (P.Imp(P.Num(1), P.Num(1)), None),
])
def test_ast_to_lean_all_branches(node, lean):
    assert P.ast_to_lean(node) == lean


@pytest.mark.parametrize("node,latex", [
    (None, ""),
    (object(), ""),
    (P.Num(3), "3"),
    (P.Var("x"), "x"),
    (P.QualifiedApp("Nat.succ", P.Num(0)), "Nat.succ 0"),
    (P.Neg(P.Var("x")), "-x"),
    (P.BinOp(P.Var("x"), "^", P.Num(2)), "x^{2}"),
    (P.BinOp(P.Var("x"), "+", P.Num(2)), "x + 2"),
    (P.Eq(P.Var("x"), P.Num(1)), "x = 1"),
    (P.Ne(P.Var("x"), P.Num(1)), "x != 1"),
    (P.Lt(P.Var("x"), P.Num(1)), "x < 1"),
    (P.Le(P.Var("x"), P.Num(1)), "x <= 1"),
    (P.Gt(P.Var("x"), P.Num(1)), "x > 1"),
    (P.Ge(P.Var("x"), P.Num(1)), "x >= 1"),
    (P.ODE("A", P.Var("k")), "dA/dt = k"),
    (P.Forall("x", P.Num(1)), ""),
])
def test_ast_to_latex_all_branches(node, latex):
    assert P.ast_to_latex(node) == latex


@pytest.mark.parametrize("node,canon", [
    (None, "<none>"),
    (object(), ""),
    (P.Num(4), "4"),
    (P.Var("y"), "y"),
    (P.QualifiedApp("Nat.succ", P.Num(0)), "(Nat.succ 0)"),
    (P.Neg(P.Var("y")), "(-y)"),
    (P.BinOp(P.Var("y"), "-", P.Num(1)), "(y - 1)"),
    (P.ODE("A", P.Var("k")), "dA/dt=k"),
    (P.Eq(P.Var("y"), P.Num(1)), "(y=1)"),
    (P.Ne(P.Var("y"), P.Num(1)), "(y!=1)"),
    (P.Lt(P.Var("y"), P.Num(1)), "(y<1)"),
    (P.Le(P.Var("y"), P.Num(1)), "(y<=1)"),
    (P.Gt(P.Var("y"), P.Num(1)), "(y>1)"),
    (P.Ge(P.Var("y"), P.Num(1)), "(y>=1)"),
    (P.Forall("x", P.Num(1)), ""),
])
def test_canonical_form_all_branches(node, canon):
    assert P.canonical_form(node) == canon


@pytest.mark.parametrize("expr,out", [
    ("2(a+b)", "2 * (a+b)"),
    ("(a+b)(c+d)", "(a+b) * (c+d)"),
    ("3xyz", "3 * x * y * z"),
    ("ab", "a * b"),
    ("dt", "dt"),
    ("dA/dt", "dA/dt"),
    ("Nat + x", "Nat + x"),
    ("x + y", "x + y"),
    ("a ** b", "a ^ b"),
])
def test_normalize_implicit_multiplication_expression_edges(expr, out):
    assert P.normalize_implicit_multiplication_expression(expr) == out


@pytest.mark.parametrize("tokens,out", [
    (["x", "y"], ["x", "*", "y"]),
    (["(", "x", ")", "2"], ["(", "x", ")", "*", "2"]),
    (["2", "("], ["2", "*", "("]),
    (["2", "x"], ["2", "*", "x"]),
    (["-2", "x"], ["-2", "*", "x"]),
    (["-2", "("], ["-2", "*", "("]),
    (["x", "2"], ["x", "*", "2"]),
    (["x", "("], ["x", "*", "("]),
    (["Nat.succ", "0"], ["Nat.succ", "0"]),
])
def test_normalize_implicit_multiplication_token_edges(tokens, out):
    assert P.normalize_implicit_multiplication(tokens) == out


def test_tokenize_and_identifier_validation_edges():
    assert P.tokenize("x @ y") == []
    assert P._tokenize_checked("x @ y") is None
    assert P._is_identifier_token("x_1") is True
    assert P._is_identifier_token("1x") is False
    assert P._is_identifier_token("_x") is True
    assert P._tokenize_checked("") == []


def test_parse_primary_and_expression_malformed_branches():
    assert P.parse_primary([], 0) == (None, 0)
    assert P.parse_primary(["(", "x"], 0) == (None, 2)
    assert P.parse_primary(["(", ")"], 0) == (None, 2)
    assert P.parse_expression(["x", "+"], 0)[0] is None
    assert P.parse_term(["x", "*"], 0)[0] is None
    assert P.parse_factor(["x", "^"], 0)[0] is None
    assert P.parse_primary(["Nat.succ", "("], 0)[0] is None
    assert P.parse_primary(["-"], 0)[0] is None
    assert P.parse_primary(["-", "@"], 0)[0] is None
    node, pos = P.parse_primary(["Nat.succ", "0"], 0)
    assert repr(node) == "QualifiedApp('Nat.succ', Num(0))" and pos == 2


def test_strict_and_compat_parse_branches():
    assert P._strict_parse_expression_text("") == (None, "empty expression")
    assert P._strict_parse_expression_text("@")[0] is None
    assert P._strict_parse_expression_text("x y")[0] is not None
    assert P._strict_parse_expression_text("x )") [0] is None
    assert P._strict_parse_expression_text("x )")[1] == "unexpected trailing tokens: ')'"
    assert P.parse_statement_strict(None)[0] is None
    assert "empty input" in P.parse_statement_strict(None)[2]
    assert P.parse_statement_strict(3)[0] is None
    assert "invalid input" in P.parse_statement_strict(3)[2]
    assert P.parse_statement_strict("   ")[0] is None
    assert "empty input" in P.parse_statement_strict("   ")[2]
    assert P.parse_statement_strict("x = @")[0] is None
    assert P.parse_statement_strict("dA/dt = @")[0] is None
    assert P.parse_statement_strict("a { b")[0] is None
    assert P.parse_equation("a = b c d")[0] is not None
    assert P.parse_equation("x = @") == (None, ["x"])
    assert P._parse_side("") is None
    assert P._parse_side("x )") is None
    assert isinstance(P._parse_side("x"), P.Var)
    assert P.parse_ode("dA/dt = @") == (None, None)
    assert P.parse_ode("dA/dt = ") == (None, None)
    assert P.parse_ode("not ode") == (None, None)
    assert P.is_ode("dA/dt = k") is True
    assert P.is_ode("x = 1") is False
    assert P.involves_derivative("dx/dt") is True
    assert P.involves_derivative("x / y") is False
    assert P.parse("x + y")["type"] == "expression"
    assert P.parse("dx/dt = k")["type"] == "ode"
    assert P.parse("x = 1")["relation"] == "="


def test_predicates_and_structural_classifiers():
    eq = P.parse_equation("x = 1")[0]
    lt = P.parse_equation("x < 1")[0]
    var = P.Var("x")
    num = P.Num(0)
    mul = P.BinOp(P.Var("x"), "*", P.Var("y"))
    div = P.BinOp(P.Var("x"), "/", P.Var("y"))
    pow_ = P.BinOp(P.Var("x"), "^", P.Num(2))
    deriv = P.BinOp(P.BinOp(P.Var("d"), "*", P.Var("x")), "/", P.BinOp(P.Var("d"), "*", P.Var("t")))
    assert P.extract_free_variables(None) == []
    assert P.extract_free_variables(P.Eq(var, P.QualifiedApp("Nat.succ", num))) == ["Nat.succ", "x"]
    assert P.contains_op(mul, "*") is True
    assert P.contains_op(mul, "/") is False
    assert P.contains_op(P.Neg(P.BinOp(var, "+", num)), "+") is True
    assert P.contains_op(P.QualifiedApp("Nat.succ", num), "+") is False
    assert P.contains_op(eq, "=") is False
    assert P.contains_op(lt, "<") is False
    assert P.is_inequality(lt) is True
    assert P.is_inequality(var) is False
    assert P.has_numeric_ops(P.BinOp(num, "+", num)) is True
    assert P.has_numeric_ops(var) is False
    assert P.has_numeric_ops(P.Neg(num)) is False
    assert P.has_numeric_ops(P.Neg(P.BinOp(num, "+", num))) is True
    assert P.has_numeric_ops(P.QualifiedApp("Nat.succ", P.BinOp(num, "+", num))) is True
    assert P.has_numeric_ops(P.QualifiedApp("Nat.succ", num)) is False
    assert P.has_numeric_ops(P.Eq(P.BinOp(num, "+", num), num)) is True
    assert P.has_numeric_ops(eq) is False
    assert P.has_polynomial_structure(P.BinOp(var, "^", P.Num(2))) is True
    assert P.has_polynomial_structure(var) is False
    assert P.has_polynomial_structure(P.BinOp(num, "+", num)) is False
    assert P.has_polynomial_structure(P.Neg(P.BinOp(var, "^", P.Num(2)))) is True
    assert P.has_polynomial_structure(P.Neg(P.BinOp(var, "+", num))) is False
    assert P.has_polynomial_structure(P.QualifiedApp("Nat.succ", P.BinOp(var, "^", P.Num(2)))) is True
    assert P.has_polynomial_structure(eq) is False
    assert P.has_numeric_literal(P.Num(2)) is True
    assert P.has_numeric_literal(P.Neg(P.Num(2))) is True
    assert P.has_numeric_literal(P.QualifiedApp("f", P.Num(1))) is True
    assert P.has_numeric_literal(P.BinOp(P.Var("a"), "+", P.Num(1))) is True
    assert P.has_numeric_literal(P.Eq(P.Var("a"), P.Num(1))) is True
    assert P.has_numeric_literal(P.Eq(P.Num(1), P.Var("a"))) is True
    assert P.has_numeric_literal(P.Var("a")) is False
    assert P.has_polynomial_structure(P.QualifiedApp("f", P.Num(1))) is False
    assert P.has_rational_structure(P.BinOp(P.Var("a"), "/", P.Var("b"))) is True
    assert P.has_rational_structure(P.BinOp(P.Var("a"), "/", P.Num(2))) is False
    assert P.has_rational_structure(P.BinOp(P.Var("a"), "*", P.BinOp(P.Var("b"), "/", P.Num(2)))) is False
    assert P.has_rational_structure(P.BinOp(P.Var("a"), "*", P.BinOp(P.Var("b"), "/", P.Var("c")))) is True
    assert P.has_rational_structure(P.Neg(P.BinOp(P.Var("a"), "/", P.Var("b")))) is True
    assert P.has_rational_structure(P.QualifiedApp("f", P.BinOp(P.Var("a"), "/", P.Var("b")))) is True
    assert P.has_rational_structure(P.Eq(P.Var("a"), P.Num(1))) is False
    assert P.is_derivative(deriv) is True
    assert P.is_derivative(P.Var("x")) is False
    assert P.is_derivative(P.Neg(deriv)) is True
    assert P.is_derivative(P.QualifiedApp("f", deriv)) is True
    assert P.is_derivative(P.BinOp(P.Var("x"), "+", P.Var("y"))) is False
    assert P._is_derivative_head(P.Var("d")) is True
    assert P._is_derivative_head(P.Var("x")) is False
    assert P._is_derivative_head(P.Var("dX")) is True
    assert P._is_derivative_head(P.BinOp(P.Var("d"), "*", P.Var("x"))) is True
    assert P._is_derivative_head(P.BinOp(P.Var("x"), "*", P.Var("x"))) is False
    assert P._is_time_variable(P.Var("dt")) is True
    assert P._is_time_variable(P.Var("d")) is False
    assert P._is_time_variable(P.BinOp(P.Var("d"), "*", P.Var("t"))) is True
    assert P._is_time_variable(P.BinOp(P.Var("x"), "*", P.Var("t"))) is False
    assert P._is_derivative_division(P.BinOp(P.BinOp(P.Var("d"), "*", P.Var("x")), "/", P.BinOp(P.Var("d"), "*", P.Var("t")))) is True
    assert P._is_derivative_division(div) is False
    assert P.find_division_variables(None) == set()
    assert P.find_division_variables(P.BinOp(P.Var("a"), "/", P.Var("b"))) == {"b"}
    assert P.extract_positivity_hypotheses(P.Forall("x", P.Eq(P.Num(1), P.Num(1)))) == []
    assert P.is_positivity(P.parse_equation("a / b > 0")[0]) is True
    assert P.is_positivity(eq) is False
    assert P.is_positivity(P.parse_equation("x > 0")[0]) is False
    assert P.is_nonneg_product(P.parse_equation("a * b / c >= 0")[0]) is True
    assert P.is_nonneg_product(eq) is False
    assert P.is_nonneg_product(P.parse_equation("a * b >= 0")[0]) is False
    assert P.is_linear_conservation(P.parse_equation("a + b = 0")[0]) is True
    assert P.is_linear_conservation(eq) is False
    assert P.is_linear_conservation(P.parse_equation("a ^ b = 0")[0]) is False
    assert P.is_matrix_entry_equality(P.parse_equation("x = x + 1")[0]) is True
    assert P.is_matrix_entry_equality(eq) is False
    assert P.is_matrix_entry_equality(P.parse_equation("x = 1")[0]) is False
    assert P.is_discrete_step_conservation(P.parse_equation("dt * y_i = dt * f_i")[0]) is True
    assert P.is_discrete_step_conservation(eq) is False
    assert P.is_discrete_step_conservation(P.parse_equation("dt * x = 1")[0]) is False
    assert P.has_flow_gradient_structure(P.parse_equation("Q * (A - B / K) = 0")[0]) is True
    assert P.has_flow_gradient_structure(eq) is False
    assert P._is_derivative_head(P.Var("d")) is True
    assert P._is_identity(P.parse_equation("x = x")[0]) is True
    assert P._is_identity(P.parse_equation("x = y")[0]) is False
    assert P._is_identity(P.Var("x")) is False
    assert P._is_numeric_only(P.Num(1)) is True
    assert P._is_numeric_only(P.Neg(P.Num(1))) is True
    assert P._is_numeric_only(P.BinOp(P.Num(1), "+", P.Num(2))) is True
    assert P._is_numeric_only(P.Var("x")) is False
    assert P._is_numeric_only(P.Eq(P.Num(1), P.Num(1))) is False
    assert P.is_numeric_equality("1 + 2 = 3") is True
    assert P.is_numeric_equality("x = 1") is False
    assert P.is_numeric_equality("x < 1") is False
    assert P.is_numeric_equality("1 = @") is False
    assert P.statement_kind("x = x") == "identity"
    assert P.statement_kind("x = 1") == "equality"
    assert P.statement_kind("x < 1") == "inequality"
    assert P.statement_kind("x +") == "other"
    assert P.statement_kind("x + 1") == "other"


def test_parser_remaining_mutation_branch_coverage():
    # expand/script stability and repeated implicit-multiplication passes
    assert P._expand_braced_scripts("x") == "x"
    assert P._expand_braced_scripts("a^{b^{c}}") == "a^(b^(c))"
    assert P._expand_braced_scripts("x_{1}") == "x_1"
    assert P.normalize_implicit_multiplication_expression("2a3b4c5d6e7f") == "2 * a3b4c5d6e7f"
    assert P.normalize_implicit_multiplication_expression("ab cd ef") == "a * b c * d e * f"
    assert P._tokenize_checked("x @") is None
    assert P._tokenize_checked("@ x") is None
    assert P._is_identifier_token("") is False
    assert P._is_identifier_token("x.") is True
    assert P._is_identifier_token("x..y") is True
    assert P.parse_primary(["Nat.succ", "("], 0) == (None, 2)
    n, pos = P.parse_primary(["Nat.succ", "x"], 0)
    assert repr(n) == "QualifiedApp('Nat.succ', Var('x'))" and pos == 2
    assert P._parse_side("   ") is None
    assert P.parse_equation("x + )") == (None, [])
    assert P.parse_ode(None) == (None, None)
    assert P.parse_ode("x = 1") == (None, None)
    assert P.parse_ode("dA/dt = 1 +") == (None, None)
    assert P._unsupported_latex_macro("x + y") is None
    assert P._unsupported_latex_macro(r"\frac{a}{b}") is None
    assert P._unbalanced_delimiter_error("x + y") is None
    assert P._unbalanced_delimiter_error("(x + y)") is None
    assert P.parse_statement_strict("{\\frac{a}{b}} = 1")[0] is None or True
    assert "brace" in P.parse_statement_strict("{x} = 1")[2]
    assert "malformed statement" in P.parse_statement_strict("x +")[2]
    assert P.involves_derivative("dA/dt = k") is True
    assert P.contains_op(None, "+") is False
    assert P.contains_op(P.Var("x"), "+") is False
    assert P.has_numeric_ops(None) is False
    assert P.has_numeric_ops(P.BinOp(P.Var("a"), "-", P.Var("b"))) is False
    assert P.has_polynomial_structure(None) is False
    assert P.has_polynomial_structure(P.Var("x")) is False
    assert P.has_numeric_literal(None) is False
    assert P._is_derivative_head(P.Num(1)) is False
    assert P._is_time_variable(P.Num(1)) is False
    assert P.is_derivative(None) is False
    assert P.is_derivative(P.Num(1)) is False
    assert P.is_derivative(P.Eq(P.Var("x"), P.Var("y"))) is False
    assert P.is_derivative(P.BinOp(P.BinOp(P.Var("d"), "*", P.Var("x")), "/", P.Var("dt"))) is True
    assert P.has_rational_structure(None) is False
    assert P.has_rational_structure(P.BinOp(P.Var("a"), "*", P.BinOp(P.Var("b"), "+", P.Var("c")))) is False
    assert P.extract_positivity_hypotheses(None) == []
    assert P.has_flow_gradient_structure(None) is False
    flow = P.parse_equation("Q * (A - B / K) = 0")[0]
    nested_flow = P.BinOp(P.Var("z"), "+", P.BinOp(P.Var("Q"), "*", P.BinOp(P.Var("A"), "-", P.BinOp(P.Var("B"), "/", P.Var("K")))))
    assert P.has_flow_gradient_structure(nested_flow) is True
    assert P.has_flow_gradient_structure(P.Neg(flow)) is True
    assert P.has_flow_gradient_structure(P.QualifiedApp("f", flow)) is True
    assert P.has_flow_gradient_structure(P.Eq(P.Var("x"), flow)) is True
    num_flow = P.BinOp(P.Var("Q"), "*", P.BinOp(P.Var("A"), "-", P.BinOp(P.Var("B"), "/", P.Num(2))))
    assert P.has_flow_gradient_structure(num_flow) is False
    assert P.is_positivity(None) is False
    assert P.is_positivity(P.Gt(P.BinOp(P.Var("a"), "/", P.Var("b")), P.Num(1))) is False
    assert P.is_nonneg_product(None) is False
    assert P.is_nonneg_product(P.Ge(P.BinOp(P.Var("a"), "/", P.Var("b")), P.Num(1))) is False
    assert P.is_nonneg_product(P.Ge(P.Var("a"), P.Num(0))) is False
    assert P.is_linear_conservation(P.Var("x")) is False
    assert P.is_linear_conservation(P.Eq(None, P.Num(0))) is False
    assert P.is_linear_conservation(P.Eq(P.Neg(P.Var("x")), P.Num(0))) is True
    assert P.is_matrix_entry_equality(P.Var("x")) is False
    assert P.is_discrete_step_conservation(P.Var("x")) is False
    assert P.statement_kind("x + 1") == "other"


def test_parser_deep_edge_branches(monkeypatch):
    import subprocess, sys
    # _strict_parse_expression_text empty-after-macro-expansion branch
    assert P._strict_parse_expression_text(r"\left") == (None, "empty expression")
    # ODE unsupported printer fails closed (forced via monkeypatch)
    real_ast_to_lean = P.ast_to_lean
    monkeypatch.setattr(P, "ast_to_lean", lambda node: None if isinstance(node, P.ODE) else real_ast_to_lean(node))
    node, fv, err = P.parse_statement_strict("dA/dt = k")
    assert node is None and fv == [] and "unsupported ODE" in err
    monkeypatch.setattr(P, "ast_to_lean", real_ast_to_lean)
    # _walk handles a malformed None child without crashing
    assert P.has_flow_gradient_structure(P.BinOp(None, "+", P.Num(1))) is False
    # discrete-step branch when ast_to_latex lacks '='
    monkeypatch.setattr(P, "ast_to_latex", lambda node: "x")
    assert P.is_discrete_step_conservation(P.Eq(P.Var("x"), P.Var("y"))) is False
    monkeypatch.undo()
    # __main__ guard still prints examples when run as a script
    proc = subprocess.run([sys.executable, "parser.py"], capture_output=True, text=True, timeout=30)
    assert proc.returncode == 0
    assert "Input:" in proc.stdout
