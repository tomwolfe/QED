"""Deterministic parser/AST semantic-closure tests.

These tests pin the declared parser grammar and LaTeX macro vocabulary,
the strict single-statement parser's fail-closed contract, and the canonical
AST-to-Lean printer's structure.
"""

from parser import (
    ASTNode,
    BinOp,
    Eq,
    Exists,
    Forall,
    Ge,
    Gt,
    Imp,
    Le,
    Lt,
    Ne,
    Neg,
    Num,
    ODE,
    QualifiedApp,
    SUPPORTED_MACROS,
    Var,
    ast_to_lean,
    canonical_form,
    expand_latex_macros,
    extract_positivity_hypotheses,
    has_flow_gradient_structure,
    has_rational_structure,
    is_discrete_step_conservation,
    normalize_implicit_multiplication,
    normalize_implicit_multiplication_expression,
    ode_to_lean_consequence,
    parse,
    parse_equation,
    parse_factor,
    parse_ode,
    parse_primary,
    parse_statement_strict,
    parse_term,
    _expand_frac_braces,
    _expand_latex_structures,
    _strict_parse_expression_text,
)


def _assert_ok(expression):
    node, free_vars, error = parse_statement_strict(expression)
    assert error is None, f"unexpected error for {expression!r}: {error}"
    assert node is not None, f"expected an AST node for {expression!r}"
    assert isinstance(free_vars, list)
    assert free_vars == sorted(set(free_vars))
    return node, free_vars


def _assert_fail_closed(expression, expected_substring):
    node, free_vars, error = parse_statement_strict(expression)
    assert node is None, f"expected fail-closed node=None for {expression!r}"
    assert free_vars == []
    assert error is not None and error, (
        f"expected a precise error for {expression!r}"
    )
    assert expected_substring in error, (
        f"error for {expression!r} was {error!r}, expected "
        f"{expected_substring!r}"
    )


_PARSE_RESULT_KEYS = {
    "type",
    "left",
    "right",
    "relation",
    "ode",
    "free_variables",
    "normalized",
}


def _assert_parse_result_shape(result):
    assert set(result) == _PARSE_RESULT_KEYS
    assert isinstance(result["free_variables"], list)
    assert isinstance(result["normalized"], str)


def test_declared_macro_vocabulary_is_exact():
    assert SUPPORTED_MACROS == frozenset({
        r"\frac", r"\dfrac", r"\tfrac",
        r"\left", r"\right",
        r"\cdot", r"\times", r"\div",
        r"\lt", r"\gt", r"\leq", r"\geq", r"\le", r"\ge",
        r"\neq", r"\ne",
        r"\,", r"\;", r"\!", r"\ ",
    })


def test_every_declared_macro_parses_canonically():
    macro_cases = {
        r"\frac": (r"\frac{a}{b} = c", "(a / b) = c"),
        r"\dfrac": (r"\dfrac{a}{b} = c", "(a / b) = c"),
        r"\tfrac": (r"\tfrac{a}{b} = c", "(a / b) = c"),
        r"\left": (r"\left(a+b) = c", "(a + b) = c"),
        r"\right": (r"(a+b\right) = c", "(a + b) = c"),
        r"\cdot": (r"a \cdot b = c", "(a * b) = c"),
        r"\times": (r"a \times b = c", "(a * b) = c"),
        r"\div": (r"a \div b = c", "(a / b) = c"),
        r"\lt": (r"a \lt b", "a < b"),
        r"\gt": (r"a \gt b", "a > b"),
        r"\leq": (r"a \leq b", "a ≤ b"),
        r"\geq": (r"a \geq b", "a ≥ b"),
        r"\le": (r"a \le b", "a ≤ b"),
        r"\ge": (r"a \ge b", "a ≥ b"),
        r"\neq": (r"a \neq b", "a ≠ b"),
        r"\ne": (r"a \ne b", "a ≠ b"),
        r"\,": (r"a\,b = c", "(a * b) = c"),
        r"\;": (r"a\;b = c", "(a * b) = c"),
        r"\!": (r"a\!b = c", "(a * b) = c"),
        r"\ ": (r"a\ b = c", "(a * b) = c"),
    }
    assert set(macro_cases) == set(SUPPORTED_MACROS)
    for macro, (source, expected_lean) in macro_cases.items():
        assert macro in source
        node, _ = _assert_ok(source)
        assert ast_to_lean(node) == expected_lean, (
            f"macro {macro} produced {ast_to_lean(node)!r}"
        )


def test_unknown_and_longer_backslash_macros_fail_closed():
    cases = [
        (r"a \pm b = c", "unsupported LaTeX macro"),
        (r"\sqrt{a} = b", "unsupported LaTeX macro"),
        (r"a \cdotp b = c", "unsupported LaTeX macro"),
        (r"\alpha = 1", "unsupported LaTeX macro"),
        (r"a \lefoo b", "unsupported LaTeX macro"),
        ("a = b \\", "trailing backslash"),
    ]
    for source, expected in cases:
        _assert_fail_closed(source, expected)


def test_expand_latex_macros_preserves_longer_control_word_boundaries():
    cases = [
        r"a \cdotp b",
        r"a \timesx b",
        r"a \divx b",
        r"a \leftfoo b",
        r"a \rightfoo b",
        r"a \ltfoo b",
        r"a \gtfoo b",
        r"a \leqfoo b",
        r"a \geqfoo b",
        r"a \lefoo b",
        r"a \gefoo b",
        r"a \neqfoo b",
        r"a \nefoo b",
        r"\dfracfoo{a}{b}",
        r"\tfracfoo{a}{b}",
    ]
    for source in cases:
        assert expand_latex_macros(source) == source


def test_expand_latex_macros_expands_declared_control_words():
    cases = {
        r"\left(a+b\right)": "(a+b)",
        r"a \cdot b": "a * b",
        r"a \times b": "a * b",
        r"a \div b": "a / b",
        r"a \lt b": "a < b",
        r"a \gt b": "a > b",
        r"a \leq b": "a <= b",
        r"a \le b": "a <= b",
        r"a \geq b": "a >= b",
        r"a \ge b": "a >= b",
        r"a \neq b": "a != b",
        r"a \ne b": "a != b",
    }
    for source, expected in cases.items():
        assert expand_latex_macros(source) == expected


def test_expand_latex_macros_dfrac_and_tfrac_match_frac():
    expected = expand_latex_macros(r"\frac{a}{b}")
    assert expected == "((a) / (b))"
    assert expand_latex_macros(r"\dfrac{a}{b}") == expected
    assert expand_latex_macros(r"\tfrac{a}{b}") == expected


def test_expand_latex_macros_spacing_macros():
    assert expand_latex_macros(r"a\,b\;c\!d\ e") == "a b c d e"


def test_expand_latex_macros_typographic_unicode_operators():
    assert expand_latex_macros("a × b ÷ c ≤ d ≥ e ≠ f − g") == (
        "a * b / c <= d >= e != f - g"
    )


def test_implicit_multiplication_shapes():
    node, free_vars = _assert_ok("2ab = c")
    assert repr(node) == "Eq(BinOp(BinOp(Num(2), '*', Var('a')), '*', Var('b')), Var('c'))"
    assert ast_to_lean(node) == "((2 * a) * b) = c"
    assert free_vars == ["a", "b", "c"]

    node, _ = _assert_ok("2(a+b) = c")
    assert repr(node) == (
        "Eq(BinOp(Num(2), '*', BinOp(Var('a'), '+', Var('b'))), Var('c'))"
    )
    assert ast_to_lean(node) == "(2 * (a + b)) = c"

    node, _ = _assert_ok("(a+b)(c+d) = e")
    assert repr(node) == (
        "Eq(BinOp(BinOp(Var('a'), '+', Var('b')), '*', "
        "BinOp(Var('c'), '+', Var('d'))), Var('e'))"
    )
    assert ast_to_lean(node) == "((a + b) * (c + d)) = e"

    node, _ = _assert_ok("2abc = d")
    assert ast_to_lean(node) == "(((2 * a) * b) * c) = d"

    node, _ = _assert_ok("a(b+c) = d")
    assert ast_to_lean(node) == "(a * (b + c)) = d"

    node, _ = _assert_ok("(a+b)2 = c")
    assert ast_to_lean(node) == "((a + b) * 2) = c"


def test_identifier_forms_are_preserved_atomically():
    node, free_vars = _assert_ok("Q10 = A_1")
    assert repr(node) == "Eq(Var('Q10'), Var('A_1'))"
    assert ast_to_lean(node) == "Q10 = A_1"
    assert free_vars == ["A_1", "Q10"]

    node, free_vars = _assert_ok("k_rate = Nat.succ")
    assert repr(node) == "Eq(Var('k_rate'), Var('Nat.succ'))"
    assert ast_to_lean(node) == "k_rate = Nat.succ"
    assert free_vars == ["Nat.succ", "k_rate"]

    node, free_vars = _assert_ok("q3 + A_1 = Z9")
    assert ast_to_lean(node) == "(q3 + A_1) = Z9"
    assert free_vars == ["A_1", "Z9", "q3"]


def test_precedence_and_associativity():
    node, _ = _assert_ok("a + b * c = d")
    assert repr(node) == "Eq(BinOp(Var('a'), '+', BinOp(Var('b'), '*', Var('c'))), Var('d'))"
    assert ast_to_lean(node) == "(a + (b * c)) = d"

    node, _ = _assert_ok("a * b + c = d")
    assert repr(node) == "Eq(BinOp(BinOp(Var('a'), '*', Var('b')), '+', Var('c')), Var('d'))"
    assert ast_to_lean(node) == "((a * b) + c) = d"

    node, _ = _assert_ok("a - b - c = d")
    assert ast_to_lean(node) == "((a - b) - c) = d"
    assert repr(node) == (
        "Eq(BinOp(BinOp(Var('a'), '-', Var('b')), '-', Var('c')), Var('d'))"
    )

    node, _ = _assert_ok("a / b / c = d")
    assert ast_to_lean(node) == "((a / b) / c) = d"
    assert repr(node) == (
        "Eq(BinOp(BinOp(Var('a'), '/', Var('b')), '/', Var('c')), Var('d'))"
    )

    node, _ = _assert_ok("a ^ b ^ c = d")
    assert ast_to_lean(node) == "((a ^ b) ^ c) = d"

    grouped, _ = _assert_ok("a + (b * c) = d")
    raw, _ = _assert_ok("a + b * c = d")
    assert repr(grouped) == repr(raw)

    ungrouped, _ = _assert_ok("(a + b) * c = d")
    assert ast_to_lean(ungrouped) == "((a + b) * c) = d"


def test_unary_negation_and_precedence():
    node, free_vars = _assert_ok("-a = b")
    assert repr(node) == "Eq(Neg(Var('a')), Var('b'))"
    assert ast_to_lean(node) == "(-a) = b"
    assert free_vars == ["a", "b"]

    node, _ = _assert_ok("-(a+b) = c")
    assert repr(node) == "Eq(Neg(BinOp(Var('a'), '+', Var('b'))), Var('c'))"
    assert ast_to_lean(node) == "(-(a + b)) = c"

    node, _ = _assert_ok("-a * b = c")
    assert repr(node) == "Eq(BinOp(Neg(Var('a')), '*', Var('b')), Var('c'))"
    assert ast_to_lean(node) == "((-a) * b) = c"

    node, _ = _assert_ok("a * -b = c")
    assert repr(node) == "Eq(BinOp(Var('a'), '*', Neg(Var('b'))), Var('c'))"
    assert ast_to_lean(node) == "(a * (-b)) = c"

    node, _ = _assert_ok("a = -b")
    assert repr(node) == "Eq(Var('a'), Neg(Var('b')))"
    assert ast_to_lean(node) == "a = (-b)"


def test_numeric_and_symbolic_denominators():
    node, _ = _assert_ok("x / 2 = y")
    assert repr(node) == "Eq(BinOp(Var('x'), '/', Num(2)), Var('y'))"
    assert ast_to_lean(node) == "(x / 2) = y"
    assert has_rational_structure(node) is False
    assert extract_positivity_hypotheses(node) == []

    node, free_vars = _assert_ok("x / (K + C) = 0")
    assert repr(node) == (
        "Eq(BinOp(Var('x'), '/', BinOp(Var('K'), '+', Var('C'))), Num(0))"
    )
    assert ast_to_lean(node) == "(x / (K + C)) = 0"
    assert has_rational_structure(node) is True
    assert extract_positivity_hypotheses(node) == ["(hC : 0 < C)", "(hK : 0 < K)"]
    assert free_vars == ["C", "K", "x"]

    node, _ = _assert_ok(r"\frac{a+b}{c+d} = e")
    assert ast_to_lean(node) == "((a + b) / (c + d)) = e"
    assert has_rational_structure(node) is True


def test_ast_to_lean_matches_canonical_ast_for_statement_shapes():
    reflexive, _ = _assert_ok("x = x")
    assert repr(reflexive) == "Eq(Var('x'), Var('x'))"
    assert ast_to_lean(reflexive) == "x = x"

    inequality, _ = _assert_ok("a != b")
    assert repr(inequality) == "Ne(Var('a'), Var('b'))"
    assert ast_to_lean(inequality) == "a ≠ b"

    field_stmt, _ = _assert_ok("(a + b) / c = d")
    assert repr(field_stmt) == (
        "Eq(BinOp(BinOp(Var('a'), '+', Var('b')), '/', Var('c')), Var('d'))"
    )
    assert ast_to_lean(field_stmt) == "((a + b) / c) = d"

    polynomial, _ = _assert_ok("(a+b)^2 = a^2 + 2*a*b + b^2")
    assert repr(polynomial) == (
        "Eq(BinOp(BinOp(Var('a'), '+', Var('b')), '^', Num(2)), "
        "BinOp(BinOp(BinOp(Var('a'), '^', Num(2)), '+', "
        "BinOp(BinOp(Num(2), '*', Var('a')), '*', Var('b'))), '+', "
        "BinOp(Var('b'), '^', Num(2))))"
    )
    assert ast_to_lean(polynomial) == (
        "((a + b) ^ 2) = (((a ^ 2) + ((2 * a) * b)) + (b ^ 2))"
    )

    ordered_cases = [
        ("a < b", "Lt", "a < b"),
        ("a <= b", "Le", "a ≤ b"),
        ("a > b", "Gt", "a > b"),
        ("a >= b", "Ge", "a ≥ b"),
    ]
    for source, node_name, expected in ordered_cases:
        node, free_vars = _assert_ok(source)
        assert type(node).__name__ == node_name
        assert ast_to_lean(node) == expected
        assert free_vars == ["a", "b"]


def test_ast_to_lean_uses_ast_nodes_and_rejects_unsupported_nodes():
    manual = Eq(BinOp(Var("x"), "+", Num(2)), Var("y"))
    assert ast_to_lean(manual) == "(x + 2) = y"

    assert ast_to_lean(Ne(Var("a"), Num(1))) == "a ≠ 1"
    assert ast_to_lean(Le(BinOp(Var("x"), "/", Var("y")), Num(0))) == "(x / y) ≤ 0"
    assert ast_to_lean(Gt(Num(0), Neg(Var("x")))) == "0 > (-x)"
    assert ast_to_lean(Ge(Var("x"), Num(2))) == "x ≥ 2"

    assert ast_to_lean(ODE("A_1", BinOp(Var("k"), "*", Var("A_1")))) is None

    # Same AST from different surface spellings produces the same Lean text.
    latex_node, _ = _assert_ok(r"\frac{a}{b} = c")
    slash_node, _ = _assert_ok("a / b = c")
    assert repr(latex_node) == repr(slash_node)
    assert ast_to_lean(latex_node) == ast_to_lean(slash_node) == "(a / b) = c"

    unsupported_nodes = [
        None,
        Forall("x", Var("x")),
        Exists("x", Var("x")),
        Imp(Var("a"), Var("b")),
        BinOp(Var("a"), "%", Var("b")),
        ODE("A-B", Var("x")),
        ASTNode(),
    ]
    for node in unsupported_nodes:
        assert ast_to_lean(node) is None


def test_strict_parser_accepts_complete_ode_and_rejects_malformed_ode():
    node, free_vars = _assert_ok("dA_1/dt = -k * A_1")
    assert isinstance(node, ODE)
    assert node.var == "A_1"
    assert repr(node.rhs) == "BinOp(Neg(Var('k')), '*', Var('A_1'))"
    assert ast_to_lean(node) is None
    assert free_vars == ["A_1", "k"]
    consequence = ode_to_lean_consequence(node)
    assert consequence == {
        "state": "A_1",
        "scalar_vars": ["k"],
        "division_vars": [],
        "rhs_lean": "((-k) * (A_1 t))",
        "hypothesis": "HasDerivAt A_1 ((-k) * (A_1 t)) t",
        "goal": "deriv A_1 t = ((-k) * (A_1 t))",
    }

    _assert_fail_closed("dA_1/dt =", "malformed ODE")


def test_ode_consequence_rejects_binder_name_collisions_fail_closed():
    for source in ("dODE/dt = 1 / ODE", "dA/dt = 1 / A + hA"):
        ode, _ = parse_ode(source)
        assert ode is not None
        assert ode_to_lean_consequence(ode) is None
        _assert_fail_closed(source, "unsupported ODE")


def test_strict_parser_fails_closed_on_malformed_and_unbalanced_input():
    cases = [
        ("", "empty input"),
        ("   ", "empty input"),
        ("(a+b = 1", "unbalanced delimiter"),
        ("a = (b + c", "unbalanced delimiter"),
        ("a = b)", "unbalanced delimiter"),
        (r"\frac{a}{b = c", "unbalanced delimiter"),
        ("a^{2 = b", "unbalanced delimiter"),
        ("a + = b", "malformed"),
        ("a / = b", "malformed"),
        ("a =", "missing right-hand side"),
        ("= b", "missing left-hand side"),
        ("a = b = c", "multiple relation"),
        ("a + b", "bare expression"),
        ("2ab", "bare expression"),
        ("a % b = c", "malformed"),
        (r"\frac a b = c", "malformed LaTeX macro usage"),
    ]
    for source, expected in cases:
        _assert_fail_closed(source, expected)


def test_existing_public_parser_helpers_remain_compatible():
    node, free_vars = parse_equation("x + y = z")
    assert repr(node) == "Eq(BinOp(Var('x'), '+', Var('y')), Var('z'))"
    assert free_vars == ["x", "y", "z"]

    ode, ode_vars = parse_ode("dA_1/dt = -k * A_1")
    assert isinstance(ode, ODE)
    assert ast_to_lean(ode) is None
    assert ode_vars == ["A_1", "k"]


def test_documentation_truth_pins_canonical_ast_and_macro_vocabulary():
    from pathlib import Path as _Path
    from parser import SUPPORTED_MACROS
    readme = _Path("README.md").read_text(encoding="utf-8")
    lower = readme.lower()
    assert "canonical ast" in lower
    assert "SUPPORTED_MACROS" in readme
    assert "fail closed" in lower
    assert "unknown macro" in lower
    assert "not an arbitrary latex" in lower or "does not\nnot claim arbitrary latex" in lower
    summary = _Path("IMPLEMENTATION_SUMMARY.md").read_text(encoding="utf-8")
    assert "interpolates the statement *as written*" not in summary
    assert "canonical AST printer" in summary
    assert "SUPPORTED_MACROS" in summary
    plan = _Path("IMPLEMENTATION_PLAN.md").read_text(encoding="utf-8")
    assert "Historical baseline issue (resolved in current code)" in plan
    assert r"\frac" in SUPPORTED_MACROS and r"\cdot" in SUPPORTED_MACROS
    assert r"\le" in SUPPORTED_MACROS and r"\leq" in SUPPORTED_MACROS
    assert r"\lt" in SUPPORTED_MACROS and r"\gt" in SUPPORTED_MACROS


def test_core_scope_removed_downstream_exports():
    import json as _json
    from pathlib import Path as _Path
    scope = _json.loads(_Path("CORE_SCOPE.json").read_text(encoding="utf-8"))
    for mod in ("parser.py", "agentic_pipeline.py", "axiom_audit.py",
                "claim_binding.py", "artifact_guard.py"):
        assert mod in scope["core_modules"]
    assert "test_semantic_closure.py" in scope["core_tests"]
    assert "test_semantic_binding.py" in scope["core_tests"]
    removed = set(scope["removed_downstream_exports"])
    for name in ("AureliusExport.lean", "VeriTrialExport.lean",
                 "DriftExport.lean", "EmergentiaExport.lean",
                 "Compartmental.lean", "verify_pbpk_lemmas.py",
                 "scripts/check_aurelius_export.py",
                 "scripts/check_fin14_exports.py"):
        assert name in removed
        assert not _Path(name).exists(), name
    assert "quarantined_downstream_exports" not in scope
    assert scope["required_model"] == "opencode-go/deepseek-v4.1-flash"


def test_implicit_multiplication_matches_explicit_product_canonical_ast():
    node, free_vars = _assert_ok("2ab = c")
    explicit, explicit_vars = _assert_ok("2 * a * b = c")
    assert repr(node) == repr(explicit)
    assert "Var('ab')" not in repr(node)
    assert canonical_form(node) == canonical_form(explicit)
    assert ast_to_lean(node) == "((2 * a) * b) = c"
    assert free_vars == explicit_vars == ["a", "b", "c"]


def test_qualified_application_is_not_multiplication_in_canonical_form():
    app_node, app_vars = _assert_ok("Nat.succ 0 = 1")
    assert isinstance(app_node.left, QualifiedApp)
    assert repr(app_node.left) == "QualifiedApp('Nat.succ', Num(0))"
    assert app_vars == ["Nat.succ"]
    assert ast_to_lean(app_node) == "Nat.succ 0 = 1"

    product_node, _ = _assert_ok("Nat.succ * 0 = 1")
    assert isinstance(product_node.left, BinOp)
    assert ast_to_lean(product_node) == "(Nat.succ * 0) = 1"
    assert canonical_form(app_node) != canonical_form(product_node)


def test_parser_docstrings_present_for_all_documented_objects():
    import parser

    assert parser.__doc__ and parser.__doc__.strip()
    documented_names = [
        "ASTNode",
        "Num",
        "Var",
        "QualifiedApp",
        "Neg",
        "BinOp",
        "Eq",
        "Ne",
        "Lt",
        "Le",
        "Gt",
        "Ge",
        "ODE",
        "Forall",
        "Exists",
        "Imp",
        "_expand_frac_braces",
        "_expand_braced_scripts",
        "_expand_latex_structures",
        "expand_latex_macros",
        "normalize_implicit_multiplication_expression",
        "_tokenize_checked",
        "tokenize",
        "_is_identifier_token",
        "normalize_implicit_multiplication",
        "parse_expression",
        "parse_term",
        "parse_factor",
        "parse_primary",
        "_parse_side",
        "parse_equation",
        "parse_ode",
        "ast_to_lean",
        "_unsupported_latex_macro",
        "_unbalanced_delimiter_error",
        "_strict_parse_expression_text",
        "parse_statement_strict",
        "is_ode",
        "involves_derivative",
        "extract_free_variables",
        "contains_op",
        "is_inequality",
        "has_numeric_ops",
        "has_polynomial_structure",
        "has_numeric_literal",
        "_is_derivative_head",
        "_is_time_variable",
        "_is_derivative_division",
        "is_derivative",
        "find_division_variables",
        "_collect_vars",
        "has_rational_structure",
        "extract_positivity_hypotheses",
        "has_flow_gradient_structure",
        "is_positivity",
        "is_nonneg_product",
        "is_linear_conservation",
        "is_matrix_entry_equality",
        "is_discrete_step_conservation",
        "parse",
        "ast_to_latex",
        "canonical_form",
        "_is_identity",
        "_is_numeric_only",
        "is_numeric_equality",
        "statement_kind",
    ]
    for name in documented_names:
        docstring = getattr(parser, name).__doc__
        assert isinstance(docstring, str) and docstring.strip(), (
            f"missing docstring for parser.{name}"
        )


def test_parse_expression_reports_default_result_fields():
    cases = [
        ("x", ["x"], "x"),
        ("2 + 3", [], "2 + 3"),
        ("  x  ", ["x"], "x"),
    ]
    for expression, expected_free, expected_normalized in cases:
        result = parse(expression)
        _assert_parse_result_shape(result)
        assert result["type"] == "expression"
        assert result["left"] is None
        assert result["right"] is None
        assert result["relation"] is None
        assert result["ode"] is None
        assert result["free_variables"] == expected_free
        assert result["normalized"] == expected_normalized


def test_parse_equation_reports_equation_fields():
    result = parse("x + 1 = 2")
    _assert_parse_result_shape(result)
    assert result["type"] == "equation"
    assert result["relation"] == "="
    assert result["left"] is not None
    assert result["right"] is not None
    assert repr(result["left"]) == "BinOp(Var('x'), '+', Num(1))"
    assert repr(result["right"]) == "Num(2)"
    assert ast_to_lean(result["left"]) == "(x + 1)"
    assert ast_to_lean(result["right"]) == "2"
    assert result["ode"] is None
    assert result["free_variables"] == ["x"]
    assert result["normalized"] == "x + 1 = 2"


def test_parse_inequalities_report_type_relation_and_operands():
    cases = [
        ("x != y", "!="),
        ("x < y", "<"),
        ("x <= y", "<="),
        ("x > y", ">"),
        ("x >= y", ">="),
    ]
    for expression, expected_relation in cases:
        result = parse(expression)
        _assert_parse_result_shape(result)
        assert result["type"] == "inequality"
        assert result["relation"] == expected_relation
        assert result["left"] is not None
        assert result["right"] is not None
        assert repr(result["left"]) == "Var('x')"
        assert repr(result["right"]) == "Var('y')"
        assert result["ode"] is None
        assert result["free_variables"] == ["x", "y"]
        assert result["normalized"] == expression


def test_parse_fallback_classifies_malformed_inequalities():
    cases = [
        ("x != ", "!="),
        ("x >= ", ">="),
        ("x <= ", "<="),
        ("x < ", "<"),
        ("x > ", ">"),
    ]
    for expression, expected_relation in cases:
        result = parse(expression)
        _assert_parse_result_shape(result)
        assert result["type"] == "inequality"
        assert result["relation"] == expected_relation
        assert result["left"] is None
        assert result["right"] is None
        assert result["ode"] is None
        assert result["free_variables"] == ["x"]
        assert result["normalized"] == expression.strip()


def test_parse_ode_reports_ode_fields_and_normalized_statement():
    result = parse("dA/dt = 2 * A")
    _assert_parse_result_shape(result)
    assert result["type"] == "ode"
    assert isinstance(result["ode"], ODE)
    assert repr(result["ode"]) == "ODE('A', BinOp(Num(2), '*', Var('A')))"
    assert result["relation"] == "="
    assert result["free_variables"] == ["A"]
    assert result["normalized"] == "dA/dt = 2 * A"

    edge = parse("d _x/dt = 2 * A")
    _assert_parse_result_shape(edge)
    assert edge["type"] == "ode"
    assert isinstance(edge["ode"], ODE)
    assert edge["ode"].var == "_x"
    assert edge["relation"] == "="
    assert edge["free_variables"] == ["A"]
    assert edge["normalized"] == "d _x/dt = 2 * A"


def test_parse_primary_default_position_and_negative_numeric_tokens():
    node, pos = parse_primary(["5"])
    assert isinstance(node, Num)
    assert node.value == 5
    assert pos == 1

    node, pos = parse_primary(["x"])
    assert isinstance(node, Var)
    assert node.name == "x"
    assert pos == 1

    node, pos = parse_primary(["-7"], 0)
    assert isinstance(node, Num)
    assert node.value == -7
    assert repr(node) == "Num(-7)"
    assert pos == 1

    node, free_vars, error = parse_statement_strict("-1 + 1 = 0")
    assert error is None
    assert node is not None
    assert free_vars == []
    assert ast_to_lean(node) == "((-1) + 1) = 0"


def test_parse_primary_qualified_application_and_plain_identifier_boundary():
    node, pos = parse_primary(["Nat.succ", "0"], 0)
    assert isinstance(node, QualifiedApp)
    assert node.func == "Nat.succ"
    assert isinstance(node.arg, Num)
    assert node.arg.value == 0
    assert repr(node) == "QualifiedApp('Nat.succ', Num(0))"
    assert pos == 2

    node, free_vars, error = parse_statement_strict("Nat.succ 0 = 1")
    assert error is None
    assert node is not None
    assert free_vars == ["Nat.succ"]
    assert ast_to_lean(node) == "Nat.succ 0 = 1"
    assert canonical_form(node) == "((Nat.succ 0)=1)"

    node, pos = parse_primary(["x", "0"], 0)
    assert isinstance(node, Var)
    assert node.name == "x"
    assert repr(node) == "Var('x')"
    assert pos == 1


def test_parse_primary_unary_minus_branches_and_consumption():
    node, pos = parse_primary(["-", "-3"], 0)
    assert isinstance(node, Neg)
    assert isinstance(node.expr, Num)
    assert node.expr.value == -3
    assert repr(node) == "Neg(Num(-3))"
    assert pos == 2

    node, pos = parse_primary(["-", "x"], 0)
    assert isinstance(node, Neg)
    assert isinstance(node.expr, Var)
    assert node.expr.name == "x"
    assert repr(node) == "Neg(Var('x'))"
    assert pos == 2

    node, pos = parse_primary(["-", "(", "x", ")"], 0)
    assert isinstance(node, Neg)
    assert isinstance(node.expr, Var)
    assert node.expr.name == "x"
    assert repr(node) == "Neg(Var('x'))"
    assert pos == 4

    node, pos = parse_primary(["-", "7"], 0)
    assert isinstance(node, Neg)
    assert isinstance(node.expr, Num)
    assert node.expr.value == 7
    assert repr(node) == "Neg(Num(7))"
    assert pos == 2

    assert parse_primary(["-", "+3"], 0) == (None, 1)
    assert parse_primary(["-", "-x"], 0) == (None, 1)
    assert parse_primary(["-", "-"], 0) == (None, 1)


def test_nested_fraction_expansion_preserves_operand_order():
    cases = {
        r"\frac{a+\frac{b}{c}}{d} = e": "((a + (b / c)) / d) = e",
        r"\frac{\frac{a}{b}}{c} = d": "((a / b) / c) = d",
    }
    for source, expected_lean in cases.items():
        node, _ = _assert_ok(source)
        assert ast_to_lean(node) == expected_lean


def test_strict_parse_expression_text_reports_exact_unexpected_token():
    assert _strict_parse_expression_text("x + )") == (
        None,
        "malformed expression: unexpected token ')'",
    )
    assert _strict_parse_expression_text("+ x") == (
        None,
        "malformed expression: unexpected token 'x'",
    )


def test_backward_compatible_aliases_are_same_objects_and_behave_identically():
    import parser

    assert parser.has_compartmental_structure is parser.has_flow_gradient_structure
    assert parser.is_metzler_positivity is parser.is_positivity
    assert parser.is_boundary_flow_positivity is parser.is_nonneg_product

    flow_node, _ = parse_equation("Q * (C_a - C_b / K) = R")
    assert flow_node is not None
    assert parser.has_flow_gradient_structure(flow_node) is True
    assert parser.has_compartmental_structure(flow_node) is True
    assert parser.has_compartmental_structure(flow_node) == (
        parser.has_flow_gradient_structure(flow_node)
    )

    positivity_node, _ = parse_equation("x / (K + C) > 0")
    assert positivity_node is not None
    assert parser.is_positivity(positivity_node) is True
    assert parser.is_metzler_positivity(positivity_node) is True
    assert parser.is_metzler_positivity(positivity_node) == (
        parser.is_positivity(positivity_node)
    )

    nonneg_node, _ = parse_equation("a * b / c >= 0")
    assert nonneg_node is not None
    assert parser.is_nonneg_product(nonneg_node) is True
    assert parser.is_boundary_flow_positivity(nonneg_node) is True
    assert parser.is_boundary_flow_positivity(nonneg_node) == (
        parser.is_nonneg_product(nonneg_node)
    )

    for checker in (
        parser.has_compartmental_structure,
        parser.has_flow_gradient_structure,
        parser.is_metzler_positivity,
        parser.is_positivity,
        parser.is_boundary_flow_positivity,
        parser.is_nonneg_product,
    ):
        assert checker(None) is False


def test_main_demo_block_prints_all_samples_labels_types_and_separators():
    import subprocess
    import sys
    from pathlib import Path

    proc = subprocess.run(
        [sys.executable, "parser.py"],
        cwd=Path(__file__).resolve().parent,
        capture_output=True,
        text=True,
        timeout=5,
        shell=False,
    )
    assert proc.returncode == 0, proc.stderr
    stdout = proc.stdout

    demo_inputs = [
        "0 = 0",
        "x + 0 = x",
        "(a+b)^2 = a^2 + 2ab + b^2",
        "-1 + 1 = 0",
        "x < x + 1",
        "Nat.succ 0 = 1",
    ]
    for source in demo_inputs:
        assert f"Input: {source!r}" in stdout

    for label in ("  Type:", "  Free vars:", "  Relation:", "  Normalized:"):
        assert stdout.count(label) >= 6

    assert stdout.count("\n\n") >= 6
    assert stdout.count("  Type: equation") == 5
    assert stdout.count("  Type: inequality") == 1

    import parser

    assert parser.statement_kind("0 = 0") == "identity"
    assert parser.statement_kind("x + 0 = x") == "equality"
    assert parser.statement_kind("x < x + 1") == "inequality"
    assert parser.parse("x + 1")["type"] == "expression"


def test_statement_kind_other_fallback_is_reached_structurally():
    import parser

    assert parser.statement_kind("not_a_statement @") == "other"
    orig = parser.parse_equation
    parser.parse_equation = lambda latex: (parser.Forall("x", parser.Num(1)), [])
    try:
        assert parser.statement_kind("ignored") == "other"
    finally:
        parser.parse_equation = orig


def test_normalize_implicit_multiplication_expression_rewrites_directly():
    assert normalize_implicit_multiplication_expression("(a)2") == "(a) * 2"
    assert normalize_implicit_multiplication_expression("(a)b") == "(a) * b"
    assert normalize_implicit_multiplication_expression("a(b)") == "a * (b)"
    assert normalize_implicit_multiplication_expression("(a)(b)") == "(a) * (b)"
    assert normalize_implicit_multiplication_expression("2(a)") == "2 * (a)"
    assert normalize_implicit_multiplication_expression("3xyz") == "3 * x * y * z"
    assert normalize_implicit_multiplication_expression("2a") == "2 * a"
    assert normalize_implicit_multiplication_expression("ab") == "a * b"


def test_collect_vars_visits_every_supported_ast_shape():
    import parser
    from parser import BinOp, Eq, Neg, Num, QualifiedApp, Var

    result = set()
    parser._collect_vars(BinOp(Var("a"), "*", Var("b")), result)
    assert result == {"a", "b"}

    result = set()
    parser._collect_vars(Neg(Var("c")), result)
    assert result == {"c"}

    result = set()
    parser._collect_vars(QualifiedApp("Nat.succ", Var("x")), result)
    assert result == {"Nat.succ", "x"}

    result = set()
    parser._collect_vars(Eq(Var("l"), Var("r")), result)
    assert result == {"l", "r"}

    result = set()
    parser._collect_vars(BinOp(Num(2), "+", Neg(Num(3))), result)
    assert result == set()


def test_find_division_variables_visits_every_supported_ast_shape():
    import parser
    from parser import BinOp, Eq, Neg, Num, QualifiedApp, Var

    result = parser.find_division_variables(
        BinOp(
            BinOp(Var("x"), "/", Var("d")),
            "+",
            BinOp(Var("y"), "/", Var("e")),
        )
    )
    assert result == {"d", "e"}

    result = parser.find_division_variables(
        Neg(BinOp(Var("a"), "/", Var("b")))
    )
    assert result == {"b"}

    result = parser.find_division_variables(
        QualifiedApp("Nat.succ", BinOp(Var("a"), "/", Var("b")))
    )
    assert result == {"b"}

    result = parser.find_division_variables(
        Eq(
            BinOp(Var("a"), "/", Var("b")),
            BinOp(Var("c"), "/", Var("d")),
        )
    )
    assert result == {"b", "d"}

    result = parser.find_division_variables(
        BinOp(Var("x"), "/", BinOp(Var("a"), "*", Var("b")))
    )
    assert result == {"a", "b"}

    result = parser.find_division_variables(
        BinOp(Var("x"), "/", Num(2))
    )
    assert result == set()


def test_unsupported_latex_macro_scans_backslashes_and_reports_exact_errors():
    import parser

    assert parser._unsupported_latex_macro(r"a\sqrt") == (
        r"unsupported LaTeX macro '\\sqrt'"
    )
    assert parser._unsupported_latex_macro(r"\a") == (
        r"unsupported LaTeX macro '\\a'"
    )
    assert parser._unsupported_latex_macro(r"\a+") == (
        r"unsupported LaTeX macro '\\a'"
    )
    assert parser._unsupported_latex_macro(r"\ab c") == (
        r"unsupported LaTeX macro '\\ab'"
    )
    assert parser._unsupported_latex_macro(r"\ab") == (
        r"unsupported LaTeX macro '\\ab'"
    )
    assert parser._unsupported_latex_macro(r"\sqrt") == (
        r"unsupported LaTeX macro '\\sqrt'"
    )
    assert parser._unsupported_latex_macro(r"\alpha") == (
        r"unsupported LaTeX macro '\\alpha'"
    )
    assert parser._unsupported_latex_macro(r"\frac{a}{b}") is None
    assert parser._unsupported_latex_macro("abc\\") == (
        "malformed LaTeX macro: trailing backslash with no macro name"
    )


def test_parse_statement_strict_reports_lhs_and_rhs_error_prefixes():
    assert parse_statement_strict("x + = y")[2].startswith(
        "malformed left-hand side:"
    )
    assert parse_statement_strict("x = y +")[2].startswith(
        "malformed right-hand side:"
    )


def test_is_discrete_step_conservation_requires_dt_sum_or_index_terms():
    import parser

    per_index_lhs = BinOp(Var("y_i"), "+", BinOp(Var("dt"), "*", Var("f_i")))
    assert parser.is_discrete_step_conservation(
        Eq(per_index_lhs, per_index_lhs)
    ) is True
    assert parser.is_discrete_step_conservation(
        Eq(BinOp(Var("y_i"), "+", Var("dt")), Var("dt"))
    ) is False
    assert parser.is_discrete_step_conservation(
        Eq(BinOp(Var("f_i"), "+", Var("dt")), Var("dt"))
    ) is False
    assert parser.is_discrete_step_conservation(
        Eq(BinOp(Var("sum"), "+", Var("dt")), Var("dt"))
    ) is True
    assert parser.is_discrete_step_conservation(
        Eq(
            BinOp(Var("d"), "*", BinOp(Var("t"), "+", Var("sum"))),
            BinOp(Var("d"), "*", Var("t")),
        )
    ) is True


def test_extract_free_variables_visits_qualified_app_and_ne_operands():
    import parser

    assert parser.extract_free_variables(
        QualifiedApp("Nat.succ", Var("x"))
    ) == ["Nat.succ", "x"]
    assert parser.extract_free_variables(
        Ne(Var("a"), Var("b"))
    ) == ["a", "b"]


def test_has_rational_structure_symbolic_and_nested_products():
    rational = BinOp(
        Var("V"),
        "*",
        BinOp(Var("C"), "/", BinOp(Var("K"), "+", Var("C"))),
    )
    assert has_rational_structure(rational) is True
    assert has_rational_structure(
        BinOp(Var("V"), "*", BinOp(Var("C"), "/", Num(2)))
    ) is False
    assert has_rational_structure(BinOp(Var("x"), "/", Var("y"))) is True
    assert has_rational_structure(BinOp(Var("x"), "*", Var("y"))) is False


def test_has_numeric_ops_detects_plus_and_times():
    import parser

    assert parser.has_numeric_ops(BinOp(Var("x"), "+", Var("y"))) is True
    assert parser.has_numeric_ops(BinOp(Var("x"), "-", Var("y"))) is False
    assert parser.has_numeric_ops(BinOp(Var("x"), "*", Var("y"))) is True


def test_is_linear_conservation_operator_and_shape_boundaries():
    import parser

    for op in ("+", "-", "*", "/"):
        assert parser.is_linear_conservation(
            Eq(BinOp(Var("x"), op, Var("y")), Num(0))
        ) is True
    assert parser.is_linear_conservation(
        Eq(BinOp(Var("x"), "^", Var("y")), Num(0))
    ) is False
    assert parser.is_linear_conservation(
        BinOp(Var("x"), "+", Var("y"))
    ) is False


def test_strict_parse_expression_text_reports_vocabulary_and_trailing_errors():
    assert _strict_parse_expression_text("x @") == (
        None,
        "malformed expression: contains characters outside the supported "
        "vocabulary in 'x @'",
    )
    assert _strict_parse_expression_text("x = y") == (
        None,
        "unexpected trailing tokens: '= y'",
    )


def test_unbalanced_delimiter_error_reports_missing_closing_delimiter():
    import parser

    assert parser._unbalanced_delimiter_error("(x") == (
        "unbalanced delimiter '(': missing closing delimiter"
    )


def test_matrix_entry_equality_requires_shared_support():
    import parser

    assert parser.is_matrix_entry_equality(Eq(Var("a"), Var("b"))) is False


def test_positivity_and_nonneg_product_accept_both_orientations():
    import parser

    division = BinOp(Var("a"), "/", Var("b"))
    product_with_division = BinOp(
        Var("a"), "*", BinOp(Var("c"), "/", Var("d"))
    )
    assert parser.is_positivity(Gt(division, Num(0))) is True
    assert parser.is_positivity(Lt(Num(0), division)) is True
    assert parser.is_nonneg_product(
        Ge(product_with_division, Num(0))
    ) is True
    assert parser.is_nonneg_product(
        Le(Num(0), product_with_division)
    ) is True


def test_expand_frac_braces_stops_after_eight_iterations():
    s = r"\frac{a}{b}"
    for i in range(8):
        s = r"\frac{" + s + "}{b" + str(i + 1) + "}"
    assert r"\frac" in _expand_frac_braces(s)


def test_expand_latex_structures_stops_after_eight_iterations():
    s = "x"
    for _ in range(70):
        s = "a^{" + s + "}"
    result = _expand_latex_structures(s)
    assert "^{" in result


def test_implicit_multiplication_string_literal_survivors():
    assert normalize_implicit_multiplication_expression("12xyz") == "12 * x * y * z"
    assert normalize_implicit_multiplication_expression("3xyz") == "3 * x * y * z"
    assert normalize_implicit_multiplication([")", "("]) == [")", "*", "("]
    assert normalize_implicit_multiplication(["2", "("]) == ["2", "*", "("]
    assert normalize_implicit_multiplication(["+2", "x"]) == ["+2", "x"]
    assert normalize_implicit_multiplication(["-2", "x"]) == ["-2", "*", "x"]


def test_parse_term_and_parse_factor_default_position_is_zero():
    term_node, term_pos = parse_term(["x"])
    assert isinstance(term_node, Var) and term_node.name == "x"
    assert term_pos == 1
    factor_node, factor_pos = parse_factor(["x"])
    assert isinstance(factor_node, Var) and factor_node.name == "x"
    assert factor_pos == 1


def test_parse_statement_strict_residual_macro_messages_and_fallback():
    assert parse_statement_strict(r"\frac{a} = b")[2] == (
        r"malformed LaTeX macro usage '\\frac'"
    )
    assert parse_statement_strict(r"a = \frac{b}")[2] == (
        r"malformed LaTeX macro usage '\\frac'"
    )
    import parser

    original_search = parser.re.search
    try:
        parser.re.search = lambda *args, **kwargs: None
        assert parse_statement_strict(r"\frac{a} = b")[2] == (
            r"malformed LaTeX macro usage '\\'"
        )
    finally:
        parser.re.search = original_search


def test_is_discrete_step_conservation_dt_spellings_and_nested_eq_guard():
    assert is_discrete_step_conservation(
        Eq(BinOp(Var("sum"), "+", Var("dt")), Var("dt"))
    ) is True
    assert is_discrete_step_conservation(
        Eq(
            BinOp(Var("d"), "*", BinOp(Var("t"), "+", Var("sum"))),
            BinOp(Var("d"), "*", Var("t")),
        )
    ) is True
    assert is_discrete_step_conservation(
        Eq(BinOp(Var("sum"), "+", Var("x")), Var("y"))
    ) is False
    assert is_discrete_step_conservation(
        Eq(Eq(Var("a"), Var("b")), Var("c"))
    ) is False


def test_has_flow_gradient_structure_accepts_minus_and_plus_rhs():
    minus_node = BinOp(
        Var("Q"),
        "*",
        BinOp(Var("C_a"), "-", BinOp(Var("C_b"), "/", Var("K"))),
    )
    plus_node = BinOp(
        Var("Q"),
        "*",
        BinOp(Var("C_a"), "+", BinOp(Var("C_b"), "/", Var("K"))),
    )
    assert has_flow_gradient_structure(minus_node) is True
    assert has_flow_gradient_structure(plus_node) is True
