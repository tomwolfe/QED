"""Small formula parser for MVP arithmetic expressions.

The parser is DOMAIN-AGNOSTIC: it knows about arithmetic, not about any
application domain.  The examples in the docstrings below therefore use
neutral placeholder names (``k_rate``, ``dA_1``, ``V * C / (K + C)``) and
never application-specific vocabulary -- an organ, an enzyme or a model's
parameter names.  A domain word leaking into this module by accident would be caught by
the repository's executable tests.
"""
import re
from typing import List, Optional, Tuple, Dict, Any, cast
_ODE_RE = re.compile('^\\s*d\\s*([A-Za-z_]\\w*)\\s*/\\s*dt\\s*=\\s*(.*)$', re.DOTALL)

class ASTNode:
    """Base class for AST nodes"""
    pass

class Num(ASTNode):
    """Numeric literal node"""

    def __init__(self, value: int, is_float: bool=False) -> None:
        self.value = value
        self.is_float = is_float

    def __repr__(self) -> str:
        return 'Num(' + str(self.value) + ')'

class Var(ASTNode):
    """Variable node"""

    def __init__(self, name: str) -> None:
        self.name = name

    def __repr__(self) -> str:
        return "Var('" + self.name + "')"

class QualifiedApp(ASTNode):
    """Application of a dotted qualified identifier to one argument.

    The MVP input language normally reads juxtaposition as multiplication,
    but a dotted qualified name followed by an operand is Lean's function
    application spelling (``Nat.succ 0``).  It is represented explicitly so
    the AST printer can emit ``Nat.succ 0`` while an explicit
    ``Nat.succ * 0`` remains a ``BinOp`` product.
    """

    def __init__(self, func: str, arg: ASTNode) -> None:
        self.func = func
        self.arg = arg

    def __repr__(self) -> str:
        return "QualifiedApp('" + self.func + "', " + str(self.arg) + ')'

class Neg(ASTNode):
    """Unary negation node"""

    def __init__(self, expr: ASTNode) -> None:
        self.expr = expr

    def __repr__(self) -> str:
        return 'Neg(' + str(self.expr) + ')'

class BinOp(ASTNode):
    """Binary operation node"""

    def __init__(self, left: ASTNode, op: str, right: ASTNode) -> None:
        self.left = left
        self.op = op
        self.right = right

    def __repr__(self) -> str:
        return 'BinOp(' + str(self.left) + ", '" + self.op + "', " + str(self.right) + ')'

class Eq(ASTNode):
    """Equality node"""

    def __init__(self, left: ASTNode, right: ASTNode) -> None:
        self.left = left
        self.right = right

    def __repr__(self) -> str:
        return 'Eq(' + str(self.left) + ', ' + str(self.right) + ')'

class Ne(ASTNode):
    """Inequality/Not-equal node"""

    def __init__(self, left: ASTNode, right: ASTNode) -> None:
        self.left = left
        self.right = right

    def __repr__(self) -> str:
        return 'Ne(' + str(self.left) + ', ' + str(self.right) + ')'

class Lt(ASTNode):
    """Less-than node"""

    def __init__(self, left: ASTNode, right: ASTNode) -> None:
        self.left = left
        self.right = right

    def __repr__(self) -> str:
        return 'Lt(' + str(self.left) + ', ' + str(self.right) + ')'

class Le(ASTNode):
    """Less-or-equal node"""

    def __init__(self, left: ASTNode, right: ASTNode) -> None:
        self.left = left
        self.right = right

    def __repr__(self) -> str:
        return 'Le(' + str(self.left) + ', ' + str(self.right) + ')'

class Gt(ASTNode):
    """Greater-than node"""

    def __init__(self, left: ASTNode, right: ASTNode) -> None:
        self.left = left
        self.right = right

    def __repr__(self) -> str:
        return 'Gt(' + str(self.left) + ', ' + str(self.right) + ')'

class Ge(ASTNode):
    """Greater-or-equal node"""

    def __init__(self, left: ASTNode, right: ASTNode) -> None:
        self.left = left
        self.right = right

    def __repr__(self) -> str:
        return 'Ge(' + str(self.left) + ', ' + str(self.right) + ')'

class ODE(ASTNode):
    """Ordinary differential equation node: d<var>/dt = <rhs>.

    Represents a time derivative statement where ``var`` is the name of the
    differentiated quantity (e.g. ``A_1``) and ``rhs`` is the AST of the
    right-hand side expression. This is the canonical form produced when
    parsing ODEs such as ``dA_1/dt = -k * A_1``.
    """

    def __init__(self, var: str, rhs: ASTNode) -> None:
        self.var = var
        self.rhs = rhs

    def __repr__(self) -> str:
        return "ODE('" + self.var + "', " + str(self.rhs) + ')'

class Forall(ASTNode):
    """Forall quantifier node"""

    def __init__(self, var: str, body: ASTNode) -> None:
        self.var = var
        self.body = body

    def __repr__(self) -> str:
        return "Forall('" + self.var + "', " + str(self.body) + ')'

class Exists(ASTNode):
    """Exists quantifier node"""

    def __init__(self, var: str, body: ASTNode) -> None:
        self.var = var
        self.body = body

    def __repr__(self) -> str:
        return "Exists('" + self.var + "', " + str(self.body) + ')'

class Imp(ASTNode):
    """Implication node"""

    def __init__(self, left: ASTNode, right: ASTNode) -> None:
        self.left = left
        self.right = right

    def __repr__(self) -> str:
        return 'Imp(' + str(self.left) + ', ' + str(self.right) + ')'

# Characters that may occur inside an identifier ("word").  Every implicit
# multiplication rule below must fire only at *word boundaries*: without the
# lookbehind/lookahead on this class, multi-character names are shredded
# (``k_rate`` -> ``k * _rate``, ``A_1ab`` -> ``A_1 * a * b``,
# ``a_bc`` -> ``a_b * c``), which silently changes the parsed statement.
# The backslash keeps unexpanded LaTeX macros (``\alpha``) from being split
# into letter pairs.
_WORD = r'A-Za-z0-9_\\'

# A LaTeX control word (backslash + letters) ends at the first non-letter.
# Every control-word expansion below must enforce that: without the boundary
# a longer control word is truncated and its tail leaks into the statement as
# an identifier (``\cdotp`` -> ``*p``, i.e. the variable ``p``;
# ``\divide`` -> ``/ide``; ``\neqq`` -> ``!=q``).  The tail then reaches
# Lean as part of a *different* statement, so the boundary is what makes an
# unsupported control word fail closed instead of silently mutating the
# statement.
_LATEX_CTRL_END = r'(?![A-Za-z])'


def _expand_frac_braces(expr: str) -> str:
    """Rewrite braced ``\\frac{num}{den}`` into ``((num) / (den))``.

    Parentheses preserve the grouping the fraction denotes, so the generic
    expression grammar can consume the result.  The whole fraction is
    wrapped, not just its two sides: a fraction is ONE operand, so
    ``\\frac{a}{b}^2`` has to be ``((a) / (b)) ^ 2`` and not
    ``(a) / (b) ^ 2`` -- the latter is a different statement.
    """
    result = expr
    for _ in range(8):  # bounded: nested fractions converge quickly
        match = re.search(r'\\frac\s*\{([^{}]*)\}\s*\{([^{}]*)\}', result)
        if not match:
            break
        numerator, denominator = match.group(1), match.group(2)
        replacement = '((' + numerator + ') / (' + denominator + '))'
        result = result[:match.start()] + replacement + result[match.end():]
    return result


def _expand_braced_scripts(expr: str) -> str:
    """Rewrite braced ``^{...}`` / ``_{...}`` into the plain operator vocabulary.

    ``a^{2}`` -> ``a^(2)``: the braces become real parentheses, so the
    grouping the power denotes survives (``a^{b+c}`` must stay ``a^(b+c)``
    and not degrade into ``(a^b)+c``).

    ``x_{1}`` -> ``x_1``: a subscript is part of the *name*, not an
    operator, so only the braces are dropped.

    Two kinds of subscript are deliberately left alone so the tokenizer
    refuses them instead of merging two names or re-reading a group as a
    product: a subscript whose content is not a name tail (``a_{i,j}``,
    ``a_{i-1}``) and a subscript followed by more name characters
    (``a_{i}j``).
    """
    result = expr
    for _ in range(8):  # bounded: nested scripts converge quickly
        new_result = re.sub(r'\^\{([^{}]*)\}', r'^(\1)', result)
        new_result = re.sub(
            r'_\{([A-Za-z0-9_]+)\}(?![A-Za-z0-9_])', r'_\1', new_result)
        if new_result == result:
            break
        result = new_result
    return result


def _expand_latex_structures(expr: str) -> str:
    """Expand braced fractions and braced scripts until the text is stable.

    The two rewrites feed each other (``\\frac{a_{1}}{b}`` only becomes a
    fraction once its subscript is unwrapped; ``a^{\\frac{b}{c}}`` only
    becomes a power once its fraction is unwrapped), so they are applied
    together until nothing changes.
    """
    result = expr
    for _ in range(8):  # bounded: nested constructs converge quickly
        new_result = _expand_frac_braces(_expand_braced_scripts(result))
        if new_result == result:
            break
        result = new_result
    return result


# The complete declared LaTeX macro vocabulary understood by
# ``expand_latex_macros``.  Unsupported control words are deliberately not
# expanded so callers fail closed rather than silently reading a macro's tail
# as an identifier.
SUPPORTED_MACROS = frozenset({
    r'\frac', r'\dfrac', r'\tfrac',
    r'\left', r'\right',
    r'\cdot', r'\times', r'\div',
    r'\lt', r'\gt', r'\leq', r'\geq', r'\le', r'\ge',
    r'\neq', r'\ne',
    r'\,', r'\;', r'\!', r'\ ',
})


def expand_latex_macros(expr: str) -> str:
    """Expand LaTeX-like macros into the plain operator vocabulary.

    Must run *before* implicit-multiplication normalization, otherwise the
    two-letter macros are shredded by the letter-pair rule
    (``a \\le b`` -> ``['a', 'l', '*', 'e', 'b']``).

    Handles ``\\frac{a}{b}`` (also ``\\dfrac``/``\\tfrac``),
    ``\\cdot``/``\\times``, ``\\div``, ``\\le``/``\\leq``/``\\lt``,
    ``\\ge``/``\\geq``/``\\gt``, ``\\neq``/``\\ne``, ``\\left``/``\\right``,
    braced powers and subscripts (``a^{2}``, ``x_{1}``), thin spaces, and
    the typographic Unicode operators (``×``, ``÷``, ``≤``, ``≥``, ``≠``,
    ``−``).

    A control word ends at the first non-letter, and every control-word
    expansion here enforces that (see ``_LATEX_CTRL_END``): without the
    boundary a longer control word is truncated and its tail leaks into the
    statement as an identifier (``\\cdotp`` -> ``*p``), i.e. a *different*
    statement reaches Lean.

    A macro that is *not* listed here (``\\pm``, ``\\sqrt{}``, greek names)
    is deliberately left in place: the tokenizer then refuses it, so an
    unsupported macro fails closed instead of leaking into the statement as
    the ASCII identifier ``pm``/``sqrt``/``alpha``.
    """
    # ``\dfrac``/``\tfrac`` are the display/text spellings of ``\frac``:
    # same meaning, so they are rewritten before the braced form is read.
    result = re.sub('\\\\(?:d|t)frac' + _LATEX_CTRL_END, '\\\\frac', expr)
    result = _expand_latex_structures(result)
    # Longest macros first: ``\leq`` must win over ``\le``.
    replacements = [
        ('\\\\left' + _LATEX_CTRL_END, ''),
        ('\\\\right' + _LATEX_CTRL_END, ''),
        ('\\\\cdot' + _LATEX_CTRL_END, '*'),
        ('\\\\times' + _LATEX_CTRL_END, '*'),
        ('\\\\div' + _LATEX_CTRL_END, '/'),
        ('\\\\lt' + _LATEX_CTRL_END, '<'),
        ('\\\\gt' + _LATEX_CTRL_END, '>'),
        ('\\\\leq' + _LATEX_CTRL_END, '<='),
        ('\\\\geq' + _LATEX_CTRL_END, '>='),
        ('\\\\le' + _LATEX_CTRL_END, '<='),
        ('\\\\ge' + _LATEX_CTRL_END, '>='),
        ('\\\\neq' + _LATEX_CTRL_END, '!='),
        ('\\\\ne' + _LATEX_CTRL_END, '!='),
        ('\\\\,', ' '),
        ('\\\\;', ' '),
        ('\\\\!', ' '),
        ('\\\\ ', ' '),
        # Typographic Unicode operators (copied from rendered LaTeX).
        ('×', '*'),
        ('÷', '/'),
        ('≤', '<='),
        ('≥', '>='),
        ('≠', '!='),
        ('−', '-'),
    ]
    for pattern, replacement in replacements:
        result = re.sub(pattern, replacement, result)
    return result


def normalize_implicit_multiplication_expression(expr: str) -> str:
    """Normalize implicit multiplication in a raw expression string.

    Handles cases like:
    - '2a' -> '2 * a' (number followed by variable)
    - 'ab' -> 'a * b' (two single-letter variables)
    - 'a2' -> 'a2' (digit suffix belongs to the identifier)
    - '2ab' -> '2 * a * b' (number followed by chain of variables)
    - '3xyz' -> '3 * x * y * z' (number followed by multi-letter chain)
    - '(a+b)2' -> '(a+b) * 2' (paren followed by number)
    - '(a+b)(c+d)' -> '(a+b) * (c+d)' (paren followed by paren)
    - '2(a+b)' -> '2 * (a+b)' (number followed by paren)
    - 'a(b+c)' -> 'a * (b+c)' (variable followed by paren)

    Multi-character names are preserved: the rules only fire at word
    boundaries, so 'k_rate', 'A_1ab', 'a_bc' and 'Nat.succ' are left intact.

    Known ambiguity of the MVP input language: a *standalone* lowercase
    letter pair is always read as a product ('ab' -> 'a * b'), so a bare
    two-letter name such as 'ks' in '(ks + Bs)2' is still read as 'k * s'.
    Write 'k_rate' style names with an underscore, or an explicit ' * '.

    The full contract, from the raw text to the AST the prover sees:

    ==================  ======================  ==========================
    raw text             normalized               AST
    ==================  ======================  ==========================
    '2a'                 '2 * a'                  2 * a
    '2ab'                '2 * a * b'              (2 * a) * b
    '3xyz'               '3 * x * y * z'          ((3 * x) * y) * z
    'ab'                 'a * b'                  a * b
    'a2'                 'a2'                     a2
    'Q3'                 'Q3'                     Q3
    '(a+b)2'             '(a+b) * 2'              (a + b) * 2
    '(a+b)(c+d)'         '(a+b) * (c+d)'          (a + b) * (c + d)
    '2(a+b)'             '2 * (a+b)'              2 * (a + b)
    'a(b+c)'             'a * (b+c)'              a * (b + c)
    'k_rate'             'k_rate'                 k_rate
    'A_1ab'              'A_1ab'                  A_1ab
    'Nat.succ 0'         'Nat.succ 0'             Nat.succ 0 (application)
    '\\frac{a}{b}'       '((a) / (b))'            a / b
    'a^{2}'              'a^(2)'                  a ^ 2
    'x_{1}'              'x_1'                    x_1
    'a \\le b'           'a <= b'                 a <= b (relation)
    'a \\cdotp b'        (unchanged)              rejected (fails closed)
    ==================  ======================  ==========================

    The last row is the point of the word-boundary rules: a *longer* control
    word must not be truncated into an operator plus a stray identifier,
    because that is a different statement from the one the user wrote.  The
    relation row is a relation rather than an expression: a relation
    operator is split off before the expression grammar runs.
    """
    result = expand_latex_macros(expr)
    result = result.replace('**', '^')
    result = re.sub('\\)(\\d)', ') * \\1', result)
    result = re.sub('\\)([a-zA-Z])', ') * \\1', result)
    result = re.sub('\\)\\(', ') * (', result)
    result = re.sub('([a-zA-Z])\\(', '\\1 * (', result)
    result = re.sub('(\\d)\\(', '\\1 * (', result)

    def _split_chain(match: 're.Match[str]') -> str:
        num = match.group(1)
        letters = match.group(2)
        return num + ' * ' + ' * '.join(letters)
    result = re.sub('(?<![' + _WORD + '])(\\d+)([a-z]{2,})(?![a-zA-Z])', _split_chain, result)

    def _split_pair(match: 're.Match[str]') -> str:
        """Split a standalone lowercase letter pair into a product.

        ``dt`` is the EXCEPTION: it is the time variable of a rate-of-change
        term (``dA/dt``), and the generic rule would read it as the product
        ``d * t``.  That shreds the derivative notation before the parser
        ever sees it -- the statement ``dA/dt`` would reach the AST as
        ``(dA / d) * t``, which is not the statement that was written, and
        which no AST-driven policy can recognise as a derivative.
        """
        pair = match.group(0)
        if pair == 'dt':
            return pair
        return f'{pair[0]} * {pair[1]}'

    changed = True
    while changed:
        changed = False
        new_result = re.sub('(?<![' + _WORD + '])(\\d)([a-zA-Z])', '\\1 * \\2', result)
        if new_result != result:
            changed = True
        result = new_result
    # NOTE: a digit suffix belongs to the identifier (``Q3``, ``x1``,
    # ``A2``).  There is deliberately no ``letter -> digit`` implicit-product
    # rule here: stripping the suffix turned ``Q3`` into ``Q * 3`` and made
    # two distinct variables (``Q3``/``Q4``) collide with ``Q``, which is a
    # different equation from the one the user wrote.  Digit *prefixes*
    # (``2a``) are still implicit multiplication via the loop above.
    changed = True
    while changed:
        changed = False
        new_result = re.sub(
            '(?<![' + _WORD + '])([a-z])([a-z])(?![' + _WORD + '])', _split_pair, result)
        if new_result != result:
            changed = True
        result = new_result
    return result


# Token vocabulary.  Everything the parser accepts is listed here; an
# identifier must *start* with a letter (``k_rate``, ``A_1``, ``Nat.succ``).
# Allowing a leading ``_`` let the digit-grouping form ``1_000`` tokenize as
# ``1`` + ``_000`` and reach Lean as the different statement ``1 * _000``.
#
# The multi-character operators must be listed *before* the single-character
# operator class: the regex is an ordered alternation, so ``<=`` after
# ``[+\-*/^=!<>]`` was dead code and ``<=`` tokenized as ``<`` followed by
# ``=`` (two tokens where the vocabulary says one).
_TOKEN_PATTERN = (
    '\n        \\d+                  # integers\n'
    '        | [a-zA-Z]\\w*(?:\\.[a-zA-Z]\\w*)*   # variables/identifiers (dotted like Nat.succ)\n'
    '        | <=|>=|!=            # multi-char operators (before the single-char class)\n'
    '        | [+\\-*/^=!<>]       # operators\n'
    '        | \\(|\\)              # parentheses\n'
)
_TOKEN_RE = re.compile(_TOKEN_PATTERN, re.VERBOSE)


def _tokenize_checked(expr: str) -> Optional[List[str]]:
    """Tokenize *expr*, or return ``None`` if it is not fully covered.

    ``re.findall`` silently skips text it cannot match, so a stray character
    was *deleted* instead of rejected: ``x % y = z`` tokenized to ``x y = z``
    and reached Lean as the different statement ``x * y = z``, and
    ``a \\pm b = c`` reached Lean as ``a * pm * b = c``.  Here whitespace
    between tokens is the only tolerated gap; anything else fails closed.
    """
    tokens: List[str] = []
    cursor = 0
    for match in _TOKEN_RE.finditer(expr):
        if expr[cursor:match.start()].strip():
            return None
        tokens.append(match.group(0))
        cursor = match.end()
    if expr[cursor:].strip():
        return None
    return tokens


def tokenize(expression: str) -> List[str]:
    """Tokenize a mathematical expression string into tokens.

    Implicit multiplication and LaTeX-like macros are normalized first.
    Returns an empty list when the expression is empty or contains a
    character outside the vocabulary above, so every caller fails closed
    rather than building an AST for a statement the user did not write.
    """
    expr = normalize_implicit_multiplication_expression(expression)
    return _tokenize_checked(expr) or []

def _is_identifier_token(token: str) -> bool:
    """Return True if *token* is an identifier (plain, underscored or dotted).

    ``Nat.succ``, ``A_1`` and ``k_rate`` are single operands; the previous
    ``str.isalpha()`` test reported False for all of them, so the adjacency
    rule silently dropped the following token (``Nat.succ 0`` lost its ``0``).
    """
    if not token:
        return False
    if not (token[0].isalpha() or token[0] == '_'):
        return False
    return all((c.isalnum() or c in '_.' for c in token))


def normalize_implicit_multiplication(tokens: List[str]) -> List[str]:
    """Normalize implicit multiplication like '2ab' -> '2 * a * b'."""
    normalized = []
    i = 0
    while i < len(tokens):
        token = tokens[i]
        normalized.append(token)
        if i + 1 < len(tokens):
            next_token = tokens[i + 1]
            should_multiply = False
            if token == ')':
                if next_token.isdigit() or _is_identifier_token(next_token) or next_token == '(':
                    should_multiply = True
            elif token.isdigit():
                if _is_identifier_token(next_token) or next_token == '(':
                    should_multiply = True
            elif token.startswith('-') and token[1:].isdigit():
                if _is_identifier_token(next_token) or next_token == '(':
                    should_multiply = True
            elif _is_identifier_token(token):
                if ('.' not in token
                        and (next_token == '(' or _is_identifier_token(next_token)
                             or next_token.isdigit())):
                    should_multiply = True
            if should_multiply:
                normalized.append('*')
        i += 1
    return normalized

def parse_expression(tokens: List[str], pos: int=0) -> Tuple[Optional[ASTNode], int]:
    """Parse an expression from tokens.
    
    Grammar:
    expression := term (('+' | '-') term)*
    term := factor (('*' | '/') factor)*
    factor := primary ('^' primary)?
    primary := number | variable | '(' expression ')' | '-' primary

    A malformed operand yields ``None`` (fail closed) instead of a half-built
    ``BinOp`` whose child is ``None``; the failure then propagates to the
    caller so ``parse_equation`` can reject the whole statement.
    """
    left, pos = parse_term(tokens, pos)
    if left is None:
        return (None, pos)
    while pos < len(tokens) and tokens[pos] in ('+', '-'):
        op = tokens[pos]
        pos += 1
        right, pos = parse_term(tokens, pos)
        if right is None:
            return (None, pos)
        left = BinOp(cast(ASTNode, left), op, cast(ASTNode, right))
    return (left, pos)

def parse_term(tokens: List[str], pos: int=0) -> Tuple[Optional[ASTNode], int]:
    """Parse a term (handles * and /)."""
    left, pos = parse_factor(tokens, pos)
    if left is None:
        return (None, pos)
    while pos < len(tokens) and tokens[pos] in ('*', '/'):
        op = tokens[pos]
        pos += 1
        right, pos = parse_factor(tokens, pos)
        if right is None:
            return (None, pos)
        left = BinOp(cast(ASTNode, left), op, cast(ASTNode, right))
    return (left, pos)

def parse_factor(tokens: List[str], pos: int=0) -> Tuple[Optional[ASTNode], int]:
    """Parse a factor (handles ^)."""
    primary, pos = parse_primary(tokens, pos)
    if primary is None:
        return (None, pos)
    while pos < len(tokens) and tokens[pos] == '^':
        pos += 1
        right, pos = parse_primary(tokens, pos)
        if right is None:
            return (None, pos)
        primary = BinOp(cast(ASTNode, primary), '^', cast(ASTNode, right))
    return (primary, pos)

def parse_primary(tokens: List[str], pos: int=0) -> Tuple[Optional[ASTNode], int]:
    """Parse a primary expression."""
    if pos >= len(tokens):
        return (None, pos)
    token = tokens[pos]
    if token == '(':
        pos += 1
        inner_expr, pos = parse_expression(tokens, pos)
        if inner_expr is None:
            # Empty '()' or a malformed inner expression: fail closed.
            return (None, pos)
        if pos < len(tokens) and tokens[pos] == ')':
            pos += 1
            return (inner_expr, pos)
        # Unbalanced '(': fail closed rather than returning a half-parsed node.
        return (None, pos)
    elif token.isdigit() or (token.startswith('-') and token[1:].isdigit()):
        value = int(token)
        return (Num(value), pos + 1)
    elif _is_identifier_token(token):
        if '.' in token and pos + 1 < len(tokens):
            next_token = tokens[pos + 1]
            if (next_token == '(' or _is_identifier_token(next_token)
                    or next_token.isdigit()):
                arg, next_pos = parse_primary(tokens, pos + 1)
                if arg is None:
                    return (None, next_pos)
                return (QualifiedApp(token, arg), next_pos)
        return (Var(token), pos + 1)
    elif token == '-':
        if pos + 1 < len(tokens):
            next_token = tokens[pos + 1]
            if next_token.isdigit() or (next_token.startswith('-') and next_token[1:].isdigit()) or _is_identifier_token(next_token) or (next_token == '('):
                expr, pos = parse_primary(tokens, pos + 1)
                if expr is not None:
                    return (Neg(expr), pos)
    return (None, pos + 1)


def _parse_side(text: str) -> Optional[ASTNode]:
    """Parse one side of a relation, requiring the whole side to be consumed.

    Trailing garbage (``(a+b))``, a dangling operator (``1 +``) or an empty
    side (``(a+) = 1``) all return ``None`` so the caller fails closed.
    """
    side_tokens = normalize_implicit_multiplication(tokenize(text))
    if not side_tokens:
        return None
    side, pos = parse_expression(side_tokens)
    if side is None or pos != len(side_tokens):
        return None
    return side

def parse_equation(expression: str) -> Tuple[Optional[ASTNode], Optional[List[str]]]:
    """Parse a mathematical equation/inequality expression.
    
    Returns:
        (parsed node, list of free variable names)

    Fails closed: a side that does not parse *completely* (unbalanced or
    empty parentheses, a dangling operator, trailing tokens) yields
    ``(None, free_vars)`` rather than a relation node with missing children.
    """
    normalized = expand_latex_macros(expression.strip())
    rel_op = None
    rel_patterns = ['!=', '>=', '<=', '<', '>']
    for op in rel_patterns:
        escaped_op = re.escape(op)
        match = re.search(escaped_op, normalized)
        if match:
            rel_op = op
            left_text = normalized[:match.start()].strip()
            right_text = normalized[match.end():].strip()
            break
    if rel_op is None:
        match = re.search('(?<![<>=!])=', normalized)
        if match and match.group(0) == '=':
            rel_op = '='
            left_text = normalized[:match.start()].strip()
            right_text = normalized[match.end():].strip()
    if rel_op is None:
        # Bare expression: no relation node, but still report free variables
        # so the caller can validate/reject the input.
        tokens = normalize_implicit_multiplication(tokenize(expression))
        left, pos = parse_expression(tokens)
        if left is None or pos != len(tokens):
            return (None, [])
        return (None, extract_free_variables(left))
    left = _parse_side(left_text)
    right = _parse_side(right_text)
    left_vars = extract_free_variables(left)
    right_vars = extract_free_variables(right)
    free_vars = sorted(list(set(left_vars + right_vars)))
    if left is None or right is None:
        return (None, free_vars)
    rel_nodes = {'=': Eq, '!=': Ne, '<': Lt, '<=': Le, '>': Gt, '>=': Ge}
    node_cls = rel_nodes.get(rel_op, Eq)
    eq = node_cls(left, right)
    return (eq, free_vars)

def parse_ode(expression: str) -> Tuple[Optional[ODE], Optional[List[str]]]:
    """Parse an ordinary differential equation of the form ``d<var>/dt = <rhs>``.

    Returns:
        (ODE node, list of free variable names in the RHS) when the input
        matches the ODE pattern, otherwise ``(None, None)``.

    The differentiated variable name (e.g. ``A_1``) is recorded verbatim as
    ``ode.var``; the right-hand side is parsed into an AST suitable for Lean
    translation via the standard expression parser.
    """
    if expression is None:
        return (None, None)
    normalized = expression.strip()
    match = _ODE_RE.match(normalized)
    if not match:
        return (None, None)
    var = match.group(1)
    rhs_text = match.group(2).strip()
    if not rhs_text:
        return (None, None)
    rhs_tokens = normalize_implicit_multiplication(tokenize(rhs_text))
    rhs, pos = parse_expression(rhs_tokens)
    if rhs is None or pos != len(rhs_tokens):
        return (None, None)
    free_vars = extract_free_variables(rhs)
    return (ODE(var, rhs), free_vars)

def ast_to_lean(node: Optional[ASTNode]) -> Optional[str]:
    """Render an AST node as a canonical, fully-parenthesized Lean term.

    The printer uses the parsed AST only -- never the input text.  Binary
    arithmetic operations are wrapped in explicit parentheses and relation
    nodes use Lean spellings (``≠``, ``≤``, ``≥``).  Unsupported node types
    (quantifiers, implications, unknown operators, ``None``) return ``None``
    so callers fail closed.
    """
    if node is None:
        return None
    if isinstance(node, Num):
        if isinstance(node.value, bool) or not isinstance(node.value, int):
            return None
        return str(node.value)
    if isinstance(node, Var):
        if not isinstance(node.name, str) or not node.name:
            return None
        return node.name
    if isinstance(node, QualifiedApp):
        if (not isinstance(node.func, str)
                or not re.fullmatch(r'[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)+', node.func)):
            return None
        arg = ast_to_lean(node.arg)
        if arg is None:
            return None
        if isinstance(node.arg, QualifiedApp):
            arg = '(' + arg + ')'
        return node.func + ' ' + arg
    if isinstance(node, Neg):
        inner = ast_to_lean(node.expr)
        if inner is None:
            return None
        return '(-' + inner + ')'
    if isinstance(node, BinOp):
        if node.op not in ('+', '-', '*', '/', '^'):
            return None
        left = ast_to_lean(node.left)
        right = ast_to_lean(node.right)
        if left is None or right is None:
            return None
        return '(' + left + ' ' + node.op + ' ' + right + ')'
    if isinstance(node, (Eq, Ne, Lt, Le, Gt, Ge)):
        left = ast_to_lean(node.left)
        right = ast_to_lean(node.right)
        if left is None or right is None:
            return None
        symbol = {Eq: '=', Ne: '≠', Lt: '<', Le: '≤', Gt: '>', Ge: '≥'}[type(node)]
        return left + ' ' + symbol + ' ' + right
    return None


def _substitute_ode_state(node: Optional[ASTNode], state: str) -> Optional[ASTNode]:
    """Rebuild *node* so Var(state) becomes the application ``(state t)``."""
    if node is None:
        return None
    if isinstance(node, Var):
        if not isinstance(node.name, str) or not node.name:
            return None
        if node.name == state:
            return Var('(' + state + ' t)')
        return Var(node.name)
    if isinstance(node, Num):
        if isinstance(node.value, bool) or not isinstance(node.value, int):
            return None
        return Num(node.value, node.is_float)
    if isinstance(node, QualifiedApp):
        arg = _substitute_ode_state(node.arg, state)
        if arg is None:
            return None
        return QualifiedApp(node.func, arg)
    if isinstance(node, Neg):
        expr = _substitute_ode_state(node.expr, state)
        if expr is None:
            return None
        return Neg(expr)
    if isinstance(node, BinOp):
        left = _substitute_ode_state(node.left, state)
        right = _substitute_ode_state(node.right, state)
        if left is None or right is None:
            return None
        return BinOp(left, node.op, right)
    if isinstance(node, (Eq, Ne, Lt, Le, Gt, Ge)):
        left = _substitute_ode_state(node.left, state)
        right = _substitute_ode_state(node.right, state)
        if left is None or right is None:
            return None
        return type(node)(left, right)
    return None


def _collect_division_numerator_vars(node: Optional[ASTNode], result: set[str]) -> None:
    """Add variables occurring in the numerator of every ``/`` node."""
    if node is None:
        return
    if isinstance(node, BinOp):
        if node.op == '/':
            _collect_vars(node.left, result)
        _collect_division_numerator_vars(node.left, result)
        _collect_division_numerator_vars(node.right, result)
    elif isinstance(node, Neg):
        _collect_division_numerator_vars(node.expr, result)
    elif isinstance(node, QualifiedApp):
        _collect_division_numerator_vars(node.arg, result)
    elif isinstance(node, (Eq, Ne, Lt, Le, Gt, Ge)):
        _collect_division_numerator_vars(node.left, result)
        _collect_division_numerator_vars(node.right, result)


def ode_to_lean_consequence(node: Optional[ASTNode]) -> Optional[dict]:
    """Render a valid ODE node as Lean hypothesis and consequence fragments.

    The state variable is treated as a theorem-local function applied as
    ``(<state> t)``, with one time variable ``t``.  The result carries the
    state name, sorted scalar variables, division-variable names, the Lean
    right-hand side, the ``HasDerivAt`` hypothesis and the ``deriv`` goal.

    Fails closed (returns ``None``) for non-ODE nodes, invalid identifiers,
    unsupported right-hand sides, or any collision among emitted binder names.
    """
    if not isinstance(node, ODE):
        return None
    state = node.var
    if not isinstance(state, str) or not re.fullmatch(r'[A-Za-z_]\w*', state):
        return None
    try:
        rhs_vars = extract_free_variables(node.rhs)
        division_vars = find_division_variables(node.rhs)
        _collect_division_numerator_vars(node.rhs, division_vars)
    except (TypeError, ValueError):
        return None

    for name in rhs_vars:
        if not isinstance(name, str) or not re.fullmatch(r'[A-Za-z_]\w*', name):
            return None
    scalar_vars = sorted(v for v in rhs_vars if v != state)

    if any(not isinstance(v, str) for v in division_vars):
        return None
    binder_names = [state] + scalar_vars + ['t', 'hODE']
    for v in sorted(division_vars):
        positivity_binder = 'h' + v
        if not re.fullmatch(r'[A-Za-z_]\w*', positivity_binder):
            return None
        binder_names.append(positivity_binder)
    if any(not re.fullmatch(r'[A-Za-z_]\w*', name) for name in binder_names):
        return None
    if len(binder_names) != len(set(binder_names)):
        return None

    rebuilt_rhs = _substitute_ode_state(node.rhs, state)
    if rebuilt_rhs is None:
        return None
    rhs_lean = ast_to_lean(rebuilt_rhs)
    if rhs_lean is None:
        return None
    return {
        'state': state,
        'scalar_vars': scalar_vars,
        'division_vars': sorted(division_vars),
        'rhs_lean': rhs_lean,
        'hypothesis': 'HasDerivAt ' + state + ' ' + rhs_lean + ' t',
        'goal': 'deriv ' + state + ' t = ' + rhs_lean,
    }


def _unsupported_latex_macro(expr: str) -> Optional[str]:
    """Return a precise error if *expr* contains an undeclared backslash macro."""
    i = 0
    n = len(expr)
    while i < n:
        if expr[i] != '\\':
            i += 1
            continue
        if i + 1 >= n:
            return "malformed LaTeX macro: trailing backslash with no macro name"
        nxt = expr[i + 1]
        if nxt.isalpha():
            j = i + 2
            while j < n and expr[j].isalpha():
                j += 1
            token = expr[i:j]
        else:
            token = expr[i:i + 2]
        if token not in SUPPORTED_MACROS:
            return f"unsupported LaTeX macro {token!r}"
        i += len(token)
    return None


def _unbalanced_delimiter_error(expr: str) -> Optional[str]:
    """Return a precise error when parentheses or braces are unbalanced."""
    stack: List[str] = []
    pairs = {')': '(', '}': '{'}
    for ch in expr:
        if ch in ('(', '{'):
            stack.append(ch)
        elif ch in pairs:
            if not stack or stack[-1] != pairs[ch]:
                return f"unbalanced delimiter {ch!r}"
            stack.pop()
    if stack:
        return f"unbalanced delimiter {stack[-1]!r}: missing closing delimiter"
    return None


def _strict_parse_expression_text(text: str) -> Tuple[Optional[ASTNode], Optional[str]]:
    """Parse one complete expression using the existing tokenizer/AST parser."""
    if not text.strip():
        return (None, 'empty expression')
    normalized = normalize_implicit_multiplication_expression(text)
    raw_tokens = _tokenize_checked(normalized)
    if raw_tokens is None:
        return (None, f"malformed expression: contains characters outside the supported vocabulary in {text!r}")
    if not raw_tokens:
        return (None, 'empty expression')
    tokens = normalize_implicit_multiplication(raw_tokens)
    node, pos = parse_expression(tokens, 0)
    if node is None:
        bad = tokens[min(pos, len(tokens) - 1)]
        return (None, f"malformed expression: unexpected token {bad!r}")
    if pos != len(tokens):
        return (None, f"unexpected trailing tokens: {' '.join(tokens[pos:])!r}")
    return (node, None)


def parse_statement_strict(
    expression: str,
) -> Tuple[Optional[ASTNode], List[str], Optional[str]]:
    """Parse a single complete statement, failing closed on unsupported input.

    Returns ``(node, free_vars, error)`` where exactly one of ``node`` or
    ``error`` is set.  Supported statements are relations (``=``, ``!=``,
    ``<``, ``<=``, ``>``, ``>=``) and ODEs (``d<var>/dt = <rhs>``) expressed
    with the existing AST parser.  Unknown LaTeX macros, unbalanced
    delimiters, malformed expressions, trailing tokens, and bare expressions
    are rejected with a precise error string.
    """
    if expression is None:
        return (None, [], 'empty input: expected a mathematical statement')
    if not isinstance(expression, str):
        return (None, [], 'invalid input: expected a string statement')
    text = expression.strip()
    if not text:
        return (None, [], 'empty input: expected a mathematical statement')

    macro_error = _unsupported_latex_macro(text)
    if macro_error is not None:
        return (None, [], macro_error)
    delimiter_error = _unbalanced_delimiter_error(text)
    if delimiter_error is not None:
        return (None, [], delimiter_error)

    expanded = expand_latex_macros(text)
    if '\\' in expanded:
        residual = re.search(r'\\[A-Za-z]+|\\.', expanded)
        token = residual.group(0) if residual else '\\'
        return (None, [], f"malformed LaTeX macro usage {token!r}")
    if '{' in expanded or '}' in expanded:
        return (None, [], 'unsupported or malformed LaTeX brace construct')

    if _ODE_RE.match(expanded):
        ode, ode_vars = parse_ode(expanded)
        if ode is None:
            return (None, [], 'malformed ODE: right-hand side must be a complete expression')
        if ode_to_lean_consequence(ode) is None:
            return (None, [], 'unsupported ODE: cannot render Lean consequence or has binder-name collision')
        return (ode, sorted(set(ode_vars or [])), None)

    rel_matches = list(re.finditer(r'!=|>=|<=|[<>]|(?<![<>=!])=', expanded))
    if len(rel_matches) > 1:
        return (None, [], 'malformed statement: multiple relation operators are not supported')
    if not rel_matches:
        node, expr_error = _strict_parse_expression_text(expanded)
        if expr_error is not None:
            return (None, [], f"malformed statement: {expr_error}")
        return (None, [], 'unsupported bare expression: statement must be an equation, inequality, or ODE')

    match = rel_matches[0]
    rel_op = match.group(0)
    left_text = expanded[:match.start()].strip()
    right_text = expanded[match.end():].strip()
    if not left_text:
        return (None, [], 'malformed statement: missing left-hand side')
    if not right_text:
        return (None, [], 'malformed statement: missing right-hand side')
    left, left_error = _strict_parse_expression_text(left_text)
    if left_error is not None:
        return (None, [], f"malformed left-hand side: {left_error}")
    right, right_error = _strict_parse_expression_text(right_text)
    if right_error is not None:
        return (None, [], f"malformed right-hand side: {right_error}")
    assert left is not None and right is not None
    rel_nodes = {'=': Eq, '!=': Ne, '<': Lt, '<=': Le, '>': Gt, '>=': Ge}
    node = rel_nodes[rel_op](left, right)
    free_vars = extract_free_variables(node)
    return (node, free_vars, None)


def is_ode(expression: str) -> bool:
    """Return True if ``expression`` parses to a valid ODE node.

    Classification is AST-based: malformed ODEs and ODEs whose Lean
    consequence would collide with a binder are rejected by the strict
    parser, so they fail False here too.
    """
    node, _free_vars, error = parse_statement_strict(expression)
    return error is None and isinstance(node, ODE)

def involves_derivative(expression: str) -> bool:
    """Return True if ``expression`` parses to a tree containing a derivative.

    A valid statement is read with the strict statement parser.  Legacy bare
    inputs such as ``dx/dt`` are read as a complete expression AST instead.
    Either way, the answer comes from :func:`is_derivative` on the AST --
    never from a text regex.
    """
    node, _free_vars, error = parse_statement_strict(expression)
    if error is not None or node is None:
        if not isinstance(expression, str):
            return False
        node, expr_error = _strict_parse_expression_text(expression)
        if expr_error is not None:
            return False
    return is_derivative(node)

def extract_free_variables(node: Optional[ASTNode]) -> List[str]:
    """Extract free variable names from an AST node."""
    vars_set: set[str] = set()
    if node is None:
        return []

    def _extract(n: Optional[ASTNode]) -> None:
        if isinstance(n, Var):
            vars_set.add(n.name)
        elif isinstance(n, QualifiedApp):
            vars_set.add(n.func)
            _extract(n.arg)
        elif isinstance(n, BinOp):
            _extract(n.left)
            _extract(n.right)
        elif isinstance(n, Neg):
            _extract(n.expr)
        elif isinstance(n, Eq):
            _extract(n.left)
            _extract(n.right)
        elif isinstance(n, Ne):
            _extract(n.left)
            _extract(n.right)
        elif isinstance(n, Lt):
            _extract(n.left)
            _extract(n.right)
        elif isinstance(n, Le):
            _extract(n.left)
            _extract(n.right)
        elif isinstance(n, Gt):
            _extract(n.left)
            _extract(n.right)
        elif isinstance(n, Ge):
            _extract(n.left)
            _extract(n.right)
    _extract(node)
    return sorted(list(vars_set))

def contains_op(node: Optional[ASTNode], op: str) -> bool:
    """Recursively check if any BinOp in the AST uses the given operator."""
    if node is None:
        return False
    if isinstance(node, BinOp):
        if node.op == op:
            return True
        return contains_op(node.left, op) or contains_op(node.right, op)
    if isinstance(node, Neg):
        return contains_op(node.expr, op)
    if isinstance(node, QualifiedApp):
        return contains_op(node.arg, op)
    if isinstance(node, (Eq, Ne, Lt, Le, Gt, Ge)):
        return contains_op(node.left, op) or contains_op(node.right, op)
    return False

def is_inequality(node: Optional[ASTNode]) -> bool:
    """Return True if the node is a comparison (Ne, Lt, Le, Gt, Ge)."""
    return isinstance(node, (Ne, Lt, Le, Gt, Ge))

def has_numeric_ops(node: Optional[ASTNode]) -> bool:
    """Check for + or * operators in the AST tree."""
    if node is None:
        return False
    if isinstance(node, BinOp):
        if node.op in ('+', '*'):
            return True
        return has_numeric_ops(node.left) or has_numeric_ops(node.right)
    if isinstance(node, Neg):
        return has_numeric_ops(node.expr)
    if isinstance(node, QualifiedApp):
        return has_numeric_ops(node.arg)
    if isinstance(node, (Eq, Ne, Lt, Le, Gt, Ge)):
        return has_numeric_ops(node.left) or has_numeric_ops(node.right)
    return False

def has_polynomial_structure(node: Optional[ASTNode]) -> bool:
    """Check for ^ operators (detects polynomial/algebraic expressions)."""
    if node is None:
        return False
    if isinstance(node, BinOp):
        if node.op == '^':
            return True
        return has_polynomial_structure(node.left) or has_polynomial_structure(node.right)
    if isinstance(node, Neg):
        return has_polynomial_structure(node.expr)
    if isinstance(node, QualifiedApp):
        return has_polynomial_structure(node.arg)
    if isinstance(node, (Eq, Ne, Lt, Le, Gt, Ge)):
        return has_polynomial_structure(node.left) or has_polynomial_structure(node.right)
    return False

def has_numeric_literal(node: Optional[ASTNode]) -> bool:
    """Return True if the tree contains a numeric literal.

    Replaces the ``\\d+`` text heuristic: a numeral is a ``Num`` node, and
    an identifier may contain digits without being a numeral (``A_1`` is a
    NAME, not the number 1).
    """
    if node is None:
        return False
    if isinstance(node, Num):
        return True
    if isinstance(node, Neg):
        return has_numeric_literal(node.expr)
    if isinstance(node, QualifiedApp):
        return has_numeric_literal(node.arg)
    if isinstance(node, BinOp):
        return has_numeric_literal(node.left) or has_numeric_literal(node.right)
    if isinstance(node, (Eq, Ne, Lt, Le, Gt, Ge)):
        return has_numeric_literal(node.left) or has_numeric_literal(node.right)
    return False


# A rate-of-change term ``dA/dt`` parses as the division ``dA / dt``, so a
# derivative is recognised by its SHAPE: the numerator is the differentiated
# quantity and the denominator is the time variable.
_DERIVATIVE_HEAD_RE = re.compile(r'^d[A-Za-z_]')
_TIME_VARIABLE_RE = re.compile(r'^dt$|^d[A-Za-z_]')


def _is_derivative_head(node: Optional[ASTNode]) -> bool:
    """True for the differentiated quantity of a rate-of-change term.

    ``dA_1`` is a NAME (it carries an upper-case letter), but a
    standalone lowercase pair is read as a PRODUCT by the MVP input
    language, so ``dxy`` reaches the AST as ``d * xy``.
    """
    if isinstance(node, Var):
        return node.name == 'd' or bool(_DERIVATIVE_HEAD_RE.match(node.name))
    if isinstance(node, BinOp) and node.op == '*':
        return isinstance(node.left, Var) and node.left.name == 'd'
    return False


def _is_time_variable(node: Optional[ASTNode]) -> bool:
    """True for the time variable of a rate-of-change term.

    ``dt`` is kept intact by the tokenizer (see ``_split_pair``), so it
    reaches the AST as the name ``dt``.  The shredded spelling ``d * t`` is
    accepted as well, so a derivative is still recognised if the name is
    written out as an explicit product.
    """
    if isinstance(node, Var):
        return bool(_TIME_VARIABLE_RE.match(node.name))
    if isinstance(node, BinOp) and node.op == '*':
        return (isinstance(node.left, Var) and node.left.name == 'd'
                and isinstance(node.right, Var) and node.right.name == 't')
    return False


def _is_derivative_division(node: BinOp) -> bool:
    """True when *node* is ``<quantity> / <time variable>``."""
    return _is_derivative_head(node.left) and _is_time_variable(node.right)


def is_derivative(node: Optional[ASTNode]) -> bool:
    """Return True if the tree contains a rate-of-change term.

    ``dA_1/dt`` parses as the division ``dA_1 / dt``, so the
    derivative is a DIVISION whose numerator is the differentiated quantity
    and whose denominator is the time variable.

    Recognising it in the AST replaces the ``d.../d...`` text regex, which
    cannot tell a derivative from an ordinary ratio that happens to be
    written with a ``d``-shaped denominator.
    """
    if node is None:
        return False
    if isinstance(node, ODE):
        return True
    if isinstance(node, BinOp):
        if node.op == '/' and _is_derivative_division(node):
            return True
        return is_derivative(node.left) or is_derivative(node.right)
    if isinstance(node, Neg):
        return is_derivative(node.expr)
    if isinstance(node, QualifiedApp):
        return is_derivative(node.arg)
    if isinstance(node, (Eq, Ne, Lt, Le, Gt, Ge)):
        return is_derivative(node.left) or is_derivative(node.right)
    return False


def find_division_variables(node: Optional[ASTNode]) -> set[str]:
    """Find variable names that appear in division denominators.

    Returns the set of variable names whose right-hand side of a ``/`` node
    is not a numeric literal (i.e. symbolic division).  Used by the agentic
    pipeline to generate positivity hypotheses for field-theoretic theorems.
    """
    if node is None:
        return set()
    result: set[str] = set()
    if isinstance(node, BinOp):
        if node.op == '/' and (not isinstance(node.right, Num)):
            _collect_vars(node.right, result)
        result |= find_division_variables(node.left)
        result |= find_division_variables(node.right)
    elif isinstance(node, Neg):
        result |= find_division_variables(node.expr)
    elif isinstance(node, QualifiedApp):
        result |= find_division_variables(node.arg)
    elif isinstance(node, (Eq, Ne, Lt, Le, Gt, Ge)):
        result |= find_division_variables(node.left)
        result |= find_division_variables(node.right)
    return result

def _collect_vars(node: Optional[ASTNode], result: set[str]) -> None:
    """Collect all Var names from an AST node into *result*."""
    if node is None:
        return
    if isinstance(node, Var):
        result.add(node.name)
    elif isinstance(node, BinOp):
        _collect_vars(node.left, result)
        _collect_vars(node.right, result)
    elif isinstance(node, Neg):
        _collect_vars(node.expr, result)
    elif isinstance(node, QualifiedApp):
        result.add(node.func)
        _collect_vars(node.arg, result)
    elif isinstance(node, (Eq, Ne, Lt, Le, Gt, Ge)):
        _collect_vars(node.left, result)
        _collect_vars(node.right, result)

def has_rational_structure(node: Optional[ASTNode]) -> bool:
    """Detect division over symbolic (non-numeric) variables.

    Returns True when the AST contains a ``/`` operator whose right operand
    is *not* numeric -- i.e. the division is symbolic and therefore lives in
    a field (``ℝ``) rather than ``ℕ``, ``ℤ`` or ``ℚ``.

    The denominator is judged by its VALUE, not by its shape: ``x / 2`` and
    ``x / (2 + 1)`` are exact rational arithmetic (no field needed), while
    ``x / y`` is a field operation.  This is the same rule the type
    selection uses (``_is_numeric_only``), so the tactic policy and the
    inferred type cannot disagree about whether a statement needs a field.

    Also detects rational patterns of the form ``V * C / (K + C)`` where
    the denominator is a sum containing a symbolic variable, which
    requires ``Real`` typing and ``field_simp``/``ring`` tactics.

    This is used by the agentic pipeline to decide whether the expression
    requires ``Real`` typing and Mathlib's ``field_simp``/``ring`` tactics.
    """
    if node is None:
        return False
    if isinstance(node, BinOp):
        if node.op == '/':
            if not _is_numeric_only(node.right):
                return True
        if node.op == '*' and isinstance(node.right, BinOp) and (node.right.op == '/'):
            inner_div = node.right
            if not _is_numeric_only(inner_div.right):
                return True
        return has_rational_structure(node.left) or has_rational_structure(node.right)
    if isinstance(node, Neg):
        return has_rational_structure(node.expr)
    if isinstance(node, QualifiedApp):
        return has_rational_structure(node.arg)
    if isinstance(node, (Eq, Ne, Lt, Le, Gt, Ge)):
        return has_rational_structure(node.left) or has_rational_structure(node.right)
    return False

def extract_positivity_hypotheses(node: Optional[ASTNode]) -> List[str]:
    """Recursively find all variables in division denominators.

    Returns a list of Lean hypothesis strings of the form
    ``[(hK : 0 < K), (hC : 0 < C), ...]`` for every variable that
    appears in the denominator of a ``/`` node (including nested sums
    like ``K + C`` in summed denominators).

    These positivity hypotheses are required by Mathlib's ``field_simp``
    to simplify divisions safely over ``ℝ``.

    Examples
    --------
    >>> node, _ = parse_equation("V * C = Q / (K + C)")
    >>> extract_positivity_hypotheses(node)
    ['(hC : 0 < C)', '(hK : 0 < K)']
    """
    if node is None:
        return []
    div_vars = find_division_variables(node)
    return [f'(h{v} : 0 < {v})' for v in sorted(div_vars)]

def has_flow_gradient_structure(node: Optional[ASTNode]) -> bool:
    """Detect generic flow-gradient patterns in the AST.

    Returns True when the expression contains the structure
    ``Q * (C_a - C_b / K)`` where a rate ``Q`` multiplies a gradient
    involving division by a coefficient ``K``. Purely structural;
    no domain meaning is attached.
    """
    if node is None:
        return False

    def _walk(n: Optional[ASTNode]) -> bool:
        if n is None:
            return False
        if isinstance(n, BinOp) and n.op == '*':
            rhs = n.right
            if isinstance(rhs, BinOp) and rhs.op in ('-', '+'):
                if isinstance(rhs.right, BinOp) and rhs.right.op == '/':
                    if not isinstance(rhs.right.right, Num):
                        return True
        if isinstance(n, BinOp):
            return _walk(n.left) or _walk(n.right)
        if isinstance(n, Neg):
            return _walk(n.expr)
        if isinstance(n, QualifiedApp):
            return _walk(n.arg)
        if isinstance(n, (Eq, Ne, Lt, Le, Gt, Ge)):
            return _walk(n.left) or _walk(n.right)
        return False
    return _walk(node)

# Backward-compatible alias (generic name preferred).
has_compartmental_structure = has_flow_gradient_structure

def is_positivity(node: Optional[ASTNode]) -> bool:
    """Strict positivity: ``E > 0`` (or ``0 < E``) where E is a division.

    Generic structural check: a Gt/Lt node with zero on one side and a
    division expression on the other. Proves via ``positivity``.
    """
    if node is None:
        return False
    if isinstance(node, Gt):
        lhs, rhs = (node.left, node.right)
    elif isinstance(node, Lt):
        lhs, rhs = (node.right, node.left)
    else:
        return False
    if not (isinstance(rhs, Num) and rhs.value == 0):
        return False
    return isinstance(lhs, BinOp) and lhs.op == '/'

# Backward-compatible alias (generic name preferred).
is_metzler_positivity = is_positivity

def is_nonneg_product(node: Optional[ASTNode]) -> bool:
    """Non-negative product: ``E >= 0`` where E is a product with division.

    Generic structural check: a Ge/Le node with zero on one side whose
    other side is a product containing a division node.
    """
    if node is None:
        return False
    if isinstance(node, Ge):
        lhs, rhs = (node.left, node.right)
    elif isinstance(node, Le):
        lhs, rhs = (node.right, node.left)
    else:
        return False
    if not (isinstance(rhs, Num) and rhs.value == 0):
        return False
    if not isinstance(lhs, BinOp):
        return False
    return contains_op(lhs, '/')

# Backward-compatible alias (generic name preferred).
is_boundary_flow_positivity = is_nonneg_product

def is_linear_conservation(node: Optional[ASTNode]) -> bool:
    """LinearConservation: a linear sum equating to 0 (sum c_i x_i = 0).

    Generic structural check: an Eq node whose right side is numeric zero
    and whose left side is built only from +,-,*,/,negation over
    variables and numerals (no comparisons, no powers of relations).
    """
    if not isinstance(node, Eq):
        return False
    if not (isinstance(node.right, Num) and node.right.value == 0):
        return False
    def _linear(n: Optional[ASTNode]) -> bool:
        if n is None:
            return False
        if isinstance(n, (Num, Var)):
            return True
        if isinstance(n, Neg):
            return _linear(n.expr)
        if isinstance(n, BinOp) and n.op in ('+', '-', '*', '/'):
            return _linear(n.left) and _linear(n.right)
        return False
    return _linear(node.left)

def is_matrix_entry_equality(node: Optional[ASTNode]) -> bool:
    """MatrixEntryEquality: element-wise matrix identity verification.

    Generic structural check on the source string level is done by callers;
    at AST level this detects equalities whose both sides share the same
    free-variable support (same symbols on both sides), the signature of
    an entry-wise identity between two matrix expressions.
    """
    if not isinstance(node, Eq):
        return False
    lv: set[str] = set()
    rv: set[str] = set()
    _collect_vars(node.left, lv)
    _collect_vars(node.right, rv)
    if not lv or not rv:
        return False
    return len(lv & rv) > 0

def is_discrete_step_conservation(node: Optional[ASTNode]) -> bool:
    """Discrete-step conservation: ``sum(y_i + dt * f_i) = sum(y_i) + dt * sum(f_i)``.

    Structural check on the LaTeX round-trip: an Eq whose left mentions
    ``dt`` and whose right mentions both ``dt`` and ``sum`` (or the
    per-index sum pattern ``y_i``/``f_i``).
    """
    if not isinstance(node, Eq):
        return False
    latex = ast_to_latex(node)
    if '=' not in latex:
        return False
    left, right = latex.split('=', 1)

    def has_dt(s: str) -> bool:
        return 'dt' in s or 'd * t' in s
    if not has_dt(left):
        return False
    if not has_dt(right):
        return False
    return 'sum' in latex or ('y_i' in latex and 'f_i' in latex)

def parse(input_string: str) -> Dict[str, Any]:
    """Parse a mathematical statement and return structured information.
    
    Returns dict with:
        - 'type': 'equation', 'inequality', 'ode', or 'expression'
        - 'left': left side AST or None
        - 'right': right side AST or None
        - 'relation': relation operator or None
        - 'ode': ODE node when the input is an ODE, else None
        - 'free_variables': list of free variable names
        - 'normalized': normalized expression string
    """
    eq, free_vars = parse_equation(input_string)
    result: Dict[str, Any] = {'type': 'expression', 'left': None, 'right': None, 'relation': None, 'ode': None, 'free_variables': free_vars, 'normalized': input_string.strip()}
    if eq is not None:
        assert isinstance(eq, (Eq, Ne, Lt, Le, Gt, Ge))
        result['left'] = eq.left
        result['right'] = eq.right
        if isinstance(eq, Eq):
            result['type'] = 'equation'
            result['relation'] = '='
        else:
            result['type'] = 'inequality'
            rel_map = {Ne: '!=', Lt: '<', Le: '<=', Gt: '>', Ge: '>='}
            result['relation'] = rel_map.get(type(eq), '=')
    else:
        normalized = input_string.strip()
        for op in ['!=', '>=', '<=', '<', '>']:
            if op in normalized:
                result['type'] = 'inequality'
                result['relation'] = op
                break
    ode, ode_vars = parse_ode(input_string)
    if ode is not None:
        result['type'] = 'ode'
        result['ode'] = ode
        result['free_variables'] = ode_vars
        result['relation'] = '='
    return result

def ast_to_latex(node: Optional[ASTNode]) -> str:
    """Convert an AST node back to a canonical LaTeX-like string."""
    if node is None:
        return ''
    if isinstance(node, Num):
        return str(node.value)
    if isinstance(node, Var):
        return node.name
    if isinstance(node, QualifiedApp):
        return f'{node.func} {ast_to_latex(node.arg)}'
    if isinstance(node, Neg):
        inner = ast_to_latex(node.expr)
        return f'-{inner}'
    if isinstance(node, BinOp):
        left = ast_to_latex(node.left)
        right = ast_to_latex(node.right)
        if node.op == '^':
            return f'{left}^{{{right}}}'
        return f'{left} {node.op} {right}'
    if isinstance(node, Eq):
        return f'{ast_to_latex(node.left)} = {ast_to_latex(node.right)}'
    if isinstance(node, Ne):
        return f'{ast_to_latex(node.left)} != {ast_to_latex(node.right)}'
    if isinstance(node, Lt):
        return f'{ast_to_latex(node.left)} < {ast_to_latex(node.right)}'
    if isinstance(node, Le):
        return f'{ast_to_latex(node.left)} <= {ast_to_latex(node.right)}'
    if isinstance(node, Gt):
        return f'{ast_to_latex(node.left)} > {ast_to_latex(node.right)}'
    if isinstance(node, Ge):
        return f'{ast_to_latex(node.left)} >= {ast_to_latex(node.right)}'
    if isinstance(node, ODE):
        return f'd{node.var}/dt = {ast_to_latex(node.rhs)}'
    return ''

def canonical_form(node: Optional[ASTNode]) -> str:
    """Render an AST as an unambiguous, fully parenthesized canonical string.

    ``ast_to_latex`` deliberately emits no parentheses (it is a display
    renderer), so it is lossy: ``(a + b) * c`` and ``a + b * c`` both render as
    ``a + b * c``.  Structural comparison must not use it, otherwise
    ``(a + b) * c = a + b * c`` — a *false* statement — is classified as an
    identity and the pipeline short-circuits it with ``rfl``.
    """
    if node is None:
        return '<none>'
    if isinstance(node, Num):
        return str(node.value)
    if isinstance(node, Var):
        return node.name
    if isinstance(node, QualifiedApp):
        return '(' + node.func + ' ' + canonical_form(node.arg) + ')'
    if isinstance(node, Neg):
        return '(-' + canonical_form(node.expr) + ')'
    if isinstance(node, BinOp):
        return '(' + canonical_form(node.left) + ' ' + node.op + ' ' + canonical_form(node.right) + ')'
    if isinstance(node, ODE):
        return 'd' + node.var + '/dt=' + canonical_form(node.rhs)
    if isinstance(node, (Eq, Ne, Lt, Le, Gt, Ge)):
        op = {Eq: '=', Ne: '!=', Lt: '<', Le: '<=', Gt: '>', Ge: '>='}[type(node)]
        return '(' + canonical_form(node.left) + op + canonical_form(node.right) + ')'
    return ''

def _is_identity(node: ASTNode) -> bool:
    """Return True if the Eq node represents a structural identity (left == right)."""
    if not isinstance(node, Eq):
        return False
    return canonical_form(node.left) == canonical_form(node.right)

def _is_numeric_only(node: ASTNode) -> bool:
    """Return True if the AST contains only numeric literals and operators (no variables)."""
    if isinstance(node, Num):
        return True
    if isinstance(node, Neg):
        return _is_numeric_only(node.expr)
    if isinstance(node, BinOp):
        return _is_numeric_only(node.left) and _is_numeric_only(node.right)
    if isinstance(node, Var):
        return False
    return False

def is_numeric_equality(latex: str) -> bool:
    """Return True if the expression is a closed numeric equality (no free variables).

    Both sides must reduce to concrete integers/floats so that ``decide``/``simp``
    can prove the equality without assuming any variables. This is the class of
    lemmas the model bridge emits (e.g. ``-6 + 9 + -13 + 4 + 6 + 0 = 0``).
    """
    eq, free_vars = parse_equation(latex)
    if eq is None or not isinstance(eq, Eq):
        return False
    if free_vars:
        return False
    return _is_numeric_only(eq.left) and _is_numeric_only(eq.right)

def statement_kind(latex: str) -> str:
    """Classify a LaTeX statement as 'identity', 'equality', 'inequality', or 'other'.

    - 'identity':    Eq node where both sides are structurally identical (e.g. x = x)
    - 'equality':    Eq node where sides differ (e.g. x + 1 = 2)
    - 'inequality':  Ne, Lt, Le, Gt, or Ge node
    - 'other':       unparseable or bare expression with no relation operator
    """
    eq, _ = parse_equation(latex)
    if eq is None:
        return 'other'
    if isinstance(eq, Eq):
        if _is_identity(eq):
            return 'identity'
        return 'equality'
    if isinstance(eq, (Ne, Lt, Le, Gt, Ge)):
        return 'inequality'
    return 'other'
if __name__ == '__main__':
    test_cases = ['0 = 0', 'x + 0 = x', '(a+b)^2 = a^2 + 2ab + b^2', '-1 + 1 = 0', 'x < x + 1', 'Nat.succ 0 = 1']
    for test in test_cases:
        result = parse(test)
        print(f'Input: {test!r}')
        print(f"  Type: {result['type']}")
        print(f"  Free vars: {result['free_variables']}")
        print(f"  Relation: {result['relation']}")
        print(f"  Normalized: {result['normalized']}")
        print()

def _is_positivity_claim(node: Optional[ASTNode]) -> bool:
    """A comparison of a product or a ratio against zero."""
    if not isinstance(node, (Lt, Le, Gt, Ge)):
        return False
    for side, other in ((node.left, node.right), (node.right, node.left)):
        if isinstance(side, Num) and side.value == 0:
            return contains_op(other, '*') or contains_op(other, '/')
    return False


def _shape_subject(node: ASTNode) -> ASTNode:
    return node.rhs if isinstance(node, ODE) else node


SHAPE_CLASSIFIERS = (
    ("is_derivative", lambda n: isinstance(n, ODE) or is_derivative(n)),
    ("has_division", lambda n: contains_op(_shape_subject(n), '/')),
    ("has_field_division", lambda n: has_rational_structure(_shape_subject(n))),
    ("has_power", lambda n: has_polynomial_structure(_shape_subject(n))),
    ("has_numeral", lambda n: has_numeric_literal(_shape_subject(n))),
    ("has_numeric_ops", lambda n: has_numeric_ops(_shape_subject(n))),
    ("is_inequality", lambda n: not isinstance(n, ODE) and is_inequality(n)),
    ("is_strict", lambda n: not isinstance(n, ODE) and isinstance(n, (Lt, Gt))),
    ("is_identity", lambda n: not isinstance(n, ODE) and isinstance(n, Eq)
        and _is_identity(n)),
    ("is_closed_numeric", lambda n: not isinstance(n, ODE)
        and isinstance(n, Eq) and not extract_free_variables(n)
        and _is_numeric_only(n.left) and _is_numeric_only(n.right)),
    ("is_positivity_claim", lambda n: not isinstance(n, ODE)
        and _is_positivity_claim(n)),
    ("is_metzler_positivity", lambda n: not isinstance(n, ODE)
        and is_positivity(n)),
    ("is_step_conservation", lambda n: not isinstance(n, ODE)
        and is_discrete_step_conservation(n)),
    ("is_boundary_flow", lambda n: not isinstance(n, ODE)
        and is_nonneg_product(n)),
)
