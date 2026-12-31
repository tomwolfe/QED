"""Pure AST-driven tactic selection policy for QED."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence

from parser import ASTNode, ODE, SHAPE_CLASSIFIERS, extract_free_variables


_TACTIC_STEPS: Dict[str, str] = {
    'intros': 'intros',
    'intro': 'intro',
    'dsimp': 'dsimp',
    'field_simp': 'field_simp',
    'ring': 'ring',
    'ring_nf': 'ring_nf',
    'linarith': 'linarith',
    'positivity': 'positivity',
    'norm_num': 'norm_num',
    'decide': 'decide',
    'omega': 'omega',
    'simp': 'simp',
    'simp_mul_div': 'simp [mul_sub, mul_div_assoc]',
    'rfl': 'rfl',
    'refl': 'refl',
    'assumption': 'assumption',
}

def compose_tactic(steps: Sequence[str]) -> str:
    """Render a chain of atomic steps as ONE Lean tactic block.

    ``compose_tactic(['field_simp', 'ring'])`` is ``'field_simp; ring'``: the
    combination is derived from the steps, not pasted in as a literal.
    """
    return '; '.join(_TACTIC_STEPS.get(step, step) for step in steps)

@dataclass
class StatementShape:
    """The facts about a statement that the tactic policy decides on.

    Every field is read off the statement's AST.  ``node`` is None when the
    statement could not be parsed at all; the policy then assumes the
    weakest facts (no division, no power, no numerals), which keeps the
    selection fail-safe rather than arbitrary.
    """

    node: Optional[ASTNode] = None
    free_vars: List[str] = field(default_factory=list)
    is_derivative: bool = False
    is_identity: bool = False
    is_closed_numeric: bool = False
    has_division: bool = False
    has_field_division: bool = False
    has_power: bool = False
    has_numeral: bool = False
    has_numeric_ops: bool = False
    is_inequality: bool = False
    is_strict: bool = False
    is_positivity_claim: bool = False
    is_metzler_positivity: bool = False
    is_step_conservation: bool = False
    is_boundary_flow: bool = False

@dataclass
class GoalState:
    """What the prover knows about the goal it has to close.

    The goal itself is only ONE part of the state: the local hypotheses
    decide whether the goal is already in the context, and the ambient
    type decides whether it is a decidable proposition.
    """

    text: str = ''
    node: Optional[ASTNode] = None
    shape: StatementShape = field(default_factory=StatementShape)
    hypotheses: List[str] = field(default_factory=list)
    expected_type: str = ''

def _shape_from_node(node: Optional[ASTNode]) -> StatementShape:
    """Read the policy's facts about *node* through the single parser table."""
    shape = StatementShape(node=node)
    if node is None:
        return shape
    subject = node.rhs if isinstance(node, ODE) else node
    shape.free_vars = extract_free_variables(subject)
    for field_name, classifier in SHAPE_CLASSIFIERS:
        setattr(shape, field_name, bool(classifier(node)))
    return shape

def _plan_for_shape(shape: StatementShape) -> List[List[str]]:
    """The tactic chains *shape* makes worth trying, most specific first.

    Each chain is a list of ATOMIC STEP NAMES; the caller renders it with
    :func:`compose_tactic`.  The order is the policy: the most specific
    shape gets the most specific chain, and the generic tactics are only
    appended as a fallback by the caller.
    """
    # A closed numeric equality: ``simp``/``decide`` discharge it without
    # assuming anything, and they are a stronger credibility signal than
    # ``rfl``.
    if shape.is_closed_numeric:
        return [['simp'], ['decide'], ['norm_num'], ['ring']]
    # A rate-of-change statement: ``dsimp`` normalizes the derivative head,
    # ``field_simp`` clears the divisions, ``ring`` closes the identity.
    if shape.is_derivative:
        return [
            ['intros', 'dsimp', 'field_simp', 'ring'],
            ['intros', 'field_simp', 'ring'],
            ['dsimp'], ['field_simp'], ['ring_nf'], ['simp'],
            ['norm_num'], ['decide'],
        ]
    # A reflexive statement: both sides are structurally equal.
    if shape.is_identity:
        return [['rfl'], ['simp'], ['refl']]
    # A Jacobian off-diagonal (Metzler) positivity claim.
    if shape.is_metzler_positivity:
        return [
            ['intros', 'positivity'], ['positivity'],
            ['intros', 'field_simp', 'ring'],
        ]
    # A discrete-step conservation claim.
    if shape.is_step_conservation:
        return [
            ['intros', 'field_simp', 'ring'], ['field_simp'],
            ['ring'], ['intros', 'positivity'],
        ]
    # A boundary inflow non-negativity claim: (E / F) * A >= 0.
    if shape.is_boundary_flow:
        return [
            ['intros', 'positivity'],
            ['intros', 'field_simp', 'linarith'],
            ['intros', 'field_simp', 'ring'],
            ['positivity'], ['linarith'],
        ]
    # A strict inequality over a division: a positivity claim about the
    # ratio, discharged by ``positivity`` over the positivity hypotheses.
    if shape.is_strict and shape.has_division:
        return [
            ['intros', 'positivity'],
            ['intros', 'field_simp', 'positivity'],
            ['positivity'],
        ]
    # A field statement: the division is symbolic, so the divisions have to
    # be cleared before any polynomial tactic applies.
    if shape.has_field_division:
        return [
            ['intros', 'positivity'],
            ['intros', 'field_simp', 'ring'],
            ['intros', 'dsimp', 'field_simp', 'ring'],
            ['intros', 'simp_mul_div', 'ring'],
            ['intro'], ['dsimp'], ['field_simp'], ['simp_mul_div'],
            ['ring_nf'], ['linarith'], ['simp'], ['norm_num'],
        ]
    # A division over an exact numeric denominator.
    if shape.has_division:
        return [
            ['intros', 'positivity'],
            ['intros', 'field_simp', 'ring'],
            ['field_simp'], ['ring'], ['norm_num'], ['simp'],
        ]
    # An ordered claim.
    if shape.is_inequality:
        return [
            ['intros', 'positivity'],
            ['intros', 'linarith'],
            ['linarith'], ['omega'], ['simp'], ['norm_num'],
        ]
    # A polynomial identity.
    if shape.has_power:
        return [['ring'], ['simp'], ['linarith'], ['norm_num']]
    # Anything else.
    return [['rfl'], ['simp'], ['norm_num'], ['decide'], ['ring']]
