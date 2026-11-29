"""Tests for Z3Parser in python_ta_z3."""

import itertools

import pytest
import z3
from astroid import extract_node
from python_ta_z3.z3_parser import Z3ParseException, Z3Parser


def test_z3_parser_assignment() -> None:
    assignment = "n = 2 + 3"

    node = extract_node(assignment)
    parser = Z3Parser()
    assert z3.simplify(parser.parse(node)).as_long() == 5


def _value(z3_expr: int | z3.ExprRef) -> int:
    """Convert a Z3 expression to a Python integer."""
    return z3.simplify(z3_expr).as_long() if z3.is_int(z3_expr) else z3_expr


def _is_unsat(*formulas: z3.BoolRef) -> bool:
    """Check if the conjunction of the given formulas is unsatisfiable."""
    solver = z3.Solver()
    solver.add(*formulas)
    return solver.check() == z3.unsat


@pytest.mark.parametrize("a,b", list(itertools.product(range(-5, 5), [-3, -2, 2, 3])))
def test_apply_mod_op_matches_python(a, b) -> None:
    """Test that apply_mod_op method matches Python's modulo operation."""
    parser = Z3Parser()
    expected = a % b
    assert _value(parser.apply_mod_op(a, b)) == expected
    assert _value(parser.apply_mod_op(z3.IntVal(a), z3.IntVal(b))) == expected
    assert _value(parser.apply_mod_op(z3.IntVal(a), b)) == expected
    assert _value(parser.apply_mod_op(a, z3.IntVal(b))) == expected


@pytest.mark.parametrize("a,b", list(itertools.product(range(-5, 5), [-3, -2, 2, 3])))
def test_apply_floordiv_op_matches_python(a, b) -> None:
    """Test that apply_floordiv_op method matches Python's floor division operation."""
    parser = Z3Parser()
    expected = a // b
    assert _value(parser.apply_floordiv_op(a, b)) == expected
    assert _value(parser.apply_floordiv_op(z3.IntVal(a), z3.IntVal(b))) == expected
    assert _value(parser.apply_floordiv_op(z3.IntVal(a), b)) == expected
    assert _value(parser.apply_floordiv_op(a, z3.IntVal(b))) == expected


@pytest.mark.parametrize("method_name", ["apply_mod_op", "apply_floordiv_op"])
@pytest.mark.parametrize("zero", [0, z3.IntVal(0)])
def test_zero_divisor_records_unsatisfiable_constraint(method_name, zero):
    """Test that applying modulo or floor division with a zero divisor records an unsatisfiable constraint."""
    parser = Z3Parser()
    getattr(parser, method_name)(5, zero)
    assert len(parser.parsing_constraints) == 1
    assert _is_unsat(*parser.parsing_constraints)


@pytest.mark.parametrize("operator", ["//", "%"])
@pytest.mark.parametrize("rhs", [0, 2])
def test_zero_divisior_comparison_is_unsatisfiable(operator, rhs) -> None:
    """Test that comparison with a zero divisor is unsatisfiable."""
    node = extract_node(f"x {operator} 0 == {rhs}")
    parser = Z3Parser({"x": "int"})
    expr = parser.parse(node)
    assert _is_unsat(expr, *parser.parsing_constraints)


@pytest.mark.parametrize(
    "left,right",
    [
        (z3.Real("r"), 2),  # real operand
        (2.5, 2),  # python float
        ("abc", 2),  # string
    ],
)
def test_apply_mod_floordiv_reject_non_ints(left, right) -> None:
    """Test that applying modulo and floor division to non-integer operands raises a Z3ParseException."""
    parser = Z3Parser()
    for method in (parser.apply_mod_op, parser.apply_floordiv_op):
        with pytest.raises(Z3ParseException):
            method(left, right)


@pytest.mark.parametrize(
    "source, expected",
    [
        ("python[2]", "t"),
        ("python[-2]", "o"),
        ("python[-4:-1]", "tho"),
        ("python[-4:]", "thon"),
        ("python[:-1]", "pytho"),
        ("python[-10::1]", "python"),
        ("python[-10:-1:1]", "pytho"),
        ("python[:-10:1]", ""),
        ("python[10::1]", ""),
        ("python[:10:1]", "python"),
        ("python[1:5:2]", "yh"),
        ("python[:5:4]", "po"),
        ("python[2:6:3]", "tn"),
    ],
)
def test_parse_subscript_op_with_negative_indexes(source, expected) -> None:
    """Test that both positive and negative string indexes and slices are supported."""
    parser = Z3Parser({"python": z3.StringVal("python")})
    actual = parser.parse_subscript_op(extract_node(source))
    assert z3.eq(z3.simplify(actual), z3.StringVal(expected))


@pytest.mark.parametrize(
    "source",
    [
        "python[::-1]",
        "python[5:1:-2]",
    ],
)
def test_parse_subscript_op_rejects_negative_steps(source) -> None:
    """Test that string slices with negative steps are rejected."""
    parser = Z3Parser({"python": z3.StringVal("python")})
    with pytest.raises(Z3ParseException):
        parser.parse_subscript_op(extract_node(source))


@pytest.mark.parametrize(
    "source, expected_unsat",
    [
        ('python[0] == "p"', False),
        ('python[5] == "n"', False),
        ('python[-1] == "n"', False),
        ('python[-6] == "p"', False),
        ('python[6] == ""', True),
        ('python[-7] == ""', True),
    ],
)
def test_parse_subscript_op_index_bounds(source, expected_unsat) -> None:
    """Test that index bound constraints are correctly added for string indexing."""
    parser = Z3Parser({"python": z3.StringVal("python")})
    expr = parser.parse(extract_node(source))
    assert _is_unsat(expr, *parser.parsing_constraints) is expected_unsat
