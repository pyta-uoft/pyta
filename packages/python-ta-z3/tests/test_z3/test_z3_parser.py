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


def test_reject_built_in_call_with_keyword() -> None:
    """Test that built-in function calls with a keyword argument raises a Z3ParseException."""
    parser = Z3Parser()
    with pytest.raises(Z3ParseException):
        parser.parse(extract_node("sum([1, 2, 3], start=0)"))


def test_parse_len_call_with_string() -> None:
    """Test that len() call with a string literal argument is correctly parsed."""
    parser = Z3Parser()
    expr = parser.parse(extract_node('len("This string is 28 chars long")'))
    assert z3.eq(z3.simplify(expr), z3.IntVal(28))


def test_parse_len_call_with_string_variable() -> None:
    """Test that len() call with a variable string argument is correctly parsed."""
    parser = Z3Parser({"s": z3.String("s")})
    expr = parser.parse(extract_node("len(s)"))
    assert z3.eq(z3.simplify(expr), z3.Length(z3.String("s")))


def test_parse_len_call_with_literal_list() -> None:
    """Test that len() call with a list literal argument is correctly parsed."""
    parser = Z3Parser()
    expr = parser.parse(extract_node("len([1, 2, 3, 4, 5])"))
    assert z3.eq(z3.simplify(expr), z3.IntVal(5))


def test_reject_len_call_with_non_sequence() -> None:
    """Test that len() call with a non-sequence argument raises a Z3ParseException."""
    parser = Z3Parser()
    with pytest.raises(Z3ParseException):
        parser.parse(extract_node("len(4)"))


def test_parse_abs_call_with_negative_int() -> None:
    """Test that abs() call with a negative integer argument is correctly parsed."""
    parser = Z3Parser()
    expr = parser.parse(extract_node("abs(-10)"))
    assert z3.eq(z3.simplify(expr), z3.IntVal(10))


def test_parse_abs_call_with_negative_real() -> None:
    """Test that abs() call with a negative real argument is correctly parsed."""
    parser = Z3Parser()
    expr = parser.parse(extract_node("abs(-3.14)"))
    assert z3.eq(z3.simplify(expr), z3.RealVal(3.14))


def test_parse_abs_call_with_positive_int() -> None:
    """Test that abs() call with a positive integer argument is correctly parsed."""
    parser = Z3Parser()
    expr = parser.parse(extract_node("abs(1)"))
    assert z3.eq(z3.simplify(expr), z3.IntVal(1))


def test_reject_abs_call_with_non_numeric() -> None:
    """Test that abs() call with a non-numeric argument raises a Z3ParseException."""
    parser = Z3Parser()
    with pytest.raises(Z3ParseException):
        parser.parse(extract_node('abs("not a number")'))


def test_parse_round_call_with_positive_float() -> None:
    """Test that round() call with a positive float argument is correctly parsed."""
    parser = Z3Parser()
    expr = parser.parse(extract_node("round(3.75)"))
    assert z3.eq(z3.simplify(expr), z3.IntVal(4))


def test_parse_round_call_with_negative_float() -> None:
    """Test that round() call with a negative float argument is correctly parsed."""
    parser = Z3Parser()
    expr = parser.parse(extract_node("round(-2.394)"))
    assert z3.eq(z3.simplify(expr), z3.IntVal(-2))


def test_parse_round_call_with_even_to_half() -> None:
    """Test that round() call with an even integer portion ending in .5 is correctly parsed."""
    parser = Z3Parser()
    expr = parser.parse(extract_node("round(2.5)"))
    assert z3.eq(z3.simplify(expr), z3.IntVal(2))


def test_parse_round_call_with_odd_to_half() -> None:
    """Test that round() call with a odd integer portion ending in .5 is correctly parsed."""
    parser = Z3Parser()
    expr = parser.parse(extract_node("round(-3.5)"))
    assert z3.eq(z3.simplify(expr), z3.IntVal(-4))


def test_reject_round_call_with_int() -> None:
    """Test that round() call with an integer argument is correctly parsed."""
    parser = Z3Parser()
    expr = parser.parse(extract_node("round(5)"))
    assert z3.eq(z3.simplify(expr), z3.IntVal(5))


def test_reject_round_call_with_non_numeric() -> None:
    """Test that round() call with a non-numeric argument raises a Z3ParseException."""
    parser = Z3Parser()
    with pytest.raises(Z3ParseException):
        parser.parse(extract_node('round("not a number")'))


def test_parse_sum_call_with_list_literal() -> None:
    """Test that sum() call with a list literal argument is correctly parsed."""
    parser = Z3Parser()
    expr = parser.parse(extract_node("sum([4, 3, 2, 1])"))
    assert z3.eq(z3.simplify(expr), z3.IntVal(10))


def test_parse_sum_call_with_empty_list() -> None:
    """Test that sum() call with an empty list literal argument is correctly parsed."""
    parser = Z3Parser()
    expr = parser.parse(extract_node("sum([])"))
    assert z3.eq(z3.simplify(expr), z3.IntVal(0))


def test_reject_sum_call_with_non_list() -> None:
    """Test that sum() call with a non-list argument raises a Z3ParseException."""
    parser = Z3Parser()
    with pytest.raises(Z3ParseException):
        parser.parse(extract_node("sum(5)"))


def test_parse_min_call_with_list_literal() -> None:
    """Test that min() call with a list literal argument is correctly parsed."""
    parser = Z3Parser()
    expr = parser.parse(extract_node("min([2, 8, 5, 1])"))
    assert z3.eq(z3.simplify(expr), z3.IntVal(1))


def test_parse_min_call_with_multiple_args() -> None:
    """Test that min() call with multiple numeric arguments is correctly parsed."""
    parser = Z3Parser()
    expr = parser.parse(extract_node("min(10.4, 3.6, 0, -3.2, 5.8)"))
    assert z3.eq(z3.simplify(expr), z3.RealVal(-3.2))


def test_reject_min_call_with_no_args() -> None:
    """Test that min() call with no arguments raises a Z3ParseException."""
    parser = Z3Parser()
    with pytest.raises(Z3ParseException):
        parser.parse(extract_node("min()"))


def test_reject_min_call_with_non_numeric_arg() -> None:
    """Test that min() call with a non-numeric argument raises a Z3ParseException."""
    parser = Z3Parser()
    with pytest.raises(Z3ParseException):
        parser.parse(extract_node('min(1, 2, "not a number")'))


def test_reject_min_call_with_non_list_single_arg() -> None:
    """Test that min() call with a single non-list argument raises a Z3ParseException."""
    parser = Z3Parser()
    with pytest.raises(Z3ParseException):
        parser.parse(extract_node("min(5)"))


def test_parse_max_call_with_list_literal() -> None:
    """Test that max() call with a list literal argument is correctly parsed."""
    parser = Z3Parser()
    expr = parser.parse(extract_node("max([2, 8, 5, 1])"))
    assert z3.eq(z3.simplify(expr), z3.IntVal(8))


def test_parse_max_call_with_multiple_args() -> None:
    """Test that max() call with multiple numeric arguments is correctly parsed."""
    parser = Z3Parser()
    expr = parser.parse(extract_node("max(10.4, 3.6, 0, -3.2, 5.8)"))
    assert z3.eq(z3.simplify(expr), z3.RealVal(10.4))
