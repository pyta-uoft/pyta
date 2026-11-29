from __future__ import annotations

from typing import Any, Optional, Union

import astroid
import z3
from astroid import nodes
from pylint.checkers.utils import safe_infer


class Z3ParseException(Exception):
    """
    Raised when a case is not considered when translating an astroid expression node
    into a z3 expression.
    """

    pass


class Z3Parser:
    """
    Class that converts an astroid expression node into a z3 expression.

    Instance attributes:
        - types: dictionary mapping variable names in astroid expression to their type name or z3 variable.
        - parsing_constraints: list of z3 constraints that are generated during parsing.
    """

    node: nodes.NodeNG
    types: dict[str, Union[str, z3.ExprRef]]
    parsing_constraints: list[z3.BoolRef]

    def __init__(self, types: Optional[dict[str, Union[str, z3.ExprRef]]] = None):
        if types is None:
            types = {}
        self.types = types
        self.parsing_constraints = []

    def parse(self, node: nodes.NodeNG) -> z3.ExprRef:
        """
        Convert astroid node to z3 expression and return it.
        If an error is encountered or a case is not considered, return None.
        """
        if isinstance(node, nodes.BoolOp):
            node = self.parse_bool_op(node)
        elif isinstance(node, nodes.UnaryOp):
            node = self.parse_unary_op(node)
        elif isinstance(node, nodes.Compare):
            node = self.parse_compare(node)
        elif isinstance(node, nodes.BinOp):
            node = self.parse_bin_op(node)
        elif isinstance(node, (nodes.Expr, nodes.Assign)):
            node = self.parse(node.value)
        elif isinstance(node, nodes.Const):
            node = self.parse_const(node.value)
        elif isinstance(node, nodes.Name):
            node = self.apply_name(node.name)
        elif isinstance(node, nodes.AssignName):
            node = self.apply_name(node.name)
        elif isinstance(node, (nodes.List, nodes.Tuple, nodes.Set)):
            node = self.parse_container_op(node)
        elif isinstance(node, nodes.Subscript):
            node = self.parse_subscript_op(node)
        elif isinstance(node, nodes.Call):
            return self.parse_call(node)
        else:
            raise Z3ParseException(f"Unhandled node type {type(node)}.")

        return node

    def apply_name(self, name: str) -> z3.ExprRef:
        """
        Set up the appropriate variable representation in Z3 based on name and type.
        If an error is encountered or a case is unconsidered, return None.
        """
        typ = self.types.get(name)
        type_to_z3 = {
            "int": z3.Int,
            "float": z3.Real,
            "bool": z3.Bool,
            "str": z3.String,
        }
        if isinstance(typ, z3.ExprRef):  # the value is already a z3 variable
            x = typ
        elif typ in type_to_z3:  # convert string value to z3 variable
            # suffix !0 is used to indicate the initial version of the variable
            x = type_to_z3[typ](f"{name}!0")
        else:
            raise Z3ParseException(f"Unhandled type {typ}.")

        return x

    def parse_compare(self, node: nodes.Compare) -> z3.ExprRef:
        """Convert an astroid Compare node to z3 expression."""
        left, ops = node.left, node.ops
        left = self.parse(left)
        for item in ops:
            op, right = item
            right = self.parse(right)
            left = self.apply_bin_op(left, op, right)
        return left

    def apply_unary_op(self, left: z3.ExprRef, op: str) -> z3.ExprRef:
        """Apply z3 unary operation indicated by op."""
        if op == "-" and (z3.is_int(left) or z3.is_real(left)):
            return -left

        op_to_z3 = {
            "not": z3.Not,
        }
        if op in op_to_z3:
            left = op_to_z3[op](left)
        else:
            raise Z3ParseException(f"Unhandled unary operation {op}.")

        return left

    def apply_bin_op(
        self, left: z3.ExprRef, op: str, right: Union[z3.ExprRef, list[z3.ExprRef]]
    ) -> z3.ExprRef:
        """Given left, right, op, apply the binary operation."""
        try:
            if op == "+":
                return left + right
            elif op == "-":
                return left - right
            elif op == "*":
                return left * right
            elif op == "/":
                return left / right
            elif op == "**":
                return left**right
            elif op == "%":
                return self.apply_mod_op(left, right)
            elif op == "//":
                return self.apply_floordiv_op(left, right)
            elif op == "==":
                return left == right
            elif op == "!=":
                return left != right
            elif op == "<=":
                return left <= right
            elif op == ">=":
                return left >= right
            elif op == "<":
                return left < right
            elif op == ">":
                return left > right
            elif op == "in":
                return self.apply_in_op(left, right)
            elif op == "not in":
                return self.apply_in_op(left, right, negate=True)
            else:
                raise Z3ParseException(
                    f"Unhandled binary operation {op} with operator types {left} and {right}."
                )
        except TypeError:
            raise Z3ParseException(f"Operation {op} incompatible with types {left} and {right}.")

    def _is_int(self, value: Any) -> bool:
        """Check if value is a Python int or z3 Int expression."""
        return isinstance(value, int) or z3.is_int(value)

    def apply_mod_op(
        self, left: Union[int, z3.ExprRef], right: Union[int, z3.ExprRef, list[z3.ExprRef]]
    ) -> z3.ExprRef:
        """
        Apply Python's % (modulo) operation on left and right.
        Raise Z3ParseException if the operands are not integers.
        """
        if not (self._is_int(left) and self._is_int(right)):
            raise Z3ParseException("% only supported for ints.")

        # Convert to z3.IntVal to prevent ZeroDivisionError if right is 0
        left = z3.IntVal(left) if isinstance(left, int) else left
        right = z3.IntVal(right) if isinstance(right, int) else right

        self.parsing_constraints.append(right != 0)

        # Use z3.If to handle which calculation to perform depending on the divisor's sign.
        # For a negative divisor, negate both operands so the divisor becomes positive
        # and negate the result so the result is the same sign as the divisor.
        return z3.If(right > 0, left % right, -((-left) % (-right)))

    def apply_floordiv_op(
        self, left: Union[int, z3.ExprRef], right: Union[int, z3.ExprRef, list[z3.ExprRef]]
    ) -> z3.ExprRef:
        """
        Apply Python's // (floor division) operation on left and right.
        Raise Z3ParseException if the operands are not integers.
        """
        if not (self._is_int(left) and self._is_int(right)):
            raise Z3ParseException("// only supported for ints.")

        # Convert to z3.IntVal to ensure the division produces an integer result
        left = z3.IntVal(left) if isinstance(left, int) else left
        right = z3.IntVal(right) if isinstance(right, int) else right

        self.parsing_constraints.append(right != 0)

        # Use z3.If to handle which calculation to perform depending on the divisor's sign.
        # The "//" operator is not supported in z3. Use "/" which applies Euclidean division.
        # For a negative divisor, negate both operands. This gives the same quotient
        # but the divisor becomes positive, so the result is rounded down.
        return z3.If(right > 0, left / right, (-left) / (-right))

    def apply_bool_op(self, op: str, values: Union[z3.ExprRef, list[z3.ExprRef]]) -> z3.ExprRef:
        """Apply boolean operation given by op to values."""
        op_to_z3 = {
            "and": z3.And,
            "or": z3.Or,
            "not": z3.Not,
        }
        if op in op_to_z3:
            value = op_to_z3[op](values)
        else:
            raise Z3ParseException(f"Unhandled boolean operation {op}.")

        return value

    def parse_unary_op(self, node: nodes.UnaryOp) -> z3.ExprRef:
        """Convert an astroid UnaryOp node to a z3 expression."""
        left, op = node.operand, node.op
        left = self.parse(left)
        return self.apply_unary_op(left, op)

    def parse_bin_op(self, node: nodes.BinOp) -> z3.ExprRef:
        """Convert an astroid BinOp node to a z3 expression."""
        left, op, right = node.left, node.op, node.right
        left = self.parse(left)
        right = self.parse(right)

        return self.apply_bin_op(left, op, right)

    def parse_bool_op(self, node: nodes.BoolOp) -> z3.ExprRef:
        """Convert an astroid BoolOp node to a z3 expression."""
        op, values = node.op, node.values
        values = [self.parse(x) for x in values]

        return self.apply_bool_op(op, values)

    def parse_const(self, value: Any) -> z3.ExprRef:
        """Convert a Python constant to a z3 expression."""
        if isinstance(value, bool):
            return z3.BoolVal(value)
        elif isinstance(value, int):
            return z3.IntVal(value)
        elif isinstance(value, float):
            return z3.RealVal(value)
        elif isinstance(value, str):
            return z3.StringVal(value)
        else:
            raise Z3ParseException(f"Unsupported constant type {type(value)}.")

    def parse_container_op(
        self, node: Union[nodes.List, nodes.Set, nodes.Tuple]
    ) -> list[z3.ExprRef]:
        """Convert an astroid List, Set, Tuple node to a list of z3 expressions."""
        return [self.parse(element) for element in node.elts]

    def apply_in_op(
        self,
        left: Union[z3.ExprRef, str],
        right: Union[z3.ExprRef, list[z3.ExprRef], str],
        negate: bool = False,
    ) -> z3.ExprRef:
        """
        Apply `in` or `not in` operator on a list or string and return the
        resulting z3 expression. Raise Z3ParseException if the operands
        do not support `in` operator
        """
        if isinstance(right, list):  # container type (list/set/tuple)
            return (
                z3.And(*[left != element for element in right])
                if negate
                else z3.Or(*[left == element for element in right])
            )
        elif isinstance(left, (str, z3.SeqRef)) and isinstance(
            right, (str, z3.SeqRef)
        ):  # string literal or variable
            return z3.Not(z3.Contains(right, left)) if negate else z3.Contains(right, left)
        else:
            op = "not in" if negate else "in"
            raise Z3ParseException(
                f"Unhandled binary operation {op} with operator types {left} and {right}."
            )

    def _parse_number_literal(self, node: nodes.NodeNG) -> Optional[Union[int, float]]:
        """
        If the subtree from `node` represent a number literal, return the value
        Otherwise, return None
        """
        # positive number
        if isinstance(node, nodes.Const) and isinstance(node.value, (int, float)):
            return node.value
        # negative number
        elif (
            isinstance(node, nodes.UnaryOp)
            and node.op == "-"
            and isinstance(node.operand, nodes.Const)
            and isinstance(node.operand.value, (int, float))
        ):
            return -node.operand.value
        else:
            return None

    def _parse_string_index(self, node: nodes.NodeNG, value: z3.SeqRef) -> Optional[z3.ArithRef]:
        """
        Parse a numeric index for a string, returning None if the index is not an integer.
        Negative indexes are translated to their positive equivalent.
        """
        index = self._parse_number_literal(node)
        if not isinstance(index, int):
            return None
        if index < 0:
            return z3.Length(value) + index
        return z3.IntVal(index)

    def _parse_slice_lower_bound(
        self, node: Optional[nodes.NodeNG], value: z3.SeqRef
    ) -> Optional[z3.ArithRef]:
        """
        Parse a slice lower bound, using zero when the bound is omitted.
        If the bound is negative, it gets clamped to zero.
        """
        if node is None:
            return z3.IntVal(0)

        index = self._parse_string_index(node, value)
        return None if index is None else z3.If(index < 0, 0, index)

    def _parse_slice_upper_bound(
        self, node: Optional[nodes.NodeNG], value: z3.SeqRef
    ) -> Optional[z3.ArithRef]:
        """Parse a slice upper bound, using the string length when it is omitted."""
        if node is None:
            return z3.Length(value)
        return self._parse_string_index(node, value)

    def _parse_string_slice(self, slice_node: nodes.Slice, value: z3.SeqRef) -> z3.ExprRef:
        """Convert a string slice into a Z3 expression."""
        step = 1 if slice_node.step is None else self._parse_number_literal(slice_node.step)

        # Negative steps are not currently supported
        if not isinstance(step, int) or step <= 0:
            raise Z3ParseException(f"Invalid string slice step {step}")

        # Unit step
        if step == 1:
            lower = self._parse_slice_lower_bound(slice_node.lower, value)
            upper = self._parse_slice_upper_bound(slice_node.upper, value)
            if lower is None or upper is None:
                raise Z3ParseException(f"Invalid slicing indexes {lower}, {upper}, {step}")
            return z3.SubString(value, lower, upper - lower)

        # Positive step
        lower = 0 if slice_node.lower is None else self._parse_number_literal(slice_node.lower)
        upper = None if slice_node.upper is None else self._parse_number_literal(slice_node.upper)
        if not isinstance(lower, int) or not isinstance(upper, int) or lower < 0 or upper < 0:
            raise Z3ParseException(
                "Unable to convert a slicing operation with a non-unit step length and indeterminate bounds"
            )

        substrings = [z3.SubString(value, i, 1) for i in range(lower, upper, step)]
        return z3.Concat(*substrings) if substrings else z3.StringVal("")

    def parse_subscript_op(self, node: nodes.Subscript) -> z3.ExprRef:
        """
        Convert an astroid Subscript node to z3 expression.
        This method only supports string values and integer literal (both positive and negative) indexes
        """
        value = self.parse(node.value)
        slice = node.slice

        # check for invalid node type
        if not z3.is_seq(value):
            raise Z3ParseException(f"Unhandled subscript operand type {value}")

        # handle slicing
        if isinstance(slice, nodes.Slice):
            return self._parse_string_slice(slice, value)

        # handle indexing
        index = self._parse_string_index(slice, value)
        if index is not None:
            self.parsing_constraints.append(z3.And(index >= 0, index < z3.Length(value)))
            return z3.SubString(value, index, 1)

        raise Z3ParseException(f"Unhandled subscript operator type {slice}")

    def parse_arguments(self, node: nodes.Arguments) -> dict[str, z3.ExprRef]:
        """Convert an astroid Arguments node's parameters to z3 variables."""
        z3_vars = {}

        annotations = node.annotations
        arguments = node.args
        for ann, arg in zip(annotations, arguments):
            if ann is None:
                continue

            inferred = safe_infer(ann)
            if inferred is None or not isinstance(inferred, nodes.ClassDef):
                continue

            self.types[arg.name] = inferred.name

            if arg.name in self.types and self.types[arg.name] in {"int", "float", "bool", "str"}:
                z3_vars[arg.name] = self.parse(arg)

        return z3_vars

    def parse_call(self, node: nodes.Call) -> Union[z3.ExprRef, list[z3.ExprRef]]:
        """
        Convert built-in Python function calls to z3 expressions.
        """
        if not isinstance(node.func, nodes.Name):
            raise Z3ParseException(f"Unsupported call target {node.func}")
        # Reject calls that inlcude keyword arguments
        if node.keywords:
            raise Z3ParseException(f"Unsupported call with keyword arguments {node.keywords}")
        if node.func.name in {"set", "list", "tuple"}:
            return self.parse_container_call(node)
        elif node.func.name == "len":
            return self.parse_len_call(node)
        elif node.func.name == "abs":
            return self.parse_abs_call(node)
        elif node.func.name == "round":
            return self.parse_round_call(node)
        elif node.func.name == "sum":
            return self.parse_sum_call(node)
        elif node.func.name in {"min", "max"}:
            return self.parse_min_max_call(node)
        else:
            raise Z3ParseException(f"Unsupported built-in call {node.func.name}")

    def parse_container_call(self, node: nodes.Call) -> Union[z3.ExprRef, list[z3.ExprRef]]:
        """
        Convert a set(), list(), or tuple() call node into a list of z3 expressions.
        This handles both empty and non-empty calls, including nested container expressions
        """
        if not node.args:
            return []
        elif len(node.args) == 1:
            parsed = self.parse(node.args[0])
            if not isinstance(parsed, list):
                raise Z3ParseException(
                    f"Expected a list from parse(arg), got {type(parsed)} instead"
                )
            return parsed
        else:
            return [self.parse(arg) for arg in node.args]

    def parse_len_call(self, node: nodes.Call) -> z3.ArithRef:
        """
        Convert a len() call node into a z3 expression.
        Currently only supports strings and list literal arguments.
        """
        parsed = self._parse_single_arg(node)
        if isinstance(parsed, list):  # list literal
            return z3.IntVal(len(parsed))
        if not z3.is_seq(parsed):
            raise Z3ParseException(f"len() call argument must be a sequence, got {type(parsed)}")
        return z3.Length(parsed)

    def parse_abs_call(self, node: nodes.Call) -> z3.ArithRef:
        """
        Convert an abs() call node into a z3 expression.
        """
        parsed = self._parse_single_arg(node)
        if not z3.is_int(parsed) and not z3.is_real(parsed):
            raise Z3ParseException(
                f"abs() call argument must be an int or real, got {type(parsed)}"
            )
        return z3.If(parsed >= 0, parsed, -parsed)

    def parse_round_call(self, node: nodes.Call) -> z3.ArithRef:
        """
        Convert a round() call node into a z3 expression.
        """
        parsed = self._parse_single_arg(node)
        if not z3.is_int(parsed) and not z3.is_real(parsed):
            raise Z3ParseException(
                f"round() call argument must be an int or real, got {type(parsed)}"
            )
        if z3.is_int(parsed):
            return parsed
        floor = z3.ToInt(parsed)
        # Python round() rounds to the nearest even number when the fractional part is exactly 0.5
        return z3.If(
            parsed - floor < 0.5,
            floor,
            z3.If(parsed - floor > 0.5, floor + 1, z3.If(floor % 2 == 0, floor, floor + 1)),
        )

    def parse_sum_call(self, node: nodes.Call) -> z3.ArithRef:
        """
        Convert a sum() call node into a z3 expression.
        Currently only supports a single argument that is a list literal.
        """
        parsed = self._parse_single_arg(node)
        if not isinstance(parsed, list):
            raise Z3ParseException(f"sum() call argument must be a list, got {type(parsed)}")
        if not all(z3.is_int(x) or z3.is_real(x) for x in parsed):
            raise Z3ParseException("sum() call argument must be a list of int or real values")
        # z3.Sum([]) returns Python int 0. Wrap it in z3.IntVal
        if not parsed:
            return z3.IntVal(0)
        return z3.Sum(parsed)

    def parse_min_max_call(self, node: nodes.Call) -> z3.ArithRef:
        """
        Convert a min() or max() call node into a z3 expression.
        Currently supports either a single list literal argument or multiple numeric arguments.
        """
        if len(node.args) == 1:
            parsed = self.parse(node.args[0])
            if not isinstance(parsed, list):
                raise Z3ParseException(f"{node.func.name}() call argument must be a list")
        else:
            parsed = [self.parse(arg) for arg in node.args]
        if not parsed:
            raise Z3ParseException(f"{node.func.name}() call must have at least one argument")
        if not all(z3.is_int(value) or z3.is_real(value) for value in parsed):
            raise Z3ParseException(f"{node.func.name}() arguments must be numeric")

        result = parsed[0]
        for value in parsed[1:]:
            if node.func.name == "min":
                result = z3.If(result <= value, result, value)
            else:  # max
                result = z3.If(result >= value, result, value)
        return result

    def _parse_single_arg(self, node: nodes.Call) -> z3.ExprRef:
        """
        Parse a call node that takes exactly one argument and return the parsed argument.
        """
        if len(node.args) != 1:
            raise Z3ParseException(f"Call takes exactly one argument, got {len(node.args)}")
        return self.parse(node.args[0])
