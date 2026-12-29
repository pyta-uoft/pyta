from __future__ import annotations

import logging
from typing import TYPE_CHECKING, Any, Dict, Generator, List, Optional, Set

if TYPE_CHECKING:
    try:
        from z3 import ExprRef
    except ImportError:
        ExprRef = Any

from astroid.nodes import (
    AnnAssign,
    Arguments,
    Assign,
    AssignName,
    AugAssign,
    Break,
    Continue,
    For,
    NodeNG,
    Raise,
    Return,
    While,
)

# Global z3
z3 = Any


class ControlFlowGraph:
    """A graph representing the control flow of a Python program."""

    start: CFGBlock
    end: CFGBlock
    # The unique id of this cfg. Defaults to 0 if not initialized in a CFGVisitor instance.
    cfg_id: int
    # block_count is used as an "autoincrement" to ensure the block ids are unique.
    block_count: int
    # blocks (with at least one statement) that will never be executed in runtime.
    unreachable_blocks: Set[CFGBlock]
    # z3 constraints of preconditions
    precondition_constraints: List[ExprRef]
    # map from variable names to z3 variables
    z3_vars: Dict[str, ExprRef]
    # z3 enabled option
    z3_enabled: bool

    def __init__(self, cfg_id: int = 0, z3_enabled: bool = False) -> None:
        self.block_count = 0
        self.cfg_id = cfg_id
        self.unreachable_blocks = set()
        self.start = self.create_block()
        self.end = self.create_block()
        self.z3_vars = {}
        self.precondition_constraints = []
        global z3
        if z3_enabled:
            try:
                import z3 as z3_module

                z3 = z3_module
            except ImportError:
                # Reset z3_enabled to prevent further use of z3 module
                logging.error("Failed to import z3 module. Disabling z3 features.")
                self.z3_enabled = False
            else:
                self.z3_enabled = True
        else:
            self.z3_enabled = False

    def add_arguments(self, args: Arguments) -> None:
        self.start.add_statement(args)
        args.parent.cfg = self
        args.parent.cfg_block = self.start

        if self.z3_enabled:
            try:
                from python_ta_z3 import Z3Parser

            except ImportError:
                logging.error("Failed to import Z3Parser despite Z3 being enabled.")
                return
            # Parse types
            parser = Z3Parser()
            z3_vars = parser.parse_arguments(args)
            self.z3_vars.update(z3_vars)

    def create_block(
        self,
        pred: Optional[CFGBlock] = None,
        edge_label: Optional[Any] = None,
        edge_condition: Optional[NodeNG] = None,
        edge_negate: Optional[bool] = None,
    ) -> CFGBlock:
        """Create a new CFGBlock for this graph.

        If pred is specified, set that block as a predecessor of the new block.

        If edge_label is specified, set the corresponding edge in the CFG with that label.

        If edge_condition is specified, store the condition node in the corresponding edge.

        edge_negate is not None only if edge_condition is specified
        """
        new_block = CFGBlock(self.block_count)
        self.unreachable_blocks.add(new_block)

        self.block_count += 1
        if pred:
            self.link_or_merge(pred, new_block, edge_label, edge_condition, edge_negate)
        return new_block

    def link(self, source: CFGBlock, target: CFGBlock) -> None:
        """Link source to target."""
        if not source.is_jump():
            CFGEdge(source, target)

    def link_or_merge(
        self,
        source: CFGBlock,
        target: CFGBlock,
        edge_label: Optional[Any] = None,
        edge_condition: Optional[NodeNG] = None,
        edge_negate: Optional[bool] = None,
    ) -> None:
        """Link source to target, or merge source into target if source is empty.

        An "empty" node for this purpose is when source has no statements.

        source with a jump statement cannot be further linked or merged to
        another target.

        If edge_label is specified, set the corresponding edge in the CFG with that label.

        If edge_condition is specified, store the condition node in the corresponding edge.

        edge_negate is not None only if edge_condition is specified
        """
        if source.is_jump():
            return
        if source.statements == []:
            if source is self.start:
                self.start = target
            else:
                for edge in source.predecessors:
                    edge.target = target
                    target.predecessors.append(edge)
            # source is a utility block that helps build the cfg that does not
            # represent any part of the program so it is redundant.
            self.unreachable_blocks.remove(source)
        else:
            CFGEdge(source, target, edge_label, edge_condition, edge_negate)

    def multiple_link_or_merge(self, source: CFGBlock, targets: List[CFGBlock]) -> None:
        """Link source to multiple target, or merge source into targets if source is empty.

        An "empty" node for this purpose is when source has no statements.

        source with a jump statement cannot be further linked or merged to
        another target.

        Precondition:
            - source != cfg.start
        """
        if source.statements == []:
            for edge in source.predecessors:
                for t in targets:
                    CFGEdge(edge.source, t)
                edge.source.successors.remove(edge)
            source.predecessors = []
            self.unreachable_blocks.remove(source)
        else:
            for target in targets:
                self.link(source, target)

    def get_blocks(self, only_feasible: bool = False) -> Generator[CFGBlock, None, None]:
        """Generate a sequence of all blocks in this graph.

        When only_feasible is True, only generate blocks feasible from start based on edge z3 constraints.
        """
        yield from self._get_blocks(self.start, set(), only_feasible)

    def _get_blocks(
        self, block: CFGBlock, visited: Set[int], only_feasible: bool
    ) -> Generator[CFGBlock, None, None]:
        if block.id in visited:
            return

        yield block
        visited.add(block.id)

        for edge in block.successors:
            if not only_feasible or edge.is_feasible:
                yield from self._get_blocks(edge.target, visited, only_feasible)

    def get_blocks_postorder(self, only_feasible: bool = False) -> Generator[CFGBlock, None, None]:
        """Return the sequence of all blocks in this graph in the order of
        a post-order traversal.

        When only_feasible is True, only generate blocks feasible from start based on edge z3 constraints.
        """
        yield from self._get_blocks_postorder(self.start, set(), only_feasible)

    def _get_blocks_postorder(
        self, block: CFGBlock, visited: Set[int], only_feasible: bool
    ) -> Generator[CFGBlock, None, None]:
        if block.id in visited:
            return

        visited.add(block.id)
        for succ in block.successors:
            if not only_feasible or succ.is_feasible:
                yield from self._get_blocks_postorder(succ.target, visited, only_feasible)

        yield block

    def get_edges(self) -> Generator[CFGEdge, None, None]:
        """Generate a sequence of all edges in this graph."""
        yield from self._get_edges(self.start, set())

    def _get_edges(self, block: CFGBlock, visited: Set[int]) -> Generator[CFGEdge, None, None]:
        if block.id in visited:
            return

        visited.add(block.id)

        for edge in block.successors:
            yield edge
            yield from self._get_edges(edge.target, visited)

    def get_paths(self) -> List[List[CFGEdge]]:
        """Get edges that represent paths from start to end node in depth-first order."""
        paths = []

        def _dfs(
            current_edge: CFGEdge,
            current_path: List[CFGEdge],
            visited_edges: Set[CFGEdge],
            visited_nodes: Set[CFGBlock],
        ):
            if current_edge in visited_edges:
                return

            visited_edges.add(current_edge)
            current_path.append(current_edge)
            visited_nodes.add(current_edge.source)

            if (
                current_edge.target == self.end
                or current_edge.target in visited_nodes
                or set(current_edge.target.successors).issubset(visited_edges)
            ):
                paths.append(current_path.copy())
            else:
                for edge in current_edge.target.successors:
                    _dfs(edge, current_path, visited_edges, visited_nodes)

            current_path.pop()
            visited_edges.remove(current_edge)
            visited_nodes.remove(current_edge.source)

        _dfs(self.start.successors[0], [], set(), set())
        return paths

    def update_block_reachability(self) -> None:
        for block in self.get_blocks():
            block.reachable = True
            if block in self.unreachable_blocks:
                self.unreachable_blocks.remove(block)

    def update_edge_z3_constraints(self) -> None:
        """Traverse through edges and add Z3 constraints on each edge.

        Constraints are generated from:
        - Function preconditions
        - If conditions
        - While conditions

        Constraints with reassigned variables are not included in subsequent edges.
        At loop headers, constraints for any variables that are reassigned in a loop are removed.
        """
        if not self.z3_enabled:
            return

        for path_id, path in enumerate(self.get_paths()):
            # starting a new path
            z3_environment = Z3Environment(self.z3_vars, self.precondition_constraints)
            for edge in path:
                # traverse through edge
                if edge.condition is not None:
                    condition_z3_constraint = z3_environment.parse_condition(edge.condition)
                    if condition_z3_constraint is not None:
                        if edge.negate is not None:
                            z3_environment.add_constraint(
                                z3.Not(condition_z3_constraint)
                                if edge.negate
                                else condition_z3_constraint
                            )

                edge.z3_constraints[path_id] = z3_environment.update_constraints()
                edge.z3_vars[path_id] = z3_environment.variables.copy()

                # at loop headers, invalidate constraints for variables that are reassigned in the loop
                header = self._get_loop_header(edge.target)
                if header is not None:
                    loop = header.parent
                    if self._loop_condition_sat(loop, z3_environment):
                        names = {n.name for n in loop.nodes_of_class(AssignName)}
                        z3_environment.invalidate_constraints(names)

                # traverse into target node
                for node in edge.target.statements:
                    if isinstance(node, (Assign, AugAssign, AnnAssign)):
                        self._handle_variable_reassignment(node, z3_environment)

    def _get_loop_header(self, block: CFGBlock) -> Optional[NodeNG]:
        """Return the statement that makes block a loop header (a while test or for target).
        Return None if block is not a loop header."""
        if len(block.statements) != 1:
            return None
        stmt = block.statements[0]
        loop = stmt.parent
        if (isinstance(loop, While) and stmt is loop.test) or (
            isinstance(loop, For) and stmt is loop.target
        ):
            return stmt
        return None

    def _loop_condition_sat(self, loop: NodeNG, env: Z3Environment) -> bool:
        """Return whether the loop condition is satisfiable."""
        if isinstance(loop, For):
            return True
        cond = env.parse_condition(loop.test)
        if cond is None:
            return True
        solver = z3.Solver()
        solver.add(*env.update_constraints(), cond)
        return solver.check() == z3.sat

    def _handle_variable_reassignment(self, node: NodeNG, env: Z3Environment) -> None:
        """Check for reassignment statements and invoke Z3 environment"""
        if isinstance(node, Assign):
            value = env.parse_constraint(node.value)
            for target in node.targets:
                if isinstance(target, AssignName):
                    env.assign(target.name, value)
        elif isinstance(node, AugAssign) and isinstance(node.target, AssignName):
            env.assign(node.target.name, env.parse_aug_assign(node))
        elif isinstance(node, AnnAssign) and isinstance(node.target, AssignName):
            if node.value is not None:
                env.assign(node.target.name, env.parse_constraint(node.value))

    def update_edge_feasibility(self) -> None:
        """Traverse through edges in DFS order and update is_feasible
        attribute of each edge. Edges that are unreachable with the given
        set of Z3 constraints will have is_feasible set to False
        """
        if not self.z3_enabled:
            return

        def _check_unsat(constraints: List[ExprRef]) -> bool:
            solver = z3.Solver()
            solver.add(constraints)
            return solver.check() == z3.unsat

        for edge in self.get_edges():
            if len(edge.z3_constraints) > 0:
                edge.is_feasible = not all(
                    _check_unsat(constraints) for constraints in edge.z3_constraints.values()
                )


class CFGBlock:
    """A node in a control flow graph.

    Represents a maximal block of code whose statements are guaranteed to execute in sequence.
    """

    # A unique identifier
    id: int
    # The statements in this block.
    statements: List[NodeNG]
    # This block's in-edges (from blocks that can execute immediately before this one).
    predecessors: List[CFGEdge]
    # This block's out-edges (to blocks that can execute immediately after this one).
    successors: List[CFGEdge]
    # Whether there exists a path from the start block to this block.
    reachable: bool

    def __init__(self, id_: int) -> None:
        """Initialize a new CFGBlock."""
        self.id = id_
        self.statements = []
        self.predecessors = []
        self.successors = []
        self.reachable = False

    def add_statement(self, statement: NodeNG) -> None:
        if not self.is_jump():
            self.statements.append(statement)
            statement.cfg_block = self

    @property
    def jump(self) -> Optional[NodeNG]:
        if len(self.statements) > 0:
            return self.statements[-1]
        else:
            return None

    @property
    def is_feasible(self) -> bool:
        return any(edge.is_feasible for edge in self.predecessors)

    def is_jump(self) -> bool:
        """Returns True if the block has a statement that branches
        the control flow (ex: `break`)"""
        return isinstance(self.jump, (Break, Continue, Return, Raise))


class CFGEdge:
    """An edge in a control flow graph.

    Edges are directed, and in the future may be augmented with auxiliary metadata about the control flow.

    The condition attribute stores the AST node representing the condition tested in If and While statements.
    The negate attribute stores the condition should be False (when `negate` is True) or condition should be true
    (when `negate` is False)
    """

    source: CFGBlock
    target: CFGBlock
    label: Optional[str]
    condition: Optional[NodeNG]
    negate: Optional[bool]
    z3_constraints: Dict[int, List[ExprRef]]
    is_feasible: bool
    z3_vars: Dict[int, Dict[str, ExprRef]]

    def __init__(
        self,
        source: CFGBlock,
        target: CFGBlock,
        edge_label: Optional[str] = None,
        condition: Optional[NodeNG] = None,
        negate: Optional[bool] = None,
    ) -> None:
        self.source = source
        self.target = target
        self.label = edge_label
        self.condition = condition
        self.negate = negate
        self.source.successors.append(self)
        self.target.predecessors.append(self)
        self.z3_constraints = {}
        self.is_feasible = True
        self.z3_vars = {}

    def get_label(self) -> Optional[str]:
        """Return the edge label if specified.
        If `edge.label` is None, return the edge condition determined by the negation of `edge.negate`.
        Return None if both `edge.label` and `edge.negate` are None.
        """
        if self.label is not None:
            return self.label
        elif self.negate is not None:
            return str(not self.negate)
        return None


class Z3Environment:
    """Z3 Environment stores the Z3 variables and constraints in the current CFG path

    variables:
        A dictionary mapping each variable in the current environment to its z3 variable.

    constraints:
        A list of Z3 constraints in the current environment.

    version_map:
        A dictionary mapping each variable in the current environment to its version number.
    """

    variables: Dict[str, ExprRef]
    constraints: List[ExprRef]
    version_map: Dict[str, int]

    def __init__(self, variables: Dict[str, ExprRef], constraints: List[ExprRef]) -> None:
        """Initialize the environment with function parameters and preconditions"""
        self.variables = variables.copy()
        self.constraints = constraints.copy()
        self.version_map = {var: 0 for var in variables}

    def assign(self, name: str, value: Optional[ExprRef] = None) -> None:
        """Handle a variable assignment statement.
        Update the variable's version and z3 expression.
        """
        old_var = self.variables.get(name)
        if old_var is not None:
            # Variable already exists, increment version and create a new z3 variable
            self.version_map[name] += 1
            sort = value.sort() if value is not None else old_var.sort()
        elif value is not None:
            # New local variable, create a new z3 variable with version 0
            self.version_map[name] = 0
            sort = value.sort()
        else:
            # New local variable with no value, leave it untracked
            return

        new_var = z3.Const(f"{name}!{self.version_map[name]}", sort)
        if value is not None:
            self.constraints.append(new_var == value)
        self.variables[name] = new_var

    def update_constraints(self) -> List[ExprRef]:
        """Returns all z3 constraints in the environments"""
        return self.constraints.copy()

    def add_constraint(self, constraint: ExprRef) -> None:
        """Add a new z3 constraint to environment"""
        self.constraints.append(constraint)

    def parse_constraint(self, node: NodeNG) -> Optional[ExprRef]:
        """Parse an Astroid node to a Z3 constraint
        Return the resulting expression
        """
        from python_ta_z3 import Z3ParseException, Z3Parser
        from z3 import Z3Exception

        parser = Z3Parser(self.variables)
        try:
            return parser.parse(node)
        except (Z3Exception, Z3ParseException):
            return None

    def parse_condition(self, node: NodeNG) -> Optional[ExprRef]:
        """Parse an Astroid node used as a condition, applying Python truthiness.
        Return None if it cannot be expressed as a Z3 Boolean.
        """
        import z3

        expr = self.parse_constraint(node)
        if expr is None or z3.is_bool(expr):
            return expr
        if z3.is_int(expr) or z3.is_real(expr):
            return expr != 0
        if z3.is_string(expr):
            return z3.Length(expr) > 0
        return None

    def parse_aug_assign(self, node: AugAssign) -> Optional[ExprRef]:
        """Parse an AugAssign node to a Z3 constraint
        Return the resulting expression
        """
        from python_ta_z3 import Z3ParseException, Z3Parser
        from z3 import Z3Exception

        parser = Z3Parser(self.variables)
        try:
            return parser.apply_bin_op(
                parser.parse(node.target), node.op[:-1], parser.parse(node.value)
            )
        except (Z3Exception, Z3ParseException):
            return None

    def invalidate_constraints(self, names: Set[str]) -> None:
        """Drop all current constraints that contain any version of variables in names."""
        self.constraints = [
            c for c in self.constraints if not ({v.split("!")[0] for v in _get_vars(c)} & names)
        ]


def _get_vars(expr: ExprRef) -> Set[str]:
    """Retrieve all z3 variables from a z3 expression"""
    from z3 import Z3_OP_UNINTERPRETED, is_const

    variables: set[str] = set()

    def traverse(e: ExprRef) -> None:
        if is_const(e) and e.decl().kind() == Z3_OP_UNINTERPRETED:
            variables.add(e.decl().name())
        elif hasattr(e, "children"):
            for child in e.children():
                traverse(child)

    traverse(expr)
    return variables
