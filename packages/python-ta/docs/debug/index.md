# Loop, Recursion and Memory Tracing

This page describes two additional PythonTA features:

1. Print-based debugging for loops and recursion: This feature makes tracing easier by printing the state of each loop iteration or recursive function call in a nicely-formatted table using the [tabulate] library.
2. Snapshot-based debugging for visualizing the memory diagram: This feature makes it easier to visualize the Python memory model by leveraging the [MemoryViz](https://github.com/david-yz-liu/memory-viz) library.

These additional features are found in the `python.debug` submodule.

## Loop tracing with `AccumulationTable`

The following section will focus on the debugging of while and for loops.
This feature uses the `python_ta.debug.AccumulationTable` as a context manager wrapping a loop.
Let's start with two examples.

### Example 1: for loop

```python
# demo.py
from python_ta.debug import AccumulationTable


def calculate_sum_and_averages(numbers: list) -> list:
    """Return the running sums and averages of the given numbers.
    """
    sum_so_far = 0
    list_so_far = []
    avg_so_far = None
    with AccumulationTable(["sum_so_far", "avg_so_far", "list_so_far"]):
        for number in numbers:
            sum_so_far = sum_so_far + number
            avg_so_far = sum_so_far / (len(list_so_far) + 1)
            list_so_far.append((sum_so_far, avg_so_far))

    return list_so_far


if __name__ == '__main__':
    calculate_sum_and_averages([10, 20, 30, 40, 50, 60])
```

When this file is run, we get the following output:

```console
$ python demo.py
iteration    number    sum_so_far    avg_so_far    list_so_far
-----------  --------  ------------  ------------  ---------------------------------------------------------------------------
0            N/A       0             None          []
1            10        10            10.0          [(10, 10.0)]
2            20        30            15.0          [(10, 10.0), (30, 15.0)]
3            30        60            20.0          [(10, 10.0), (30, 15.0), (60, 20.0)]
4            40        100           25.0          [(10, 10.0), (30, 15.0), (60, 20.0), (100, 25.0)]
5            50        150           30.0          [(10, 10.0), (30, 15.0), (60, 20.0), (100, 25.0), (150, 30.0)]
6            60        210           35.0          [(10, 10.0), (30, 15.0), (60, 20.0), (100, 25.0), (150, 30.0), (210, 35.0)]
```

### Example 2: while loop

To use `AccumulationTable` with while loops, you need to pass in the name of the loop variable when initializing the table.

```python
# demo.py
from python_ta.debug import AccumulationTable


def calculate_sum_up_to_target(target: int) -> list:
    """Return the running sums of the given target.
    """
    number = 0
    sum_so_far = 0
    list_so_far = []
    with AccumulationTable(["number", "sum_so_far", "list_so_far"]):
        while number <= target:
            sum_so_far = sum_so_far + number
            list_so_far = list_so_far + [number]
            number += 1

    return list_so_far


if __name__ == '__main__':
    calculate_sum_up_to_target(5)
```

When this file is run, we get the following output:

```console
$ python demo.py
iteration    number    sum_so_far    list_so_far
-----------  --------  ------------  ------------------
0            0         0             []
1            1         0             [0]
2            2         1             [0, 1]
3            3         3             [0, 1, 2]
4            4         6             [0, 1, 2, 3]
5            5         10            [0, 1, 2, 3, 4]
6            6         15            [0, 1, 2, 3, 4, 5]
```

### Example 3: Multiple sequential loops

The `AccumulationTable` context manager can track multiple sequential loops within the same `with` block. Each loop will generate its own separate table in the output.

```python
# demo.py
from python_ta.debug import AccumulationTable


def process_with_multiple_loops(numbers: list) -> int:
    """Process numbers through multiple sequential loops.
    """
    sum_so_far = 0
    i = 0
    with AccumulationTable(["sum_so_far", "i"]):
        for number in numbers:
            sum_so_far = sum_so_far + number
        for j in range(len(numbers)):
            sum_so_far += 1
        while i < 5:
            i += 1
            sum_so_far -= i

    return sum_so_far


if __name__ == '__main__':
    result = process_with_multiple_loops([10, 20, 30])
```

When this file is run, we get the following output showing three separate tables (one for each loop):

```console
$ python demo.py
iteration    number    sum_so_far    i
-----------  --------  ------------  ---
0            N/A       0             0
1            10        10            0
2            20        30            0
3            30        60            0

iteration    j    sum_so_far    i
-----------  ---  ------------  ---
0            N/A  60            0
1            0    61            0
2            1    62            0
3            2    63            0

iteration    sum_so_far    i
-----------  ------------  ---
0            63            0
1            62            1
2            60            2
3            57            3
4            53            4
5            48            5
```

### Example 4: Different accumulators per loop

You can specify different accumulators for each loop by passing a list of lists, where each inner list corresponds to
the accumulators for that loop (in order):

```python
# demo.py
from python_ta.debug import AccumulationTable


def process_different_accumulators(numbers: list) -> tuple:
    """Process numbers with different accumulators per loop."""
    sum_so_far = 0
    count_so_far = 0
    product_so_far = 1
    unused_var = 10

    with AccumulationTable([["sum_so_far", "count_so_far"], ["product_so_far"]]):
        for x in numbers:
            sum_so_far += x
            count_so_far += 1
            unused_var += 1
        for y in numbers:
            product_so_far *= y
            unused_var -= 1

    return sum_so_far, product_so_far


if __name__ == '__main__':
    result = process_different_accumulators([2, 3, 4])
```

When this file is run, the first loop tracks `sum_so_far` and `count_so_far`, and the second loop tracks only `product_so_far`:

```console
$ python demo.py
iteration    x    sum_so_far    count_so_far
-----------  ---  ------------  --------------
0            N/A  0             0
1            2    2             1
2            3    5             2
3            4    9             3

iteration    y    product_so_far
-----------  ---  ----------------
0            N/A  1
1            2    2
2            3    6
3            4    24
```

### API

```{eval-rst}
.. automethod:: python_ta.debug.AccumulationTable.__init__
```

The `AccumulationTable` class provides a `loops` instance attribute you can access after the `with` statement:

```{eval-rst}
.. autoattribute:: python_ta.debug.AccumulationTable.loops
```

This is a list of dictionaries, where each dictionary contains data for one loop:

- `table.loops[i]["loop_variables"]`: A dictionary mapping loop variable names to their values during each iteration
- `table.loops[i]["loop_accumulators"]`: A dictionary mapping accumulator names to their values during each iteration
- `table.loops[i]["loop_lineno"]`: The line number of the loop in the source code

For convenience, when tracking a single loop, you can use these read-only properties instead:

```{eval-rst}
.. autoattribute:: python_ta.debug.AccumulationTable.loop_variables
.. autoattribute:: python_ta.debug.AccumulationTable.loop_accumulators
```

For example, to access data from a single loop:

```python
from python_ta.debug import AccumulationTable


def calculate_sum_and_averages(numbers: list) -> list:
    """Return the running sums and averages of the given numbers.
    """
    sum_so_far = 0
    list_so_far = []
    avg_so_far = None
    with AccumulationTable(["sum_so_far", "avg_so_far", "list_so_far"]) as table:
        for number in numbers:
            sum_so_far = sum_so_far + number
            avg_so_far = sum_so_far / (len(list_so_far) + 1)
            list_so_far.append((sum_so_far, avg_so_far))

    # Access the first (and only) loop's data
    print(table.loop_variables)
    print(table.loop_accumulators)
    return list_so_far

```

For multiple sequential loops, you can access each loop's data separately:

```python
from python_ta.debug import AccumulationTable


def process_with_multiple_loops(numbers: list) -> int:
    """Process numbers through multiple sequential loops.
    """
    sum_so_far = 0
    i = 0
    with AccumulationTable(["sum_so_far", "i"]) as table:
        for number in numbers:
            sum_so_far = sum_so_far + number
        for j in range(len(numbers)):
            sum_so_far += 1
        while i < 5:
            i += 1
            sum_so_far -= i

    # Access data from each loop
    print("First loop:", table.loops[0]["loop_accumulators"])
    print("Second loop:", table.loops[1]["loop_accumulators"])
    print("Third loop:", table.loops[2]["loop_variables"])

    return sum_so_far
```

You also have the option to pass in a file path as an attribute to the AccumulationTable object. In this case, the table will be appended to the file instead of being written the console.

Finally, you can also specify the output format as a third attribute using the `format` argument. By default, the format is "table", which produces the same nicely formatted tabular output shown above. You can also pass "csv" to write the output as a .csv file, or "json" to output the data as a .json file.

For example, the following code writes a csv formattted output to `output.txt`.

```python
from python_ta.debug import AccumulationTable


def calculate_sum_and_averages(numbers: list) -> list:
    """Return the running sums and averages of the given numbers.
    """
    sum_so_far = 0
    list_so_far = []
    avg_so_far = None
    output_file = 'output.txt'
    with AccumulationTable(["sum_so_far", "avg_so_far", "list_so_far"], output=output_file, format='csv') as table:
        for number in numbers:
            sum_so_far = sum_so_far + number
            avg_so_far = sum_so_far / (len(list_so_far) + 1)
            list_so_far.append((sum_so_far, avg_so_far))

    return list_so_far
```

## Current limitations

The `AccumulationTable` is a new PythonTA feature and currently has the following known limitations:

1. `AccumulationTable` uses [`sys.settrace`] to update variable state, and so is not compatible with other libraries (e.g. debuggers, code coverage tools).
2. Nested loops are not tracked. The `AccumulationTable` is designed to work with sequential loops (loops that run one after another).
3. `AccumulationTable` needs access to the source code of the loop(s) it tracks. It works in Python files and in the Python REPL in Python 3.13 or later, but raises an `OSError` in the basic REPL used by earlier Python versions (or when the `PYTHON_BASIC_REPL` environment variable is set), which does not keep the source code of the code you type.

## Recursion tracing with `RecursionTable`

This section will discuss the debugging of recursive functions.
This feature uses the `python_ta.debug.RecursionTable` class as a context manager wrapping a recursive function.

### Example usage

```python
# demo.py
from python_ta.debug import RecursionTable

def factorial(n: int) -> int:
    """Calculate the factorial of n."""
    if n == 0:
        return 1
    return n * factorial(n - 1)

def trace_factorial(number: int) -> None:
    "Trace a recursively defined factorial function using RecursionTable."
    with RecursionTable("factorial"):
        factorial(number)

if __name__ == '__main__':
    trace_factorial(4)
```

When this file is run, we get the following output:

```console
$ python demo.py
function     n    return value    called by
----------   ---  --------------  ------------
factorial    4    24              N/A
factorial    3    6               factorial(4)
factorial    2    2               factorial(3)
factorial    1    1               factorial(2)
factorial    0    1               factorial(1)
```

`RecursionTable` also supports mutual recursion, so multiple functions can be traced simultaneously:

```python
# demo_mutual.py
from python_ta.debug import RecursionTable

def sum_even(n: int) -> int:
    """Return the sum of digits in even positions."""
    if n == 0:
        return 0
    return (n % 10) + sum_odd(n // 10)

def sum_odd(n: int) -> int:
    """Return the sum of digits in odd positions."""
    if n == 0:
        return 0
    return sum_even(n // 10)

def sum_digits(number: int) -> None:
    "Trace the mutually recursive function summing the digits using RecursionTable."
    with RecursionTable(["sum_even", "sum_odd"]):
        sum_even(number)

if __name__ == '__main__':
    trace_sum_digits(1234)
```

```console
$ python demo_mutual.py
function     n     return value    called by
----------   ----  --------------  ----------------
sum_even     1234  6               N/A
sum_odd      123   2               sum_even(1234)
sum_even     12    2               sum_odd(123)
sum_odd      1     0               sum_even(12)
sum_even     0     0               sum_odd(1)
```

### API

```{eval-rst}
.. automethod:: python_ta.debug.RecursionTable.__init__
```

The `RecursionTable` class has the following methods you can access after the `with` statement.

```{eval-rst}
.. automethod:: python_ta.debug.RecursionTable.get_recursive_dict
```

For example:

```python
# demo.py
from python_ta.debug import RecursionTable

def factorial(n: int) -> int:
    """Calculate the factorial of n."""
    if n == 0:
        return 1
    return n * factorial(n - 1)

def trace_factorial(number: int) -> None:
    "Trace a recursively defined factorial function using RecursionTable."
    with RecursionTable("factorial") as table:
        factorial(number)

    traced_data = table.get_recursive_dict()
    print(traced_data)
```

Like `AccumulationTable`, you can optionally pass an `output` file path and a `format` ("table", "csv", or "json") to `RecursionTable`, which defaults to a nicely formatted "table".

For example, the following code writes JSON formatted output to `output.json`:

```python
from python_ta.debug import RecursionTable

def factorial(n: int) -> int:
    if n == 0:
        return 1
    return n * factorial(n - 1)

def trace_and_export_factorial(number: int) -> None:
    output_file = 'output.json'
    with RecursionTable("factorial", output=output_file, format="json"):
        factorial(number)
```

## Tracing with user-defined classes

Both `AccumulationTable` and `RecursionTable` call `str` on objects to display table entries.
If you plan to use instances of a user-defined class in these tables (for example, a `Tree` class when tracing a recursive `Tree` method), we recommend implementing the `__str__` method in your class to ensure a meaningful output is displayed.

### Current limitations

The `RecursionTable` is a new PythonTA feature and currently has the following known limitations:

1. `RecursionTable` uses [`sys.settrace`] to update variable state, and so is not compatible with other libraries (e.g. debuggers, code coverage tools).

[tabulate]: https://github.com/astanin/python-tabulate
[`sys.settrace`]: https://docs.python.org/3/library/sys.html#sys.settrace

## Tracing the Python Memory Model

The following section will focus on tracing the Python memory model. This feature uses the `python_ta.debug.SnapshotTracer` as a context manager to visualize program memory.

### Example usage

```python
# demo.py
from python_ta.debug import SnapshotTracer


def func_multi_line() -> None:
    """
    Function for testing SnapshotTracer
    """
    with SnapshotTracer(
        include_frames=("func_multi_line",),
        memory_viz_args=MEMORY_VIZ_ARGS,
    ):
        num = 123
        some_string = "Hello, world"
        num2 = 321
        arr = [some_string, "string 123321"]


if __name__ == '__main__':
    func_multi_line()
```

When this function runs, MemoryViz snapshots are captured and stored internally in the `SnapshotTracer`. These snapshots can be accessed via the `snapshots` property. If `webstepper=True`, the snapshots are rendered into an HTML visualization. The context manager will step into Python functions defined in the same module as the traced context; calls into external modules and built-ins are not traced. For the expected output, refer to the snapshots in `tests/test_debug/snapshot_tracer_testing_snapshots/func_multi_line`.

### Tracing a whole file

Instead of adding a `with SnapshotTracer(...)` block yourself, you can trace every line of a file with `python_ta.debug.run_with_snapshot_tracer`. It runs the file as if all of its code were inside a `with SnapshotTracer(...)` block. It opens the Webstepper by default, so you can step through the memory diagram at each line:

```python
# demo.py
squares = []
for n in range(1, 4):
    squares.append(n * n)
```

```python
# run_demo.py
from python_ta.debug import run_with_snapshot_tracer

run_with_snapshot_tracer("demo.py")
```

You can also run the file from the command line:

```console
$ python -m python_ta.debug trace demo.py
```

The `--include-frames`, `--exclude-frames` and `--exclude-vars` options take comma-separated lists, and are passed to `SnapshotTracer`.

### Tracing part of a file

To trace only some of the code, mark it with a `# pyta: snapshot-tracer-start` comment and a `# pyta: snapshot-tracer-end` comment. Only one block of code can be traced this way. The first start comment and the first end comment after it mark the block, and any other `snapshot-tracer` comments are ignored. `run_with_snapshot_tracer` and the `trace` subcommand then run the file as if only the statements between the comments were inside a `with SnapshotTracer(...)` block:

```python
# demo.py
def sum_squares(numbers: list[int]) -> int:
    squares = []
    # pyta: snapshot-tracer-start
    for n in numbers:
        squares.append(n * n)
    # pyta: snapshot-tracer-end
    return sum(squares)


sum_squares([1, 2, 3])
```

The code between the comments is indented under a `with` statement, so the comments must follow these rules:

- Each comment must be on a line by itself.
- The start comment must be directly followed by a statement.
- Both comments must be in the same block of code. For example, the start comment cannot be in an `if` branch with the end comment in its `else` branch.

If a comment breaks one of these rules, or is missing its matching start or end comment, a `SyntaxError` is raised that points to that comment.

If there is no code between the comments, the file runs without tracing anything.

### API

```{eval-rst}
.. automethod:: python_ta.debug.SnapshotTracer.__init__

.. autoattribute:: python_ta.debug.SnapshotTracer.snapshots
```

```{eval-rst}
.. autofunction:: python_ta.debug.snapshot_tracer.run_with_snapshot_tracer
```

### Current Limitations

The `SnapshotTracer` has the following limitations:

1. Due to differences in Python interpreters, this context manager only works with Python versions >= 3.10.
2. `SnapshotTracer` uses [`sys.settrace`] to update variable states, and therefore is not compatible with other libraries (e.g., debuggers, code coverage tools).

## Capturing memory with `snapshot`

Unlike `SnapshotTracer`, which records the program's memory at every line of a block, the `python_ta.debug.snapshot.snapshot` function captures the variables at the single point where it is called.

When `save=False` (the default), no diagram is produced. Instead, the function returns the captured variables as a list with one dictionary per stack frame, where each dictionary maps the frame's name to its variables.

```python
# demo.py
from python_ta.debug.snapshot import snapshot


def func(n: int) -> None:
    nums = [n, n + 1]
    snapshot()


message = "Hello, world"
func(1)
```

The call to `snapshot()` would return the following:

```
[{'func': {'n': 1, 'nums': [1, 2]}}, {'__main__': {'message': 'Hello, world'}}]
```

When `save=True`, it calls the [MemoryViz CLI](https://www.cs.toronto.edu/~david/memory-viz/docs/cli) and writes the memory diagram as an SVG to standard output (or to a file, if `--output` is passed in `memory_viz_args`).

### Saving to standard output

By default, the SVG is printed to standard output:

```python
# demo.py
from python_ta.debug.snapshot import snapshot

test_var1a = "David is cool!"
test_var2a = "Students Developing Software"
snapshot(save=True)
```

Running `python demo.py > demo.svg` saves the diagram to `demo.svg` through a shell redirect.

### Saving to a specific file

To write the SVG straight to a file, pass MemoryViz's `--output` option in `memory_viz_args`:

```python
# demo.py
from python_ta.debug.snapshot import snapshot

test_var1a = "David is cool!"
test_var2a = "Students Developing Software"
snapshot(save=True, memory_viz_args=["--output=demo.svg"])
```

This saves the diagram to `demo.svg` instead of printing it.

### Setting the width

The generated SVG has a default width of `800`. To use a different width, pass MemoryViz's `--width` option in `memory_viz_args`, either as `"--width", "<value>"` or as `"--width=<value>"`:

```python
# demo.py
from python_ta.debug.snapshot import snapshot

test_var1a = "David is cool!"
test_var2a = "Students Developing Software"
snapshot(save=True, memory_viz_args=["--width", "1200"])
```

### Snapshot comments

Instead of importing and calling `snapshot`, you can write a `# pyta: snapshot` comment where you want to capture memory, and then run the file with `python_ta.debug.run_with_snapshots`. Each snapshot comment is replaced by a call to `snapshot` before the file is run:

```python
# demo.py
def func(n: int) -> None:
    nums = [n, n + 1]  # pyta: snapshot


message = "Hello, world"
func(1)
```

```python
# run_demo.py
from python_ta.debug import run_with_snapshots

run_with_snapshots("demo.py")
```

Unlike calling `snapshot` directly, snapshot comments use `save=True` by default, so running `python run_demo.py` writes the memory diagram as an SVG to standard output.

#### Writing snapshot comments

A snapshot comment can be on its own line, or on the same line after a complete statement (as above), in which case the snapshot is taken after that statement runs.

Snapshot comments take the same arguments as `snapshot()`, but they must be passed by keyword (e.g. `# pyta: snapshot(save=False)`, not `# pyta: snapshot(False)`).

#### Running from the command line

You can also run the file from the command line without writing a separate script:

```console
$ python -m python_ta.debug snapshot demo.py
```

#### Setting default arguments

Keyword arguments passed to `run_with_snapshots` set the default arguments for every snapshot comment in the file. Arguments given in a snapshot comment override them. For example:

```python
# defaults_demo.py
a = 1  # pyta: snapshot
b = 2  # pyta: snapshot(memory_viz_args=["--output=b.svg"])
```

```python
# run_defaults_demo.py
from python_ta.debug import run_with_snapshots

run_with_snapshots("defaults_demo.py", memory_viz_args=["--output=a.svg"])
```

The first snapshot comment has no arguments, so it uses the default and saves to `a.svg`. The second snapshot comment gives its own `memory_viz_args`, so it saves to `b.svg` instead.

When running from the command line, options given to the command set the defaults instead:

| Option                             | `snapshot()` argument                                                                             |
| ---------------------------------- | ------------------------------------------------------------------------------------------------- |
| `--save/--no-save`                 | `save` (default: `--save`)                                                                        |
| `--memory-viz-args "ARGS"`         | `memory_viz_args`, split like a shell command (e.g. `"--width 1000 --roughjs-config seed=12345"`) |
| `--memory-viz-version VERSION`     | `memory_viz_version`                                                                              |
| `--include-frames NAME1,NAME2,...` | `include_frames`, as a comma-separated list                                                       |
| `--exclude-frames NAME1,NAME2,...` | `exclude_frames`, as a comma-separated list                                                       |
| `--exclude-vars NAME1,NAME2,...`   | `exclude_vars`, as a comma-separated list                                                         |

For example:

```console
$ python -m python_ta.debug snapshot demo.py --memory-viz-args "--width 1000" --exclude-vars message
```

### API

```{eval-rst}
.. autofunction:: python_ta.debug.snapshot.snapshot
```

```{eval-rst}
.. autofunction:: python_ta.debug.snapshot.run_with_snapshots
```

```{eval-rst}
.. autofunction:: python_ta.debug.snapshot.transform_snapshot_comments
```
