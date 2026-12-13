"""This file is used to test Unicode source highlighting in reporters."""


def fun() -> None:
    """Return an expression containing an undefined variable."""
    return "é" + undefined


def fun_with_unicode_identifier() -> None:
    """Return an expression containing a non-ASCII undefined variable."""
    return undéfined + 1
