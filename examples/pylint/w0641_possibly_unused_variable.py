def get_student() -> dict[str, object]:
    """Return information about a student."""
    name = "Alice"  # Error on this line
    age = 20  # Error on this line
    return locals()
