def divide(numerator: int, denominator: int) -> float:
    """Return numerator divided by denominator."""
    try:
        return numerator / denominator
    except ZeroDivisionError:  # Error on this line
        raise
