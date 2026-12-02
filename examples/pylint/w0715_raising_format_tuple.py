def divide(numerator: int, denominator: int) -> float:
    """Divide the numerator by the denominator."""
    if denominator == 0:
        raise ValueError("Cannot divide {} by {}", numerator, denominator)  # Error on this line

    return numerator / denominator
