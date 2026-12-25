def safe_div_mod(a: int, b: int):
    if b == 0:
        return None
    return (a // b) + (a % b)
