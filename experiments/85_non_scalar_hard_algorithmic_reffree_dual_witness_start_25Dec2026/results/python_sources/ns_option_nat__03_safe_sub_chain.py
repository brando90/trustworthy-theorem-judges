def safe_sub_chain(a: int, b: int, c: int):
    if a < b:
        return None
    r = a - b
    if r < c:
        return None
    return r - c
