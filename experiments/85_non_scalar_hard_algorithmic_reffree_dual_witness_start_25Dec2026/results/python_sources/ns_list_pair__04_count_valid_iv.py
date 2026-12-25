def count_valid_iv(ps: list[tuple[int, int]]) -> int:
    c = 0
    for lo, hi in ps:
        if lo <= hi:
            c += 1
    return c
