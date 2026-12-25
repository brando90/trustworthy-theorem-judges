def max_width(ps: list[tuple[int, int]]) -> int:
    best = 0
    for lo, hi in ps:
        w = hi - lo if hi >= lo else 0
        if w > best:
            best = w
    return best
