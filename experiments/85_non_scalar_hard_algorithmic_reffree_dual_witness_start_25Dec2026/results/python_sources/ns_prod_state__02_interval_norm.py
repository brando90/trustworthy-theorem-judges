def interval_norm(p: tuple[int, int]) -> tuple[int, int]:
    lo, hi = p
    if lo <= hi:
        return (lo, hi)
    return (hi, lo)
