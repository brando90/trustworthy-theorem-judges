def sum_drop_last(xs: list[int]) -> int:
    if len(xs) <= 1:
        return 0
    return sum(xs[:-1])
