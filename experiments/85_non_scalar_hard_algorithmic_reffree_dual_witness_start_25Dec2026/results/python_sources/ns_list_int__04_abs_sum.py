def abs_sum(xs: list[int]) -> int:
    s = 0
    for x in xs:
        s += -x if x < 0 else x
    return s
