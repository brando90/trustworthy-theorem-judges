def count_lt_two(xs: list[int]) -> int:
    c = 0
    for x in xs:
        if x - 2 < 0:
            c += 1
    return c
