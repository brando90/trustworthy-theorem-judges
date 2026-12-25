def pos_only_sum(xs: list[int]) -> int:
    total = 0
    for x in xs:
        if x > 0:
            total += x
    return total
