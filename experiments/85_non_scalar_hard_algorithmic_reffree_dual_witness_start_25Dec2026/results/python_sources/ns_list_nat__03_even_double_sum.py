def even_double_sum(xs: list[int]) -> int:
    total = 0
    for x in xs:
        if x % 2 == 0:
            total += 2 * x
    return total
