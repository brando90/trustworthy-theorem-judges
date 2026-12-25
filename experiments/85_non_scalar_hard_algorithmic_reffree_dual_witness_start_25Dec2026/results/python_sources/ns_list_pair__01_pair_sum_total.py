def pair_sum_total(ps: list[tuple[int, int]]) -> int:
    total = 0
    for a, b in ps:
        total += a + b
    return total
