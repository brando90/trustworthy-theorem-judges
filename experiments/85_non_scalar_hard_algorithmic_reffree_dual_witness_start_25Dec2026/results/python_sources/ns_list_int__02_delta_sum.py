def delta_sum(xs: list[int]) -> int:
    total = 0
    for i in range(1, len(xs)):
        total += xs[i] - xs[i - 1]
    return total
