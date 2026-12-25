def clamp_sum(xs: list[int]) -> int:
    total = 0
    for x in xs:
        if x < -5:
            total += -5
        elif x > 5:
            total += 5
        else:
            total += x
    return total
