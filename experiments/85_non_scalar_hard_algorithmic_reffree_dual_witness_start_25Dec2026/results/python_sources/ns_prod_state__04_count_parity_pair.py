def count_parity_pair(xs: list[int]) -> tuple[int, int]:
    ev = 0
    od = 0
    for x in xs:
        if x % 2 == 0:
            ev += 1
        else:
            od += 1
    return (ev, od)
