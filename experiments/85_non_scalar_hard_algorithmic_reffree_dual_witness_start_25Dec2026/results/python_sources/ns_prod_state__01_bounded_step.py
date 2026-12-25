def bounded_step(p: tuple[int, int]) -> tuple[int, int]:
    a, b = p
    na = a + 2
    if na > 10:
        return (10, b + 1)
    return (na, b)
