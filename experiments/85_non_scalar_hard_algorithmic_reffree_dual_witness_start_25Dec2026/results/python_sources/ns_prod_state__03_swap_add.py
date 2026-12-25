def swap_add(p: tuple[int, int]) -> tuple[int, int]:
    a, b = p
    if a > b:
        return (b, a + 1)
    return (a, b + 1)
