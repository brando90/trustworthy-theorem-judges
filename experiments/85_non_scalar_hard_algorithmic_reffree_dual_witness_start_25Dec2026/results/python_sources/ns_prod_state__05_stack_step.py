def stack_step(st: tuple[int, int], push: bool, v: int) -> tuple[int, int]:
    top, sz = st
    if push:
        return (v, sz + 1)
    if sz == 0:
        return (0, 0)
    return (top, sz - 1)
