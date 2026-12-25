def lookup_first(ps: list[tuple[int, int]], k: int):
    for key, val in ps:
        if key == k:
            return val
    return None
