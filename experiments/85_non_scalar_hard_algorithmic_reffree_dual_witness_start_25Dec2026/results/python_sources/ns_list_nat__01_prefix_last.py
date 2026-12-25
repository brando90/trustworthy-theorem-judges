def prefix_last(xs: list[int]) -> int:
    running = 0
    prefs = []
    for x in xs:
        running += x
        prefs.append(running)
    if not prefs:
        return 0
    return prefs[-1]
