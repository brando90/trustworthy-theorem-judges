def find_first_gt(xs: list[int], k: int):
    for x in xs:
        if x > k:
            return x
    return None
