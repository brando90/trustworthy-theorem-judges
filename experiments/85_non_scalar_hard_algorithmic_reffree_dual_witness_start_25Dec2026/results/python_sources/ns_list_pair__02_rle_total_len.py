def rle_total_len(ps: list[tuple[int, int]]) -> int:
    n = 0
    for _val, cnt in ps:
        n += cnt
    return n
