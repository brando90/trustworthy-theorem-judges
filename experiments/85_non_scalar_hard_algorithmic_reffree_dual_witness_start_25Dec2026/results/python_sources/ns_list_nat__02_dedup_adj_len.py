def dedup_adj_len(xs: list[int]) -> int:
    out = []
    for x in xs:
        if not out or out[-1] != x:
            out.append(x)
    return len(out)
