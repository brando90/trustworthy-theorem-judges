def count_rises(xs: list[int]) -> int:
    cnt = 0
    for i in range(1, len(xs)):
        if xs[i] > xs[i - 1]:
            cnt += 1
    return cnt
