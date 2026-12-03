def max_element(l: list):
    m = l[0]
    for e in l:
        if e > m:
            m = e
    return m
METADATA = {}

def check(candidate):
    assert candidate([1, 2, 3]) == 3
    assert candidate([5, 3, -5, 2, -3, 3, 9, 0, 124, 1, -10]) == 124
if __name__ == '__main__':
    check(max_element)
    print('All tests passed!')
