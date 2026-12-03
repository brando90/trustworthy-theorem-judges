from typing import List

def mean_absolute_deviation(numbers: List[float]) -> float:
    mean = sum(numbers) / len(numbers)
    return sum((abs(x - mean) for x in numbers)) / len(numbers)
METADATA = {'author': 'jt', 'dataset': 'test'}

def check(candidate):
    assert abs(candidate([1.0, 2.0, 3.0]) - 2.0 / 3.0) < 1e-06
    assert abs(candidate([1.0, 2.0, 3.0, 4.0]) - 1.0) < 1e-06
    assert abs(candidate([1.0, 2.0, 3.0, 4.0, 5.0]) - 6.0 / 5.0) < 1e-06
if __name__ == '__main__':
    check(mean_absolute_deviation)
    print('All tests passed!')
