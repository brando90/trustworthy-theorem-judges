def pre(s: str) -> bool:
    return isinstance(s, str)

def duplicate_chars(s: str) -> str:
    if not pre(s):
        raise ValueError('Input must be a string')
    return ''.join((c * 2 for c in s))
from typing import Callable

def check(candidate: Callable[[str], str]) -> bool:
    assert candidate('abc') == 'aabbcc'
    assert candidate('') == ''
    try:
        candidate(None)
        raise AssertionError('expected pre-violation did not raise')
    except ValueError:
        pass
    return True
if __name__ == '__main__':
    assert check(duplicate_chars), f'Failed: {__file__}'
    print('All tests passed.')
