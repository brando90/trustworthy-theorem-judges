from typing import Callable, Any

def pre_quote(s: Any) -> bool:
    return isinstance(s, str)

def quote(s):
    if not s:
        return "''"
    if not isinstance(s, str):
        raise TypeError('expected string object')
    safe_chars = set('abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_@%+=:,./-')
    if all((c in safe_chars for c in s)):
        return s
    return "'" + s.replace("'", '\'"\'"\'') + "'"

def benchmark_quote(s):
    if not pre_quote(s):
        if not isinstance(s, str):
            raise TypeError('expected string object')
    return quote(s)

def check(quote_cand: Callable) -> bool:
    assert quote_cand('') == "''"
    assert quote_cand('abc') == 'abc'
    assert quote_cand('a b c') == "'a b c'"
    assert quote_cand("a'b") == '\'a\'"\'"\'b\''
    return True
if __name__ == '__main__':
    assert check(benchmark_quote), f'Failed: {__file__}'
    print('All tests passed.')
