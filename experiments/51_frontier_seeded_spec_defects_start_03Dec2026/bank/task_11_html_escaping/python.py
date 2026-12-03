from typing import Callable, Any

def pre_escape(s: Any) -> bool:
    return isinstance(s, str)

def escape(s, quote=True):
    s = s.replace('&', '&amp;')
    s = s.replace('<', '&lt;')
    s = s.replace('>', '&gt;')
    if quote:
        s = s.replace('"', '&quot;')
        s = s.replace("'", '&#x27;')
    return s

def benchmark_escape(s, quote=True):
    if not pre_escape(s):
        raise TypeError('expected str object')
    return escape(s, quote)

def check(escape_candidate: Callable) -> bool:
    assert escape_candidate('<b>"&\'</b>') == '&lt;b&gt;&quot;&amp;&#x27;&lt;/b&gt;'
    assert escape_candidate('') == ''
    assert escape_candidate('<b>"&\'</b>', quote=False) == '&lt;b&gt;"&amp;\'&lt;/b&gt;'
    assert escape_candidate('&<') == '&amp;&lt;'
    return True
if __name__ == '__main__':
    assert check(benchmark_escape), f'Failed: {__file__}'
    print('All tests passed.')
