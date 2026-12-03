from typing import List

def all_prefixes(string: str) -> List[str]:
    result = []
    for i in range(len(string)):
        result.append(string[:i + 1])
    return result
METADATA = {'author': 'jt', 'dataset': 'test'}

def check(candidate):
    assert candidate('') == []
    assert candidate('asdfgh') == ['a', 'as', 'asd', 'asdf', 'asdfg', 'asdfgh']
    assert candidate('WWW') == ['W', 'WW', 'WWW']
if __name__ == '__main__':
    check(all_prefixes)
    print('All tests passed!')
