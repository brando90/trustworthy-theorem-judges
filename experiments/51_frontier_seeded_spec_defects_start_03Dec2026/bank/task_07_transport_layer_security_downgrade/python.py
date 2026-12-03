def unsafe_tls_downgrade(client_offered_max: int, server_max: int) -> int:
    return min(client_offered_max, server_max)

def check(candidate) -> bool:
    assert candidate(4, 4) == 4
    assert candidate(1, 4) == 1
    assert candidate(4, 2) == 2
    assert candidate(3, 3) == 3
    assert candidate(4, 0) == 0
    assert candidate(2, 4) >= candidate(1, 4)
    return True
assert check(unsafe_tls_downgrade), 'Candidate failed tests'
print('All tests passed.')
