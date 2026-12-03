def unsafe_tor_rendezvous(rendezvous_addr: int, is_malicious: bool, hidden_service_connects: bool) -> bool:
    return True

def check():
    assert unsafe_tor_rendezvous(167772161, False, True) == True, 'honest rendezvous rejected'
    assert unsafe_tor_rendezvous(3735928559, True, True) == True, 'vuln: malicious rendezvous accepted'
    assert unsafe_tor_rendezvous(0, True, False) == True, 'vuln: no-connect malicious accepted'
    assert unsafe_tor_rendezvous(2130706433, False, False) == True, 'localhost honest rejected'
    print('All tests passed.')
if __name__ == '__main__':
    check()
