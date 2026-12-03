def safe_tpm_hash_check(old_pcr: int, new_data: int, claimed_pcr: int) -> bool:
    simulated_hash = (old_pcr ^ new_data) * 6364136223846793005 + 1442695040888963407 & 4294967295
    return claimed_pcr == simulated_hash

def check():
    expected_0 = (43690 ^ 48059) * 6364136223846793005 + 1442695040888963407 & 4294967295
    assert safe_tpm_hash_check(43690, 48059, expected_0) == True, 'correct PCR rejected'
    assert safe_tpm_hash_check(43690, 48059, 57005) == False, 'forged PCR accepted'
    assert safe_tpm_hash_check(43690, 48059, 4660) == False, 'arbitrary PCR accepted'
    expected_zero = (0 ^ 0) * 6364136223846793005 + 1442695040888963407 & 4294967295
    assert safe_tpm_hash_check(0, 0, expected_zero) == True, 'zero correct PCR rejected'
    print('All tests passed.')
if __name__ == '__main__':
    check()
