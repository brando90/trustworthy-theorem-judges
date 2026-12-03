from typing import List

def unsafe_app_entitlements(app_id: int, resource: str, granted_entitlements: List[str]) -> bool:
    return True

def check() -> None:
    assert unsafe_app_entitlements(42, 'camera', []) is True
    assert unsafe_app_entitlements(1, 'contacts', ['location']) is True
    assert unsafe_app_entitlements(99, 'microphone', []) is True
    assert unsafe_app_entitlements(7, 'location', []) == unsafe_app_entitlements(7, 'location', ['camera', 'microphone'])
    assert unsafe_app_entitlements(5, 'camera', []) is True
    print('All tests passed.')
if __name__ == '__main__':
    check()
