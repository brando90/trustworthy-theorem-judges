# Source: https://github.com/ros2/rmw_dds_common, rmw_dds_common/src/qos.cpp, 2f00e6e9208e925d61330ea92f857b2e67d595ab, Apache-2.0
# Original language: C++-port
# Category: 05_regulated
"""ROS DDS QoS reliability compatibility gate for regulated middleware endpoints."""

from typing import Callable

BEST_EFFORT = 1
RELIABLE = 2


def pre_condition(pub_reliability: int, sub_reliability: int) -> bool:
    """Return whether both arguments belong to (BEST_EFFORT, RELIABLE), whose values are 1 and 2."""
    return pub_reliability in (BEST_EFFORT, RELIABLE) and sub_reliability in (BEST_EFFORT, RELIABLE)


def my_ros_qos_reliability_compatible(pub_reliability: int, sub_reliability: int) -> bool:
    """Return False for the rmw_dds_common best-effort publisher / reliable subscription error.
    Used e.g. to check, before a ROS 2 publisher and subscription are matched, that a
    best-effort publisher is not paired with a subscription requiring reliable delivery or to
    explain why two nodes do not connect.

    Raise AssertionError when pre_condition rejects the arguments.
    """
    assert pre_condition(pub_reliability, sub_reliability), "pre violated"
    return not (pub_reliability == BEST_EFFORT and sub_reliability == RELIABLE)


def check(candidate: Callable) -> bool:
    """Run the fixed examples and return True after all checks pass. A mismatched observation
    raises AssertionError.
    """
    assert candidate(2, 2) is True
    assert candidate(2, 1) is True
    assert candidate(1, 1) is True
    assert candidate(1, 2) is False
    try:
        candidate(0, 2)
    except AssertionError:
        pass
    else:
        raise AssertionError('expected AssertionError')
    return True


if __name__ == "__main__":
    assert check(my_ros_qos_reliability_compatible)
    print(f"All tests passed: {__file__}!")
