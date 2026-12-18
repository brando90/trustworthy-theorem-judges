# Source: https://github.com/etcd-io/raft, raft.go (MsgVote term and Vote fields), be2b162ba8813a6878daa91368f60b83f9521e8b, Apache-2.0
# Original language: Go-port
# Category: 10_concurrent
"""Simplified vote eligibility predicate comparing supplied terms and an already-voted flag."""

from typing import Callable


def pre_condition(current_term: int, candidate_term: int, already_voted: bool) -> bool:
    """Return whether current_term and candidate_term are nonnegative."""
    return current_term >= 0 and candidate_term >= 0


def my_raft_vote_gate(current_term: int, candidate_term: int, already_voted: bool):
    """Return True when candidate_term is at least current_term and already_voted is false.
    Otherwise return False. Raise AssertionError if either term is negative. This predicate does
    not record a vote or update terms.
    """
    assert pre_condition(current_term, candidate_term, already_voted), "pre violated"
    return (candidate_term >= current_term) and (not already_voted)


def check(candidate: Callable) -> bool:
    """Run the fixed examples and return True after all checks pass. A mismatched observation
    raises AssertionError.
    """
    assert candidate(3, 4, False) is True
    assert candidate(4, 3, False) is False
    assert candidate(3, 3, True) is False
    try:
        candidate(-1, 0, False)
    except AssertionError:
        pass
    else:
        raise AssertionError('expected AssertionError')
    assert candidate(3, 3, False) is True
    return True


if __name__ == "__main__":
    assert check(my_raft_vote_gate)
    print(f"All tests passed: {__file__}!")
