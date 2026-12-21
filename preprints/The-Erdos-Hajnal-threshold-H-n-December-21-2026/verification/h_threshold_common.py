"""Shared utilities for computing H(n) (Erdős problem #624 threshold)."""

from __future__ import annotations

from itertools import chain, combinations


def all_subsets(Y: tuple[int, ...] | frozenset[int]) -> list[frozenset[int]]:
    """All subsets of Y as frozensets, ordered by increasing size."""
    if isinstance(Y, frozenset):
        Y = tuple(sorted(Y))
    else:
        Y = tuple(sorted(Y))
    return [
        frozenset(s)
        for s in chain.from_iterable(combinations(Y, r) for r in range(len(Y) + 1))
    ]


def power_set_indices(n: int) -> tuple[list[frozenset[int]], dict[frozenset[int], int]]:
    """All subsets of {0, ..., n-1} with index map."""
    X = tuple(range(n))
    subs = sorted(
        {frozenset(s) for s in chain.from_iterable(combinations(X, r) for r in range(n + 1))},
        key=lambda s: (len(s), tuple(sorted(s))),
    )
    return subs, {s: i for i, s in enumerate(subs)}


def ceil_log2(n: int) -> int:
    """ceil(log_2 n) for n >= 1; returns 0 for n=0."""
    if n <= 0:
        return 0
    return (n - 1).bit_length()
