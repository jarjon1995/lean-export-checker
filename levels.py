#!/usr/bin/env python3
"""Universe level algebra for my own Lean 4 checker (stage 2, scaffolding).

Normal form of a level: max over a set of TERMS, where a term is either
  ('p', param_name, offset)   -- param plus a natural offset
  ('n', value)                -- a natural number
  ('i', a, b)                 -- imax(a, b) with a, b already normalised
No max nesting, no succ nesting: succ distributes over max, and imax with a
zero/natural first argument collapses (imax 0 v = v, imax n v = max n v).

Why this shape and not structural comparison: the arena's bugs/level-imax-leq
and bugs/level-imax-normalization are both exactly about a checker that keeps
succ as a wrapper and drops the accumulated offset when it decomposes
imax u (param v). Keeping the offset inside the term is what makes
succ(imax 0 v) and imax 0 v different normal forms.

Self-test: python3 levels.py
"""
from __future__ import annotations

ZERO = frozenset()  # max over the empty set == 0


def norm(node, levels):
    """node: ('zero',) | ('succ', id) | ('max', [ids]) | ('imax', a, b)
    | ('param', name);  levels: id -> node.  Returns a frozenset of terms."""
    tag = node[0]
    if tag == "zero":
        return frozenset({("n", 0)})
    if tag == "param":
        return frozenset({("p", node[1], 0)})
    if tag == "succ":
        return succ(norm(levels[node[1]], levels))
    if tag == "max":
        out = frozenset()
        for i in node[1]:
            out |= norm(levels[i], levels)
        return collapse(out)
    if tag == "imax":
        a = norm(levels[node[1]], levels)
        b = norm(levels[node[2]], levels)
        return collapse(frozenset({("i", a, b)}))
    raise ValueError(f"unknown level node {tag}")


def succ(terms):
    out = set()
    for t in terms:
        if t[0] == "n":
            out.add(("n", t[1] + 1))
        elif t[0] == "p":
            out.add(("p", t[1], t[2] + 1))
        else:
            a, b = t[1], t[2]
            # succ(imax a b) = imax (succ a) (succ b) when a is not a nat
            out.add(("i", frozenset(succ(a)), frozenset(succ(b))))
    return collapse(frozenset(out))


def collapse(terms):
    """imax 0 v -> v ; imax n v -> max n v ; drop terms dominated by another."""
    out = set()
    for t in terms:
        if t[0] == "i":
            a, b = t[1], t[2]
            if a == ZERO or a == frozenset({("n", 0)}):
                out |= b
                continue
            if len(a) == 1 and next(iter(a))[0] == "n":
                out |= b | a
                continue
        out.add(t)
    if len(out) > 1:
        out.discard(("n", 0))  # max(..., 0) is redundant once anything else is there
    # a term with a smaller-or-equal offset never exceeds one with a larger one
    keep = set()
    for t in out:
        if any(u is not t and dominates(u, t) for u in out):
            continue
        keep.add(t)
    return frozenset(keep)


def dominates(u, t):
    """Sound-only dominance used for normal-form tidiness: same kind, u >= t."""
    if u[0] != t[0]:
        return False
    if u[0] == "n":
        return u[1] >= t[1]
    if u[0] == "p":
        return u[1] == t[1] and u[2] >= t[2]
    return u[1] == t[1] and u[2] == t[2]


def leq(a, b):
    """True only when provably a <= b for every assignment of the params.
    Decidable fragment: every term of a must be matched by a term of b that is
    >= it (same param with >= offset, a larger nat, or an imax that bounds it).
    Unknown comparisons return False, which is the safe answer for a checker."""
    return all(any(bound(u, t) for t in b) for u in a)


def bound(u, t):
    if u[0] == "n":
        if t[0] == "n":
            return u[1] <= t[1]
        if t[0] == "p":
            return False
        return leq(frozenset({u}), t[1]) or leq(frozenset({u}), t[2])
    if u[0] == "p":
        if t[0] == "p" and t[1] == u[1]:
            return u[2] <= t[2]
        if t[0] == "i":
            # imax(a,b) >= a and >= b for every assignment, so a param is
            # bounded by either component.
            return (leq(frozenset({u}), t[1])
                    or leq(frozenset({u}), t[2])) and u[2] == 0
        return False
    # u is imax(a,b) <= t iff a <= t and b <= t
    return leq(u[1], frozenset({t})) and leq(u[2], frozenset({t}))


def eq(a, b):
    return leq(a, b) and leq(b, a)


def show(terms):
    def one(t):
        if t[0] == "n":
            return str(t[1])
        if t[0] == "p":
            return t[1] + (f"+{t[2]}" if t[2] else "")
        return f"imax({show(t[1])},{show(t[2])})"
    return "max(" + ", ".join(sorted(map(one, terms))) + ")" if terms else "0"


if __name__ == "__main__":
    lv = {
        1: ("zero",), 2: ("param", "u"), 3: ("param", "v"),
        4: ("imax", 2, 3),                       # imax u v
        5: ("succ", 4),                          # succ (imax u v)
        6: ("imax", 1, 3),                       # imax 0 v
        7: ("succ", 6),                          # succ (imax 0 v)
        8: ("max", [4, 3]),
    }
    A = norm(lv[4], lv)          # imax u v
    S = norm(lv[5], lv)          # succ (imax u v)
    I0 = norm(lv[6], lv)         # imax 0 v
    S0 = norm(lv[7], lv)         # succ (imax 0 v)
    checks = [
        ("leq(succ(imax u v), imax u v) is FALSE", not leq(S, A)),
        ("leq(imax u v, succ(imax u v)) is TRUE", leq(A, S)),
        ("imax 0 v normalises to v", I0 == norm(lv[3], lv)),
        ("imax 0 v != succ(imax 0 v)", not eq(I0, S0)),
        ("succ(imax 0 v) = v+1", S0 == frozenset({("p", "v", 1)})),
        ("max(imax u v, v) keeps both", show(norm(lv[8], lv)) != show(A)),
        ("leq(u, u+2) true, leq(u+2, u) false",
         leq(frozenset({("p", "u", 0)}), frozenset({("p", "u", 2)}))
         and not leq(frozenset({("p", "u", 2)}), frozenset({("p", "u", 0)}))),
        ("imax n v collapses to max(n, v)",
         norm(("imax", 1, 3), lv) == norm(("max", [1, 3]), lv)),
    ]
    for label, ok in checks:
        print(("PASS " if ok else "FAIL ") + label)
    print("normal forms:", show(A), show(S), show(I0), show(S0))
