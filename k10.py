#!/usr/bin/env python3
"""k10 - stage 7: validate every recursor's reduction rules against the
recursor's OWN declared type. No defeq cache, no hashes.

C19  For each recursor record in an inductive block: walk its declared type's
     Pi chain to the i-th minor premise, count that minor's binder arity, then
     strip the rule's lambdas and count how many arguments it actually applies
     to that minor. Few args than binders means a binder swallows the next
     argument (lean4#14806's observable effect). More args than binders means a
     rule hands the minor something its type has no place for.

The exploit file builds a `step` minor premise whose type has 4 binders while
its rule supplies 3 applications. That mismatch is in the export data itself;
it does not require me to reproduce the union-find cache that produced it.
"""
import sys, os, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k6, k8, k9


def pi_arity(E, t, limit=400):
    """Number of consecutive Pi binders starting at expr id t."""
    k = 0
    while k < limit:
        n = E.get(t, {})
        if "forallE" not in n:
            return k
        k += 1
        t = n["forallE"]["body"]
    return k


def minor_types(E, rec):
    """Return list of minor-premise TYPE expr ids, in cidx order."""
    t = rec.get("type")
    seen = []
    for _ in range(rec.get("numMotives", 1)):
        n = E.get(t, {})
        if "forallE" not in n:
            return None
        seen.append(("motive", n["forallE"]["type"]))
        t = n["forallE"]["body"]
    for _ in range(rec.get("numParams", 0)):
        n = E.get(t, {})
        if "forallE" not in n:
            return None
        seen.append(("param", n["forallE"]["type"]))
        t = n["forallE"]["body"]
    minors = []
    for _ in range(rec.get("numMinors", 0)):
        n = E.get(t, {})
        if "forallE" not in n:
            return None
        minors.append(n["forallE"]["type"])
        t = n["forallE"]["body"]
    return minors


def tail_args(E, e, limit=2000):
    """Strip lambdas from e, then return (head_expr_id, [arg ids])."""
    steps = 0
    while steps < limit:
        n = E.get(e, {})
        if "lam" in n:
            e = n["lam"]["body"]; steps += 1; continue
        if "mdata" in n:
            e = n["mdata"]["expr"]; steps += 1; continue
        break
    return k8.spine(E, e)


def check_c19(path):
    E, L, D, IND, consts = k6.load(path)
    S = k6.strings(path) if hasattr(k6, "strings") else None
    errs = []
    for blk in IND:
        # ctor name id -> (inductive name id, numFields)
        cnames = {}
        for c in blk.get("ctors", []):
            if isinstance(c, dict):
                cnames[c.get("name")] = c
        for rec in blk.get("recs", []):
            if not isinstance(rec, dict):
                continue
            minors = minor_types(E, rec)
            if minors is None:
                errs.append(("C19-shape", "recursor %s: type does not have "
                             "%d motives + %d params + %d minors"
                             % (rec.get("name"), rec.get("numMotives", 1),
                                rec.get("numParams", 0), rec.get("numMinors", 0))))
                continue
            rules = [r for r in rec.get("rules", []) if isinstance(r, dict)]
            if len(rules) != len(minors):
                errs.append(("C19-count", "recursor %s: %d minors, %d rules"
                             % (rec.get("name"), len(minors), len(rules))))
                continue
            for r, mt in zip(rules, minors):
                c = cnames.get(r.get("ctor"))
                cname = r.get("ctor")
                ar = pi_arity(E, mt)
                head, args = tail_args(E, r.get("rhs"))
                # the applied head should be the minor premise itself
                hn = E.get(head, {})
                if not (len(args) >= 1 or True):
                    continue
                if ar != len(args):
                    errs.append(("C19", "recursor %s rule for ctor %s: minor "
                                 "premise takes %d arguments, rule supplies %d"
                                 % (rec.get("name"), cname, ar, len(args))))
    return errs


def check(path):
    Lst, errs = k9.check(path)
    try:
        extra = check_c19(path)
    except Exception as ex:
        extra = [("C19-CRASH", repr(ex))]
    return Lst, errs + extra


if __name__ == "__main__":
    ROOT = glob.glob("/workspace/leanarena/lean-kernel-arena-*")[0]
    paths = sorted(glob.glob(os.path.join(ROOT, "tests", "**", "*.ndjson"), recursive=True))
    tot = 0
    for p in paths:
        e = check_c19(p)
        if e:
            tot += 1
            print(os.path.relpath(p, ROOT))
            for k, m in e[:4]:
                print("   ", k, m)
    print("files where C19 fires:", tot, "of", len(paths))
