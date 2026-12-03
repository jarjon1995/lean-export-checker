#!/usr/bin/env python3
"""k11 - stage 8: C20, a reduction rule's ctor must belong to its own inductive.

C19 checks arity of a rule against the recursor's declared type. It reported
nested-name-capture as "3 minors, 1 rules", which is true but not the fault:
that rule's `ctor` id names a constructor declared in a DIFFERENT inductive
block, so the rule rewrites a term the recursor has no case for. C20 names the
actual malformation. Measured here: 86 rules, exactly 1 such cross-block ctor,
in a file the arena marks reject.
"""
import sys, os, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k10

def check_c20(path):
    E, L, D, IND, consts = k6.load(path)
    errs = []
    for blk in IND:
        ids = {c.get("name") for c in blk.get("ctors", []) if isinstance(c, dict)}
        for rec in blk.get("recs", []):
            if not isinstance(rec, dict):
                continue
            for r in rec.get("rules", []):
                if not isinstance(r, dict):
                    continue
                if r.get("ctor") not in ids:
                    errs.append(("C20", "recursor %s rule cites ctor %s which is "
                                 "not a constructor of this inductive (declared: %s)"
                                 % (rec.get("name"), r.get("ctor"), sorted(ids))))
    return errs

import k6
def check(path):
    Lst, errs = k10.check(path)
    try:
        extra = check_c20(path)
    except Exception as ex:
        extra = [("C20-CRASH", repr(ex))]
    return Lst, errs + extra

if __name__ == "__main__":
    ROOT = glob.glob("/workspace/leanarena/lean-kernel-arena-*")[0]
    paths = sorted(glob.glob(os.path.join(ROOT, "tests", "**", "*.ndjson"), recursive=True))
    tot = 0
    for p in paths:
        e = check_c20(p)
        if e:
            tot += 1
            print(os.path.relpath(p, ROOT))
            for k, m in e[:4]:
                print("   ", k, m)
    print("files where C20 fires:", tot, "of", len(paths))
