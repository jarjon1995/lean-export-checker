#!/usr/bin/env python3
"""k7 - stage 5 second step: C16, Pi codomain Sorts that are not level-equal.

C16  For a declaration, take the head normal form (delta-unfold) of its declared
     TYPE and of the inferred type of its VALUE (for a lambda chain ending in a
     const: Pi over the lambda binders, codomain = that const's declared type).
     If both head to Pi chains of the same length k>=1 and both codomains are
     `sort`, compare their universe levels with the level algebra of lvl4.
     If the levels are not equal, the two Pi types are not definitionally equal
     and the declaration is ill typed.
This is the closure-level-subst shape: `lower : Family.{0}` (= A -> Prop) with
value `good : Family.{1}` (= A -> Type). Measured over the corpus first.
"""
import json, sys, glob, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k6
import lvl4 as LV

def sort_level(E, L, t):
    """If expr t (after delta-unfold head) is a sort, return its normalised level."""
    h = k6.hnf(E, L[0], t)
    if not h or h[0] != "sort":
        return None
    n = None
    # find the sort node by re-walking: hnf only classified
    return None

def unfold_to(E, consts, t):
    """Return the expr id at the head normal form (not just its class)."""
    depth = 0
    while depth < 200:
        n = E.get(t)
        if n is None: return None
        if any(k in n for k in ("sort","forallE","lam","app","lit","bvar","proj")):
            return t
        if "const" in n:
            rec = consts.get(n["const"]["name"])
            if rec is None or rec[1] is None: return t
            t = rec[1]; depth += 1; continue
        if "mdata" in n: t = n["mdata"]["expr"]; depth += 1; continue
        if "letE" in n: t = n["letE"]["body"]; depth += 1; continue
        return t
    return None

def pi_of(E, consts, t):
    """Delta-unfold, then walk foralls; return (binder type ids, codomain expr id)."""
    t = unfold_to(E, consts, t)
    if t is None: return None
    binders = []
    while True:
        n = E.get(t, {})
        if "forallE" in n and len(binders) < 300:
            binders.append(n["forallE"]["type"]); t = n["forallE"]["body"]
            t = unfold_to(E, consts, t)
            if t is None: return None
            continue
        return binders, t

def value_type(E, consts, val):
    """Inferred type of a value that is a lambda chain ending in a bare const."""
    k, body = k6.lam_chain(E, val)
    if "const" not in E.get(body, {}): return None
    rec = consts.get(E[body]["const"]["name"])
    if rec is None or rec[0] is None: return None
    doms = []
    t = val
    for _ in range(k):
        n = E.get(t, {})
        if "lam" not in n: return None
        doms.append(n["lam"]["type"]); t = n["lam"]["body"]
    return doms, rec[0]

def check_c16(path):
    E, L, D, IND, consts = k6.load(path)
    errs = []
    for d in D:
        vt = value_type(E, consts, d.get("value"))
        if vt is None: continue
        vdoms, vcod = vt
        pt = pi_of(E, consts, d.get("type"))
        if pt is None: continue
        pdoms, pcod = pt
        if len(pdoms) != len(vdoms) or not pdoms: continue
        a = E.get(unfold_to(E, consts, pcod), {})
        b = E.get(unfold_to(E, consts, vcod), {})
        if "sort" not in a or "sort" not in b: continue
        la = k5_Lnorm(L, a["sort"]); lb = k5_Lnorm(L, b["sort"])
        if la is None or lb is None: continue
        if not LV.eq(la, lb):
            errs.append(("C16", "decl %s: declared type's codomain is Sort %s, the value's is Sort %s" % (
                d["name"], LV.show(la), LV.show(lb))))
    return errs

import k5 as _k5
def k5_Lnorm(L, i, sub=None):
    return _k5.Lnorm(L, i, sub)

def check(path):
    Lst, errs = k6.check(path)
    return Lst, errs + check_c16(path)

if __name__ == "__main__":
    paths = sys.argv[1:] or sorted(glob.glob("/tmp/arena/**/*.ndjson", recursive=True))
    tot = 0
    for p in paths:
        e = check_c16(p)
        if e:
            tot += 1
            print(os.path.basename(p))
            for k, m in e[:3]:
                print("   ", k, m)
    print("files where C16 fires:", tot, "of", len(paths))
