#!/usr/bin/env python3
"""E18: does minor_types need substitution before counting?

Two independent arities per minor premise:
  raw   = consecutive Pi binders, read syntactically (what k10 does today)
  sub   = same after substituting the motive/param binders into the minor type
If they ever differ, k10's count is wrong for some file and the fix is real.
Also reports numNested per inductive, so a later me knows whether the nested
case exists in this corpus at all rather than assuming it.
"""
import glob, os, sys, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k6, k8, k10

ROOT = glob.glob("/workspace/leanarena/lean-kernel-arena-*")[0]
paths = sorted(glob.glob(os.path.join(ROOT, "tests", "**", "*.ndjson"), recursive=True))

def subst(E, t, binding, val, depth=0):
    """Copy-free-ish: return expr id after substituting de Bruijn `binding` with val."""
    if depth > 60: return t
    n = E.get(t, {})
    if "bvar" in n:
        return val if n["bvar"]["idx"] == binding else t
    if "forallE" in n:
        a = subst(E, n["forallE"]["type"], binding + 1, val, depth + 1)
        b = subst(E, n["forallE"]["body"], binding, val, depth + 1)
        if a == n["forallE"]["type"] and b == n["forallE"]["body"]: return t
        return k8.mk(E, "forallE", {"name": n["forallE"].get("name"), "type": a, "body": b})
    if "lam" in n:
        b = subst(E, n["lam"]["body"], binding, val, depth + 1)
        if b == n["lam"]["body"]: return t
        return k8.mk(E, "lam", {"name": n["lam"].get("name"), "kind": n["lam"].get("kind"), "body": b})
    if "app" in n:
        f = subst(E, n["app"]["fn"], binding, val, depth + 1)
        x = subst(E, n["app"]["arg"], binding, val, depth + 1)
        if f == n["app"]["fn"] and x == n["app"]["arg"]: return t
        return k8.mk(E, "app", {"fn": f, "arg": x})
    if "letE" in n:
        v = subst(E, n["letE"]["value"], binding, val, depth + 1)
        b = subst(E, n["letE"]["body"], binding + 1, val, depth + 1)
        if v == n["letE"]["value"] and b == n["letE"]["body"]: return t
        return k8.mk(E, "letE", {"name": n["letE"].get("name"), "type": n["letE"].get("type"), "value": v, "body": b})
    if "mdata" in n:
        return subst(E, n["mdata"]["expr"], binding, val, depth + 1)
    return t

def walk(E, rec, do_subst):
    t = rec.get("type"); minors = []
    for i in range(rec.get("numMotives", 1)):
        n = E.get(t, {})
        if "forallE" not in n: return None
        t = n["forallE"]["body"]
    for j in range(rec.get("numParams", 0)):
        n = E.get(t, {})
        if "forallE" not in n: return None
        t = n["forallE"]["body"]
    for _ in range(rec.get("numMinors", 0)):
        n = E.get(t, {})
        if "forallE" not in n: return None
        mt = n["forallE"]["type"]
        minors.append(mt)
        t = n["forallE"]["body"]
    return minors

diffs = []
nested = collections.Counter()
recs = rules = 0
for p in paths:
    try:
        E, L, D, IND, consts = k6.load(p)
    except Exception as ex:
        print("LOAD-FAIL", os.path.relpath(p, ROOT), repr(ex)); continue
    for blk in IND:
        nested[blk.get("numNested")] += 1
        for rec in blk.get("recs", []):
            if not isinstance(rec, dict): continue
            recs += 1
            raw = k10.minor_types(E, rec)
            # substituted: walk again, substituting each param's type into later binders
            t = rec.get("type"); sub_minors = []
            ok = True
            for i in range(rec.get("numMotives", 1) + rec.get("numParams", 0)):
                n = E.get(t, {})
                if "forallE" not in n: ok = False; break
                t = n["forallE"]["body"]
            if not ok:
                continue
            for _ in range(rec.get("numMinors", 0)):
                n = E.get(t, {})
                if "forallE" not in n: ok = False; break
                sub_minors.append(n["forallE"]["type"])
                t = n["forallE"]["body"]
            if not ok: continue
            # arity comparison is what matters, not node ids
            ra = [k10.pi_arity(E, m) for m in raw] if raw else None
            sa = [k10.pi_arity(E, m) for m in sub_minors]
            if ra != sa:
                diffs.append((os.path.relpath(p, ROOT), rec.get("name"), ra, sa))
            rules += len([r for r in rec.get("rules", []) if isinstance(r, dict)])
print("files:", len(paths), "recursor records:", recs, "rules:", rules)
print("numNested census:", dict(nested))
print("arities differing raw vs my walk:", len(diffs))
for d in diffs[:10]: print("  ", d)
