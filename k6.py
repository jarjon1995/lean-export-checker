#!/usr/bin/env python3
"""k6 - stage 5 first step: C15, a lambda value whose codomain cannot match.

C15  If a declaration's VALUE is a chain of k>=1 lambdas whose body is a bare
     `const` c, then the value's inferred type is Pi(B1..Bk, T_c) where T_c is
     c's own declared type. If the declaration's TYPE is a chain of k foralls
     with codomain C, well-typedness requires C = T_c definitionally.
     Compute only the head normal form (delta-unfold consts that have a value,
     bound depth) of C and of T_c. If one heads to a `sort` and the other to a
     `forallE`, they can never be definitionally equal: a Sort is not a Pi.
     Reject.
This is the pi-closure-context shape: `bad : TrueTy -> FalseTy := fun _ => FalseTy`
where the body's type is Prop and the declared codomain is the Pi FalseTy.
Measured over the whole corpus before being trusted.
"""
import json, sys, glob, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k5

def load(path):
    E, L, D, IND = k5.load_all(path)
    consts = {}   # name id -> (type_expr_id, value_expr_id or None)
    def put(nm, ty, val):
        if isinstance(nm, int):
            consts[nm] = (ty, val)
    for blk in IND:
        for t in blk.get("types", []):
            if not isinstance(t, dict): continue
            put(t.get("name"), t.get("type"), None)
        for ct in blk.get("ctors", []):
            if not isinstance(ct, dict): continue
            put(ct.get("name"), ct.get("type"), None)
        for rec in blk.get("recs", []):
            if not isinstance(rec, dict): continue
            put(rec.get("name"), rec.get("type"), rec.get("value"))
    for d in D:
        if not isinstance(d, dict): continue
        nm = d.get("name")
        if isinstance(nm, int):
            consts[nm] = (d.get("type"), d.get("value"))
    return E, L, D, IND, consts

def hnf(E, consts, t, depth=0):
    """Head normal form classification by delta-unfolding only."""
    while depth < 200:
        n = E.get(t)
        if n is None:
            return None
        if "sort" in n: return ("sort",)
        if "forallE" in n: return ("pi",)
        if "lam" in n: return ("lam",)
        if "app" in n: return ("app",)
        if "lit" in n: return ("lit",)
        if "bvar" in n: return ("bvar",)
        if "const" in n:
            nm = n["const"]["name"]
            rec = consts.get(nm)
            if rec is None or rec[1] is None:
                return ("rigid", nm)
            t = rec[1]; depth += 1; continue
        if "mdata" in n:
            t = n["mdata"]["expr"]; depth += 1; continue
        if "proj" in n:
            return ("proj",)
        if "letE" in n:
            t = n["letE"]["body"]; depth += 1; continue
        return None
    return None

def lam_chain(E, t):
    k = 0
    while True:
        n = E.get(t, {})
        if "lam" in n and k < 300:
            k += 1; t = n["lam"]["body"]; continue
        return k, t

def pi_chain_len(E, t):
    k = 0
    while True:
        n = E.get(t, {})
        if "forallE" in n and k < 300:
            k += 1; t = n["forallE"]["body"]; continue
        return k, t

def check_c15(path):
    E, L, D, IND, consts = load(path)
    errs = []
    for d in D:
        k, body = lam_chain(E, d.get("value"))
        if k == 0 or "const" not in E.get(body, {}):
            continue
        j, cod = pi_chain_len(E, d.get("type"))
        if j != k:
            continue
        c = E[body]["const"]["name"]
        tc = consts.get(c)
        if tc is None or tc[0] is None:
            continue
        hC = hnf(E, consts, cod)
        hT = hnf(E, consts, tc[0])
        if hC and hT and {hC[0], hT[0]} == {"sort", "pi"}:
            errs.append(("C15", "decl %s: value is %d lambdas ending in const %s whose type "
                                "heads to %s, but the declared codomain heads to %s" % (
                                    d["name"], k, c, hT[0], hC[0])))
    return errs

def check(path):
    Lst, errs = k5.check(path)
    return Lst, errs + check_c15(path)

if __name__ == "__main__":
    paths = sys.argv[1:] or sorted(glob.glob("/tmp/arena/**/*.ndjson", recursive=True))
    tot = 0
    for p in paths:
        e = check_c15(p)
        if e:
            tot += 1
            print(os.path.basename(p))
            for k, m in e[:3]:
                print("   ", k, m)
    print("files where C15 fires:", tot, "of", len(paths))
