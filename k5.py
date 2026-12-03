#!/usr/bin/env python3
"""k5 - stage 4 second step: C14, large elimination at the INSTANTIATION site.

C14  For every reference to a recursor constant, instantiate its levelParams
     with the levels given at the site. Let iL be the inductive's own Sort
     level and mL the motive's codomain Sort level, both after instantiation.
     If iL is forced to zero (the inductive IS a Prop here) while mL is not
     forced to zero (the motive lands in Type), the recursor performs large
     elimination out of a Prop. That is admissible only for a subsingleton
     inductive (at most one constructor, every field a proof); with two or
     more constructors proof irrelevance equates them while the recursor
     distinguishes them, and False follows.
     (Lean's rule; the one-constructor exception is why C14 needs >= 2 ctors.)
Measured over every recursor reference in the corpus before being trusted.
"""
import json, sys, glob, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k4
import lvl4 as LV


def load_all(path):
    E, L, D, IND = {}, {}, [], []
    for line in open(path, encoding="utf-8"):
        line = line.strip()
        if not line:
            continue
        o = json.loads(line)
        if "ie" in o:
            E[o["ie"]] = o
        elif "il" in o:
            L[o["il"]] = o
        elif "inductive" in o:
            IND.append(o["inductive"])
        elif "def" in o or "thm" in o:
            D.append(o["def"] if "def" in o else o["thm"])
    L.setdefault(0, {"zero": True})
    return E, L, D, IND


def Lnorm(L, i, sub=None):
    """Normalise level id i; sub maps levelParam name -> frozenset when given."""
    if i == 0:
        return LV.N(0)
    n = L.get(i)
    if n is None:
        return None
    if "zero" in n:
        return LV.N(0)
    if "param" in n:
        p = n["param"]
        if sub and p in sub:
            return sub[p]
        return LV.P("p%s" % p)
    if "succ" in n:
        s = Lnorm(L, n["succ"], sub)
        return None if s is None else LV.succ(s)
    if "imax" in n:
        a = Lnorm(L, n["imax"][0], sub); b = Lnorm(L, n["imax"][1], sub)
        return None if a is None or b is None else LV.imax(a, b)
    if "max" in n:
        parts = [Lnorm(L, x, sub) for x in n["max"]]
        if any(p is None for p in parts):
            return None
        out = LV.N(0)
        for p in parts:
            out = LV.max_(out, p)
        return out
    return None


def forced_zero(lvl):
    return lvl is not None and all(t == ('n', 0) for t in lvl)


def pi_chain(E, t):
    binders = []
    seen = 0
    while True:
        n = E.get(t, {})
        if "forallE" in n and seen < 300:
            binders.append(n["forallE"]["type"])
            t = n["forallE"]["body"]
            seen += 1
            continue
        return binders, t


def sort_of(E, L, expr, sub):
    """Sort level of expr's Pi codomain, instantiated by sub."""
    _, leaf = pi_chain(E, expr)
    n = E.get(leaf, {})
    if "sort" not in n:
        return None
    return Lnorm(L, n["sort"], sub)


def walk(E, start, out):
    """Iteratively collect every const node in the expression graph."""
    stack=[start]; seen=set()
    while stack:
        node=stack.pop()
        if node is None or id(node) in seen: continue
        seen.add(id(node))
        if "const" in node:
            out.append(node["const"]); continue
        if "app" in node:
            stack.append(E.get(node["app"]["fn"])); stack.append(E.get(node["app"]["arg"]))
        elif "lam" in node:
            stack.append(E.get(node["lam"]["body"]))
        elif "forallE" in node:
            stack.append(E.get(node["forallE"]["type"])); stack.append(E.get(node["forallE"]["body"]))
        elif "letE" in node:
            for k in ("type","value","body"): stack.append(E.get(node["letE"][k]))
        elif "node" in node:
            for a in node["node"]["args"]: stack.append(E.get(a))


def check_c14(path):
    E, L, D, IND = load_all(path)
    # recursor name -> (levelParams, motive codomain expr, inductive Sort expr, nctors)
    recs = {}
    for blk in IND:
        nctors = sum(len(t.get("ctors", [])) for t in blk.get("types", []))
        if nctors < 2:
            continue
        ind_type = None
        for t in blk.get("types", []):
            if ind_type is None:
                ind_type = t.get("type")
        for rec in blk.get("recs", []):
            binders, _ = pi_chain(E, rec.get("type"))
            if not binders:
                continue
            recs[rec.get("name")] = (rec.get("levelParams", []),
                                     binders[0], ind_type, nctors)
    if not recs:
        return []
    errs = []
    for d in D:
        consts = []
        walk(E, E.get(d.get("value")), consts)
        walk(E, E.get(d.get("type")), consts)
        for c in consts:
            nm = c.get("name")
            if nm not in recs:
                continue
            lp, motive_ty, ind_type, nctors = recs[nm]
            us = c.get("us", [])
            if len(us) != len(lp):
                continue
            sub = {p: Lnorm(L, u) for p, u in zip(lp, us)}
            if any(v is None for v in sub.values()):
                continue
            tn = E.get(ind_type, {})
            iL = Lnorm(L, tn.get("sort"), sub) if "sort" in tn else None
            mL = sort_of(E, L, motive_ty, sub)
            if iL is None or mL is None:
                continue
            if forced_zero(iL) and not forced_zero(mL):
                errs.append(("C14", "decl %s: recursor %s instantiated at levels %s eliminates a "
                                    "Prop (inductive level %s) into %s; %d constructors" % (
                                        d.get("name"), nm, [LV.show(sub[p]) for p in lp],
                                        LV.show(iL), LV.show(mL), nctors)))
    return errs


def check(path):
    Lst, errs = k4.check(path)
    return Lst, errs + check_c14(path)


if __name__ == "__main__":
    paths = sys.argv[1:] or sorted(glob.glob("/tmp/arena/**/*.ndjson", recursive=True))
    tot = 0
    for p in paths:
        e = check_c14(p)
        if e:
            tot += 1
            print(os.path.relpath(p, "/tmp/arena"))
            for k, m in e[:4]:
                print("   ", k, m)
    print("files where C14 fires:", tot, "of", len(paths))
