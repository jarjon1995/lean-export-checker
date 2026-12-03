#!/usr/bin/env python3
"""k4 - stage 4 first step: C13, definitional equality of Sorts on identity bodies.

C13  Walk a declaration's type (forallE chain) and value (lam chain) together.
     At the leaf, if the value is a bare bvar bound by one of these binders,
     the binder's declared type must be definitionally equal to the Pi
     codomain. Where both are Sorts, defeq of Sort A and Sort B is level
     equality: eq(A, B) with the real imax algebra (lvl4). A checker that
     compares levels structurally without the successor offset accepts the
     universe-collapsing identity down.{u,v} : Sort (succ (imax u v)) -> Sort (imax u v).
Measured over every declaration in the suite before being trusted.
"""
import json, sys, glob, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k3
import lvl4 as LV


def load_all(path):
    E, L, D = {}, {}, []
    for line in open(path, encoding="utf-8"):
        line = line.strip()
        if not line:
            continue
        o = json.loads(line)
        if "ie" in o:
            E[o["ie"]] = o
        elif "il" in o:
            L[o["il"]] = o
        elif "def" in o or "thm" in o:
            D.append(o["def"] if "def" in o else o["thm"])
    L.setdefault(0, {"zero": True})
    return E, L, D


def Lnorm(L, i, seen=None):
    """Normalise level id i to a lvl4 frozenset."""
    if i == 0:
        return LV.N(0)
    n = L.get(i)
    if n is None:
        return None
    if "zero" in n:
        return LV.N(0)
    if "param" in n:
        return LV.P("p%s" % n["param"])
    if "succ" in n:
        sub = Lnorm(L, n["succ"])
        return None if sub is None else LV.succ(sub)
    if "imax" in n:
        a = Lnorm(L, n["imax"][0]); b = Lnorm(L, n["imax"][1])
        return None if a is None or b is None else LV.imax(a, b)
    if "max" in n:
        parts = [Lnorm(L, x) for x in n["max"]]
        if any(p is None for p in parts):
            return None
        out = LV.N(0)
        for p in parts:
            out = LV.max_(out, p)
        return out
    return None


def sort_level(E, i):
    n = E.get(i, {})
    return n["sort"] if "sort" in n else None


def check_c13(path):
    E, L, D = load_all(path)
    errs = []
    for d in D:
        t, v = d.get("type"), d.get("value")
        binder_types = []
        while True:
            tn, vn = E.get(t, {}), E.get(v, {})
            if "forallE" in tn and "lam" in vn:
                binder_types.append(tn["forallE"]["type"])
                t, v = tn["forallE"]["body"], vn["lam"]["body"]
                continue
            break
        vn = E.get(v, {})
        if "bvar" not in vn or not binder_types:
            continue
        k = vn["bvar"]
        if k >= len(binder_types):
            continue
        dom = binder_types[len(binder_types) - 1 - k]
        a, b = sort_level(E, dom), sort_level(E, t)
        if a is None or b is None:
            continue
        na, nb = Lnorm(L, a), Lnorm(L, b)
        if na is None or nb is None:
            continue
        if not LV.eq(na, nb):
            errs.append(("C13", f"decl {d.get('name')}: identity body of type Sort {LV.show(na)} checked against codomain Sort {LV.show(nb)}; eq fails"))
    return errs


def check(path):
    Lst, errs = k3.check(path)
    return Lst, errs + check_c13(path)


if __name__ == "__main__":
    paths = sys.argv[1:] or sorted(glob.glob("/tmp/arena/**/*.ndjson", recursive=True))
    tot = 0
    for p in paths:
        e = check_c13(p)
        if e:
            tot += 1
            print(os.path.relpath(p, "/tmp/arena"))
            for k, m in e[:4]:
                print("   ", k, m)
    print("files where C13 fires:", tot, "of", len(paths))
