#!/usr/bin/env python3
"""k3 - stage 3c: two more checks over the export, both measured before being trusted.

C11  a NON-K recursor rule whose body (after its lambda binders) is a bare
     const or lit cannot be a generated rule: the kernel always builds the body
     from the minor premise, the ctor fields and the recursive applications.
     Extends C9 (which only looked at nfields>0) to field-less constructors.
C12  a `quot` record must carry Lean's fixed quotient signature, not a forged
     type: kind "type" requires a Pi chain of exactly two binders over
     (alpha : Sort u) and (alpha -> alpha -> Prop) whose result is Sort u.
Grading by grade3.py.
"""
import json, sys, glob, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k2


def load(path):
    E, Q = {}, []
    for line in open(path, encoding="utf-8"):
        line = line.strip()
        if not line:
            continue
        o = json.loads(line)
        if "ie" in o:
            E[o["ie"]] = o
        elif "quot" in o:
            Q.append(o["quot"])
    return E, Q


def peel(E, i):
    while i in E and "lam" in E[i]:
        i = E[i]["lam"]["body"]
    return i


def key(n):
    k = [x for x in n if x != "ie"]
    return k[0] if k else "?"


def rule_bodies_are_built(path):
    E, _ = load(path)
    errs = []
    for line in open(path, encoding="utf-8"):
        line = line.strip()
        if not line:
            continue
        o = json.loads(line)
        if "inductive" not in o:
            continue
        for r in o["inductive"].get("recs", []):
            if r.get("k"):
                continue
            for ru in r.get("rules", []):
                n = E.get(peel(E, ru["rhs"]), {})
                if key(n) in ("const", "lit"):
                    errs.append(("C11", f"rec rule for ctor {ru.get('ctor')} (k=false, nfields={ru.get('nfields')}) has a bare {key(n)} as its body"))
    return errs


def quot_signature(path):
    E, Q = load(path)
    errs = []
    for q in Q:
        if q.get("kind") != "type":
            continue
        t = q.get("type")
        # binder 1: (alpha : Sort u)
        n1 = E.get(t, {})
        if key(n1) != "forallE":
            errs.append(("C12", f"quot {q.get('name')}: type is not a Pi chain (got {key(n1)})"))
            continue
        dom = E.get(n1["forallE"]["type"], {})
        if key(dom) != "sort":
            errs.append(("C12", f"quot {q.get('name')}: first domain is not a Sort"))
            continue
        # binder 2: the relation
        n2 = E.get(n1["forallE"]["body"], {})
        if key(n2) != "forallE":
            errs.append(("C12", f"quot {q.get('name')}: expected a second binder for the relation"))
            continue
        rel = E.get(n2["forallE"]["type"], {})
        if key(rel) != "forallE":
            errs.append(("C12", f"quot {q.get('name')}: relation is not alpha -> alpha -> Prop"))
            continue
        # result: Sort u
        res = E.get(n2["forallE"]["body"], {})
        if key(res) != "sort":
            errs.append(("C12", f"quot {q.get('name')}: result is not a Sort (got {key(res)})"))
    return errs


def check(path):
    L, errs = k2.check(path)
    return L, errs + rule_bodies_are_built(path) + quot_signature(path)


def main():
    paths = sys.argv[1:] or sorted(glob.glob("/tmp/arena/**/*.ndjson", recursive=True))
    for p in paths:
        L, errs = check(p)
        print(("REJECT" if errs else "ACCEPT") + "\t" + os.path.basename(p))
        for k, m in errs[:6]:
            print(f"   {k} {m}")


if __name__ == "__main__":
    main()
