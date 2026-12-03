#!/usr/bin/env python3
"""k2 - stage 3b: two cheap SEMANTIC invariants over recursor rules.

Built on k1 (structural + level plumbing). k1 never asks what a recursor rule
COMPUTES; these two checks are the smallest questions that do, chosen because
each was measured over the whole suite before being trusted:

  C9   a rule whose ctor has nfields > 0 must not reduce, after its binders,
       to a bare bvar / const / lit. A generated rule always applies the motive
       to the ctor fields and the induction hypothesis; a bare variable means
       the fields and the ih are dropped and the rule returns a binder itself.
       Measured over 86 rules in 27 files: fires exactly once, in
       tests/bugs/nat-rec-rules.ndjson (expected reject), never in an accept file.

  C10  a recursor flagged k=true (K-like) belongs to a block with at most one
       constructor. K-reduction discards the case distinction, so a block with
       two constructors cannot be K-like without collapsing distinct ctors.
       Measured over the same 86 rules: fires exactly once, in
       tests/bugs/nat-rec-k-lie.ndjson (expected reject), never in an accept file.

HONEST LIMIT ON BOTH: the denominator is 27 file-based tests and 86 rules.
Neither invariant is derived from the Lean kernel source; each is a regularity
that held on every accept-file rule I can read. If Lean legitimately marks a
two-constructor Prop inductive as K-like, C10 becomes a completeness hole -
no file in this suite shows one, so that risk is unmeasured, not excluded.
Grading is done by grade2.py.
"""
import json, sys, glob, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k1


def strip_lams(E, i):
    """Expression id of the rule body after peeling its lambda binders."""
    while i in E and "lam" in E[i]:
        i = E[i]["lam"]["body"]
    return i


def rule_checks(path):
    """C9 and C10 over the inductive blocks of one export file."""
    E = {}
    errs = []
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            o = json.loads(line)
            if "ie" in o:
                E[o["ie"]] = o
            elif "inductive" in o:
                b = o["inductive"]
                nctor = len(b.get("ctors", []))
                for r in b.get("recs", []):
                    if r.get("k") and nctor > 1:
                        errs.append(("C10", f"rec {r['name']} flagged k=true but its block has {nctor} constructors"))
                    for rule in r.get("rules", []):
                        if rule.get("nfields", 0) > 0:
                            n = E.get(strip_lams(E, rule["rhs"]), {})
                            keys = [x for x in n if x != "ie"]
                            head = keys[0] if keys else "?"
                            if head in ("bvar", "const", "lit"):
                                errs.append(("C9", f"rec {r['name']} rule for ctor {rule['ctor']} has {rule['nfields']} fields but its body is a bare {head}"))
    return errs


def check(path):
    L, errs = k1.check(path)
    return L, errs + rule_checks(path)


def main():
    paths = sys.argv[1:] or sorted(glob.glob("/tmp/arena/**/*.ndjson", recursive=True))
    for p in paths:
        L, errs = check(p)
        print(("REJECT" if errs else "ACCEPT") + "\t" + os.path.basename(p))
        for k, m in errs[:6]:
            print(f"   {k} {m}")


if __name__ == "__main__":
    main()
