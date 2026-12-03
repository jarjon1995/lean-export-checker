#!/usr/bin/env python3
"""k8 - stage 6: C17, a real reducer over natVal literals, delta+beta only.

WHAT MY KERNEL COMPUTES NATIVELY: nothing by name. My kernel has no import
table, so it has no built-in arithmetic; the only reduction it may use is
delta-unfolding of definitions the file itself declares, plus beta. That is
also Lean's rule for Nat.log2 - an ordinary definition, not one of `Nat.succ`
and the fourteen binary operations. So `Nat.log2 8` reduces to 8 here, and a
checker that answers 3 is inventing a native rule it was never given.

C17a  For a declaration whose declared TYPE is an application of a const with
      three or more spine arguments (Eq t x y) and whose VALUE is headed by a
      const named `refl`: reduce x and y with whnf and compare them with the
      refl's own argument. Two literals that differ are not definitionally
      equal, so the declaration is ill typed.
C17b  For an application (f a0..an) whose head f is an in-file const with a Pi
      type: instantiate the Pi chain with the arguments. Where an argument's
      head is a const named `refl`, its type is Eq a a. If the instantiated
      domain at that position reduces to literals l1, l2 and the refl argument
      reduces to literal g, require l1 == g and l2 == g.

Measured over the whole corpus before being trusted.
"""
import json, sys, glob, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k7
import k6

MAXSTEP = 4000


def spine(E, e, cap=300):
    args = []
    while cap > 0 and "app" in E.get(e, {}):
        args.append(E[e]["app"]["arg"]); e = E[e]["app"]["fn"]; cap -= 1
    return e, list(reversed(args))


def subst(E, n, k, repl, lift=0):
    """de Bruijn substitution on a node (n is a dict), returning a dict."""
    if n is None:
        return None
    if "bvar" in n:
        i = n["bvar"]
        if i == k + lift:
            return repl if isinstance(repl, dict) else E.get(repl)
        return {"bvar": i + lift} if i > k + lift else n
    if any(k in n for k in ("const", "sort", "natVal", "lit")):
        return n
    if "lam" in n:
        l = n["lam"]
        return {"lam": {"binderInfo": l["binderInfo"], "name": l["name"],
                        "type": subst(E, E.get(l["type"], {}), k, repl, lift + 1),
                        "body": subst(E, E.get(l["body"], {}), k, repl, lift + 1)}}
    if "forallE" in n:
        l = n["forallE"]
        return {"forallE": {"binderInfo": l["binderInfo"], "name": l["name"],
                            "type": subst(E, E.get(l["type"], {}), k, repl, lift + 1),
                            "body": subst(E, E.get(l["body"], {}), k, repl, lift + 1)}}
    if "app" in n:
        return {"app": {"fn": subst(E, E.get(n["app"]["fn"], {}), k, repl, lift),
                        "arg": subst(E, E.get(n["app"]["arg"], {}), k, repl, lift)}}
    if "proj" in n:
        return {"proj": {"idx": n["proj"]["idx"], "typeName": n["proj"]["typeName"],
                         "struct": subst(E, E.get(n["proj"]["struct"], {}), k, repl, lift)}}
    if "letE" in n:
        l = n["letE"]
        return {"letE": {"name": l["name"],
                         "type": subst(E, E.get(l["type"], {}), k, repl, lift),
                         "value": subst(E, E.get(l["value"], {}), k, repl, lift),
                         "body": subst(E, E.get(l["body"], {}), k, repl, lift + 1)}}
    return n


class Red:
    def __init__(self, E, consts):
        self.E = dict(E); self.consts = consts; self.next = -1; self.steps = 0

    def node(self, n):
        if isinstance(n, int):
            return n
        self.next -= 1; self.E[self.next] = n; return self.next

    def mk(self, n):
        """Intern a synthesised node, turning nested dict children into ids."""
        if not isinstance(n, dict):
            return n
        out = {}
        for k, v in n.items():
            if k == "app":
                out[k] = {"fn": self.mk(v["fn"]), "arg": self.mk(v["arg"])}
            elif k in ("lam", "forallE"):
                out[k] = {kk: self.mk(vv) if kk in ("type", "body") else vv for kk, vv in v.items()}
            elif k == "letE":
                out[k] = {kk: self.mk(vv) if kk in ("type", "value", "body") else vv for kk, vv in v.items()}
            elif k == "proj":
                out[k] = {kk: self.mk(vv) if kk == "struct" else vv for kk, vv in v.items()}
            else:
                out[k] = v
        return self.node(out)

    def whnf(self, e, depth=0):
        while depth < 200:
            self.steps += 1
            if self.steps > MAXSTEP:
                return None
            n = self.E.get(e)
            if n is None:
                return e
            if "const" in n:
                rec = self.consts.get(n["const"]["name"])
                if rec is None or rec[1] is None:
                    return e                       # opaque / no value: rigid
                e = rec[1]; depth += 1; continue
            if "mdata" in n:
                e = n["mdata"]["expr"]; depth += 1; continue
            if "letE" in n:
                e = self.mk(subst(self.E, n["letE"]["body"], 0, self.E.get(n["letE"]["value"], {})))
                depth += 1; continue
            if any(k in n for k in ("sort", "bvar", "natVal", "lit", "lam", "forallE", "proj")):
                return e
            if "app" in n:
                h, args = spine(self.E, e)
                hn = self.E.get(h, {})
                if "lam" in hn:                    # beta
                    cur = h
                    for a in args:
                        cn = self.E.get(cur)
                        if cn is None or "lam" not in cn:
                            break
                        cur = self.mk(subst(self.E, self.E.get(cn["lam"]["body"], {}), 0, a))
                    e = cur; depth += 1; continue
                if "const" in hn:                  # unfold head, keep spine
                    rec = self.consts.get(hn["const"]["name"])
                    if rec is None or rec[1] is None:
                        return e                   # rigid
                    t = rec[1]
                    for a in args:
                        t = self.mk({"app": {"fn": t, "arg": a}})
                    e = t; depth += 1; continue
                return e
            return e
        return None

    def to_lit(self, e):
        h = self.whnf(e)
        if h is None:
            return None
        n = self.E.get(h)
        if n and "natVal" in n:
            return int(n["natVal"])
        return None


def check_c17(path):
    E, L, D, IND, consts = k6.load(path)
    R = Red(E, consts)
    strs = {}
    for line in open(path, encoding="utf-8"):
        o = json.loads(line)
        if "str" in o:
            strs[o["in"]] = o["str"]

    def nm(i, seen=0):
        s = strs.get(i)
        if not s or seen > 30:
            return str(i)
        if s.get("pre", 0) == 0:
            return s["str"]
        return nm(s["pre"], seen + 1) + "." + s["str"]

    def last_name(i):
        return nm(i).split(".")[-1]

    errs = []
    # C17a: declared Eq type vs a refl-headed value
    for d in D:
        ty, val = d.get("type"), d.get("value")
        if ty is None or val is None:
            continue
        ht, aty = spine(R.E, ty)
        hv, av = spine(R.E, val)
        if len(aty) < 3 or "const" not in R.E.get(ht, {}):
            continue
        if len(av) < 2 or "const" not in R.E.get(hv, {}):
            continue
        if last_name(R.E[hv]["const"]["name"]) != "refl":
            continue
        g = R.to_lit(av[-1])
        l1, l2 = R.to_lit(aty[-2]), R.to_lit(aty[-1])
        if g is not None and l1 is not None and l2 is not None and not (l1 == g and l2 == g):
            errs.append(("C17a", "decl %s: value is Eq.refl %d but the declared type relates %d and %d"
                                % (nm(d["name"]), g, l1, l2)))
    # C17b: refl literal argument against the instantiated Pi domain
    for ie, n in list(R.E.items()):
        if "app" not in n:
            continue
        f, args = spine(R.E, ie)
        fn = R.E.get(f, {})
        if "const" not in fn:
            continue
        rec = consts.get(fn["const"]["name"])
        if rec is None or rec[0] is None:
            continue
        cur = rec[0]; inst = []
        for a in args:
            cn = R.E.get(cur, {})
            if "forallE" not in cn:
                break
            # inst[pos] is the DOMAIN of the binder being consumed. cur is already
            # the result of substituting the previous arguments, and subst recurses
            # into forallE.type, so this domain is correctly instantiated.
            inst.append(cn["forallE"]["type"])
            cur = R.mk(subst(R.E, R.E.get(cn["forallE"]["body"], {}), 0, a))
        for pos, a in enumerate(args):
            if pos >= len(inst):
                break
            ah, aargs = spine(R.E, a)
            an = R.E.get(ah, {})
            if "const" not in an or last_name(an["const"]["name"]) != "refl":
                continue
            g = R.to_lit(aargs[-1])
            dh, dargs = spine(R.E, inst[pos])
            if len(dargs) < 3:
                continue
            l1, l2 = R.to_lit(dargs[-2]), R.to_lit(dargs[-1])
            if g is not None and l1 is not None and l2 is not None and not (l1 == g and l2 == g):
                errs.append(("C17b", "%s applied to Eq.refl %d where the domain reduces to %d = %d"
                                    % (nm(fn["const"]["name"]), g, l1, l2)))
    return errs


def check(path):
    Lst, errs = k7.check(path)
    try:
        extra = check_c17(path)
    except Exception as ex:
        extra = [("C17-CRASH", repr(ex))]
    return Lst, errs + extra


if __name__ == "__main__":
    ROOT = glob.glob("/workspace/leanarena/lean-kernel-arena-*")[0]
    paths = sorted(glob.glob(os.path.join(ROOT, "tests", "**", "*.ndjson"), recursive=True))
    tot = 0
    for p in paths:
        e = check_c17(p)
        if e:
            tot += 1
            print(os.path.relpath(p, ROOT))
            for k, m in e[:3]:
                print("   ", k, m)
    print("files where C17 fires:", tot, "of", len(paths))
