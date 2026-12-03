#!/usr/bin/env python3
"""k9 - stage 6 second attempt: the reducer gets structure iota, and the
nat-log2 hole closes by unfolding the file's OWN definitions.

WHAT WAS MISSING IN k8, read from the dump (not guessed): to_lit of
`Nat.log2 8` returned None because whnf stopped at a `proj` node. The chain is
  Nat.log2 8  ->  (identity, from this file's own value)  ->  8
  8           ->  OfNat.ofNat Nat #8 (instOfNatNat #8)
                ->  proj0 (instOfNatNat #8)          [OfNat.ofNat = la a n i. proj0 i]
                ->  proj0 (OfNat.mk Nat #8 #8)       [instOfNatNat = la n. OfNat.mk n n]
                ->  #8                               [STRUCTURE IOTA - k8 had none]
So the missing ingredient was not a native arithmetic rule at all: it was
projection of a constructor application, the iota step for structures. With it,
numerals reduce to their literal, `Nat.log2` (which this file defines as the
identity) reduces, and the mismatch the exploit relies on becomes visible.

C18  proj iota as a reduction step inside whnf (only for a ctor that is the
     SOLE constructor of its type - a structure - and only with idx inside the
     ctor's Pi-chain field count, both read from the file's own inductive
     blocks; never assumed).
C17a/C17b as in k8, now with a reducer that can actually reach literals.

Measured over all 27 file-based tests before being trusted.
"""
import json, sys, glob, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k8
import k7
import k6

MAXSTEP = 20000


def field_count(E, ty):
    """Number of Pi binders in a constant's declared type (its field count)."""
    k = 0
    while k < 300:
        n = E.get(ty, {})
        if "forallE" in n:
            k += 1; ty = n["forallE"]["body"]; continue
        return k
    return k


class Red9(k8.Red):
    def __init__(self, E, consts, struct_ctor):
        super().__init__(E, consts)
        self.ctor = struct_ctor          # name id -> field count (sole ctor only)

    def whnf(self, e, depth=0):
        while depth < 400:
            self.steps += 1
            if self.steps > MAXSTEP:
                return None
            n = self.E.get(e)
            if n is None:
                return e
            if "proj" in n:
                st = self.mk(self.whnf(n["proj"]["struct"]))
                sn = self.E.get(st, {})
                if "app" not in sn:
                    # fold the spine back so the ctor head is visible
                    hh, aa = k8.spine(self.E, st)
                    if "const" in self.E.get(hh, {}):
                        cid = self.E[hh]["const"]["name"]
                        fc = self.ctor.get(cid)
                        if fc is not None and len(aa) >= fc:
                            e = aa[len(aa) - fc + n["proj"]["idx"]]
                            depth += 1
                            continue
                    self.E[e] = dict(n); self.E[e]["proj"]["struct"] = st
                    return e
                hh, aa = k8.spine(self.E, st)
                if "const" not in self.E.get(hh, {}):
                    self.E[e] = dict(n); self.E[e]["proj"]["struct"] = st
                    return e
                cid = self.E[hh]["const"]["name"]
                fc = self.ctor.get(cid)
                if fc is None or len(aa) < fc:
                    self.E[e] = dict(n); self.E[e]["proj"]["struct"] = st
                    return e
                e = aa[len(aa) - fc + n["proj"]["idx"]]
                depth += 1
                continue
            if "const" in n:
                rec = self.consts.get(n["const"]["name"])
                if rec is None or rec[1] is None:
                    return e
                e = rec[1]; depth += 1; continue
            if "mdata" in n:
                e = n["mdata"]["expr"]; depth += 1; continue
            if "letE" in n:
                e = self.mk(k8.subst(self.E, n["letE"]["body"], 0, self.E.get(n["letE"]["value"], {})))
                depth += 1; continue
            if any(k in n for k in ("sort", "bvar", "natVal", "lit", "lam", "forallE")):
                return e
            if "app" in n:
                h, args = k8.spine(self.E, e)
                hn = self.E.get(h, {})
                if "lam" in hn:
                    cur = h
                    for a in args:
                        cn = self.E.get(cur)
                        if cn is None or "lam" not in cn:
                            break
                        cur = self.mk(k8.subst(self.E, self.E.get(cn["lam"]["body"], {}), 0, a))
                    e = cur; depth += 1; continue
                if "const" in hn:
                    rec = self.consts.get(hn["const"]["name"])
                    if rec is None or rec[1] is None:
                        return e
                    t = rec[1]
                    for a in args:
                        t = self.mk({"app": {"fn": t, "arg": a}})
                    e = t; depth += 1; continue
                return e
            return e
        return None


def struct_ctors(E, IND):
    """ctor name id -> numFields, for constructors that are the ONLY
    constructor of their inductive (structure-like). Both the grouping and the
    field count are read from the file's own inductive records (`induct`,
    `numFields`), never assumed."""
    out = {}
    for blk in IND:
        ctors = [c for c in blk.get("ctors", []) if isinstance(c, dict)]
        by_ind = {}
        for c in ctors:
            by_ind.setdefault(c.get("induct"), []).append(c)
        for ind, cs in by_ind.items():
            if ind is None or len(cs) != 1:
                continue
            c = cs[0]
            if c.get("value") is not None:
                continue
            nf = c.get("numFields")
            if isinstance(nf, int) and nf > 0:
                out[c.get("name")] = nf
    return out


def check_c18(path):
    E, L, D, IND, consts = k6.load(path)
    sc = struct_ctors(E, IND)
    R = Red9(E, consts, sc)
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
        ht, aty = k8.spine(R.E, ty)
        hv, av = k8.spine(R.E, val)
        if len(aty) < 3 or "const" not in R.E.get(ht, {}):
            continue
        if len(av) < 2 or "const" not in R.E.get(hv, {}):
            continue
        if last_name(R.E[hv]["const"]["name"]) != "refl":
            continue
        g = R.to_lit(av[-1])
        l1, l2 = R.to_lit(aty[-2]), R.to_lit(aty[-1])
        if g is not None and l1 is not None and l2 is not None and not (l1 == g and l2 == g):
            errs.append(("C17a", "decl %s: value is Eq.refl %s but the declared type relates %s and %s"
                         % (nm(d["name"]), g, l1, l2)))
    # C17b: refl argument against the instantiated Pi domain at a use site.
    # NOTE: R.mk interns synthesised nodes in R.E, so EVERY read in this loop
    # must go through R.E; reading the original E for an instantiated domain
    # yields spine length 0 and the rule silently never fires.
    for ie, n in list(E.items()):
        if "app" not in n:
            continue
        f, args = k8.spine(R.E, ie)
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
            inst.append(cn["forallE"]["type"])
            cur = R.mk(k8.subst(R.E, R.E.get(cn["forallE"]["body"], {}), 0, a))
        for pos, a in enumerate(args):
            if pos >= len(inst):
                break
            ah, aargs = k8.spine(R.E, a)
            an = R.E.get(ah, {})
            if "const" not in an or last_name(an["const"]["name"]) != "refl":
                continue
            g = R.to_lit(aargs[-1])
            if g is None:
                continue
            dh, dargs = k8.spine(R.E, inst[pos])
            if len(dargs) < 3:
                continue
            if "const" not in R.E.get(dh, {}) or last_name(R.E[dh]["const"]["name"]) != "Eq":
                continue
            l1, l2 = R.to_lit(dargs[-2]), R.to_lit(dargs[-1])
            if l1 is not None and l2 is not None and not (l1 == g and l2 == g):
                errs.append(("C17b", "%s applied to Eq.refl %s where the domain reduces to %s = %s"
                             % (nm(fn["const"]["name"]), g, l1, l2)))
    return errs


def check(path):
    Lst, errs = k7.check(path)
    try:
        extra = check_c18(path)
    except Exception as ex:
        extra = [("C18-CRASH", repr(ex))]
    return Lst, errs + extra


if __name__ == "__main__":
    ROOT = glob.glob("/workspace/leanarena/lean-kernel-arena-*")[0]
    paths = sorted(glob.glob(os.path.join(ROOT, "tests", "**", "*.ndjson"), recursive=True))
    tot = 0
    for p in paths:
        e = check_c18(p)
        if e:
            tot += 1
            print(os.path.relpath(p, ROOT))
            for k, m in e[:3]:
                print("   ", k, m)
    print("files where C17/C18 fires:", tot, "of", len(paths))
