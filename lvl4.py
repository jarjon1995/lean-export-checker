"""Self-contained universe-level algebra for k4: zero, succ, param, max, imax.
Normal form = frozenset of terms; term = ('n',k) | ('p',name,k) | ('i',a,b,k)
with a,b themselves frozensets (imax terms carry their arguments so the
Lean rule imax u v = if isNat u then max u v else max u (v+1) can be applied).
"""
def N(k): return frozenset({('n', k)})
def P(name, k=0): return frozenset({('p', name, k)})

def succ(a):
    return frozenset({_bump(t, 1) for t in a}) if a else N(1)

def _bump(t, k):
    if t[0] == 'n': return ('n', t[1] + k)
    if t[0] == 'p': return ('p', t[1], t[2] + k)
    return ('i', t[1], t[2], t[3] + k)

def max_(a, b):
    return frozenset(a | b)

def is_nat(a):
    return all(t[0] == 'n' for t in a)

def imax(a, b):
    # Lean: imax u v = if isNat u then max u v else max u (v+1)
    if is_nat(a):
        return max_(a, b)
    return max_(a, succ(b))

def norm(node):
    """node: ('zero',) | ('succ', sub) | ('param', name) | ('max', [ids]) | ('imax', a, b)
    with sub/a/b already normalised frozensets or raw nodes via norm recursion."""
    k = node[0]
    if k == 'zero': return N(0)
    if k == 'succ': return succ(node[1] if isinstance(node[1], frozenset) else norm(node[1]))
    if k == 'param': return P(node[1])
    if k == 'max':
        out = N(0)
        for x in node[1]:
            out = max_(out, x if isinstance(x, frozenset) else norm(x))
        return out
    if k == 'imax':
        a = node[1] if isinstance(node[1], frozenset) else norm(node[1])
        b = node[2] if isinstance(node[2], frozenset) else norm(node[2])
        return imax(a, b)
    raise ValueError(k)

def leq_term(t, s):
    """t <= s for single terms (s bounds t)."""
    if t[0] == 'n':
        if s[0] == 'n': return t[1] <= s[1]
        if s[0] == 'p': return True          # param + k >= 0 always (params >= 0)
        # s = imax: max(a, b or b+1) >= n iff a >= n or the other side >= n
        return leq(N(t[1]), s[1]) or leq(N(t[1]), _imax_other(s))
    if t[0] == 'p':
        if s[0] == 'p' and s[1] == t[1]: return t[2] <= s[2]
        if s[0] == 'i':
            return leq(P(t[1], t[2]), s[1]) or leq(P(t[1], t[2]), _imax_other(s))
        return False
    # t = imax(a,b)+k  <= s  iff a+k <= s and other+k <= s
    if s[0] == 'i' and s[1] == t[1] and s[2] == t[2]: return t[3] <= s[3]
    return leq(_imax_maxed(t), s)

def _imax_other(s):
    return succ(s[2]) if not is_nat(s[1]) else s[2]

def _imax_maxed(t):
    return max_(t[1], _imax_other(t)) if not is_nat(t[1]) else max_(t[1], t[2])

def leq(a, b):
    """a <= b: every term of a is bounded by some term of b."""
    return all(any(leq_term(t, s) for s in b) for t in a)

def eq(a, b): return leq(a, b) and leq(b, a)

def show(a):
    if not a: return "0"
    def one(t):
        if t[0] == 'n': return str(t[1])
        if t[0] == 'p': return t[1] + ("+%d" % t[2] if t[2] else "")
        return "imax(%s,%s)%s" % (show(t[1]), show(t[2]), "+%d" % t[3] if t[3] else "")
    return "max(" + ", ".join(sorted(map(one, a))) + ")"
