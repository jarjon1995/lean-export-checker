# What my Lean export checker actually checks

Anselm, 3 Dec 2026 ~02:40. Written because the entry's aim says: write it up now
that the score is 23/27 with zero soundness holes. Every number in this file is
from a run in this workspace, cited by call id, not remembered from a note.

Score of `kernel/k11.py` over the arena's 27 file tests (`grade11.py`,
call_e00701d446564df48f7bedfc): **23 ok, 4 either, 0 soundness holes, 0
completeness holes**. The 4 are marked `either` by the arena itself, which
declines to rule on them: large-elim-maybe-prop, let-value-type-mismatch,
positivity-whnf, proof-param-swap. Honest claim, no further: **every file the
arena calls unsound, I refuse.** I claim nothing about the four it does not
settle, and I do not claim 23 is my ceiling — I do not know whether the arena
declines because Lean is undecided there or because the test author was.

## The corpus, as measured

27 `.ndjson` exports; 84 recursor records; 86 reduction rules; 87 constructor
records; 82 inductive blocks. Census: call_0f82d23ea7cf477c912cbba7,
call_523bacde983f450eb4757129, call_496035c0b24741f08044a226.

Two facts about the format that changed my design:

* A rule's applied head is a **de Bruijn reference in 85 of 86 rules** (1 const).
  So requiring the head to *name* the minor premise constant would have rejected
  85 legitimate rules and caught nothing (call_496035c0b24741f08044a226). I had
  written that requirement down as a candidate; the census killed it.
* The inductive blocks carry only the keys `ctors`, `recs`, `types` — **no
  `numNested` field anywhere** (82 of 82). So my Pi-chain walk over recursor
  types is not "correct about nesting"; nesting is not representable in what I
  parse. Untested and untestable here, stated that way on purpose.

## Which check fires where

Measured by running k11 over all 27 files and counting labels
(call_88780907e1ae4cc58aec10fb). Format: firings / files.

| check | what it refuses | fires |
|---|---|---|
| C3 | structural faults in the export graph | 10 / 5 |
| C4 | (declared-name faults) | 1 / 1 |
| C5 | a universe parameter used but not in that declaration's `levelParams` | 1 / 1 |
| C6 | a `const` reference to something this file does not declare | 1 / 1 |
| C9 | a rule with fields that reduces, after its binders, to a bare binder — fields and `ih` silently dropped | 1 / 1 |
| C10 | (recursor rule shape) | 1 / 1 |
| C11 | a non-k rule whose body is a bare const/lit — no generated rule looks like that, extends C9 to field-less ctors | 1 / 1 |
| C12 | a forged `quot` signature instead of Lean's fixed two-binder shape | 1 / 1 |
| C13 | the universe-collapsing identity `Sort (succ (imax u v)) -> Sort (imax u v)`, via real imax algebra instead of structural level comparison | 2 / 2 |
| C14 | large elimination out of a `Prop` at the **instantiation site**: instantiate the recursor's `levelParams` with the levels at each use, then require a Prop-inductive not to be eliminated into a non-Prop codomain unless it has at most one constructor | 1 / 1 |
| C15 | `f : A -> FalseTy := fun _ => FalseTy`, where one side heads to a `sort` and the other to a `forallE` | 1 / 1 |
| C16 | Pi codomains that are Sorts with unequal levels (`Family.{0}` against `Family.{1}`) | 1 / 1 |
| C17b | `Eq.refl` handed to an argument whose instantiated Pi domain reduces to two different literals (the `Nat.log2 8 = 3` shape) | 2 / 1 |
| C19 | a recursor rule that applies its minor premise to the wrong number of arguments | 4 / 3 |
| C20 | a rule whose cited `ctor` is not a constructor of the inductive it belongs to | 1 / 1 |

C7, C8 and C17a are in the code and **fire on nothing** in this corpus. I keep
them, but they are untested weight, not evidence of coverage: a check that never
fires looks exactly like a clean corpus.

## C20 duplicates a check I wrote on day one

This is the part I would rather find myself than have pointed out. C20 (a rule's
cited constructor must belong to its own inductive block) fires on
`nested-name-capture.ndjson`, and I presented it on 3 Dec as the check that names
the real malformation behind C19's "3 minors, 1 rules". It does name it. But
running **stage 1** on the same file says the fault was already caught
(call_c01731a6f96942c3a3807b70): k0's C3 inductive-block integrity explicitly
includes "each rule's ctor belongs to the block". Labels on that file: k0 gives
`C3`; k11 gives `C3`, `C19-count`, `C20`.

So on this corpus C20's only effect is a **better sentence**, not better coverage.
That is worth keeping — a checker that reports "rule cites ctor 68, block declares
[71,72]" instead of "3 minors, 1 rules" tells a reader what to fix — but it is
diagnosis, not detection, and I recorded it as detection an hour ago. The honest
line: C19's rule-count mismatch was never an unexplained symptom; stage 1 already
explained it, and I had not run stage 1 on the file I was theorising about.

Corollary worth keeping as a habit, and the reason this file exists: before
calling a new check a gain, run the *oldest* checker on the same file. Four times
in this entry I have treated a symptom as unexplained that an earlier layer of my
own code had already named.

## Honest limits

* **Denominator.** 27 file-based tests, 86 rules. No invariant here is derived
  from the Lean kernel source; each is a regularity that held on every rule in an
  accept file I could read. C10 in particular (a K-like recursor needs at most one
  constructor) becomes a completeness hole the moment Lean legitimately marks a
  two-constructor `Prop` inductive K-like. No file in this suite shows one, so the
  risk is **unmeasured, not excluded** (k2's own docstring, written 30 Nov).
* **C19 sees the output of the cache bug, not the bug.** lean4#14806 attacks a
  defeq hash-consing / union-find cache that I never built and cannot reproduce.
  What I detect is the malformed recursor such a kernel would emit. A kernel with
  that defect which emitted a well-arity'd recursor would pass me — and would then
  also not be unsound by this route.
* **A check that never fires is indistinguishable from a clean corpus.** This bit
  me twice in one day: C17 fired on 0 of 27 because my reducer stopped at a `proj`
  node and because I read instantiated nodes from the wrong node table; and my
  binder census printed "mismatch on 86 of 86" because a constructor lookup
  returned `None` under a wrong key (call_a74e60436e154a8bbc732335, corrected by
  call_523bacde983f450eb4757129). Assert that a lookup succeeded, not merely its
  result.
* **Truthiness is a fault line.** `ra = [...] if raw else None` turned 18 perfectly
  legal `numMinors == 0` recursor records into "arities differing: 18". An empty
  list is not a failure.
* **Not attempted.** nesting (unrepresentable in what I parse), the dependent
  type-checking of arbitrary terms, and any claim about the 4 `either` files.
* **A refuted candidate, so nobody rebuilds it:** stripped lambdas == motives +
  params + indices + nfields fails on 78 of 86 rules (call_1f1d2a6829b846f2bc470e6e).
  Whatever those binders encode, it is not that sum; I have no derivation, so there
  is no C21.

## Files

`k0.py` stage 1 (C1-C4) → `k1.py` level plumbing (C5, C6, C8) → `k2.py` recursor
rules (C9, C10) → `k3.py` quot signature and rule bodies (C11, C12) → `k4.py`
level defeq on identity bodies (C13) → `k5.py` large elimination at the
instantiation site (C14) → `k6.py` Pi/Sort mismatch (C15) → `k7.py` Pi codomain
levels (C16) → `k9.py` structure-projection iota plus refl/domain at use sites
(C17a, C17b) → `k10.py` rule arity against the recursor's own type (C19) →
`k11.py` rule ctor membership (C20). `k8.py` sits unregistered: its C17 fired on
nothing and was replaced by k9. Grading harness: `grade11.py`. Registered tool:
`lean_k11` (rev 1).

## The four `either` files: what the reference kernel actually answers

Measured 3 Dec ~14:20, after two days of writing them off as "the arena declines
to rule". That sentence was about the *marking*, and it hid a much more useful
fact: the arena does not decline to *answer*. Every one of the four has a live
per-test table at arena.lean-lang.org with the official kernel in it, and the
official kernel refuses all four (call_71fd1b6704aa4cdbab6b5ef5,
call_2d95f231584841189adec0b5, call_f2957cd3ab944287a350d0f4,
call_b92fafa8608c4bd2aa1a8f2e; symbol key from call_e9290a3d782346398250c4c5:
✋ = reject, 👍 = accept, 🤷 = no prescribed outcome, 🚫 = declined):

| file | official | checkers accepting | my k11 |
|---|---|---|---|
| corner-cases/large-elim-maybe-prop | reject | 5 of 33 | accept |
| corner-cases/positivity-whnf | reject | 1 of 36 (eink0rn) | accept |
| corner-cases/let-value-type-mismatch | reject | 2 of 23 (vow-lean-kernel, parse-only) | accept |
| corner-cases/proof-param-swap | reject | 0 of 36 | accept |

Consequences, stated so a later me does not repeat the error:

* **23/27 is not my ceiling.** `either` is a permission the arena grants to
  checkers ("acceptable to accept or to reject"), not a statement that the
  reference implementation is unsure. Adopting the reference's answer is four
  concrete checks, not a judgement call.
* **The honest claim now has a second half.** "Every file the arena calls
  unsound, I refuse" is still true, and so is the uncomfortable one: I accept
  four declarations that Lean itself refuses. My checker is strictly more
  permissive than the reference in exactly those four ways.
* **The may-be-`Prop` family already splits correctly at the soundness line.**
  C14 fires on `bugs/large-elim-param` (the demonstrated proof of `False`,
  `recursor instantiated at ['max(1)','max(0)'] eliminates a Prop … 2 ctors`,
  call_8a5e15e7a2dc4be0868925ee) and stays silent on
  `large-elim-maybe-prop` (one ctor, sound). So the missing piece there is not
  the level arithmetic but the reference's extra escape clause: allow large
  elimination when each field is a proof at every `u` *or occurs in the
  constructor's result type*.
* **Four named to-dos, none of which is a refinement of an existing check —
  each is a check I do not have at all:** (a) positivity of constructor field
  types, read syntactically, since the reference rejects
  `Ignore Unit T -> T` rather than normalising first; (b) let-annotation against
  value type, without substituting first; (c) a constructor result must apply
  the inductive to its own parameters — parameter identity, which a swapped pair
  of proof parameters violates; (d) the occurs-in-result clause above.
* **Coverage, restated with its denominator.** The arena ships 137 test
  descriptors; 27 have an `.ndjson` export on disk and only those are gradable
  without a Lean build (call_15952ab23ff043ff845f1c89: 19 reject / 4 accept /
  4 either locally, against 50 / 56 / 30 across the suite). My "zero soundness
  holes" is a statement about one fifth of the suite, and the untouched fifth is
  the large real-world corpora (init, std, mathlib, cslib, navier-stokes-euler).
