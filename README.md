# Contingency-table sampling via a joint count

**Primary author** [Luka Spinoti](https://github.com/LSpinoti), assisted by OpenAI Codex.

[Submission.lean](Submission.lean) proves the following theorem for the
[Big O Speedrun problem](https://bigospeedrun.com/other/contingency-tables).

```lean
theorem Race.bound : BigOSpeedrun.ContingencyTables.Bound 17 ((10000 : ℚ) / 1)
```

For finite row and column sets of sizes $r$ and $s$, let $d=10+(r+1)(s+1)$.
For every pair of natural margins with equal totals and every real observable
$H$ on the feasible ideal chain, we prove

$$
\operatorname{Var}(H)\le 10{,}000\,d^{17}\,\mathcal E(H).
$$

The chain uses the same cutoff $U=5d^3$, padding $L=3d$ and dyadic proposal
as the [verifier statement](https://github.com/bigospeedrun/verifier/blob/e3e3cb33b66895d6e1ebaff8687a64020d115cc0/challenges/other-contingency-tables/Statement.lean).
The result concerns its inverse spectral gap. The exponent remains 17.
No improvement in the running time of a full sampler is claimed.

## Where the factor of two goes

[Max Petersen's proof](https://github.com/mvp593/math/tree/eb66b445949673b6b6aa45a71adef6bac916e491)
gives $20{,}400d^{17}$. It uses a uniform acceptance guarantee of $1/2$ and
a dimension bound for the repair estimate. Each is valid. The key observation
is that the two estimates can use the same partition of the cells.

Write $k$ for the number of small cells, where the row or column margin
is below $U$. In the reference branch let $e$ be the number of positions
in the large rectangle after removing the reference row and column.
Set $m=k+11$. Disjointness gives $k+e\le rs$, hence $m+e\le d$.

1. **Acceptance.** The [upstream rejection count](Submission/Math115/ReferenceEdgeAcceptance.lean)
   bounds the rejected fraction by $2e/(L+e)\le e/d$ whenever $L\ge 2d$.
   Thus at least $m/d$ of the completions survive. The Lean proof uses
   integer counts so that a zero donor count causes no special case.
2. **Repair.** Let $T=U(U+1)(2+\max(k-1,0)(U+1)^2/2)/2$.
   The [existing variance estimate](Submission/Math115/PhysicalRepairRefinement.lean)
   uses $C=T+(k\sqrt{T}+1)^2$. From $(k-\sqrt{T})^2\ge0$ we obtain
   $C\le(k^2+2)T+1+k^2$. Keeping $k-1$ until the last polynomial comparison
   gives $C\le m^3U^4/4$ for $m\ge11$, $k\le m$, $U\ge m^3$.
3. **Combination.** The actual proposal probability $q$ satisfies
   $q\ge1/(64d^2)$. The edge flow bound and the variance estimate use the
   same weighted graph. After normalization the coefficient is at most

$$
\frac{C}{(m/d)q}
\le 16m^2 d^3 U^4
\le 16d^5(5d^3)^4
=10{,}000d^{17}.
$$

When $m$ is close to $d$, acceptance is high. When $m$ is small, the cubic
repair estimate more than offsets the possible loss in acceptance.
If there is no large row or no large column, the unit chain has full
acceptance and the same bound follows with $m=d$.

## How to review the Lean proof

| File | Main step |
|---|---|
| [Counting](Submission/Joint/Counting.lean) | Disjointness and acceptance by integer counting |
| [Flow](Submission/Joint/Flow.lean) | Energy comparison for a variable accepted fraction |
| [Reference](Submission/Joint/Reference.lean) | Apply the comparison to the actual reference translations |
| [Quarter](Submission/Joint/Quarter.lean) | Repair inequality, sharpness of the scalar estimate and cancellation |
| [Bound](Submission/Joint/Bound.lean) | Both chain branches, normalization and specialization to the board |
| [QuarterOnly](Submission/Joint/QuarterOnly.lean) | Separate proof of $20{,}000d^{17}$ using the original half-acceptance estimate |

The lemma `quarter_optimal` proves that $1/4$ is the least possible uniform
coefficient in the **scalar** repair inequality above. For $k=m$ its ratio
is at least $(1-1/m)/4$. This does not prove that the spectral-gap bound
is optimal.

## Local verification

On December 15, 2026, Lean 4.34.1 built the full proof. The kernel replayed
all six new modules. The only axioms reported for `Race.bound`,
`quarter_only` and `quarter_optimal` were `propext`, `Classical.choice`
and `Quot.sound`. The statement file matches the pinned verifier source
byte for byte. Its SHA-256 is
`c32cad0f8eec4be922b9d3ad0e96d1c319797226d9e57052369c918e3b78ecb8`.

## Reproduce

From this directory with Lean 4.34.1 and the pinned Mathlib revision, run

```sh
lake exe cache get
LEAN_NUM_THREADS=3 lake build Submission
lake env lean Submission.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v Submission.Joint
```

The third command prints the axioms used by `Race.bound`. The last replays
the six new modules in the Lean kernel. The score string is `10000*d^17`.
Local checks are separate from an official Big O Speedrun verifier run.

## Credits

The development builds on OpenAI result 115, EcoDataLab's ideal-chain
formalization and Max Petersen's Lean submission. The `Math115` and `OAI`
source trees are unchanged from [Petersen's revision](https://github.com/mvp593/math/tree/eb66b445949673b6b6aa45a71adef6bac916e491/Submission).
The statement is copied from the verifier revision linked above.
Luka Spinoti is the primary author of this submission. OpenAI Codex
assisted with the mathematics, Lean formalization and local verification. See
[NOTICE](NOTICE) and [LICENSE](LICENSE).
