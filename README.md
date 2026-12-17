# Contingency-table sampling: `1,288 * d^17` via log-concave path Poincaré and order-dual averaging

**Primary author:** [Jerry Jiaheng Chen](https://github.com/CubeJerry), assisted by Antigravity (Google DeepMind).

[Submission.lean](Submission.lean) proves the following theorem for the
[Big O Speedrun contingency-tables problem](https://bigospeedrun.com/other/contingency-tables):

```lean
theorem Race.bound : BigOSpeedrun.ContingencyTables.Bound 17 ((1288 : ℚ) / 1)
```

For finite linearly ordered row and column sets of sizes `r` and `s`, let
`d = 10 + (r + 1)(s + 1)`. For every pair of natural margins with equal totals
and every real observable `H` on EcoDataLab's feasible ideal chain, we prove

$$
\operatorname{Var}(H) \le 1{,}288 \, d^{17} \, \mathcal{E}(H),
$$

a **7.76× reduction** below the previous Lean-verified record of `10,000 * d^17`
([Luka Spinoti, verifier #381](https://github.com/bigospeedrun/verifier/issues/381)).

The chain uses the exact same cutoff `U = 5d^3`, padding `L = 3d`, and dyadic
proposal as the pinned
[verifier statement](https://github.com/bigospeedrun/verifier/blob/e3e3cb33b66895d6e1ebaff8687a64020d115cc0/challenges/other-contingency-tables/Statement.lean).
The result improves the inverse spectral gap constant; the exponent remains 17
and no improvement in the running time of a full sampler is claimed.

## Where the 7.76× improvement comes from

Combining two structural improvements over the `Math115` / `Joint` pipeline cuts
the leading constant from `10,000` to `1,288`:

1. **Log-concave 1D path Poincaré inequality (~3.88× cut):**
   In `Submission/OAI/.../IntegerWeightedTransport.lean`, `child_logConcave`
   already proves that every 1D child-mass marginal along the row-major exposure
   tree is **log-concave**: $z_k z_{k+2} \le z_{k+1}^2$. Earlier bounds
   discarded log-concavity and used only unimodality (`min(z_a, z_b) ≤ z_k`),
   which loses a worst-case factor of $U(U+1)/2 \approx 0.5\,U^2$.
   In [LogConcavePathVariance.lean](Submission/Breakthrough/LogConcavePathVariance.lean),
   we propagate `child_logConcave` to the hard limit, expand
   $Z \operatorname{Var}_z(H) \le \sum_{j<U} (\sum_{a \le j < b} z_a z_b (b-a)) (H_j - H_{j+1})^2$,
   reduce arbitrary log-concave weights to pure geometric sequences $q^k$ ($q \ge 1$)
   via a weighted Chebyshev domination inequality, apply second-order Abel
   summation (`pow_abel_expansion`), and bound every 1-breakpoint hinge with an
   exact polynomial SOS certificate (`(33 L - 26 p)^2 ≥ 0`). This sharpens the
   1D path constant from $0.5\,(U+1)^2$ down to

   $$
   \frac{161}{1250}(U+1)^2 + \frac{3}{4}(U+1) \qquad \left(\frac{161}{1250} = 0.1288\right).
   $$

2. **Order-dual averaging (exact 2× cut):**
   By `Math115.GlobalDisplayOwnership.edge_owner_unique_upstream`, the owner
   cell `s` of any literal leaf edge `p = (x, y)` is uniquely determined by
   `(x, y)` independently of the linear orders on `I` and `J`. Both
   `variance (wordWeight ...) (wordObservable ...)` and `physicalEnergy` are
   invariant under reversing `(I, J)` to `(OrderDual I, OrderDual J)`.
   Under the reversed orders, `Later s` becomes `Earlier s`, so
   `card (Later s) + card (Later_rev s) = k - 1`. In
   [DualOrderExposure.lean](Submission/Breakthrough/DualOrderExposure.lean),
   averaging the forward and dual exposure-variance inequalities halves the
   per-edge transport multiplier from `2 + (k - 1)(U + 1)^2 / 2` to
   `2 + (k - 1)(U + 1)^2 / 4`.

3. **Combined quarter & joint-count envelope:**
   In [TightBound.lean](Submission/Breakthrough/TightBound.lean), substituting
   both improvements into Max Petersen's square-root repair inequality
   (`Math115.RepairVarianceRefinement.variance_repaired_energy_sqrt`) and Luka
   Spinoti's joint cell/donor count (`Math115.Joint.Reference`) yields

   $$
   C(k, U) \le \frac{161}{5000}\, m^3 U^4 \qquad (m \ge 11,\; k \le m,\; U \ge m^3),
   $$

   and hence
   $$
   \frac{C(k, U)}{(m/d)\,q} \le 64 \cdot 5^4 \cdot \frac{161}{5000}\, d^{17} = 1{,}288\, d^{17}.
   $$

## New Lean modules

| File | Main step |
|---|---|
| [LogConcavePathVariance.lean](Submission/Breakthrough/LogConcavePathVariance.lean) | Propagates `child_logConcave` to the hard limit and proves the `161/1250 * (U+1)^2 + 3/4 * (U+1)` 1D log-concave path Poincaré inequality |
| [DualOrderExposure.lean](Submission/Breakthrough/DualOrderExposure.lean) | Order-independence of variance and global display ownership, plus `(I, J)` vs `(OrderDual I, OrderDual J)` averaging for an exact 2× reduction |
| [TightBound.lean](Submission/Breakthrough/TightBound.lean) | Polynomial repair envelope `161/5000 * m^3 * U^4`, reference and unit chain branches, and `feasible_bound_1288` |
| [Submission.lean](Submission.lean) | Exports `Race.bound : BigOSpeedrun.ContingencyTables.Bound 17 (1288 / 1)` |

## Local verification

Verified locally with Lean 4.34.1 and the pinned Mathlib commit (`d13f23b723b8a846827a245b89c10fc7d3f11612`):
- `Submission/ContingencyTablesStatement.lean` matches `bigospeedrun/verifier/challenges/other-contingency-tables/Statement.lean` byte-for-byte (SHA-256 `c32cad0f8eec4be922b9d3ad0e96d1c319797226d9e57052369c918e3b78ecb8`).
- `LEAN_NUM_THREADS=3 lake build Submission` succeeds cleanly with `autoImplicit = false`.
- `lake env lean Submission.lean` reports only the three standard axioms `propext`, `Classical.choice`, and `Quot.sound` for `Race.bound`.
- `LEAN_NUM_THREADS=1 lake env leanchecker -v Submission.Breakthrough.LogConcavePathVariance Submission.Breakthrough.DualOrderExposure Submission.Breakthrough.TightBound Submission` replays all new modules cleanly in the kernel.

## Reproduce

```sh
lake exe cache get
LEAN_NUM_THREADS=3 lake build Submission
lake env lean Submission.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v Submission.Breakthrough.LogConcavePathVariance Submission.Breakthrough.DualOrderExposure Submission.Breakthrough.TightBound Submission
```

## Credits

This submission builds directly on:
- **Luka Spinoti** (`@LSpinoti`), `Submission/Joint` (joint small-cell/donor count, `10,000 * d^17`),
- **Max Petersen** (`@mvp593`), `Submission/Math115` (repair square-root refinement & localized ownership, `20,400 * d^17`),
- **EcoDataLab**, ideal-chain formalization (`80,000 * d^17`),
- **OpenAI** (`openai/math`), result #115 (`Submission/OAI`).

All upstream trees (`Submission/OAI`, `Submission/Math115`, `Submission/Joint`, and `Submission/ContingencyTablesStatement.lean`) are preserved verbatim. Jerry Jiaheng Chen (`@CubeJerry`) is the primary author of the December 17, 2026 `Submission/Breakthrough` improvements, with assistance from Antigravity (Google DeepMind). See [NOTICE](NOTICE) and [LICENSE](LICENSE).
