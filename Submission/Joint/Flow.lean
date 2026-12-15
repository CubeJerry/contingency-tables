/- Adapted from OpenAI's CompletionEnergyComparison.lean (openai/math,
fd4aeeb2), via EcoDataLab and Max Petersen. Apache-2.0, see LICENSE and NOTICE.
Modified to pass an arbitrary acceptance fraction through the energy sum. -/
import Submission.OAI.Combinatorics.ContingencyTables.Transport.CompletionChainFlow

namespace Math115.Joint

open OAI.ContingencyTables OAI.CommonBasesFPRAS
open CompletionTranslation
open scoped BigOperators Classical

variable {X I J : Type*} [Fintype X] [Nonempty X] [Fintype I] [Fintype J]

/-- Compare the actual completion energy with the minimum-weight graph.
The proposal remains β. Only the lower bound on accepted edge flow uses a. -/
theorem completion_energy
    (R : X → Option I → ℕ) (P : X → Option J → ℕ)
    (htotal : ∀ x, (∑ i, R x i) = ∑ j, P x j)
    (Adj : X → X → Prop) (hsym : ∀ x y, Adj x y ↔ Adj y x)
    (β : ℝ) (hβ : 0 ≤ β) (D : ℕ)
    (hdegree : ∀ x, (Finset.univ.filter (Adj x)).card ≤ D)
    (hproposal : (D : ℝ) * β ≤ 1/2)
    (a : ℝ) (ha : 0 ≤ a)
    (haccept : ∀ x y, Adj x y → a * (blockCount R P x : ℝ) ≤ acceptedCount R P x y)
    (H : X → ℝ) :
    (a * β) / MetropolisChain.normalizer (fun z => (blockCount R P z : ℝ)) *
      ((∑ x, ∑ y, if Adj x y then min (blockCount R P x : ℝ) (blockCount R P y : ℝ) *
        (H x - H y)^2 else 0) / 2) ≤
      (completionChain R P htotal Adj hsym β hβ D hdegree hproposal).energy H := by
  let Z := MetropolisChain.normalizer (fun z => (blockCount R P z : ℝ))
  have hZ : 0 < Z := MetropolisChain.normalizer_pos _
    (fun z => by exact_mod_cast blockCount_pos R P htotal z)
  have edge (x y : X) :
      (a * β) * (if Adj x y then min (blockCount R P x : ℝ) (blockCount R P y : ℝ) *
        (H x - H y)^2 else 0) ≤
      if Adj x y then β * (acceptedCount R P x y : ℝ) * (H x - H y)^2 else 0 := by
    by_cases hxy : Adj x y
    · rw [ite_eq_left hxy, ite_eq_left hxy]
      have hm := (mul_le_mul_of_nonneg_left
        (min_le_left (blockCount R P x : ℝ) (blockCount R P y : ℝ)) ha).trans (haccept x y hxy)
      convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hβ)
        (sq_nonneg (H x - H y)) using 1
      ring
    · simp only [ite_eq_right hxy, mul_zero, le_refl]
  have hs := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset X)) =>
    Finset.sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset X)) => edge x y))
  simp_rw [← Finset.mul_sum] at hs
  rw [completionChain_energy]
  convert div_le_div_of_nonneg_right hs (show 0 ≤ 2 * Z by positivity) using 1
  all_goals dsimp only [Z]; ring

end Math115.Joint
