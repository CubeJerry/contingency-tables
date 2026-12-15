/- Adapted from EcoDataLab's Math115/ReducedSmallChain.lean and
Math115/ReferenceEdgeAcceptance.lean, via Max Petersen's submission.
Apache-2.0, see LICENSE and NOTICE. Modified to retain the count of
small cells through the acceptance and energy estimates. -/
import Submission.Joint.Counting
import Submission.Joint.Flow
import Submission.Math115.ReducedSmallChain

namespace Math115.Joint

open OAI.ContingencyTables OAI.CommonBasesFPRAS
open PhysicalCompletionFibres FirstPaperProfiles FirstPaperPhysicalMarginal
open PaddedCompletions CompletionCounts SmallContextCoordinates SmallContextFibres
open SmallContextEnumeration RowMajorEnumeration
open SmallGraphProfiles FiniteExposureVariance CompletionTranslation
open ReducedSmallChain ReferenceEdgeAcceptance
open scoped BigOperators Classical

universe u
variable {I J : Type u} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

/-- The reference translations lose at most a fraction e/d, where the e
donor positions belong to the large rectangle. Since m+e ≤ d, at least
m/d of the completions survive. This also works with no donor positions. -/
theorem reference_acceptance (r : I → ℕ) (c : J → ℕ) (U L : ℕ)
    (i₀ : LargeRows r U) (j₀ : LargeColumns c U)
    (hL : 2 * dimensionAllowance (I := I) (J := J) ≤ L)
    (x y : States r c U L)
    (hxy : physicalAdjacent r c U L (capacity r c U L) (capacity_small r c U L) x y) :
    let m := Fintype.card (Cells (firstPaperSmall r c U)) + 11
    let d := dimensionAllowance (I := I) (J := J)
    let R := referenceRows r c U L (capacity r c U L) i₀
    let P := referenceColumns r c U L (capacity r c U L) j₀
    (m : ℝ) / d * (blockCount R P x : ℝ) ≤ acceptedCount R P x y := by
  let B := capacity r c U L
  let R := referenceRows r c U L B i₀
  let P := referenceColumns r c U L B j₀
  let D := between (R x) (R y) (P x) (P y)
  let d := dimensionAllowance (I := I) (J := J)
  have hcap := physical_paper_capacity (firstPaperSmall r c U) r c d L U dimension_le_allowance
  have hD := physical_reference_adjustment_bounds r c U L B (capacity_small r c U L)
    i₀ j₀ hcap x y hxy
  have hc := rejected_count_le_two (R x) (P x) D hD L
    (fun p _ => reference_row_padding r c U L B i₀ j₀ x p.1)
    (fun p _ => reference_column_padding r c U L B i₀ j₀ x p.2)
  exact acceptance_from_counts _ _ _ _ _ _ _ (by unfold dimensionAllowance; omega)
    (joint_dimension r c U i₀ j₀) hL hc (rejected_add_accepted (R x) (P x) D)

/-- Energy comparison for the original physical graph and dyadic proposal. -/
theorem reference_energy (r : I → ℕ) (c : J → ℕ) (U L : ℕ)
    [Nonempty (States r c U L)] (i₀ : LargeRows r U) (j₀ : LargeColumns c U)
    (hL : 2 * dimensionAllowance (I := I) (J := J) ≤ L)
    (H : States r c U L → ℝ) :
    let d := dimensionAllowance (I := I) (J := J)
    let m := Fintype.card (Cells (firstPaperSmall r c U)) + 11
    ((m : ℝ) / d * smallProposal d) / (∑ z, weight r c U L z) * graphEnergy r c U L H ≤
      (chain r c U L i₀ j₀).energy H := by
  dsimp only
  let d := dimensionAllowance (I := I) (J := J)
  let m := Fintype.card (Cells (firstPaperSmall r c U)) + 11
  let B := capacity r c U L
  let R := referenceRows r c U L B i₀
  let P := referenceColumns r c U L B j₀
  have hcap := physical_paper_capacity (firstPaperSmall r c U) r c d L U dimension_le_allowance
  have hw (z : States r c U L) : weight r c U L z = (blockCount R P z : ℝ) :=
    physical_weight_reference_block r c U L B i₀ j₀ z (hcap z)
  have hh := completion_energy R P
    (fun z => reference_totals r c U L B i₀ j₀ z (hcap z))
    (physicalAdjacent r c U L B (capacity_small r c U L))
    (physicalAdjacent_symmetric r c U L B (capacity_small r c U L))
    (smallProposal d) (smallProposal_bounds d (by dsimp [d, dimensionAllowance]; omega)).1.le
    (5 * d^2 + 1)
    (physicalAdjacent_degree_allowance r c U L B (capacity_small r c U L))
    (smallProposal_degree d (by dsimp [d, dimensionAllowance]; omega))
    ((m : ℝ) / d) (by positivity) (reference_acceptance r c U L i₀ j₀ hL) H
  have hE := fullEnergy_physical_eq r c U L B (capacity_small r c U L) H
  change graphEnergy r c U L H = (∑ x, ∑ y,
    if physicalAdjacent r c U L B (capacity_small r c U L) x y then
      min (weight r c U L x) (weight r c U L y) * (H x - H y)^2 else 0) / 2 at hE
  rw [hE]
  simp_rw [hw]
  exact hh

end Math115.Joint
