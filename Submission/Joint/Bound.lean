/- Based on the physical-chain estimates of EcoDataLab and Max Petersen,
building on OpenAI result 115. See NOTICE for the source revisions.
The new step is to use the same m for repair and acceptance. -/
import Submission.Joint.Quarter
import Submission.Joint.Reference
import Submission.Math115.IdealOracleScales

namespace Math115.Joint

open OAI.ContingencyTables OAI.CommonBasesFPRAS
open CompletionCounts SmallContextCoordinates SmallGraphProfiles RowMajorEnumeration
open ReducedSmallChain ReducedAllSmallChain PhysicalRepairRefinement FiniteExposureVariance
open IdealOracleScales
open scoped BigOperators Classical

universe u
variable {I J : Type u} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

/-- The reference branch. We use the exact state variance estimate before
normalizing by the weight sum. Both estimates concern the same graph. -/
theorem reference_bound (r : I → ℕ) (c : J → ℕ) (U L : ℕ)
    [Nonempty (States r c U L)] (i₀ : LargeRows r U) (j₀ : LargeColumns c U)
    (hU : U = 5 * dimensionAllowance (I := I) (J := J)^3)
    (hL : 2 * dimensionAllowance (I := I) (J := J) ≤ L)
    (H : States r c U L → ℝ) :
    (chain r c U L i₀ j₀).variance H ≤
      10000 * (dimensionAllowance (I := I) (J := J) : ℝ)^17 *
        (chain r c U L i₀ j₀).energy H := by
  let d := dimensionAllowance (I := I) (J := J)
  let k := Fintype.card (Cells (firstPaperSmall r c U))
  let m := k + 11
  have hmd : m ≤ d := (Nat.le_add_right _ _).trans (joint_dimension r c U i₀ j₀)
  have hm : 11 ≤ m := Nat.le_add_left _ _
  have hd : 1 ≤ d := by omega
  have hU2 : 2 ≤ U := by rw [hU]; exact threshold_at_least_two d hd
  let C := refinedConstant k U
  let a := (m : ℝ) / d * smallProposal d
  let Z := ∑ z, weight r c U L z
  let E := graphEnergy r c U L H
  let K := chain r c U L i₀ j₀
  have ha : 0 < a := mul_pos (div_pos (by exact_mod_cast (show 0 < m by omega))
    (by exact_mod_cast (show 0 < d by omega))) (smallProposal_bounds d hd).1
  have hZ : 0 < Z := Finset.sum_pos (fun z _ => weight_positive r c U L z) Finset.univ_nonempty
  have hC : 0 ≤ C := refinedConstant_nonnegative k U
  have hv : variance (weight r c U L) H ≤ C * E := state_variance_refined r c U L hU2 H
  have he : a / Z * E ≤ K.energy H := reference_energy r c U L i₀ j₀ hL H
  have hb : C / a ≤ 10000 * (d : ℝ)^17 := budget k m d U hm (Nat.le_add_right _ _) hmd hU
  rw [chain_variance_eq K (weight r c U L) H (chain_pi r c U L i₀ j₀)]
  calc
    _ ≤ C * E / Z := div_le_div_of_nonneg_right hv hZ.le
    _ = C / a * (a / Z * E) := by field_simp
    _ ≤ C / a * K.energy H := mul_le_mul_of_nonneg_left he (div_nonneg hC ha.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (K.energy_nonneg H)

/-- If a reference row or column is missing, the unit chain already
has full acceptance. Otherwise the joint count controls the loss. -/
theorem selected_bound (r : I → ℕ) (c : J → ℕ) (U L : ℕ)
    [Nonempty (States r c U L)]
    (hU : U = 5 * dimensionAllowance (I := I) (J := J)^3)
    (hL : 2 * dimensionAllowance (I := I) (J := J) ≤ L)
    (H : States r c U L → ℝ) :
    (ReducedAllSmallChain.selectedChain r c U L).variance H ≤
      10000 * (dimensionAllowance (I := I) (J := J) : ℝ)^17 *
        (ReducedAllSmallChain.selectedChain r c U L).energy H := by
  unfold ReducedAllSmallChain.selectedChain
  split_ifs with h
  · exact reference_bound r c U L (Classical.choice h.1) (Classical.choice h.2) hU hL H
  · let d := dimensionAllowance (I := I) (J := J)
    have hd : 11 ≤ d := IdealOracleScales.dimension_at_least_eleven
    have hU2 : 2 ≤ U := by rw [hU]; exact threshold_at_least_two d (by omega)
    have hk := (small_card_le_dimension (firstPaperSmall r c U)).trans dimension_le_allowance
    have hu := unitChain_poincare_exact_refined r c U L (missing_reference_empty r c U h) hU2 H
    exact hu.trans (mul_le_mul_of_nonneg_right (unit_budget _ d U hd hk hU)
      ((unitChain r c U L).energy_nonneg H))

/-- Specialization to the exact cutoff, padding and chain of the board. -/
theorem feasible_bound (r : I → ℕ) (c : J → ℕ)
    (htotal : ∑ i, r i = ∑ j, c j) (H : IdealStates r c → ℝ) :
    (feasibleChain r c htotal).variance H ≤
      10000 * (dimensionAllowance (I := I) (J := J) : ℝ)^17 *
        (feasibleChain r c htotal).energy H := by
  let d := dimensionAllowance (I := I) (J := J)
  let _ := PhysicalStateNonempty.states_nonempty r c (idealU d) (idealL d) htotal
  exact selected_bound r c (idealU d) (idealL d) rfl (by unfold idealL; omega) H

end Math115.Joint
