/- Copyright (c) 2026 Jerry Jiaheng Chen (@CubeJerry). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Breakthrough.DualOrderExposure
import Submission.Joint.Reference
import Submission.Math115.PhysicalRepairRefinement
import Submission.Math115.IdealOracleScales

/-!
# Final `1288 * d^17` spectral-gap bound for EcoDataLab's feasible ideal chain

Combines:
1. `Breakthrough.LogConcavePathVariance` (`~3.88x` cut from retaining log-concavity)
2. `Breakthrough.DualOrderExposure` (exact `2x` cut from order-dual averaging)
3. `Math115.Joint` (joint cell/donor acceptance count from Luka Spinoti)
4. `Math115.RepairVarianceRefinement` (sqrt repair bound from Max Petersen)

to prove `BigOSpeedrun.ContingencyTables.Bound 17 (1288 / 1)` — a `7.76x` reduction
below the previous `10000 * d^17` record.
-/

namespace Breakthrough.TightBound

open OAI.ContingencyTables OAI.CommonBasesFPRAS
open SmallContextCoordinates SmallContextFibres PhysicalCompletionFibres FirstPaperProfiles
open FirstPaperPhysicalMarginal PaddedCompletions CompletionCounts
open SmallContextEnumeration RowMajorEnumeration FiniteExposureVariance IntegerWeightedTransport
open SmallGraphProfiles Math115.PhysicalFullVariance Math115.PhysicalRepairRefinement
open Math115.ReducedSmallChain Math115.ReducedAllSmallChain Math115.IdealOracleScales
open Math115.Joint
open Breakthrough.DualOrderExposure
open scoped BigOperators Classical

universe u

noncomputable def tightConstant (p U : ℕ) : ℝ :=
  dualTransversalConstant p U +
    (Real.sqrt ((p : ℝ)^2 * dualTransversalConstant p U) + 1)^2

lemma tightConstant_nonneg (p U : ℕ) : 0 ≤ tightConstant p U :=
  Math115.RepairVarianceRefinement.repair_sqrt_coefficient_nonnegative _ _
    (dualTransversalConstant_nonneg p U)

set_option maxHeartbeats 1000000 in
private lemma tight_polynomial (m U : ℝ) (hm : 11 ≤ m) (hU : m^3 ≤ U) :
    (m^2 + 2) * (((161 : ℝ) / 1250 * (U + 1)^2 + 3 / 4 * (U + 1)) *
      (2 + (m - 1) * (U + 1)^2 / 4)) + 1 + m^2 ≤ (161 : ℝ) / 5000 * m^3 * U^4 := by
  obtain ⟨a, ha, rfl⟩ := exists_nonneg_add_of_le hm
  obtain ⟨b, hb, rfl⟩ := exists_nonneg_add_of_le hU
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem tight_quarter (k m U : ℕ) (hm : 11 ≤ m) (hk : k ≤ m) (hU : m^3 ≤ U) :
    tightConstant k U ≤ (161 : ℝ) / 5000 * (m : ℝ)^3 * (U : ℝ)^4 := by
  have hmR : (11 : ℝ) ≤ m := by exact_mod_cast hm
  have hkR : (k : ℝ) ≤ m := by exact_mod_cast hk
  have hpred : ((k - 1 : ℕ) : ℝ) ≤ (m : ℝ) - 1 := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ m by omega)]
    exact_mod_cast Nat.sub_le_sub_right hk 1
  have ht := dualTransversalConstant_nonneg k U
  calc
    tightConstant k U ≤ ((k : ℝ)^2 + 2) * dualTransversalConstant k U + 1 + (k : ℝ)^2 := by
      unfold tightConstant
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg k)]
      have hs := Real.sq_sqrt ht
      nlinarith only [sq_nonneg ((k : ℝ) - Real.sqrt (dualTransversalConstant k U)), hs,
        congrArg (fun z : ℝ => (k : ℝ)^2 * z) hs]
    _ ≤ ((m : ℝ)^2 + 2) * (((161 : ℝ) / 1250 * ((U : ℝ) + 1)^2 + 3 / 4 * ((U : ℝ) + 1)) *
        (2 + ((m : ℝ) - 1) * ((U : ℝ) + 1)^2 / 4)) + 1 + (m : ℝ)^2 := by
      unfold dualTransversalConstant logConcavePathConst
      gcongr
    _ ≤ _ := tight_polynomial _ _ hmR (by exact_mod_cast hU)

theorem tight_budget (k m d U : ℕ) (hm : 11 ≤ m) (hk : k ≤ m) (hmd : m ≤ d)
    (hU : U = 5 * d^3) :
    tightConstant k U / ((m : ℝ) / d * smallProposal d) ≤ 1288 * (d : ℝ)^17 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hmdR : (m : ℝ) ≤ d := by exact_mod_cast hmd
  have hu : m^3 ≤ U := (Nat.pow_le_pow_left hmd 3).trans (by omega)
  have hq := smallProposal_bounds d (by omega)
  have hq0 := hq.1
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    tightConstant k U ≤ (161 : ℝ) / 5000 * (m : ℝ)^3 * (U : ℝ)^4 := tight_quarter k m U hm hk hu
    _ = (161 : ℝ) / 5000 * (m : ℝ) * (m : ℝ)^2 * (U : ℝ)^4 := by ring
    _ ≤ (161 : ℝ) / 5000 * (m : ℝ) * (d : ℝ)^2 * (U : ℝ)^4 := by gcongr
    _ = 1288 * (d : ℝ)^17 * ((m : ℝ) / d * (1 / (64 * (d : ℝ)^2))) := by
      rw [hU]; push_cast; field_simp; ring
    _ ≤ _ := by
      have hl := hq.2.1
      gcongr

theorem tight_unit_budget (k d U : ℕ) (hd : 11 ≤ d) (hk : k ≤ d) (hU : U = 5 * d^3) :
    tightConstant k U / smallProposal d ≤ 1288 * (d : ℝ)^17 := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simpa only [div_self hd0, one_mul] using tight_budget k d d U hd hk le_rfl hU

variable {I J : Type u} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

theorem physical_full_variance_tight
    (r : I → ℕ) (c : J → ℕ) (U L : ℕ) (B : I → J → ℕ)
    (hU : 2 ≤ U)
    (hB : ∀ i j, firstPaperSmall r c U i j = true → B i j = U)
    (hlarge : ∀ i j, firstPaperSmall r c U i j = false → 2 ≤ B i j)
    (hcap : ∀ T : ResidualTables (firstPaperSmall r c U) r c
      (fun i => r i + rowLargeCount (firstPaperSmall r c U) i * L)
      (fun j => c j + columnLargeCount (firstPaperSmall r c U) j * L),
      ∀ i j, T.val.val i j ≤ B i j)
    (H : SmallProfile (firstPaperSmall r c U) → ℝ) :
    let small := firstPaperSmall r c U
    let w := wordWeight small B r c L U
    let v := fun z : PositiveDefects small B r c L => hardMarginal small B r c L (naturalProfile z.val)
    let G := wordObservable small U H
    let K := fun z : PositiveDefects small B r c L => H (naturalProfile z.val)
    variance (Sum.elim w v) (Sum.elim G K) ≤
      tightConstant (Fintype.card (Cells small)) U * fullEnergy r c U L B hB H := by
  dsimp only
  let small := firstPaperSmall r c U
  let p := Fintype.card (Cells small)
  let E := fullEnergy r c U L B hB H
  have hvar : variance (wordWeight small B r c L U) (wordObservable small U H) ≤
      dualTransversalConstant p U * E := by
    exact (physical_transversal_variance_breakthrough small B r c L U hU hB hlarge hcap H).trans
      (mul_le_mul_of_nonneg_left (physicalEnergy_le_full r c U L B hB H)
        (dualTransversalConstant_nonneg p U))
  have hrepair := actual_repair_energy_le r c U L B hB hcap H
  have hv := Math115.RepairVarianceRefinement.variance_repaired_energy_sqrt
    (wordWeight small B r c L U)
    (fun z : PositiveDefects small B r c L => hardMarginal small B r c L (naturalProfile z.val))
    (wordObservable small U H) (fun z => H (naturalProfile z.val))
    (repairWord r c U L B hB) (defectLabels small B r c L)
    (fun a => hardMarginal_nonnegative _ _ _ _ _ _) (fun z => le_of_lt z.property.2)
    (repairWord_weight r c U L B hB hcap) (repairWord_type_injective r c U L B hB)
    (dualTransversalConstant p U) E (dualTransversalConstant_nonneg p U)
    (fullEnergy_nonnegative r c U L B hB H) hvar hrepair
  have hcard : (Fintype.card (Cells small × Cells small) : ℝ) = (p : ℝ)^2 := by
    simp only [Fintype.card_prod, Nat.cast_mul, p, pow_two]
  rw [hcard] at hv
  exact hv

theorem physical_variance_tight
    (r : I → ℕ) (c : J → ℕ) (U L : ℕ) (B : I → J → ℕ)
    (hU : 2 ≤ U)
    (hB : ∀ i j, firstPaperSmall r c U i j = true → B i j = U)
    (hlarge : ∀ i j, firstPaperSmall r c U i j = false → 2 ≤ B i j)
    (hcap : ∀ T : ResidualTables (firstPaperSmall r c U) r c
      (fun i => r i + rowLargeCount (firstPaperSmall r c U) i * L)
      (fun j => c j + columnLargeCount (firstPaperSmall r c U) j * L),
      ∀ i j, T.val.val i j ≤ B i j)
    (H : PhysicalStates (firstPaperSmall r c U) B r c L → ℝ) :
    let small := firstPaperSmall r c U
    variance (fun z => hardMarginal small B r c L (physicalProfile small B r c L z)) H ≤
      tightConstant (Fintype.card (Cells small)) U *
        fullEnergy r c U L B hB (physicalExtension small B r c L H) := by
  dsimp only
  let small := firstPaperSmall r c U
  let G := physicalExtension small B r c L H
  have hext : ∀ z : PhysicalStates small B r c L, G (naturalProfile z.val.val) = H z :=
    physicalExtension_at small B r c L H
  have hv := variance_positive_support
    (fun z : Profiles small B => hardMarginal small B r c L (naturalProfile z.val))
    (fun z => G (naturalProfile z.val)) (fun _ => hardMarginal_nonnegative _ _ _ _ _ _)
  have hv' : variance (fun z : PhysicalStates small B r c L =>
      hardMarginal small B r c L (physicalProfile small B r c L z)) H =
      variance (fun z : Profiles small B => hardMarginal small B r c L (naturalProfile z.val))
        (fun z => G (naturalProfile z.val)) := by
    simpa only [physicalProfile, hext] using hv
  rw [hv', ← encoding_variance_eq small B r c L U hB G]
  exact physical_full_variance_tight r c U L B hU hB hlarge hcap G

theorem state_variance_tight (r : I → ℕ) (c : J → ℕ) (U L : ℕ)
    (hU : 2 ≤ U) (H : States r c U L → ℝ) :
    variance (weight r c U L) H ≤
      tightConstant (Fintype.card (Cells (firstPaperSmall r c U))) U * graphEnergy r c U L H := by
  let d := dimensionAllowance (I := I) (J := J)
  let B := capacity r c U L
  have hlarge : ∀ i j, firstPaperSmall r c U i j = false → 2 ≤ B i j := by
    intro i j hij
    simp only [B, capacity, paperCapacity, hij, Bool.false_eq_true, ite_false]
    omega
  have hcap : ∀ T : ResidualTables (firstPaperSmall r c U) r c
      (fun i => r i + rowLargeCount (firstPaperSmall r c U) i * L)
      (fun j => c j + columnLargeCount (firstPaperSmall r c U) j * L),
      ∀ i j, T.val.val i j ≤ B i j :=
    paper_residual_capacity r c d L U dimension_le_allowance
  exact physical_variance_tight r c U L B hU (capacity_small r c U L) hlarge hcap H

theorem reference_bound_1288 (r : I → ℕ) (c : J → ℕ) (U L : ℕ)
    [Nonempty (States r c U L)] (i₀ : LargeRows r U) (j₀ : LargeColumns c U)
    (hU : U = 5 * dimensionAllowance (I := I) (J := J)^3)
    (hL : 2 * dimensionAllowance (I := I) (J := J) ≤ L)
    (H : States r c U L → ℝ) :
    (chain r c U L i₀ j₀).variance H ≤
      1288 * (dimensionAllowance (I := I) (J := J) : ℝ)^17 *
        (chain r c U L i₀ j₀).energy H := by
  let d := dimensionAllowance (I := I) (J := J)
  let k := Fintype.card (Cells (firstPaperSmall r c U))
  let m := k + 11
  have hmd : m ≤ d := (Nat.le_add_right _ _).trans (joint_dimension r c U i₀ j₀)
  have hm : 11 ≤ m := Nat.le_add_left _ _
  have hd : 1 ≤ d := by omega
  have hU2 : 2 ≤ U := by rw [hU]; exact threshold_at_least_two d hd
  let C := tightConstant k U
  let a := (m : ℝ) / d * smallProposal d
  let Z := ∑ z, weight r c U L z
  let E := graphEnergy r c U L H
  let K := chain r c U L i₀ j₀
  have ha : 0 < a := mul_pos (div_pos (by exact_mod_cast (show 0 < m by omega))
    (by exact_mod_cast (show 0 < d by omega))) (smallProposal_bounds d hd).1
  have hZ : 0 < Z := Finset.sum_pos (fun z _ => weight_positive r c U L z) Finset.univ_nonempty
  have hC : 0 ≤ C := tightConstant_nonneg k U
  have hv : variance (weight r c U L) H ≤ C * E := state_variance_tight r c U L hU2 H
  have he : a / Z * E ≤ K.energy H := reference_energy r c U L i₀ j₀ hL H
  have hb : C / a ≤ 1288 * (d : ℝ)^17 := tight_budget k m d U hm (Nat.le_add_right _ _) hmd hU
  rw [chain_variance_eq K (weight r c U L) H (chain_pi r c U L i₀ j₀)]
  calc
    _ ≤ C * E / Z := div_le_div_of_nonneg_right hv hZ.le
    _ = C / a * (a / Z * E) := by field_simp
    _ ≤ C / a * K.energy H := mul_le_mul_of_nonneg_left he (div_nonneg hC ha.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (K.energy_nonneg H)

theorem unit_bound_1288 (r : I → ℕ) (c : J → ℕ) (U L : ℕ)
    [Nonempty (States r c U L)]
    (hempty : ¬ (Nonempty (LargeRows r U) ∧ Nonempty (LargeColumns c U)))
    (hU : U = 5 * dimensionAllowance (I := I) (J := J)^3)
    (H : States r c U L → ℝ) :
    (unitChain r c U L).variance H ≤
      1288 * (dimensionAllowance (I := I) (J := J) : ℝ)^17 *
        (unitChain r c U L).energy H := by
  let d := dimensionAllowance (I := I) (J := J)
  let k := Fintype.card (Cells (firstPaperSmall r c U))
  have hd11 : 11 ≤ d := Math115.IdealOracleScales.dimension_at_least_eleven
  have hd : 1 ≤ d := by omega
  have hU2 : 2 ≤ U := by rw [hU]; exact threshold_at_least_two d hd
  have hk : k ≤ d := (small_card_le_dimension (firstPaperSmall r c U)).trans dimension_le_allowance
  let C := tightConstant k U
  let q := smallProposal d
  let Z := ∑ z, weight r c U L z
  let E := graphEnergy r c U L H
  let K := unitChain r c U L
  have hq : 0 < q := (smallProposal_bounds d hd).1
  have hZ : 0 < Z := Finset.sum_pos (fun z _ => weight_positive r c U L z) Finset.univ_nonempty
  have hC : 0 ≤ C := tightConstant_nonneg k U
  have hv : variance (weight r c U L) H ≤ C * E := state_variance_tight r c U L hU2 H
  have he : K.energy H = (q / Z) * E :=
    unitChain_energy r c U L (missing_reference_empty r c U hempty) H
  have hb : C / q ≤ 1288 * (d : ℝ)^17 := tight_unit_budget k d U hd11 hk hU
  rw [chain_variance_eq K (weight r c U L) H
    (unitChain_pi_weight r c U L (missing_reference_empty r c U hempty))]
  calc
    _ ≤ C * E / Z := div_le_div_of_nonneg_right hv hZ.le
    _ = C / q * K.energy H := by rw [he]; field_simp [ne_of_gt hq, ne_of_gt hZ]
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (K.energy_nonneg H)

theorem selected_bound_1288 (r : I → ℕ) (c : J → ℕ) (U L : ℕ)
    [Nonempty (States r c U L)]
    (hU : U = 5 * dimensionAllowance (I := I) (J := J)^3)
    (hL : 2 * dimensionAllowance (I := I) (J := J) ≤ L)
    (H : States r c U L → ℝ) :
    (Math115.ReducedAllSmallChain.selectedChain r c U L).variance H ≤
      1288 * (dimensionAllowance (I := I) (J := J) : ℝ)^17 *
        (Math115.ReducedAllSmallChain.selectedChain r c U L).energy H := by
  unfold Math115.ReducedAllSmallChain.selectedChain
  split_ifs with h
  · exact reference_bound_1288 r c U L (Classical.choice h.1) (Classical.choice h.2) hU hL H
  · exact unit_bound_1288 r c U L h hU H

theorem feasible_bound_1288 (r : I → ℕ) (c : J → ℕ)
    (htotal : ∑ i, r i = ∑ j, c j) (H : IdealStates r c → ℝ) :
    (feasibleChain r c htotal).variance H ≤
      1288 * (dimensionAllowance (I := I) (J := J) : ℝ)^17 *
        (feasibleChain r c htotal).energy H := by
  let d := dimensionAllowance (I := I) (J := J)
  let _ := Math115.PhysicalStateNonempty.states_nonempty r c (idealU d) (idealL d) htotal
  exact selected_bound_1288 r c (idealU d) (idealL d) rfl (by unfold idealL; omega) H

end Breakthrough.TightBound
