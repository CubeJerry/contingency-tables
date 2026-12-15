import Submission.Math115.PhysicalRepairRefinement

/-!
A uniform quarter bound for the repair coefficient of the ideal chain.
We use the exact transversal and repair constants from the EcoDataLab
and Max Petersen development. The auxiliary dimension m may be smaller
than the board's d. This distinction matters for the acceptance estimate.
-/

namespace Math115.Joint

open OAI.ContingencyTables
open PhysicalFullVariance PhysicalRepairRefinement

-- Keep the -1 in the second factor. After the two substitutions the
-- difference is a polynomial with nonnegative coefficients.
set_option maxHeartbeats 1000000 in
private theorem polynomial (m U : ℝ) (hm : 11 ≤ m) (hU : m^3 ≤ U) :
    (m^2 + 2) * (U*(U+1)/2 * (2+(m-1)*(U+1)^2/2)) + 1 + m^2 ≤ m^3 * U^4 / 4 := by
  obtain ⟨a, ha, rfl⟩ := exists_nonneg_add_of_le hm
  obtain ⟨b, hb, rfl⟩ := exists_nonneg_add_of_le hU
  rw [← sub_nonneg]
  ring_nf
  positivity

/-- The square-root cross term costs at most k² + T, by (k - √T)² ≥ 0.
Natural subtraction in T also covers k = 0. -/
theorem quarter (k m U : ℕ) (hm : 11 ≤ m) (hk : k ≤ m) (hU : m^3 ≤ U) :
    refinedConstant k U ≤ (m : ℝ)^3 * (U : ℝ)^4 / 4 := by
  have hmR : (11 : ℝ) ≤ m := by exact_mod_cast hm
  have hkR : (k : ℝ) ≤ m := by exact_mod_cast hk
  have hpred : ((k - 1 : ℕ) : ℝ) ≤ (m : ℝ) - 1 := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ m by omega)]
    exact_mod_cast Nat.sub_le_sub_right hk 1
  have ht := transversalConstant_nonnegative k U
  calc
    refinedConstant k U ≤ ((k : ℝ)^2 + 2) * transversalConstant k U + 1 + (k : ℝ)^2 := by
      unfold refinedConstant
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg k)]
      have hs := Real.sq_sqrt ht
      nlinarith only [sq_nonneg ((k : ℝ) - Real.sqrt (transversalConstant k U)), hs,
        congrArg (fun z : ℝ => (k : ℝ)^2 * z) hs]
    _ ≤ ((m : ℝ)^2 + 2) * ((U : ℝ)*(U+1)/2 * (2+((m : ℝ)-1)*((U : ℝ)+1)^2/2)) +
        1 + (m : ℝ)^2 := by
      unfold transversalConstant
      gcongr
    _ ≤ _ := polynomial _ _ hmR (by exact_mod_cast hU)

/-- If an m/d fraction of completions is accepted, one power of m pays
for the acceptance loss. The remaining two powers are at most d². -/
theorem budget (k m d U : ℕ) (hm : 11 ≤ m) (hk : k ≤ m) (hmd : m ≤ d)
    (hU : U = 5 * d^3) :
    refinedConstant k U / ((m : ℝ) / d * smallProposal d) ≤ 10000 * (d : ℝ)^17 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hmdR : (m : ℝ) ≤ d := by exact_mod_cast hmd
  have hu : m^3 ≤ U :=
    (Nat.pow_le_pow_left hmd 3).trans (by omega)
  have hq := smallProposal_bounds d (by omega)
  have hq0 := hq.1
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ (m : ℝ)^3 * (U : ℝ)^4 / 4 := quarter k m U hm hk hu
    _ = (m : ℝ) * (m : ℝ)^2 * (U : ℝ)^4 / 4 := by ring
    _ ≤ (m : ℝ) * (d : ℝ)^2 * (U : ℝ)^4 / 4 := by gcongr
    _ = 10000 * (d : ℝ)^17 * ((m : ℝ) / d * (1 / (64 * (d : ℝ)^2))) := by
      rw [hU]
      push_cast
      field_simp
      ring
    _ ≤ _ := by
      have hl := hq.2.1
      gcongr

/-- Full acceptance includes the unit chain. -/
theorem unit_budget (k d U : ℕ) (hd : 11 ≤ d) (hk : k ≤ d) (hU : U = 5 * d^3) :
    refinedConstant k U / smallProposal d ≤ 10000 * (d : ℝ)^17 := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simpa only [div_self hd0, one_mul] using budget k d d U hd hk le_rfl hU

/-- Sharpness of the scalar lemma alone. Taking k=m gives a ratio at
least (1 - 1/m)/4. This makes no lower-bound claim about the actual
spectral gap, or about which pairs k,m the physical chain can realize. -/
theorem quarter_optimal (b : ℝ)
    (hb : ∀ k m U : ℕ, 11 ≤ m → k ≤ m → m^3 ≤ U →
      refinedConstant k U ≤ b * (m : ℝ)^3 * (U : ℝ)^4) :
    1 / 4 ≤ b := by
  by_contra! h
  have hδ : 0 < 1 - 4*b := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - 4*b))
  let m := n + 11
  have hm : 11 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hg : 1 < (m : ℝ) * (1 - 4*b) := by
    apply (div_lt_iff₀ hδ).mp
    exact hn.trans_le (by exact_mod_cast (show n ≤ m by omega))
  let U := 5 * m^3
  have hU : (0 : ℝ) < U := by unfold U; positivity
  have ht : ((m : ℝ) - 1) * (U : ℝ)^4 / 4 ≤ transversalConstant m U := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    unfold transversalConstant
    rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
    calc
      _ = ((U : ℝ) * U / 2) * (0 + ((m : ℝ) - 1) * (U : ℝ)^2 / 2) := by ring
      _ ≤ _ := by
        have hnn := sub_nonneg.mpr hm1
        gcongr <;> linarith
  have ht0 := transversalConstant_nonnegative m U
  have hlarge : (m : ℝ)^2 * (((m : ℝ) - 1) * (U : ℝ)^4 / 4) ≤ refinedConstant m U := by
    refine (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans ?_
    unfold refinedConstant
    have hs := Real.sq_sqrt (mul_nonneg (sq_nonneg (m : ℝ)) ht0)
    nlinarith only [ht0, hs, Real.sqrt_nonneg ((m : ℝ)^2 * transversalConstant m U)]
  have hc := hlarge.trans (hb m m U hm le_rfl (by unfold U; omega))
  have hpos : 0 < (m : ℝ)^2 * (U : ℝ)^4 := by positivity
  nlinarith only [hc, mul_pos hpos (sub_pos.mpr hg)]

end Math115.Joint
