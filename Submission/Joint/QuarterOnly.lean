/- Adapted from Max Petersen's ideal-chain specialization, eb66b445,
Apache-2.0. Uses the exact upstream half-acceptance estimate and the
quarter lemma independently of the joint acceptance argument. -/
import Submission.Joint.Quarter
import Submission.Math115.IdealOracleScales

namespace Math115.Joint

open OAI.ContingencyTables
open CompletionCounts SmallContextCoordinates RowMajorEnumeration
open PhysicalRepairRefinement IdealOracleScales
open scoped BigOperators Classical

/-- Control calculation. Retaining the original 1/2 acceptance guarantee
and changing only the repair estimate already gives 20000. -/
theorem quarter_only : BigOSpeedrun.ContingencyTables.Bound 17 ((20000 : ℚ) / 1) := by
  intro I J _ _ _ _ r c ht H
  let d := dimensionAllowance (I := I) (J := J)
  have hd : 11 ≤ d := IdealOracleScales.dimension_at_least_eleven
  let _ := PhysicalStateNonempty.states_nonempty r c (idealU d) (idealL d) ht
  have hv := selectedChain_poincare_exact_refined r c (idealU d) (idealL d)
    (threshold_at_least_two d (by omega)) (padding_at_least_three_dimension d) H
  have hk := (small_card_le_dimension (firstPaperSmall r c (idealU d))).trans dimension_le_allowance
  have hc := unit_budget _ d (idealU d) hd hk rfl
  refine hv.trans (mul_le_mul_of_nonneg_right ?_ ((feasibleChain r c ht).energy_nonneg H))
  rw [mul_div_assoc]
  norm_num
  change 2 * _ ≤ 20000 * (d : ℝ)^17
  linarith only [hc]

end Math115.Joint
