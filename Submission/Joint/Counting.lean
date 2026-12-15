import Submission.ContingencyTablesStatement

/-!
The small coordinates and the nonreference part of the completion rectangle
are disjoint. We use one dimension allowance for the two counts together.
-/

namespace Math115.Joint

open OAI.ContingencyTables
open CompletionCounts SmallContextCoordinates SmallGraphProfiles
open scoped Classical

universe u
variable {I J : Type u} [Fintype I] [Fintype J]

/-- The number of small cells plus the donor count is at most the area.
The extra 11 is available even if the row or column type is empty. -/
theorem joint_dimension [LinearOrder I] [LinearOrder J] (r : I → ℕ) (c : J → ℕ) (U : ℕ)
    (i₀ : LargeRows r U) (j₀ : LargeColumns c U) :
    Fintype.card (Cells (firstPaperSmall r c U)) + 11 +
      Fintype.card {i : LargeRows r U // i ≠ i₀} *
      Fintype.card {j : LargeColumns c U // j ≠ j₀} ≤
    dimensionAllowance (I := I) (J := J) := by
  let small := fun a : I × J => firstPaperSmall r c U a.1 a.2 = true
  let embed : LargeRows r U × LargeColumns c U → {a // ¬small a} :=
    fun ij => ⟨(ij.1.val, ij.2.val), by
      dsimp [small]
      rw [(firstPaperSmall_false_iff r c U _ _).mpr ⟨ij.1.property, ij.2.property⟩]
      decide⟩
  have hinj : Function.Injective embed := by
    intro a b h
    have he := congrArg Subtype.val h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  have h := Fintype.card_le_of_injective embed hinj
  rw [Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_prod] at h
  have he := (Nat.mul_le_mul (Fintype.card_subtype_le (fun i : LargeRows r U => i ≠ i₀))
    (Fintype.card_subtype_le (fun j : LargeColumns c U => j ≠ j₀))).trans h
  have hk := Fintype.card_subtype_le small
  rw [Fintype.card_prod] at hk
  change Fintype.card {a // small a} + 11 + _ ≤ _
  unfold dimensionAllowance
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
  omega

/-- Turn a rejection count into an acceptance guarantee while retaining the
number m of dimensions reserved for the small cells. No division by the
number of completions is required. -/
theorem acceptance_from_counts (m e d L bad good total : ℕ)
    (hd : 0 < d) (hsize : m + e ≤ d) (hpad : 2*d ≤ L)
    (hcount : bad * (L + e) ≤ total * (2*e)) (hpart : bad + good = total) :
    ((m : ℝ) / d) * total ≤ good := by
  have hb : bad * d ≤ total * e := by
    have h := (Nat.mul_le_mul_left bad (show 2*d ≤ L + e by omega)).trans hcount
    nlinarith only [h]
  have hm : m * total ≤ good * d := by
    have h := Nat.mul_le_mul_right total hsize
    nlinarith only [hb, h, congrArg (· * d) hpart]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)]
  exact_mod_cast hm

end Math115.Joint
