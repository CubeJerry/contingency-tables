/- Copyright (c) 2026 Jerry Jiaheng Chen (@CubeJerry). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Breakthrough.LogConcavePathVariance
import Submission.Math115.PhysicalExposureVariance

/-!
# Order-dual averaged exposure variance

Combining `Breakthrough.LogConcavePathVariance` with averaging over `(I, J)` and its
order dual `(OrderDual I, OrderDual J)`:
1. Both `variance (wordWeight ...) (wordObservable ...)` and `physicalEnergy` are invariant
   under reversing the linear orders on `I` and `J`.
2. By `Math115.GlobalDisplayOwnership.edge_owner_unique_upstream`, the owner cell `s` of
   any literal leaf edge `p = (x, y)` is uniquely determined by `(x, y)` independently of
   the linear orders.
3. Under the reversed orders, `Later small s` becomes `Earlier small s`, so
   `card (Later s) + card (Later_dual s) = card (Cells small) - 1`.
4. Averaging the two inequalities halves the `(k - 1)` factor in the transport bound.
-/

namespace Breakthrough.DualOrderExposure

open OAI.ContingencyTables
open scoped BigOperators Classical
open SmallContextCoordinates SmallContextEnumeration SmallContextFibres
open PhysicalCompletionFibres LargePairEnumeration BalancedFamily BalancedBox
open ExcessContextProfiles SmallGraphProfiles FiniteExposureVariance IntegerWeightedTransport
open FirstPaperContextTransport FirstPaperPhysicalMarginal PaddedCompletions CompletionCounts
open RowMajorEnumeration
open Math115.PhysicalLeafEnergy Math115.PathVariance Math115.PhysicalExposureVariance
open Math115.GlobalDisplayOwnership
open Breakthrough.LogConcavePathVariance

universe u

noncomputable def logConcavePathConst (U : ℕ) : ℝ :=
  (161 : ℝ) / 1250 * ((U : ℝ) + 1)^2 + 3 / 4 * ((U : ℝ) + 1)

lemma logConcavePathConst_nonneg (U : ℕ) : 0 ≤ logConcavePathConst U := by
  unfold logConcavePathConst; positivity

noncomputable def dualTransversalConstant (p U : ℕ) : ℝ :=
  logConcavePathConst U * (2 + ((p - 1 : ℕ) : ℝ) * ((U : ℝ) + 1)^2 / 4)

lemma dualTransversalConstant_nonneg (p U : ℕ) : 0 ≤ dualTransversalConstant p U := by
  unfold dualTransversalConstant
  have := logConcavePathConst_nonneg U
  positivity

section FixedOrder

variable {I J : Type u} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

theorem canonical_context_variance_le_contrasts_lc
    (small : I → J → Bool) (B : I → J → ℕ)
    (r : I → ℕ) (c : J → ℕ) (L U : ℕ) (hU : 2 ≤ U)
    (hlarge : ∀ i j, small i j = false → 2 ≤ B i j)
    (s : Cells small) (τ : Earlier small s.val → Fin (U + 1))
    (H : SmallProfile small → ℝ) :
    variance (fun j : Fin (U + 1) => canonicalChildMass small B r c L U s τ j.val)
      (fun j => canonicalChildMean small B r c L U s τ H j.val) ≤
      logConcavePathConst U *
        ∑ j : Fin U, ownerContrast small B r c L U ⟨s, j, τ⟩ H := by
  have hp := logConcave_path_variance_bound
    (canonicalChildMass small B r c L U s τ)
    (canonicalChildMean small B r c L U s τ H) U
    (fun j _ => eliminate_nonnegative _ _ (contextHard_nonnegative small B r c L _ _ _) _)
    (fun a j b haj hjb hbU => context_child_minimum small B r c L _
      (contextEquiv small s.val s.property (suffixEnumeration small s.val) U)
      (prefixRaw small s.val (prefixExtension small s.val U τ) U) (fun _ => U) U
      (prefixRaw_inBox small s.val _ U (prefixExtension_bounded small s.val U τ))
      hlarge (fun w hw => by rw [widths_constant_mem U w hw]; exact hU)
      a j b haj hjb hbU)
    (fun k hk => context_child_logConcave small B r c L _
      (contextEquiv small s.val s.property (suffixEnumeration small s.val) U)
      (prefixRaw small s.val (prefixExtension small s.val U τ) U) (fun _ => U) U
      (prefixRaw_inBox small s.val _ U (prefixExtension_bounded small s.val U τ))
      hlarge (fun w hw => by rw [widths_constant_mem U w hw]; exact hU)
      k hk)
  unfold pathEnergy at hp
  rw [← Fin.sum_univ_eq_sum_range] at hp
  simpa only [← ownerContrast_eq_canonical, logConcavePathConst] using hp

theorem word_context_variance_le_ownerContrasts_lc
    (small : I → J → Bool) (B : I → J → ℕ)
    (r : I → ℕ) (c : J → ℕ) (L U : ℕ) (hU : 2 ≤ U)
    (hB : ∀ i j, small i j = true → B i j = U)
    (hlarge : ∀ i j, small i j = false → 2 ≤ B i j)
    (k : Fin (Fintype.card (Cells small))) (τ : Fin k.val → Fin (U + 1))
    (H : SmallProfile small → ℝ) :
    let s := enumeration small k
    let τ' := earlierWordChoices small U k τ
    variance (fun j : Fin (U + 1) =>
        ∑ a, fibreWeight (fibreWeight (wordWeight small B r c L U)
          (restriction k.val (Nat.le_of_lt k.isLt)) τ) (fun a => a k) j a)
      (fun j => mean (fibreWeight (fibreWeight (wordWeight small B r c L U)
          (restriction k.val (Nat.le_of_lt k.isLt)) τ) (fun a => a k) j)
        (wordObservable small U H)) ≤
      logConcavePathConst U * ∑ j : Fin U, ownerContrast small B r c L U ⟨s, j, τ'⟩ H := by
  dsimp only
  let s := enumeration small k
  let τ' := earlierWordChoices small U k τ
  have hw : (fun j : Fin (U + 1) =>
      ∑ a, fibreWeight (fibreWeight (wordWeight small B r c L U)
        (restriction k.val (Nat.le_of_lt k.isLt)) τ) (fun a => a k) j a) =
      (fun j : Fin (U + 1) => canonicalChildMass small B r c L U s τ' j.val) := by
    funext j
    exact (canonical_eliminate_eq_word_fibre small B U hB k τ j (hardMarginal small B r c L)).symm
  have hm : (fun j : Fin (U + 1) =>
      mean (fibreWeight (fibreWeight (wordWeight small B r c L U)
        (restriction k.val (Nat.le_of_lt k.isLt)) τ) (fun a => a k) j)
        (wordObservable small U H)) =
      (fun j : Fin (U + 1) => canonicalChildMean small B r c L U s τ' H j.val) := by
    funext j
    unfold mean canonicalChildMean canonicalChildMass
    have hnum := canonical_eliminate_eq_word_fibre small B U hB k τ j
      (fun x => hardMarginal small B r c L x * H x)
    have hden := canonical_eliminate_eq_word_fibre small B U hB k τ j
      (hardMarginal small B r c L)
    have hmul : (∑ a, fibreWeight (fibreWeight (wordWeight small B r c L U)
        (restriction k.val (Nat.le_of_lt k.isLt)) τ) (fun a => a k) j a *
        wordObservable small U H a) =
        ∑ a, fibreWeight (fibreWeight (fun a =>
          hardMarginal small B r c L (rawChoice small U (wordChoices small U a)) *
            H (rawChoice small U (wordChoices small U a)))
          (restriction k.val (Nat.le_of_lt k.isLt)) τ) (fun a => a k) j a := by
      apply Finset.sum_congr rfl
      intro a _
      unfold fibreWeight wordWeight wordObservable
      split_ifs <;> simp
    rw [hmul, ← hnum]
    unfold wordWeight
    rw [← hden]
    rfl
  rw [hw, hm]
  exact canonical_context_variance_le_contrasts_lc small B r c L U hU hlarge s τ' H

theorem variance_le_sum_ownerContrasts_lc
    (small : I → J → Bool) (B : I → J → ℕ)
    (r : I → ℕ) (c : J → ℕ) (L U : ℕ) (hU : 2 ≤ U)
    (hB : ∀ i j, small i j = true → B i j = U)
    (hlarge : ∀ i j, small i j = false → 2 ≤ B i j)
    (H : SmallProfile small → ℝ) :
    variance (wordWeight small B r c L U) (wordObservable small U H) ≤
      logConcavePathConst U * ∑ o : Owner small U, ownerContrast small B r c L U o H := by
  have hw (a : Fin (Fintype.card (Cells small)) → Fin (U + 1)) :
      0 ≤ wordWeight small B r c L U a := hardMarginal_nonnegative small B r c L _
  rw [variance_eq_sum_prefixContribution (wordWeight small B r c L U) (wordObservable small U H) hw]
  have hprefix (k : Fin (Fintype.card (Cells small))) :
      prefixContribution (wordWeight small B r c L U) (wordObservable small U H) k ≤
        logConcavePathConst U *
          ∑ τ : Earlier small (enumeration small k).val → Fin (U + 1),
            ∑ j : Fin U, ownerContrast small B r c L U ⟨enumeration small k, j, τ⟩ H := by
    let E : (Earlier small (enumeration small k).val → Fin (U + 1)) → ℝ :=
      fun τ => ∑ j : Fin U, ownerContrast small B r c L U ⟨enumeration small k, j, τ⟩ H
    have hsum : (∑ τ : Fin k.val → Fin (U + 1), E (earlierWordChoices small U k τ)) = ∑ τ, E τ := by
      apply Fintype.sum_equiv (earlierWordChoices small U k)
      intro τ; rfl
    calc
      _ ≤ ∑ τ : Fin k.val → Fin (U + 1), logConcavePathConst U * E (earlierWordChoices small U k τ) := by
        unfold prefixContribution partitionContribution
        apply Finset.sum_le_sum
        intro τ _
        exact word_context_variance_le_ownerContrasts_lc small B r c L U hU hB hlarge k τ H
      _ = _ := by rw [← Finset.mul_sum, hsum]
  calc
    _ ≤ ∑ k : Fin (Fintype.card (Cells small)), logConcavePathConst U *
          ∑ τ : Earlier small (enumeration small k).val → Fin (U + 1),
            ∑ j : Fin U, ownerContrast small B r c L U ⟨enumeration small k, j, τ⟩ H :=
      Finset.sum_le_sum (fun k _ => hprefix k)
    _ = logConcavePathConst U *
          ∑ s : Cells small, ∑ τ : Earlier small s.val → Fin (U + 1),
            ∑ j : Fin U, ownerContrast small B r c L U ⟨s, j, τ⟩ H := by
      rw [← Finset.mul_sum]
      congr 1
      exact (enumeration small).sum_comp
        (fun s => ∑ τ : Earlier small s.val → Fin (U + 1),
          ∑ j : Fin U, ownerContrast small B r c L U ⟨s, j, τ⟩ H)
    _ = _ := by
      congr 1
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- Per-edge transport weight induced by the unique owner (or `0` if not a literal leaf edge). -/
noncomputable def ownerEdgeCoeff (small : I → J → Bool) (U : ℕ)
    (p : SmallProfile small × SmallProfile small) : ℝ :=
  if h : ∃ o : Owner small U, p ∈ ownerEdges small U o then
    2 + (Fintype.card (Later small (Classical.choose h).1.val) : ℝ) * ((U : ℝ) + 1)^2 / 2
  else 0

lemma ownerEdgeCoeff_nonneg (small : I → J → Bool) (U : ℕ)
    (p : SmallProfile small × SmallProfile small) : 0 ≤ ownerEdgeCoeff small U p := by
  unfold ownerEdgeCoeff
  split_ifs <;> positivity

lemma ownerEdgeCoeff_of_mem (small : I → J → Bool) (U : ℕ)
    (o : Owner small U) (p : SmallProfile small × SmallProfile small)
    (hp : p ∈ ownerEdges small U o) :
    ownerEdgeCoeff small U p =
      2 + (Fintype.card (Later small o.1.val) : ℝ) * ((U : ℝ) + 1)^2 / 2 := by
  have hex : ∃ o' : Owner small U, p ∈ ownerEdges small U o' := ⟨o, hp⟩
  unfold ownerEdgeCoeff
  rw [dif_pos hex]
  have heq : Classical.choose hex = o := owner_unique small U _ o p (Classical.choose_spec hex) hp
  rw [heq]

/-- Retain the exact per-edge owner weight `ownerEdgeCoeff` on `physicalEdges`. -/
theorem variance_le_weighted_physicalEdges
    (small : I → J → Bool) (B : I → J → ℕ)
    (r : I → ℕ) (c : J → ℕ) (L U : ℕ) (hU : 2 ≤ U)
    (hB : ∀ i j, small i j = true → B i j = U)
    (hlarge : ∀ i j, small i j = false → 2 ≤ B i j)
    (hcap : ∀ T : ResidualTables small r c
      (fun i => r i + rowLargeCount small i * L) (fun j => c j + columnLargeCount small j * L),
      ∀ i j, T.val.val i j ≤ B i j)
    (H : SmallProfile small → ℝ) :
    variance (wordWeight small B r c L U) (wordObservable small U H) ≤
      logConcavePathConst U *
        ((∑ p ∈ physicalEdges small B,
          ownerEdgeCoeff small U p * edgeTerm (hardMarginal small B r c L) H p) / 2) := by
  have hsub : Finset.univ.biUnion (ownerEdges small U) ⊆ physicalEdges small B := by
    intro p hp
    obtain ⟨o, _, ho⟩ := Finset.mem_biUnion.mp hp
    exact physicalLeafEdges_subset small B o.1.val o.1.property
      (prefixExtension small o.1.val U o.2.2) U (o.2.1.val + 1) (by omega)
      (by omega) (Nat.succ_le_of_lt o.2.1.isLt) hB
      (prefixExtension_bounded small o.1.val U o.2.2)
      (suffixEnumeration small o.1.val) ho
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Owner small U)))
      (ownerEdges small U) := by
    simpa only [Finset.coe_univ] using ownerEdges_pairwiseDisjoint small U
  have hsum_owners : (∑ o : Owner small U, ownerContrast small B r c L U o H) ≤
      (∑ p ∈ physicalEdges small B,
        ownerEdgeCoeff small U p * edgeTerm (hardMarginal small B r c L) H p) / 2 := by
    calc
      (∑ o : Owner small U, ownerContrast small B r c L U o H)
          ≤ ∑ o : Owner small U,
              (2 + (Fintype.card (Later small o.1.val) : ℝ) * ((U : ℝ) + 1)^2 / 2) *
                ownerEnergy small U o (hardMarginal small B r c L) H :=
        Finset.sum_le_sum (fun o _ =>
          ownerContrast_le_ownerEnergy small B r c L U hU hB hlarge hcap H o)
      _ = (∑ o : Owner small U, ∑ p ∈ ownerEdges small U o,
            ownerEdgeCoeff small U p * edgeTerm (hardMarginal small B r c L) H p) / 2 := by
        unfold ownerEnergy
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro o _
        rw [mul_div_assoc', Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro p hp
        rw [ownerEdgeCoeff_of_mem small U o p hp]
      _ = (∑ p ∈ Finset.univ.biUnion (ownerEdges small U),
            ownerEdgeCoeff small U p * edgeTerm (hardMarginal small B r c L) H p) / 2 := by
        rw [Finset.sum_biUnion hdisj]
      _ ≤ (∑ p ∈ physicalEdges small B,
            ownerEdgeCoeff small U p * edgeTerm (hardMarginal small B r c L) H p) / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro p _ _
        exact mul_nonneg (ownerEdgeCoeff_nonneg small U p)
          (mul_nonneg (le_min (hardMarginal_nonnegative _ _ _ _ _ _)
            (hardMarginal_nonnegative _ _ _ _ _ _)) (sq_nonneg _))
  exact (variance_le_sum_ownerContrasts_lc small B r c L U hU hB hlarge H).trans
    (mul_le_mul_of_nonneg_left hsum_owners (logConcavePathConst_nonneg U))

lemma exists_special_display_of_mem_ownerEdges
    (small : I → J → Bool) (U : ℕ) (o : Owner small U)
    (p : SmallProfile small × SmallProfile small)
    (hp : p ∈ ownerEdges small U o) :
    ∃ (D : Cells small × Bool → ℕ) (i j : Cells small × Bool),
      i ≠ j ∧
      @IsSpecialDisplay (Cells small) (Classical.decEq _) (fun _ : Cells small => U) o.1 D ∧
      p.1 = @FactorialSignatures.removeOne (Cells small × Bool) (Classical.decEq _) D i ∧
      p.2 = @FactorialSignatures.removeOne (Cells small × Bool) (Classical.decEq _) D j := by
  obtain ⟨a, ha, hpa⟩ := Finset.mem_image.mp hp
  obtain ⟨qa, hqa, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨_, _, hij⟩ := (Finset.mem_filter.mp hqa).2
  have hn : contextEquiv small o.1.val o.1.property (suffixEnumeration small o.1.val) U (.inr qa.2.1) ≠
      contextEquiv small o.1.val o.1.property (suffixEnumeration small o.1.val) U (.inr qa.2.2) := by
    intro he
    exact hij (Sum.inr.inj ((contextEquiv small o.1.val o.1.property
      (suffixEnumeration small o.1.val) U).injective he))
  have hsp := physical_display_special small o.1.val o.1.property
    (prefixExtension small o.1.val U o.2.2) U (o.2.1.val + 1)
    (Nat.succ_le_of_lt o.2.1.isLt)
    (prefixExtension_bounded small o.1.val U o.2.2)
    (suffixEnumeration small o.1.val) qa.1
  simp only [leafEdgeState, assemble_removeOne] at hpa
  refine ⟨assemble small o.1.val o.1.property (prefixExtension small o.1.val U o.2.2) U
    (suffixEnumeration small o.1.val)
    (BalancedEnumeration.embedding (widths fun _ => U) (rootDisplay U (o.2.1.val + 1)) qa.1),
    (contextEquiv small o.1.val o.1.property (suffixEnumeration small o.1.val) U) (Sum.inr qa.2.1),
    (contextEquiv small o.1.val o.1.property (suffixEnumeration small o.1.val) U) (Sum.inr qa.2.2),
    hn, ?_, ?_, ?_⟩
  · convert hsp
  · convert (congrArg Prod.fst hpa).symm
  · convert (congrArg Prod.snd hpa).symm

end FixedOrder

/-! ## Dual-order averaging on `(I, J)` and `(OrderDual I, OrderDual J)` -/

/-- Reversed linear order on the same carrier type `α`. -/
@[instance_reducible]
def revLinearOrder (α : Type u) [LinearOrder α] : LinearOrder α :=
  inferInstanceAs (LinearOrder (OrderDual α))

lemma revLinearOrder_lt_iff {α : Type u} [inst : LinearOrder α] (a b : α) :
    @LT.lt α (revLinearOrder α).toLT a b ↔ b < a := Iff.rfl

lemma variance_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (w H : Y → ℝ) :
    variance (w ∘ e) (H ∘ e) = variance w H := by
  unfold variance mean
  have hs1 : (∑ x : X, (w ∘ e) x) = ∑ y : Y, w y := Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hs2 : (∑ x : X, (w ∘ e) x * (H ∘ e) x) = ∑ y : Y, w y * H y :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hs1, hs2]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma wordWeight_variance_order_indep {I J : Type u} [Fintype I] [Fintype J]
    (instI₁ instI₂ : LinearOrder I) (instJ₁ instJ₂ : LinearOrder J)
    (small : I → J → Bool) (B : I → J → ℕ)
    (r : I → ℕ) (c : J → ℕ) (L U : ℕ) (H : SmallProfile small → ℝ) :
    @variance _ _ (@wordWeight I J _ _ instI₂ instJ₂ small B r c L U)
      (@wordObservable I J _ _ instI₂ instJ₂ small U H) =
    @variance _ _ (@wordWeight I J _ _ instI₁ instJ₁ small B r c L U)
      (@wordObservable I J _ _ instI₁ instJ₁ small U H) := by
  let e₁ := @enumeration I J _ _ instI₁ instJ₁ small
  let e₂ := @enumeration I J _ _ instI₂ instJ₂ small
  let π : Fin (Fintype.card (Cells small)) ≃ Fin (Fintype.card (Cells small)) := e₂.trans e₁.symm
  let Φ : (Fin (Fintype.card (Cells small)) → Fin (U + 1)) ≃
      (Fin (Fintype.card (Cells small)) → Fin (U + 1)) :=
    Equiv.arrowCongr π (Equiv.refl (Fin (U + 1)))
  have hwc : ∀ a, @wordChoices I J _ _ instI₂ instJ₂ small U a =
      @wordChoices I J _ _ instI₁ instJ₁ small U (Φ a) := by
    intro a
    funext x
    change a (e₂.symm x) = a (π.symm (e₁.symm x))
    congr 1
    exact (by simp [π] : e₂.symm x = π.symm (e₁.symm x))
  have hw : @wordWeight I J _ _ instI₂ instJ₂ small B r c L U =
      (@wordWeight I J _ _ instI₁ instJ₁ small B r c L U) ∘ Φ := by
    funext a; unfold wordWeight; simp only [Function.comp_apply, hwc a]
  have hH : @wordObservable I J _ _ instI₂ instJ₂ small U H =
      (@wordObservable I J _ _ instI₁ instJ₁ small U H) ∘ Φ := by
    funext a; unfold wordObservable; simp only [Function.comp_apply, hwc a]
  rw [hw, hH]
  exact variance_equiv Φ _ _

/-- Any edge in `ownerEdges` under ANY linear orders determines a unique special display
and owner cell `o.1` independently of the linear orders. -/
lemma owner_cell_eq_of_mem_any_order {I J : Type u} [Fintype I] [Fintype J]
    (instI₁ instI₂ : LinearOrder I) (instJ₁ instJ₂ : LinearOrder J)
    (small : I → J → Bool) (U : ℕ)
    (o₁ : @Owner I J instI₁ instJ₁ small U)
    (o₂ : @Owner I J instI₂ instJ₂ small U)
    (p : SmallProfile small × SmallProfile small)
    (h₁ : p ∈ @ownerEdges I J _ _ instI₁ instJ₁ small U o₁)
    (h₂ : p ∈ @ownerEdges I J _ _ instI₂ instJ₂ small U o₂) :
    o₁.1 = o₂.1 := by
  obtain ⟨D₁, i₁, j₁, hn₁, hsp₁, hp₁₁, hp₁₂⟩ :=
    @exists_special_display_of_mem_ownerEdges I J _ _ instI₁ instJ₁ small U o₁ p h₁
  obtain ⟨D₂, i₂, j₂, hn₂, hsp₂, hp₂₁, hp₂₂⟩ :=
    @exists_special_display_of_mem_ownerEdges I J _ _ instI₂ instJ₂ small U o₂ p h₂
  obtain ⟨_, hslot, _⟩ := @edge_owner_unique_upstream (Cells small) (Classical.decEq _)
    (fun _ : Cells small => U) o₁.1 o₂.1 D₁ D₂ i₁ j₁ i₂ j₂ hn₁ hn₂ hsp₁ hsp₂
    (Or.inl ⟨by convert hp₁₁.symm.trans hp₂₁, by convert hp₁₂.symm.trans hp₂₂⟩)
  exact hslot

lemma rowMajorBefore_rev_iff {I J : Type u} [instI : LinearOrder I] [instJ : LinearOrder J]
    (a b : I × J) :
    @RowMajorBefore I J (revLinearOrder I).toLT (revLinearOrder J).toLT a b ↔
      @RowMajorBefore I J instI.toLT instJ.toLT b a := by
  unfold RowMajorBefore
  simp only [revLinearOrder_lt_iff]
  constructor
  · rintro (h | ⟨heq, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨heq.symm, h⟩
  · rintro (h | ⟨heq, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨heq.symm, h⟩

lemma card_later_add_rev {I J : Type u} [Fintype I] [Fintype J]
    [instI : LinearOrder I] [instJ : LinearOrder J]
    (small : I → J → Bool) (s : Cells small) :
    @Fintype.card (@Later I J instI instJ small s.val) _ +
      @Fintype.card (@Later I J (revLinearOrder I) (revLinearOrder J) small s.val) _ =
      Fintype.card (Cells small) - 1 := by
  have heq : @Later I J (revLinearOrder I) (revLinearOrder J) small s.val ≃
      @Earlier I J instI instJ small s.val :=
    { toFun := fun a => ⟨a.val, (rowMajorBefore_rev_iff s.val a.val.val).mp a.property⟩
      invFun := fun a => ⟨a.val, (rowMajorBefore_rev_iff s.val a.val.val).mpr a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard_rev : @Fintype.card (@Later I J (revLinearOrder I) (revLinearOrder J) small s.val) _ =
      @Fintype.card (@Earlier I J instI instJ small s.val) _ := Fintype.card_congr heq
  have hsplit := Fintype.card_congr (@cellSplitEquiv I J instI instJ small s.val s.property)
  simp only [Fintype.card_sum, Fintype.card_unit] at hsplit
  omega

/-- Main breakthrough transversal variance inequality: combines the `~3.88x` log-concave 1D
path bound with the exact `2x` order-dual averaging bound (`~7.76x` combined reduction). -/
theorem physical_transversal_variance_breakthrough {I J : Type u} [Fintype I] [Fintype J]
    [instI : LinearOrder I] [instJ : LinearOrder J]
    (small : I → J → Bool) (B : I → J → ℕ)
    (r : I → ℕ) (c : J → ℕ) (L U : ℕ) (hU : 2 ≤ U)
    (hB : ∀ i j, small i j = true → B i j = U)
    (hlarge : ∀ i j, small i j = false → 2 ≤ B i j)
    (hcap : ∀ T : ResidualTables small r c
      (fun i => r i + rowLargeCount small i * L) (fun j => c j + columnLargeCount small j * L),
      ∀ i j, T.val.val i j ≤ B i j)
    (H : SmallProfile small → ℝ) :
    variance (wordWeight small B r c L U) (wordObservable small U H) ≤
      dualTransversalConstant (Fintype.card (Cells small)) U *
        physicalEnergy small B (hardMarginal small B r c L) H := by
  have h1 := @variance_le_weighted_physicalEdges I J _ _ instI instJ small B r c L U hU hB hlarge hcap H
  have h2 := @variance_le_weighted_physicalEdges I J _ _ (revLinearOrder I) (revLinearOrder J)
    small B r c L U hU hB hlarge hcap H
  rw [wordWeight_variance_order_indep instI (revLinearOrder I) instJ (revLinearOrder J)
    small B r c L U H] at h2
  have hcoeff_sum (p : SmallProfile small × SmallProfile small) :
      @ownerEdgeCoeff I J _ _ instI instJ small U p +
        @ownerEdgeCoeff I J _ _ (revLinearOrder I) (revLinearOrder J) small U p ≤
      4 + ((Fintype.card (Cells small) - 1 : ℕ) : ℝ) * ((U : ℝ) + 1)^2 / 2 := by
    unfold ownerEdgeCoeff
    split_ifs with h₁ h₂ h₂
    · -- Owned in both orders: by order-independent ownership, same cell s!
      have hcell : (Classical.choose h₁).1 = (Classical.choose h₂).1 :=
        owner_cell_eq_of_mem_any_order instI (revLinearOrder I) instJ (revLinearOrder J) small U
          (Classical.choose h₁) (Classical.choose h₂) p
          (Classical.choose_spec h₁) (Classical.choose_spec h₂)
      have hsum_nat := @card_later_add_rev I J _ _ instI instJ small (Classical.choose h₁).1
      have hcard_eq : @Fintype.card (@Later I J (revLinearOrder I) (revLinearOrder J) small (Classical.choose h₁).1.val) _ =
          @Fintype.card (@Later I J (revLinearOrder I) (revLinearOrder J) small (Classical.choose h₂).1.val) _ := by
        rw [hcell]
      rw [hcard_eq] at hsum_nat
      have hsum_real : ((@Fintype.card (@Later I J instI instJ small (Classical.choose h₁).1.val) _ : ℕ) : ℝ) +
          ((@Fintype.card (@Later I J (revLinearOrder I) (revLinearOrder J) small (Classical.choose h₂).1.val) _ : ℕ) : ℝ) =
          ((Fintype.card (Cells small) - 1 : ℕ) : ℝ) := by
        exact_mod_cast hsum_nat
      have hmul : (((@Fintype.card (@Later I J instI instJ small (Classical.choose h₁).1.val) _ : ℕ) : ℝ) +
          ((@Fintype.card (@Later I J (revLinearOrder I) (revLinearOrder J) small (Classical.choose h₂).1.val) _ : ℕ) : ℝ)) *
          (((U : ℝ) + 1)^2 / 2) =
          ((Fintype.card (Cells small) - 1 : ℕ) : ℝ) * (((U : ℝ) + 1)^2 / 2) :=
        congrArg (· * (((U : ℝ) + 1)^2 / 2)) hsum_real
      linarith
    · -- Owned only in (instI, instJ)
      have hle : ((@Fintype.card (@Later I J instI instJ small (Classical.choose h₁).1.val) _ : ℕ) : ℝ) ≤
          ((Fintype.card (Cells small) - 1 : ℕ) : ℝ) := by
        exact_mod_cast @later_card_le I J _ _ instI instJ small (Classical.choose h₁).1
      nlinarith [sq_nonneg ((U : ℝ) + 1)]
    · -- Owned only in (revLinearOrder I, revLinearOrder J)
      have hle : ((@Fintype.card (@Later I J (revLinearOrder I) (revLinearOrder J) small (Classical.choose h₂).1.val) _ : ℕ) : ℝ) ≤
          ((Fintype.card (Cells small) - 1 : ℕ) : ℝ) := by
        exact_mod_cast @later_card_le I J _ _ (revLinearOrder I) (revLinearOrder J) small (Classical.choose h₂).1
      nlinarith [sq_nonneg ((U : ℝ) + 1)]
    · -- Owned in neither
      rw [add_zero]; positivity
  have hsum_edges :
      (∑ p ∈ physicalEdges small B,
        @ownerEdgeCoeff I J _ _ instI instJ small U p *
          edgeTerm (hardMarginal small B r c L) H p) / 2 +
      (∑ p ∈ physicalEdges small B,
        @ownerEdgeCoeff I J _ _ (revLinearOrder I) (revLinearOrder J) small U p *
          edgeTerm (hardMarginal small B r c L) H p) / 2 ≤
      (4 + ((Fintype.card (Cells small) - 1 : ℕ) : ℝ) * ((U : ℝ) + 1)^2 / 2) *
        physicalEnergy small B (hardMarginal small B r c L) H := by
    rw [← add_div, ← Finset.sum_add_distrib]
    unfold physicalEnergy
    rw [mul_div_assoc', Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Finset.sum_le_sum
    intro p _
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hcoeff_sum p)
      (mul_nonneg (le_min (hardMarginal_nonnegative _ _ _ _ _ _)
        (hardMarginal_nonnegative _ _ _ _ _ _)) (sq_nonneg _))
  have hcomb : 2 * variance (wordWeight small B r c L U) (wordObservable small U H) ≤
      logConcavePathConst U *
        ((4 + ((Fintype.card (Cells small) - 1 : ℕ) : ℝ) * ((U : ℝ) + 1)^2 / 2) *
          physicalEnergy small B (hardMarginal small B r c L) H) := by
    have hadd := add_le_add h1 h2
    rw [← mul_add] at hadd
    have h2v : 2 * variance (wordWeight small B r c L U) (wordObservable small U H) =
        variance (wordWeight small B r c L U) (wordObservable small U H) +
          variance (wordWeight small B r c L U) (wordObservable small U H) := by ring
    rw [h2v]
    exact hadd.trans (mul_le_mul_of_nonneg_left hsum_edges (logConcavePathConst_nonneg U))
  have hrhs : logConcavePathConst U *
      ((4 + ((Fintype.card (Cells small) - 1 : ℕ) : ℝ) * ((U : ℝ) + 1)^2 / 2) *
        physicalEnergy small B (hardMarginal small B r c L) H) =
      2 * (dualTransversalConstant (Fintype.card (Cells small)) U *
        physicalEnergy small B (hardMarginal small B r c L) H) := by
    unfold dualTransversalConstant; ring
  linarith

end Breakthrough.DualOrderExposure
