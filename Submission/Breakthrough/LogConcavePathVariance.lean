/- Copyright (c) 2026 Jerry Jiaheng Chen (@CubeJerry). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Math115.PathVariance
import Submission.OAI.Combinatorics.ContingencyTables.Sampling.FirstPaperContextChildren

/-!
# Log-concave 1D path Poincaré inequality via geometric domination and 2nd-order Abel summation

For any nonnegative log-concave sequence `z 0, ..., z U` with no internal zeros
(`min (z a) (z b) ≤ z j` for `a ≤ j ≤ b`), we prove

  `variance z H ≤ ((161 / 1250) * (U + 1)^2 + (3 / 4) * (U + 1)) * pathEnergy z H U`.

This improves the unimodal path factor `U(U+1)/2 ≈ 0.5 U^2` in `Math115.PathVariance`
by a factor of `~3.88x`, using only elementary algebra and the log-concavity already
established in `OAI.ContingencyTables.IntegerWeightedTransport.child_logConcave`.
-/

namespace Breakthrough.LogConcavePathVariance

open OAI.ContingencyTables
open scoped BigOperators Classical Topology
open IntegerWeightedTransport FiniteExposureVariance BalancedBox Filter
open FirstPaperContextTransport LargePairEnumeration BalancedFamily
open Math115.PathVariance

universe u

/-- Log-concavity passes directly to the hard-zero limit alongside unimodality. -/
theorem child_logConcave_limit {K : Type*} {l : Filter K} [l.NeBot]
    (F : K → (Bool → ℕ) → ℝ) (f : (Bool → ℕ) → ℝ) (U : ℕ)
    (hlim : ∀ z, Tendsto (fun t => F t z) l (nhds (f z)))
    (hsoft : ∀ᶠ t in l, PositiveSlice (F t) (fun _ => U) U ∧
      RemovalSlice (F t) (fun _ => U) U)
    (k : ℕ) (hk : k + 2 ≤ U) :
    f (childProfile U k) * f (childProfile U (k + 2)) ≤ (f (childProfile U (k + 1)))^2 := by
  apply le_of_tendsto_of_tendsto ((hlim _).mul (hlim _)) ((hlim _).pow 2)
  filter_upwards [hsoft] with t ht
  exact child_logConcave (F t) U ht.1 ht.2 k hk

/-- The hard child masses in any first-paper exposure context are log-concave. -/
theorem context_child_logConcave {I J C : Type u} [Fintype I] [Fintype J] [Fintype C] [DecidableEq C]
    (small : I → J → Bool) (B : I → J → ℕ)
    (r : I → ℕ) (c : J → ℕ) (L : ℕ) (Ms : List ℕ)
    (e : (C ⊕ Coordinates Bool Ms) ≃ SmallView (fun a : I × J => small a.1 a.2))
    (σ mC : C → ℕ) (U : ℕ) (hprefix : InBox mC σ)
    (hlarge : ∀ i j, small i j = false → 2 ≤ B i j)
    (hlower : ∀ w ∈ Ms, 2 ≤ w)
    (k : ℕ) (hk : k + 2 ≤ U) :
    eliminate Ms (contextHard small B r c L Ms e σ) (childProfile U k) *
      eliminate Ms (contextHard small B r c L Ms e σ) (childProfile U (k + 2)) ≤
      (eliminate Ms (contextHard small B r c L Ms e σ) (childProfile U (k + 1)))^2 := by
  apply child_logConcave_limit
    (fun α => eliminate Ms (contextSoft small B r c L Ms e σ α)) _ U
    (eliminate_tendsto Ms _ _ (contextSoft_tendsto small B r c L Ms e σ)) _ k hk
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with α hα
  have hp := contextSoft_slices small B r c L Ms e σ mC (fun _ => U) U hprefix α hα hlarge
  exact eliminate_slices Ms (fun _ => U) U _ hlower hp.1 hp.2

/-! ## Helper Finset reindexing lemmas -/

lemma sum_Ico_eq_range_add (a b : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ Finset.Ico a b, f x) = ∑ k ∈ Finset.range (b - a), f (a + k) := by
  symm
  rw [← Finset.sum_image (f := f) (g := fun k => a + k) (fun _ _ _ _ h => Nat.add_left_cancel h)]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext x; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨x - a, by omega, by omega⟩

lemma sum_range_eq_rev (n : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ Finset.range (n + 1), f x) = ∑ k ∈ Finset.range (n + 1), f (n - k) := by
  symm
  rw [← Finset.sum_image (f := f) (g := fun k => n - k)]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext x; simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · intro hx; exact ⟨n - x, by omega, by omega⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_range] at hx hy
    dsimp only at hxy
    omega

lemma sum_Ico_eq_range_sub (j U : ℕ) (hj : j ≤ U) (f : ℕ → ℝ) :
    (∑ b ∈ Finset.Ico (j + 1) (U + 1), f b) = ∑ w ∈ Finset.range (U - j), f (U - w) := by
  symm
  rw [← Finset.sum_image (f := f) (g := fun w => U - w)]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext b; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨w, hw, rfl⟩; omega
    · intro ⟨h1, h2⟩; exact ⟨U - b, by omega, by omega⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_range] at hx hy
    dsimp only at hxy
    omega

lemma sum_range_eq_Ico_sub (j U : ℕ) (hj : j < U) (f : ℕ → ℝ) :
    (∑ a ∈ Finset.range (U - j), f a) = ∑ b ∈ Finset.Ico (j + 1) (U + 1), f (U - b) := by
  symm
  rw [← Finset.sum_image (f := f) (g := fun b => U - b)]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext a; simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_range]
    constructor
    · rintro ⟨b, hb, rfl⟩; omega
    · intro ha; exact ⟨U - a, by omega, by omega⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_Ico] at hx hy
    dsimp only at hxy
    omega

/-! ## Step 1: Double-sum variance identity and Cauchy–Schwarz path splitting -/

lemma variance_mul_sum_eq_half_all (z H : ℕ → ℝ) (U : ℕ) (hz : ∀ j ≤ U, 0 ≤ z j) :
    (∑ r ∈ Finset.range (U + 1), z r) *
      variance (fun j : Fin (U + 1) => z j.val) (fun j => H j.val) =
      (∑ a ∈ Finset.range (U + 1), ∑ b ∈ Finset.range (U + 1),
        z a * z b * (H a - H b)^2) / 2 := by
  have hz' : ∀ j : Fin (U + 1), 0 ≤ z j.val := fun j => hz j.val (Nat.lt_succ_iff.mp j.isLt)
  rw [variance_formula _ _ hz']
  have hS : (∑ j : Fin (U + 1), z j.val) = ∑ r ∈ Finset.range (U + 1), z r :=
    Fin.sum_univ_eq_sum_range z (U + 1)
  have hS1 : (∑ j : Fin (U + 1), z j.val * H j.val) =
      ∑ r ∈ Finset.range (U + 1), z r * H r :=
    Fin.sum_univ_eq_sum_range (fun r => z r * H r) (U + 1)
  have hS2 : (∑ j : Fin (U + 1), z j.val * (H j.val)^2) =
      ∑ r ∈ Finset.range (U + 1), z r * (H r)^2 :=
    Fin.sum_univ_eq_sum_range (fun r => z r * (H r)^2) (U + 1)
  rw [hS, hS1, hS2]
  set Z := ∑ r ∈ Finset.range (U + 1), z r
  set M1 := ∑ r ∈ Finset.range (U + 1), z r * H r
  set M2 := ∑ r ∈ Finset.range (U + 1), z r * (H r)^2
  have hexpand : (∑ a ∈ Finset.range (U + 1), ∑ b ∈ Finset.range (U + 1),
      z a * z b * (H a - H b)^2) = 2 * (Z * M2 - M1^2) := by
    have hterm : ∀ a b, z a * z b * (H a - H b)^2 =
        (z a * (H a)^2) * z b + z a * (z b * (H b)^2) - 2 * ((z a * H a) * (z b * H b)) := by
      intro a b; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  rw [hexpand]
  by_cases hZ : Z = 0
  · have hzero : ∀ r ∈ Finset.range (U + 1), z r = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun r hr => hz r (by have := Finset.mem_range.mp hr; omega))).mp hZ
    have hM1 : M1 = 0 := Finset.sum_eq_zero (fun r hr => by simp [hzero r hr])
    simp [hZ, hM1]
  · field_simp [hZ]

lemma variance_mul_sum_eq_lt (z H : ℕ → ℝ) (U : ℕ) (hz : ∀ j ≤ U, 0 ≤ z j) :
    (∑ r ∈ Finset.range (U + 1), z r) *
      variance (fun j : Fin (U + 1) => z j.val) (fun j => H j.val) =
      ∑ a ∈ Finset.range (U + 1), ∑ b ∈ Finset.Ico (a + 1) (U + 1),
        z a * z b * (H a - H b)^2 := by
  rw [variance_mul_sum_eq_half_all z H U hz]
  let f : ℕ → ℕ → ℝ := fun a b => z a * z b * (H a - H b)^2
  have hsymm : ∀ a b, f a b = f b a := fun a b => by dsimp [f]; ring
  have hdiag : ∀ a, f a a = 0 := fun a => by dsimp [f]; ring
  have hsplit : (∑ a ∈ Finset.range (U + 1), ∑ b ∈ Finset.range (U + 1), f a b) =
      (∑ a ∈ Finset.range (U + 1), ∑ b ∈ Finset.range (U + 1), if a < b then f a b else 0) +
      (∑ a ∈ Finset.range (U + 1), ∑ b ∈ Finset.range (U + 1), if b < a then f a b else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, not_lt.mpr h.le]
    · simp [hdiag a]
    · simp [h, not_lt.mpr h.le]
  have hswap : (∑ a ∈ Finset.range (U + 1), ∑ b ∈ Finset.range (U + 1), if b < a then f a b else 0) =
      ∑ a ∈ Finset.range (U + 1), ∑ b ∈ Finset.range (U + 1), if a < b then f a b else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    split_ifs with h
    · exact hsymm b a
    · rfl
  have hico : (∑ a ∈ Finset.range (U + 1), ∑ b ∈ Finset.range (U + 1), if a < b then f a b else 0) =
      ∑ a ∈ Finset.range (U + 1), ∑ b ∈ Finset.Ico (a + 1) (U + 1), f a b := by
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hsplit, hswap, hico]
  ring

lemma pair_sq_le_sum_Ico (H : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    (H a - H b)^2 ≤ ((b - a : ℕ) : ℝ) * ∑ j ∈ Finset.Ico a b, (H j - H (j + 1))^2 := by
  have h := path_square H a (b - a)
  rw [Nat.add_sub_of_le hab] at h
  have hsum : (∑ j ∈ Finset.range (b - a), (H (a + j) - H (a + j + 1))^2) =
      ∑ j ∈ Finset.Ico a b, (H j - H (j + 1))^2 := by
    rw [← Finset.sum_image (f := fun j => (H j - H (j + 1))^2)
      (g := fun j => a + j) (fun _ _ _ _ h => Nat.add_left_cancel h)]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩; omega
    · intro ⟨hax, hxb⟩; exact ⟨x - a, by omega, by omega⟩
  rwa [hsum] at h

/-- Swap the double sum over pairs `(a, b)` with the edge index `j ∈ [a, b)`. -/
lemma variance_mul_sum_le_edge_weighted (z H : ℕ → ℝ) (U : ℕ) (hz : ∀ j ≤ U, 0 ≤ z j) :
    (∑ r ∈ Finset.range (U + 1), z r) *
      variance (fun j : Fin (U + 1) => z j.val) (fun j => H j.val) ≤
      ∑ j ∈ Finset.range U,
        (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
          z a * z b * ((b - a : ℕ) : ℝ)) * (H j - H (j + 1))^2 := by
  rw [variance_mul_sum_eq_lt z H U hz]
  calc
    _ ≤ ∑ a ∈ Finset.range (U + 1), ∑ b ∈ Finset.Ico (a + 1) (U + 1),
          z a * z b * (((b - a : ℕ) : ℝ) * ∑ j ∈ Finset.Ico a b, (H j - H (j + 1))^2) := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      have haU : a ≤ U := by have := Finset.mem_range.mp ha; omega
      have hbU : b ≤ U := by have := (Finset.mem_Ico.mp hb).2; omega
      have hab : a ≤ b := by have := (Finset.mem_Ico.mp hb).1; omega
      exact mul_le_mul_of_nonneg_left (pair_sq_le_sum_Ico H a b hab)
        (mul_nonneg (hz a haU) (hz b hbU))
    _ = ∑ a ∈ Finset.range (U + 1), ∑ b ∈ Finset.Ico (a + 1) (U + 1),
          ∑ j ∈ Finset.range U,
            if a ≤ j ∧ j < b then z a * z b * ((b - a : ℕ) : ℝ) * (H j - H (j + 1))^2 else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b hb
      have hbU : b ≤ U := by have := (Finset.mem_Ico.mp hb).2; omega
      rw [← Finset.sum_filter, ← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext j
      simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
      omega
    _ = ∑ j ∈ Finset.range U,
          (∑ a ∈ Finset.range (U + 1), ∑ b ∈ Finset.Ico (a + 1) (U + 1),
            if a ≤ j ∧ j < b then z a * z b * ((b - a : ℕ) : ℝ) * (H j - H (j + 1))^2 else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjU : j < U := Finset.mem_range.mp hj
      rw [Finset.sum_mul]
      have h1 : ∀ a ∈ Finset.range (U + 1),
          (∑ b ∈ Finset.Ico (a + 1) (U + 1),
            if a ≤ j ∧ j < b then z a * z b * ((b - a : ℕ) : ℝ) * (H j - H (j + 1))^2 else 0) =
          if a < j + 1 then
            (∑ b ∈ Finset.Ico (j + 1) (U + 1), z a * z b * ((b - a : ℕ) : ℝ)) * (H j - H (j + 1))^2
          else 0 := by
        intro a _
        by_cases haj : a < j + 1
        · rw [if_pos haj, Finset.sum_mul, ← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext b
          simp only [Finset.mem_filter, Finset.mem_Ico]
          omega
        · rw [if_neg haj]
          apply Finset.sum_eq_zero
          intro b _
          rw [if_neg (by omega)]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      omega

/-! ## Step 2: Weighted Chebyshev and reduction from log-concave to geometric sequences -/

lemma weighted_chebyshev_anti {n : ℕ} (g u f : ℕ → ℝ)
    (hg : ∀ i < n, 0 ≤ g i)
    (hu : ∀ i j, i ≤ j → j < n → u i ≤ u j)
    (hf : ∀ i j, i ≤ j → j < n → f j ≤ f i) :
    (∑ i ∈ Finset.range n, u i * g i * f i) * (∑ i ∈ Finset.range n, g i) ≤
      (∑ i ∈ Finset.range n, u i * g i) * (∑ i ∈ Finset.range n, g i * f i) := by
  have hdiff : 2 * ((∑ i ∈ Finset.range n, u i * g i) * (∑ i ∈ Finset.range n, g i * f i) -
      (∑ i ∈ Finset.range n, u i * g i * f i) * (∑ i ∈ Finset.range n, g i)) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, g i * g j * (u i - u j) * (f j - f i) := by
    have hterm : ∀ i j, g i * g j * (u i - u j) * (f j - f i) =
        (u i * g i) * (g j * f j) + (g i * f i) * (u j * g j) -
        (u i * g i * f i) * g j - g i * (u j * g j * f j) := by
      intro i j; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  have hnonneg : 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      g i * g j * (u i - u j) * (f j - f i) := by
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hgg : 0 ≤ g i * g j := mul_nonneg (hg i hi') (hg j hj')
    rcases le_total i j with hij | hji
    · have h1 : u i - u j ≤ 0 := sub_nonpos.mpr (hu i j hij hj')
      have h2 : f j - f i ≤ 0 := sub_nonpos.mpr (hf i j hij hj')
      have hprod : 0 ≤ (u i - u j) * (f j - f i) := mul_nonneg_of_nonpos_of_nonpos h1 h2
      simpa only [mul_assoc] using mul_nonneg hgg hprod
    · have h1 : 0 ≤ u i - u j := sub_nonneg.mpr (hu j i hji hi')
      have h2 : 0 ≤ f j - f i := sub_nonneg.mpr (hf j i hji hi')
      have hprod : 0 ≤ (u i - u j) * (f j - f i) := mul_nonneg h1 h2
      simpa only [mul_assoc] using mul_nonneg hgg hprod
  linarith

lemma logConcave_left_step (z : ℕ → ℝ) (U j : ℕ)
    (hz : ∀ k ≤ U, 0 ≤ z k)
    (hmin : ∀ a k b, a ≤ k → k ≤ b → b ≤ U → min (z a) (z b) ≤ z k)
    (hlc : ∀ k, k + 2 ≤ U → z k * z (k + 2) ≤ (z (k + 1))^2)
    (hj : j < U) (hzj : 0 < z j) :
    ∀ d ≤ j, z (j - d) * (z (j + 1) / z j) ≤ z (j - d + 1) := by
  intro d hd
  induction d with
  | zero =>
    simp only [Nat.sub_zero]
    rw [mul_div_cancel₀ _ (ne_of_gt hzj)]
  | succ d ih =>
    have hd' : d ≤ j := by omega
    have hprev := ih hd'
    set k := j - (d + 1)
    have hk1 : j - d = k + 1 := by omega
    have hk2 : j - d + 1 = k + 2 := by omega
    rw [hk2, hk1] at hprev
    by_cases hzk1 : z (k + 1) = 0
    · have hzk0 : z k = 0 := by
        by_contra hne
        have hpos : 0 < z k := lt_of_le_of_ne (hz k (by omega)) (Ne.symm hne)
        have hm := hmin k (k + 1) j (by omega) (by omega) (by omega)
        rw [hzk1] at hm
        have : 0 < min (z k) (z j) := lt_min hpos hzj
        linarith
      simp only [hzk0, hzk1, zero_mul, le_refl]
    · have hzk1_pos : 0 < z (k + 1) := lt_of_le_of_ne (hz (k + 1) (by omega)) (Ne.symm hzk1)
      have hlc_k := hlc k (by omega)
      have h1 : z k * (z (j + 1) / z j) * z (k + 1) ≤ (z (k + 1))^2 := by
        calc
          z k * (z (j + 1) / z j) * z (k + 1) = z k * (z (k + 1) * (z (j + 1) / z j)) := by ring
          _ ≤ z k * z (k + 2) := mul_le_mul_of_nonneg_left hprev (hz k (by omega))
          _ ≤ (z (k + 1))^2 := hlc_k
      nlinarith

lemma logConcave_right_step (z : ℕ → ℝ) (U j : ℕ)
    (hz : ∀ k ≤ U, 0 ≤ z k)
    (hmin : ∀ a k b, a ≤ k → k ≤ b → b ≤ U → min (z a) (z b) ≤ z k)
    (hlc : ∀ k, k + 2 ≤ U → z k * z (k + 2) ≤ (z (k + 1))^2)
    (hj : j < U) (hzj : 0 < z j) :
    ∀ d, j + d < U → z (j + d + 1) ≤ z (j + d) * (z (j + 1) / z j) := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.add_zero]
    rw [mul_div_cancel₀ _ (ne_of_gt hzj)]
  | succ d ih =>
    intro hlt
    have hprev := ih (by omega)
    by_cases hzcur : z (j + d + 1) = 0
    · have hznext : z (j + d + 2) = 0 := by
        by_contra hne
        have hpos : 0 < z (j + d + 2) := lt_of_le_of_ne (hz (j + d + 2) (by omega)) (Ne.symm hne)
        have hm := hmin j (j + d + 1) (j + d + 2) (by omega) (by omega) (by omega)
        rw [hzcur] at hm
        have : 0 < min (z j) (z (j + d + 2)) := lt_min hzj hpos
        linarith
      simp only [show j + (d + 1) + 1 = j + d + 2 by omega, show j + (d + 1) = j + d + 1 by omega,
        hzcur, hznext, zero_mul, le_refl]
    · have hcur_pos : 0 < z (j + d + 1) := lt_of_le_of_ne (hz (j + d + 1) (by omega)) (Ne.symm hzcur)
      have hzprev_pos : 0 < z (j + d) := by
        by_contra hle
        have hzprev0 : z (j + d) = 0 := le_antisymm (le_of_not_gt hle) (hz (j + d) (by omega))
        rw [hzprev0, zero_mul] at hprev
        linarith
      have hlc_d := hlc (j + d) (by omega)
      have h1 : z (j + d) * z (j + d + 2) ≤ (z (j + d + 1))^2 := hlc_d
      have h2 : z (j + d) * z (j + d + 2) ≤ z (j + d + 1) * (z (j + d) * (z (j + 1) / z j)) := by
        calc
          _ ≤ z (j + d + 1) * z (j + d + 1) := by simpa only [sq] using h1
          _ ≤ z (j + d + 1) * (z (j + d) * (z (j + 1) / z j)) :=
            mul_le_mul_of_nonneg_left hprev hcur_pos.le
      have h3 : z (j + d) * z (j + d + 2) ≤ z (j + d) * (z (j + d + 1) * (z (j + 1) / z j)) := by
        linarith
      have h4 := le_of_mul_le_mul_left h3 hzprev_pos
      simpa only [show j + (d + 1) + 1 = j + d + 2 by omega,
        show j + (d + 1) = j + d + 1 by omega] using h4

/-- Reduction of the edge weight `(L1*R0 + L0*R1)/(L0 + R0)` for any log-concave `z`
(with `0 < z j ≤ z (j+1)`) to the pure geometric sequence `g k = q^k` (`q = z(j+1)/z j ≥ 1`). -/
theorem logConcave_edge_le_geom (z : ℕ → ℝ) (U j : ℕ)
    (hz : ∀ k ≤ U, 0 ≤ z k)
    (hmin : ∀ a k b, a ≤ k → k ≤ b → b ≤ U → min (z a) (z b) ≤ z k)
    (hlc : ∀ k, k + 2 ≤ U → z k * z (k + 2) ≤ (z (k + 1))^2)
    (hj : j < U) (hzj : 0 < z j) (hinc : z j ≤ z (j + 1)) :
    let q := z (j + 1) / z j
    (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
      z a * z b * ((b - a : ℕ) : ℝ)) * (∑ t ∈ Finset.range (U + 1), q ^ t) ≤
    z j * (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
      q ^ (a + b - j) * ((b - a : ℕ) : ℝ)) * (∑ r ∈ Finset.range (U + 1), z r) := by
  intro q
  have hq1 : 1 ≤ q := (one_le_div hzj).mpr hinc
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hqj : 0 < q ^ j := pow_pos hq0 j
  -- Define ratio u k = z k / (z j * q^k / q^j) = z k * q^j / (z j * q^k)
  let u : ℕ → ℝ := fun k => z k * q ^ j / (z j * q ^ k)
  have hu_nonneg : ∀ k ≤ U, 0 ≤ u k := fun k hk => by
    dsimp [u]; exact div_nonneg (mul_nonneg (hz k hk) hqj.le) (mul_pos hzj (pow_pos hq0 k)).le
  have hu_eq : ∀ k, z k = (z j / q ^ j) * (u k * q ^ k) := fun k => by
    dsimp [u]
    have hqk : q ^ k ≠ 0 := ne_of_gt (pow_pos hq0 k)
    have hqj' : q ^ j ≠ 0 := ne_of_gt hqj
    have hzj' : z j ≠ 0 := ne_of_gt hzj
    field_simp [hqk, hqj', hzj']
  have hu_j : u j = 1 := by
    dsimp [u]
    have hqj' : q ^ j ≠ 0 := ne_of_gt hqj
    have hzj' : z j ≠ 0 := ne_of_gt hzj
    field_simp [hqj', hzj']
  have hu_j1 : u (j + 1) = 1 := by
    dsimp [u, q]
    have hqj' : (z (j + 1) / z j) ^ j ≠ 0 := ne_of_gt hqj
    have hzj' : z j ≠ 0 := ne_of_gt hzj
    have hzj1' : z (j + 1) ≠ 0 := ne_of_gt (lt_of_lt_of_le hzj hinc)
    rw [pow_succ]
    field_simp [hqj', hzj', hzj1']
  have hu_left_step : ∀ a < j, u a ≤ u (a + 1) := by
    intro a ha
    have hstep := logConcave_left_step z U j hz hmin hlc hj hzj (j - a) (by omega)
    rw [show j - (j - a) = a by omega] at hstep
    dsimp [u]
    rw [div_le_div_iff₀ (mul_pos hzj (pow_pos hq0 a)) (mul_pos hzj (pow_pos hq0 (a + 1)))]
    rw [pow_succ]
    have : z a * q ^ j * (z j * (q ^ a * q)) = (z a * q) * (z j * q ^ j * q ^ a) := by ring
    rw [this]
    have : z (a + 1) * q ^ j * (z j * q ^ a) = z (a + 1) * (z j * q ^ j * q ^ a) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hstep (by positivity)
  have hu_left_mono : ∀ a b, a ≤ b → b < j + 1 → u a ≤ u b := by
    intro a b hab hb
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact le_rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hu_left_step b (by omega))
  have hu_left_le1 : ∀ a < j + 1, u a ≤ 1 := fun a ha => by
    rw [← hu_j]; exact hu_left_mono a j (by omega) (by omega)
  have hu_right_step : ∀ b, j + 1 ≤ b → b < U → u (b + 1) ≤ u b := by
    intro b hjb hbU
    have hstep := logConcave_right_step z U j hz hmin hlc hj hzj (b - j) (by omega)
    rw [show j + (b - j) = b by omega] at hstep
    dsimp [u]
    rw [div_le_div_iff₀ (mul_pos hzj (pow_pos hq0 (b + 1))) (mul_pos hzj (pow_pos hq0 b))]
    rw [pow_succ]
    have : z (b + 1) * q ^ j * (z j * q ^ b) = z (b + 1) * (z j * q ^ j * q ^ b) := by ring
    rw [this]
    have : z b * q ^ j * (z j * (q ^ b * q)) = (z b * q) * (z j * q ^ j * q ^ b) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hstep (by positivity)
  have hu_right_anti : ∀ r s, r ≤ s → s < U - j → u (j + 1 + s) ≤ u (j + 1 + r) := by
    intro r s hrs hs
    induction s with
    | zero =>
      have : r = 0 := by omega
      subst this; exact le_rfl
    | succ s ih =>
      rcases eq_or_lt_of_le hrs with rfl | hlt
      · exact le_rfl
      · exact (hu_right_step (j + 1 + s) (by omega) (by omega)).trans (ih (by omega) (by omega))
  have hu_right_le1 : ∀ r < U - j, u (j + 1 + r) ≤ 1 := fun r hr => by
    rw [← hu_j1]
    simpa only [Nat.add_zero] using hu_right_anti 0 r (Nat.zero_le r) hr
  -- Set up the 8 sums: L0, L1, R0, R1 for z, and G0L, G0L1, GR, GR1 for q^k
  set L0 := ∑ a ∈ Finset.range (j + 1), z a
  set L1 := ∑ a ∈ Finset.range (j + 1), z a * ((j - a : ℕ) : ℝ)
  set R0 := ∑ b ∈ Finset.Ico (j + 1) (U + 1), z b
  set R1 := ∑ b ∈ Finset.Ico (j + 1) (U + 1), z b * ((b - j : ℕ) : ℝ)
  set G0L := ∑ a ∈ Finset.range (j + 1), q ^ a
  set G0L1 := ∑ a ∈ Finset.range (j + 1), q ^ a * ((j - a : ℕ) : ℝ)
  set GR := ∑ b ∈ Finset.Ico (j + 1) (U + 1), q ^ b
  set GR1 := ∑ b ∈ Finset.Ico (j + 1) (U + 1), q ^ b * ((b - j : ℕ) : ℝ)
  have hL0_nonneg : 0 ≤ L0 := Finset.sum_nonneg (fun a ha => hz a (by have := Finset.mem_range.mp ha; omega))
  have hR0_nonneg : 0 ≤ R0 := Finset.sum_nonneg (fun b hb => hz b (by have := (Finset.mem_Ico.mp hb).2; omega))
  have hG0L_pos : 0 < G0L := Finset.sum_pos (fun a _ => pow_pos hq0 a) (by simp)
  have hGR_pos : 0 < GR := Finset.sum_pos (fun b _ => pow_pos hq0 b)
    (Finset.nonempty_Ico.mpr (by omega))
  -- Scale c = z j / q^j > 0
  set c := z j / q ^ j
  have hc_pos : 0 < c := div_pos hzj hqj
  -- Bound 1: L0 ≤ c * G0L and R0 ≤ c * GR
  have hL0_le : L0 ≤ c * G0L := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    rw [hu_eq a]
    have : c * (u a * q ^ a) ≤ c * (1 * q ^ a) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hu_left_le1 a (Finset.mem_range.mp ha)) (pow_pos hq0 a).le)
        hc_pos.le
    linarith
  have hR0_le : R0 ≤ c * GR := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b hb
    have hb1 := (Finset.mem_Ico.mp hb).1
    have hb2 := (Finset.mem_Ico.mp hb).2
    rw [hu_eq b]
    have hule : u b ≤ 1 := by
      have := hu_right_le1 (b - (j + 1)) (by omega)
      rwa [show j + 1 + (b - (j + 1)) = b by omega] at this
    have : c * (u b * q ^ b) ≤ c * (1 * q ^ b) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hule (pow_pos hq0 b).le)
        hc_pos.le
    linarith
  -- Bound 2: Chebyshev on left: L1 * G0L ≤ L0 * G0L1
  have hchebL : L1 * G0L ≤ L0 * G0L1 := by
    have hraw := weighted_chebyshev_anti (n := j + 1) (fun a => q ^ a) u
      (fun a => ((j - a : ℕ) : ℝ))
      (fun a _ => (pow_pos hq0 a).le)
      hu_left_mono
      (fun a b hab _ => by exact_mod_cast Nat.sub_le_sub_left hab j)
    have hL0eq : L0 = c * ∑ a ∈ Finset.range (j + 1), u a * q ^ a := by
      dsimp [L0]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; exact hu_eq a
    have hL1eq : L1 = c * ∑ a ∈ Finset.range (j + 1), u a * q ^ a * ((j - a : ℕ) : ℝ) := by
      dsimp [L1]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      rw [hu_eq a]; ring
    rw [hL0eq, hL1eq]
    calc
      c * (∑ a ∈ Finset.range (j + 1), u a * q ^ a * ((j - a : ℕ) : ℝ)) * G0L
          = c * ((∑ a ∈ Finset.range (j + 1), u a * q ^ a * ((j - a : ℕ) : ℝ)) * G0L) := by ring
      _ ≤ c * ((∑ a ∈ Finset.range (j + 1), u a * q ^ a) * G0L1) :=
        mul_le_mul_of_nonneg_left hraw hc_pos.le
      _ = _ := by ring
  -- Bound 3: Chebyshev on right: R1 * GR ≤ R0 * GR1
  have hchebR : R1 * GR ≤ R0 * GR1 := by
    have hraw := weighted_chebyshev_anti (n := U - j)
      (fun r => q ^ (j + 1 + r))
      (fun r => ((r + 1 : ℕ) : ℝ))
      (fun r => u (j + 1 + r))
      (fun r _ => (pow_pos hq0 _).le)
      (fun r s hrs _ => by exact_mod_cast Nat.add_le_add_right hrs 1)
      hu_right_anti
    have hshift : ∀ f : ℕ → ℝ, (∑ b ∈ Finset.Ico (j + 1) (U + 1), f b) =
        ∑ r ∈ Finset.range (U - j), f (j + 1 + r) := by
      intro f
      rw [← Finset.sum_image (g := fun r => j + 1 + r) (fun _ _ _ _ h => Nat.add_left_cancel h)]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext b
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨b - (j + 1), by omega, by omega⟩
      · rintro ⟨r, hr, rfl⟩; omega
    have hGR_eq : GR = ∑ r ∈ Finset.range (U - j), q ^ (j + 1 + r) := hshift (fun b => q ^ b)
    have hGR1_eq : GR1 = ∑ r ∈ Finset.range (U - j), ((r + 1 : ℕ) : ℝ) * q ^ (j + 1 + r) := by
      dsimp [GR1]; rw [hshift]; apply Finset.sum_congr rfl; intro r _
      rw [show j + 1 + r - j = r + 1 by omega]; ring
    have hR0_eq : R0 = c * ∑ r ∈ Finset.range (U - j), q ^ (j + 1 + r) * u (j + 1 + r) := by
      dsimp [R0]; rw [hshift, Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
      rw [hu_eq (j + 1 + r)]; ring
    have hR1_eq : R1 = c * ∑ r ∈ Finset.range (U - j),
        ((r + 1 : ℕ) : ℝ) * q ^ (j + 1 + r) * u (j + 1 + r) := by
      dsimp [R1]; rw [hshift, Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
      rw [hu_eq (j + 1 + r), show j + 1 + r - j = r + 1 by omega]; ring
    rw [hR0_eq, hR1_eq, hGR_eq, hGR1_eq]
    calc
      c * (∑ r ∈ Finset.range (U - j), ((r + 1 : ℕ) : ℝ) * q ^ (j + 1 + r) * u (j + 1 + r)) *
          (∑ r ∈ Finset.range (U - j), q ^ (j + 1 + r))
          = c * ((∑ r ∈ Finset.range (U - j), ((r + 1 : ℕ) : ℝ) * q ^ (j + 1 + r) * u (j + 1 + r)) *
              (∑ r ∈ Finset.range (U - j), q ^ (j + 1 + r))) := by ring
      _ ≤ c * ((∑ r ∈ Finset.range (U - j), ((r + 1 : ℕ) : ℝ) * q ^ (j + 1 + r)) *
              (∑ r ∈ Finset.range (U - j), q ^ (j + 1 + r) * u (j + 1 + r))) :=
        mul_le_mul_of_nonneg_left hraw hc_pos.le
      _ = _ := by ring
  -- Combine into (L1*R0 + L0*R1) * (G0L + GR) ≤ c * (G0L1*GR + G0L*GR1) * (L0 + R0)
  have hcomb : (L1 * R0 + L0 * R1) * (G0L + GR) ≤ c * (G0L1 * GR + G0L * GR1) * (L0 + R0) := by
    have hstep1 : (L1 * R0 + L0 * R1) * (G0L * GR) ≤ L0 * R0 * (G0L1 * GR + G0L * GR1) := by
      have h1 : L1 * R0 * (G0L * GR) ≤ L0 * R0 * (G0L1 * GR) := by
        have := mul_le_mul_of_nonneg_right hchebL (mul_nonneg hR0_nonneg hGR_pos.le)
        linarith
      have h2 : L0 * R1 * (G0L * GR) ≤ L0 * R0 * (G0L * GR1) := by
        have := mul_le_mul_of_nonneg_right hchebR (mul_nonneg hL0_nonneg hG0L_pos.le)
        linarith
      linarith
    have hstep2 : L0 * R0 * (G0L + GR) ≤ c * (G0L * GR) * (L0 + R0) := by
      have h1 : L0 * R0 * G0L ≤ c * G0L * GR * L0 := by
        have := mul_le_mul_of_nonneg_right hR0_le (mul_nonneg hL0_nonneg hG0L_pos.le)
        linarith
      have h2 : L0 * R0 * GR ≤ c * G0L * GR * R0 := by
        have := mul_le_mul_of_nonneg_right hL0_le (mul_nonneg hR0_nonneg hGR_pos.le)
        linarith
      linarith
    have hG1_nonneg : 0 ≤ G0L1 * GR + G0L * GR1 := by
      have hG0L1 : 0 ≤ G0L1 := Finset.sum_nonneg (fun a _ => by positivity)
      have hGR1 : 0 ≤ GR1 := Finset.sum_nonneg (fun b _ => by positivity)
      exact add_nonneg (mul_nonneg hG0L1 hGR_pos.le) (mul_nonneg hG0L_pos.le hGR1)
    have hmul : (L1 * R0 + L0 * R1) * (G0L + GR) * (G0L * GR) ≤
        c * (G0L1 * GR + G0L * GR1) * (L0 + R0) * (G0L * GR) := by
      calc
        (L1 * R0 + L0 * R1) * (G0L + GR) * (G0L * GR)
            = ((L1 * R0 + L0 * R1) * (G0L * GR)) * (G0L + GR) := by ring
        _ ≤ (L0 * R0 * (G0L1 * GR + G0L * GR1)) * (G0L + GR) :=
          mul_le_mul_of_nonneg_right hstep1 (add_pos hG0L_pos hGR_pos).le
        _ = (L0 * R0 * (G0L + GR)) * (G0L1 * GR + G0L * GR1) := by ring
        _ ≤ (c * (G0L * GR) * (L0 + R0)) * (G0L1 * GR + G0L * GR1) :=
          mul_le_mul_of_nonneg_right hstep2 hG1_nonneg
        _ = _ := by ring
    exact le_of_mul_le_mul_right hmul (mul_pos hG0L_pos hGR_pos)
  -- Identify the sums with the goal
  have hZ_eq : (∑ r ∈ Finset.range (U + 1), z r) = L0 + R0 := by
    dsimp [L0, R0]
    rw [← Finset.sum_union]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range] at hx1; simp only [Finset.mem_Ico] at hx2; omega
  have hG_eq : (∑ t ∈ Finset.range (U + 1), q ^ t) = G0L + GR := by
    dsimp [G0L, GR]
    rw [← Finset.sum_union]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range] at hx1; simp only [Finset.mem_Ico] at hx2; omega
  have hLHS_eq : (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
      z a * z b * ((b - a : ℕ) : ℝ)) = L1 * R0 + L0 * R1 := by
    dsimp [L0, L1, R0, R1]
    have hsplit : ∀ a ∈ Finset.range (j + 1), ∀ b ∈ Finset.Ico (j + 1) (U + 1),
        z a * z b * ((b - a : ℕ) : ℝ) =
        (z a * ((j - a : ℕ) : ℝ)) * z b + z a * (z b * ((b - j : ℕ) : ℝ)) := by
      intro a ha b hb
      have ha' := Finset.mem_range.mp ha
      have hb' := (Finset.mem_Ico.mp hb).1
      have hba : ((b - a : ℕ) : ℝ) = ((j - a : ℕ) : ℝ) + ((b - j : ℕ) : ℝ) := by
        exact_mod_cast (show b - a = (j - a) + (b - j) by omega)
      rw [hba]; ring
    trans (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
      ((z a * ((j - a : ℕ) : ℝ)) * z b + z a * (z b * ((b - j : ℕ) : ℝ))))
    · apply Finset.sum_congr rfl; intro a ha; apply Finset.sum_congr rfl; intro b hb
      exact hsplit a ha b hb
    · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hRHS_eq : c * (G0L1 * GR + G0L * GR1) =
      z j * ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
        q ^ (a + b - j) * ((b - a : ℕ) : ℝ) := by
    have hG1 : G0L1 * GR + G0L * GR1 =
        ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
          q ^ (a + b) * ((b - a : ℕ) : ℝ) := by
      dsimp [G0L, G0L1, GR, GR1]
      have hsplit : ∀ a ∈ Finset.range (j + 1), ∀ b ∈ Finset.Ico (j + 1) (U + 1),
          q ^ (a + b) * ((b - a : ℕ) : ℝ) =
          (q ^ a * ((j - a : ℕ) : ℝ)) * q ^ b + q ^ a * (q ^ b * ((b - j : ℕ) : ℝ)) := by
        intro a ha b hb
        have ha' := Finset.mem_range.mp ha
        have hb' := (Finset.mem_Ico.mp hb).1
        have hba : ((b - a : ℕ) : ℝ) = ((j - a : ℕ) : ℝ) + ((b - j : ℕ) : ℝ) := by
          exact_mod_cast (show b - a = (j - a) + (b - j) by omega)
        rw [hba, pow_add]; ring
      symm
      trans (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
        ((q ^ a * ((j - a : ℕ) : ℝ)) * q ^ b + q ^ a * (q ^ b * ((b - j : ℕ) : ℝ))))
      · apply Finset.sum_congr rfl; intro a ha; apply Finset.sum_congr rfl; intro b hb
        exact hsplit a ha b hb
      · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hG1]
    dsimp [c]
    rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt hqj)]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b hb
    have hb' := (Finset.mem_Ico.mp hb).1
    have hpow : q ^ (a + b - j) * q ^ j = q ^ (a + b) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    calc
      q ^ (a + b) * ((b - a : ℕ) : ℝ) = (q ^ (a + b - j) * q ^ j) * ((b - a : ℕ) : ℝ) := by rw [hpow]
      _ = _ := by ring
  rw [hLHS_eq, hG_eq, hZ_eq, ← hRHS_eq]
  exact hcomb

/-! ## Step 3: 2nd-order Abel identity and exact 1-breakpoint tent polynomial bound -/

/-- Second-order discrete Taylor / Abel expansion of `q^t` in terms of `1`, `t`, and `max(0, t - m)`. -/
lemma pow_abel_expansion (q : ℝ) (U t : ℕ) (ht : t ≤ U) :
    q ^ t = 1 + (q - 1) * (t : ℝ) +
      ∑ m ∈ Finset.Ico 1 U, q ^ (m - 1) * (q - 1)^2 * ((t - m : ℕ) : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have iht := ih (by omega)
    have hdiff : (∑ m ∈ Finset.Ico 1 U, q ^ (m - 1) * (q - 1)^2 * (((t + 1 - m : ℕ) : ℝ) - ((t - m : ℕ) : ℝ))) =
        (q - 1) * (q ^ t - 1) := by
      have h1 : ∀ m ∈ Finset.Ico 1 U,
          q ^ (m - 1) * (q - 1)^2 * (((t + 1 - m : ℕ) : ℝ) - ((t - m : ℕ) : ℝ)) =
          if m < t + 1 then q ^ (m - 1) * (q - 1)^2 else 0 := by
        intro m hm
        have hm1 := (Finset.mem_Ico.mp hm).1
        by_cases hmt : m < t + 1
        · rw [if_pos hmt]
          have hsub : ((t + 1 - m : ℕ) : ℝ) - ((t - m : ℕ) : ℝ) = 1 := by
            have : t + 1 - m = (t - m) + 1 := by omega
            rw [this]; push_cast; ring
          rw [hsub, mul_one]
        · rw [if_neg hmt]
          have h1 : t + 1 - m = 0 := by omega
          have h2 : t - m = 0 := by omega
          simp [h1, h2]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      have hfilt : (Finset.Ico 1 U).filter (fun m => m < t + 1) = Finset.Ico 1 (t + 1) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      rw [hfilt]
      have hshift : (∑ m ∈ Finset.Ico 1 (t + 1), q ^ (m - 1) * (q - 1)^2) =
          ∑ k ∈ Finset.range t, q ^ k * (q - 1)^2 := by
        rw [sum_Ico_eq_range_add]
        simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
      rw [hshift, ← Finset.sum_mul]
      have hgeom : (∑ k ∈ Finset.range t, q ^ k) * (q - 1) = q ^ t - 1 := by
        have := geom_sum_mul q t
        linarith
      calc
        (∑ k ∈ Finset.range t, q ^ k) * (q - 1)^2 = ((∑ k ∈ Finset.range t, q ^ k) * (q - 1)) * (q - 1) := by ring
        _ = (q ^ t - 1) * (q - 1) := by rw [hgeom]
        _ = (q - 1) * (q ^ t - 1) := by ring
    have hsum_sub : (∑ m ∈ Finset.Ico 1 U, q ^ (m - 1) * (q - 1)^2 * ((t + 1 - m : ℕ) : ℝ)) -
        (∑ m ∈ Finset.Ico 1 U, q ^ (m - 1) * (q - 1)^2 * ((t - m : ℕ) : ℝ)) =
        (q - 1) * (q ^ t - 1) := by
      rw [← Finset.sum_sub_distrib]
      convert hdiff using 1
      apply Finset.sum_congr rfl; intro m _; ring
    rw [pow_succ, show ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 by push_cast; ring]
    linarith

lemma sum_sub_range (U m : ℕ) (hm : m ≤ U) :
    (∑ t ∈ Finset.range (U + 1), ((t - m : ℕ) : ℝ)) =
      ((U - m : ℕ) : ℝ) * (((U - m : ℕ) : ℝ) + 1) / 2 := by
  have h1 : (∑ t ∈ Finset.range (U + 1), ((t - m : ℕ) : ℝ)) =
      ∑ k ∈ Finset.range (U - m + 1), (k : ℝ) := by
    have hfilt : ∀ t ∈ Finset.range (U + 1), ((t - m : ℕ) : ℝ) = if m ≤ t then ((t - m : ℕ) : ℝ) else 0 := by
      intro t _
      split_ifs with h
      · rfl
      · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    rw [Finset.sum_congr rfl hfilt, ← Finset.sum_filter]
    have hico : (Finset.range (U + 1)).filter (fun t => m ≤ t) = Finset.Ico m (U + 1) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hico, sum_Ico_eq_range_add]
    have hlen : U + 1 - m = U - m + 1 := by omega
    rw [hlen]
    apply Finset.sum_congr rfl; intro k _; simp
  rw [h1]
  induction (U - m) with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The 1-breakpoint inner sum identity: summing `(R + x - w)` over `0 ≤ x < L, 0 ≤ w < R`
with `x + w = v` equals `R * (v + 1)` if `v < L` and `L * (L + R - 1 - v)` if `v ≥ L`. -/
lemma inner_tent_sum (L R v : ℕ) (hL : 1 ≤ L) (hR : 1 ≤ R) (hv : v < L + R) :
    (∑ x ∈ Finset.range L, ∑ w ∈ Finset.range R,
      if x + w = v then ((R + x - w : ℕ) : ℝ) else 0) =
      if v < L then (R : ℝ) * ((v : ℝ) + 1) else (L : ℝ) * ((L : ℝ) + (R : ℝ) - 1 - (v : ℝ)) := by
  have hinner : ∀ x ∈ Finset.range L,
      (∑ w ∈ Finset.range R, if x + w = v then ((R + x - w : ℕ) : ℝ) else 0) =
      if v - (R - 1) ≤ x ∧ x ≤ v then (R : ℝ) + 2 * (x : ℝ) - (v : ℝ) else 0 := by
    intro x _
    by_cases hcond : v - (R - 1) ≤ x ∧ x ≤ v
    · rw [if_pos hcond]
      have huniq : Finset.filter (fun w => x + w = v) (Finset.range R) = {v - x} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · intro ⟨_, hxw⟩; omega
        · rintro rfl; constructor <;> omega
      rw [← Finset.sum_filter, huniq, Finset.sum_singleton]
      have hsub : ((R + x - (v - x) : ℕ) : ℝ) = (R : ℝ) + 2 * (x : ℝ) - (v : ℝ) := by
        have hnat : R + x - (v - x) + v = R + 2 * x := by omega
        have hR' : ((R + x - (v - x) : ℕ) : ℝ) + (v : ℝ) = (R : ℝ) + 2 * (x : ℝ) := by
          exact_mod_cast hnat
        linarith
      exact hsub
    · rw [if_neg hcond]
      apply Finset.sum_eq_zero
      intro w hw
      have hwR := Finset.mem_range.mp hw
      rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  have hap : ∀ A B : ℕ, A ≤ B + 1 → ∀ c : ℝ,
      (∑ x ∈ Finset.Ico A (B + 1), (c + 2 * (x : ℝ))) =
        ((B + 1 - A : ℕ) : ℝ) * (c + (A : ℝ) + (B : ℝ)) := by
    intro A B hAB c
    rw [sum_Ico_eq_range_add]
    have hsumk : ∀ n : ℕ, (∑ k ∈ Finset.range n, (c + 2 * ((A + k : ℕ) : ℝ))) =
        (n : ℝ) * (c + 2 * (A : ℝ) + (n : ℝ) - 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    rw [hsumk]
    have hcast : ((B + 1 - A : ℕ) : ℝ) = (B : ℝ) + 1 - (A : ℝ) := by
      have hnat : (B + 1 - A) + A = B + 1 := by omega
      have hR' : ((B + 1 - A : ℕ) : ℝ) + (A : ℝ) = (B : ℝ) + 1 := by exact_mod_cast hnat
      linarith
    rw [hcast]
    ring
  have hfilt : (Finset.range L).filter (fun x => v - (R - 1) ≤ x ∧ x ≤ v) =
      Finset.Ico (v - (R - 1)) (min (L - 1) v + 1) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hfilt]
  have hle : v - (R - 1) ≤ min (L - 1) v + 1 := by omega
  have hsum := hap (v - (R - 1)) (min (L - 1) v) hle ((R : ℝ) - (v : ℝ))
  have hconv : (∑ x ∈ Finset.Ico (v - (R - 1)) (min (L - 1) v + 1),
      ((R : ℝ) + 2 * (x : ℝ) - (v : ℝ))) =
      ∑ x ∈ Finset.Ico (v - (R - 1)) (min (L - 1) v + 1),
        (((R : ℝ) - (v : ℝ)) + 2 * (x : ℝ)) := by
    apply Finset.sum_congr rfl; intro x _; ring
  rw [hconv, hsum]
  by_cases hvL : v < L
  · rw [if_pos hvL]
    have hmin : min (L - 1) v = v := by omega
    rw [hmin]
    by_cases hvR : v < R
    · have hsub0 : v - (R - 1) = 0 := by omega
      rw [hsub0]; simp; ring
    · have h1 : v + 1 - (v - (R - 1)) = R := by omega
      have h2 : ((v - (R - 1) : ℕ) : ℝ) = (v : ℝ) - (R : ℝ) + 1 := by
        have hnat : (v - (R - 1)) + R = v + 1 := by omega
        have hR' : ((v - (R - 1) : ℕ) : ℝ) + (R : ℝ) = (v : ℝ) + 1 := by exact_mod_cast hnat
        linarith
      rw [h1, h2]; ring
  · rw [if_neg hvL]
    have hmin : min (L - 1) v = L - 1 := by omega
    rw [hmin]
    have hL1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      have : (L - 1) + 1 = L := by omega
      have hR' : ((L - 1 : ℕ) : ℝ) + 1 = (L : ℝ) := by exact_mod_cast this
      linarith
    by_cases hvR : v < R
    · have hsub0 : v - (R - 1) = 0 := by omega
      have hlen : L - 1 + 1 - 0 = L := by omega
      rw [hsub0, hlen, hL1]; push_cast; ring
    · have h1 : ((L - 1 + 1 - (v - (R - 1)) : ℕ) : ℝ) = (L : ℝ) + (R : ℝ) - 1 - (v : ℝ) := by
        have hnat : (L - 1 + 1 - (v - (R - 1))) + v + 1 = L + R := by omega
        have hR' : ((L - 1 + 1 - (v - (R - 1)) : ℕ) : ℝ) + (v : ℝ) + 1 = (L : ℝ) + (R : ℝ) := by
          exact_mod_cast hnat
        linarith
      have h2 : ((v - (R - 1) : ℕ) : ℝ) = (v : ℝ) - (R : ℝ) + 1 := by
        have hnat : (v - (R - 1)) + R = v + 1 := by omega
        have hR' : ((v - (R - 1) : ℕ) : ℝ) + (R : ℝ) = (v : ℝ) + 1 := by exact_mod_cast hnat
        linarith
      rw [h1, h2, hL1]; ring

/-- Exact 1-breakpoint tent formula for the hinge sum `H(U, j, m)`. -/
lemma hinge_eq_tent (U j m : ℕ) (hj : j < U) (hm : m < U) :
    (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
      ((b - a : ℕ) : ℝ) * ((a + b - j - m : ℕ) : ℝ)) =
      ∑ v ∈ Finset.range (U - m),
        ((U - m - v : ℕ) : ℝ) *
          (if v < j + 1 then ((U - j : ℕ) : ℝ) * ((v : ℝ) + 1)
           else ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + ((U - j : ℕ) : ℝ) - 1 - (v : ℝ))) := by
  set L := j + 1
  set R := U - j
  set K := U - m
  -- Reindex a = j - x (x ∈ range L) and b = U - w (w ∈ range R)
  have hreindex : (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
      ((b - a : ℕ) : ℝ) * ((a + b - j - m : ℕ) : ℝ)) =
      ∑ x ∈ Finset.range L, ∑ w ∈ Finset.range R,
        ((R + x - w : ℕ) : ℝ) * ((K - (x + w) : ℕ) : ℝ) := by
    rw [sum_range_eq_rev j]
    apply Finset.sum_congr rfl
    intro x hx
    rw [sum_Ico_eq_range_sub j U (le_of_lt hj)]
    apply Finset.sum_congr rfl
    intro w hw
    have hx' := Finset.mem_range.mp hx
    have hw' := Finset.mem_range.mp hw
    have h1 : U - w - (j - x) = R + x - w := by omega
    have h2 : (j - x) + (U - w) - j - m = K - (x + w) := by omega
    rw [h1, h2]
  rw [hreindex]
  -- Group by v = x + w ∈ range K
  have hgroup : (∑ x ∈ Finset.range L, ∑ w ∈ Finset.range R,
      ((R + x - w : ℕ) : ℝ) * ((K - (x + w) : ℕ) : ℝ)) =
      ∑ v ∈ Finset.range K, ((K - v : ℕ) : ℝ) *
        (∑ x ∈ Finset.range L, ∑ w ∈ Finset.range R,
          if x + w = v then ((R + x - w : ℕ) : ℝ) else 0) := by
    have h1 : ∀ x ∈ Finset.range L, ∀ w ∈ Finset.range R,
        ((R + x - w : ℕ) : ℝ) * ((K - (x + w) : ℕ) : ℝ) =
        ∑ v ∈ Finset.range K,
          if x + w = v then ((K - v : ℕ) : ℝ) * ((R + x - w : ℕ) : ℝ) else 0 := by
      intro x _ w _
      by_cases hlt : x + w < K
      · rw [Finset.sum_ite_eq (Finset.range K) (x + w), if_pos (Finset.mem_range.mpr hlt), mul_comm]
      · have h0 : K - (x + w) = 0 := by omega
        rw [h0]; simp only [Nat.cast_zero, mul_zero]
        symm
        apply Finset.sum_eq_zero
        intro v hv
        rw [if_neg (by have := Finset.mem_range.mp hv; omega)]
    calc
      _ = ∑ x ∈ Finset.range L, ∑ w ∈ Finset.range R, ∑ v ∈ Finset.range K,
            if x + w = v then ((K - v : ℕ) : ℝ) * ((R + x - w : ℕ) : ℝ) else 0 := by
        apply Finset.sum_congr rfl; intro x hx; apply Finset.sum_congr rfl; intro w hw
        exact h1 x hx w hw
      _ = ∑ x ∈ Finset.range L, ∑ v ∈ Finset.range K, ∑ w ∈ Finset.range R,
            if x + w = v then ((K - v : ℕ) : ℝ) * ((R + x - w : ℕ) : ℝ) else 0 := by
        apply Finset.sum_congr rfl; intro x _
        exact Finset.sum_comm
      _ = ∑ v ∈ Finset.range K, ∑ x ∈ Finset.range L, ∑ w ∈ Finset.range R,
            if x + w = v then ((K - v : ℕ) : ℝ) * ((R + x - w : ℕ) : ℝ) else 0 :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl; intro v _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro w _
        split_ifs <;> ring
  rw [hgroup]
  apply Finset.sum_congr rfl
  intro v hv
  have hv' : v < L + R := by have := Finset.mem_range.mp hv; omega
  rw [inner_tent_sum L R v (by omega) (by omega) hv']

/-! ## Step 4: Closed-form algebraic certificates for `c = 161/1250`, `d = 3/4` -/

lemma sum_linear_tent (K : ℕ) :
    (∑ v ∈ Finset.range K, ((K - v : ℕ) : ℝ) * ((v : ℝ) + 1)) =
      (K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2) / 6 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hsplit : (∑ v ∈ Finset.range K, ((K + 1 - v : ℕ) : ℝ) * ((v : ℝ) + 1)) =
        (∑ v ∈ Finset.range K, ((K - v : ℕ) : ℝ) * ((v : ℝ) + 1)) +
        (∑ v ∈ Finset.range K, ((v : ℝ) + 1)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v hv
      have hvK := Finset.mem_range.mp hv
      have : ((K + 1 - v : ℕ) : ℝ) = ((K - v : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show K + 1 - v = (K - v) + 1 by omega)
      rw [this]; ring
    have hlin : ∀ n : ℕ, (∑ v ∈ Finset.range n, ((v : ℝ) + 1)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn => rw [Finset.sum_range_succ, ihn]; push_cast; ring
    rw [hsplit, ih, hlin K]
    simp only [Nat.add_sub_cancel_left]
    push_cast
    ring

lemma sum_tail_tent (R p : ℕ) :
    (∑ u ∈ Finset.range p, ((p - u : ℕ) : ℝ) * ((R : ℝ) - 1 - (u : ℝ))) =
      ((R : ℝ) - 1) * (p : ℝ) * ((p : ℝ) + 1) / 2 -
        (p : ℝ) * ((p : ℝ) - 1) * ((p : ℝ) + 1) / 6 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ]
    have hsplit : (∑ u ∈ Finset.range p, ((p + 1 - u : ℕ) : ℝ) * ((R : ℝ) - 1 - (u : ℝ))) =
        (∑ u ∈ Finset.range p, ((p - u : ℕ) : ℝ) * ((R : ℝ) - 1 - (u : ℝ))) +
        (∑ u ∈ Finset.range p, ((R : ℝ) - 1 - (u : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u hu
      have hup := Finset.mem_range.mp hu
      have : ((p + 1 - u : ℕ) : ℝ) = ((p - u : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show p + 1 - u = (p - u) + 1 by omega)
      rw [this]; ring
    have hlin : ∀ n : ℕ, (∑ u ∈ Finset.range n, ((R : ℝ) - 1 - (u : ℝ))) =
        (n : ℝ) * ((R : ℝ) - 1) - (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn => rw [Finset.sum_range_succ, ihn]; push_cast; ring
    rw [hsplit, ih, hlin p]
    simp only [Nat.add_sub_cancel_left]
    push_cast
    ring

/-- The degree-5 homogeneous SOS certificate for `c = 161/1250` using `(33*L - 26*p)^2`. -/
lemma p6_nonneg (L p : ℝ) (hL : 0 ≤ L) (hp : 0 ≤ p) :
    let c : ℝ := 161 / 1250
    let s := L + p
    0 ≤ 12 * c * s^2 * (3 * c * s^4 - s^3 * p + s * p^3) - ((6 * c - 1) * s^3 + p^3)^2 := by
  dsimp only
  have hid : 12 * ((161 : ℝ) / 1250) * (L + p)^2 *
      (3 * (161 / 1250) * (L + p)^4 - (L + p)^3 * p + (L + p) * p^3) -
      ((6 * (161 / 1250) - 1) * (L + p)^3 + p^3)^2 =
      L * ((33 * L - 26 * p)^2 *
        ((31 : ℝ) / 61875 * L^3 + 4852 / 2041875 * L^2 * p +
          86521 / 22460625 * L * p^2 + 5022794 / 2223601875 * p^3) +
        2191 / 13476375 * L * p^4 + 41390314 / 2223601875 * p^5) := by ring
  rw [hid]
  positivity

/-- The homogeneous degree-4 inequality for `c = 161/1250`. -/
lemma h4_nonneg (L p q : ℝ) (hL : 0 ≤ L) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let c : ℝ := 161 / 1250
    let s := L + p
    L * ((p + q) * (s^2 + s * p + p^2) - p^3) ≤ 3 * c * (s + q)^2 * s^2 := by
  dsimp only
  set c : ℝ := 161 / 1250
  set s := L + p
  by_cases hs : s = 0
  · have hL0 : L = 0 := by linarith
    have hp0 : p = 0 := by linarith
    simp [hL0, hp0, s]
  · have hs_pos : 0 < s := lt_of_le_of_ne (by linarith) (Ne.symm hs)
    have hmul : 0 < 12 * c * s^2 := by positivity
    apply le_of_mul_le_mul_left _ hmul
    rw [← sub_nonneg]
    have hsq : 12 * c * s^2 * (3 * c * (s + q)^2 * s^2 - L * ((p + q) * (s^2 + s * p + p^2) - p^3)) =
        (6 * c * s^2 * q + (6 * c - 1) * s^3 + p^3)^2 +
        (12 * c * s^2 * (3 * c * s^4 - s^3 * p + s * p^3) - ((6 * c - 1) * s^3 + p^3)^2) := by
      have : L = s - p := by dsimp [s]; ring
      rw [this]
      ring
    rw [← mul_sub, hsq]
    exact add_nonneg (sq_nonneg _) (p6_nonneg L p hL hp)

set_option maxHeartbeats 600000 in
/-- Exact polynomial bound for the `K ≥ L` branch of the hinge sum with `c = 161/1250`, `d = 3/4`. -/
lemma hinge_poly_K_ge_L (L p q : ℝ) (hL : 1 ≤ L) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let R := p + q + 1
    let N := L + R
    let K := L + p
    R * (3 * p * L * (L + 1) + L * (L + 1) * (L + 2)) +
      L * (3 * (R - 1) * p * (p + 1) - p * (p - 1) * (p + 1)) ≤
    3 * ((161 : ℝ) / 1250 * N^2 + 3 / 4 * N) * K * (K + 1) := by
  dsimp only
  have h4 := h4_nonneg L p q (by linarith) hp hq
  -- Rest = RHS - LHS - H4 has ALL nonnegative coefficients in (L, p, q)!
  have hrest : 0 ≤
      (3 * ((161 : ℝ) / 1250 * (L + (p + q + 1))^2 + 3 / 4 * (L + (p + q + 1))) *
        (L + p) * (L + p + 1) -
      ((p + q + 1) * (3 * p * L * (L + 1) + L * (L + 1) * (L + 2)) +
        L * (3 * (p + q + 1 - 1) * p * (p + 1) - p * (p - 1) * (p + 1)))) -
      (3 * ((161 : ℝ) / 1250) * ((L + p) + q)^2 * (L + p)^2 -
        L * ((p + q) * ((L + p)^2 + (L + p) * p + p^2) - p^3)) := by
    have hL0 : 0 ≤ L := by linarith
    ring_nf
    positivity
  linarith

/-- Universal hinge bound for `0 ≤ m < U` and `0 ≤ j < U`. -/
theorem hinge_bound (U j m : ℕ) (hj : j < U) (hm : m < U) :
    (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
      ((b - a : ℕ) : ℝ) * ((a + b - j - m : ℕ) : ℝ)) ≤
      ((161 : ℝ) / 1250 * ((U : ℝ) + 1)^2 + 3 / 4 * ((U : ℝ) + 1)) *
        (∑ t ∈ Finset.range (U + 1), ((t - m : ℕ) : ℝ)) := by
  rw [hinge_eq_tent U j m hj hm, sum_sub_range U m (le_of_lt hm)]
  set L := j + 1
  set R := U - j
  set K := U - m
  have hLR : (L : ℝ) + (R : ℝ) = (U : ℝ) + 1 := by exact_mod_cast (show L + R = U + 1 by omega)
  by_cases hKL : K ≤ L
  · -- Case 1: K ≤ L. Only the first branch `v < L` is active!
    have hsum : (∑ v ∈ Finset.range K, ((K - v : ℕ) : ℝ) *
        (if v < L then (R : ℝ) * ((v : ℝ) + 1)
         else (L : ℝ) * ((L : ℝ) + (R : ℝ) - 1 - (v : ℝ)))) =
        (R : ℝ) * ((K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2) / 6) := by
      have h1 : ∀ v ∈ Finset.range K,
          ((K - v : ℕ) : ℝ) * (if v < L then (R : ℝ) * ((v : ℝ) + 1)
            else (L : ℝ) * ((L : ℝ) + (R : ℝ) - 1 - (v : ℝ))) =
          (R : ℝ) * (((K - v : ℕ) : ℝ) * ((v : ℝ) + 1)) := by
        intro v hv
        rw [if_pos (by have := Finset.mem_range.mp hv; omega)]; ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, sum_linear_tent]
    rw [hsum]
    have hKL' : (K : ℝ) ≤ (L : ℝ) := by exact_mod_cast hKL
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hcoeff : (R : ℝ) * ((K : ℝ) + 2) / 3 ≤
        (161 : ℝ) / 1250 * ((U : ℝ) + 1)^2 + 3 / 4 * ((U : ℝ) + 1) := by
      rw [← hLR]
      nlinarith [sq_nonneg ((L : ℝ) - (R : ℝ)), mul_le_mul_of_nonneg_left hKL' hR0]
    have hKK1 : 0 ≤ (K : ℝ) * ((K : ℝ) + 1) / 2 := by positivity
    calc
      (R : ℝ) * ((K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2) / 6)
          = ((R : ℝ) * ((K : ℝ) + 2) / 3) * ((K : ℝ) * ((K : ℝ) + 1) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff hKK1
  · -- Case 2: L < K. Split into v < L and L ≤ v < K.
    push_neg at hKL
    set p := K - L
    set q := U - K
    have hKeq : K = L + p := by omega
    have hReq : R = p + q + 1 := by omega
    have hsplit : (∑ v ∈ Finset.range K, ((K - v : ℕ) : ℝ) *
        (if v < L then (R : ℝ) * ((v : ℝ) + 1)
         else (L : ℝ) * ((L : ℝ) + (R : ℝ) - 1 - (v : ℝ)))) =
        (R : ℝ) * ((p : ℝ) * (L : ℝ) * ((L : ℝ) + 1) / 2 +
          (L : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 2) / 6) +
        (L : ℝ) * (((R : ℝ) - 1) * (p : ℝ) * ((p : ℝ) + 1) / 2 -
          (p : ℝ) * ((p : ℝ) - 1) * ((p : ℝ) + 1) / 6) := by
      rw [hKeq, Finset.sum_range_add]
      congr 1
      · have hpart1 : ∀ v ∈ Finset.range L,
            ((L + p - v : ℕ) : ℝ) * (if v < L then (R : ℝ) * ((v : ℝ) + 1)
              else (L : ℝ) * ((L : ℝ) + (R : ℝ) - 1 - (v : ℝ))) =
            (R : ℝ) * ((p : ℝ) * ((v : ℝ) + 1) + ((L - v : ℕ) : ℝ) * ((v : ℝ) + 1)) := by
          intro v hv
          have hvL := Finset.mem_range.mp hv
          rw [if_pos hvL]
          have : ((L + p - v : ℕ) : ℝ) = (p : ℝ) + ((L - v : ℕ) : ℝ) := by
            exact_mod_cast (show L + p - v = p + (L - v) by omega)
          rw [this]; ring
        have hlin : ∀ n : ℕ, (∑ v ∈ Finset.range n, ((v : ℝ) + 1)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
          intro n; induction n with
          | zero => simp
          | succ n ihn => rw [Finset.sum_range_succ, ihn]; push_cast; ring
        rw [Finset.sum_congr rfl hpart1, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.mul_sum, hlin L, sum_linear_tent L]
        ring
      · have hpart2 : ∀ u ∈ Finset.range p,
            ((L + p - (L + u) : ℕ) : ℝ) * (if L + u < L then (R : ℝ) * (((L + u : ℕ) : ℝ) + 1)
              else (L : ℝ) * ((L : ℝ) + (R : ℝ) - 1 - ((L + u : ℕ) : ℝ))) =
            (L : ℝ) * (((p - u : ℕ) : ℝ) * ((R : ℝ) - 1 - (u : ℝ))) := by
          intro u _
          rw [if_neg (by omega), Nat.add_sub_add_left]
          push_cast; ring
        rw [Finset.sum_congr rfl hpart2, ← Finset.mul_sum, sum_tail_tent R p]
    rw [hsplit]
    have hpoly := hinge_poly_K_ge_L (L : ℝ) (p : ℝ) (q : ℝ)
      (by exact_mod_cast (show 1 ≤ L by omega)) (Nat.cast_nonneg p) (Nat.cast_nonneg q)
    have hRcast : (R : ℝ) = (p : ℝ) + (q : ℝ) + 1 := by exact_mod_cast hReq
    have hKcast : (K : ℝ) = (L : ℝ) + (p : ℝ) := by exact_mod_cast hKeq
    rw [← hLR, hRcast, hKcast]
    linarith

/-- Constant-basis bound (`q^t = 1` term in 2nd-order Abel expansion). -/
lemma const_basis_bound (U j : ℕ) (hj : j < U) :
    (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1), ((b - a : ℕ) : ℝ)) ≤
      ((161 : ℝ) / 1250 * ((U : ℝ) + 1)^2 + 3 / 4 * ((U : ℝ) + 1)) * ((U : ℝ) + 1) := by
  have hsum : (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1), ((b - a : ℕ) : ℝ)) =
      ((j + 1 : ℕ) : ℝ) * ((U - j : ℕ) : ℝ) * ((U : ℝ) + 1) / 2 := by
    have h1 : ∀ a ∈ Finset.range (j + 1), ∀ b ∈ Finset.Ico (j + 1) (U + 1),
        ((b - a : ℕ) : ℝ) = ((j - a : ℕ) : ℝ) + ((b - j : ℕ) : ℝ) := by
      intro a ha b hb
      have := Finset.mem_range.mp ha
      have := (Finset.mem_Ico.mp hb).1
      exact_mod_cast (show b - a = (j - a) + (b - j) by omega)
    have hA : (∑ a ∈ Finset.range (j + 1), ((j - a : ℕ) : ℝ)) = (j : ℝ) * ((j : ℝ) + 1) / 2 := by
      have hrev : (∑ a ∈ Finset.range (j + 1), ((j - a : ℕ) : ℝ)) =
          ∑ k ∈ Finset.range (j + 1), (k : ℝ) := by
        rw [sum_range_eq_rev j]
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [show j - (j - k) = k by omega]
      rw [hrev]
      have hsum_k : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), (k : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      exact hsum_k j
    have hB : (∑ b ∈ Finset.Ico (j + 1) (U + 1), ((b - j : ℕ) : ℝ)) =
        ((U - j : ℕ) : ℝ) * (((U - j : ℕ) : ℝ) + 1) / 2 := by
      have hsh : (∑ b ∈ Finset.Ico (j + 1) (U + 1), ((b - j : ℕ) : ℝ)) =
          ∑ k ∈ Finset.range (U - j), ((k : ℝ) + 1) := by
        rw [sum_Ico_eq_range_add]
        have hlen : U + 1 - (j + 1) = U - j := by omega
        rw [hlen]
        apply Finset.sum_congr rfl
        intro k _
        rw [show j + 1 + k - j = k + 1 by omega]; push_cast; ring
      rw [hsh]
      have hsum_k1 : ∀ n : ℕ, (∑ k ∈ Finset.range n, ((k : ℝ) + 1)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
        intro n
        induction n with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      exact hsum_k1 (U - j)
    trans (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
      (((j - a : ℕ) : ℝ) + ((b - j : ℕ) : ℝ)))
    · apply Finset.sum_congr rfl; intro a ha; apply Finset.sum_congr rfl; intro b hb
      exact h1 a ha b hb
    · simp_rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, Finset.card_range,
        nsmul_eq_mul]
      rw [← Finset.mul_sum, hA, hB]
      have hU : (U + 1 - (j + 1) : ℕ) = U - j := by omega
      have hLR : ((j + 1 : ℕ) : ℝ) + ((U - j : ℕ) : ℝ) = (U : ℝ) + 1 := by
        exact_mod_cast (show (j + 1) + (U - j) = U + 1 by omega)
      rw [hU]
      push_cast at hLR ⊢
      rw [← hLR]; ring
  rw [hsum]
  have hLR : ((j + 1 : ℕ) : ℝ) + ((U - j : ℕ) : ℝ) = (U : ℝ) + 1 := by
    exact_mod_cast (show (j + 1) + (U - j) = U + 1 by omega)
  have hprod : ((j + 1 : ℕ) : ℝ) * ((U - j : ℕ) : ℝ) ≤ ((U : ℝ) + 1)^2 / 4 := by
    nlinarith [sq_nonneg (((j + 1 : ℕ) : ℝ) - ((U - j : ℕ) : ℝ))]
  have hU1 : 0 ≤ (U : ℝ) + 1 := by positivity
  nlinarith

/-- Combining the Abel expansion with `const_basis_bound` and `hinge_bound` bounds the geometric sum. -/
theorem geom_edge_bound (U j : ℕ) (hj : j < U) (q : ℝ) (hq : 1 ≤ q) :
    (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
      q ^ (a + b - j) * ((b - a : ℕ) : ℝ)) ≤
      ((161 : ℝ) / 1250 * ((U : ℝ) + 1)^2 + 3 / 4 * ((U : ℝ) + 1)) *
        (∑ t ∈ Finset.range (U + 1), q ^ t) := by
  set M : ℝ := (161 : ℝ) / 1250 * ((U : ℝ) + 1)^2 + 3 / 4 * ((U : ℝ) + 1)
  have hLHS : (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
      q ^ (a + b - j) * ((b - a : ℕ) : ℝ)) =
      (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1), ((b - a : ℕ) : ℝ)) +
      (q - 1) * (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
        ((b - a : ℕ) : ℝ) * ((a + b - j - 0 : ℕ) : ℝ)) +
      ∑ m ∈ Finset.Ico 1 U, q ^ (m - 1) * (q - 1)^2 *
        (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
          ((b - a : ℕ) : ℝ) * ((a + b - j - m : ℕ) : ℝ)) := by
    have hexp : ∀ a ∈ Finset.range (j + 1), ∀ b ∈ Finset.Ico (j + 1) (U + 1),
        q ^ (a + b - j) * ((b - a : ℕ) : ℝ) =
        ((b - a : ℕ) : ℝ) +
        (q - 1) * (((b - a : ℕ) : ℝ) * ((a + b - j - 0 : ℕ) : ℝ)) +
        ∑ m ∈ Finset.Ico 1 U, q ^ (m - 1) * (q - 1)^2 *
          (((b - a : ℕ) : ℝ) * ((a + b - j - m : ℕ) : ℝ)) := by
      intro a ha b hb
      have ha' := Finset.mem_range.mp ha
      have hb' := (Finset.mem_Ico.mp hb).2
      rw [pow_abel_expansion q U (a + b - j) (by omega), add_mul, add_mul, Finset.sum_mul]
      simp only [Nat.sub_zero, one_mul]
      congr 1
      · congr 1; ring
      · apply Finset.sum_congr rfl; intro m _; ring
    trans (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
      (((b - a : ℕ) : ℝ) +
        (q - 1) * (((b - a : ℕ) : ℝ) * ((a + b - j - 0 : ℕ) : ℝ)) +
        ∑ m ∈ Finset.Ico 1 U, q ^ (m - 1) * (q - 1)^2 *
          (((b - a : ℕ) : ℝ) * ((a + b - j - m : ℕ) : ℝ))))
    · apply Finset.sum_congr rfl; intro a ha; apply Finset.sum_congr rfl; intro b hb
      exact hexp a ha b hb
    · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      trans (∑ a ∈ Finset.range (j + 1), ∑ m ∈ Finset.Ico 1 U, ∑ b ∈ Finset.Ico (j + 1) (U + 1),
        q ^ (m - 1) * (q - 1)^2 * (((b - a : ℕ) : ℝ) * ((a + b - j - m : ℕ) : ℝ)))
      · apply Finset.sum_congr rfl; intro a _
        exact Finset.sum_comm
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m _
        simp_rw [← Finset.mul_sum]
  have hRHS : (∑ t ∈ Finset.range (U + 1), q ^ t) =
      ((U : ℝ) + 1) +
      (q - 1) * (∑ t ∈ Finset.range (U + 1), ((t - 0 : ℕ) : ℝ)) +
      ∑ m ∈ Finset.Ico 1 U, q ^ (m - 1) * (q - 1)^2 *
        (∑ t ∈ Finset.range (U + 1), ((t - m : ℕ) : ℝ)) := by
    have hexp : ∀ t ∈ Finset.range (U + 1),
        q ^ t = 1 + (q - 1) * ((t - 0 : ℕ) : ℝ) +
          ∑ m ∈ Finset.Ico 1 U, q ^ (m - 1) * (q - 1)^2 * ((t - m : ℕ) : ℝ) := by
      intro t ht
      simpa only [Nat.sub_zero] using pow_abel_expansion q U t (by have := Finset.mem_range.mp ht; omega)
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    push_cast
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m _
    rw [← Finset.mul_sum]
  rw [hLHS, hRHS, mul_add, mul_add]
  rw [Finset.mul_sum (s := Finset.Ico 1 U)]
  have hq0 : 0 ≤ q - 1 := by linarith
  have hqpos : 0 ≤ q := by linarith
  have h1 : (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1), ((b - a : ℕ) : ℝ)) ≤
      M * ((U : ℝ) + 1) := const_basis_bound U j hj
  have h2 : (q - 1) * (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
      ((b - a : ℕ) : ℝ) * ((a + b - j - 0 : ℕ) : ℝ)) ≤
      M * ((q - 1) * (∑ t ∈ Finset.range (U + 1), ((t - 0 : ℕ) : ℝ))) := by
    have h := mul_le_mul_of_nonneg_left (hinge_bound U j 0 hj (by omega)) hq0
    exact h.trans_eq (by ring)
  have h3 : (∑ m ∈ Finset.Ico 1 U, q ^ (m - 1) * (q - 1)^2 *
      (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
        ((b - a : ℕ) : ℝ) * ((a + b - j - m : ℕ) : ℝ))) ≤
      ∑ m ∈ Finset.Ico 1 U, M * (q ^ (m - 1) * (q - 1)^2 *
        (∑ t ∈ Finset.range (U + 1), ((t - m : ℕ) : ℝ))) := by
    apply Finset.sum_le_sum
    intro m hm
    have hmU := (Finset.mem_Ico.mp hm).2
    have hcoeff : 0 ≤ q ^ (m - 1) * (q - 1)^2 := by positivity
    have h := mul_le_mul_of_nonneg_left (hinge_bound U j m hj hmU) hcoeff
    exact h.trans_eq (by ring)
  exact add_le_add (add_le_add h1 h2) h3

/-! ## Step 5: Main 1D log-concave path Poincaré theorem -/

lemma edge_sum_le_bound_inc (z : ℕ → ℝ) (U j : ℕ)
    (hz : ∀ k ≤ U, 0 ≤ z k)
    (hmin : ∀ a k b, a ≤ k → k ≤ b → b ≤ U → min (z a) (z b) ≤ z k)
    (hlc : ∀ k, k + 2 ≤ U → z k * z (k + 2) ≤ (z (k + 1))^2)
    (hj : j < U) (hinc : z j ≤ z (j + 1)) :
    (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
      z a * z b * ((b - a : ℕ) : ℝ)) ≤
      ((161 : ℝ) / 1250 * ((U : ℝ) + 1)^2 + 3 / 4 * ((U : ℝ) + 1)) *
        (∑ r ∈ Finset.range (U + 1), z r) * min (z j) (z (j + 1)) := by
  rw [min_eq_left hinc]
  by_cases hzj : z j = 0
  · rw [hzj, mul_zero]
    have hzero : ∀ a ∈ Finset.range (j + 1), ∀ b ∈ Finset.Ico (j + 1) (U + 1), z a * z b = 0 := by
      intro a ha b hb
      have ha' := Finset.mem_range.mp ha
      have hb1 := (Finset.mem_Ico.mp hb).1
      have hb2 := (Finset.mem_Ico.mp hb).2
      have hm := hmin a j b (by omega) (by omega) (by omega)
      rw [hzj] at hm
      rcases le_total (z a) (z b) with hab | hba
      · rw [min_eq_left hab] at hm
        have : z a = 0 := le_antisymm hm (hz a (by omega))
        simp [this]
      · rw [min_eq_right hba] at hm
        have : z b = 0 := le_antisymm hm (hz b (by omega))
        simp [this]
    have hsum0 : (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
        z a * z b * ((b - a : ℕ) : ℝ)) = 0 := by
      apply Finset.sum_eq_zero; intro a ha; apply Finset.sum_eq_zero; intro b hb
      rw [hzero a ha b hb, zero_mul]
    rw [hsum0]
  · have hzj_pos : 0 < z j := lt_of_le_of_ne (hz j (by omega)) (Ne.symm hzj)
    set q := z (j + 1) / z j
    have hq1 : 1 ≤ q := (one_le_div hzj_pos).mpr hinc
    have hG_pos : 0 < ∑ t ∈ Finset.range (U + 1), q ^ t :=
      Finset.sum_pos (fun t _ => pow_pos (by linarith) t) (by simp)
    have hdom := logConcave_edge_le_geom z U j hz hmin hlc hj hzj_pos hinc
    have hgeom := geom_edge_bound U j hj q hq1
    have hZ0 : 0 ≤ ∑ r ∈ Finset.range (U + 1), z r :=
      Finset.sum_nonneg (fun r hr => hz r (by have := Finset.mem_range.mp hr; omega))
    apply le_of_mul_le_mul_right _ hG_pos
    calc
      _ ≤ z j * (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
            q ^ (a + b - j) * ((b - a : ℕ) : ℝ)) * (∑ r ∈ Finset.range (U + 1), z r) := hdom
      _ ≤ z j * (((161 : ℝ) / 1250 * ((U : ℝ) + 1)^2 + 3 / 4 * ((U : ℝ) + 1)) *
            (∑ t ∈ Finset.range (U + 1), q ^ t)) * (∑ r ∈ Finset.range (U + 1), z r) := by
        apply mul_le_mul_of_nonneg_right _ hZ0
        exact mul_le_mul_of_nonneg_left hgeom hzj_pos.le
      _ = _ := by ring

lemma edge_sum_le_bound (z : ℕ → ℝ) (U j : ℕ)
    (hz : ∀ k ≤ U, 0 ≤ z k)
    (hmin : ∀ a k b, a ≤ k → k ≤ b → b ≤ U → min (z a) (z b) ≤ z k)
    (hlc : ∀ k, k + 2 ≤ U → z k * z (k + 2) ≤ (z (k + 1))^2)
    (hj : j < U) :
    (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
      z a * z b * ((b - a : ℕ) : ℝ)) ≤
      ((161 : ℝ) / 1250 * ((U : ℝ) + 1)^2 + 3 / 4 * ((U : ℝ) + 1)) *
        (∑ r ∈ Finset.range (U + 1), z r) * min (z j) (z (j + 1)) := by
  rcases le_total (z j) (z (j + 1)) with hinc | hdec
  · exact edge_sum_le_bound_inc z U j hz hmin hlc hj hinc
  · let z' : ℕ → ℝ := fun k => z (U - k)
    set j' := U - 1 - j
    have hj' : j' < U := by omega
    have hz' : ∀ k ≤ U, 0 ≤ z' k := fun k hk => hz (U - k) (by omega)
    have hmin' : ∀ a k b, a ≤ k → k ≤ b → b ≤ U → min (z' a) (z' b) ≤ z' k := by
      intro a k b hak hkb hbU
      rw [min_comm]
      exact hmin (U - b) (U - k) (U - a) (by omega) (by omega) (by omega)
    have hlc' : ∀ k, k + 2 ≤ U → z' k * z' (k + 2) ≤ (z' (k + 1))^2 := by
      intro k hk
      dsimp [z']
      rw [mul_comm]
      have h := hlc (U - (k + 2)) (by omega)
      rw [show U - (k + 2) + 2 = U - k by omega, show U - (k + 2) + 1 = U - (k + 1) by omega] at h
      exact h
    have hinc' : z' j' ≤ z' (j' + 1) := by
      dsimp [z']
      rw [show U - j' = j + 1 by omega, show U - (j' + 1) = j by omega]
      exact hdec
    have hrev := edge_sum_le_bound_inc z' U j' hz' hmin' hlc' hj' hinc'
    have hmin_eq : min (z' j') (z' (j' + 1)) = min (z j) (z (j + 1)) := by
      dsimp [z']
      rw [show U - j' = j + 1 by omega, show U - (j' + 1) = j by omega, min_comm]
    have hZ_eq : (∑ r ∈ Finset.range (U + 1), z' r) = ∑ r ∈ Finset.range (U + 1), z r :=
      (sum_range_eq_rev U z).symm
    have hsum_eq : (∑ a ∈ Finset.range (j' + 1), ∑ b ∈ Finset.Ico (j' + 1) (U + 1),
        z' a * z' b * ((b - a : ℕ) : ℝ)) =
        ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
          z a * z b * ((b - a : ℕ) : ℝ) := by
      dsimp [z']
      rw [Finset.sum_comm]
      rw [sum_Ico_eq_range_sub j' U (le_of_lt hj')]
      have hlen1 : U - j' = j + 1 := by omega
      have hlen2 : j' + 1 = U - j := by omega
      rw [hlen1]
      apply Finset.sum_congr rfl; intro a ha
      rw [hlen2, sum_range_eq_Ico_sub j U hj]
      apply Finset.sum_congr rfl; intro b hb
      have ha' := Finset.mem_range.mp ha
      have hb1 := (Finset.mem_Ico.mp hb).1
      have hb2 := (Finset.mem_Ico.mp hb).2
      rw [show U - (U - a) = a by omega, show U - (U - b) = b by omega,
        show (U - a) - (U - b) = b - a by omega]
      ring
    rw [hmin_eq, hZ_eq, hsum_eq] at hrev
    exact hrev

/-- Log-concave 1D path Poincaré inequality on `Fin (U + 1)`. -/
theorem logConcave_path_variance_bound (z H : ℕ → ℝ) (U : ℕ)
    (hz : ∀ j ≤ U, 0 ≤ z j)
    (hmin : ∀ a j b, a ≤ j → j ≤ b → b ≤ U → min (z a) (z b) ≤ z j)
    (hlc : ∀ k, k + 2 ≤ U → z k * z (k + 2) ≤ (z (k + 1))^2) :
    variance (fun j : Fin (U + 1) => z j.val) (fun j => H j.val) ≤
      ((161 : ℝ) / 1250 * ((U : ℝ) + 1)^2 + 3 / 4 * ((U : ℝ) + 1)) * pathEnergy z H U := by
  let Z := ∑ r ∈ Finset.range (U + 1), z r
  let M : ℝ := (161 : ℝ) / 1250 * ((U : ℝ) + 1)^2 + 3 / 4 * ((U : ℝ) + 1)
  by_cases hZ : Z = 0
  · have hzero : ∀ r ∈ Finset.range (U + 1), z r = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun r hr => hz r (by have := Finset.mem_range.mp hr; omega))).mp hZ
    have hv0 : variance (fun j : Fin (U + 1) => z j.val) (fun j => H j.val) = 0 := by
      unfold variance
      apply Finset.sum_eq_zero
      intro j _
      simp [hzero j.val (Finset.mem_range.mpr j.isLt)]
    rw [hv0]
    exact mul_nonneg (by positivity) (pathEnergy_nonneg z H U hz)
  · have hZ_pos : 0 < Z := lt_of_le_of_ne
      (Finset.sum_nonneg (fun r hr => hz r (by have := Finset.mem_range.mp hr; omega))) (Ne.symm hZ)
    apply le_of_mul_le_mul_left _ hZ_pos
    calc
      Z * variance (fun j : Fin (U + 1) => z j.val) (fun j => H j.val)
          ≤ ∑ j ∈ Finset.range U,
              (∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.Ico (j + 1) (U + 1),
                z a * z b * ((b - a : ℕ) : ℝ)) * (H j - H (j + 1))^2 :=
        variance_mul_sum_le_edge_weighted z H U hz
      _ ≤ ∑ j ∈ Finset.range U,
            (M * Z * min (z j) (z (j + 1))) * (H j - H (j + 1))^2 := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right
          (edge_sum_le_bound z U j hz hmin hlc (Finset.mem_range.mp hj)) (sq_nonneg _)
      _ = Z * (M * pathEnergy z H U) := by
        unfold pathEnergy
        conv_rhs => rw [← mul_assoc, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring

end Breakthrough.LogConcavePathVariance
