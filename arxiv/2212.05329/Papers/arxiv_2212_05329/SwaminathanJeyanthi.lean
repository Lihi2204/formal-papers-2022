module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nayana Shibu Deepthi, "Super edge-magic
   total strength of some unicyclic graphs", arXiv:2212.05329, https://arxiv.org/abs/2212.05329v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_05329.Basic

import Mathlib.Tactic.Ring

/-!
# Swaminathan–Jeyanthi Labeling and Upper Bound

This module formalizes the Swaminathan–Jeyanthi super edge-magic total labeling, the existence
and upper-bound halves of Theorem 4, and the combined two-sided bound
statement from Nayana Shibu Deepthi, *Super edge-magic total strength of some unicyclic graphs*,
`arXiv:2212.05329` (`main.tex`, lines 130–140). All results are
proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2212_05329`:

* `Papers.arxiv_2212_05329.sjPrefEven1`,
  `Papers.arxiv_2212_05329.sjPrefEven1_def`,
  `Papers.arxiv_2212_05329.sjPrefOdd1`,
  `Papers.arxiv_2212_05329.sjPrefOdd1_def`.
* `Papers.arxiv_2212_05329.swaminathanJeyanthiVertexLabeling`,
  `Papers.arxiv_2212_05329.swaminathanJeyanthiVertexLabeling_def`,
  `Papers.arxiv_2212_05329.swaminathanJeyanthiVertexLabeling_inl`,
  `Papers.arxiv_2212_05329.swaminathanJeyanthiVertexLabeling_inr`,
  `Papers.arxiv_2212_05329.swaminathanJeyanthiLabeling`,
  `Papers.arxiv_2212_05329.swaminathanJeyanthiLabeling_def`.
* `Papers.arxiv_2212_05329.isSuperEdgeMagicTotalWith_swaminathanJeyanthiLabeling`,
  `Papers.arxiv_2212_05329.unicyclicPendantGraph_isSuperEdgeMagicTotal`,
  `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicPendantGraph_le`,
  `Papers.arxiv_2212_05329.theorem_uni`.

## Source correspondence

Corresponds to `main.tex`, Section 1, Theorem `\label{thm:uni}`
(lines 130–140): `swaminathanJeyanthiLabeling`,
`isSuperEdgeMagicTotalWith_swaminathanJeyanthiLabeling`,
`unicyclicPendantGraph_isSuperEdgeMagicTotal`,
`superEdgeMagicTotalStrength_unicyclicPendantGraph_le`, and the combined statement `theorem_uni`.
-/

public section

namespace Papers.arxiv_2212_05329

open SimpleGraph

/-! ### Swaminathan–Jeyanthi Labeling and Upper Bound -/

section TheoremUniUpperBound

private lemma bijOn_of_mapsTo_of_surjOn {α : Type*} [Fintype α] {f : α → ℕ} {S : Finset ℕ}
    (hcard : Fintype.card α = S.card)
    (hmaps : ∀ x : α, f x ∈ S)
    (hsurj : ∀ m ∈ S, ∃ x : α, f x = m) :
    Set.BijOn f Set.univ (S : Set ℕ) := by
  have himg : Finset.univ.image f = S := by
    refine Finset.Subset.antisymm ?_ ?_
    · intro m hm
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hm
      exact hmaps x
    · intro m hm
      obtain ⟨x, hx⟩ := hsurj m hm
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩
  have hinj : Set.InjOn f (Finset.univ : Finset α) := by
    refine Finset.card_image_iff.mp ?_
    rw [himg, Finset.card_univ, hcard]
  exact ⟨fun x _ ↦ hmaps x, fun x₁ _ x₂ _ h ↦ hinj (Finset.mem_univ x₁) (Finset.mem_univ x₂) h,
    fun m hm ↦ let ⟨x, hx⟩ := hsurj m hm; ⟨x, Set.mem_univ x, hx⟩⟩

/-- Prefix sum of pendant counts `k` over 1-based even indices (0-based odd indices `2 * t + 1`)
for `t < r`. -/
def sjPrefEven1 {n : ℕ} (k : Fin n → ℕ) (r : ℕ) : ℕ :=
  ∑ t ∈ Finset.range r, if h : 2 * t + 1 < n then k ⟨2 * t + 1, h⟩ else 0

lemma sjPrefEven1_def {n : ℕ} (k : Fin n → ℕ) (r : ℕ) :
    sjPrefEven1 k r =
      ∑ t ∈ Finset.range r, if h : 2 * t + 1 < n then k ⟨2 * t + 1, h⟩ else 0 := by
  unfold sjPrefEven1; rfl

/-- Prefix sum of pendant counts `k` over 1-based odd indices (0-based even indices `2 * t`)
for `t < r`. -/
def sjPrefOdd1 {n : ℕ} (k : Fin n → ℕ) (r : ℕ) : ℕ :=
  ∑ t ∈ Finset.range r, if h : 2 * t < n then k ⟨2 * t, h⟩ else 0

lemma sjPrefOdd1_def {n : ℕ} (k : Fin n → ℕ) (r : ℕ) :
    sjPrefOdd1 k r =
      ∑ t ∈ Finset.range r, if h : 2 * t < n then k ⟨2 * t, h⟩ else 0 := by
  unfold sjPrefOdd1; rfl

/-- The Swaminathan–Jeyanthi vertex labeling on `unicyclicPendantGraph n k` (for odd `n ≥ 3`). -/
def swaminathanJeyanthiVertexLabeling (n : ℕ) (k : Fin n → ℕ) :
    (Fin n ⊕ Σ i : Fin n, Fin (k i)) → ℕ
  | Sum.inl i =>
    let s := (n - 1) / 2
    let r := i.1 / 2
    if Even i.1 then r + 1 + sjPrefEven1 k r
    else s + 1 + sjPrefEven1 k s + (r + 1) + sjPrefOdd1 k (r + 1)
  | Sum.inr ⟨i, j⟩ =>
    let s := (n - 1) / 2
    let r := i.1 / 2
    if i.1 = 0 then s + 2 + sjPrefEven1 k s + j.1
    else if Even i.1 then s + 2 + sjPrefEven1 k s + r + sjPrefOdd1 k r + j.1
    else r + 2 + sjPrefEven1 k r + j.1

lemma swaminathanJeyanthiVertexLabeling_def (n : ℕ) (k : Fin n → ℕ) :
    swaminathanJeyanthiVertexLabeling n k = fun
      | Sum.inl i =>
        let s := (n - 1) / 2
        let r := i.1 / 2
        if Even i.1 then r + 1 + sjPrefEven1 k r
        else s + 1 + sjPrefEven1 k s + (r + 1) + sjPrefOdd1 k (r + 1)
      | Sum.inr ⟨i, j⟩ =>
        let s := (n - 1) / 2
        let r := i.1 / 2
        if i.1 = 0 then s + 2 + sjPrefEven1 k s + j.1
        else if Even i.1 then s + 2 + sjPrefEven1 k s + r + sjPrefOdd1 k r + j.1
        else r + 2 + sjPrefEven1 k r + j.1 := by
  funext x; rcases x with i | ⟨i, j⟩ <;> simp only [swaminathanJeyanthiVertexLabeling]

@[simp]
lemma swaminathanJeyanthiVertexLabeling_inl (n : ℕ) (k : Fin n → ℕ) (i : Fin n) :
    swaminathanJeyanthiVertexLabeling n k (Sum.inl i) =
      if Even i.1 then i.1 / 2 + 1 + sjPrefEven1 k (i.1 / 2)
      else (n - 1) / 2 + 1 + sjPrefEven1 k ((n - 1) / 2) + (i.1 / 2 + 1) +
        sjPrefOdd1 k (i.1 / 2 + 1) := by
  simp only [swaminathanJeyanthiVertexLabeling]

@[simp]
lemma swaminathanJeyanthiVertexLabeling_inr (n : ℕ) (k : Fin n → ℕ)
    (p : Σ i : Fin n, Fin (k i)) :
    swaminathanJeyanthiVertexLabeling n k (Sum.inr p) =
      if p.1.1 = 0 then (n - 1) / 2 + 2 + sjPrefEven1 k ((n - 1) / 2) + p.2.1
      else if Even p.1.1 then
        (n - 1) / 2 + 2 + sjPrefEven1 k ((n - 1) / 2) + p.1.1 / 2 + sjPrefOdd1 k (p.1.1 / 2) +
          p.2.1
      else p.1.1 / 2 + 2 + sjPrefEven1 k (p.1.1 / 2) + p.2.1 := by
  simp only [swaminathanJeyanthiVertexLabeling]

/-- The Swaminathan–Jeyanthi total labeling of `unicyclicPendantGraph n k`. -/
noncomputable def swaminathanJeyanthiLabeling (n : ℕ) (k : Fin n → ℕ) :
    (Fin n ⊕ Σ i : Fin n, Fin (k i)) ⊕ (unicyclicPendantGraph n k).edgeSet → ℕ :=
  (unicyclicPendantGraph n k).superEdgeMagicExtend
    (swaminathanJeyanthiVertexLabeling n k)
    ((n - 1) / 2 + 2 + ∑ i : Fin n with Odd i.1, k i)

lemma swaminathanJeyanthiLabeling_def (n : ℕ) (k : Fin n → ℕ) :
    swaminathanJeyanthiLabeling n k =
      (unicyclicPendantGraph n k).superEdgeMagicExtend
        (swaminathanJeyanthiVertexLabeling n k)
        ((n - 1) / 2 + 2 + ∑ i : Fin n with Odd i.1, k i) := by
  unfold swaminathanJeyanthiLabeling; rfl

private def sjPrefAll {n : ℕ} (k : Fin n → ℕ) (m : ℕ) : ℕ :=
  ∑ t ∈ Finset.range m, if h : t < n then k ⟨t, h⟩ else 0

private lemma sjPrefEven1_succ {n : ℕ} (k : Fin n → ℕ) (r : ℕ) :
    sjPrefEven1 k (r + 1) =
      sjPrefEven1 k r + if h : 2 * r + 1 < n then k ⟨2 * r + 1, h⟩ else 0 :=
  Finset.sum_range_succ _ r

private lemma sjPrefOdd1_succ {n : ℕ} (k : Fin n → ℕ) (r : ℕ) :
    sjPrefOdd1 k (r + 1) =
      sjPrefOdd1 k r + if h : 2 * r < n then k ⟨2 * r, h⟩ else 0 :=
  Finset.sum_range_succ _ r

private lemma sjPrefAll_succ {n : ℕ} (k : Fin n → ℕ) (m : ℕ) :
    sjPrefAll k (m + 1) = sjPrefAll k m + if h : m < n then k ⟨m, h⟩ else 0 :=
  Finset.sum_range_succ _ m

private lemma sjPrefAll_two_mul {n : ℕ} (k : Fin n → ℕ) (r : ℕ) :
    sjPrefAll k (2 * r) = sjPrefEven1 k r + sjPrefOdd1 k r := by
  induction r with
  | zero => simp [sjPrefAll, sjPrefEven1, sjPrefOdd1]
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, sjPrefAll_succ, sjPrefAll_succ, ih,
      sjPrefEven1_succ, sjPrefOdd1_succ]
    omega

private lemma sjPrefAll_two_mul_add_one {n : ℕ} (k : Fin n → ℕ) (r : ℕ) :
    sjPrefAll k (2 * r + 1) = sjPrefEven1 k r + sjPrefOdd1 k (r + 1) := by
  rw [sjPrefAll_succ, sjPrefAll_two_mul, sjPrefOdd1_succ]; omega

private lemma sjPrefAll_eq_sum {n : ℕ} (k : Fin n → ℕ) :
    sjPrefAll k n = ∑ i : Fin n, k i := by
  unfold sjPrefAll
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ dite_eq_left i.isLt

private lemma sjPrefEven1_eq_sum_odd {s : ℕ} (k : Fin (2 * s + 1) → ℕ) :
    sjPrefEven1 k s = ∑ i : Fin (2 * s + 1) with Odd i.1, k i := by
  unfold sjPrefEven1
  refine Finset.sum_bij (fun t ht ↦ ⟨2 * t + 1, by
      have ht' := Finset.mem_range.mp ht; omega⟩)
    (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, rfl⟩⟩)
    (fun _ _ _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
    (fun i hi ↦ by
      obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hi).2
      have hi_lt := i.isLt
      exact ⟨t, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩)
    (fun t ht ↦ by
      have ht' := Finset.mem_range.mp ht
      simp [show 2 * t + 1 < 2 * s + 1 by omega])

private lemma sum_filter_even_add_odd {n : ℕ} (k : Fin n → ℕ) :
    (∑ i : Fin n with Even i.1, k i) + (∑ i : Fin n with Odd i.1, k i) =
      ∑ i : Fin n, k i := by
  have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun i : Fin n ↦ Even i.1) k
  refine (congrArg₂ (· + ·) rfl (Finset.sum_congr (by
    ext i; simp [Nat.not_even_iff_odd]) fun _ _ ↦ rfl)).trans h

private lemma exists_Ioc_of_step (g : ℕ → ℕ) :
    ∀ N x, g 0 < x → x ≤ g N → ∃ r < N, g r < x ∧ x ≤ g (r + 1) := by
  intro N
  induction N with
  | zero => intro x hx1 hx2; omega
  | succ N ih =>
    intro x hx1 hx2
    by_cases hle : x ≤ g N
    · obtain ⟨r, hrN, hr1, hr2⟩ := ih x hx1 hle
      exact ⟨r, Nat.lt_succ_of_lt hrN, hr1, hr2⟩
    · exact ⟨N, Nat.lt_succ_self N, by omega, hx2⟩

private lemma exists_Ico_of_step (g : ℕ → ℕ) :
    ∀ N x, g 0 ≤ x → x < g N → ∃ r < N, g r ≤ x ∧ x < g (r + 1) := by
  intro N
  induction N with
  | zero => intro x hx1 hx2; omega
  | succ N ih =>
    intro x hx1 hx2
    by_cases hlt : x < g N
    · obtain ⟨r, hrN, hr1, hr2⟩ := ih x hx1 hlt
      exact ⟨r, Nat.lt_succ_of_lt hrN, hr1, hr2⟩
    · exact ⟨N, Nat.lt_succ_self N, by omega, hx2⟩

private lemma strictMono_le_of_le {g : ℕ → ℕ} (hg : ∀ r, g r < g (r + 1)) :
    ∀ {a b}, a ≤ b → g a ≤ g b := by
  intro a b hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih => exact le_trans (ih (by omega)) (le_of_lt (hg (a + d)))

private lemma strictMono_lt_of_lt {g : ℕ → ℕ} (hg : ∀ r, g r < g (r + 1))
    {a b : ℕ} (hab : a < b) : g a < g b :=
  lt_of_lt_of_le (hg a) (strictMono_le_of_le hg hab)

private lemma sj_posA_step {s : ℕ} (k : Fin (2 * s + 1) → ℕ) (r : ℕ) :
    (r + sjPrefEven1 k r) < ((r + 1) + sjPrefEven1 k (r + 1)) := by
  rw [sjPrefEven1_succ]; omega

private lemma sj_posB_step {s : ℕ} (k : Fin (2 * s + 1) → ℕ) (r : ℕ) :
    (r + sjPrefOdd1 k r) < ((r + 1) + sjPrefOdd1 k (r + 1)) := by
  rw [sjPrefOdd1_succ]; omega

private lemma sj_posAll_step {n : ℕ} (k : Fin n → ℕ) (m : ℕ) :
    (m + sjPrefAll k m) < ((m + 1) + sjPrefAll k (m + 1)) := by
  rw [sjPrefAll_succ]; omega

private lemma sj_inl_even_eq {s : ℕ} (k : Fin (2 * s + 1) → ℕ) (i : Fin (2 * s + 1))
    (hi : Even i.1) :
    swaminathanJeyanthiVertexLabeling (2 * s + 1) k (Sum.inl i) =
      1 + (i.1 / 2 + sjPrefEven1 k (i.1 / 2)) := by
  rw [swaminathanJeyanthiVertexLabeling_inl, ite_eq_left hi]; omega

private lemma sj_inl_odd_eq {s : ℕ} (k : Fin (2 * s + 1) → ℕ) (i : Fin (2 * s + 1))
    (hi : ¬Even i.1) :
    swaminathanJeyanthiVertexLabeling (2 * s + 1) k (Sum.inl i) =
      (1 + (s + sjPrefEven1 k s)) + ((i.1 / 2 + 1) + sjPrefOdd1 k (i.1 / 2 + 1)) := by
  rw [swaminathanJeyanthiVertexLabeling_inl, ite_eq_right hi,
    show (2 * s + 1 - 1) / 2 = s by omega]
  omega

private lemma sj_inr_even_eq {s : ℕ} (k : Fin (2 * s + 1) → ℕ) (i : Fin (2 * s + 1))
    (j : Fin (k i)) (hi : Even i.1) :
    swaminathanJeyanthiVertexLabeling (2 * s + 1) k (Sum.inr ⟨i, j⟩) =
      (1 + (s + sjPrefEven1 k s)) + 1 + (i.1 / 2 + sjPrefOdd1 k (i.1 / 2)) + j.1 := by
  rw [swaminathanJeyanthiVertexLabeling_inr, show (2 * s + 1 - 1) / 2 = s by omega]
  dsimp only
  by_cases h0 : i.1 = 0
  · rw [ite_eq_left h0, h0]
    simp only [Nat.zero_div, sjPrefOdd1, Finset.range_zero, Finset.sum_empty]
    omega
  · rw [ite_eq_right h0, ite_eq_left hi]; omega

private lemma sj_inr_odd_eq {s : ℕ} (k : Fin (2 * s + 1) → ℕ) (i : Fin (2 * s + 1))
    (j : Fin (k i)) (hi : ¬Even i.1) :
    swaminathanJeyanthiVertexLabeling (2 * s + 1) k (Sum.inr ⟨i, j⟩) =
      2 + (i.1 / 2 + sjPrefEven1 k (i.1 / 2)) + j.1 := by
  have h0 : i.1 ≠ 0 := fun h ↦ hi (h ▸ ⟨0, rfl⟩)
  rw [swaminathanJeyanthiVertexLabeling_inr]
  dsimp only
  rw [ite_eq_right h0, ite_eq_right hi]; omega

private lemma bijOn_swaminathanJeyanthiVertexLabeling {s : ℕ}
    (k : Fin (2 * s + 1) → ℕ) :
    Set.BijOn (swaminathanJeyanthiVertexLabeling (2 * s + 1) k) Set.univ
      (Set.Icc 1 ((2 * s + 1) + ∑ i : Fin (2 * s + 1), k i)) := by
  let posA : ℕ → ℕ := fun r ↦ r + sjPrefEven1 k r
  let posB : ℕ → ℕ := fun r ↦ r + sjPrefOdd1 k r
  let B := 1 + posA s
  have hposA_0 : posA 0 = 0 := by simp [posA, sjPrefEven1]
  have hposB_0 : posB 0 = 0 := by simp [posB, sjPrefOdd1]
  have hposA_lt : ∀ r, posA r < posA (r + 1) := sj_posA_step k
  have hposB_lt : ∀ r, posB r < posB (r + 1) := sj_posB_step k
  have hq_eq : (2 * s + 1) + ∑ i : Fin (2 * s + 1), k i = B + posB (s + 1) - 1 := by
    have hall := sjPrefAll_two_mul_add_one k s
    rw [sjPrefAll_eq_sum] at hall
    simp only [B, posA, posB]; omega
  have hposB1 : 1 ≤ posB (s + 1) := by
    have := strictMono_lt_of_lt hposB_lt (show 0 < s + 1 by omega); omega
  have hposA_step_val : ∀ (r : ℕ) (hr : r < s),
      posA (r + 1) = posA r + 1 + k ⟨2 * r + 1, by omega⟩ := fun r hr ↦ by
    dsimp only [posA]
    rw [sjPrefEven1_succ, dite_eq_left (show 2 * r + 1 < 2 * s + 1 by omega)]
    omega
  have hposB_step_val : ∀ (r : ℕ) (hr : r ≤ s),
      posB (r + 1) = posB r + 1 + k ⟨2 * r, by omega⟩ := fun r hr ↦ by
    dsimp only [posB]
    rw [sjPrefOdd1_succ, dite_eq_left (show 2 * r < 2 * s + 1 by omega)]
    omega
  rw [← Finset.coe_Icc]
  refine bijOn_of_mapsTo_of_surjOn ?_ ?_ ?_
  · rw [card_vertex_unicyclicPendantGraph, Nat.card_Icc]; omega
  · rintro (i | ⟨i, j⟩)
    · rw [Finset.mem_Icc]
      by_cases hi : Even i.1
      · have hr : i.1 / 2 ≤ s := by have := i.isLt; omega
        have hle := strictMono_le_of_le hposA_lt hr
        rw [sj_inl_even_eq k i hi]
        change 1 ≤ 1 + posA (i.1 / 2) ∧ 1 + posA (i.1 / 2) ≤ (2 * s + 1) + ∑ t, k t
        dsimp only [B] at hq_eq; omega
      · obtain ⟨r, hir⟩ := Nat.not_even_iff_odd.mp hi
        have hrs : r < s := by have := i.isLt; omega
        have h1 : 1 ≤ posB (r + 1) := by
          have := strictMono_lt_of_lt hposB_lt (show 0 < r + 1 by omega); omega
        have h2 : posB (r + 1) < posB (s + 1) := strictMono_lt_of_lt hposB_lt (by omega)
        rw [sj_inl_odd_eq k i hi, show i.1 / 2 = r by omega]
        change 1 ≤ B + posB (r + 1) ∧ B + posB (r + 1) ≤ (2 * s + 1) + ∑ t, k t
        dsimp only [B] at hq_eq ⊢; omega
    · rw [Finset.mem_Icc]
      by_cases hi : Even i.1
      · obtain ⟨r, hir⟩ := hi
        have hrs : r ≤ s := by have := i.isLt; omega
        have hi_eq : (⟨2 * r, by omega⟩ : Fin (2 * s + 1)) = i := Fin.ext (by dsimp only; omega)
        have hj_lt : j.1 < k ⟨2 * r, by omega⟩ := by rw [hi_eq]; exact j.isLt
        have hstep := hposB_step_val r hrs
        have hle : posB (r + 1) ≤ posB (s + 1) := strictMono_le_of_le hposB_lt (by omega)
        rw [sj_inr_even_eq k i j ⟨r, hir⟩, show i.1 / 2 = r by omega]
        change 1 ≤ B + 1 + posB r + j.1 ∧ B + 1 + posB r + j.1 ≤ (2 * s + 1) + ∑ t, k t
        dsimp only [B] at hq_eq ⊢; omega
      · obtain ⟨r, hir⟩ := Nat.not_even_iff_odd.mp hi
        have hrs : r < s := by have := i.isLt; omega
        have hi_eq : (⟨2 * r + 1, by omega⟩ : Fin (2 * s + 1)) = i := Fin.ext (by dsimp only; omega)
        have hj_lt : j.1 < k ⟨2 * r + 1, by omega⟩ := by rw [hi_eq]; exact j.isLt
        have hstep := hposA_step_val r hrs
        have hle : posA (r + 1) ≤ posA s := strictMono_le_of_le hposA_lt hrs
        rw [sj_inr_odd_eq k i j hi, show i.1 / 2 = r by omega]
        change 1 ≤ 2 + posA r + j.1 ∧ 2 + posA r + j.1 ≤ (2 * s + 1) + ∑ t, k t
        dsimp only [B] at hq_eq; omega
  · intro m hm; rw [Finset.mem_Icc] at hm
    by_cases hmB : m ≤ B
    · by_cases hm_top : m = B
      · let i : Fin (2 * s + 1) := ⟨2 * s, by omega⟩
        refine ⟨Sum.inl i, ?_⟩
        rw [sj_inl_even_eq k i ⟨s, by simp [i]; ring⟩, show i.1 / 2 = s by simp [i], hm_top]
      · obtain ⟨r, hrs, hr1, hr2⟩ := exists_Ico_of_step posA s (m - 1) (by omega) (by omega)
        have hstep := hposA_step_val r hrs
        by_cases hm_eq : m = 1 + posA r
        · let i : Fin (2 * s + 1) := ⟨2 * r, by omega⟩
          refine ⟨Sum.inl i, ?_⟩
          rw [sj_inl_even_eq k i ⟨r, by simp [i]; ring⟩, show i.1 / 2 = r by simp [i], hm_eq]
        · let i : Fin (2 * s + 1) := ⟨2 * r + 1, by omega⟩
          have hj_lt : m - (2 + posA r) < k i := by dsimp only [i]; omega
          let j : Fin (k i) := ⟨m - (2 + posA r), hj_lt⟩
          refine ⟨Sum.inr ⟨i, j⟩, ?_⟩
          rw [sj_inr_odd_eq k i j (Nat.not_even_iff_odd.mpr ⟨r, rfl⟩),
            show i.1 / 2 = r by dsimp only [i]; omega]
          change 2 + posA r + (m - (2 + posA r)) = m; omega
    · obtain ⟨r, hrs, hr1, hr2⟩ := exists_Ioc_of_step posB (s + 1) (m - B)
          (by rw [hposB_0]; omega) (by omega)
      have hstep := hposB_step_val r (by omega)
      by_cases hm_eq : m - B = posB (r + 1)
      · have hrs' : r < s := by
          by_contra hnot
          have hrs_eq : r = s := by omega
          subst hrs_eq; omega
        let i : Fin (2 * s + 1) := ⟨2 * r + 1, by omega⟩
        refine ⟨Sum.inl i, ?_⟩
        rw [sj_inl_odd_eq k i (Nat.not_even_iff_odd.mpr ⟨r, rfl⟩),
          show i.1 / 2 = r by dsimp only [i]; omega]
        change B + posB (r + 1) = m; omega
      · let i : Fin (2 * s + 1) := ⟨2 * r, by omega⟩
        have hj_lt : m - B - (1 + posB r) < k i := by dsimp only [i]; omega
        let j : Fin (k i) := ⟨m - B - (1 + posB r), hj_lt⟩
        refine ⟨Sum.inr ⟨i, j⟩, ?_⟩
        rw [sj_inr_even_eq k i j ⟨r, by simp [i]; ring⟩, show i.1 / 2 = r by simp [i]]
        change B + 1 + posB r + (m - B - (1 + posB r)) = m; omega

private lemma sj_edge_inl_last {s : ℕ} (hs : 1 ≤ s) (k : Fin (2 * s + 1) → ℕ)
    (i : Fin (2 * s + 1)) (hi : i.1 = 2 * s) :
    edgeVertexSum (swaminathanJeyanthiVertexLabeling (2 * s + 1) k)
        (unicyclicEdgeEquiv (by omega : 3 ≤ 2 * s + 1) k (Sum.inl i)).1 =
      s + 2 + sjPrefEven1 k s := by
  have hi_even : Even i.1 := ⟨s, by omega⟩
  have hi1_val : (i + 1).1 = 0 := by simp [Fin.val_add, hi]
  have hi1_even : Even (i + 1).1 := ⟨0, by omega⟩
  rw [edgeVertexSum_unicyclicEdgeEquiv_inl, sj_inl_even_eq k i hi_even,
    sj_inl_even_eq k (i + 1) hi1_even, hi, hi1_val]
  simp only [Nat.zero_div, show 2 * s / 2 = s by omega, sjPrefEven1, Finset.range_zero,
    Finset.sum_empty]
  omega

private lemma sj_edge_inl_lt {s : ℕ} (hs : 1 ≤ s) (k : Fin (2 * s + 1) → ℕ)
    (i : Fin (2 * s + 1)) (hi : i.1 < 2 * s) :
    edgeVertexSum (swaminathanJeyanthiVertexLabeling (2 * s + 1) k)
        (unicyclicEdgeEquiv (by omega : 3 ≤ 2 * s + 1) k (Sum.inl i)).1 =
      (s + 2 + sjPrefEven1 k s) + (i.1 + 1 + sjPrefAll k (i.1 + 1)) := by
  have hi1_val : (i + 1).1 = i.1 + 1 := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * s + 1),
      Nat.mod_eq_of_lt (by omega)]
  rw [edgeVertexSum_unicyclicEdgeEquiv_inl]
  by_cases he : Even i.1
  · obtain ⟨r, hir⟩ := he
    have hir' : i.1 = 2 * r := by omega
    have ho : ¬Even (i + 1).1 := Nat.not_even_iff_odd.mpr ⟨r, by omega⟩
    rw [sj_inl_even_eq k i ⟨r, hir⟩, sj_inl_odd_eq k (i + 1) ho, hi1_val, hir',
      show (2 * r) / 2 = r by omega, show (2 * r + 1) / 2 = r by omega, sjPrefAll_two_mul_add_one]
    omega
  · obtain ⟨r, hir⟩ := Nat.not_even_iff_odd.mp he
    have he1 : Even (i + 1).1 := ⟨r + 1, by omega⟩
    rw [sj_inl_odd_eq k i he, sj_inl_even_eq k (i + 1) he1, hi1_val, hir,
      show (2 * r + 1) / 2 = r by omega,
      show 2 * r + 1 + 1 = 2 * (r + 1) by omega,
      show 2 * (r + 1) / 2 = r + 1 by omega, sjPrefAll_two_mul]
    omega

private lemma sj_edge_inr {s : ℕ} (hs : 1 ≤ s) (k : Fin (2 * s + 1) → ℕ)
    (i : Fin (2 * s + 1)) (j : Fin (k i)) :
    edgeVertexSum (swaminathanJeyanthiVertexLabeling (2 * s + 1) k)
        (unicyclicEdgeEquiv (by omega : 3 ≤ 2 * s + 1) k (Sum.inr ⟨i, j⟩)).1 =
      (s + 2 + sjPrefEven1 k s) + 1 + (i.1 + sjPrefAll k i.1) + j.1 := by
  rw [edgeVertexSum_unicyclicEdgeEquiv_inr]
  by_cases he : Even i.1
  · obtain ⟨r, hir⟩ := he
    have hir' : i.1 = 2 * r := by omega
    rw [sj_inl_even_eq k i ⟨r, hir⟩, sj_inr_even_eq k i j ⟨r, hir⟩, hir',
      show (2 * r) / 2 = r by omega, sjPrefAll_two_mul]
    omega
  · obtain ⟨r, hir⟩ := Nat.not_even_iff_odd.mp he
    rw [sj_inl_odd_eq k i he, sj_inr_odd_eq k i j he, hir,
      show (2 * r + 1) / 2 = r by omega, sjPrefAll_two_mul_add_one]
    omega

private lemma bijOn_edgeVertexSum_swaminathanJeyanthi {s : ℕ} (hs : 1 ≤ s)
    (k : Fin (2 * s + 1) → ℕ) :
    Set.BijOn
      (fun e : (unicyclicPendantGraph (2 * s + 1) k).edgeSet ↦
        edgeVertexSum (swaminathanJeyanthiVertexLabeling (2 * s + 1) k) e.1)
      Set.univ
      (Set.Ico (s + 2 + sjPrefEven1 k s)
        ((s + 2 + sjPrefEven1 k s) + (unicyclicPendantGraph (2 * s + 1) k).edgeSet.ncard)) := by
  have hn : 3 ≤ 2 * s + 1 := by omega
  let eEquiv := unicyclicEdgeEquiv hn k
  let S₀ := s + 2 + sjPrefEven1 k s
  let pos : ℕ → ℕ := fun m ↦ m + sjPrefAll k m
  have hpos0 : pos 0 = 0 := by simp [pos, sjPrefAll]
  have hpos_lt : ∀ m, pos m < pos (m + 1) := sj_posAll_step k
  have hpos_step : ∀ (m : ℕ) (hm : m < 2 * s + 1),
      pos (m + 1) = pos m + 1 + k ⟨m, hm⟩ := fun m hm ↦ by
    dsimp only [pos]; rw [sjPrefAll_succ, dite_eq_left hm]; omega
  have hpos_n : pos (2 * s + 1) = (2 * s + 1) + ∑ i : Fin (2 * s + 1), k i := by
    dsimp only [pos]; rw [sjPrefAll_eq_sum]
  rw [edgeSet_ncard_unicyclicPendantGraph hn k]
  let g : (Fin (2 * s + 1) ⊕ Σ i : Fin (2 * s + 1), Fin (k i)) → ℕ := fun x ↦
    edgeVertexSum (swaminathanJeyanthiVertexLabeling (2 * s + 1) k) (eEquiv x).1
  have hg_bij : Set.BijOn g Set.univ
      (Set.Ico S₀ (S₀ + ((2 * s + 1) + ∑ i : Fin (2 * s + 1), k i))) := by
    rw [← Finset.coe_Ico]
    refine bijOn_of_mapsTo_of_surjOn ?_ ?_ ?_
    · rw [card_vertex_unicyclicPendantGraph, Nat.card_Ico]; omega
    · rintro (i | ⟨i, j⟩)
      · rw [Finset.mem_Ico]
        by_cases hi : i.1 = 2 * s
        · dsimp only [g, eEquiv]; rw [sj_edge_inl_last hs k i hi]; exact ⟨le_rfl, by omega⟩
        · have hi' : i.1 < 2 * s := by have := i.isLt; omega
          have h2 : pos (i.1 + 1) < pos (2 * s + 1) := strictMono_lt_of_lt hpos_lt (by omega)
          dsimp only [g, eEquiv]; rw [sj_edge_inl_lt hs k i hi']
          change S₀ ≤ S₀ + pos (i.1 + 1) ∧
            S₀ + pos (i.1 + 1) < S₀ + ((2 * s + 1) + ∑ t, k t)
          dsimp only [S₀]; omega
      · rw [Finset.mem_Ico]
        have hstep := hpos_step i.1 i.isLt
        rw [Fin.eta] at hstep
        have hle : pos (i.1 + 1) ≤ pos (2 * s + 1) := strictMono_le_of_le hpos_lt i.isLt
        dsimp only [g, eEquiv]; rw [sj_edge_inr hs k i j]
        change S₀ ≤ S₀ + 1 + pos i.1 + j.1 ∧
          S₀ + 1 + pos i.1 + j.1 < S₀ + ((2 * s + 1) + ∑ t, k t)
        dsimp only [S₀]; omega
    · intro m hm; rw [Finset.mem_Ico] at hm
      by_cases hm0 : m = S₀
      · refine ⟨Sum.inl ⟨2 * s, by omega⟩, ?_⟩
        dsimp only [g, eEquiv]; rw [sj_edge_inl_last hs k ⟨2 * s, by omega⟩ rfl, hm0]
      · obtain ⟨r, hrn, hr1, hr2⟩ := exists_Ioc_of_step pos (2 * s + 1) (m - S₀)
          (by rw [hpos0]; omega) (by omega)
        have hstep := hpos_step r hrn
        by_cases hmr : m - S₀ = pos (r + 1)
        · have hr2s : r < 2 * s := by
            by_contra hnot
            have hrs : r = 2 * s := by omega
            subst hrs; omega
          refine ⟨Sum.inl ⟨r, hrn⟩, ?_⟩
          dsimp only [g, eEquiv]; rw [sj_edge_inl_lt hs k ⟨r, hrn⟩ hr2s]
          change S₀ + pos (r + 1) = m; omega
        · let i : Fin (2 * s + 1) := ⟨r, hrn⟩
          have hj_lt : m - S₀ - 1 - pos r < k i := by dsimp only [i]; omega
          let j : Fin (k i) := ⟨m - S₀ - 1 - pos r, hj_lt⟩
          refine ⟨Sum.inr ⟨i, j⟩, ?_⟩
          dsimp only [g, eEquiv]; rw [sj_edge_inr hs k i j]
          change S₀ + 1 + pos r + (m - S₀ - 1 - pos r) = m; omega
  have hcomp : (fun e : (unicyclicPendantGraph (2 * s + 1) k).edgeSet ↦
      edgeVertexSum (swaminathanJeyanthiVertexLabeling (2 * s + 1) k) e.1) =
      g ∘ eEquiv.symm := by
    ext e; simp [g]
  rw [hcomp]
  exact hg_bij.comp eEquiv.symm.bijective.bijOn_univ

/-- For odd `n ≥ 3`, `swaminathanJeyanthiLabeling n k` is a super edge-magic total labeling of
`unicyclicPendantGraph n k` with magic constant
`2 * (∑ i with Even i.1, k i) + 3 * (∑ i with Odd i.1, k i) + 2 * n + (n - 1) / 2 + 2`. -/
theorem isSuperEdgeMagicTotalWith_swaminathanJeyanthiLabeling
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (k : Fin n → ℕ) :
    (unicyclicPendantGraph n k).IsSuperEdgeMagicTotalWith
      (swaminathanJeyanthiLabeling n k)
      (2 * (∑ i : Fin n with Even i.1, k i) + 3 * (∑ i : Fin n with Odd i.1, k i) +
        2 * n + (n - 1) / 2 + 2) := by
  obtain ⟨s, rfl⟩ := hodd
  have hs : 1 ≤ s := by omega
  have hdiv : (2 * s + 1 - 1) / 2 = s := by omega
  have hfV := bijOn_swaminathanJeyanthiVertexLabeling k
  rw [← natCard_vertex_unicyclicPendantGraph (2 * s + 1) k] at hfV
  have hsum_e := sjPrefEven1_eq_sum_odd k
  have hbijE := bijOn_edgeVertexSum_swaminathanJeyanthi hs k
  rw [hsum_e] at hbijE
  have hext := isSuperEdgeMagicTotalWith_superEdgeMagicExtend hfV hbijE
  have hsum_all := sum_filter_even_add_odd k
  have hc_eq :
      Nat.card (Fin (2 * s + 1) ⊕ Σ i : Fin (2 * s + 1), Fin (k i)) +
          (unicyclicPendantGraph (2 * s + 1) k).edgeSet.ncard +
          (s + 2 + ∑ i : Fin (2 * s + 1) with Odd i.1, k i) =
        2 * (∑ i : Fin (2 * s + 1) with Even i.1, k i) +
          3 * (∑ i : Fin (2 * s + 1) with Odd i.1, k i) +
          2 * (2 * s + 1) + (2 * s + 1 - 1) / 2 + 2 := by
    rw [natCard_vertex_unicyclicPendantGraph, edgeSet_ncard_unicyclicPendantGraph hn k, hdiv]
    omega
  rw [hc_eq] at hext
  simpa only [swaminathanJeyanthiLabeling_def, hdiv,
    show s + 2 + ∑ i : Fin (2 * s + 1) with Odd i.1, k i =
      (2 * s + 1 - 1) / 2 + 2 + ∑ i : Fin (2 * s + 1) with Odd i.1, k i by omega] using hext

/-- Every `unicyclicPendantGraph n k` on an odd cycle of length `n ≥ 3` is super edge-magic
total. -/
theorem unicyclicPendantGraph_isSuperEdgeMagicTotal {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (k : Fin n → ℕ) : (unicyclicPendantGraph n k).IsSuperEdgeMagicTotal :=
  ⟨swaminathanJeyanthiLabeling n k, _,
    isSuperEdgeMagicTotalWith_swaminathanJeyanthiLabeling hn hodd k⟩

/-- **Swaminathan–Jeyanthi upper bound on `superEdgeMagicTotalStrength`**: for odd `n ≥ 3`,
`sm(G(n; k_0, ..., k_{n-1}))` is at most
`2 * (∑_{i even} k i) + 3 * (∑_{i odd} k i) + 2 * n + (n - 1) / 2 + 2`. -/
theorem superEdgeMagicTotalStrength_unicyclicPendantGraph_le
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (k : Fin n → ℕ) :
    (unicyclicPendantGraph n k).superEdgeMagicTotalStrength ≤
      ((2 * (∑ i : Fin n with Even i.1, k i) + 3 * (∑ i : Fin n with Odd i.1, k i) +
        2 * n + (n - 1) / 2 + 2 : ℕ) : ℕ∞) :=
  superEdgeMagicTotalStrength_le_of_isSuperEdgeMagicTotalWith
    (edgeSet_nonempty_unicyclicPendantGraph hn k)
    (isSuperEdgeMagicTotalWith_swaminathanJeyanthiLabeling hn hodd k)

/-- **Swaminathan–Jeyanthi two-sided strength bounds**: for odd `n ≥ 3`, `q = n + ∑ i, k i`,
and any antitone permutation `k ∘ σ`, `unicyclicPendantGraph n k` is super edge-magic total and
its super edge-magic total strength `c` satisfies both the rearrangement lower bound and the
Swaminathan–Jeyanthi upper bound. -/
theorem theorem_uni {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (k : Fin n → ℕ)
    {σ : Equiv.Perm (Fin n)} (hanti : Antitone (k ∘ σ)) :
    (unicyclicPendantGraph n k).IsSuperEdgeMagicTotal ∧
      ∃ c : ℕ, (unicyclicPendantGraph n k).superEdgeMagicTotalStrength = (c : ℕ∞) ∧
        (2 : ℚ) * (n + ∑ i : Fin n, k i) + 2 +
            ((∑ j : Fin n, (j.1 : ℚ) * (k (σ j) : ℚ) + (n : ℚ) * ((n : ℚ) - 1) / 2) /
              ((n + ∑ i : Fin n, k i : ℕ) : ℚ)) ≤ (c : ℚ) ∧
        c ≤ 2 * (∑ i : Fin n with Even i.1, k i) + 3 * (∑ i : Fin n with Odd i.1, k i) +
          2 * n + (n - 1) / 2 + 2 := by
  have hsem := unicyclicPendantGraph_isSuperEdgeMagicTotal hn hodd k
  have hne := edgeSet_nonempty_unicyclicPendantGraph hn k
  obtain ⟨_, c, _, hc⟩ := exists_isSuperEdgeMagicTotalWith_eq hne hsem
  refine ⟨hsem, c, hc.symm,
    le_superEdgeMagicTotalStrength_unicyclicPendantGraph hn k hanti hc.symm, ?_⟩
  have hle := superEdgeMagicTotalStrength_unicyclicPendantGraph_le hn hodd k
  rw [← hc] at hle
  exact Nat.cast_le.mp hle

end TheoremUniUpperBound

end Papers.arxiv_2212_05329
