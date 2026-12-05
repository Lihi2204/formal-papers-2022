module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude-Alain Faure, "The last proof of
   extreme value theorem and intermediate value theorem", arXiv:2209.12682 (v1),
   https://arxiv.org/abs/2209.12682v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Faure's Interval Key-Lemma

Formalizes the interval additivity and local endpoint properties `(A)`, `(L)`, `(R)`, and `(r)`
together with Faure's Key-lemma on a nondegenerate closed real interval `[a, b]`.

## Main declarations

- `Papers.arxiv_2209_12682.IsAdditiveOn`: additivity `(A)` of an interval family `ℐ` on `[a, b]`.
- `Papers.arxiv_2209_12682.HasLeftLocalProperty`: left-neighborhood condition `(L)` on `]a, b]`.
- `Papers.arxiv_2209_12682.HasRightLocalProperty`: right-neighborhood condition `(R)` on `[a, b[`.
- `Papers.arxiv_2209_12682.HasWeakRightProperty`: weaker right-extension condition `(r)` on
  `[a, b[`.
- `Papers.arxiv_2209_12682.HasRightLocalProperty.toWeakRight`: implication `(R) → (r)`.
- `Papers.arxiv_2209_12682.keyLemma`: Faure's Key-lemma under `(A)`, `(L)`, and `(r)`.
- `Papers.arxiv_2209_12682.keyLemma_of_rightLocal`: Faure's Key-lemma under `(A)`, `(L)`, and
  `(R)`.
- `Papers.arxiv_2209_12682.keyLemma_nonvacuous_strictWeakRight`: unconditional non-degenerate
  joint-hypothesis witness for `keyLemma` showing `(r)` is strictly weaker than `(R)`.
- `Papers.arxiv_2209_12682.keyLemma_of_rightLocal_nonvacuous`: unconditional non-degenerate
  joint-hypothesis witness for `keyLemma_of_rightLocal`.

## Source correspondence

- `main.tex` (lines 47–78, `arXiv:2209.12682v1`): definitions of
  `(A)`, `(L)`, `(R)`, `(r)` and Key-lemma with its supremum proof.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_12682

/-- Condition `(A)` (additivity): whenever `[r, s]` and `[s, t]` belong to `ℐ` with
`a ≤ r ≤ s ≤ t ≤ b`, the joined interval `[r, t]` belongs to `ℐ`. -/
@[expose]
def IsAdditiveOn (a b : ℝ) (ℐ : Set (Set ℝ)) : Prop :=
  ∀ r s t : ℝ, a ≤ r → r ≤ s → s ≤ t → t ≤ b →
    Set.Icc r s ∈ ℐ → Set.Icc s t ∈ ℐ → Set.Icc r t ∈ ℐ

theorem isAdditiveOn_def (a b : ℝ) (ℐ : Set (Set ℝ)) :
    IsAdditiveOn a b ℐ ↔
      ∀ r s t : ℝ, a ≤ r → r ≤ s → s ≤ t → t ≤ b →
        Set.Icc r s ∈ ℐ → Set.Icc s t ∈ ℐ → Set.Icc r t ∈ ℐ :=
  Iff.rfl

@[simp]
theorem isAdditiveOn_iff (a b : ℝ) (ℐ : Set (Set ℝ)) :
    IsAdditiveOn a b ℐ ↔
      ∀ r s t : ℝ, a ≤ r → r ≤ s → s ≤ t → t ≤ b →
        Set.Icc r s ∈ ℐ → Set.Icc s t ∈ ℐ → Set.Icc r t ∈ ℐ :=
  Iff.rfl

/-- Condition `(L)`: for every `s ∈ ]a, b]`, there exists `0 < δ ≤ s - a` such that `[r, s] ∈ ℐ`
for all `r ∈ [s - δ, s[`. -/
@[expose]
def HasLeftLocalProperty (a b : ℝ) (ℐ : Set (Set ℝ)) : Prop :=
  ∀ s ∈ Set.Ioc a b, ∃ δ : ℝ, 0 < δ ∧ δ ≤ s - a ∧
    ∀ r ∈ Set.Ico (s - δ) s, Set.Icc r s ∈ ℐ

theorem hasLeftLocalProperty_def (a b : ℝ) (ℐ : Set (Set ℝ)) :
    HasLeftLocalProperty a b ℐ ↔
      ∀ s ∈ Set.Ioc a b, ∃ δ : ℝ, 0 < δ ∧ δ ≤ s - a ∧
        ∀ r ∈ Set.Ico (s - δ) s, Set.Icc r s ∈ ℐ :=
  Iff.rfl

@[simp]
theorem hasLeftLocalProperty_iff (a b : ℝ) (ℐ : Set (Set ℝ)) :
    HasLeftLocalProperty a b ℐ ↔
      ∀ s ∈ Set.Ioc a b, ∃ δ : ℝ, 0 < δ ∧ δ ≤ s - a ∧
        ∀ r ∈ Set.Ico (s - δ) s, Set.Icc r s ∈ ℐ :=
  Iff.rfl

/-- Condition `(R)`: for every `s ∈ [a, b[`, there exists `0 < δ ≤ b - s` such that `[s, t] ∈ ℐ`
for all `t ∈ ]s, s + δ]`. -/
@[expose]
def HasRightLocalProperty (a b : ℝ) (ℐ : Set (Set ℝ)) : Prop :=
  ∀ s ∈ Set.Ico a b, ∃ δ : ℝ, 0 < δ ∧ δ ≤ b - s ∧
    ∀ t ∈ Set.Ioc s (s + δ), Set.Icc s t ∈ ℐ

theorem hasRightLocalProperty_def (a b : ℝ) (ℐ : Set (Set ℝ)) :
    HasRightLocalProperty a b ℐ ↔
      ∀ s ∈ Set.Ico a b, ∃ δ : ℝ, 0 < δ ∧ δ ≤ b - s ∧
        ∀ t ∈ Set.Ioc s (s + δ), Set.Icc s t ∈ ℐ :=
  Iff.rfl

@[simp]
theorem hasRightLocalProperty_iff (a b : ℝ) (ℐ : Set (Set ℝ)) :
    HasRightLocalProperty a b ℐ ↔
      ∀ s ∈ Set.Ico a b, ∃ δ : ℝ, 0 < δ ∧ δ ≤ b - s ∧
        ∀ t ∈ Set.Ioc s (s + δ), Set.Icc s t ∈ ℐ :=
  Iff.rfl

/-- Condition `(r)`: for every `s ∈ [a, b[`, there exists `t ∈ ]s, b]` such that `[s, t] ∈ ℐ`. -/
@[expose]
def HasWeakRightProperty (a b : ℝ) (ℐ : Set (Set ℝ)) : Prop :=
  ∀ s ∈ Set.Ico a b, ∃ t ∈ Set.Ioc s b, Set.Icc s t ∈ ℐ

theorem hasWeakRightProperty_def (a b : ℝ) (ℐ : Set (Set ℝ)) :
    HasWeakRightProperty a b ℐ ↔
      ∀ s ∈ Set.Ico a b, ∃ t ∈ Set.Ioc s b, Set.Icc s t ∈ ℐ :=
  Iff.rfl

@[simp]
theorem hasWeakRightProperty_iff (a b : ℝ) (ℐ : Set (Set ℝ)) :
    HasWeakRightProperty a b ℐ ↔
      ∀ s ∈ Set.Ico a b, ∃ t ∈ Set.Ioc s b, Set.Icc s t ∈ ℐ :=
  Iff.rfl

/-- Condition `(R)` implies the weaker condition `(r)` by taking `t = s + δ`. -/
theorem HasRightLocalProperty.toWeakRight {a b : ℝ} {ℐ : Set (Set ℝ)}
    (hR : HasRightLocalProperty a b ℐ) : HasWeakRightProperty a b ℐ := by
  intro s hs
  obtain ⟨δ, hδ_pos, hδ_le, hδ_mem⟩ := hR s hs
  refine ⟨s + δ, ⟨by linarith, by linarith⟩, ?_⟩
  exact hδ_mem (s + δ) ⟨by linarith, le_rfl⟩

/-- The set `E = {a} ∪ {x ∈ ]a, b] | [a, x] ∈ ℐ}` used in Faure's supremum proof of the
Key-lemma. -/
@[expose]
def reachableSet (a b : ℝ) (ℐ : Set (Set ℝ)) : Set ℝ :=
  {a} ∪ {x ∈ Set.Ioc a b | Set.Icc a x ∈ ℐ}

theorem reachableSet_def (a b : ℝ) (ℐ : Set (Set ℝ)) :
    reachableSet a b ℐ = {a} ∪ {x ∈ Set.Ioc a b | Set.Icc a x ∈ ℐ} :=
  rfl

@[simp]
theorem mem_reachableSet_iff {a b : ℝ} {ℐ : Set (Set ℝ)} {x : ℝ} :
    x ∈ reachableSet a b ℐ ↔ x = a ∨ (x ∈ Set.Ioc a b ∧ Set.Icc a x ∈ ℐ) :=
  Iff.rfl

private lemma reachableSet_nonempty (a b : ℝ) (ℐ : Set (Set ℝ)) :
    (reachableSet a b ℐ).Nonempty :=
  ⟨a, Or.inl rfl⟩

private lemma reachableSet_bddAbove {a b : ℝ} (hab : a ≤ b) (ℐ : Set (Set ℝ)) :
    BddAbove (reachableSet a b ℐ) := by
  refine ⟨b, ?_⟩
  intro x hx
  rcases hx with rfl | ⟨hx_ioc, _⟩
  · exact hab
  · exact hx_ioc.2

private lemma sSup_reachableSet_mem {a b : ℝ} (hab : a < b) {ℐ : Set (Set ℝ)}
    (hA : IsAdditiveOn a b ℐ) (hL : HasLeftLocalProperty a b ℐ) :
    sSup (reachableSet a b ℐ) ∈ reachableSet a b ℐ := by
  set E := reachableSet a b ℐ
  set s := sSup E
  have hE_ne : E.Nonempty := reachableSet_nonempty a b ℐ
  have hE_bdd : BddAbove E := reachableSet_bddAbove hab.le ℐ
  have ha_le_s : a ≤ s := le_csSup hE_bdd (Or.inl rfl)
  have hs_le_b : s ≤ b := csSup_le hE_ne (by
    intro x hx
    rcases hx with rfl | ⟨hx_ioc, _⟩
    · exact hab.le
    · exact hx_ioc.2)
  rcases eq_or_lt_of_le ha_le_s with h_eq | ha_lt_s
  · exact Or.inl h_eq.symm
  · have hs_ioc : s ∈ Set.Ioc a b := ⟨ha_lt_s, hs_le_b⟩
    obtain ⟨δ, hδ_pos, hδ_le, hδ_mem⟩ := hL s hs_ioc
    obtain ⟨r, hr_mem, hr_gt⟩ := exists_lt_of_lt_csSup hE_ne (by linarith : s - δ < s)
    have hr_le_s : r ≤ s := le_csSup hE_bdd hr_mem
    rcases eq_or_lt_of_le hr_le_s with rfl | hr_lt_s
    · exact hr_mem
    · have hr_ico : r ∈ Set.Ico (s - δ) s := ⟨hr_gt.le, hr_lt_s⟩
      have hrs_in : Set.Icc r s ∈ ℐ := hδ_mem r hr_ico
      have has_in : Set.Icc a s ∈ ℐ := by
        rcases hr_mem with rfl | ⟨hr_ioc, har_in⟩
        · exact hrs_in
        · exact hA a r s le_rfl hr_ioc.1.le hr_lt_s.le hs_le_b har_in hrs_in
      exact Or.inr ⟨hs_ioc, has_in⟩

private lemma sSup_reachableSet_eq_right {a b : ℝ} (hab : a < b) {ℐ : Set (Set ℝ)}
    (hA : IsAdditiveOn a b ℐ) (hL : HasLeftLocalProperty a b ℐ)
    (hr : HasWeakRightProperty a b ℐ) :
    sSup (reachableSet a b ℐ) = b := by
  set E := reachableSet a b ℐ
  set s := sSup E
  have hE_ne : E.Nonempty := reachableSet_nonempty a b ℐ
  have hE_bdd : BddAbove E := reachableSet_bddAbove hab.le ℐ
  have ha_le_s : a ≤ s := le_csSup hE_bdd (Or.inl rfl)
  have hs_le_b : s ≤ b := csSup_le hE_ne (by
    intro x hx
    rcases hx with rfl | ⟨hx_ioc, _⟩
    · exact hab.le
    · exact hx_ioc.2)
  have hs_mem : s ∈ E := sSup_reachableSet_mem hab hA hL
  by_contra hs_ne_b
  have hs_lt_b : s < b := lt_of_le_of_ne hs_le_b hs_ne_b
  obtain ⟨t, ht_ioc, hst_in⟩ := hr s ⟨ha_le_s, hs_lt_b⟩
  have hat_in : Set.Icc a t ∈ ℐ := by
    rcases hs_mem with h_eq | ⟨hs_ioc, has_in⟩
    · rw [← h_eq]
      exact hst_in
    · exact hA a s t le_rfl hs_ioc.1.le ht_ioc.1.le ht_ioc.2 has_in hst_in
  have ht_mem : t ∈ E := Or.inr ⟨⟨lt_of_le_of_lt ha_le_s ht_ioc.1, ht_ioc.2⟩, hat_in⟩
  have ht_le_s : t ≤ s := le_csSup hE_bdd ht_mem
  linarith [ht_ioc.1]

/-- **Faure's Key-lemma** (`arXiv:2209.12682v1`): if an interval family `ℐ` on a nondegenerate
closed interval `[a, b]` (`a < b`) satisfies additivity `(A)`, the left local property `(L)`,
and the weak right property `(r)`, then `[a, b] ∈ ℐ`. -/
theorem keyLemma {a b : ℝ} (hab : a < b) {ℐ : Set (Set ℝ)}
    (hA : IsAdditiveOn a b ℐ) (hL : HasLeftLocalProperty a b ℐ)
    (hr : HasWeakRightProperty a b ℐ) :
    Set.Icc a b ∈ ℐ := by
  have hs_eq : sSup (reachableSet a b ℐ) = b := sSup_reachableSet_eq_right hab hA hL hr
  have hb_mem : b ∈ reachableSet a b ℐ := by
    nth_rw 2 [← hs_eq]
    exact sSup_reachableSet_mem hab hA hL
  rcases hb_mem with hba | ⟨_, hab_in⟩
  · exact absurd hba hab.ne'
  · exact hab_in

/-- Corollary of Faure's Key-lemma under additivity `(A)`, the left local property `(L)`, and
the right local property `(R)`. -/
theorem keyLemma_of_rightLocal {a b : ℝ} (hab : a < b) {ℐ : Set (Set ℝ)}
    (hA : IsAdditiveOn a b ℐ) (hL : HasLeftLocalProperty a b ℐ)
    (hR : HasRightLocalProperty a b ℐ) :
    Set.Icc a b ∈ ℐ :=
  keyLemma hab hA hL hR.toWeakRight

private lemma eq_of_Icc_eq_Icc {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : Set.Icc a b = Set.Icc c d) : a = c ∧ b = d := by
  have ha : a ∈ Set.Icc c d := by rw [← h]; exact ⟨le_rfl, hab⟩
  have hb : b ∈ Set.Icc c d := by rw [← h]; exact ⟨hab, le_rfl⟩
  have hc : c ∈ Set.Icc a b := by rw [h]; exact ⟨le_rfl, hcd⟩
  have hd : d ∈ Set.Icc a b := by rw [h]; exact ⟨hcd, le_rfl⟩
  exact ⟨le_antisymm hc.1 ha.1, le_antisymm hb.2 hd.2⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `keyLemma` on `[0, 1]`, showing
also that condition `(r)` is strictly weaker than `(R)`. -/
theorem keyLemma_nonvacuous_strictWeakRight :
    ∃ ℐ : Set (Set ℝ),
      IsAdditiveOn 0 1 ℐ ∧ HasLeftLocalProperty 0 1 ℐ ∧
      HasWeakRightProperty 0 1 ℐ ∧ ¬ HasRightLocalProperty 0 1 ℐ ∧
      Set.Icc (0 : ℝ) 1 ∈ ℐ ∧ Set.Icc (0 : ℝ) (1 / 2) ∉ ℐ := by
  let ℐ : Set (Set ℝ) :=
    {I | ∃ r s : ℝ, I = Set.Icc r s ∧ 0 ≤ r ∧ r < s ∧ s ≤ 1 ∧ (r = 0 → s = 1)}
  have hA : IsAdditiveOn 0 1 ℐ := by
    intro r s t hr0 hrs hst ht1 h1 h2
    obtain ⟨r₁, s₁, hI1, _, hr1s1, _, h01⟩ := h1
    obtain ⟨r₂, s₂, hI2, _, hr2s2, _, _⟩ := h2
    obtain ⟨rfl, rfl⟩ := eq_of_Icc_eq_Icc hrs hr1s1.le hI1
    obtain ⟨rfl, rfl⟩ := eq_of_Icc_eq_Icc hst hr2s2.le hI2
    refine ⟨r, t, rfl, hr0, lt_trans hr1s1 hr2s2, ht1, ?_⟩
    intro hr_zero
    have hs_one : s = 1 := h01 hr_zero
    linarith
  have hL : HasLeftLocalProperty 0 1 ℐ := by
    intro s hs
    refine ⟨s / 2, by linarith [hs.1], by linarith [hs.1], ?_⟩
    intro r hr
    refine ⟨r, s, rfl, by linarith [hs.1, hr.1], hr.2, hs.2, ?_⟩
    intro hr_zero
    linarith [hs.1, hr.1]
  have hr : HasWeakRightProperty 0 1 ℐ := by
    intro s hs
    exact ⟨1, ⟨hs.2, le_rfl⟩, ⟨s, 1, rfl, hs.1, hs.2, le_rfl, fun _ => rfl⟩⟩
  have hnotR : ¬ HasRightLocalProperty 0 1 ℐ := by
    intro hR
    obtain ⟨δ, hδ_pos, hδ_le, hδ_mem⟩ := hR 0 ⟨le_rfl, zero_lt_one⟩
    have hmem : Set.Icc (0 : ℝ) (δ / 2) ∈ ℐ :=
      hδ_mem (δ / 2) ⟨by linarith, by linarith⟩
    obtain ⟨r₁, s₁, hI, _, hr1s1, _, h01⟩ := hmem
    obtain ⟨hr1, hs1⟩ := eq_of_Icc_eq_Icc (by linarith) hr1s1.le hI
    have hs1_eq : s₁ = 1 := h01 hr1.symm
    linarith
  have h01 : Set.Icc (0 : ℝ) 1 ∈ ℐ := keyLemma zero_lt_one hA hL hr
  have hnot_half : Set.Icc (0 : ℝ) (1 / 2) ∉ ℐ := by
    rintro ⟨r₁, s₁, hI, _, hr1s1, _, h01'⟩
    obtain ⟨hr1, hs1⟩ := eq_of_Icc_eq_Icc (by linarith) hr1s1.le hI
    have hs1_eq : s₁ = 1 := h01' hr1.symm
    linarith
  exact ⟨ℐ, hA, hL, hr, hnotR, h01, hnot_half⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `keyLemma_of_rightLocal` on
`[0, 1]`. -/
theorem keyLemma_of_rightLocal_nonvacuous :
    ∃ ℐ : Set (Set ℝ),
      IsAdditiveOn 0 1 ℐ ∧ HasLeftLocalProperty 0 1 ℐ ∧
      HasRightLocalProperty 0 1 ℐ ∧
      Set.Icc (0 : ℝ) 1 ∈ ℐ ∧ Set.Icc (-1 : ℝ) 2 ∉ ℐ := by
  let ℐ : Set (Set ℝ) :=
    {I | ∃ r s : ℝ, I = Set.Icc r s ∧ 0 ≤ r ∧ r < s ∧ s ≤ 1}
  have hA : IsAdditiveOn 0 1 ℐ := by
    intro r s t hr0 hrs hst ht1 h1 _
    obtain ⟨r₁, s₁, hI1, _, hr1s1, _⟩ := h1
    obtain ⟨rfl, rfl⟩ := eq_of_Icc_eq_Icc hrs hr1s1.le hI1
    exact ⟨r, t, rfl, hr0, lt_of_lt_of_le hr1s1 hst, ht1⟩
  have hL : HasLeftLocalProperty 0 1 ℐ := by
    intro s hs
    refine ⟨s, hs.1, by linarith, ?_⟩
    intro r hr
    exact ⟨r, s, rfl, by linarith [hr.1], hr.2, hs.2⟩
  have hR : HasRightLocalProperty 0 1 ℐ := by
    intro s hs
    refine ⟨1 - s, by linarith [hs.2], le_rfl, ?_⟩
    intro t ht
    exact ⟨s, t, rfl, hs.1, ht.1, by linarith [ht.2]⟩
  have h01 : Set.Icc (0 : ℝ) 1 ∈ ℐ := keyLemma_of_rightLocal zero_lt_one hA hL hR
  have hnot_out : Set.Icc (-1 : ℝ) 2 ∉ ℐ := by
    rintro ⟨r₁, s₁, hI, hr1, hr1s1, _⟩
    obtain ⟨hr1_eq, _⟩ := eq_of_Icc_eq_Icc (by linarith) hr1s1.le hI
    linarith
  exact ⟨ℐ, hA, hL, hR, h01, hnot_out⟩

end Papers.arxiv_2209_12682
