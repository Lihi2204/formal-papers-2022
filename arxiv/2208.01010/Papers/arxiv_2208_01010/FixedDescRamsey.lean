module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Jin, István Tomon, "Ramsey numbers
   of semi-algebraic and semi-linear hypergraphs", arXiv:2208.01010,
   https://arxiv.org/abs/2208.01010, DOI: https://doi.org/10.1016/j.jctb.2023.07.002. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.SemiAlgebraicRamsey
public import Papers.arxiv_2208_01010.LinearOneOneOne
public import Papers.arxiv_2208_01010.AlternatingLowerBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Description Semi-Linear Ramsey Bounds (Theorem 20 and `(r, 1, 1)` Lower Bound)

This module formalizes the fixed-description results in Section 4 (`main.tex:909–923`) of Jin and
Tomon, *Ramsey numbers of semi-algebraic and semi-linear hypergraphs* (`arXiv:2208.01010`), under
standard Lean axioms inside `namespace Papers.arxiv_2208_01010`.

## Main declarations

- `Papers.arxiv_2208_01010.exists_constant_sign_subseq_of_deltaExp`: given a `Δ`-exponential
  sequence `y : Fin N₂ → ℝ` with `Δ > 2 r' (a_max / a_min) + 2`, extracts a subsequence `C₂` of
  size at least `(N₂ - K) / 2` (with `K` independent of the constant term `B`) on which
  `B + ∑ ℓ, a' ℓ * y (u ℓ)` has constant strict sign for all strictly increasing `u`.
- `Papers.arxiv_2208_01010.thm_fixed_desc_one_one_one`: **Theorem 20** (`main.tex:913–916`):
  for every fixed complexity-`(1, 1, 1)` description `(f, Φ)`, there exists `c = c(f, Φ) > 0`
  such that `semiAlgDescRamsey f Φ n n ≤ 2 ^ (c * n)` for all `n : ℕ`.
- `Papers.arxiv_2208_01010.exists_fixed_desc_r_one_one_lower`: **Fixed-description `(r, 1, 1)`
  lower bound** (`main.tex:920–922`): for every `r ≥ 4`, the primitive complexity-`(r, 1, 1)`
  description `(f, Φ)` satisfies `semiAlgDescRamsey f Φ n n ≥ 2 ^ (c * n ^ (r / 2 - 1))` for all
  `n ≥ 2`.
-/

public section

namespace Papers.arxiv_2208_01010

open Finset MvPolynomial SignType TauCeti TauCeti.UniformHypergraph

/-! ### 1. Constant-Sign Subsequence Extraction from a `Δ`-Exponential Sequence -/

section ConstantSignExtraction

private lemma dominating_index_sep {r' N₂ : ℕ} (hr' : 1 ≤ r') {Δ : ℝ} (hΔ : 1 ≤ Δ)
    (τ : ExpType) {y : Fin N₂ → ℝ} (hy : IsDeltaExpWith Δ τ y) :
    ∃ ℓ₀ : Fin r', ∀ (u : Fin r' → Fin N₂), StrictMono u →
      ∀ ℓ : Fin r', ℓ ≠ ℓ₀ → Δ * |y (u ℓ)| < |y (u ℓ₀)| := by
  cases τ with
  | posInc | negInc =>
    refine ⟨⟨r' - 1, by omega⟩, fun u hu ℓ hne ↦ ?_⟩
    have hlt : ℓ < ⟨r' - 1, by omega⟩ := by
      have hne_val : ℓ.1 ≠ r' - 1 := fun h ↦ hne (Fin.ext h)
      exact Fin.mk_lt_mk.mpr (by omega)
    exact hy.abs_lt_mul_abs hΔ (hu hlt)
  | posDec | negDec =>
    refine ⟨⟨0, hr'⟩, fun u hu ℓ hne ↦ ?_⟩
    have hlt : ⟨0, hr'⟩ < ℓ := by
      have hne_val : ℓ.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      exact Fin.mk_lt_mk.mpr (by omega)
    exact hy.abs_lt_mul_abs hΔ (hu hlt)

private lemma rest_sum_lt_half_main {r' N₂ : ℕ} (hr' : 1 ≤ r')
    {a' : Fin r' → ℝ} {a_min a_max Δ : ℝ} (ha_min : 0 < a_min)
    (ha_bounds : ∀ ℓ : Fin r', a_min ≤ |a' ℓ| ∧ |a' ℓ| ≤ a_max)
    (hΔ : 2 * (r' : ℝ) * (a_max / a_min) + 2 < Δ) (hN₂ : 2 ≤ N₂)
    {τ : ExpType} {y : Fin N₂ → ℝ} (hy : IsDeltaExpWith Δ τ y) (hΔ0 : 0 < Δ)
    (ℓ₀ : Fin r')
    (hsep : ∀ (u : Fin r' → Fin N₂), StrictMono u →
      ∀ ℓ : Fin r', ℓ ≠ ℓ₀ → Δ * |y (u ℓ)| < |y (u ℓ₀)|)
    (u : Fin r' → Fin N₂) (hu : StrictMono u) :
    |∑ ℓ ∈ univ.erase ℓ₀, a' ℓ * y (u ℓ)| < |a' ℓ₀ * y (u ℓ₀)| / 2 := by
  have hy_pos : 0 < |y (u ℓ₀)| := hy.abs_pos hN₂ hΔ0 (u ℓ₀)
  have ha0_pos : 0 < |a' ℓ₀| := lt_of_lt_of_le ha_min (ha_bounds ℓ₀).1
  have hmain_pos : 0 < |a' ℓ₀ * y (u ℓ₀)| := by
    rw [abs_mul]; exact mul_pos ha0_pos hy_pos
  have hterm : ∀ ℓ ∈ univ.erase ℓ₀,
      |a' ℓ * y (u ℓ)| < |a' ℓ₀ * y (u ℓ₀)| / (2 * (r' : ℝ)) := by
    intro ℓ hℓ
    have hne : ℓ ≠ ℓ₀ := (mem_erase.mp hℓ).1
    have hsepℓ := hsep u hu ℓ hne
    have hr'R : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast hr'
    have hΔa : 2 * (r' : ℝ) * a_max < Δ * a_min := by
      have hmul := mul_lt_mul_of_pos_right hΔ ha_min
      have hdiv : 2 * (r' : ℝ) * (a_max / a_min) * a_min = 2 * (r' : ℝ) * a_max := by
        rw [mul_assoc, div_mul_cancel₀ _ ha_min.ne']
      linarith
    have hyℓ_nn : 0 ≤ |y (u ℓ)| := abs_nonneg _
    have h1 : 2 * (r' : ℝ) * |a' ℓ * y (u ℓ)| ≤ 2 * (r' : ℝ) * (a_max * |y (u ℓ)|) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (ha_bounds ℓ).2 hyℓ_nn) (by positivity)
    have h2 : 2 * (r' : ℝ) * (a_max * |y (u ℓ)|) ≤ Δ * a_min * |y (u ℓ)| := by
      have hmul : (2 * (r' : ℝ) * a_max) * |y (u ℓ)| ≤ (Δ * a_min) * |y (u ℓ)| :=
        mul_le_mul_of_nonneg_right hΔa.le hyℓ_nn
      linarith
    have h3 : Δ * a_min * |y (u ℓ)| < a_min * |y (u ℓ₀)| := by
      have hmul := mul_lt_mul_of_pos_left hsepℓ ha_min
      linarith
    have h4 : a_min * |y (u ℓ₀)| ≤ |a' ℓ₀ * y (u ℓ₀)| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (ha_bounds ℓ₀).1 hy_pos.le
    have hstrict : 2 * (r' : ℝ) * |a' ℓ * y (u ℓ)| < |a' ℓ₀ * y (u ℓ₀)| := by linarith
    exact (lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * (r' : ℝ))).mpr hstrict
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
  rcases (univ.erase ℓ₀).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.sum_empty]
    exact half_pos hmain_pos
  · have hlt := Finset.sum_lt_sum_of_nonempty hne hterm
    have hcard_le : ((univ.erase ℓ₀).card : ℝ) ≤ (r' : ℝ) := by
      have hcard : (univ.erase ℓ₀).card ≤ r' := by
        have hle := card_le_card (erase_subset ℓ₀ univ)
        simp only [card_univ, Fintype.card_fin] at hle
        exact hle
      exact_mod_cast hcard
    have hconst : ∑ _ℓ ∈ univ.erase ℓ₀, |a' ℓ₀ * y (u ℓ₀)| / (2 * (r' : ℝ)) ≤
        |a' ℓ₀ * y (u ℓ₀)| / 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hr'0 : (r' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc ((univ.erase ℓ₀).card : ℝ) * (|a' ℓ₀ * y (u ℓ₀)| / (2 * (r' : ℝ)))
          ≤ (r' : ℝ) * (|a' ℓ₀ * y (u ℓ₀)| / (2 * (r' : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = |a' ℓ₀ * y (u ℓ₀)| / 2 := by field_simp [hr'0]
    exact hlt.trans_le hconst

private lemma sum_sign_of_dom {r' N₂ : ℕ} {a' : Fin r' → ℝ} {y : Fin N₂ → ℝ} (B : ℝ)
    (ℓ₀ : Fin r') (C₂ : Finset (Fin N₂))
    (hsign : (∀ j : Fin N₂, 0 < a' ℓ₀ * y j) ∨ (∀ j : Fin N₂, a' ℓ₀ * y j < 0))
    (hdom : ∀ (u : Fin r' → Fin N₂), StrictMono u → (∀ ℓ, u ℓ ∈ C₂) →
      |B + ∑ ℓ ∈ univ.erase ℓ₀, a' ℓ * y (u ℓ)| < |a' ℓ₀ * y (u ℓ₀)|) :
    (∀ u : Fin r' → Fin N₂, StrictMono u → (∀ ℓ, u ℓ ∈ C₂) →
        0 < B + ∑ ℓ : Fin r', a' ℓ * y (u ℓ)) ∨
      (∀ u : Fin r' → Fin N₂, StrictMono u → (∀ ℓ, u ℓ ∈ C₂) →
        B + ∑ ℓ : Fin r', a' ℓ * y (u ℓ) < 0) := by
  have hsplit : ∀ u : Fin r' → Fin N₂,
      B + ∑ ℓ : Fin r', a' ℓ * y (u ℓ) =
        a' ℓ₀ * y (u ℓ₀) + (B + ∑ ℓ ∈ univ.erase ℓ₀, a' ℓ * y (u ℓ)) := by
    intro u
    rw [← Finset.add_sum_erase univ (fun ℓ ↦ a' ℓ * y (u ℓ)) (mem_univ ℓ₀)]
    ring
  rcases hsign with hpos | hneg
  · left
    intro u hu hmem
    have hlt := hdom u hu hmem
    rw [abs_of_pos (hpos (u ℓ₀))] at hlt
    have hab := abs_lt.mp hlt
    rw [hsplit u]
    linarith
  · right
    intro u hu hmem
    have hlt := hdom u hu hmem
    rw [abs_of_neg (hneg (u ℓ₀))] at hlt
    have hab := abs_lt.mp hlt
    rw [hsplit u]
    linarith

/-- Given a `Δ`-exponential sequence `y : Fin N₂ → ℝ` with `Δ > 2 r' (a_max / a_min) + 2`,
there exists a subset `C₂ ⊆ Fin N₂` of size at least `(N₂ - K) / 2` (where `K` depends only on
`r', a_min, a_max, Δ`, independent of `B`) on which `B + ∑ ℓ, a' ℓ * y (u ℓ)` has constant
strict sign for all strictly increasing `u : Fin r' → C₂`. -/
lemma exists_constant_sign_subseq_of_deltaExp {r' N₂ : ℕ} (hr' : 1 ≤ r')
    {a' : Fin r' → ℝ} {a_min a_max Δ : ℝ} (ha_min : 0 < a_min)
    (ha_bounds : ∀ ℓ : Fin r', a_min ≤ |a' ℓ| ∧ |a' ℓ| ≤ a_max)
    (hΔ : 2 * (r' : ℝ) * (a_max / a_min) + 2 < Δ) (hN₂ : 2 ≤ N₂)
    {y : Fin N₂ → ℝ} (hy : IsDeltaExp Δ y) (B : ℝ) :
    ∃ C₂ : Finset (Fin N₂),
      N₂ ≤ 2 * #C₂ + (⌊Real.log (4 * (r' : ℝ) * a_max / a_min) / Real.log Δ⌋₊ + 1) ∧
      ((∀ u : Fin r' → Fin N₂, StrictMono u → (∀ ℓ, u ℓ ∈ C₂) →
          0 < B + ∑ ℓ : Fin r', a' ℓ * y (u ℓ)) ∨
        (∀ u : Fin r' → Fin N₂, StrictMono u → (∀ ℓ, u ℓ ∈ C₂) →
          B + ∑ ℓ : Fin r', a' ℓ * y (u ℓ) < 0)) := by
  have ha_le : a_min ≤ a_max := (ha_bounds ⟨0, hr'⟩).1.trans (ha_bounds ⟨0, hr'⟩).2
  have ha_max : 0 < a_max := lt_of_lt_of_le ha_min ha_le
  have hr'R : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'
  have hratio_ge1 : 1 ≤ a_max / a_min := (one_le_div ha_min).mpr ha_le
  have hΔ_gt4 : 4 < Δ := by
    have hprod : 1 ≤ (r' : ℝ) * (a_max / a_min) := by nlinarith
    linarith
  have hΔ0 : 0 < Δ := by linarith
  have hΔ1 : 1 < Δ := by linarith
  rw [isDeltaExp_iff] at hy
  rcases hy with ⟨τ, hτ⟩
  obtain ⟨ℓ₀, hsep⟩ := dominating_index_sep hr' hΔ1.le τ hτ
  have hconst_main :
      (∀ j : Fin N₂, 0 < a' ℓ₀ * y j) ∨ (∀ j : Fin N₂, a' ℓ₀ * y j < 0) := by
    have ha0_ne : a' ℓ₀ ≠ 0 := by
      intro h0
      have h1 := (ha_bounds ℓ₀).1
      rw [h0, abs_zero] at h1
      linarith
    have hy_exp : IsDeltaExp Δ y := isDeltaExp_iff.mpr ⟨τ, hτ⟩
    rcases hy_exp.const_sign hN₂ hΔ0 with hy_pos | hy_neg
    · rcases lt_or_gt_of_ne ha0_ne with ha_neg | ha_pos
      · exact Or.inr fun j ↦ mul_neg_of_neg_of_pos ha_neg (hy_pos j)
      · exact Or.inl fun j ↦ mul_pos ha_pos (hy_pos j)
    · rcases lt_or_gt_of_ne ha0_ne with ha_neg | ha_pos
      · exact Or.inl fun j ↦ mul_pos_of_neg_of_neg ha_neg (hy_neg j)
      · exact Or.inr fun j ↦ mul_neg_of_pos_of_neg ha_pos (hy_neg j)
  by_cases hB0 : B = 0
  · subst hB0
    refine ⟨univ, by rw [card_fin]; omega, ?_⟩
    refine sum_sign_of_dom 0 ℓ₀ univ hconst_main fun u hu _ ↦ ?_
    rw [zero_add]
    have hmain_pos : 0 < |a' ℓ₀ * y (u ℓ₀)| := by
      rw [abs_mul]
      exact mul_pos (lt_of_lt_of_le ha_min (ha_bounds ℓ₀).1) (hτ.abs_pos hN₂ hΔ0 (u ℓ₀))
    have hrest := rest_sum_lt_half_main hr' ha_min ha_bounds hΔ hN₂ hτ hΔ0 ℓ₀ hsep u hu
    linarith
  · set A : ℝ := |B| / (2 * (r' : ℝ) * a_max)
    set U : ℝ := 2 * |B| / a_min
    have hB_pos : 0 < |B| := abs_pos.mpr hB0
    have hA_pos : 0 < A := by dsimp only [A]; positivity
    have hAU : A ≤ U := by
      dsimp only [A, U]
      refine div_le_div₀ (by positivity) ?_ ha_min ?_
      · linarith
      · have h1 : a_min ≤ 2 * (r' : ℝ) * a_max := by nlinarith
        exact h1
    have hUA_eq : U / A = 4 * (r' : ℝ) * a_max / a_min := by
      have hr'0 : (r' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [A, U]
      field_simp [hB_pos.ne', ha_min.ne', ha_max.ne', hr'0]
      ring
    let S_lo : Finset (Fin N₂) := univ.filter fun j ↦ |y j| < A
    let Mid : Finset (Fin N₂) := univ.filter fun j ↦ A ≤ |y j| ∧ |y j| ≤ U
    let S_hi : Finset (Fin N₂) := univ.filter fun j ↦ U < |y j|
    have hMid_le : #Mid ≤ ⌊Real.log (4 * (r' : ℝ) * a_max / a_min) / Real.log Δ⌋₊ + 1 := by
      rw [← hUA_eq]
      exact (isDeltaExp_iff.mpr ⟨τ, hτ⟩).card_mem_Icc_le hΔ1 hA_pos hAU
        fun j hj ↦ (mem_filter.mp hj).2
    have hcov : (univ : Finset (Fin N₂)) ⊆ S_lo ∪ (Mid ∪ S_hi) := by
      intro j _
      rcases lt_or_ge |y j| A with hlo | hgeA
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ j, hlo⟩)
      · rcases le_or_gt |y j| U with hleU | hhi
        · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ j, hgeA, hleU⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ j, hhi⟩))
    have hN₂_sum : N₂ ≤ #S_lo + #Mid + #S_hi := by
      calc N₂ = #(univ : Finset (Fin N₂)) := (card_fin N₂).symm
        _ ≤ #(S_lo ∪ (Mid ∪ S_hi)) := card_le_card hcov
        _ ≤ #S_lo + #(Mid ∪ S_hi) := card_union_le _ _
        _ ≤ #S_lo + (#Mid + #S_hi) := Nat.add_le_add_left (card_union_le _ _) _
        _ = #S_lo + #Mid + #S_hi := by omega
    by_cases hlo_hi : #S_hi ≤ #S_lo
    · refine ⟨S_lo, by omega, ?_⟩
      have hbound_lo : ∀ (u : Fin r' → Fin N₂), (∀ ℓ, u ℓ ∈ S_lo) →
          |∑ ℓ : Fin r', a' ℓ * y (u ℓ)| < |B| := by
        intro u hmem
        have hterm : ∀ ℓ ∈ (univ : Finset (Fin r')),
            |a' ℓ * y (u ℓ)| < |B| / (2 * (r' : ℝ)) := by
          intro ℓ _
          have hy_lt : |y (u ℓ)| < A := (mem_filter.mp (hmem ℓ)).2
          have ha_le_max : |a' ℓ| ≤ a_max := (ha_bounds ℓ).2
          calc |a' ℓ * y (u ℓ)| = |a' ℓ| * |y (u ℓ)| := abs_mul _ _
            _ ≤ a_max * |y (u ℓ)| := mul_le_mul_of_nonneg_right ha_le_max (abs_nonneg _)
            _ < a_max * A := mul_lt_mul_of_pos_left hy_lt ha_max
            _ = |B| / (2 * (r' : ℝ)) := by
                dsimp only [A]
                have hr'0 : (r' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                field_simp [ha_max.ne', hr'0]
        have hne : (univ : Finset (Fin r')).Nonempty := ⟨⟨0, hr'⟩, mem_univ _⟩
        have hsum_lt := Finset.sum_lt_sum_of_nonempty hne hterm
        have hsum_eq : ∑ _ℓ ∈ (univ : Finset (Fin r')), |B| / (2 * (r' : ℝ)) = |B| / 2 := by
          rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hr'0 : (r' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hr'0]
        have hle := Finset.abs_sum_le_sum_abs (fun ℓ ↦ a' ℓ * y (u ℓ)) univ
        linarith
      rcases lt_or_gt_of_ne hB0 with hBneg | hBpos
      · right
        intro u _ hmem
        have hab := abs_lt.mp (hbound_lo u hmem)
        rw [abs_of_neg hBneg] at hab
        linarith
      · left
        intro u _ hmem
        have hab := abs_lt.mp (hbound_lo u hmem)
        rw [abs_of_pos hBpos] at hab
        linarith
    · refine ⟨S_hi, by omega, ?_⟩
      refine sum_sign_of_dom B ℓ₀ S_hi hconst_main fun u hu hmem ↦ ?_
      have hy_gt : U < |y (u ℓ₀)| := (mem_filter.mp (hmem ℓ₀)).2
      have hB_lt_half : |B| < |a' ℓ₀ * y (u ℓ₀)| / 2 := by
        have h1 : 2 * |B| < a_min * |y (u ℓ₀)| := by
          have hmul := mul_lt_mul_of_pos_left hy_gt ha_min
          have heq : a_min * U = 2 * |B| := by
            dsimp only [U]
            field_simp [ha_min.ne']
          linarith
        have h2 : a_min * |y (u ℓ₀)| ≤ |a' ℓ₀ * y (u ℓ₀)| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (ha_bounds ℓ₀).1 (abs_nonneg _)
        linarith
      have hrest := rest_sum_lt_half_main hr' ha_min ha_bounds hΔ hN₂ hτ hΔ0 ℓ₀ hsep u hu
      have htri : |B + ∑ ℓ ∈ univ.erase ℓ₀, a' ℓ * y (u ℓ)| ≤
          |B| + |∑ ℓ ∈ univ.erase ℓ₀, a' ℓ * y (u ℓ)| := abs_add_le _ _
      linarith

end ConstantSignExtraction

/-! ### 2. Theorem 20: Fixed Complexity-`(1, 1, 1)` Upper Bound (`2^{O(n)}`) -/

section Theorem20

private lemma exists_hom_of_constant_signVec {r N : ℕ} (P : Fin N → Fin 1 → ℝ)
    (f : Fin 1 → MvPolynomial (Fin r × Fin 1) ℝ) (Φ : (Fin 1 → SignType) → Bool)
    (hconst : ∀ v₁ v₂ : Fin r → Fin N, semiAlgSignVec P f v₁ = semiAlgSignVec P f v₂) :
    (semiAlgHypergraph P f Φ).IsClique univ ∨ (semiAlgHypergraph P f Φ).IsStrongIndep univ := by
  by_cases hr0 : r = 0
  · subst hr0
    exact isHom_of_signVec_const (semiAlgSignVec P f Fin.elim0) fun e he _ ↦
      hconst (e.orderEmbOfFin he) Fin.elim0
  · rcases lt_or_ge N r with hNr | hrN
    · right
      rw [isStrongIndep_iff]
      intro e he_mem _
      have he : #e = r := (semiAlgHypergraph P f Φ).edge_card e he_mem
      have hle : #e ≤ N := by simpa [card_fin] using card_le_card (subset_univ e)
      omega
    · obtain ⟨e₀, _, he₀⟩ := Finset.exists_subset_card_eq (by simpa [card_fin] using hrN :
        r ≤ #(univ : Finset (Fin N)))
      exact isHom_of_signVec_const (semiAlgSignVec P f (e₀.orderEmbOfFin he₀)) fun e he _ ↦
        hconst (e.orderEmbOfFin he) (e₀.orderEmbOfFin he₀)

private lemma semiAlgDescRamsey_le_n_of_const_eval {r : ℕ}
    (f : Fin 1 → MvPolynomial (Fin r × Fin 1) ℝ) (Φ : (Fin 1 → SignType) → Bool)
    (hconst : ∀ {N : ℕ} (P : Fin N → Fin 1 → ℝ) (v₁ v₂ : Fin r → Fin N),
      semiAlgEval P (f 0) v₁ = semiAlgEval P (f 0) v₂) (n : ℕ) :
    semiAlgDescRamsey f Φ n n ≤ n := by
  rw [semiAlgDescRamsey_le_iff, isSemiAlgDescRamsey_iff]
  intro H ⟨σ, P, hEq⟩
  have hsv : ∀ v₁ v₂ : Fin r → Fin (Fintype.card (Fin n)),
      semiAlgSignVec P f v₁ = semiAlgSignVec P f v₂ := by
    intro v₁ v₂
    ext j
    rw [semiAlgSignVec_apply, semiAlgSignVec_apply, Fin.eq_zero j, hconst P v₁ v₂]
  rcases exists_hom_of_constant_signVec P f Φ hsv with hcl | hind
  · left
    rw [← cliqueNum_mapEquiv σ H, hEq]
    simpa [card_univ, Fintype.card_fin] using hcl.card_le_cliqueNum
  · right
    rw [← indepNum_mapEquiv σ H, hEq]
    simpa [card_univ, Fintype.card_fin] using hind.card_le_indepNum

private lemma fixed_desc_const_case_bound {r : ℕ}
    (f : Fin 1 → MvPolynomial (Fin r × Fin 1) ℝ) (Φ : (Fin 1 → SignType) → Bool)
    (hconst : ∀ {N : ℕ} (P : Fin N → Fin 1 → ℝ) (v₁ v₂ : Fin r → Fin N),
      semiAlgEval P (f 0) v₁ = semiAlgEval P (f 0) v₂) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, (semiAlgDescRamsey f Φ n n : ℝ) ≤ (2 : ℝ) ^ (c * (n : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 / Real.log 2, div_pos zero_lt_one hlog2, fun n ↦ ?_⟩
  have hle : semiAlgDescRamsey f Φ n n ≤ n := semiAlgDescRamsey_le_n_of_const_eval f Φ hconst n
  have hexp_eq : (2 : ℝ) ^ (1 / Real.log 2 * (n : ℝ)) = Real.exp (n : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    field_simp [hlog2.ne']
  have hn_exp : (n : ℝ) ≤ Real.exp (n : ℝ) := by linarith [Real.add_one_le_exp (n : ℝ)]
  exact (Nat.cast_le.mpr hle).trans (hn_exp.trans_eq hexp_eq.symm)

private lemma fixed_desc_small_n {r : ℕ} (hr : 1 ≤ r)
    (f : Fin 1 → MvPolynomial (Fin r × Fin 1) ℝ) (hf : (f 0).totalDegree ≤ 1)
    (Φ : (Fin 1 → SignType) → Bool) {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : n < 2) :
    (semiAlgDescRamsey f Φ n n : ℝ) ≤ (2 : ℝ) ^ (c * (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · have hle0 : semiAlgDescRamsey f Φ 0 0 ≤ 0 :=
      (semiAlgDescRamsey_le_semiAlgRamsey (f := f) (Φ := Φ)
        (fun j ↦ Fin.eq_zero j ▸ hf) 0 0).trans (semiAlgRamsey_zero_left r 1 1 1 0).le
    have h0 : semiAlgDescRamsey f Φ 0 0 = 0 := Nat.eq_zero_of_le_zero hle0
    rw [h0, Nat.cast_zero, mul_zero, Real.rpow_zero]
    norm_num
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    have hle1 : semiAlgDescRamsey f Φ 1 1 ≤ 1 := by
      refine (semiAlgDescRamsey_le_semiAlgRamsey (f := f) (Φ := Φ)
        (fun j ↦ Fin.eq_zero j ▸ hf) 1 1).trans ?_
      rcases eq_or_lt_of_le hr with rfl | hr2
      · rw [semiAlgRamsey_self_left le_rfl le_rfl]
      · rw [semiAlgRamsey_eq_min_of_lt (Or.inl hr2)]; simp
    have hleR : (semiAlgDescRamsey f Φ 1 1 : ℝ) ≤ 1 := by exact_mod_cast hle1
    have hexp1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c * ((1 : ℕ) : ℝ)) := by
      rw [Nat.cast_one, mul_one]
      exact Real.one_le_rpow (by norm_num) hc.le
    exact hleR.trans hexp1

private lemma fixed_desc_injective_hom_step {r r' N₁ n : ℕ} (hr'1 : 1 ≤ r')
    (π : Fin r' ↪o Fin r) (P : Fin N₁ → Fin 1 → ℝ)
    (f : Fin 1 → MvPolynomial (Fin r × Fin 1) ℝ) (hf : (f 0).totalDegree ≤ 1)
    (Φ : (Fin 1 → SignType) → Bool)
    (a : Fin r → ℝ) (ha_eq : a = fun i ↦ (f 0).coeff (Finsupp.single (i, 0) 1))
    (ha_zero : ∀ i : Fin r, (∀ ℓ : Fin r', π ℓ ≠ i) → a i = 0)
    (a' : Fin r' → ℝ) (ha'_eq : a' = fun ℓ ↦ a (π ℓ))
    (ha' : ∀ ℓ : Fin r', a' ℓ ≠ 0)
    {a_min a_max Δ c₁ : ℝ} (ha_min : 0 < a_min)
    (ha_bounds : ∀ ℓ : Fin r', a_min ≤ |a' ℓ| ∧ |a' ℓ| ≤ a_max)
    (hΔ_gt : 2 * (r' : ℝ) * (a_max / a_min) + 2 < Δ) {N₁₀ K : ℕ}
    (hK_eq : K = ⌊Real.log (4 * (r' : ℝ) * a_max / a_min) / Real.log Δ⌋₊ + 1)
    (hexp : ∀ (N : ℕ), N₁₀ ≤ N → ∀ M : Matrix (Fin 1) (Fin N) ℝ,
      (∀ i : Fin 1, Function.Injective (M i)) →
      ∃ (N₂ : ℕ) (ι : Fin N₂ ↪o Fin N) (s : Fin 1 → ℝ),
        c₁ * (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) ≤ (N₂ : ℝ) ∧
          2 ≤ N₂ ∧ ∀ i : Fin 1, IsDeltaExp Δ (fun j ↦ M i (ι j) + s i))
    (hx_inj : Function.Injective (fun u ↦ P u 0)) (hn1 : 1 ≤ n)
    (hN₁_N₁₀ : N₁₀ ≤ N₁) (hN₁_poly : n + r' * n ^ r' ≤ N₁)
    (hN₁_exp : 2 * (n : ℝ) + (K : ℝ) ≤ c₁ * Real.log (N₁ : ℝ)) :
    ∃ C₁ : Finset (Fin N₁), n ≤ #C₁ ∧
      ((semiAlgHypergraph P f Φ).IsClique C₁ ∨
        (semiAlgHypergraph P f Φ).IsStrongIndep C₁) := by
  subst ha_eq ha'_eq
  by_cases hΦ_eq : Φ (fun _ ↦ 1) = Φ (fun _ ↦ -1)
  · by_cases hΦ0 : Φ (fun _ ↦ 0) = Φ (fun _ ↦ 1)
    · have hnN₁ : n ≤ N₁ := by omega
      refine ⟨univ, by simpa [card_fin] using hnN₁,
        isHom_of_phi_const (Φ (fun _ ↦ 1)) fun e he _ ↦ ?_⟩
      have hs_const : ∀ s : Fin 1 → SignType, Φ s = Φ (fun _ ↦ 1) := by
        intro s
        have hseq : s = fun _ ↦ s 0 := funext fun j ↦ by rw [Fin.eq_zero j]
        rw [hseq]
        cases hs0 : s 0 with
        | zero => exact hΦ0
        | pos => rfl
        | neg => exact hΦ_eq.symm
      exact hs_const _
    · set b0 : ℝ := (f 0).coeff 0
      obtain ⟨C₁, hC₁_card, hC₁_free⟩ := exists_zeroFree_subset_of_linear_injective
        hr'1 hx_inj ha' b0 hn1 hN₁_poly
      refine ⟨C₁, hC₁_card.symm.le,
        isHom_of_phi_const (Φ (fun _ ↦ 1)) fun e he heC₁ ↦ ?_⟩
      let w : Fin r ↪o Fin N₁ := e.orderEmbOfFin he
      have hnz : semiAlgEval P (f 0) w ≠ 0 := by
        rw [semiAlgEval_fin1_deg1 P hf w]
        have hsupp_sum : ∑ i : Fin r,
            (f 0).coeff (Finsupp.single (i, 0) 1) * P (w i) 0 =
            ∑ i ∈ univ.image π, (f 0).coeff (Finsupp.single (i, 0) 1) * P (w i) 0 := by
          rw [← Finset.sum_subset (subset_univ (univ.image π))]
          intro i _ hi
          have hzero := ha_zero i fun ℓ hℓ ↦ hi (mem_image.mpr ⟨ℓ, mem_univ ℓ, hℓ⟩)
          simp [hzero]
        have hpi_sum : ∑ i ∈ univ.image π,
            (f 0).coeff (Finsupp.single (i, 0) 1) * P (w i) 0 =
            ∑ ℓ : Fin r', (f 0).coeff (Finsupp.single (π ℓ, 0) 1) * P (w (π ℓ)) 0 :=
          Finset.sum_image (fun x _ y _ hxy ↦ π.injective hxy)
        change b0 + ∑ i : Fin r, (f 0).coeff (Finsupp.single (i, 0) 1) * P (w i) 0 ≠ 0
        rw [hsupp_sum, hpi_sum]
        exact hC₁_free (w ∘ π) (w.strictMono.comp π.strictMono)
          fun ℓ ↦ heC₁ (orderEmbOfFin_mem e he (π ℓ))
      have heq_vec : semiAlgSignVec P f w =
          fun _ ↦ SignType.sign (semiAlgEval P (f 0) w) := by
        ext j; rw [semiAlgSignVec_apply, Fin.eq_zero j]
      rw [heq_vec]
      rcases lt_or_gt_of_ne hnz with hlt | hgt
      · rw [_root_.sign_neg hlt, hΦ_eq]
      · rw [_root_.sign_pos hgt]
  · suffices hmain : ∀ (Φ' : (Fin 1 → SignType) → Bool),
        Φ' (fun _ ↦ 1) = false → Φ' (fun _ ↦ -1) = true →
        ∃ C₁ : Finset (Fin N₁), n ≤ #C₁ ∧
          ((semiAlgHypergraph P f Φ').IsClique C₁ ∨
            (semiAlgHypergraph P f Φ').IsStrongIndep C₁) by
      cases hΦ1 : Φ (fun _ ↦ 1) with
      | false =>
        have hΦm1 : Φ (fun _ ↦ -1) = true := by
          cases h : Φ (fun _ ↦ -1)
          · exact absurd (hΦ1.trans h.symm) hΦ_eq
          · rfl
        exact hmain Φ hΦ1 hΦm1
      | true =>
        have hΦm1 : Φ (fun _ ↦ -1) = false := by
          cases h : Φ (fun _ ↦ -1)
          · rfl
          · exact absurd (hΦ1.trans h.symm) hΦ_eq
        obtain ⟨C₁, hC₁_card, hC₁_hom⟩ :=
          hmain (fun s ↦ !Φ s) (by simp [hΦ1]) (by simp [hΦm1])
        rw [← compl_semiAlgHypergraph] at hC₁_hom
        refine ⟨C₁, hC₁_card, ?_⟩
        rcases hC₁_hom with hcl | hind
        · exact Or.inr (isClique_compl_iff_isStrongIndep.mp hcl)
        · exact Or.inl (isStrongIndep_compl_iff_isClique.mp hind)
    intro Φ' hΦ1 hΦm1
    obtain ⟨b', hΦ'_iff⟩ := exists_shift_lt_iff_of_one_poly P hf hΦ1 hΦm1
    let M_mat : Matrix (Fin 1) (Fin N₁) ℝ := Matrix.of fun _ j ↦ P j 0
    have hM_inj : ∀ i : Fin 1, Function.Injective (M_mat i) := fun _ ↦ hx_inj
    obtain ⟨N₂, ι, s_vec, hN₂_ge, hN₂_two, hM_exp⟩ := hexp N₁ hN₁_N₁₀ M_mat hM_inj
    set y : Fin N₂ → ℝ := fun j ↦ P (ι j) 0 + s_vec 0
    have hy_exp : IsDeltaExp Δ y := by simpa [M_mat, y] using hM_exp 0
    have hN₂_ge_bound : 2 * n + K ≤ N₂ := by
      have hN₂_ge' : c₁ * Real.log (N₁ : ℝ) ≤ (N₂ : ℝ) := by
        simpa only [Nat.cast_one, div_one, Real.rpow_one] using hN₂_ge
      have hR : ((2 * n + K : ℕ) : ℝ) ≤ (N₂ : ℝ) := by
        push_cast
        exact hN₁_exp.trans hN₂_ge'
      exact_mod_cast hR
    set B : ℝ := b' - ∑ ℓ : Fin r', (f 0).coeff (Finsupp.single (π ℓ, 0) 1) * s_vec 0
    obtain ⟨C₂, hC₂_card_bound, hC₂_sign⟩ := exists_constant_sign_subseq_of_deltaExp
      hr'1 ha_min ha_bounds hΔ_gt hN₂_two hy_exp B
    have hn_le_C₂ : n ≤ #C₂ := by
      rw [← hK_eq] at hC₂_card_bound
      omega
    have h_sum_rewrite : ∀ (w : Fin r → Fin N₂),
        b' + ∑ i : Fin r, (f 0).coeff (Finsupp.single (i, 0) 1) * P (ι (w i)) 0 =
          B + ∑ ℓ : Fin r', (f 0).coeff (Finsupp.single (π ℓ, 0) 1) * y (w (π ℓ)) := by
      intro w
      have hsupp_sum : ∑ i : Fin r,
          (f 0).coeff (Finsupp.single (i, 0) 1) * P (ι (w i)) 0 =
          ∑ i ∈ univ.image π, (f 0).coeff (Finsupp.single (i, 0) 1) * P (ι (w i)) 0 := by
        rw [← Finset.sum_subset (subset_univ (univ.image π))]
        intro i _ hi
        have hzero := ha_zero i fun ℓ hℓ ↦ hi (mem_image.mpr ⟨ℓ, mem_univ ℓ, hℓ⟩)
        simp [hzero]
      rw [hsupp_sum]
      change b' + ∑ i ∈ univ.image π,
          (f 0).coeff (Finsupp.single (i, 0) 1) * P (ι (w i)) 0 = _
      rw [Finset.sum_image (fun x _ y _ hxy ↦ π.injective hxy)]
      have hy_eq : ∑ ℓ : Fin r',
          (f 0).coeff (Finsupp.single (π ℓ, 0) 1) * y (w (π ℓ)) =
          ∑ ℓ : Fin r',
            ((f 0).coeff (Finsupp.single (π ℓ, 0) 1) * P (ι (w (π ℓ))) 0 +
              (f 0).coeff (Finsupp.single (π ℓ, 0) 1) * s_vec 0) := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        dsimp only [y]
        ring
      rw [hy_eq, Finset.sum_add_distrib]
      dsimp only [B]
      ring
    refine ⟨C₂.image ⇑ι, by rw [card_image_of_injective _ ι.injective]; exact hn_le_C₂, ?_⟩
    rcases hC₂_sign with hpos | hneg
    · right
      rw [isStrongIndep_iff]
      intro e he_mem heC
      have he : #e = r := (semiAlgHypergraph P f Φ').edge_card e he_mem
      obtain ⟨S, hSC₂, rfl⟩ := Finset.subset_image_iff.mp heC
      have hS : #S = r := by rwa [card_image_of_injective S ι.injective] at he
      let w : Fin r ↪o Fin N₂ := S.orderEmbOfFin hS
      have hord_e : ⇑((S.image ⇑ι).orderEmbOfFin he) = ⇑ι ∘ ⇑w :=
        (orderEmbOfFin_unique he
          (fun i ↦ mem_image_of_mem _ (orderEmbOfFin_mem S hS i))
          (ι.strictMono.comp w.strictMono)).symm
      rw [mem_semiAlgHypergraph_edges_of_card he, hΦ'_iff, hord_e] at he_mem
      have heval_pos :
          0 < b' + ∑ i : Fin r, (f 0).coeff (Finsupp.single (i, 0) 1) * P (ι (w i)) 0 := by
        rw [h_sum_rewrite w]
        exact hpos (w ∘ π) (w.strictMono.comp π.strictMono)
          fun ℓ ↦ hSC₂ (orderEmbOfFin_mem S hS (π ℓ))
      exact not_lt_of_gt heval_pos he_mem
    · left
      rw [isClique_iff]
      intro e he heC
      obtain ⟨S, hSC₂, rfl⟩ := Finset.subset_image_iff.mp heC
      have hS : #S = r := by rwa [card_image_of_injective S ι.injective] at he
      let w : Fin r ↪o Fin N₂ := S.orderEmbOfFin hS
      have hord_e : ⇑((S.image ⇑ι).orderEmbOfFin he) = ⇑ι ∘ ⇑w :=
        (orderEmbOfFin_unique he
          (fun i ↦ mem_image_of_mem _ (orderEmbOfFin_mem S hS i))
          (ι.strictMono.comp w.strictMono)).symm
      rw [mem_semiAlgHypergraph_edges_of_card he, hΦ'_iff, hord_e]
      change b' + ∑ i : Fin r, (f 0).coeff (Finsupp.single (i, 0) 1) * P (ι (w i)) 0 < 0
      rw [h_sum_rewrite w]
      exact hneg (w ∘ π) (w.strictMono.comp π.strictMono)
        fun ℓ ↦ hSC₂ (orderEmbOfFin_mem S hS (π ℓ))

private lemma fixed_desc_prod_le_two_rpow {r n N₁₀ K M₁ : ℕ} {c₁ B_exp C_const c_num c : ℝ}
    (hc₁ : 0 < c₁) (hn2 : 2 ≤ n) (hB_def : B_exp = max (1 : ℝ) (max (r : ℝ) ((2 + (K : ℝ)) / c₁)))
    (hC_def : C_const = (N₁₀ : ℝ) + (r : ℝ) + 3)
    (hc_num_def : c_num = Real.log C_const + B_exp + 1) (hc_def : c = c_num / Real.log 2)
    (hM₁_lt : (M₁ : ℝ) < max (N₁₀ : ℝ) (max ((n : ℝ) + (r : ℝ) * (n : ℝ) ^ r)
      (Real.exp ((2 * (n : ℝ) + (K : ℝ)) / c₁))) + 1) :
    ((n * M₁ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (c * (n : ℝ)) := by
  have hB_pos : 0 < B_exp := hB_def ▸ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC_gt1 : 1 < C_const := by
    have hN : (0 : ℝ) ≤ (N₁₀ : ℝ) := Nat.cast_nonneg N₁₀
    have hrR : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  have hlogC : 0 < Real.log C_const := Real.log_pos hC_gt1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_exp : (n : ℝ) ≤ Real.exp (n : ℝ) := by linarith [Real.add_one_le_exp (n : ℝ)]
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (B_exp * (n : ℝ)) :=
    Real.one_le_exp (mul_nonneg hB_pos.le (Nat.cast_nonneg n))
  have hnr_le : (n : ℝ) ^ r ≤ Real.exp (B_exp * (n : ℝ)) := by
    have hp : (n : ℝ) ^ r ≤ (Real.exp (n : ℝ)) ^ r :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) hn_exp r
    have heq : (Real.exp (n : ℝ)) ^ r = Real.exp ((r : ℝ) * (n : ℝ)) :=
      (Real.exp_nat_mul (n : ℝ) r).symm
    have hBr : (r : ℝ) * (n : ℝ) ≤ B_exp * (n : ℝ) := by
      rw [hB_def]
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (Nat.cast_nonneg n)
    exact hp.trans (heq ▸ Real.exp_le_exp.mpr hBr)
  have hn_le_B : (n : ℝ) ≤ Real.exp (B_exp * (n : ℝ)) := by
    have h1 : (n : ℝ) ≤ B_exp * (n : ℝ) := by
      rw [hB_def]
      exact le_mul_of_one_le_left (Nat.cast_nonneg n) (le_max_left _ _)
    exact hn_exp.trans (Real.exp_le_exp.mpr h1)
  have hK_le_B : Real.exp ((2 * (n : ℝ) + (K : ℝ)) / c₁) ≤ Real.exp (B_exp * (n : ℝ)) := by
    have hK_n : (K : ℝ) ≤ (K : ℝ) * (n : ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg K) hnR1
    have hnum : (2 * (n : ℝ) + (K : ℝ)) / c₁ ≤ ((2 + (K : ℝ)) / c₁) * (n : ℝ) := by
      have h1 : 2 * (n : ℝ) + (K : ℝ) ≤ (2 + (K : ℝ)) * (n : ℝ) := by linarith
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h1 hc₁.le
    have hB : ((2 + (K : ℝ)) / c₁) * (n : ℝ) ≤ B_exp * (n : ℝ) := by
      rw [hB_def]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (Nat.cast_nonneg n)
    exact Real.exp_le_exp.mpr (hnum.trans hB)
  have hM₁_le : (M₁ : ℝ) ≤ C_const * Real.exp (B_exp * (n : ℝ)) := by
    have hX_le : max (N₁₀ : ℝ) (max ((n : ℝ) + (r : ℝ) * (n : ℝ) ^ r)
        (Real.exp ((2 * (n : ℝ) + (K : ℝ)) / c₁))) ≤
        (N₁₀ : ℝ) + ((n : ℝ) + (r : ℝ) * (n : ℝ) ^ r) +
          Real.exp ((2 * (n : ℝ) + (K : ℝ)) / c₁) := by
      have hN : (0 : ℝ) ≤ (N₁₀ : ℝ) := Nat.cast_nonneg N₁₀
      have hP : (0 : ℝ) ≤ (n : ℝ) + (r : ℝ) * (n : ℝ) ^ r := by positivity
      have hE : (0 : ℝ) ≤ Real.exp ((2 * (n : ℝ) + (K : ℝ)) / c₁) := by positivity
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
    have hN₁₀_le : (N₁₀ : ℝ) + 1 ≤ ((N₁₀ : ℝ) + 1) * Real.exp (B_exp * (n : ℝ)) :=
      le_mul_of_one_le_right (by positivity) hexp_ge1
    have hpoly_le : (n : ℝ) + (r : ℝ) * (n : ℝ) ^ r ≤
        (1 + (r : ℝ)) * Real.exp (B_exp * (n : ℝ)) := by
      have h1 : (r : ℝ) * (n : ℝ) ^ r ≤ (r : ℝ) * Real.exp (B_exp * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hnr_le (Nat.cast_nonneg r)
      linarith
    rw [hC_def]
    linarith
  have hC_exp : C_const ≤ Real.exp (Real.log C_const * (n : ℝ)) := by
    calc C_const = Real.exp (Real.log C_const) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (Real.log C_const * (n : ℝ)) :=
          Real.exp_le_exp.mpr (le_mul_of_one_le_right hlogC.le hnR1)
  push_cast
  calc (n : ℝ) * (M₁ : ℝ)
      ≤ Real.exp (n : ℝ) * (C_const * Real.exp (B_exp * (n : ℝ))) :=
        mul_le_mul hn_exp hM₁_le (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = C_const * (Real.exp (n : ℝ) * Real.exp (B_exp * (n : ℝ))) := by ring
    _ ≤ Real.exp (Real.log C_const * (n : ℝ)) * Real.exp ((B_exp + 1) * (n : ℝ)) := by
        refine mul_le_mul hC_exp ?_ (by positivity) (by positivity)
        rw [← Real.exp_add]
        have hlin : (n : ℝ) + B_exp * (n : ℝ) = (B_exp + 1) * (n : ℝ) := by ring
        exact Real.exp_le_exp.mpr hlin.le
    _ = Real.exp (c_num * (n : ℝ)) := by
        rw [← Real.exp_add, hc_num_def]
        congr 1
        ring
    _ = (2 : ℝ) ^ (c * (n : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), hc_def]
        congr 1
        field_simp [hlog2.ne']

/-- **Theorem 20** (`main.tex:913–916`): for every fixed complexity-`(1, 1, 1)` description
`(f, Φ)`, there exists a constant `c = c(f, Φ) > 0` such that
`semiAlgDescRamsey f Φ n n ≤ 2 ^ (c * n)` for all `n : ℕ`. -/
theorem thm_fixed_desc_one_one_one {r : ℕ}
    (f : Fin 1 → MvPolynomial (Fin r × Fin 1) ℝ)
    (hf : (f 0).totalDegree ≤ 1)
    (Φ : (Fin 1 → SignType) → Bool) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      (semiAlgDescRamsey f Φ n n : ℝ) ≤ (2 : ℝ) ^ (c * (n : ℝ)) := by
  let a : Fin r → ℝ := fun i ↦ (f 0).coeff (Finsupp.single (i, 0) 1)
  by_cases hr0 : r = 0
  · subst hr0
    exact fixed_desc_const_case_bound f Φ fun P v₁ v₂ ↦ by
      have heq : v₁ = v₂ := funext fun i ↦ Fin.elim0 i
      rw [heq]
  · by_cases hsupp : ∃ i : Fin r, a i ≠ 0
    · let supp : Finset (Fin r) := univ.filter fun i ↦ a i ≠ 0
      obtain ⟨r', hr'_eq⟩ : ∃ r' : ℕ, r' = #supp := ⟨#supp, rfl⟩
      have hr'1 : 1 ≤ r' := by
        obtain ⟨i₀, hi₀⟩ := hsupp
        rw [hr'_eq]
        exact Finset.card_pos.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ i₀, hi₀⟩⟩
      have hr'r : r' ≤ r := by
        rw [hr'_eq]
        exact (card_filter_le _ _).trans_eq (card_fin r)
      let π : Fin r' ↪o Fin r := supp.orderEmbOfFin hr'_eq.symm
      let a' : Fin r' → ℝ := fun ℓ ↦ a (π ℓ)
      have ha' : ∀ ℓ : Fin r', a' ℓ ≠ 0 :=
        fun ℓ ↦ (mem_filter.mp (orderEmbOfFin_mem supp hr'_eq.symm ℓ)).2
      have ha_zero : ∀ i : Fin r, (∀ ℓ : Fin r', π ℓ ≠ i) → a i = 0 := by
        intro i hi
        by_contra hai
        have himem : i ∈ supp := mem_filter.mpr ⟨mem_univ i, hai⟩
        rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin supp hr'_eq.symm] at himem
        rcases himem with ⟨ℓ, hℓ⟩
        exact hi ℓ hℓ
      let hne_r' : (univ : Finset (Fin r')).Nonempty := ⟨⟨0, hr'1⟩, mem_univ _⟩
      set a_min : ℝ := (univ : Finset (Fin r')).inf' hne_r' (fun ℓ ↦ |a' ℓ|)
      set a_max : ℝ := (univ : Finset (Fin r')).sup' hne_r' (fun ℓ ↦ |a' ℓ|)
      have ha_min_pos : 0 < a_min := by
        obtain ⟨ℓ₀, _, hℓ₀⟩ := Finset.exists_mem_eq_inf' hne_r' (fun ℓ ↦ |a' ℓ|)
        dsimp only [a_min]
        rw [hℓ₀]
        exact abs_pos.mpr (ha' ℓ₀)
      have ha_bounds : ∀ ℓ : Fin r', a_min ≤ |a' ℓ| ∧ |a' ℓ| ≤ a_max := fun ℓ ↦
        ⟨Finset.inf'_le (fun ℓ ↦ |a' ℓ|) (mem_univ ℓ),
         Finset.le_sup' (fun ℓ ↦ |a' ℓ|) (mem_univ ℓ)⟩
      have ha_le : a_min ≤ a_max := (ha_bounds ⟨0, hr'1⟩).1.trans (ha_bounds ⟨0, hr'1⟩).2
      set Δ : ℝ := 2 * (r' : ℝ) * (a_max / a_min) + 3
      have hΔ_gt : 2 * (r' : ℝ) * (a_max / a_min) + 2 < Δ := by dsimp only [Δ]; linarith
      have hΔ2 : 2 < Δ := by
        have hr'R : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'1
        have hratio : 1 ≤ a_max / a_min := (one_le_div ha_min_pos).mpr ha_le
        have hprod : 1 ≤ (r' : ℝ) * (a_max / a_min) := by nlinarith
        dsimp only [Δ]; linarith
      set K : ℕ := ⌊Real.log (4 * (r' : ℝ) * a_max / a_min) / Real.log Δ⌋₊ + 1
      obtain ⟨c₁, hc₁, N₁₀, hexp⟩ := exists_deltaExp_submatrix_large 1 le_rfl hΔ2
      set B_exp : ℝ := max (1 : ℝ) (max (r : ℝ) ((2 + (K : ℝ)) / c₁))
      set C_const : ℝ := (N₁₀ : ℝ) + (r : ℝ) + 3
      set c_num : ℝ := Real.log C_const + B_exp + 1
      set c : ℝ := c_num / Real.log 2
      have hc_pos : 0 < c := by
        have hB : 0 < B_exp := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hC : 1 < C_const := by
          have h1 : (0 : ℝ) ≤ (N₁₀ : ℝ) := Nat.cast_nonneg N₁₀
          have h2 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          dsimp only [C_const]; linarith
        have hlogC : 0 < Real.log C_const := Real.log_pos hC
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        exact div_pos (by linarith) hlog2
      refine ⟨c, hc_pos, fun n ↦ ?_⟩
      rcases lt_or_ge n 2 with hn2 | hn2
      · exact fixed_desc_small_n (by omega) f hf Φ hc_pos hn2
      · set X : ℝ := max (N₁₀ : ℝ)
            (max ((n : ℝ) + (r : ℝ) * (n : ℝ) ^ r)
              (Real.exp ((2 * (n : ℝ) + (K : ℝ)) / c₁)))
        have hX_nn : 0 ≤ X := le_trans (Nat.cast_nonneg N₁₀) (le_max_left _ _)
        set M₁ : ℕ := ⌈X⌉₊
        have hM₁_N₁₀ : N₁₀ ≤ M₁ := by
          have h1 : (N₁₀ : ℝ) ≤ (M₁ : ℝ) := (le_max_left _ _).trans (Nat.le_ceil X)
          exact_mod_cast h1
        have hM₁_poly : n + r * n ^ r ≤ M₁ := by
          have h1 : ((n + r * n ^ r : ℕ) : ℝ) ≤ (M₁ : ℝ) := by
            push_cast
            exact ((le_max_left _ _).trans (le_max_right _ _)).trans (Nat.le_ceil X)
          exact_mod_cast h1
        have hM₁_exp : Real.exp ((2 * (n : ℝ) + (K : ℝ)) / c₁) ≤ (M₁ : ℝ) :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans (Nat.le_ceil X)
        have hM₁_pos : 1 ≤ M₁ := by
          have hle : n ≤ n + r * n ^ r := Nat.le_add_right _ _
          omega
        have hram : IsSemiAlgDescRamsey f Φ n n (n * M₁) := by
          rw [isSemiAlgDescRamsey_iff]
          intro H ⟨σ, P, hEq⟩
          have hcard_fin : Fintype.card (Fin (n * M₁)) = n * M₁ := Fintype.card_fin _
          suffices hhom : ∃ C : Finset (Fin (Fintype.card (Fin (n * M₁)))), n ≤ C.card ∧
              ((semiAlgHypergraph P f Φ).IsClique C ∨
                (semiAlgHypergraph P f Φ).IsStrongIndep C) by
            obtain ⟨C, hC_card, hcl | hind⟩ := hhom
            · left
              rw [← cliqueNum_mapEquiv σ H, hEq]
              exact hC_card.trans hcl.card_le_cliqueNum
            · right
              rw [← indepNum_mapEquiv σ H, hEq]
              exact hC_card.trans hind.card_le_indepNum
          rcases fiber_or_injective_extraction n hn2 (fun u ↦ P u 0) with
            ⟨C, hC_card, y, hy⟩ | ⟨N₁, e₁, hN_le, hx_inj⟩
          · let s₀ : Fin 1 → SignType :=
              fun _ ↦ SignType.sign ((f 0).coeff 0 + ∑ i : Fin r, a i * y)
            refine ⟨C, hC_card, isHom_of_signVec_const s₀ fun e he heC ↦ funext fun j ↦ ?_⟩
            rw [semiAlgSignVec_apply, Fin.eq_zero j, semiAlgEval_fin1_deg1 P hf]
            have hsum : ∑ i : Fin r, a i * P (e.orderEmbOfFin he i) 0 = ∑ i : Fin r, a i * y :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hy _ (heC (orderEmbOfFin_mem e he i))]
            rw [hsum]
          · rw [hcard_fin] at hN_le
            have hM₁_le_N₁ : M₁ ≤ N₁ := by
              have hmul : n * M₁ ≤ n * N₁ :=
                hN_le.trans (Nat.mul_le_mul_right N₁ (by omega : n - 1 ≤ n))
              exact Nat.le_of_mul_le_mul_left hmul (by omega)
            have hN₁_poly' : n + r' * n ^ r' ≤ N₁ := by
              have h1 : n + r' * n ^ r' ≤ n + r * n ^ r := by
                have hp1 : n ^ r' ≤ n ^ r := Nat.pow_le_pow_right (by omega) hr'r
                have hmul : r' * n ^ r' ≤ r * n ^ r := Nat.mul_le_mul hr'r hp1
                omega
              exact h1.trans (hM₁_poly.trans hM₁_le_N₁)
            have hN₁_exp' : 2 * (n : ℝ) + (K : ℝ) ≤ c₁ * Real.log (N₁ : ℝ) := by
              have hM₁_posR : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁_pos
              have hlog_ge : (2 * (n : ℝ) + (K : ℝ)) / c₁ ≤ Real.log (M₁ : ℝ) := by
                calc (2 * (n : ℝ) + (K : ℝ)) / c₁
                    = Real.log (Real.exp ((2 * (n : ℝ) + (K : ℝ)) / c₁)) :=
                      (Real.log_exp _).symm
                  _ ≤ Real.log (M₁ : ℝ) := Real.log_le_log (Real.exp_pos _) hM₁_exp
              have hlog_le_N₁ : Real.log (M₁ : ℝ) ≤ Real.log (N₁ : ℝ) :=
                Real.log_le_log hM₁_posR (by exact_mod_cast hM₁_le_N₁)
              have hmul := mul_le_mul_of_nonneg_left (hlog_ge.trans hlog_le_N₁) hc₁.le
              have heq : c₁ * ((2 * (n : ℝ) + (K : ℝ)) / c₁) =
                  2 * (n : ℝ) + (K : ℝ) := by field_simp [hc₁.ne']
              linarith
            obtain ⟨C₁, hC₁_card, hC₁_hom⟩ := fixed_desc_injective_hom_step hr'1 π
              (P ∘ ⇑e₁) f hf Φ a rfl ha_zero a' rfl ha' ha_min_pos ha_bounds hΔ_gt
              rfl hexp hx_inj (by omega) (hM₁_N₁₀.trans hM₁_le_N₁) hN₁_poly' hN₁_exp'
            exact ⟨C₁.image ⇑e₁,
              by rw [card_image_of_injective _ e₁.injective]; exact hC₁_card,
              isHom_of_image_strictMono rfl hC₁_hom⟩
        have hram_le : (semiAlgDescRamsey f Φ n n : ℝ) ≤ ((n * M₁ : ℕ) : ℝ) := by
          exact_mod_cast (semiAlgDescRamsey_le_iff.mpr hram)
        have hM₁_lt : (M₁ : ℝ) < X + 1 := Nat.ceil_lt_add_one hX_nn
        have hprod_le := fixed_desc_prod_le_two_rpow hc₁ hn2 rfl rfl rfl rfl hM₁_lt
        exact hram_le.trans hprod_le
    · push Not at hsupp
      exact fixed_desc_const_case_bound f Φ fun P v₁ v₂ ↦ by
        rw [semiAlgEval_fin1_deg1 P hf v₁, semiAlgEval_fin1_deg1 P hf v₂]
        simp [a, hsupp]

end Theorem20

/-! ### 3. Fixed Complexity-`(r, 1, 1)` Lower Bound (`main.tex:920–922`) -/

section FixedDescLower

private lemma hasSemiAlgDesc_of_hasSemiAlgDescOrder_fin {r d m N : ℕ}
    {f : Fin m → MvPolynomial (Fin r × Fin d) ℝ} {Φ : (Fin m → SignType) → Bool}
    {H : UniformHypergraph r (Fin N)} (hH : H.HasSemiAlgDescOrder f Φ) :
    H.HasSemiAlgDesc f Φ := by
  let σ : Fin N ≃ Fin (Fintype.card (Fin N)) :=
    (Fin.castOrderIso (Fintype.card_fin N).symm).toEquiv
  refine ⟨σ, HasSemiAlgDescOrder.of_strictMono
    (Fin.castOrderIso (Fintype.card_fin N)).strictMono (fun e _ ↦ ?_) hH⟩
  rw [mem_mapEquiv_edges_iff]
  rfl

private lemma le_semiAlgDescRamsey_diag {r d m : ℕ}
    (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ) (Φ : (Fin m → SignType) → Bool)
    {n : ℕ} (hn : 1 ≤ n) :
    n ≤ semiAlgDescRamsey f Φ n n := by
  by_contra! hlt
  have hn1 : n - 1 < semiAlgDescRamsey f Φ n n := by
    rw [lt_semiAlgDescRamsey_iff]
    let P₀ : Fin (n - 1) → Fin d → ℝ := fun _ _ ↦ 0
    let H₀ : UniformHypergraph r (Fin (n - 1)) := semiAlgHypergraph P₀ f Φ
    have hdesc : H₀.HasSemiAlgDesc f Φ :=
      hasSemiAlgDesc_of_hasSemiAlgDescOrder_fin (hasSemiAlgDescOrder_iff.mpr ⟨P₀, rfl⟩)
    have hcl : H₀.cliqueNum < n := by
      calc H₀.cliqueNum ≤ Fintype.card (Fin (n - 1)) := H₀.cliqueNum_le_card
        _ = n - 1 := Fintype.card_fin _
        _ < n := by omega
    have hind : H₀.indepNum < n := by
      calc H₀.indepNum ≤ Fintype.card (Fin (n - 1)) := H₀.indepNum_le_card
        _ = n - 1 := Fintype.card_fin _
        _ < n := by omega
    exact ⟨H₀, hdesc, hcl, hind⟩
  omega

/-- **Fixed-description `(r, 1, 1)` lower bound** (`main.tex:920–922`): for every `r ≥ 4`, there
exists a fixed description `(f, Φ)` of complexity `(r, 1, 1)` (corresponding to primitive
`r`-uniform semi-linear hypergraphs) and `c = c(r) > 0` such that
`semiAlgDescRamsey f Φ n n ≥ 2 ^ (c * n ^ (r / 2 - 1))` for all `n ≥ 2`. -/
theorem exists_fixed_desc_r_one_one_lower {r : ℕ} (hr : 4 ≤ r) :
    ∃ (f : Fin 1 → MvPolynomial (Fin r × Fin r) ℝ) (Φ : (Fin 1 → SignType) → Bool)
      (c : ℝ), 0 < c ∧ (∀ j, (f j).totalDegree ≤ 1) ∧
      ∀ n : ℕ, 2 ≤ n →
        (2 : ℝ) ^ (c * (n : ℝ) ^ (r / 2 - 1)) ≤ (semiAlgDescRamsey f Φ n n : ℝ) := by
  let f : Fin 1 → MvPolynomial (Fin r × Fin r) ℝ := primitiveDescPoly r
  let Φ : (Fin 1 → SignType) → Bool := fun s ↦ decide (s 0 = -1)
  have hf_deg : ∀ j, (f j).totalDegree ≤ 1 := totalDegree_primitiveDescPoly_le r
  obtain ⟨c₁, N₀, hc₁, hwit⟩ := exists_primitive_alt_witness hr
  let q : ℕ := r / 2 - 1
  let c : ℝ := min c₁ (1 / ((max N₀ 2 : ℕ) : ℝ) ^ q)
  have hc_pos : 0 < c := lt_min hc₁ (by positivity)
  refine ⟨f, Φ, c, hc_pos, hf_deg, fun n hn ↦ ?_⟩
  by_cases hn_ge : N₀ ≤ n
  · obtain ⟨N, H, P, hpow, _, hP_edges, hcl, hin⟩ := hwit n hn_ge
    let P' : Fin N → Fin r → ℝ := fun u k ↦ P k u
    have hdescOrder : H.HasSemiAlgDescOrder f Φ := by
      rw [hasSemiAlgDescOrder_iff]
      refine ⟨P', ?_⟩
      ext e
      by_cases he : #e = r
      · rw [mem_semiAlgHypergraph_edges_of_card he, hP_edges]
        have heval : semiAlgEval P' (f 0) (e.orderEmbOfFin he) =
            ∑ k : Fin r, P k (e.orderEmbOfFin he k) := by
          rw [semiAlgEval_def]
          dsimp only [f]
          rw [primitiveDescPoly_def, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [MvPolynomial.eval_X]
        dsimp only [Φ]
        rw [decide_eq_true_eq, semiAlgSignVec_apply, heval, _root_.sign_eq_neg_one_iff]
        exact ⟨fun ⟨_, hsum⟩ ↦ hsum, fun hsum ↦ ⟨he, hsum⟩⟩
      · constructor
        · intro hm
          exact absurd (H.edge_card e hm) he
        · intro hm
          exact absurd ((semiAlgHypergraph P' f Φ).edge_card e hm) he
    have hdesc : H.HasSemiAlgDesc f Φ := hasSemiAlgDesc_of_hasSemiAlgDescOrder_fin hdescOrder
    have hlt : N < semiAlgDescRamsey f Φ n n :=
      lt_semiAlgDescRamsey_iff.mpr ⟨H, hdesc, hcl, hin⟩
    have hle_nat : N + 1 ≤ semiAlgDescRamsey f Φ n n := hlt
    have hle_real : (N + 1 : ℝ) ≤ (semiAlgDescRamsey f Φ n n : ℝ) := by exact_mod_cast hle_nat
    have hexp : c * (n : ℝ) ^ (r / 2 - 1) ≤ c₁ * (n : ℝ) ^ (r / 2 - 1) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    exact ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans hpow.le).trans hle_real
  · have hn_le : n ≤ max N₀ 2 := by omega
    have hpow_le : (n : ℝ) ^ q ≤ ((max N₀ 2 : ℕ) : ℝ) ^ q :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast hn_le) q
    have hexp_le : c * (n : ℝ) ^ (r / 2 - 1) ≤ 1 := by
      have h1 : c ≤ 1 / ((max N₀ 2 : ℕ) : ℝ) ^ q := min_le_right _ _
      have hpos : (0 : ℝ) < ((max N₀ 2 : ℕ) : ℝ) ^ q := by positivity
      calc c * (n : ℝ) ^ q
          ≤ (1 / ((max N₀ 2 : ℕ) : ℝ) ^ q) * ((max N₀ 2 : ℕ) : ℝ) ^ q :=
            mul_le_mul h1 hpow_le (by positivity) (by positivity)
        _ = 1 := by field_simp
    have h2le : (2 : ℝ) ^ (c * (n : ℝ) ^ (r / 2 - 1)) ≤ 2 := by
      calc (2 : ℝ) ^ (c * (n : ℝ) ^ (r / 2 - 1))
          ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        _ = 2 := Real.rpow_one 2
    have hR_ge : (2 : ℝ) ≤ (semiAlgDescRamsey f Φ n n : ℝ) := by
      have : 2 ≤ semiAlgDescRamsey f Φ n n := hn.trans (le_semiAlgDescRamsey_diag f Φ (by omega))
      exact_mod_cast this
    exact h2le.trans hR_ge

end FixedDescLower

end Papers.arxiv_2208_01010
