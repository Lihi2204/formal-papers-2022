module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Aserrar and Elhoucien Elqorachi,
   "A generalization of the cosine addition law on semigroups", arXiv:2210.08133 (v1),
   https://arxiv.org/abs/2210.08133. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/
public import Papers.arxiv_2210_08133.Defs

import PaperLib.Analysis.FunctionalEquation.SemigroupAddition
import Mathlib.Analysis.Real.Sqrt

/-!
# Foundational Semigroup Functional-Equation Pillars

This module proves the four foundational prerequisites needed for the classification of the
generalized cosine addition law on arbitrary semigroups in Youssef Aserrar and Elhoucien
Elqorachi, *A generalization of the cosine addition law on semigroups* (`arXiv:2210.08133v1`):

1. Existence and sign ambiguity of complex square roots
   (`Papers.arxiv_2210_08133.exists_complex_sq_eq`,
   `Papers.arxiv_2210_08133.sq_eq_iff_eq_or_eq_neg`).
2. Multiplicativity and involution-evenness for scaled solutions of `f (x * σ y) = β * f x * f y`
   (`Papers.arxiv_2210_08133.isMultiplicative_and_isInvEven_of_mul_inv`) and the complete
   classification of linearly dependent solutions of `Papers.arxiv_2210_08133.IsGenCosineLaw`
   (`Papers.arxiv_2210_08133.genCosineLaw_of_not_linearIndependent`).
3. Stetkær's classification of linearly independent solutions of
   `Papers.arxiv_2210_08133.IsGenCosineLaw` with `σ = MulEquiv.refl S`
   (`Papers.arxiv_2210_08133.stetkaer_linearIndependent_classification`), proved via Vincze's
   lemma and reduction to the cosine and sine addition laws.
4. Ebanks' characterization of `σ`-even solutions of the special sine addition law
   `Papers.arxiv_2210_08133.IsSpecialSineLaw` via the canonical ideal-layer extension
   `MulHom.idealLayerExt` (`Papers.arxiv_2210_08133.isInvEven_and_isSpecialSineLaw_iff_ebanks`).

## Main declarations

- `Papers.arxiv_2210_08133.exists_complex_sq_eq`: every complex number has a complex square
  root.
- `Papers.arxiv_2210_08133.sq_eq_iff_eq_or_eq_neg`: solutions of `c ^ 2 = w` are `±s` given
  `s ^ 2 = w`.
- `Papers.arxiv_2210_08133.isMultiplicative_and_isInvEven_of_mul_inv`: scaled solutions of
  `f (x * σ y) = β * f x * f y` are non-zero, multiplicative, and `σ`-even.
- `Papers.arxiv_2210_08133.genCosineLaw_of_not_linearIndependent`: classification of linearly
  dependent solutions of `Papers.arxiv_2210_08133.IsGenCosineLaw`.
- `Papers.arxiv_2210_08133.stetkaer_linearIndependent_classification`: classification of linearly
  independent solutions of `Papers.arxiv_2210_08133.IsGenCosineLaw` when `σ = MulEquiv.refl S`.
- `Papers.arxiv_2210_08133.isInvEven_and_isSpecialSineLaw_iff_ebanks`: ideal-layer
  characterization of `σ`-even solutions of `Papers.arxiv_2210_08133.IsSpecialSineLaw`.

## Source correspondence

- **Section 3, Proof of Theorem 3.4** (`\cite[Lemma 4.1]{Ase}`, `\cite[Lemma 4.3]{ST2}`,
  lines 281–285): `Papers.arxiv_2210_08133.isMultiplicative_and_isInvEven_of_mul_inv`,
  `Papers.arxiv_2210_08133.genCosineLaw_of_not_linearIndependent`.
- **Section 3, Proof of Theorem 3.4** (`\cite[Theorem 3.1]{ST2}`, lines 260, 289, 312, 348, 395):
  `Papers.arxiv_2210_08133.stetkaer_linearIndependent_classification`.
- **Section 3, Corollary 3.5(7)** (`\cite[Theorem 3.1 (B)]{EB2}`, , lines 486,
  496–504): `Papers.arxiv_2210_08133.isInvEven_and_isSpecialSineLaw_iff_ebanks`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_08133

open Semigroup

private lemma exists_ne_zero_of_ne_zero {S : Type*} {f : S → ℂ} (hf : f ≠ 0) :
    ∃ x : S, f x ≠ 0 := by
  simpa [funext_iff] using hf

private lemma smul_ne_zero_of_ne_zero {S : Type*} {c : ℂ} {f : S → ℂ}
    (hc : c ≠ 0) (hf : f ≠ 0) : c • f ≠ 0 := by
  intro hzero
  apply hf
  ext x
  have hx := congrFun hzero x
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
  exact (mul_eq_zero.1 hx).resolve_left hc

section ComplexSquareRoot

/-- Every complex number `w : ℂ` admits a complex square root `c : ℂ` with `c ^ 2 = w`. -/
theorem exists_complex_sq_eq (w : ℂ) : ∃ c : ℂ, c ^ 2 = w := by
  let r : ℝ := √(w.re ^ 2 + w.im ^ 2)
  have hnonneg : 0 ≤ w.re ^ 2 + w.im ^ 2 := by positivity
  have hr2 : r ^ 2 = w.re ^ 2 + w.im ^ 2 := Real.sq_sqrt hnonneg
  have hre_sq : w.re ^ 2 ≤ w.re ^ 2 + w.im ^ 2 := le_add_of_nonneg_right (sq_nonneg w.im)
  have hle : -r ≤ w.re ∧ w.re ≤ r := abs_le.1 (Real.abs_le_sqrt hre_sq)
  have ha_nonneg : 0 ≤ (r + w.re) / 2 := by linarith
  have hb_nonneg : 0 ≤ (r - w.re) / 2 := by linarith
  let a : ℝ := √((r + w.re) / 2)
  let b : ℝ := √((r - w.re) / 2)
  have ha2 : a ^ 2 = (r + w.re) / 2 := Real.sq_sqrt ha_nonneg
  have hb2 : b ^ 2 = (r - w.re) / 2 := Real.sq_sqrt hb_nonneg
  have h2ab_nonneg : 0 ≤ 2 * a * b :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have h2ab_sq : (2 * a * b) ^ 2 = w.im ^ 2 := by
    calc
      (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
      _ = 4 * ((r + w.re) / 2) * ((r - w.re) / 2) := by rw [ha2, hb2]
      _ = r ^ 2 - w.re ^ 2 := by ring
      _ = w.im ^ 2 := by rw [hr2]; ring
  have h2ab_abs : 2 * a * b = |w.im| := by
    calc
      2 * a * b = √((2 * a * b) ^ 2) := (Real.sqrt_sq h2ab_nonneg).symm
      _ = √(w.im ^ 2) := by rw [h2ab_sq]
      _ = |w.im| := Real.sqrt_sq_eq_abs w.im
  by_cases hw : 0 ≤ w.im
  · refine ⟨⟨a, b⟩, Complex.ext ?_ ?_⟩
    · simp only [sq, Complex.mul_re]
      calc
        a * a - b * b = a ^ 2 - b ^ 2 := by ring
        _ = (r + w.re) / 2 - (r - w.re) / 2 := by rw [ha2, hb2]
        _ = w.re := by ring
    · simp only [sq, Complex.mul_im]
      calc
        a * b + b * a = 2 * a * b := by ring
        _ = |w.im| := h2ab_abs
        _ = w.im := abs_of_nonneg hw
  · refine ⟨⟨a, -b⟩, Complex.ext ?_ ?_⟩
    · simp only [sq, Complex.mul_re]
      calc
        a * a - -b * -b = a ^ 2 - b ^ 2 := by ring
        _ = (r + w.re) / 2 - (r - w.re) / 2 := by rw [ha2, hb2]
        _ = w.re := by ring
    · simp only [sq, Complex.mul_im]
      calc
        a * -b + -b * a = -(2 * a * b) := by ring
        _ = -|w.im| := by rw [h2ab_abs]
        _ = w.im := by rw [abs_of_neg (not_le.1 hw), neg_neg]

/-- Given `s ^ 2 = w` in `ℂ`, `c ^ 2 = w` holds if and only if `c = s` or `c = -s`. -/
theorem sq_eq_iff_eq_or_eq_neg {c s w : ℂ} (hs : s ^ 2 = w) : c ^ 2 = w ↔ c = s ∨ c = -s := by
  rw [← hs, sq_eq_sq_iff_eq_or_eq_neg]

end ComplexSquareRoot

section LinearDependentSolutions

/-- If `σ : S ≃* S` is an involutive automorphism, `β ≠ 0`, `f ≠ 0`, and
`f (x * σ y) = β * f x * f y` for all `x, y : S`, then `β • f` is non-zero, multiplicative, and
`σ`-even. -/
theorem isMultiplicative_and_isInvEven_of_mul_inv {S : Type*} [Semigroup S]
    {σ : S ≃* S} (hσ : Function.Involutive σ) {β : ℂ} {f : S → ℂ}
    (hβ : β ≠ 0) (hf0 : f ≠ 0) (hfeq : ∀ x y : S, f (x * σ y) = β * f x * f y) :
    IsMultiplicative (β • f) ∧ β • f ≠ 0 ∧ IsInvEven σ (β • f) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero_of_ne_zero hf0
  have hbf0 : β * f x₀ ≠ 0 := mul_ne_zero hβ hx₀
  have hleft : ∀ z : S, f (x₀ * z) = β * f x₀ * f z := by
    intro z
    have hassoc : (x₀ * σ x₀) * σ z = x₀ * σ (x₀ * z) := by rw [mul_assoc, map_mul]
    have h1 : f ((x₀ * σ x₀) * σ z) = β * (β * f x₀ * f x₀) * f z := by
      rw [hfeq (x₀ * σ x₀) z, hfeq x₀ x₀]
    have h2 : f (x₀ * σ (x₀ * z)) = β * f x₀ * f (x₀ * z) := hfeq x₀ (x₀ * z)
    have h3 : (β * f x₀) * f (x₀ * z) = (β * f x₀) * (β * f x₀ * f z) := by
      calc
        (β * f x₀) * f (x₀ * z) = f (x₀ * σ (x₀ * z)) := h2.symm
        _ = f ((x₀ * σ x₀) * σ z) := by rw [hassoc]
        _ = β * (β * f x₀ * f x₀) * f z := h1
        _ = (β * f x₀) * (β * f x₀ * f z) := by ring
    exact mul_left_cancel₀ hbf0 h3
  have hfeven : ∀ y : S, f (σ y) = f y := by
    intro y
    have h1 : (β * f x₀) * f (σ y) = (β * f x₀) * f y := by
      calc
        (β * f x₀) * f (σ y) = f (x₀ * σ y) := (hleft (σ y)).symm
        _ = (β * f x₀) * f y := by rw [hfeq x₀ y]
    exact mul_left_cancel₀ hbf0 h1
  refine ⟨?_, ?_, ?_⟩
  · rw [isMultiplicative_iff]
    intro x y
    calc
      (β • f) (x * y) = β * f (x * σ (σ y)) := by simp [hσ y]
      _ = β * (β * f x * f (σ y)) := by rw [hfeq x (σ y)]
      _ = β * (β * f x * f y) := by rw [hfeven y]
      _ = (β • f) x * (β • f) y := by simp only [Pi.smul_apply, smul_eq_mul]; ring
  · intro hzero
    exact hbf0 (by simpa using congrFun hzero x₀)
  · rw [isInvEven_iff]
    intro y
    simp only [Pi.smul_apply, smul_eq_mul, hfeven y]

private abbrev DependentGenCosineClassification {S : Type*} [Semigroup S]
    (σ : S ≃* S) (α : ℂ) (g f : S → ℂ) : Prop :=
  ((α = 1 ∨ α = -1) ∧ f ≠ 0 ∧ g = α • f) ∨
  (α ≠ 1 ∧ f = g ∧ g ≠ 0 ∧ ∀ z ∈ sqSet (Set.univ : Set S), g z = 0) ∨
  (α ≠ -1 ∧ f = -g ∧ g ≠ 0 ∧ ∀ z ∈ sqSet (Set.univ : Set S), g z = 0) ∨
  (∃ (q c : ℂ) (χ : S → ℂ), IsMultiplicative χ ∧ χ ≠ 0 ∧ IsInvEven σ χ ∧
    c ^ 2 = 1 + q ^ 2 - α ^ 2 ∧ f = ((q + α) / 2) • χ ∧ g = ((1 + c) / 2) • χ)

private lemma genCosineLaw_of_zero_left {S : Type*} [Semigroup S] [Nonempty S]
    (σ : S ≃* S) (hσ : Function.Involutive σ) {α : ℂ} {f : S → ℂ}
    (hsol : IsGenCosineLaw σ α 0 f) : DependentGenCosineClassification σ α 0 f := by
  have hlaw := isGenCosineLaw_iff.1 hsol
  by_cases hf0 : f = 0
  · subst hf0
    refine Or.inr (Or.inr (Or.inr ⟨-α, -1, fun _ ↦ 1, isMultiplicative_const_one, ?_, ?_,
      by ring, ?_, ?_⟩))
    · intro h1
      have hval := congrFun h1 (Classical.arbitrary S)
      simp at hval
    · rw [isInvEven_iff]
      intro _
      rfl
    · ext x
      simp
    · ext x
      simp
  · obtain ⟨x₀, hx₀⟩ := exists_ne_zero_of_ne_zero hf0
    have hα0 : α ≠ 0 := by
      intro hα
      have h0 := hlaw x₀ x₀
      simp only [Pi.zero_apply, zero_mul, zero_sub, hα, mul_zero, add_zero] at h0
      exact hx₀ (mul_self_eq_zero.1 (neg_eq_zero.1 h0.symm))
    have hfeq : ∀ x y : S, f (x * σ y) = α⁻¹ * f x * f y := by
      intro x y
      have hxy := hlaw x y
      simp only [Pi.zero_apply, zero_mul, zero_sub] at hxy
      have hαeq : α * f (x * σ y) = f x * f y := by
        calc
          α * f (x * σ y) = (-(f x * f y) + α * f (x * σ y)) + f x * f y := by ring
          _ = 0 + f x * f y := by rw [← hxy]
          _ = f x * f y := zero_add _
      calc
        f (x * σ y) = α⁻¹ * (α * f (x * σ y)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hα0, one_mul]
        _ = α⁻¹ * (f x * f y) := by rw [hαeq]
        _ = α⁻¹ * f x * f y := by ring
    obtain ⟨hχmul, hχ0, hχeven⟩ :=
      isMultiplicative_and_isInvEven_of_mul_inv hσ (inv_ne_zero hα0) hf0 hfeq
    refine Or.inr (Or.inr (Or.inr ⟨α, -1, α⁻¹ • f, hχmul, hχ0, hχeven, by ring, ?_, ?_⟩))
    · ext x
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hα0]
      ring
    · ext x
      simp

private lemma genCosineLaw_of_smul {S : Type*} [Semigroup S]
    (σ : S ≃* S) (hσ : Function.Involutive σ) {α c₀ : ℂ} {g : S → ℂ}
    (hg0 : g ≠ 0) (hsol : IsGenCosineLaw σ α g (c₀ • g)) :
    DependentGenCosineClassification σ α g (c₀ • g) := by
  have hlaw := isGenCosineLaw_iff.1 hsol
  have hscaled : ∀ x y : S, (1 - α * c₀) * g (x * σ y) = (1 - c₀ ^ 2) * g x * g y := by
    intro x y
    have hxy := hlaw x y
    simp only [Pi.smul_apply, smul_eq_mul] at hxy
    have hsub : g (x * σ y) - α * (c₀ * g (x * σ y)) = g x * g y - (c₀ * g x) * (c₀ * g y) :=
      sub_eq_iff_eq_add.2 hxy
    calc
      (1 - α * c₀) * g (x * σ y) = g (x * σ y) - α * (c₀ * g (x * σ y)) := by ring
      _ = g x * g y - (c₀ * g x) * (c₀ * g y) := hsub
      _ = (1 - c₀ ^ 2) * g x * g y := by ring
  by_cases hden : 1 - α * c₀ = 0
  · obtain ⟨x₀, hx₀⟩ := exists_ne_zero_of_ne_zero hg0
    have hc2 : 1 - c₀ ^ 2 = 0 := by
      have h0 := hscaled x₀ x₀
      rw [hden, zero_mul] at h0
      have h1 : (1 - c₀ ^ 2) * (g x₀ * g x₀) = 0 := by
        calc
          (1 - c₀ ^ 2) * (g x₀ * g x₀) = (1 - c₀ ^ 2) * g x₀ * g x₀ := by ring
          _ = 0 := h0.symm
      exact (mul_eq_zero.1 h1).resolve_right (mul_ne_zero hx₀ hx₀)
    have hc0 : c₀ = 1 ∨ c₀ = -1 := by
      have hsq : c₀ ^ 2 = 1 ^ 2 := by
        calc
          c₀ ^ 2 = 1 - (1 - c₀ ^ 2) := by ring
          _ = 1 ^ 2 := by rw [hc2]; ring
      exact sq_eq_sq_iff_eq_or_eq_neg.1 hsq
    have hαc0 : α * c₀ = 1 := by
      calc
        α * c₀ = 1 - (1 - α * c₀) := by ring
        _ = 1 := by rw [hden]; ring
    refine Or.inl ?_
    rcases hc0 with rfl | rfl
    · have hα : α = 1 := by simpa using hαc0
      subst hα
      refine ⟨Or.inl rfl, by simpa using hg0, by ext x; simp⟩
    · have hα : α = -1 := by
        calc
          α = -(α * -1) := by ring
          _ = -1 := by rw [hαc0]
      subst hα
      refine ⟨Or.inr rfl, ?_, by ext x; simp⟩
      intro hneg
      apply hg0
      ext x
      have hx := congrFun hneg x
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
      calc
        g x = -((-1 : ℂ) * g x) := by ring
        _ = 0 := by rw [hx]; ring
  · by_cases hnum : 1 - c₀ ^ 2 = 0
    · have hc0 : c₀ = 1 ∨ c₀ = -1 := by
        have hsq : c₀ ^ 2 = 1 ^ 2 := by
          calc
            c₀ ^ 2 = 1 - (1 - c₀ ^ 2) := by ring
            _ = 1 ^ 2 := by rw [hnum]; ring
        exact sq_eq_sq_iff_eq_or_eq_neg.1 hsq
      have hsq : ∀ z ∈ sqSet (Set.univ : Set S), g z = 0 := by
        intro z hz
        obtain ⟨x, _, y, _, rfl⟩ := (mem_sqSet_iff).1 hz
        have h0 := hscaled x (σ y)
        rw [hnum, zero_mul, zero_mul, hσ y] at h0
        exact (mul_eq_zero.1 h0).resolve_left hden
      rcases hc0 with rfl | rfl
      · refine Or.inr (Or.inl ⟨fun hα ↦ hden (by rw [hα]; ring), by ext x; simp, hg0, hsq⟩)
      · refine Or.inr (Or.inr (Or.inl ⟨fun hα ↦ hden (by rw [hα]; ring),
          by ext x; simp, hg0, hsq⟩))
    · let β : ℂ := (1 - c₀ ^ 2) / (1 - α * c₀)
      have hβ : β ≠ 0 := div_ne_zero hnum hden
      have hgeq : ∀ x y : S, g (x * σ y) = β * g x * g y := by
        intro x y
        have hxy := hscaled x y
        calc
          g (x * σ y) = ((1 - α * c₀) * g (x * σ y)) / (1 - α * c₀) := by
            field_simp [hden]
          _ = ((1 - c₀ ^ 2) * g x * g y) / (1 - α * c₀) := by rw [hxy]
          _ = β * g x * g y := by simp only [β]; ring
      obtain ⟨hχmul, hχ0, hχeven⟩ := isMultiplicative_and_isInvEven_of_mul_inv hσ hβ hg0 hgeq
      let q : ℂ := (2 * c₀ - α * (1 + c₀ ^ 2)) / (1 - c₀ ^ 2)
      let c : ℂ := (1 + c₀ ^ 2 - 2 * α * c₀) / (1 - c₀ ^ 2)
      have hden' : 1 - c₀ * α ≠ 0 := by simpa [mul_comm] using hden
      refine Or.inr (Or.inr (Or.inr ⟨q, c, β • g, hχmul, hχ0, hχeven, ?_, ?_, ?_⟩))
      · dsimp only [q, c]
        field_simp [hnum]
        ring
      · ext x
        simp only [Pi.smul_apply, smul_eq_mul]
        dsimp only [q, β]
        field_simp [hnum, hden, hden']
        ring
      · ext x
        simp only [Pi.smul_apply, smul_eq_mul]
        dsimp only [c, β]
        field_simp [hnum, hden, hden']
        ring

/-- Classification of linearly dependent solutions `g, f : S → ℂ` of
`IsGenCosineLaw σ α g f` on a nonempty semigroup `S` with involutive automorphism `σ`. -/
theorem genCosineLaw_of_not_linearIndependent {S : Type*} [Semigroup S] [Nonempty S]
    (σ : S ≃* S) (hσ : Function.Involutive σ) {α : ℂ} {g f : S → ℂ}
    (hsol : IsGenCosineLaw σ α g f) (hdep : ¬ LinearIndependent ℂ ![g, f]) :
    ((α = 1 ∨ α = -1) ∧ f ≠ 0 ∧ g = α • f) ∨
    (α ≠ 1 ∧ f = g ∧ g ≠ 0 ∧ ∀ z ∈ sqSet (Set.univ : Set S), g z = 0) ∨
    (α ≠ -1 ∧ f = -g ∧ g ≠ 0 ∧ ∀ z ∈ sqSet (Set.univ : Set S), g z = 0) ∨
    (∃ (q c : ℂ) (χ : S → ℂ), IsMultiplicative χ ∧ χ ≠ 0 ∧ IsInvEven σ χ ∧
      c ^ 2 = 1 + q ^ 2 - α ^ 2 ∧ f = ((q + α) / 2) • χ ∧ g = ((1 + c) / 2) • χ) := by
  by_cases hg0 : g = 0
  · subst hg0
    exact genCosineLaw_of_zero_left σ hσ hsol
  · obtain ⟨c₀, rfl⟩ := exists_scalar_of_not_linearIndependent_of_ne_zero hg0 hdep
    exact genCosineLaw_of_smul σ hσ hg0 hsol

end LinearDependentSolutions

section StetkaerClassification

private lemma ne_zero_of_linearIndependent_pair {S : Type*} {u v : S → ℂ}
    (hlin : LinearIndependent ℂ ![u, v]) : u ≠ 0 ∧ v ≠ 0 := by
  rw [linearIndependent_pair_iff] at hlin
  exact ⟨fun hu ↦ one_ne_zero (hlin 1 0 (by simp [hu])).1,
    fun hv ↦ one_ne_zero (hlin 0 1 (by simp [hv])).2⟩

private lemma linearIndependent_pair_combo {S : Type*} {x y : S → ℂ}
    (hlin : LinearIndependent ℂ ![x, y]) {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    LinearIndependent ℂ ![a • x + b • y, c • x + d • y] := by
  rw [linearIndependent_pair_iff] at hlin ⊢
  intro s t hcomb
  have hxy : (s * a + t * c) • x + (s * b + t * d) • y = 0 := by
    calc
      (s * a + t * c) • x + (s * b + t * d) • y =
          s • (a • x + b • y) + t • (c • x + d • y) := by
        ext z
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      _ = 0 := hcomb
  obtain ⟨h1, h2⟩ := hlin (s * a + t * c) (s * b + t * d) hxy
  have hs : (a * d - b * c) * s = 0 := by
    calc
      (a * d - b * c) * s = d * (s * a + t * c) - c * (s * b + t * d) := by ring
      _ = 0 := by rw [h1, h2]; ring
  have ht : (a * d - b * c) * t = 0 := by
    calc
      (a * d - b * c) * t = a * (s * b + t * d) - b * (s * a + t * c) := by ring
      _ = 0 := by rw [h1, h2]; ring
  exact ⟨(mul_eq_zero.1 hs).resolve_left hdet, (mul_eq_zero.1 ht).resolve_left hdet⟩

private lemma vincze_sine_coeff {S : Type*} [Semigroup S] {u v : S → ℂ}
    (hu0 : u ≠ 0) (heq : ∀ x y : S, u (x * y) = u x * v y + v x * u y) :
    ∃ k : ℂ, ∀ x y : S, v (x * y) - v x * v y = k * u x * u y := by
  have hcross : ∀ x y z : S,
      u x * (v (y * z) - v y * v z) = u z * (v (x * y) - v x * v y) := by
    intro x y z
    have hassoc : u ((x * y) * z) = u (x * (y * z)) := by rw [mul_assoc]
    rw [heq (x * y) z, heq x y, heq x (y * z), heq y z] at hassoc
    calc
      u x * (v (y * z) - v y * v z) =
          (u x * v (y * z) + v x * (u y * v z + v y * u z)) -
            ((u x * v y + v x * u y) * v z + v (x * y) * u z) +
              u z * (v (x * y) - v x * v y) := by ring
      _ = u z * (v (x * y) - v x * v y) := by rw [hassoc]; ring
  obtain ⟨z₀, hz₀⟩ := exists_ne_zero_of_ne_zero hu0
  let ψ : S → ℂ := fun y ↦ (v (y * z₀) - v y * v z₀) / u z₀
  have hψ : ∀ x y : S, v (x * y) - v x * v y = u x * ψ y := by
    intro x y
    have h0 := hcross x y z₀
    dsimp only [ψ]
    calc
      v (x * y) - v x * v y = (u z₀ * (v (x * y) - v x * v y)) / u z₀ := by
        field_simp [hz₀]
      _ = (u x * (v (y * z₀) - v y * v z₀)) / u z₀ := by rw [← h0]
      _ = u x * ((v (y * z₀) - v y * v z₀) / u z₀) := by ring
  have hsym : ∀ y z : S, u y * ψ z = u z * ψ y := by
    intro y z
    have h0 := hcross z₀ y z
    rw [hψ y z, hψ z₀ y] at h0
    have h1 : u z₀ * (u y * ψ z) = u z₀ * (u z * ψ y) := by
      calc
        u z₀ * (u y * ψ z) = u z * (u z₀ * ψ y) := h0
        _ = u z₀ * (u z * ψ y) := by ring
    exact mul_left_cancel₀ hz₀ h1
  refine ⟨ψ z₀ / u z₀, fun x y ↦ ?_⟩
  rw [hψ x y]
  have hy := hsym y z₀
  calc
    u x * ψ y = (u x * (u z₀ * ψ y)) / u z₀ := by field_simp [hz₀]
    _ = (u x * (u y * ψ z₀)) / u z₀ := by rw [← hy]
    _ = (ψ z₀ / u z₀) * u x * u y := by ring

private lemma cosine_add_to_sine_system {S : Type*} [Semigroup S] {Φ Ψ : S → ℂ}
    (hΨ0 : Ψ ≠ 0) (hcos : ∀ x y : S, Φ (x * y) = Φ x * Φ y - Ψ x * Ψ y) :
    ∃ d : ℂ,
      (∀ x y : S, Ψ (x * y) = Ψ x * (Φ + d • Ψ) y + (Φ + d • Ψ) x * Ψ y) ∧
      (∀ x y : S,
        (Φ + d • Ψ) (x * y) - (Φ + d • Ψ) x * (Φ + d • Ψ) y = (d ^ 2 - 1) * Ψ x * Ψ y) := by
  have hcross : ∀ x y z : S,
      (Ψ (x * y) - Φ x * Ψ y) * Ψ z = Ψ x * (Ψ (y * z) - Ψ y * Φ z) := by
    intro x y z
    have hassoc : Φ ((x * y) * z) = Φ (x * (y * z)) := by rw [mul_assoc]
    rw [hcos (x * y) z, hcos x y, hcos x (y * z), hcos y z] at hassoc
    calc
      (Ψ (x * y) - Φ x * Ψ y) * Ψ z =
          (Φ x * (Φ y * Φ z - Ψ y * Ψ z) - Ψ x * Ψ (y * z)) -
            ((Φ x * Φ y - Ψ x * Ψ y) * Φ z - Ψ (x * y) * Ψ z) +
              Ψ x * (Ψ (y * z) - Ψ y * Φ z) := by ring
      _ = Ψ x * (Ψ (y * z) - Ψ y * Φ z) := by rw [hassoc]; ring
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero_of_ne_zero hΨ0
  let A : S → ℂ := fun y ↦ (Ψ (x₀ * y) - Φ x₀ * Ψ y) / Ψ x₀
  let B : S → ℂ := fun y ↦ (Ψ (y * x₀) - Ψ y * Φ x₀) / Ψ x₀
  have hA : ∀ y z : S, Ψ (y * z) = Ψ y * Φ z + A y * Ψ z := by
    intro y z
    have h0 := hcross x₀ y z
    dsimp only [A]
    calc
      Ψ (y * z) = (Ψ x₀ * (Ψ (y * z) - Ψ y * Φ z)) / Ψ x₀ + Ψ y * Φ z := by
        field_simp [hx₀]
        ring
      _ = ((Ψ (x₀ * y) - Φ x₀ * Ψ y) * Ψ z) / Ψ x₀ + Ψ y * Φ z := by rw [← h0]
      _ = Ψ y * Φ z + ((Ψ (x₀ * y) - Φ x₀ * Ψ y) / Ψ x₀) * Ψ z := by ring
  have hB : ∀ x y : S, Ψ (x * y) = Φ x * Ψ y + Ψ x * B y := by
    intro x y
    have h0 := hcross x y x₀
    dsimp only [B]
    calc
      Ψ (x * y) = ((Ψ (x * y) - Φ x * Ψ y) * Ψ x₀) / Ψ x₀ + Φ x * Ψ y := by
        field_simp [hx₀]
        ring
      _ = (Ψ x * (Ψ (y * x₀) - Ψ y * Φ x₀)) / Ψ x₀ + Φ x * Ψ y := by rw [h0]
      _ = Φ x * Ψ y + Ψ x * ((Ψ (y * x₀) - Ψ y * Φ x₀) / Ψ x₀) := by ring
  let c₁ : ℂ := (Φ x₀ - B x₀) / Ψ x₀
  have hAeq : ∀ x : S, A x = Φ x - c₁ * Ψ x := by
    intro x
    have hcmp : Ψ x * Φ x₀ + A x * Ψ x₀ = Φ x * Ψ x₀ + Ψ x * B x₀ := by
      rw [← hA x x₀, hB x x₀]
    dsimp only [c₁]
    calc
      A x = (Ψ x * Φ x₀ + A x * Ψ x₀ - Ψ x * Φ x₀) / Ψ x₀ := by
        field_simp [hx₀]
        ring
      _ = (Φ x * Ψ x₀ + Ψ x * B x₀ - Ψ x * Φ x₀) / Ψ x₀ := by rw [hcmp]
      _ = Φ x - ((Φ x₀ - B x₀) / Ψ x₀) * Ψ x := by
        field_simp [hx₀]
        ring
  have hΨmul : ∀ x y : S, Ψ (x * y) = Φ x * Ψ y + Ψ x * Φ y - c₁ * Ψ x * Ψ y := by
    intro x y
    rw [hA x y, hAeq x]
    ring
  refine ⟨-c₁ / 2, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hΨmul x y]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcos x y, hΨmul x y]
    ring

private lemma sine_system_mul_split {S : Type*} [Semigroup S] {u v : S → ℂ}
    (hlin : LinearIndependent ℂ ![u, v]) (heq : ∀ x y : S, u (x * y) = u x * v y + v x * u y)
    {r : ℂ} (hr : r ≠ 0) (hsq : ∀ x y : S, v (x * y) - v x * v y = r ^ 2 * u x * u y) :
    IsMultiplicative (v + r • u) ∧ IsMultiplicative (v - r • u) ∧
    v + r • u ≠ 0 ∧ v - r • u ≠ 0 ∧ v + r • u ≠ v - r • u ∧
    v = (v + r • u + (v - r • u)) / 2 ∧ u = r⁻¹ • ((v + r • u - (v - r • u)) / 2) := by
  have hlin' := linearIndependent_pair_iff.1 hlin
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isMultiplicative_iff]
    intro x y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      v (x * y) + r * u (x * y) =
          (v (x * y) - v x * v y) + v x * v y + r * (u x * v y + v x * u y) := by
        rw [heq x y]; ring
      _ = r ^ 2 * u x * u y + v x * v y + r * (u x * v y + v x * u y) := by rw [hsq x y]
      _ = (v x + r * u x) * (v y + r * u y) := by ring
  · rw [isMultiplicative_iff]
    intro x y
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    calc
      v (x * y) - r * u (x * y) =
          (v (x * y) - v x * v y) + v x * v y - r * (u x * v y + v x * u y) := by
        rw [heq x y]; ring
      _ = r ^ 2 * u x * u y + v x * v y - r * (u x * v y + v x * u y) := by rw [hsq x y]
      _ = (v x - r * u x) * (v y - r * u y) := by ring
  · intro h0
    have hcomb : r • u + (1 : ℂ) • v = 0 := by
      ext x
      have hx := congrFun h0 x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
      calc
        r * u x + 1 * v x = v x + r * u x := by ring
        _ = 0 := hx
    exact one_ne_zero (hlin' r 1 hcomb).2
  · intro h0
    have hcomb : (-r) • u + (1 : ℂ) • v = 0 := by
      ext x
      have hx := congrFun h0 x
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
      calc
        -r * u x + 1 * v x = v x - r * u x := by ring
        _ = 0 := hx
    exact one_ne_zero (hlin' (-r) 1 hcomb).2
  · intro heq'
    have hcomb : (2 * r) • u + (0 : ℂ) • v = 0 := by
      ext x
      have hx := congrFun heq' x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
      calc
        2 * r * u x + 0 * v x = (v x + r * u x) - (v x - r * u x) := by ring
        _ = 0 := sub_eq_zero.2 hx
    exact (mul_ne_zero two_ne_zero hr) (hlin' (2 * r) 0 hcomb).1
  · ext x
    simp only [Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.ofNat_apply]
    ring
  · ext x
    simp only [Pi.smul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
      Pi.ofNat_apply]
    field_simp [hr]
    ring

private abbrev StetkaerClassification {S : Type*} [Semigroup S] (α : ℂ) (g f : S → ℂ) : Prop :=
  (∃ (q c : ℂ) (χ₁ χ₂ : S → ℂ), IsMultiplicative χ₁ ∧ IsMultiplicative χ₂ ∧
    χ₁ ≠ 0 ∧ χ₂ ≠ 0 ∧ χ₁ ≠ χ₂ ∧ q ≠ α ∧ q ≠ -α ∧ c ^ 2 = 1 + q ^ 2 - α ^ 2 ∧
    f = α • ((χ₁ + χ₂) / 2) + q • ((χ₁ - χ₂) / 2) ∧
    g = (χ₁ + χ₂) / 2 + c • ((χ₁ - χ₂) / 2)) ∨
  (α ≠ 0 ∧ ∃ χ₁ χ₂ : S → ℂ, IsMultiplicative χ₁ ∧ IsMultiplicative χ₂ ∧
    χ₁ ≠ 0 ∧ χ₂ ≠ 0 ∧ χ₁ ≠ χ₂ ∧ f = α • χ₁ ∧ g = χ₂) ∨
  (∃ χ h : S → ℂ, IsMultiplicative χ ∧ χ ≠ 0 ∧ h ≠ 0 ∧ IsSpecialSineLaw χ h ∧
    f = α • χ + h ∧ (g = χ + h ∨ g = χ - h))

private lemma stetkaer_mul_pair_cases {S : Type*} [Semigroup S]
    {α q c : ℂ} {g f χ₁ χ₂ : S → ℂ} (hlin : LinearIndependent ℂ ![g, f])
    (hχ₁m : IsMultiplicative χ₁) (hχ₂m : IsMultiplicative χ₂)
    (hχ₁0 : χ₁ ≠ 0) (hχ₂0 : χ₂ ≠ 0) (hne : χ₁ ≠ χ₂)
    (hc2 : c ^ 2 = 1 + q ^ 2 - α ^ 2)
    (hf_eq : f = α • ((χ₁ + χ₂) / 2) + q • ((χ₁ - χ₂) / 2))
    (hg_eq : g = (χ₁ + χ₂) / 2 + c • ((χ₁ - χ₂) / 2)) :
    StetkaerClassification α g f := by
  have hf0 : f ≠ 0 := (ne_zero_of_linearIndependent_pair hlin).2
  by_cases hqα : q = α
  · have hα0 : α ≠ 0 := fun hα ↦ hf0 (by rw [hf_eq, hqα, hα]; ext x; simp)
    have hc1 : c = 1 ∨ c = -1 := by
      have hc2' : c ^ 2 = 1 ^ 2 := by
        calc
          c ^ 2 = 1 + q ^ 2 - α ^ 2 := hc2
          _ = 1 ^ 2 := by rw [hqα]; ring
      exact sq_eq_sq_iff_eq_or_eq_neg.1 hc2'
    have hf_χ₁ : f = α • χ₁ := by
      rw [hf_eq, hqα]; ext x
      simp only [Pi.add_apply, Pi.smul_apply, Pi.div_apply, Pi.sub_apply,
        Pi.ofNat_apply, smul_eq_mul]
      ring
    rcases hc1 with rfl | rfl
    · exfalso
      have hg_χ₁ : g = χ₁ := by
        rw [hg_eq]; ext x
        simp only [Pi.add_apply, Pi.smul_apply, Pi.div_apply, Pi.sub_apply,
          Pi.ofNat_apply, smul_eq_mul]
        ring
      have hcomb : α • g + (-1 : ℂ) • f = 0 := by
        ext x; simp only [hg_χ₁, hf_χ₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        ring
      exact one_ne_zero (neg_inj.1 ((linearIndependent_pair_iff.1 hlin α (-1) hcomb).2.trans
        neg_zero.symm))
    · refine Or.inr (Or.inl ⟨hα0, χ₁, χ₂, hχ₁m, hχ₂m, hχ₁0, hχ₂0, hne, hf_χ₁, ?_⟩)
      rw [hg_eq]; ext x
      simp only [Pi.add_apply, Pi.smul_apply, Pi.div_apply, Pi.sub_apply,
        Pi.ofNat_apply, smul_eq_mul]
      ring
  · by_cases hqmα : q = -α
    · have hα0 : α ≠ 0 := fun hα ↦ hf0 (by rw [hf_eq, hqmα, hα]; ext x; simp)
      have hc1 : c = 1 ∨ c = -1 := by
        have hc2' : c ^ 2 = 1 ^ 2 := by
          calc
            c ^ 2 = 1 + q ^ 2 - α ^ 2 := hc2
            _ = 1 ^ 2 := by rw [hqmα]; ring
        exact sq_eq_sq_iff_eq_or_eq_neg.1 hc2'
      have hf_χ₂ : f = α • χ₂ := by
        rw [hf_eq, hqmα]; ext x
        simp only [Pi.add_apply, Pi.smul_apply, Pi.div_apply, Pi.sub_apply,
          Pi.ofNat_apply, smul_eq_mul]
        ring
      rcases hc1 with rfl | rfl
      · refine Or.inr (Or.inl ⟨hα0, χ₂, χ₁, hχ₂m, hχ₁m, hχ₂0, hχ₁0, hne.symm, hf_χ₂, ?_⟩)
        rw [hg_eq]; ext x
        simp only [Pi.add_apply, Pi.smul_apply, Pi.div_apply, Pi.sub_apply,
          Pi.ofNat_apply, smul_eq_mul]
        ring
      · exfalso
        have hg_χ₂ : g = χ₂ := by
          rw [hg_eq]; ext x
          simp only [Pi.add_apply, Pi.smul_apply, Pi.div_apply, Pi.sub_apply,
            Pi.ofNat_apply, smul_eq_mul]
          ring
        have hcomb : α • g + (-1 : ℂ) • f = 0 := by
          ext x
          simp only [hg_χ₂, hf_χ₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          ring
        exact one_ne_zero (neg_inj.1 ((linearIndependent_pair_iff.1 hlin α (-1) hcomb).2.trans
          neg_zero.symm))
    · exact Or.inl ⟨q, c, χ₁, χ₂, hχ₁m, hχ₂m, hχ₁0, hχ₂0, hne, hqα, hqmα, hc2, hf_eq, hg_eq⟩

private lemma stetkaer_linearIndependent_one {S : Type*} [Semigroup S] {g f : S → ℂ}
    (hsol : IsGenCosineLaw (MulEquiv.refl S) 1 g f) (hlin : LinearIndependent ℂ ![g, f]) :
    StetkaerClassification (1 : ℂ) g f := by
  have hlaw : ∀ x y : S, g (x * y) = g x * g y - f x * f y + f (x * y) := by
    intro x y
    simpa [isGenCosineLaw_iff] using isGenCosineLaw_iff.1 hsol x y
  let u : S → ℂ := g - f
  let v : S → ℂ := (g + f) / 2
  have huv_lin : LinearIndependent ℂ ![u, v] := by
    have hdet : (1 : ℂ) * (1 / 2) - (-1) * (1 / 2) ≠ 0 := by norm_num
    have hlin2 := linearIndependent_pair_combo hlin hdet
    have hu_eq : (1 : ℂ) • g + (-1 : ℂ) • f = u := by
      ext x; simp only [u, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hv_eq : (1 / 2 : ℂ) • g + (1 / 2 : ℂ) • f = v := by
      ext x; simp only [v, Pi.div_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.ofNat_apply]
      ring
    rwa [hu_eq, hv_eq] at hlin2
  obtain ⟨hu0, hv0⟩ := ne_zero_of_linearIndependent_pair huv_lin
  have hueq : ∀ x y : S, u (x * y) = u x * v y + v x * u y := by
    intro x y
    simp only [u, v, Pi.sub_apply, Pi.div_apply, Pi.add_apply, Pi.ofNat_apply]
    calc
      g (x * y) - f (x * y) = g x * g y - f x * f y := by rw [hlaw x y]; ring
      _ = (g x - f x) * ((g y + f y) / 2) + ((g x + f x) / 2) * (g y - f y) := by ring
  obtain ⟨k, hk⟩ := vincze_sine_coeff hu0 hueq
  by_cases hk0 : k = 0
  · have hvmul : IsMultiplicative v := by
      rw [isMultiplicative_iff]
      intro x y
      have h0 := hk x y
      rw [hk0, zero_mul, zero_mul, sub_eq_zero] at h0
      exact h0
    let h : S → ℂ := (-1 / 2 : ℂ) • u
    have hh0 : h ≠ 0 := smul_ne_zero_of_ne_zero (by norm_num) hu0
    have hhsine : IsSpecialSineLaw v h := by
      rw [isSpecialSineLaw_iff]
      intro x y
      simp only [h, Pi.smul_apply, smul_eq_mul, hueq x y]
      ring
    refine Or.inr (Or.inr ⟨v, h, hvmul, hv0, hh0, hhsine, ?_, Or.inr ?_⟩)
    · ext x
      simp only [h, u, v, Pi.add_apply, Pi.smul_apply, Pi.div_apply, Pi.sub_apply,
        Pi.ofNat_apply, smul_eq_mul]
      ring
    · ext x
      simp only [h, u, v, Pi.sub_apply, Pi.smul_apply, Pi.div_apply, Pi.add_apply,
        Pi.ofNat_apply, smul_eq_mul]
      ring
  · obtain ⟨r, hr2⟩ := exists_complex_sq_eq k
    have hr0 : r ≠ 0 := fun hr ↦ hk0 (by rw [← hr2, hr]; ring)
    have hsq : ∀ x y : S, v (x * y) - v x * v y = r ^ 2 * u x * u y := fun x y ↦ by
      rw [hr2]; exact hk x y
    obtain ⟨hχ₁m, hχ₂m, hχ₁0, hχ₂0, hne, hv_eq, hu_eq⟩ :=
      sine_system_mul_split huv_lin hueq hr0 hsq
    let χ₁ := v + r • u
    let χ₂ := v - r • u
    let q : ℂ := -(2 * r)⁻¹
    let c : ℂ := (2 * r)⁻¹
    have hf_eq : f = (1 : ℂ) • ((χ₁ + χ₂) / 2) + q • ((χ₁ - χ₂) / 2) := by
      ext x
      have hvx := congrFun hv_eq x
      have hux := congrFun hu_eq x
      have hfx : f x = v x - u x / 2 := by
        simp only [u, v, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.ofNat_apply]; ring
      rw [hfx, hvx, hux]
      simp only [χ₁, χ₂, q, Pi.add_apply, Pi.smul_apply, Pi.div_apply, Pi.sub_apply,
        Pi.ofNat_apply, smul_eq_mul]
      ring
    have hg_eq : g = (χ₁ + χ₂) / 2 + c • ((χ₁ - χ₂) / 2) := by
      ext x
      have hvx := congrFun hv_eq x
      have hux := congrFun hu_eq x
      have hgx : g x = v x + u x / 2 := by
        simp only [u, v, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.ofNat_apply]; ring
      rw [hgx, hvx, hux]
      simp only [χ₁, χ₂, c, Pi.add_apply, Pi.smul_apply, Pi.div_apply, Pi.sub_apply,
        Pi.ofNat_apply, smul_eq_mul]
      ring
    exact stetkaer_mul_pair_cases hlin hχ₁m hχ₂m hχ₁0 hχ₂0 hne (by simp only [q, c]; ring)
      hf_eq hg_eq

private lemma stetkaer_linearIndependent_neg_one {S : Type*} [Semigroup S] {g f : S → ℂ}
    (hsol : IsGenCosineLaw (MulEquiv.refl S) (-1) g f) (hlin : LinearIndependent ℂ ![g, f]) :
    StetkaerClassification (-1 : ℂ) g f := by
  have hsol' : IsGenCosineLaw (MulEquiv.refl S) 1 g (-f) := by
    rw [isGenCosineLaw_iff] at hsol ⊢
    intro x y
    have hxy := hsol x y
    simp only [MulEquiv.refl_apply, Pi.neg_apply] at hxy ⊢
    calc
      g (x * y) = g x * g y - f x * f y + -1 * f (x * y) := hxy
      _ = g x * g y - -f x * -f y + 1 * -f (x * y) := by ring
  have hlin' : LinearIndependent ℂ ![g, -f] := by
    have hlin2 := linearIndependent_pair_combo hlin (by norm_num : (1 : ℂ) * (-1) - 0 * 0 ≠ 0)
    have hg_eq : (1 : ℂ) • g + (0 : ℂ) • f = g := by ext x; simp
    have hf_eq : (0 : ℂ) • g + (-1 : ℂ) • f = -f := by ext x; simp
    rwa [hg_eq, hf_eq] at hlin2
  rcases stetkaer_linearIndependent_one hsol' hlin' with
    ⟨q, c, χ₁, χ₂, hχ₁m, hχ₂m, hχ₁0, hχ₂0, hne, hq1, hqm1, hc2, hf_eq, hg_eq⟩ |
    ⟨_, χ₁, χ₂, hχ₁m, hχ₂m, hχ₁0, hχ₂0, hne, hf_eq, hg_eq⟩ |
    ⟨χ, h, hχm, hχ0, hh0, hhsine, hf_eq, hg_eq⟩
  · refine Or.inl ⟨-q, c, χ₁, χ₂, hχ₁m, hχ₂m, hχ₁0, hχ₂0, hne, ?_, ?_, ?_, ?_, hg_eq⟩
    · intro hneg
      apply hq1
      calc
        q = -(-q) := by ring
        _ = 1 := by rw [hneg]; ring
    · intro hneg
      apply hqm1
      calc
        q = -(-q) := by ring
        _ = -1 := by rw [hneg]; ring
    · calc
        c ^ 2 = 1 + q ^ 2 - 1 ^ 2 := hc2
        _ = 1 + (-q) ^ 2 - (-1) ^ 2 := by ring
    · ext x
      have hx := congrFun hf_eq x
      simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Pi.div_apply, Pi.sub_apply,
        Pi.ofNat_apply, smul_eq_mul] at hx ⊢
      calc
        f x = -(-f x) := by ring
        _ = -(1 * ((χ₁ x + χ₂ x) / 2) + q * ((χ₁ x - χ₂ x) / 2)) := by rw [hx]
        _ = -1 * ((χ₁ x + χ₂ x) / 2) + -q * ((χ₁ x - χ₂ x) / 2) := by ring
  · refine Or.inr (Or.inl ⟨by norm_num, χ₁, χ₂, hχ₁m, hχ₂m, hχ₁0, hχ₂0, hne, ?_, hg_eq⟩)
    ext x
    have hx := congrFun hf_eq x
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
    calc
      f x = -(-f x) := by ring
      _ = -(1 * χ₁ x) := by rw [hx]
      _ = -1 * χ₁ x := by ring
  · refine Or.inr (Or.inr ⟨χ, -h, hχm, hχ0, ?_, ?_, ?_, ?_⟩)
    · exact fun hneg ↦ hh0 (by ext x; simpa using congrFun hneg x)
    · rw [isSpecialSineLaw_iff]
      intro x y
      simp only [Pi.neg_apply, isSpecialSineLaw_iff.1 hhsine x y]
      ring
    · ext x
      have hx := congrFun hf_eq x
      simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
      calc
        f x = -(-f x) := by ring
        _ = -(1 * χ x + h x) := by rw [hx]
        _ = -1 * χ x + -h x := by ring
    · rcases hg_eq with hplus | hminus
      · exact Or.inr (by ext x; simp [hplus])
      · exact Or.inl (by ext x; simp only [hminus, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; ring)

private lemma stetkaer_ne_pm_one_mul_pair {S : Type*} [Semigroup S]
    {α d : ℂ} {g f Φ Ψ : S → ℂ} (hlin : LinearIndependent ℂ ![g, f])
    (hg_rec : g = Φ - α • Ψ) (hf_rec : f = α • Φ - Ψ)
    (hlin_Ψv : LinearIndependent ℂ ![Ψ, Φ + d • Ψ])
    (hΨv : ∀ x y : S, Ψ (x * y) = Ψ x * (Φ + d • Ψ) y + (Φ + d • Ψ) x * Ψ y)
    (hvsq : ∀ x y : S,
      (Φ + d • Ψ) (x * y) - (Φ + d • Ψ) x * (Φ + d • Ψ) y = (d ^ 2 - 1) * Ψ x * Ψ y)
    (hd2 : d ^ 2 - 1 ≠ 0) : StetkaerClassification α g f := by
  let v : S → ℂ := Φ + d • Ψ
  obtain ⟨r, hr2⟩ := exists_complex_sq_eq (d ^ 2 - 1)
  have hr0 : r ≠ 0 := fun hr ↦ hd2 (by rw [← hr2, hr]; ring)
  have hvsq' : ∀ x y : S, v (x * y) - v x * v y = r ^ 2 * Ψ x * Ψ y := fun x y ↦ by
    rw [hr2]; exact hvsq x y
  obtain ⟨hχ₁m, hχ₂m, hχ₁0, hχ₂0, hne, hv_eq, hΨ_eq⟩ :=
    sine_system_mul_split hlin_Ψv hΨv hr0 hvsq'
  let χ₁ := v + r • Ψ
  let χ₂ := v - r • Ψ
  let q : ℂ := -(α * d + 1) / r
  let c : ℂ := -(d + α) / r
  have hΦ_rec : Φ = (χ₁ + χ₂) / 2 - (d / r) • ((χ₁ - χ₂) / 2) := by
    ext x
    have hvx : v x = ((χ₁ + χ₂) / 2) x := congrFun hv_eq x
    have hΨx : Ψ x = (r⁻¹ • ((χ₁ - χ₂) / 2)) x := congrFun hΨ_eq x
    have hΦx : Φ x = v x - d * Ψ x := by
      simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hΦx, hvx, hΨx]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.div_apply, Pi.add_apply,
      Pi.ofNat_apply, smul_eq_mul]
    ring
  have hf_eq : f = α • ((χ₁ + χ₂) / 2) + q • ((χ₁ - χ₂) / 2) := by
    ext x
    have hfx : f x = (α • Φ - Ψ) x := congrFun hf_rec x
    have hΦx : Φ x = ((χ₁ + χ₂) / 2 - (d / r) • ((χ₁ - χ₂) / 2)) x := congrFun hΦ_rec x
    have hΨx : Ψ x = (r⁻¹ • ((χ₁ - χ₂) / 2)) x := congrFun hΨ_eq x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hfx
    rw [hfx, hΦx, hΨx]
    simp only [q, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.div_apply,
      Pi.ofNat_apply, smul_eq_mul]
    ring
  have hg_eq : g = (χ₁ + χ₂) / 2 + c • ((χ₁ - χ₂) / 2) := by
    ext x
    have hgx : g x = (Φ - α • Ψ) x := congrFun hg_rec x
    have hΦx : Φ x = ((χ₁ + χ₂) / 2 - (d / r) • ((χ₁ - χ₂) / 2)) x := congrFun hΦ_rec x
    have hΨx : Ψ x = (r⁻¹ • ((χ₁ - χ₂) / 2)) x := congrFun hΨ_eq x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hgx
    rw [hgx, hΦx, hΨx]
    simp only [c, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.div_apply,
      Pi.ofNat_apply, smul_eq_mul]
    ring
  have hc2 : c ^ 2 = 1 + q ^ 2 - α ^ 2 := by
    dsimp only [q, c]
    field_simp [hr0]
    calc
      (d + α) ^ 2 = (d ^ 2 - 1) * (1 - α ^ 2) + (α * d + 1) ^ 2 := by ring
      _ = r ^ 2 * (1 - α ^ 2) + (α * d + 1) ^ 2 := by rw [← hr2]
      _ = r ^ 2 + (d * α + 1) ^ 2 - α ^ 2 * r ^ 2 := by ring
  exact stetkaer_mul_pair_cases hlin hχ₁m hχ₂m hχ₁0 hχ₂0 hne hc2 hf_eq hg_eq

private lemma stetkaer_linearIndependent_ne_one_ne_neg_one {S : Type*} [Semigroup S]
    {α : ℂ} (hα1 : α ≠ 1) (hαm1 : α ≠ -1) {g f : S → ℂ}
    (hsol : IsGenCosineLaw (MulEquiv.refl S) α g f) (hlin : LinearIndependent ℂ ![g, f]) :
    StetkaerClassification α g f := by
  have hlaw : ∀ x y : S, g (x * y) = g x * g y - f x * f y + α * f (x * y) := by
    intro x y
    simpa [isGenCosineLaw_iff] using isGenCosineLaw_iff.1 hsol x y
  have hden : 1 - α ^ 2 ≠ 0 := by
    intro h0
    have hsq : α ^ 2 = 1 ^ 2 := by
      calc
        α ^ 2 = 1 - (1 - α ^ 2) := by ring
        _ = 1 ^ 2 := by rw [h0]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with rfl | rfl
    · exact hα1 rfl
    · exact hαm1 rfl
  let Φ : S → ℂ := (1 - α ^ 2)⁻¹ • (g - α • f)
  let Ψ : S → ℂ := (1 - α ^ 2)⁻¹ • (α • g - f)
  have hg_rec : g = Φ - α • Ψ := by
    ext x; simp only [Φ, Ψ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hden]; ring
  have hf_rec : f = α • Φ - Ψ := by
    ext x; simp only [Φ, Ψ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hden]; ring
  have hlin_ΦΨ : LinearIndependent ℂ ![Φ, Ψ] := by
    have hdet : (1 - α ^ 2)⁻¹ * (-(1 - α ^ 2)⁻¹) -
        (-(1 - α ^ 2)⁻¹ * α) * ((1 - α ^ 2)⁻¹ * α) ≠ 0 := by
      have hval : (1 - α ^ 2)⁻¹ * (-(1 - α ^ 2)⁻¹) -
          (-(1 - α ^ 2)⁻¹ * α) * ((1 - α ^ 2)⁻¹ * α) = -(1 - α ^ 2)⁻¹ := by
        field_simp [hden]; ring
      rw [hval]
      exact neg_ne_zero.2 (inv_ne_zero hden)
    have hlin2 := linearIndependent_pair_combo hlin hdet
    have h1 : (1 - α ^ 2)⁻¹ • g + (-(1 - α ^ 2)⁻¹ * α) • f = Φ := by
      ext x; simp only [Φ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h2 : ((1 - α ^ 2)⁻¹ * α) • g + (-(1 - α ^ 2)⁻¹) • f = Ψ := by
      ext x; simp only [Ψ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rwa [h1, h2] at hlin2
  obtain ⟨_, hΨ0⟩ := ne_zero_of_linearIndependent_pair hlin_ΦΨ
  have hcos : ∀ x y : S, Φ (x * y) = Φ x * Φ y - Ψ x * Ψ y := by
    intro x y
    have hgx := congrFun hg_rec x
    have hgy := congrFun hg_rec y
    have hfx := congrFun hf_rec x
    have hfy := congrFun hf_rec y
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hgx hgy hfx hfy
    simp only [Φ, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    calc
      (1 - α ^ 2)⁻¹ * (g (x * y) - α * f (x * y)) =
          (1 - α ^ 2)⁻¹ * (g x * g y - f x * f y) := by rw [hlaw x y]; ring
      _ = (1 - α ^ 2)⁻¹ * ((Φ x - α * Ψ x) * (Φ y - α * Ψ y) -
            (α * Φ x - Ψ x) * (α * Φ y - Ψ y)) := by rw [hgx, hgy, hfx, hfy]
      _ = Φ x * Φ y - Ψ x * Ψ y := by field_simp [hden]; ring
  obtain ⟨d, hΨv, hvsq⟩ := cosine_add_to_sine_system hΨ0 hcos
  let v : S → ℂ := Φ + d • Ψ
  have hlin_Ψv : LinearIndependent ℂ ![Ψ, v] := by
    have hlin2 := linearIndependent_pair_combo hlin_ΦΨ (by norm_num : (0 : ℂ) * d - 1 * 1 ≠ 0)
    have h1 : (0 : ℂ) • Φ + (1 : ℂ) • Ψ = Ψ := by ext x; simp
    have h2 : (1 : ℂ) • Φ + d • Ψ = v := by ext x; simp [v]
    rwa [h1, h2] at hlin2
  obtain ⟨_, hv0⟩ := ne_zero_of_linearIndependent_pair hlin_Ψv
  by_cases hd2 : d ^ 2 - 1 = 0
  · have hd : d = 1 ∨ d = -1 := by
      have hdsq : d ^ 2 = 1 ^ 2 := by
        calc
          d ^ 2 = (d ^ 2 - 1) + 1 := by ring
          _ = 1 ^ 2 := by rw [hd2]; ring
      exact sq_eq_sq_iff_eq_or_eq_neg.1 hdsq
    have hvmul : IsMultiplicative v := by
      rw [isMultiplicative_iff]
      intro x y
      have h0 := hvsq x y
      rw [hd2, zero_mul, zero_mul, sub_eq_zero] at h0
      exact h0
    have hΦ_rec : Φ = v - d • Ψ := by
      ext x; simp only [v, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rcases hd with rfl | rfl
    · let h : S → ℂ := (-(1 + α)) • Ψ
      have h1α : 1 + α ≠ 0 := by
        intro h0
        apply hαm1
        calc
          α = (1 + α) - 1 := by ring
          _ = -1 := by rw [h0]; ring
      have hh0 : h ≠ 0 := smul_ne_zero_of_ne_zero (neg_ne_zero.2 h1α) hΨ0
      have hhsine : IsSpecialSineLaw v h := by
        rw [isSpecialSineLaw_iff]; intro x y
        simp only [h, Pi.smul_apply, smul_eq_mul, hΨv x y]; ring
      refine Or.inr (Or.inr ⟨v, h, hvmul, hv0, hh0, hhsine, ?_, Or.inl ?_⟩)
      · ext x; have hfx := congrFun hf_rec x; have hΦx := congrFun hΦ_rec x
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h] at hfx hΦx ⊢
        rw [hfx, hΦx]; ring
      · ext x; have hgx := congrFun hg_rec x; have hΦx := congrFun hΦ_rec x
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h] at hgx hΦx ⊢
        rw [hgx, hΦx]; ring
    · let h : S → ℂ := (α - 1) • Ψ
      have hh0 : h ≠ 0 := smul_ne_zero_of_ne_zero (sub_ne_zero.2 hα1) hΨ0
      have hhsine : IsSpecialSineLaw v h := by
        rw [isSpecialSineLaw_iff]; intro x y
        simp only [h, Pi.smul_apply, smul_eq_mul, hΨv x y]; ring
      refine Or.inr (Or.inr ⟨v, h, hvmul, hv0, hh0, hhsine, ?_, Or.inr ?_⟩)
      · ext x; have hfx := congrFun hf_rec x; have hΦx := congrFun hΦ_rec x
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h] at hfx hΦx ⊢
        rw [hfx, hΦx]; ring
      · ext x; have hgx := congrFun hg_rec x; have hΦx := congrFun hΦ_rec x
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h] at hgx hΦx ⊢
        rw [hgx, hΦx]; ring
  · exact stetkaer_ne_pm_one_mul_pair hlin hg_rec hf_rec hlin_Ψv hΨv hvsq hd2

/-- Classification of linearly independent solutions `g, f : S → ℂ` of
`IsGenCosineLaw (MulEquiv.refl S) α g f` on an arbitrary semigroup `S`. -/
theorem stetkaer_linearIndependent_classification {S : Type*} [Semigroup S]
    {α : ℂ} {g f : S → ℂ}
    (hsol : IsGenCosineLaw (MulEquiv.refl S) α g f)
    (hlin : LinearIndependent ℂ ![g, f]) :
    (∃ (q c : ℂ) (χ₁ χ₂ : S → ℂ), IsMultiplicative χ₁ ∧ IsMultiplicative χ₂ ∧
      χ₁ ≠ 0 ∧ χ₂ ≠ 0 ∧ χ₁ ≠ χ₂ ∧ q ≠ α ∧ q ≠ -α ∧ c ^ 2 = 1 + q ^ 2 - α ^ 2 ∧
      f = α • ((χ₁ + χ₂) / 2) + q • ((χ₁ - χ₂) / 2) ∧
      g = (χ₁ + χ₂) / 2 + c • ((χ₁ - χ₂) / 2)) ∨
    (α ≠ 0 ∧ ∃ χ₁ χ₂ : S → ℂ, IsMultiplicative χ₁ ∧ IsMultiplicative χ₂ ∧
      χ₁ ≠ 0 ∧ χ₂ ≠ 0 ∧ χ₁ ≠ χ₂ ∧ f = α • χ₁ ∧ g = χ₂) ∨
    (∃ χ h : S → ℂ, IsMultiplicative χ ∧ χ ≠ 0 ∧ h ≠ 0 ∧ IsSpecialSineLaw χ h ∧
      f = α • χ + h ∧ (g = χ + h ∨ g = χ - h)) := by
  by_cases hα1 : α = 1
  · subst hα1
    exact stetkaer_linearIndependent_one hsol hlin
  · by_cases hαm1 : α = -1
    · subst hαm1
      exact stetkaer_linearIndependent_neg_one hsol hlin
    · exact stetkaer_linearIndependent_ne_one_ne_neg_one hα1 hαm1 hsol hlin

end StetkaerClassification

section EbanksSpecialSineLaw

/-- Ideal-layer characterization of `σ`-even solutions `h : S → ℂ` of `IsSpecialSineLaw χ h`
associated with a `σ`-invariant multiplicative homomorphism `χ : S →ₙ* ℂ`. -/
theorem isInvEven_and_isSpecialSineLaw_iff_ebanks {S : Type*} [Semigroup S]
    (σ : S ≃* S) {χ : S →ₙ* ℂ}
    (hχ_even : χ.comp σ.toMulHom = χ) {h : S → ℂ} :
    IsInvEven σ h ∧ IsSpecialSineLaw χ h ↔
      ∃ (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        h = χ.idealLayerExt A ρ ∧ IsAdditive A ∧
        (∀ u : ↥χ.nonNullSubsemigroup, A (χ.nonNullEquiv σ hχ_even u) = A u) ∧
        (∀ p : ↥χ.primeLayer, ρ (χ.primeLayerEquiv σ hχ_even p) = ρ p) ∧
        χ.IsPrimeLayerMultiplier ρ ∧
        (∀ x ∈ χ.nullIdeal \ χ.primeLayer, ∀ y ∉ χ.nullIdeal,
          h (x * y) = 0 ∧ h (y * x) = 0) := by
  have hχ_apply : ∀ x : S, χ (σ x) = χ x := fun x ↦
    congrArg (fun φ : S →ₙ* ℂ ↦ φ x) hχ_even
  constructor
  · rintro ⟨heven, hh⟩
    obtain ⟨A, ρ, hA, hρ, hII, hh_eq⟩ :=
      exists_idealLayerExt_of_mul_eq_add_mul (isSpecialSineLaw_iff.1 hh)
    refine ⟨A, ρ, hh_eq, hA, ?_, ?_, hρ, ?_⟩
    · intro u
      have hu0 : χ u.1 ≠ 0 := u.2
      have h1 : h u.1 = χ u.1 * A u := by
        rw [hh_eq, MulHom.idealLayerExt_of_mem_nonNull χ A ρ u.2]
      have h2 : h (σ u.1) = χ u.1 * A (χ.nonNullEquiv σ hχ_even u) := by
        have hcoe : ((χ.nonNullEquiv σ hχ_even u : ↥χ.nonNullSubsemigroup) : S) = σ u.1 :=
          MulHom.coe_nonNullEquiv_apply χ σ hχ_even u
        rw [← hcoe, hh_eq, MulHom.idealLayerExt_of_mem_nonNull χ A ρ
          (χ.nonNullEquiv σ hχ_even u).2, Subtype.coe_eta, hcoe, hχ_apply u.1]
      have hmul : χ u.1 * A (χ.nonNullEquiv σ hχ_even u) = χ u.1 * A u := by
        rw [← h2, ← h1, isInvEven_iff.1 heven u.1]
      exact mul_left_cancel₀ hu0 hmul
    · intro p
      have h1 : h p.1 = ρ p := by
        rw [hh_eq, MulHom.idealLayerExt_of_mem_primeLayer χ A ρ p.2]
      have h2 : h (σ p.1) = ρ (χ.primeLayerEquiv σ hχ_even p) := by
        have hcoe : ((χ.primeLayerEquiv σ hχ_even p : ↥χ.primeLayer) : S) = σ p.1 :=
          MulHom.coe_primeLayerEquiv_apply χ σ hχ_even p
        rw [← hcoe, hh_eq, MulHom.idealLayerExt_of_mem_primeLayer χ A ρ
          (χ.primeLayerEquiv σ hχ_even p).2]
      rw [← h2, ← h1, isInvEven_iff.1 heven p.1]
    · rw [hh_eq]
      exact (MulHom.isNonPrimeAnnihilated_iff_idealLayerExt χ A ρ).1 hII
  · rintro ⟨A, ρ, hh_eq, hA, hA_even, hρ_even, hρ, hzero⟩
    have hII : χ.IsNonPrimeAnnihilated ρ := by
      rw [hh_eq] at hzero
      exact (MulHom.isNonPrimeAnnihilated_iff_idealLayerExt χ A ρ).2 hzero
    refine ⟨?_, ?_⟩
    · rw [isInvEven_iff]
      intro x
      rw [hh_eq]
      by_cases hx : x ∈ χ.nonNullSubsemigroup
      · have hcoe : ((χ.nonNullEquiv σ hχ_even ⟨x, hx⟩ : ↥χ.nonNullSubsemigroup) : S) = σ x :=
          MulHom.coe_nonNullEquiv_apply χ σ hχ_even ⟨x, hx⟩
        rw [← hcoe, MulHom.idealLayerExt_of_mem_nonNull χ A ρ
          (χ.nonNullEquiv σ hχ_even ⟨x, hx⟩).2, MulHom.idealLayerExt_of_mem_nonNull χ A ρ hx,
          Subtype.coe_eta, hcoe, hχ_apply x, hA_even ⟨x, hx⟩]
      · have hx0 : x ∈ χ.nullIdeal := by
          simpa [MulHom.mem_nonNullSubsemigroup_iff, MulHom.mem_nullIdeal_iff] using hx
        have hsx0 : σ x ∈ χ.nullIdeal := (MulHom.mem_nullIdeal_apply_iff hχ_even).2 hx0
        by_cases hp : x ∈ χ.primeLayer
        · have hcoe : ((χ.primeLayerEquiv σ hχ_even ⟨x, hp⟩ : ↥χ.primeLayer) : S) = σ x :=
            MulHom.coe_primeLayerEquiv_apply χ σ hχ_even ⟨x, hp⟩
          rw [← hcoe, MulHom.idealLayerExt_of_mem_primeLayer χ A ρ
            (χ.primeLayerEquiv σ hχ_even ⟨x, hp⟩).2,
            MulHom.idealLayerExt_of_mem_primeLayer χ A ρ hp, hρ_even ⟨x, hp⟩]
        · have hsnp : σ x ∉ χ.primeLayer := fun hsp ↦
            hp ((MulHom.mem_primeLayer_apply_iff hχ_even).1 hsp)
          rw [MulHom.idealLayerExt_of_mem_nullIdeal_diff_primeLayer χ A ρ ⟨hsx0, hsnp⟩,
            MulHom.idealLayerExt_of_mem_nullIdeal_diff_primeLayer χ A ρ ⟨hx0, hp⟩]
    · rw [hh_eq, isSpecialSineLaw_iff]
      exact MulHom.idealLayerExt_mul_eq_iff.2 ⟨hA, hρ, hII⟩

end EbanksSpecialSineLaw

end Papers.arxiv_2210_08133
