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

import Mathlib.Analysis.Complex.Basic
import Papers.arxiv_2210_08133.Lemmas
import Papers.arxiv_2210_08133.NecessitySubcases
import Papers.arxiv_2210_08133.StetkaerEbanks

/-!
# Classification of the Generalized Cosine Addition Law on Semigroups

This module proves the complete eight-family classification of complex-valued solutions
`g, f : S → ℂ` of the generalized cosine addition law
`g (x * σ y) = g x * g y - f x * f y + α * f (x * σ y)` on an arbitrary nonempty semigroup `S`
equipped with an involutive automorphism `σ : S ≃* S`, together with Ebanks' explicit piecewise
description of the special sine-addition family, abelianness of solutions outside the degenerate
proportional family `g = ±f`, and automatic continuity of `g` from continuity of `f` on topological
semigroups, following Section 3 of Youssef Aserrar and Elhoucien Elqorachi, *A generalization of the
cosine addition law on semigroups* (`arXiv:2210.08133v1`).

## Main declarations

- `Papers.arxiv_2210_08133.isGenCosineLaw_iff_families`: complete eight-family necessary and
  sufficient classification of `Papers.arxiv_2210_08133.IsGenCosineLaw σ α g f` on nonempty
  semigroups with involutive automorphism `σ`.
- `Papers.arxiv_2210_08133.isGenCosineLaw_iff_ebanks`: complete eight-family classification
  refining the seventh family via Ebanks' `(A, ρ)` ideal-layer decomposition
  `MulHom.idealLayerExt`.
- `Papers.arxiv_2210_08133.IsGenCosineLaw.isAbelian_of_not_case_one`: outside the first family
  `(α = 1 ∨ α = -1) ∧ f ≠ 0 ∧ g = α • f`, both `g` and `f` are abelian (`Semigroup.IsAbelian`).
- `Papers.arxiv_2210_08133.IsGenCosineLaw.continuous_left_of_continuous_right`: on a topological
  semigroup `S`, if `f` is continuous and `f ≠ α • χ` for every continuous multiplicative
  function `χ : S → ℂ`, then `g` is continuous.

## Source correspondence

- **Section 3, Theorem 3.4** (, lines 261–276):
  `Papers.arxiv_2210_08133.isGenCosineLaw_iff_families`,
  `Papers.arxiv_2210_08133.IsGenCosineLaw.isAbelian_of_not_case_one`,
  `Papers.arxiv_2210_08133.IsGenCosineLaw.continuous_left_of_continuous_right`.
- **Section 3, Corollary 3.5** (, lines 487–510):
  `Papers.arxiv_2210_08133.isGenCosineLaw_iff_ebanks`.

## Formalization Notes

In the proof of Theorem 3.4, Subcase B.2(i) (lines 323–327), substituting `α = 0` and
`√(1 + q^2 + α^2) = 0` into `g = (χ₁ + χ₂) / 2 ± √(1 + q^2 + α^2) (χ₁ - χ₂) / 2` yields
`g = (χ₁ + χ₂) / 2` rather than `g = ±(χ₂ - χ₁) / 2`. Together with `f = ±(χ₂ - χ₁) / 2` and
`χ₁ = invDual σ χ₂`, this pair is linearly independent and realizes Family (8) at `α = 0`, leaving
the statement of Theorem 3.4 unchanged.
-/

public section

namespace Papers.arxiv_2210_08133

open Semigroup

private abbrev GenCosineLawFamilies {S : Type*} [Semigroup S]
    (σ : S ≃* S) (α : ℂ) (g f : S → ℂ) : Prop :=
  ((α = 1 ∨ α = -1) ∧ f ≠ 0 ∧ g = α • f) ∨
  (α ≠ 1 ∧ f = g ∧ g ≠ 0 ∧ ∀ z ∈ sqSet (Set.univ : Set S), g z = 0) ∨
  (α ≠ -1 ∧ f = -g ∧ g ≠ 0 ∧ ∀ z ∈ sqSet (Set.univ : Set S), g z = 0) ∨
  (∃ (q c : ℂ) (χ : S → ℂ), IsMultiplicative χ ∧ χ ≠ 0 ∧ IsInvEven σ χ ∧
    c ^ 2 = 1 + q ^ 2 - α ^ 2 ∧ f = ((q + α) / 2) • χ ∧ g = ((1 + c) / 2) • χ) ∨
  (∃ (q c : ℂ) (χ₁ χ₂ : S → ℂ), IsMultiplicative χ₁ ∧ IsMultiplicative χ₂ ∧
    χ₁ ≠ 0 ∧ χ₂ ≠ 0 ∧ χ₁ ≠ χ₂ ∧ IsInvEven σ χ₁ ∧ IsInvEven σ χ₂ ∧
    q ≠ α ∧ q ≠ -α ∧ c ^ 2 = 1 + q ^ 2 - α ^ 2 ∧
    f = α • ((χ₁ + χ₂) / 2) + q • ((χ₁ - χ₂) / 2) ∧
    g = (χ₁ + χ₂) / 2 + c • ((χ₁ - χ₂) / 2)) ∨
  (α ≠ 0 ∧ ∃ χ₁ χ₂ : S → ℂ, IsMultiplicative χ₁ ∧ IsMultiplicative χ₂ ∧
    χ₁ ≠ 0 ∧ χ₂ ≠ 0 ∧ χ₁ ≠ χ₂ ∧ IsInvEven σ χ₁ ∧ IsInvEven σ χ₂ ∧
    f = α • χ₁ ∧ g = χ₂) ∨
  (∃ χ h : S → ℂ, IsMultiplicative χ ∧ χ ≠ 0 ∧ IsInvEven σ χ ∧
    IsInvEven σ h ∧ IsSpecialSineLaw χ h ∧
    f = α • χ + h ∧ (g = χ + h ∨ g = χ - h)) ∨
  (α ≠ 1 ∧ α ≠ -1 ∧ ∃ χ : S → ℂ, IsMultiplicative χ ∧ χ ≠ invDual σ χ ∧
    f = ((1 + α) / 2) • χ - ((1 - α) / 2) • invDual σ χ ∧
    g = ((1 + α) / 2) • χ + ((1 - α) / 2) • invDual σ χ)

section Sufficiency

private lemma isGenCosineLaw_of_families {S : Type*} [Semigroup S]
    (σ : S ≃* S) (hσ : Function.Involutive σ) {α : ℂ} {g f : S → ℂ}
    (hfam : GenCosineLawFamilies σ α g f) : IsGenCosineLaw σ α g f := by
  rw [isGenCosineLaw_iff]
  intro x y
  rcases hfam with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · rcases h1 with ⟨hα, _, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases hα with rfl | rfl <;> ring
  · rcases h2 with ⟨_, rfl, _, hsq⟩
    rw [hsq (x * σ y) (mul_mem_sqSet_univ x (σ y))]; ring
  · rcases h3 with ⟨_, rfl, _, hsq⟩
    simp only [Pi.neg_apply, hsq (x * σ y) (mul_mem_sqSet_univ x (σ y))]; ring
  · rcases h4 with ⟨q, c, χ, hχ, _, hχe, hc2, rfl, rfl⟩
    have hmul : χ (x * σ y) = χ x * χ y := by
      rw [isMultiplicative_iff.1 hχ x (σ y), isInvEven_iff.1 hχe y]
    simp only [Pi.smul_apply, smul_eq_mul, hmul]
    linear_combination -(χ x * χ y / 4) * hc2
  · rcases h5 with ⟨q, c, χ₁, χ₂, hχ₁, hχ₂, _, _, _, hχ₁e, hχ₂e, _, _, hc2, rfl, rfl⟩
    have hm1 : χ₁ (x * σ y) = χ₁ x * χ₁ y := by
      rw [isMultiplicative_iff.1 hχ₁ x (σ y), isInvEven_iff.1 hχ₁e y]
    have hm2 : χ₂ (x * σ y) = χ₂ x * χ₂ y := by
      rw [isMultiplicative_iff.1 hχ₂ x (σ y), isInvEven_iff.1 hχ₂e y]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.div_apply, Pi.ofNat_apply,
      smul_eq_mul, hm1, hm2]
    linear_combination -((χ₁ x - χ₂ x) * (χ₁ y - χ₂ y) / 4) * hc2
  · rcases h6 with ⟨_, χ₁, χ₂, hχ₁, hχ₂, _, _, _, hχ₁e, hχ₂e, rfl, hg_eq⟩
    rw [hg_eq]
    have hm1 : χ₁ (x * σ y) = χ₁ x * χ₁ y := by
      rw [isMultiplicative_iff.1 hχ₁ x (σ y), isInvEven_iff.1 hχ₁e y]
    have hm2 : χ₂ (x * σ y) = χ₂ x * χ₂ y := by
      rw [isMultiplicative_iff.1 hχ₂ x (σ y), isInvEven_iff.1 hχ₂e y]
    simp only [Pi.smul_apply, smul_eq_mul, hm1, hm2]; ring
  · rcases h7 with ⟨χ, h, hχ, _, hχe, hhe, hhsine, rfl, hg_cases⟩
    have hm : χ (x * σ y) = χ x * χ y := by
      rw [isMultiplicative_iff.1 hχ x (σ y), isInvEven_iff.1 hχe y]
    have hs : h (x * σ y) = h x * χ y + h y * χ x := by
      rw [isSpecialSineLaw_iff.1 hhsine x (σ y), isInvEven_iff.1 hχe y, isInvEven_iff.1 hhe y]
    rcases hg_cases with rfl | rfl
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hm, hs]; ring
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hm, hs]; ring
  · rcases h8 with ⟨_, _, χ, hχ, _, rfl, rfl⟩
    have hm1 : χ (x * σ y) = χ x * invDual σ χ y := by
      rw [isMultiplicative_iff.1 hχ x (σ y), invDual_apply]
    have hm2 : invDual σ χ (x * σ y) = invDual σ χ x * χ y := by
      rw [invDual_apply, map_mul, hσ y, isMultiplicative_iff.1 hχ (σ x) y, invDual_apply]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hm1, hm2]; ring

end Sufficiency

section MainClassification

/-- Complete eight-family classification of complex-valued solutions `g, f : S → ℂ` of the
generalized cosine addition law `IsGenCosineLaw σ α g f` on a nonempty semigroup `S` equipped with
an involutive automorphism `σ : S ≃* S`. -/
theorem isGenCosineLaw_iff_families {S : Type*} [Semigroup S] [Nonempty S]
    (σ : S ≃* S) (hσ : Function.Involutive σ) (α : ℂ) (g f : S → ℂ) :
    IsGenCosineLaw σ α g f ↔
      ((α = 1 ∨ α = -1) ∧ f ≠ 0 ∧ g = α • f) ∨
      (α ≠ 1 ∧ f = g ∧ g ≠ 0 ∧ ∀ z ∈ sqSet (Set.univ : Set S), g z = 0) ∨
      (α ≠ -1 ∧ f = -g ∧ g ≠ 0 ∧ ∀ z ∈ sqSet (Set.univ : Set S), g z = 0) ∨
      (∃ (q c : ℂ) (χ : S → ℂ), IsMultiplicative χ ∧ χ ≠ 0 ∧ IsInvEven σ χ ∧
        c ^ 2 = 1 + q ^ 2 - α ^ 2 ∧ f = ((q + α) / 2) • χ ∧ g = ((1 + c) / 2) • χ) ∨
      (∃ (q c : ℂ) (χ₁ χ₂ : S → ℂ), IsMultiplicative χ₁ ∧ IsMultiplicative χ₂ ∧
        χ₁ ≠ 0 ∧ χ₂ ≠ 0 ∧ χ₁ ≠ χ₂ ∧ IsInvEven σ χ₁ ∧ IsInvEven σ χ₂ ∧
        q ≠ α ∧ q ≠ -α ∧ c ^ 2 = 1 + q ^ 2 - α ^ 2 ∧
        f = α • ((χ₁ + χ₂) / 2) + q • ((χ₁ - χ₂) / 2) ∧
        g = (χ₁ + χ₂) / 2 + c • ((χ₁ - χ₂) / 2)) ∨
      (α ≠ 0 ∧ ∃ χ₁ χ₂ : S → ℂ, IsMultiplicative χ₁ ∧ IsMultiplicative χ₂ ∧
        χ₁ ≠ 0 ∧ χ₂ ≠ 0 ∧ χ₁ ≠ χ₂ ∧ IsInvEven σ χ₁ ∧ IsInvEven σ χ₂ ∧
        f = α • χ₁ ∧ g = χ₂) ∨
      (∃ χ h : S → ℂ, IsMultiplicative χ ∧ χ ≠ 0 ∧ IsInvEven σ χ ∧
        IsInvEven σ h ∧ IsSpecialSineLaw χ h ∧
        f = α • χ + h ∧ (g = χ + h ∨ g = χ - h)) ∨
      (α ≠ 1 ∧ α ≠ -1 ∧ ∃ χ : S → ℂ, IsMultiplicative χ ∧ χ ≠ invDual σ χ ∧
        f = ((1 + α) / 2) • χ - ((1 - α) / 2) • invDual σ χ ∧
        g = ((1 + α) / 2) • χ + ((1 - α) / 2) • invDual σ χ) := by
  refine ⟨fun hsol ↦ ?_, isGenCosineLaw_of_families σ hσ⟩
  by_cases hlin : LinearIndependent ℂ ![g, f]
  · exact genCosineLaw_of_linearIndependent σ hσ hsol hlin
  · rcases genCosineLaw_of_not_linearIndependent σ hσ hsol hlin with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))

/-- Complete eight-family classification of complex-valued solutions `g, f : S → ℂ` of
`IsGenCosineLaw σ α g f` on a nonempty semigroup `S` with involutive automorphism `σ : S ≃* S`,
characterizing the special sine-addition family explicitly via `MulHom.idealLayerExt`. -/
theorem isGenCosineLaw_iff_ebanks {S : Type*} [Semigroup S] [Nonempty S]
    (σ : S ≃* S) (hσ : Function.Involutive σ) (α : ℂ) (g f : S → ℂ) :
    IsGenCosineLaw σ α g f ↔
      ((α = 1 ∨ α = -1) ∧ f ≠ 0 ∧ g = α • f) ∨
      (α ≠ 1 ∧ f = g ∧ g ≠ 0 ∧ ∀ z ∈ sqSet (Set.univ : Set S), g z = 0) ∨
      (α ≠ -1 ∧ f = -g ∧ g ≠ 0 ∧ ∀ z ∈ sqSet (Set.univ : Set S), g z = 0) ∨
      (∃ (q c : ℂ) (χ : S → ℂ), IsMultiplicative χ ∧ χ ≠ 0 ∧ IsInvEven σ χ ∧
        c ^ 2 = 1 + q ^ 2 - α ^ 2 ∧ f = ((q + α) / 2) • χ ∧ g = ((1 + c) / 2) • χ) ∨
      (∃ (q c : ℂ) (χ₁ χ₂ : S → ℂ), IsMultiplicative χ₁ ∧ IsMultiplicative χ₂ ∧
        χ₁ ≠ 0 ∧ χ₂ ≠ 0 ∧ χ₁ ≠ χ₂ ∧ IsInvEven σ χ₁ ∧ IsInvEven σ χ₂ ∧
        q ≠ α ∧ q ≠ -α ∧ c ^ 2 = 1 + q ^ 2 - α ^ 2 ∧
        f = α • ((χ₁ + χ₂) / 2) + q • ((χ₁ - χ₂) / 2) ∧
        g = (χ₁ + χ₂) / 2 + c • ((χ₁ - χ₂) / 2)) ∨
      (α ≠ 0 ∧ ∃ χ₁ χ₂ : S → ℂ, IsMultiplicative χ₁ ∧ IsMultiplicative χ₂ ∧
        χ₁ ≠ 0 ∧ χ₂ ≠ 0 ∧ χ₁ ≠ χ₂ ∧ IsInvEven σ χ₁ ∧ IsInvEven σ χ₂ ∧
        f = α • χ₁ ∧ g = χ₂) ∨
      (∃ (χ : S →ₙ* ℂ) (h : S → ℂ) (hχ_even : χ.comp σ.toMulHom = χ),
        (χ : S → ℂ) ≠ 0 ∧
        (∃ (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
          h = χ.idealLayerExt A ρ ∧ IsAdditive A ∧
          (∀ u : ↥χ.nonNullSubsemigroup, A (χ.nonNullEquiv σ hχ_even u) = A u) ∧
          (∀ p : ↥χ.primeLayer, ρ (χ.primeLayerEquiv σ hχ_even p) = ρ p) ∧
          χ.IsPrimeLayerMultiplier ρ ∧
          (∀ x ∈ χ.nullIdeal \ χ.primeLayer, ∀ y ∉ χ.nullIdeal,
            h (x * y) = 0 ∧ h (y * x) = 0)) ∧
        f = α • (χ : S → ℂ) + h ∧ (g = (χ : S → ℂ) + h ∨ g = (χ : S → ℂ) - h)) ∨
      (α ≠ 1 ∧ α ≠ -1 ∧ ∃ χ : S → ℂ, IsMultiplicative χ ∧ χ ≠ invDual σ χ ∧
        f = ((1 + α) / 2) • χ - ((1 - α) / 2) • invDual σ χ ∧
        g = ((1 + α) / 2) • χ + ((1 - α) / 2) • invDual σ χ) := by
  rw [isGenCosineLaw_iff_families σ hσ α g f]
  refine or_congr_right (or_congr_right (or_congr_right (or_congr_right
    (or_congr_right (or_congr_right (or_congr_left ⟨?_, ?_⟩))))))
  · rintro ⟨χ, h, hχ, hχ0, hχ_even, hhe, hh, hf_eq, hg_eq⟩
    obtain ⟨φ, rfl⟩ : ∃ φ : S →ₙ* ℂ, (φ : S → ℂ) = χ :=
      ⟨hχ.toMulHom, funext (toMulHom_apply hχ)⟩
    have hφ_even : φ.comp σ.toMulHom = φ := isInvEven_mulHom_iff.1 hχ_even
    exact ⟨φ, h, hφ_even, hχ0,
      (isInvEven_and_isSpecialSineLaw_iff_ebanks σ hφ_even).1 ⟨hhe, hh⟩, hf_eq, hg_eq⟩
  · rintro ⟨χ, h, hχ_even, hχ0, heb, hf_eq, hg_eq⟩
    obtain ⟨hhe, hh⟩ := (isInvEven_and_isSpecialSineLaw_iff_ebanks σ hχ_even).2 heb
    exact ⟨χ, h, isMultiplicative_mulHom χ, hχ0, isInvEven_mulHom_iff.2 hχ_even,
      hhe, hh, hf_eq, hg_eq⟩

end MainClassification

section AbeliannessAndContinuity

private lemma isAbelian_of_zero_on_sqSet {S : Type*} [Semigroup S] {k : S → ℂ}
    (hsq : ∀ z ∈ sqSet (Set.univ : Set S), k z = 0) : IsAbelian k := by
  rw [isAbelian_iff k, isCentral_iff k]
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rw [hsq (x * y) (mul_mem_sqSet_univ x y), hsq (y * x) (mul_mem_sqSet_univ y x)]
  · rw [hsq (x * y * z) (mul_mem_sqSet_univ (x * y) z),
      hsq (x * z * y) (mul_mem_sqSet_univ (x * z) y)]

private lemma isAbelian_div_two {S : Type*} [Semigroup S] {k : S → ℂ} (hk : IsAbelian k) :
    IsAbelian (k / 2) := by
  have heq : k / 2 = (2 : ℂ)⁻¹ • k := by
    ext x; simp only [Pi.div_apply, Pi.ofNat_apply, Pi.smul_apply, smul_eq_mul]; ring
  exact heq ▸ hk.smul (2 : ℂ)⁻¹

/-- Outside the exceptional family `(α = 1 ∨ α = -1) ∧ f ≠ 0 ∧ g = α • f`, every solution pair
`g, f : S → ℂ` of `IsGenCosineLaw σ α g f` with involutive automorphism `σ` consists of abelian
functions on `S`. -/
theorem IsGenCosineLaw.isAbelian_of_not_case_one {S : Type*} [Semigroup S]
    (σ : S ≃* S) (hσ : Function.Involutive σ) {α : ℂ} {g f : S → ℂ}
    (hsol : IsGenCosineLaw σ α g f)
    (hnot1 : ¬ ((α = 1 ∨ α = -1) ∧ f ≠ 0 ∧ g = α • f)) :
    IsAbelian g ∧ IsAbelian f := by
  by_cases hne_empty : Nonempty S
  · rcases (isGenCosineLaw_iff_families σ hσ α g f).1 hsol with
      h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact False.elim (hnot1 h1)
    · rcases h2 with ⟨_, rfl, _, hsq⟩
      have hg := isAbelian_of_zero_on_sqSet hsq
      exact ⟨hg, hg⟩
    · rcases h3 with ⟨_, rfl, _, hsq⟩
      have hg := isAbelian_of_zero_on_sqSet hsq
      exact ⟨hg, hg.neg⟩
    · rcases h4 with ⟨q, c, χ, hχ, _, _, _, rfl, rfl⟩
      exact ⟨hχ.isAbelian.smul ((1 + c) / 2), hχ.isAbelian.smul ((q + α) / 2)⟩
    · rcases h5 with ⟨q, c, χ₁, χ₂, hχ₁, hχ₂, _, _, _, _, _, _, _, _, rfl, rfl⟩
      have hsum := isAbelian_div_two (hχ₁.isAbelian.add hχ₂.isAbelian)
      have hdiff := isAbelian_div_two (hχ₁.isAbelian.sub hχ₂.isAbelian)
      exact ⟨hsum.add (hdiff.smul c), (hsum.smul α).add (hdiff.smul q)⟩
    · rcases h6 with ⟨_, χ₁, χ₂, hχ₁, hχ₂, _, _, _, _, _, rfl, rfl⟩
      exact ⟨hχ₂.isAbelian, hχ₁.isAbelian.smul α⟩
    · rcases h7 with ⟨χ, h, hχ, _, _, _, hh, rfl, hg_cases⟩
      have hχa := hχ.isAbelian
      have hha := hh.isAbelian hχ
      rcases hg_cases with rfl | rfl
      · exact ⟨hχa.add hha, (hχa.smul α).add hha⟩
      · exact ⟨hχa.sub hha, (hχa.smul α).add hha⟩
    · rcases h8 with ⟨_, _, χ, hχ, _, rfl, rfl⟩
      have hχa := hχ.isAbelian
      have hχ'a := (hχ.invDual σ).isAbelian
      exact ⟨(hχa.smul ((1 + α) / 2)).add (hχ'a.smul ((1 - α) / 2)),
        (hχa.smul ((1 + α) / 2)).sub (hχ'a.smul ((1 - α) / 2))⟩
  · have : IsEmpty S := not_nonempty_iff.1 hne_empty
    have hab : ∀ k : S → ℂ, IsAbelian k := fun k ↦ by
      rw [isAbelian_iff k, isCentral_iff k]
      exact ⟨fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩
    exact ⟨hab g, hab f⟩

private lemma continuous_of_combo_isMultiplicative {S : Type*} [Semigroup S]
    [TopologicalSpace S] [ContinuousMul S]
    {ψ₁ ψ₂ : S → ℂ} (hψ₁ : IsMultiplicative ψ₁) (hψ₂ : IsMultiplicative ψ₂)
    (hne : ψ₁ ≠ ψ₂) {a₁ a₂ : ℂ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hcont : Continuous (a₁ • ψ₁ + a₂ • ψ₂)) :
    Continuous ψ₁ ∧ Continuous ψ₂ := by
  let F : S → ℂ := a₁ • ψ₁ + a₂ • ψ₂
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hne
  have hc1 : a₁ * (ψ₁ y₀ - ψ₂ y₀) ≠ 0 := mul_ne_zero ha₁ (sub_ne_zero.2 hy₀)
  have hψ₁_eq : ψ₁ = fun x ↦ (a₁ * (ψ₁ y₀ - ψ₂ y₀))⁻¹ * (F (x * y₀) - ψ₂ y₀ * F x) := by
    ext x
    have hrel : F (x * y₀) - ψ₂ y₀ * F x = a₁ * (ψ₁ y₀ - ψ₂ y₀) * ψ₁ x := by
      simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        isMultiplicative_iff.1 hψ₁ x y₀, isMultiplicative_iff.1 hψ₂ x y₀]; ring
    rw [hrel, inv_mul_cancel_left₀ hc1]
  have hψ₁_cont : Continuous ψ₁ := by
    rw [hψ₁_eq]
    exact continuous_const.mul
      ((hcont.comp (continuous_id.mul continuous_const)).sub (continuous_const.mul hcont))
  have hψ₂_eq : ψ₂ = a₂⁻¹ • (F - a₁ • ψ₁) := by
    ext x; simp only [F, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    field_simp [ha₂]; ring
  exact ⟨hψ₁_cont, hψ₂_eq ▸ continuous_const.smul (hcont.sub (continuous_const.smul hψ₁_cont))⟩

private lemma continuous_of_specialSineLaw {S : Type*} [Semigroup S]
    [TopologicalSpace S] [ContinuousMul S]
    {α : ℂ} {χ h : S → ℂ} (hχ : IsMultiplicative χ) (hh0 : h ≠ 0)
    (hh : IsSpecialSineLaw χ h) (hcont : Continuous (α • χ + h)) :
    Continuous χ ∧ Continuous h := by
  let F : S → ℂ := α • χ + h
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hh0
  have hχ_eq : χ = fun x ↦ (h y₀)⁻¹ * (F (x * y₀) - χ y₀ * F x) := by
    ext x
    have hrel : F (x * y₀) - χ y₀ * F x = h y₀ * χ x := by
      simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        isMultiplicative_iff.1 hχ x y₀, isSpecialSineLaw_iff.1 hh x y₀]; ring
    rw [hrel, inv_mul_cancel_left₀ hy₀]
  have hχ_cont : Continuous χ := by
    rw [hχ_eq]
    exact continuous_const.mul
      ((hcont.comp (continuous_id.mul continuous_const)).sub (continuous_const.mul hcont))
  have hh_eq : h = F - α • χ := by
    ext x; simp only [F, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  exact ⟨hχ_cont, hh_eq ▸ hcont.sub (continuous_const.smul hχ_cont)⟩

/-- On a topological semigroup `S` with involutive automorphism `σ : S ≃* S`, if `(g, f)` satisfies
`IsGenCosineLaw σ α g f`, `f` is continuous, and `f ≠ α • χ` for every continuous multiplicative
function `χ : S → ℂ`, then `g` is continuous. -/
theorem IsGenCosineLaw.continuous_left_of_continuous_right {S : Type*} [Semigroup S]
    [TopologicalSpace S] [ContinuousMul S]
    (σ : S ≃* S) (hσ : Function.Involutive σ) {α : ℂ} {g f : S → ℂ}
    (hsol : IsGenCosineLaw σ α g f) (hf : Continuous f)
    (hnot : ∀ χ : S → ℂ, IsMultiplicative χ → Continuous χ → f ≠ α • χ) :
    Continuous g := by
  by_cases hne_empty : Nonempty S
  · have hf_ne_zero : f ≠ 0 := fun hf0 ↦
      hnot 0 isMultiplicative_zero continuous_const (by rw [hf0, smul_zero])
    rcases (isGenCosineLaw_iff_families σ hσ α g f).1 hsol with
      h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · rcases h1 with ⟨_, _, rfl⟩
      exact continuous_const.smul hf
    · rcases h2 with ⟨_, rfl, _, _⟩
      exact hf
    · rcases h3 with ⟨_, hf_eq, _, _⟩
      have hg_eq : g = -f := by rw [hf_eq, neg_neg]
      exact hg_eq ▸ hf.neg
    · rcases h4 with ⟨q, c, χ, _, _, _, _, rfl, rfl⟩
      have hqa : (q + α) / 2 ≠ 0 := fun h0 ↦ hf_ne_zero (by rw [h0, zero_smul])
      have hχ_eq : χ = ((q + α) / 2)⁻¹ • (((q + α) / 2) • χ) := by
        rw [smul_smul, inv_mul_cancel₀ hqa, one_smul]
      exact continuous_const.smul (hχ_eq ▸ continuous_const.smul hf)
    · rcases h5 with ⟨q, c, χ₁, χ₂, hχ₁, hχ₂, _, _, hne, _, _, hqα, hqmα, _, rfl, rfl⟩
      have hf_comb :
          α • ((χ₁ + χ₂) / 2) + q • ((χ₁ - χ₂) / 2) =
            ((α + q) / 2) • χ₁ + ((α - q) / 2) • χ₂ := by
        ext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.div_apply, Pi.ofNat_apply,
          smul_eq_mul]; ring
      have ha1 : (α + q) / 2 ≠ 0 :=
        div_ne_zero (fun h0 ↦ hqmα (by linear_combination h0)) (by norm_num)
      have ha2 : (α - q) / 2 ≠ 0 :=
        div_ne_zero (fun h0 ↦ hqα (by linear_combination -h0)) (by norm_num)
      rw [hf_comb] at hf
      obtain ⟨hχ₁c, hχ₂c⟩ := continuous_of_combo_isMultiplicative hχ₁ hχ₂ hne ha1 ha2 hf
      have hg_comb :
          (χ₁ + χ₂) / 2 + c • ((χ₁ - χ₂) / 2) =
            ((1 + c) / 2) • χ₁ + ((1 - c) / 2) • χ₂ := by
        ext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.div_apply, Pi.ofNat_apply,
          smul_eq_mul]; ring
      rw [hg_comb]
      exact (continuous_const.smul hχ₁c).add (continuous_const.smul hχ₂c)
    · rcases h6 with ⟨hα0, χ₁, _, hχ₁, _, _, _, _, _, _, rfl, _⟩
      have hχ₁_eq : χ₁ = α⁻¹ • (α • χ₁) := by rw [smul_smul, inv_mul_cancel₀ hα0, one_smul]
      exact False.elim (hnot χ₁ hχ₁ (hχ₁_eq ▸ continuous_const.smul hf) rfl)
    · rcases h7 with ⟨χ, h, hχ, _, _, _, hh, rfl, hg_cases⟩
      by_cases hh0 : h = 0
      · subst hh0
        rw [add_zero] at hf hf_ne_zero hnot
        have hα0 : α ≠ 0 := fun h0 ↦ hf_ne_zero (by rw [h0, zero_smul])
        have hχ_eq : χ = α⁻¹ • (α • χ) := by rw [smul_smul, inv_mul_cancel₀ hα0, one_smul]
        exact False.elim (hnot χ hχ (hχ_eq ▸ continuous_const.smul hf) rfl)
      · obtain ⟨hχc, hhc⟩ := continuous_of_specialSineLaw hχ hh0 hh hf
        rcases hg_cases with rfl | rfl
        · exact hχc.add hhc
        · exact hχc.sub hhc
    · rcases h8 with ⟨hα1, hαm1, χ, hχ, hne, rfl, rfl⟩
      have hf_comb :
          ((1 + α) / 2) • χ - ((1 - α) / 2) • invDual σ χ =
            ((1 + α) / 2) • χ + (-(1 - α) / 2) • invDual σ χ := by
        ext x; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have ha1 : (1 + α) / 2 ≠ 0 :=
        div_ne_zero (fun h0 ↦ hαm1 (by linear_combination h0)) (by norm_num)
      have ha2 : -(1 - α) / 2 ≠ 0 :=
        div_ne_zero (fun h0 ↦ hα1 (by linear_combination h0)) (by norm_num)
      rw [hf_comb] at hf
      obtain ⟨hχc, hχ'c⟩ :=
        continuous_of_combo_isMultiplicative hχ (hχ.invDual σ) hne ha1 ha2 hf
      exact (continuous_const.smul hχc).add (continuous_const.smul hχ'c)
  · have : IsEmpty S := not_nonempty_iff.1 hne_empty
    exact continuous_of_discreteTopology

end AbeliannessAndContinuity

end Papers.arxiv_2210_08133
