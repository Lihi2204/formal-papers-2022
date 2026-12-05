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
import Papers.arxiv_2210_08133.StetkaerEbanks

/-!
# Linearly Independent Necessity Subcases for the Generalized Cosine Law

This module proves the necessity classification for linearly independent solutions `g, f : S → ℂ`
of the generalized cosine addition law `g (x * σ y) = g x * g y - f x * f y + α * f (x * σ y)`
on a semigroup `S` equipped with an involutive automorphism `σ : S ≃* S`, covering Subcases A, B,
C, and D of Theorem 3.4 in Youssef Aserrar and Elhoucien Elqorachi, *A generalization of the
cosine addition law on semigroups* (`arXiv:2210.08133v1`).

## Main declarations

- `Papers.arxiv_2210_08133.genCosineLaw_of_linearIndependent`: complete necessity
  classification of linearly independent solutions `g, f : S → ℂ` of
  `Papers.arxiv_2210_08133.IsGenCosineLaw σ α g f`.

## Source correspondence

- **Section 3, Proof of Theorem 3.4 (Second Case: Subcases A–D)** (,
  lines 286–483): `Papers.arxiv_2210_08133.genCosineLaw_of_linearIndependent`.

## Formalization Notes

In Subcase B.2(i) (lines 323–327), substituting `α = 0` and `√(1 + q^2 + α^2) = 0` into
`g = (χ₁ + χ₂) / 2 ± √(1 + q^2 + α^2) (χ₁ - χ₂) / 2` yields `g = (χ₁ + χ₂) / 2` rather than
`g = ±(χ₂ - χ₁) / 2`, realizing Family (8) at `α = 0`.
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

section ParityAndSineHelpers

private lemma ne_zero_of_linearIndependent_pair {S : Type*} {u v : S → ℂ}
    (hlin : LinearIndependent ℂ ![u, v]) : u ≠ 0 ∧ v ≠ 0 := by
  rw [linearIndependent_pair_iff] at hlin
  exact ⟨fun hu ↦ one_ne_zero (hlin 1 0 (by simp [hu])).1,
    fun hv ↦ one_ne_zero (hlin 0 1 (by simp [hv])).2⟩

private lemma linearIndependent_pair_smul {S : Type*} {x y : S → ℂ}
    (hlin : LinearIndependent ℂ ![x, y]) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    LinearIndependent ℂ ![a • x, b • y] := by
  rw [linearIndependent_pair_iff] at hlin ⊢
  intro s t hcomb
  rw [smul_smul, smul_smul] at hcomb
  obtain ⟨h1, h2⟩ := hlin (s * a) (t * b) hcomb
  exact ⟨(mul_eq_zero.1 h1).resolve_right ha, (mul_eq_zero.1 h2).resolve_right hb⟩

private lemma sub_smul_ne_zero_of_linearIndependent {S : Type*} {g f : S → ℂ}
    (hlin : LinearIndependent ℂ ![g, f]) (c : ℂ) : f - c • g ≠ 0 := by
  intro h0
  have hcomb : (-c) • g + (1 : ℂ) • f = 0 := by
    ext x
    have hx := congrFun h0 x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
    linear_combination hx
  exact one_ne_zero (linearIndependent_pair_iff.1 hlin (-c) 1 hcomb).2

private lemma smul_ne_zero_of_ne_zero {S : Type*} {c : ℂ} {f : S → ℂ}
    (hc : c ≠ 0) (hf : f ≠ 0) : c • f ≠ 0 := by
  intro h0
  apply hf; ext x
  have hx := congrFun h0 x
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
  exact (mul_eq_zero.1 hx).resolve_left hc

private lemma linearIndependent_of_isInvEven_of_isInvOdd {S : Type*} [Semigroup S]
    {σ : S ≃* S} {u v : S → ℂ} (hu : IsInvEven σ u) (hv : IsInvOdd σ v)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) : LinearIndependent ℂ ![u, v] := by
  rw [linearIndependent_pair_iff]
  intro a b hab
  have hau0 : a • u = 0 := by
    refine eq_zero_of_isInvEven_of_isInvOdd (hu.smul a) ?_
    rw [eq_neg_of_add_eq_zero_left hab]
    exact (hv.smul b).neg
  have hbv0 : b • v = 0 := by rwa [hau0, zero_add] at hab
  exact ⟨by by_contra ha; exact smul_ne_zero_of_ne_zero ha hu0 hau0,
    by by_contra hb; exact smul_ne_zero_of_ne_zero hb hv0 hbv0⟩

private lemma not_isSpecialSineLaw_of_combo_invDual {S : Type*} [Semigroup S]
    {σ : S ≃* S} {χ h : S → ℂ} {c₁ c₂ : ℂ}
    (hχ : IsMultiplicative χ) (hχ0 : χ ≠ 0) (hne : χ ≠ invDual σ χ) (hc₂ : c₂ ≠ 0)
    (hh_eq : h = c₁ • χ + c₂ • invDual σ χ) (hh : IsSpecialSineLaw χ h) : False := by
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hne
  have hχ' : IsMultiplicative (invDual σ χ) := hχ.invDual σ
  have hχ'0 : invDual σ χ ≠ 0 := (invDual_ne_zero_iff σ).2 hχ0
  have hlin := linearIndependent_pair_of_isMultiplicative_ne_zero hχ hχ0 hχ' hχ'0 hne
  have hcomb :
      (-(c₁ * χ y₀ + c₂ * invDual σ χ y₀)) • χ +
        (c₂ * (invDual σ χ y₀ - χ y₀)) • invDual σ χ = 0 := by
    ext x
    have hxy := isSpecialSineLaw_iff.1 hh x y₀
    rw [hh_eq] at hxy
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      isMultiplicative_iff.1 hχ x y₀, isMultiplicative_iff.1 hχ' x y₀] at hxy ⊢
    linear_combination hxy
  exact mul_ne_zero hc₂ (sub_ne_zero.2 hy₀.symm)
    (linearIndependent_pair_iff.1 hlin _ _ hcomb).2

private lemma not_sine_branch_opposite_parity {S : Type*} [Semigroup S]
    {σ : S ≃* S} {β ε s : ℂ} {U V χ h : S → ℂ}
    (hlin : LinearIndependent ℂ ![U, V])
    (hU : invDual σ U = s • U) (hV : invDual σ V = (-s) • V)
    (hχ : IsMultiplicative χ) (hχ0 : χ ≠ 0) (hh : IsSpecialSineLaw χ h)
    (hε : ε = 1 ∨ ε = -1) (hs : s = 1 ∨ s = -1)
    (hV_eq : V = β • χ + h) (hU_eq : U = χ + ε • h) : False := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> ring
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> ring
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  let μ : ℂ := 1 - ε * β
  have hdiff : U - ε • V = μ • χ := by
    ext x; have hUx := congrFun hU_eq x; have hVx := congrFun hV_eq x
    simp only [μ, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hUx hVx ⊢
    linear_combination hUx - ε * hVx
  have hμ0 : μ ≠ 0 := by
    intro h0
    have hcomb : (1 : ℂ) • U + (-ε) • V = 0 := by
      ext x; have hx := congrFun hdiff x
      simp only [h0, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hx ⊢
      linear_combination hx
    exact one_ne_zero (linearIndependent_pair_iff.1 hlin 1 (-ε) hcomb).1
  have hdual : s • U + (s * ε) • V = μ • invDual σ χ := by
    have hd := congrArg (invDual σ) hdiff
    rw [invDual_sub, invDual_smul, invDual_smul, hU, hV] at hd
    ext x; have hx := congrFun hd x
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
    linear_combination hx
  obtain ⟨hU0, hV0⟩ := ne_zero_of_linearIndependent_pair hlin
  have hne : χ ≠ invDual σ χ := by
    intro heq
    rw [← heq] at hdual
    rcases hs with rfl | rfl
    · apply hV0; ext x
      have h1 := congrFun hdiff x; have h2 := congrFun hdual x
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
      have h2ε : (2 * ε) * V x = 0 := by linear_combination h2 - h1
      exact (mul_eq_zero.1 h2ε).resolve_left (mul_ne_zero (by norm_num) hε0)
    · apply hU0; ext x
      have h1 := congrFun hdiff x; have h2 := congrFun hdual x
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
      have h2U : (2 : ℂ) * U x = 0 := by linear_combination h1 - h2
      exact (mul_eq_zero.1 h2U).resolve_left (by norm_num)
  have hh_combo : h = (ε * (μ / 2 - 1)) • χ + (s * ε * μ / 2) • invDual σ χ := by
    ext x; have hUx := congrFun hU_eq x; have h1 := congrFun hdiff x; have h2 := congrFun hdual x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hUx h1 h2 ⊢
    linear_combination -ε * hUx + (ε / 2) * h1 + (s * ε / 2) * h2 - h x * hε2 -
      (ε / 2) * (U x + ε * V x) * hs2
  have hc2 : s * ε * μ / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hs0 hε0) hμ0) (by norm_num)
  exact not_isSpecialSineLaw_of_combo_invDual hχ hχ0 hne hc2 hh_combo hh

private lemma even_odd_refl_genCosineLaw {S : Type*} [Semigroup S]
    (σ : S ≃* S) (hσ : Function.Involutive σ) {β : ℂ} {U V : S → ℂ}
    (hsol : IsGenCosineLaw (MulEquiv.refl S) β U V)
    (hlin : LinearIndependent ℂ ![U, V])
    (hU : IsInvEven σ U) (hV : IsInvOdd σ V) :
    β = 0 ∧ ∃ χ : S → ℂ, IsMultiplicative χ ∧ χ ≠ invDual σ χ ∧
      U = (χ + invDual σ χ) / 2 ∧ V = Complex.I • ((χ - invDual σ χ) / 2) := by
  rcases stetkaer_linearIndependent_classification hsol hlin with
    ⟨q, c, χ₁, χ₂, hχ₁, hχ₂, hχ₁0, hχ₂0, hne, hqβ, hqmβ, hc2, hV_eq, hU_eq⟩ |
    ⟨hβ0, χ₁, _, hχ₁, _, hχ₁0, _, _, hV_eq, _⟩ |
    ⟨χ, h, hχ, hχ0, _, hh, hV_eq, hU_cases⟩
  · have hV_comb : V = ((β + q) / 2) • χ₁ + ((β - q) / 2) • χ₂ := by
      rw [hV_eq]; ext x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.div_apply, Pi.ofNat_apply,
        smul_eq_mul]; ring
    have hU_comb : U = ((1 + c) / 2) • χ₁ + ((1 - c) / 2) • χ₂ := by
      rw [hU_eq]; ext x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.div_apply, Pi.ofNat_apply,
        smul_eq_mul]; ring
    have ha1 : (β + q) / 2 ≠ 0 :=
      div_ne_zero (fun h0 ↦ hqmβ (by linear_combination h0)) (by norm_num)
    have ha2 : (β - q) / 2 ≠ 0 :=
      div_ne_zero (fun h0 ↦ hqβ (by linear_combination -h0)) (by norm_num)
    obtain ⟨h12, ha_sum, hb_eq⟩ := invDual_eq_and_add_eq_zero_of_isInvOdd_of_isInvEven
      σ hσ hV_comb hU_comb hχ₁ hχ₂ hχ₁0 hχ₂0 hne ha1 ha2 hV hU
    have hβ : β = 0 := by linear_combination ha_sum
    have hc : c = 0 := by linear_combination hb_eq
    have hq2 : q ^ 2 = Complex.I ^ 2 := by
      rw [Complex.I_sq]; rw [hc, hβ] at hc2; linear_combination -hc2
    have h21 : invDual σ χ₁ = χ₂ := by rw [h12, invDual_invDual hσ χ₂]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hq2 with rfl | rfl
    · refine ⟨hβ, χ₁, hχ₁, by rwa [h21], ?_, ?_⟩
      · rw [hU_eq, hc, h21]; ext x
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.div_apply, Pi.ofNat_apply,
          smul_eq_mul]; ring
      · rw [hV_eq, hβ, h21]; ext x
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.div_apply, Pi.ofNat_apply,
          smul_eq_mul]; ring
    · refine ⟨hβ, χ₂, hχ₂, fun heq ↦ hne (h12.trans heq.symm), ?_, ?_⟩
      · rw [hU_eq, hc, ← h12]; ext x
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.div_apply, Pi.ofNat_apply,
          smul_eq_mul]; ring
      · rw [hV_eq, hβ, ← h12]; ext x
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.div_apply, Pi.ofNat_apply,
          smul_eq_mul]; ring
  · exfalso
    have h1 : χ₁ = β⁻¹ • V := by rw [hV_eq, smul_smul, inv_mul_cancel₀ hβ0, one_smul]
    exact hχ₁0 (hχ₁.eq_zero_of_isInvOdd (h1 ▸ hV.smul β⁻¹))
  · exfalso
    have hU' : invDual σ U = (1 : ℂ) • U := by rw [hU.invDual_eq, one_smul]
    have hV' : invDual σ V = (-1 : ℂ) • V := by rw [hV.invDual_eq]; ext x; simp
    rcases hU_cases with hplus | hminus
    · exact not_sine_branch_opposite_parity hlin hU' hV' hχ hχ0 hh (Or.inl rfl) (Or.inl rfl)
        hV_eq (by rw [hplus, one_smul])
    · exact not_sine_branch_opposite_parity hlin hU' hV' hχ hχ0 hh (Or.inr rfl) (Or.inl rfl)
        hV_eq (by rw [hminus]; ext x; simp [sub_eq_add_neg])

private lemma false_of_odd_even_refl_genCosineLaw {S : Type*} [Semigroup S]
    (σ : S ≃* S) (hσ : Function.Involutive σ) {β : ℂ} {U V : S → ℂ}
    (hsol : IsGenCosineLaw (MulEquiv.refl S) β U V)
    (hlin : LinearIndependent ℂ ![U, V])
    (hU : IsInvOdd σ U) (hV : IsInvEven σ V) : False := by
  obtain ⟨hU0, _⟩ := ne_zero_of_linearIndependent_pair hlin
  rcases stetkaer_linearIndependent_classification hsol hlin with
    ⟨q, c, χ₁, χ₂, hχ₁, hχ₂, hχ₁0, hχ₂0, hne, hqβ, hqmβ, _, hV_eq, hU_eq⟩ |
    ⟨_, _, χ₂, _, hχ₂, _, hχ₂0, _, _, hU_eq⟩ |
    ⟨χ, h, hχ, hχ0, _, hh, hV_eq, hU_cases⟩
  · have hV_comb : V = ((β + q) / 2) • χ₁ + ((β - q) / 2) • χ₂ := by
      rw [hV_eq]; ext x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.div_apply, Pi.ofNat_apply,
        smul_eq_mul]; ring
    have hU_comb : U = ((1 + c) / 2) • χ₁ + ((1 - c) / 2) • χ₂ := by
      rw [hU_eq]; ext x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.div_apply, Pi.ofNat_apply,
        smul_eq_mul]; ring
    have ha1 : (β + q) / 2 ≠ 0 :=
      div_ne_zero (fun h0 ↦ hqmβ (by linear_combination h0)) (by norm_num)
    have ha2 : (β - q) / 2 ≠ 0 :=
      div_ne_zero (fun h0 ↦ hqβ (by linear_combination -h0)) (by norm_num)
    obtain ⟨_, _, hb_sum⟩ := invDual_eq_and_eq_of_isInvEven_of_isInvOdd
      σ hσ hV_comb hU_comb hχ₁ hχ₂ hχ₁0 hχ₂0 hne hU0 ha1 ha2 hV hU
    exact one_ne_zero (by linear_combination hb_sum : (1 : ℂ) = 0)
  · rw [hU_eq] at hU
    exact hχ₂0 (hχ₂.eq_zero_of_isInvOdd hU)
  · have hU' : invDual σ U = (-1 : ℂ) • U := by rw [hU.invDual_eq]; ext x; simp
    have hV' : invDual σ V = (-(-1 : ℂ)) • V := by rw [hV.invDual_eq, neg_neg, one_smul]
    rcases hU_cases with hplus | hminus
    · exact not_sine_branch_opposite_parity hlin hU' hV' hχ hχ0 hh (Or.inl rfl) (Or.inr rfl)
        hV_eq (by rw [hplus, one_smul])
    · exact not_sine_branch_opposite_parity hlin hU' hV' hχ hχ0 hh (Or.inr rfl) (Or.inr rfl)
        hV_eq (by rw [hminus]; ext x; simp [sub_eq_add_neg])

private lemma false_of_odd_odd_refl_genCosineLaw {S : Type*} [Semigroup S]
    (σ : S ≃* S) {β : ℂ} {U V : S → ℂ}
    (hsol : IsGenCosineLaw (MulEquiv.refl S) β U V)
    (hlin : LinearIndependent ℂ ![U, V])
    (hU : IsInvOdd σ U) (hV : IsInvOdd σ V) : False := by
  rcases stetkaer_linearIndependent_classification hsol hlin with
    ⟨q, c, χ₁, χ₂, hχ₁, _, hχ₁0, _, _, _, _, _, hV_eq, hU_eq⟩ |
    ⟨_, _, χ₂, _, hχ₂, _, hχ₂0, _, _, hU_eq⟩ |
    ⟨χ, h, hχ, hχ0, _, _, hV_eq, hU_cases⟩
  · let κ : ℂ := (q - β * c) / 2
    have hdiff_eq : V - β • U = κ • (χ₁ - χ₂) := by
      rw [hV_eq, hU_eq]; ext x
      simp only [κ, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.div_apply, Pi.ofNat_apply,
        smul_eq_mul]; ring
    have hκ0 : κ ≠ 0 := fun h0 ↦ sub_smul_ne_zero_of_linearIndependent hlin β
      (by rw [hdiff_eq, h0, zero_smul])
    have hsub_odd : IsInvOdd σ (χ₁ - χ₂) := by
      have heq : χ₁ - χ₂ = κ⁻¹ • (V - β • U) := by
        rw [hdiff_eq, smul_smul, inv_mul_cancel₀ hκ0, one_smul]
      exact heq ▸ (hV.sub (hU.smul β)).smul κ⁻¹
    have hsum_odd : IsInvOdd σ (χ₁ + χ₂) := by
      have heq : χ₁ + χ₂ = (2 : ℂ) • U - c • (χ₁ - χ₂) := by
        rw [hU_eq]; ext x
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.div_apply, Pi.ofNat_apply,
          smul_eq_mul]; ring
      exact heq ▸ (hU.smul 2).sub (hsub_odd.smul c)
    have hχ₁_odd : IsInvOdd σ χ₁ := by
      have heq : χ₁ = (2 : ℂ)⁻¹ • ((χ₁ + χ₂) + (χ₁ - χ₂)) := by
        ext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      exact heq ▸ (hsum_odd.add hsub_odd).smul (2 : ℂ)⁻¹
    exact hχ₁0 (hχ₁.eq_zero_of_isInvOdd hχ₁_odd)
  · rw [hU_eq] at hU
    exact hχ₂0 (hχ₂.eq_zero_of_isInvOdd hU)
  · have hnot : ∀ ε : ℂ, U = χ + ε • h → False := by
      intro ε hU_eq'
      let μ : ℂ := 1 - β * ε
      have hdiff_eq : V - β • U = μ • h := by
        rw [hV_eq, hU_eq']; ext x
        simp only [μ, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hμ0 : μ ≠ 0 := fun h0 ↦ sub_smul_ne_zero_of_linearIndependent hlin β
        (by rw [hdiff_eq, h0, zero_smul])
      have hh_odd : IsInvOdd σ h := by
        have heq : h = μ⁻¹ • (V - β • U) := by
          rw [hdiff_eq, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
        exact heq ▸ (hV.sub (hU.smul β)).smul μ⁻¹
      have hχ_odd : IsInvOdd σ χ := by
        have heq : χ = U - ε • h := by
          rw [hU_eq']; ext x
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        exact heq ▸ hU.sub (hh_odd.smul ε)
      exact hχ0 (hχ.eq_zero_of_isInvOdd hχ_odd)
    rcases hU_cases with hplus | hminus
    · exact hnot 1 (by rw [hplus, one_smul])
    · exact hnot (-1) (by rw [hminus]; ext x; simp [sub_eq_add_neg])

end ParityAndSineHelpers

section NecessitySubcases

private lemma zero_on_sqSet_of_parts_zero {S : Type*} [Semigroup S]
    {σ : S ≃* S} {k : S → ℂ}
    (he : ∀ y z : S, evenPart σ k (y * z) = 0)
    (ho : ∀ y z : S, oddPart σ k (y * z) = 0) :
    ∀ z ∈ sqSet (Set.univ : Set S), k z = 0 := by
  intro z hz
  obtain ⟨x, y, rfl⟩ := mem_sqSet_univ_iff.1 hz
  have h := congrFun (evenPart_add_oddPart σ k) (x * y)
  simp only [Pi.add_apply, he x y, ho x y, add_zero] at h
  exact h.symm

private lemma false_of_right_zero_on_sqSet {S : Type*} [Semigroup S]
    (σ : S ≃* S) (hσ : Function.Involutive σ) {α : ℂ} {g f : S → ℂ}
    (hsol : IsGenCosineLaw σ α g f) (hlin : LinearIndependent ℂ ![g, f])
    (hfsq : ∀ z ∈ sqSet (Set.univ : Set S), f z = 0) : False := by
  have hf0 : f ≠ 0 := (ne_zero_of_linearIndependent_pair hlin).2
  have hgeq : ∀ x y : S, g (x * σ y) = (1 : ℂ) * g x * g y - (1 : ℂ) * f x * f y := by
    intro x y
    have hxy := isGenCosineLaw_iff.1 hsol x y
    rw [hfsq (x * σ y) (mul_mem_sqSet_univ x (σ y))] at hxy
    linear_combination hxy
  exact not_linearIndependent_of_mul_inv_sub_zero_on_sqSet σ hσ hgeq hf0 hfsq one_ne_zero hlin

private lemma false_of_mul_eq_mul_of_linearIndependent {S : Type*}
    {g f : S → ℂ} (hlin : LinearIndependent ℂ ![g, f])
    (heq : ∀ x y : S, g x * g y - f x * f y = 0) : False := by
  have hf0 : f ≠ 0 := (ne_zero_of_linearIndependent_pair hlin).2
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hf0
  have hcomb : (g y₀) • g + (-f y₀) • f = 0 := by
    ext x; have hx := heq x y₀
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination hx
  exact (neg_ne_zero.2 hy₀) (linearIndependent_pair_iff.1 hlin (g y₀) (-f y₀) hcomb).2

private lemma false_of_left_zero_on_sqSet {S : Type*} [Semigroup S]
    (σ : S ≃* S) (hσ : Function.Involutive σ) {α : ℂ} {g f : S → ℂ}
    (hsol : IsGenCosineLaw σ α g f) (hlin : LinearIndependent ℂ ![g, f])
    (hgsq : ∀ z ∈ sqSet (Set.univ : Set S), g z = 0) : False := by
  have hg0 : g ≠ 0 := (ne_zero_of_linearIndependent_pair hlin).1
  have hα0 : α ≠ 0 := by
    intro rfl
    refine false_of_mul_eq_mul_of_linearIndependent hlin fun x y ↦ ?_
    have hxy := isGenCosineLaw_iff.1 hsol x y
    rw [hgsq (x * σ y) (mul_mem_sqSet_univ x (σ y))] at hxy
    linear_combination -hxy
  have hfeq : ∀ x y : S, f (x * σ y) = α⁻¹ * f x * f y - α⁻¹ * g x * g y := by
    intro x y
    have hxy := isGenCosineLaw_iff.1 hsol x y
    rw [hgsq (x * σ y) (mul_mem_sqSet_univ x (σ y))] at hxy
    have hαf : α * f (x * σ y) = f x * f y - g x * g y := by linear_combination -hxy
    calc
      f (x * σ y) = α⁻¹ * (α * f (x * σ y)) := by field_simp [hα0]
      _ = α⁻¹ * (f x * f y - g x * g y) := by rw [hαf]
      _ = α⁻¹ * f x * f y - α⁻¹ * g x * g y := by ring
  exact not_linearIndependent_symm_of_mul_inv_sub_zero_on_sqSet σ hσ hfeq hg0 hgsq
    (inv_ne_zero hα0) hlin

private lemma scaled_cosineAddLaw_of_sqSet_smul {S : Type*} [Semigroup S]
    {σ : S ≃* S} {α c : ℂ} {g f : S → ℂ}
    (hsol : IsGenCosineLaw σ α g f) (hlin : LinearIndependent ℂ ![g, f])
    (hprop : ∀ x y : S, f (x * y) = c * g (x * y)) :
    ∃ β : ℂ, β ≠ 0 ∧ IsCosineAddLaw σ (β • g) (β • f) ∧
      LinearIndependent ℂ ![β • g, β • f] := by
  let γ : ℂ := 1 - α * c
  have hscaled : ∀ x y : S, γ * g (x * σ y) = g x * g y - f x * f y := by
    intro x y
    have hxy := isGenCosineLaw_iff.1 hsol x y
    rw [hprop x (σ y)] at hxy
    dsimp only [γ]; linear_combination hxy
  have hγ0 : γ ≠ 0 := by
    intro h0
    refine false_of_mul_eq_mul_of_linearIndependent hlin fun x y ↦ ?_
    have hxy := hscaled x y
    rw [h0, zero_mul] at hxy
    exact hxy.symm
  refine ⟨γ⁻¹, inv_ne_zero hγ0, ?_,
    linearIndependent_pair_smul hlin (inv_ne_zero hγ0) (inv_ne_zero hγ0)⟩
  rw [isCosineAddLaw_iff]
  intro x y
  have hxy := hscaled x y
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hγ0]
  linear_combination hxy

private lemma families_of_subcase_A {S : Type*} [Semigroup S]
    (σ : S ≃* S) (hσ : Function.Involutive σ) {α : ℂ} {g f : S → ℂ}
    (hsol : IsGenCosineLaw σ α g f) (hlin : LinearIndependent ℂ ![g, f])
    (hgo : oddPart σ g = 0) (hfo : oddPart σ f = 0) :
    GenCosineLawFamilies σ α g f := by
  have hge : IsInvEven σ g := oddPart_eq_zero_iff_isInvEven.1 hgo
  have hfe : IsInvEven σ f := oddPart_eq_zero_iff_isInvEven.1 hfo
  have hrefl : IsGenCosineLaw (MulEquiv.refl S) α g f := by
    rw [isGenCosineLaw_iff]
    intro x y
    have h := isGenCosineLaw_iff.1 hsol x (σ y)
    rwa [hσ y, isInvEven_iff.1 hge y, isInvEven_iff.1 hfe y] at h
  rcases stetkaer_linearIndependent_classification hrefl hlin with
    ⟨q, c, χ₁, χ₂, hχ₁, hχ₂, hχ₁0, hχ₂0, hne, hqα, hqmα, hc2, hf_eq, hg_eq⟩ |
    ⟨hα0, χ₁, χ₂, hχ₁, hχ₂, hχ₁0, hχ₂0, hne, hf_eq, hg_eq⟩ |
    ⟨χ, h, hχ, hχ0, _, hh, hf_eq, hg_cases⟩
  · let κ : ℂ := (q - α * c) / 2
    have hdiff_eq : f - α • g = κ • (χ₁ - χ₂) := by
      rw [hf_eq, hg_eq]; ext x
      simp only [κ, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.div_apply, Pi.ofNat_apply,
        smul_eq_mul]; ring
    have hκ0 : κ ≠ 0 := fun h0 ↦ sub_smul_ne_zero_of_linearIndependent hlin α
      (by rw [hdiff_eq, h0, zero_smul])
    have hsub_even : IsInvEven σ (χ₁ - χ₂) := by
      have heq : χ₁ - χ₂ = κ⁻¹ • (f - α • g) := by
        rw [hdiff_eq, smul_smul, inv_mul_cancel₀ hκ0, one_smul]
      exact heq ▸ (hfe.sub (hge.smul α)).smul κ⁻¹
    have hsum_even : IsInvEven σ (χ₁ + χ₂) := by
      have heq : χ₁ + χ₂ = (2 : ℂ) • g - c • (χ₁ - χ₂) := by
        rw [hg_eq]; ext x
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.div_apply, Pi.ofNat_apply,
          smul_eq_mul]; ring
      exact heq ▸ (hge.smul 2).sub (hsub_even.smul c)
    have hχ₁e : IsInvEven σ χ₁ := by
      have heq : χ₁ = (2 : ℂ)⁻¹ • ((χ₁ + χ₂) + (χ₁ - χ₂)) := by
        ext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      exact heq ▸ (hsum_even.add hsub_even).smul (2 : ℂ)⁻¹
    have hχ₂e : IsInvEven σ χ₂ := by
      have heq : χ₂ = (2 : ℂ)⁻¹ • ((χ₁ + χ₂) - (χ₁ - χ₂)) := by
        ext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      exact heq ▸ (hsum_even.sub hsub_even).smul (2 : ℂ)⁻¹
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨q, c, χ₁, χ₂, hχ₁, hχ₂, hχ₁0, hχ₂0, hne, hχ₁e, hχ₂e, hqα, hqmα, hc2, hf_eq, hg_eq⟩))))
  · have hχ₂e : IsInvEven σ χ₂ := by rwa [← hg_eq]
    have hχ₁e : IsInvEven σ χ₁ := by
      have heq : χ₁ = α⁻¹ • f := by rw [hf_eq, smul_smul, inv_mul_cancel₀ hα0, one_smul]
      exact heq ▸ hfe.smul α⁻¹
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hα0, χ₁, χ₂, hχ₁, hχ₂, hχ₁0, hχ₂0, hne, hχ₁e, hχ₂e, hf_eq, hg_eq⟩)))))
  · have heven_pair : ∀ ε : ℂ, g = χ + ε • h → IsInvEven σ χ ∧ IsInvEven σ h := by
      intro ε hg_eq'
      let μ : ℂ := 1 - α * ε
      have hdiff_eq : f - α • g = μ • h := by
        rw [hf_eq, hg_eq']; ext x
        simp only [μ, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hμ0 : μ ≠ 0 := fun h0 ↦ sub_smul_ne_zero_of_linearIndependent hlin α
        (by rw [hdiff_eq, h0, zero_smul])
      have hhe : IsInvEven σ h := by
        have heq : h = μ⁻¹ • (f - α • g) := by
          rw [hdiff_eq, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
        exact heq ▸ (hfe.sub (hge.smul α)).smul μ⁻¹
      have hχe : IsInvEven σ χ := by
        have heq : χ = g - ε • h := by
          rw [hg_eq']; ext x
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        exact heq ▸ hge.sub (hhe.smul ε)
      exact ⟨hχe, hhe⟩
    obtain ⟨hχe, hhe⟩ : IsInvEven σ χ ∧ IsInvEven σ h := by
      rcases hg_cases with hplus | hminus
      · exact heven_pair 1 (by rw [hplus, one_smul])
      · exact heven_pair (-1) (by rw [hminus]; ext x; simp [sub_eq_add_neg])
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨χ, h, hχ, hχ0, hχe, hhe, hh, hf_eq, hg_cases⟩))))))

private lemma families_of_subcase_B {S : Type*} [Semigroup S]
    (σ : S ≃* S) (hσ : Function.Involutive σ) {α : ℂ} {g f : S → ℂ}
    (hsol : IsGenCosineLaw σ α g f) (hlin : LinearIndependent ℂ ![g, f])
    (hgo : oddPart σ g = 0) (hfo : oddPart σ f ≠ 0) :
    GenCosineLawFamilies σ α g f := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hfo
  have hfe_sq : ∀ y z : S, evenPart σ f (y * z) = 0 := by
    intro y z
    have h := hsol.evenPart_mul_mul_oddPart hσ x₀ y z
    rw [hgo, Pi.zero_apply, mul_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_right hx₀
  by_cases hfo_sq : ∀ y z : S, oddPart σ f (y * z) = 0
  · exact False.elim (false_of_right_zero_on_sqSet σ hσ hsol hlin
      (zero_on_sqSet_of_parts_zero hfe_sq hfo_sq))
  · push Not at hfo_sq
    obtain ⟨y₀, z₀, hyz₀⟩ := hfo_sq
    have hfe0 : evenPart σ f = 0 := by
      ext x
      have h := hsol.evenPart_mul_oddPart_mul hσ x y₀ z₀
      rw [hgo, Pi.zero_apply, mul_zero] at h
      exact (mul_eq_zero.1 h.symm).resolve_right hyz₀
    have hge : IsInvEven σ g := oddPart_eq_zero_iff_isInvEven.1 hgo
    have hf_odd : IsInvOdd σ f := evenPart_eq_zero_iff_isInvOdd.1 hfe0
    have hrefl : IsGenCosineLaw (MulEquiv.refl S) (-Complex.I * α) g (Complex.I • f) := by
      rw [isGenCosineLaw_iff]
      intro x y
      have h := isGenCosineLaw_iff.1 hsol x (σ y)
      rw [hσ y, isInvEven_iff.1 hge y, isInvOdd_iff.1 hf_odd y] at h
      simp only [MulEquiv.refl_apply, Pi.smul_apply, smul_eq_mul]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination h + (f x * f y + α * f (x * y)) * hI2
    have hlin' : LinearIndependent ℂ ![g, Complex.I • f] := by
      simpa using linearIndependent_pair_smul hlin one_ne_zero Complex.I_ne_zero
    obtain ⟨hβα, χ, hχ, hne, hg_eq, hIf_eq⟩ :=
      even_odd_refl_genCosineLaw σ hσ hrefl hlin' hge (hf_odd.smul Complex.I)
    have hα0 : α = 0 :=
      (mul_eq_zero.1 hβα).resolve_left (neg_ne_zero.2 Complex.I_ne_zero)
    subst hα0
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨by norm_num, by norm_num, χ, hχ, hne, ?_, ?_⟩))))))
    · ext x
      have hx := congrFun hIf_eq x
      simp only [Pi.smul_apply, Pi.div_apply, Pi.sub_apply, Pi.ofNat_apply, smul_eq_mul] at hx ⊢
      have hsub : Complex.I * (f x - (χ x - invDual σ χ x) / 2) = 0 := by linear_combination hx
      linear_combination (mul_eq_zero.1 hsub).resolve_left Complex.I_ne_zero
    · rw [hg_eq]; ext x
      simp only [Pi.add_apply, Pi.div_apply, Pi.smul_apply, Pi.ofNat_apply, smul_eq_mul]; ring

private lemma false_of_subcase_C {S : Type*} [Semigroup S]
    (σ : S ≃* S) (hσ : Function.Involutive σ) {α : ℂ} {g f : S → ℂ}
    (hsol : IsGenCosineLaw σ α g f) (hlin : LinearIndependent ℂ ![g, f])
    (hgo : oddPart σ g ≠ 0) (hfo : oddPart σ f = 0) : False := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hgo
  have hge_sq : ∀ y z : S, evenPart σ g (y * z) = 0 := by
    intro y z
    have h := hsol.evenPart_mul_mul_oddPart hσ x₀ y z
    rw [hfo, Pi.zero_apply, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_right hx₀
  by_cases hgo_sq : ∀ y z : S, oddPart σ g (y * z) = 0
  · exact false_of_left_zero_on_sqSet σ hσ hsol hlin
      (zero_on_sqSet_of_parts_zero hge_sq hgo_sq)
  · push Not at hgo_sq
    obtain ⟨y₀, z₀, hyz₀⟩ := hgo_sq
    have hge0 : evenPart σ g = 0 := by
      ext x
      have h := hsol.evenPart_mul_oddPart_mul hσ x y₀ z₀
      rw [hfo, Pi.zero_apply, mul_zero] at h
      exact (mul_eq_zero.1 h).resolve_right hyz₀
    have hg_odd : IsInvOdd σ g := evenPart_eq_zero_iff_isInvOdd.1 hge0
    have hfe : IsInvEven σ f := oddPart_eq_zero_iff_isInvEven.1 hfo
    have hrefl : IsGenCosineLaw (MulEquiv.refl S) (Complex.I * α) (-g) (Complex.I • f) := by
      rw [isGenCosineLaw_iff]
      intro x y
      have h := isGenCosineLaw_iff.1 hsol x (σ y)
      rw [hσ y, isInvOdd_iff.1 hg_odd y, isInvEven_iff.1 hfe y] at h
      simp only [MulEquiv.refl_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -h + (f x * f y - α * f (x * y)) * hI2
    have hlin' : LinearIndependent ℂ ![-g, Complex.I • f] := by
      simpa using linearIndependent_pair_smul hlin (neg_ne_zero.2 one_ne_zero) Complex.I_ne_zero
    exact false_of_odd_even_refl_genCosineLaw σ hσ hrefl hlin' hg_odd.neg (hfe.smul Complex.I)

private lemma false_of_subcase_D1 {S : Type*} [Semigroup S]
    (σ : S ≃* S) (hσ : Function.Involutive σ) {α : ℂ} {g f : S → ℂ}
    (hsol : IsGenCosineLaw σ α g f) (hlin : LinearIndependent ℂ ![g, f])
    (hgo : oddPart σ g ≠ 0) (hfo : oddPart σ f ≠ 0)
    (hgo_sq : ∀ y z : S, oddPart σ g (y * z) = 0)
    (hfo_sq : ∀ y z : S, oddPart σ f (y * z) = 0) : False := by
  obtain ⟨x₁, hx₁⟩ := Function.ne_iff.1 hfo
  have hx₁0 : oddPart σ f x₁ ≠ 0 := by simpa using hx₁
  let c : ℂ := oddPart σ g x₁ / oddPart σ f x₁
  have hprop_g : ∀ x y : S, f (x * y) = c * g (x * y) := by
    intro x y
    have h := hsol.evenPart_mul_mul_oddPart hσ x₁ x y
    have hf_xy : f (x * y) = evenPart σ f (x * y) := by
      have h0 := congrFun (evenPart_add_oddPart σ f) (x * y)
      simp only [Pi.add_apply, hfo_sq x y, add_zero] at h0; exact h0.symm
    have hg_xy : g (x * y) = evenPart σ g (x * y) := by
      have h0 := congrFun (evenPart_add_oddPart σ g) (x * y)
      simp only [Pi.add_apply, hgo_sq x y, add_zero] at h0; exact h0.symm
    rw [hf_xy, hg_xy]
    calc
      evenPart σ f (x * y) = (evenPart σ f (x * y) * oddPart σ f x₁) / oddPart σ f x₁ :=
        (mul_div_cancel_right₀ _ hx₁0).symm
      _ = (evenPart σ g (x * y) * oddPart σ g x₁) / oddPart σ f x₁ := by rw [← h]
      _ = c * evenPart σ g (x * y) := by simp only [c]; ring
  obtain ⟨β, hβ0, huw, hlin_uw⟩ := scaled_cosineAddLaw_of_sqSet_smul hsol hlin hprop_g
  have hoddu : oddPart σ (β • g) = β • oddPart σ g := by
    ext x; simp only [oddPart_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hoddw : oddPart σ (β • f) = β • oddPart σ f := by
    ext x; simp only [oddPart_apply, Pi.smul_apply, smul_eq_mul]; ring
  have husq : ∀ z ∈ sqSet (Set.univ : Set S), oddPart σ (β • g) z = 0 := by
    intro z hz; obtain ⟨x, y, rfl⟩ := mem_sqSet_univ_iff.1 hz
    rw [hoddu, Pi.smul_apply, hgo_sq x y, smul_zero]
  have hwsq : ∀ z ∈ sqSet (Set.univ : Set S), oddPart σ (β • f) z = 0 := by
    intro z hz; obtain ⟨x, y, rfl⟩ := mem_sqSet_univ_iff.1 hz
    rw [hoddw, Pi.smul_apply, hfo_sq x y, smul_zero]
  refine not_isCosineAddLaw_of_oddPart_zero_on_sqSet hσ huw hlin_uw
    (hoddu ▸ smul_ne_zero_of_ne_zero hβ0 hgo)
    (hoddw ▸ smul_ne_zero_of_ne_zero hβ0 hfo) husq hwsq ⟨c, ?_⟩
  intro z hz; obtain ⟨x, y, rfl⟩ := mem_sqSet_univ_iff.1 hz
  simp only [Pi.smul_apply, smul_eq_mul, hprop_g x y]; ring

private lemma false_of_subcase_D421 {S : Type*} [Semigroup S]
    (σ : S ≃* S) (hσ : Function.Involutive σ) {α δ : ℂ} {g f : S → ℂ}
    (hsol : IsGenCosineLaw σ α g f) (hlin : LinearIndependent ℂ ![g, f])
    (hδ_eq : evenPart σ g = δ • evenPart σ f) (hfe0 : evenPart σ f ≠ 0)
    (hfe_sq : ∀ y z : S, evenPart σ f (y * z) = 0)
    (hfo_sq : ∃ y₁ z₁ : S, oddPart σ f (y₁ * z₁) ≠ 0) : False := by
  obtain ⟨x₂, hx₂⟩ := Function.ne_iff.1 hfe0
  have hge_sq : ∀ y z : S, evenPart σ g (y * z) = 0 := fun y z ↦ by
    rw [hδ_eq, Pi.smul_apply, hfe_sq y z, smul_zero]
  have hprop_sq : ∀ y z : S, f (y * z) = δ * g (y * z) := by
    intro y z
    have h := hsol.evenPart_mul_oddPart_mul hσ x₂ y z
    have hgx2 : evenPart σ g x₂ = δ * evenPart σ f x₂ := by simpa using congrFun hδ_eq x₂
    rw [hgx2] at h
    have ho_eq : oddPart σ f (y * z) = δ * oddPart σ g (y * z) := by
      have hsub : evenPart σ f x₂ * (oddPart σ f (y * z) - δ * oddPart σ g (y * z)) = 0 := by
        linear_combination -h
      exact sub_eq_zero.1 ((mul_eq_zero.1 hsub).resolve_left hx₂)
    have hf_yz : f (y * z) = oddPart σ f (y * z) := by
      have h0 := congrFun (evenPart_add_oddPart σ f) (y * z)
      simp only [Pi.add_apply, hfe_sq y z, zero_add] at h0; exact h0.symm
    have hg_yz : g (y * z) = oddPart σ g (y * z) := by
      have h0 := congrFun (evenPart_add_oddPart σ g) (y * z)
      simp only [Pi.add_apply, hge_sq y z, zero_add] at h0; exact h0.symm
    rw [hf_yz, hg_yz, ho_eq]
  obtain ⟨β, hβ0, huw, hlin_uw⟩ := scaled_cosineAddLaw_of_sqSet_smul hsol hlin hprop_sq
  have hevenu : evenPart σ (β • g) = β • evenPart σ g := by
    ext x; simp only [evenPart_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hevenw : evenPart σ (β • f) = β • evenPart σ f := by
    ext x; simp only [evenPart_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hoddw : oddPart σ (β • f) = β • oddPart σ f := by
    ext x; simp only [oddPart_apply, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨y₁, z₁, hyz₁⟩ := hfo_sq
  exact not_isCosineAddLaw_of_evenPart_zero_on_sqSet hσ huw hlin_uw
    (hevenw ▸ smul_ne_zero_of_ne_zero hβ0 hfe0)
    ⟨δ, by rw [hevenu, hevenw, hδ_eq, smul_comm]⟩
    (fun y z ↦ by rw [hevenw, Pi.smul_apply, hfe_sq y z, smul_zero])
    (fun y z ↦ by rw [hevenu, Pi.smul_apply, hge_sq y z, smul_zero])
    ⟨y₁, z₁, by rw [hoddw]; exact mul_ne_zero hβ0 hyz₁⟩

private lemma inv_eq_and_refl_uv_of_subcase_D422 {S : Type*} [Semigroup S]
    (σ : S ≃* S) (hσ : Function.Involutive σ) {α δ : ℂ} {g f : S → ℂ}
    (hsol : IsGenCosineLaw σ α g f) (hlin : LinearIndependent ℂ ![g, f])
    (hδ0 : δ ≠ 0) (hδ_eq : evenPart σ g = δ • evenPart σ f)
    (hfo_sq : ∃ y₁ z₁ : S, oddPart σ f (y₁ * z₁) ≠ 0)
    (hfe_sq : ∃ y₂ z₂ : S, evenPart σ f (y₂ * z₂) ≠ 0) :
    g = δ • evenPart σ f + δ⁻¹ • oddPart σ f ∧ δ ≠ 1 ∧ δ ≠ -1 ∧ α = δ⁻¹ ∧
      IsGenCosineLaw (MulEquiv.refl S) 0 (δ • evenPart σ f) (Complex.I • oddPart σ f) := by
  obtain ⟨y₂, z₂, hyz₂⟩ := hfe_sq
  have hgo_eq : oddPart σ g = δ⁻¹ • oddPart σ f := by
    ext x
    have h := hsol.evenPart_mul_mul_oddPart hσ x y₂ z₂
    have hgyz : evenPart σ g (y₂ * z₂) = δ * evenPart σ f (y₂ * z₂) := by
      simpa using congrFun hδ_eq (y₂ * z₂)
    rw [hgyz] at h
    have hsub : evenPart σ f (y₂ * z₂) * (δ * oddPart σ g x - oddPart σ f x) = 0 := by
      linear_combination h
    have hd := sub_eq_zero.1 ((mul_eq_zero.1 hsub).resolve_left hyz₂)
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      oddPart σ g x = δ⁻¹ * (δ * oddPart σ g x) := by field_simp [hδ0]
      _ = δ⁻¹ * oddPart σ f x := by rw [hd]
  have hg_form : g = δ • evenPart σ f + δ⁻¹ • oddPart σ f := by
    rw [← evenPart_add_oddPart σ g, hδ_eq, hgo_eq]
  have hδ1 : δ ≠ 1 := by
    intro rfl
    have hgf : g = f := by rw [hg_form, inv_one, one_smul, one_smul, evenPart_add_oddPart]
    exact sub_smul_ne_zero_of_linearIndependent hlin 1 (by rw [hgf, one_smul, sub_self])
  have hδm1 : δ ≠ -1 := by
    intro rfl
    have hgf : g = -f := by
      rw [hg_form, ← evenPart_add_oddPart σ f]; ext x
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; norm_num; ring
    exact sub_smul_ne_zero_of_linearIndependent hlin (-1)
      (by rw [hgf]; ext x; simp)
  have he_inv : ∀ t : S, evenPart σ f (σ t) = evenPart σ f t :=
    isInvEven_iff.1 (isInvEven_evenPart hσ f)
  have ho_inv : ∀ t : S, oddPart σ f (σ t) = -oddPart σ f t :=
    isInvOdd_iff.1 (isInvOdd_oddPart hσ f)
  have heqA : ∀ x y : S,
      (δ - α) * evenPart σ f (x * y) + (δ⁻¹ - α) * oddPart σ f (x * y) =
        (δ * evenPart σ f x + δ⁻¹ * oddPart σ f x) *
          (δ * evenPart σ f y - δ⁻¹ * oddPart σ f y) -
        (evenPart σ f x + oddPart σ f x) * (evenPart σ f y - oddPart σ f y) := by
    intro x y
    have h := isGenCosineLaw_iff.1 hsol x (σ y)
    rw [hσ y] at h
    have hgx := congrFun hg_form x; have hgsy := congrFun hg_form (σ y)
    have hgz := congrFun hg_form (x * y)
    have hfx := (congrFun (evenPart_add_oddPart σ f) x).symm
    have hfsy := (congrFun (evenPart_add_oddPart σ f) (σ y)).symm
    have hfz := (congrFun (evenPart_add_oddPart σ f) (x * y)).symm
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he_inv y,
      ho_inv y] at hgx hgsy hgz hfx hfsy hfz
    rw [hgz, hgx, hgsy, hfx, hfsy, hfz] at h
    linear_combination h
  have heqB : ∀ x y : S,
      (δ - α) * evenPart σ f (x * y) - (δ⁻¹ - α) * oddPart σ f (x * y) =
        (δ * evenPart σ f x - δ⁻¹ * oddPart σ f x) *
          (δ * evenPart σ f y + δ⁻¹ * oddPart σ f y) -
        (evenPart σ f x - oddPart σ f x) * (evenPart σ f y + oddPart σ f y) := by
    intro x y
    have h := heqA (σ x) (σ y)
    rw [← map_mul, he_inv (x * y), ho_inv (x * y), he_inv x, ho_inv x, he_inv y, ho_inv y] at h
    linear_combination h
  obtain ⟨y₁, z₁, hyz₁⟩ := hfo_sq
  have hα_eq : α = δ⁻¹ := by
    have hdiff : (2 * δ) * (1 - δ * α) * oddPart σ f (y₁ * z₁) = 0 := by
      have hA := heqA y₁ z₁; have hB := heqB y₁ z₁
      field_simp [hδ0] at hA hB
      linear_combination hA - hB
    have h1 := sub_eq_zero.1 ((mul_eq_zero.1
      ((mul_eq_zero.1 hdiff).resolve_right hyz₁)).resolve_left (mul_ne_zero (by norm_num) hδ0))
    calc
      α = δ⁻¹ * (δ * α) := by field_simp [hδ0]
      _ = δ⁻¹ * 1 := by rw [← h1]
      _ = δ⁻¹ := mul_one _
  have hδ2_ne : δ ^ 2 - 1 ≠ 0 := by
    intro h0
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (by linear_combination h0 : δ ^ 2 = 1 ^ 2) with rfl | rfl
    · exact hδ1 rfl
    · exact hδm1 rfl
  refine ⟨hg_form, hδ1, hδm1, hα_eq, ?_⟩
  rw [isGenCosineLaw_iff]
  intro x y
  have hA := heqA x y; have hB := heqB x y
  rw [hα_eq] at hA hB
  field_simp [hδ0] at hA hB
  have hsum : (2 : ℂ) * (δ ^ 2 - 1) *
      (δ * evenPart σ f (x * y) -
        ((δ * evenPart σ f x) * (δ * evenPart σ f y) +
          oddPart σ f x * oddPart σ f y)) = 0 := by
    linear_combination hA + hB
  have hzero := sub_eq_zero.1
    ((mul_eq_zero.1 hsum).resolve_left (mul_ne_zero (by norm_num) hδ2_ne))
  simp only [MulEquiv.refl_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero]
  rw [hzero]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination oddPart σ f x * oddPart σ f y * hI2

private lemma families_of_subcase_D422 {S : Type*} [Semigroup S]
    (σ : S ≃* S) (hσ : Function.Involutive σ) {α δ : ℂ} {g f : S → ℂ}
    (hsol : IsGenCosineLaw σ α g f) (hlin : LinearIndependent ℂ ![g, f])
    (hfo : oddPart σ f ≠ 0) (hδ0 : δ ≠ 0)
    (hδ_eq : evenPart σ g = δ • evenPart σ f) (hfe0 : evenPart σ f ≠ 0)
    (hfo_sq : ∃ y₁ z₁ : S, oddPart σ f (y₁ * z₁) ≠ 0)
    (hfe_sq : ∃ y₂ z₂ : S, evenPart σ f (y₂ * z₂) ≠ 0) :
    GenCosineLawFamilies σ α g f := by
  obtain ⟨hg_form, hδ1, hδm1, hα_eq, hrefl_uv⟩ :=
    inv_eq_and_refl_uv_of_subcase_D422 σ hσ hsol hlin hδ0 hδ_eq hfo_sq hfe_sq
  let u : S → ℂ := δ • evenPart σ f
  let v : S → ℂ := Complex.I • oddPart σ f
  have hu_even : IsInvEven σ u := (isInvEven_evenPart hσ f).smul δ
  have hv_odd : IsInvOdd σ v := (isInvOdd_oddPart hσ f).smul Complex.I
  have hlin_uv : LinearIndependent ℂ ![u, v] :=
    linearIndependent_of_isInvEven_of_isInvOdd hu_even hv_odd
      (smul_ne_zero_of_ne_zero hδ0 hfe0) (smul_ne_zero_of_ne_zero Complex.I_ne_zero hfo)
  obtain ⟨_, χ, hχ, hne, hu_eq, hv_eq⟩ :=
    even_odd_refl_genCosineLaw σ hσ hrefl_uv hlin_uv hu_even hv_odd
  have hfe_formula : ∀ x : S, evenPart σ f x = α * ((χ x + invDual σ χ x) / 2) := by
    intro x
    have hx := congrFun hu_eq x
    simp only [Pi.smul_apply, Pi.div_apply, Pi.add_apply, Pi.ofNat_apply, smul_eq_mul] at hx
    rw [hα_eq]
    calc
      evenPart σ f x = δ⁻¹ * (δ * evenPart σ f x) := by field_simp [hδ0]
      _ = δ⁻¹ * ((χ x + invDual σ χ x) / 2) := by rw [hx]
  have hfo_formula : ∀ x : S, oddPart σ f x = (χ x - invDual σ χ x) / 2 := by
    intro x
    have hx := congrFun hv_eq x
    simp only [Pi.smul_apply, Pi.div_apply, Pi.sub_apply, Pi.ofNat_apply, smul_eq_mul] at hx
    have hsub : Complex.I * (oddPart σ f x - (χ x - invDual σ χ x) / 2) = 0 := by
      linear_combination hx
    exact sub_eq_zero.1 ((mul_eq_zero.1 hsub).resolve_left Complex.I_ne_zero)
  have hα1 : α ≠ 1 := hα_eq ▸ fun h1 ↦ hδ1 (inv_eq_one.1 h1)
  have hαm1 : α ≠ -1 := by
    rw [hα_eq]; intro hm1; apply hδm1
    calc
      δ = (δ⁻¹)⁻¹ := (inv_inv δ).symm
      _ = (-1)⁻¹ := by rw [hm1]
      _ = -1 := by norm_num
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨hα1, hαm1, χ, hχ, hne, ?_, ?_⟩))))))
  · ext x
    have hfx := (congrFun (evenPart_add_oddPart σ f) x).symm
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hfe_formula x, hfo_formula x] at hfx ⊢
    rw [hfx]; ring
  · ext x
    have hgx := congrFun hg_form x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfe_formula x, hfo_formula x] at hgx ⊢
    rw [hgx, hα_eq]; field_simp [hδ0]; ring

private lemma families_of_subcase_D {S : Type*} [Semigroup S]
    (σ : S ≃* S) (hσ : Function.Involutive σ) {α : ℂ} {g f : S → ℂ}
    (hsol : IsGenCosineLaw σ α g f) (hlin : LinearIndependent ℂ ![g, f])
    (hgo : oddPart σ g ≠ 0) (hfo : oddPart σ f ≠ 0) :
    GenCosineLawFamilies σ α g f := by
  by_cases hgo_sq : ∀ y z : S, oddPart σ g (y * z) = 0
  · by_cases hfo_sq : ∀ y z : S, oddPart σ f (y * z) = 0
    · exact False.elim (false_of_subcase_D1 σ hσ hsol hlin hgo hfo hgo_sq hfo_sq)
    · push Not at hfo_sq
      obtain ⟨y₀, z₀, hyz₀⟩ := hfo_sq
      have hfe0 : evenPart σ f = 0 := by
        ext x; have h := hsol.evenPart_mul_oddPart_mul hσ x y₀ z₀
        rw [hgo_sq y₀ z₀, mul_zero] at h
        exact (mul_eq_zero.1 h.symm).resolve_right hyz₀
      obtain ⟨x₁, hx₁⟩ := Function.ne_iff.1 hgo
      have hge_sq : ∀ y z : S, evenPart σ g (y * z) = 0 := by
        intro y z; have h := hsol.evenPart_mul_mul_oddPart hσ x₁ y z
        rw [hfe0, Pi.zero_apply, zero_mul] at h
        exact (mul_eq_zero.1 h).resolve_right hx₁
      exact False.elim (false_of_left_zero_on_sqSet σ hσ hsol hlin
        (zero_on_sqSet_of_parts_zero hge_sq hgo_sq))
  · push Not at hgo_sq
    by_cases hfo_sq : ∀ y z : S, oddPart σ f (y * z) = 0
    · obtain ⟨y₀, z₀, hyz₀⟩ := hgo_sq
      have hge0 : evenPart σ g = 0 := by
        ext x; have h := hsol.evenPart_mul_oddPart_mul hσ x y₀ z₀
        rw [hfo_sq y₀ z₀, mul_zero] at h
        exact (mul_eq_zero.1 h).resolve_right hyz₀
      obtain ⟨x₁, hx₁⟩ := Function.ne_iff.1 hfo
      have hfe_sq : ∀ y z : S, evenPart σ f (y * z) = 0 := by
        intro y z; have h := hsol.evenPart_mul_mul_oddPart hσ x₁ y z
        rw [hge0, Pi.zero_apply, zero_mul] at h
        exact (mul_eq_zero.1 h.symm).resolve_right hx₁
      exact False.elim (false_of_right_zero_on_sqSet σ hσ hsol hlin
        (zero_on_sqSet_of_parts_zero hfe_sq hfo_sq))
    · push Not at hfo_sq
      obtain ⟨y₀, z₀, hyz₀⟩ := hgo_sq
      let δ : ℂ := oddPart σ f (y₀ * z₀) / oddPart σ g (y₀ * z₀)
      have hδ_eq : evenPart σ g = δ • evenPart σ f := by
        ext x; have h := hsol.evenPart_mul_oddPart_mul hσ x y₀ z₀
        simp only [δ, Pi.smul_apply, smul_eq_mul]
        calc
          evenPart σ g x =
              (evenPart σ g x * oddPart σ g (y₀ * z₀)) / oddPart σ g (y₀ * z₀) :=
            (mul_div_cancel_right₀ _ hyz₀).symm
          _ = (evenPart σ f x * oddPart σ f (y₀ * z₀)) / oddPart σ g (y₀ * z₀) := by rw [h]
          _ = (oddPart σ f (y₀ * z₀) / oddPart σ g (y₀ * z₀)) * evenPart σ f x := by ring
      by_cases hfe0 : evenPart σ f = 0
      · have hge0 : evenPart σ g = 0 := by rw [hδ_eq, hfe0, smul_zero]
        have hg_odd : IsInvOdd σ g := evenPart_eq_zero_iff_isInvOdd.1 hge0
        have hf_odd : IsInvOdd σ f := evenPart_eq_zero_iff_isInvOdd.1 hfe0
        have hrefl : IsGenCosineLaw (MulEquiv.refl S) (-α) (-g) f := by
          rw [isGenCosineLaw_iff]; intro x y
          have h := isGenCosineLaw_iff.1 hsol x (σ y)
          rw [hσ y, isInvOdd_iff.1 hg_odd y, isInvOdd_iff.1 hf_odd y] at h
          simp only [MulEquiv.refl_apply, Pi.neg_apply]; linear_combination -h
        have hlin' : LinearIndependent ℂ ![-g, f] := by
          simpa using linearIndependent_pair_smul hlin (neg_ne_zero.2 one_ne_zero) one_ne_zero
        exact False.elim (false_of_odd_odd_refl_genCosineLaw σ hrefl hlin' hg_odd.neg hf_odd)
      · by_cases hfe_sq : ∀ y z : S, evenPart σ f (y * z) = 0
        · exact False.elim (false_of_subcase_D421 σ hσ hsol hlin hδ_eq hfe0 hfe_sq hfo_sq)
        · push Not at hfe_sq
          have hδ0 : δ ≠ 0 := by
            obtain ⟨x₂, hx₂⟩ := Function.ne_iff.1 hfe0
            obtain ⟨y₁, z₁, hyz₁⟩ := hfo_sq
            intro h0
            have h := hsol.evenPart_mul_oddPart_mul hσ x₂ y₁ z₁
            rw [hδ_eq, h0, zero_smul, Pi.zero_apply, zero_mul] at h
            exact mul_ne_zero hx₂ hyz₁ h.symm
          exact families_of_subcase_D422 σ hσ hsol hlin hfo hδ0 hδ_eq hfe0 hfo_sq hfe_sq

/-- Necessity classification for linearly independent solutions `g, f : S → ℂ` of
`IsGenCosineLaw σ α g f` on a semigroup `S` with involutive automorphism `σ : S ≃* S`. -/
theorem genCosineLaw_of_linearIndependent {S : Type*} [Semigroup S]
    (σ : S ≃* S) (hσ : Function.Involutive σ) {α : ℂ} {g f : S → ℂ}
    (hsol : IsGenCosineLaw σ α g f) (hlin : LinearIndependent ℂ ![g, f]) :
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
  by_cases hgo : oddPart σ g = 0
  · by_cases hfo : oddPart σ f = 0
    · exact families_of_subcase_A σ hσ hsol hlin hgo hfo
    · exact families_of_subcase_B σ hσ hsol hlin hgo hfo
  · by_cases hfo : oddPart σ f = 0
    · exact False.elim (false_of_subcase_C σ hσ hsol hlin hgo hfo)
    · exact families_of_subcase_D σ hσ hsol hlin hgo hfo

end NecessitySubcases

end Papers.arxiv_2210_08133
