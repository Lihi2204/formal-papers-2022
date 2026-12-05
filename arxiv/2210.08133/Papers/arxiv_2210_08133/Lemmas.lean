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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Structural and Parity Lemmas for the Generalized Cosine Addition Law

This module formalizes the structural lemmas from Section 3 of Youssef Aserrar and Elhoucien
Elqorachi, *A generalization of the cosine addition law on semigroups* (`arXiv:2210.08133v1`),
together with the cosine-addition parity elimination lemmas used in the proof of the main
classification theorem.

## Main declarations

- **Linear dependence under square-vanishing**:
  - `Papers.arxiv_2210_08133.not_linearIndependent_of_mul_inv_sub_zero_on_sqSet`,
    `Papers.arxiv_2210_08133.not_linearIndependent_symm_of_mul_inv_sub_zero_on_sqSet`.
- **Parity relations for two multiplicative functions**:
  - `Papers.arxiv_2210_08133.invDual_eq_and_eq_of_isInvEven_of_isInvOdd`,
    `Papers.arxiv_2210_08133.invDual_eq_and_add_eq_zero_of_isInvOdd_of_isInvEven`,
    `Papers.arxiv_2210_08133.eq_and_add_eq_zero_of_two_isMultiplicative`.
- **Key identities for the generalized cosine addition law**:
  - `Papers.arxiv_2210_08133.IsGenCosineLaw.sub_smul_mul_inv_comm`,
    `Papers.arxiv_2210_08133.IsGenCosineLaw.sub_smul_mul_three_eq_invDual`,
    `Papers.arxiv_2210_08133.IsGenCosineLaw.evenPart_mul_oddPart_mul`,
    `Papers.arxiv_2210_08133.IsGenCosineLaw.evenPart_mul_mul_oddPart`,
    `Papers.arxiv_2210_08133.IsGenCosineLaw.key_properties`.
- **Cosine-addition parity elimination on semigroup squares**:
  - `Papers.arxiv_2210_08133.not_isCosineAddLaw_of_oddPart_zero_on_sqSet`,
    `Papers.arxiv_2210_08133.not_isCosineAddLaw_of_evenPart_zero_on_sqSet`.

## Source correspondence

- **Section 3, Lemma 3.1** (, lines 150–176):
  `Papers.arxiv_2210_08133.not_linearIndependent_of_mul_inv_sub_zero_on_sqSet`,
  `Papers.arxiv_2210_08133.not_linearIndependent_symm_of_mul_inv_sub_zero_on_sqSet`.
- **Section 3, Lemma 3.2** (, lines 178–202):
  `Papers.arxiv_2210_08133.invDual_eq_and_eq_of_isInvEven_of_isInvOdd`,
  `Papers.arxiv_2210_08133.invDual_eq_and_add_eq_zero_of_isInvOdd_of_isInvEven`,
  `Papers.arxiv_2210_08133.eq_and_add_eq_zero_of_two_isMultiplicative`.
- **Section 3, Lemma 3.3** (, lines 204–259; , ):
  `Papers.arxiv_2210_08133.IsGenCosineLaw.sub_smul_mul_inv_comm`,
  `Papers.arxiv_2210_08133.IsGenCosineLaw.sub_smul_mul_three_eq_invDual`,
  `Papers.arxiv_2210_08133.IsGenCosineLaw.evenPart_mul_oddPart_mul`,
  `Papers.arxiv_2210_08133.IsGenCosineLaw.evenPart_mul_mul_oddPart`,
  `Papers.arxiv_2210_08133.IsGenCosineLaw.key_properties`.
- **Section 3, Theorem 3.4 (Subcases D.1 and D.4.2.1)** (lines 374–378, 406–411):
  `Papers.arxiv_2210_08133.not_isCosineAddLaw_of_oddPart_zero_on_sqSet`,
  `Papers.arxiv_2210_08133.not_isCosineAddLaw_of_evenPart_zero_on_sqSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_08133

open Semigroup

section ParityHelpers

private lemma two_ne_zero_complex : (2 : ℂ) ≠ 0 := by norm_num

private lemma evenPart_inv_apply {S : Type*} [Semigroup S] {σ : S ≃* S}
    (hσ : Function.Involutive σ) (k : S → ℂ) (x : S) :
    evenPart σ k (σ x) = evenPart σ k x := by
  simp only [evenPart_apply, hσ x]
  ring

private lemma oddPart_inv_apply {S : Type*} [Semigroup S] {σ : S ≃* S}
    (hσ : Function.Involutive σ) (k : S → ℂ) (x : S) :
    oddPart σ k (σ x) = -oddPart σ k x := by
  simp only [oddPart_apply, hσ x]
  ring

private lemma oddPart_eq_zero_inv_apply {S : Type*} [Semigroup S] {σ : S ≃* S} {k : S → ℂ} {x : S}
    (hk : oddPart σ k x = 0) : k (σ x) = k x := by
  rw [oddPart_apply] at hk
  have hsub : k x - k (σ x) = 0 := by linear_combination 2 * hk
  exact (sub_eq_zero.1 hsub).symm

private lemma evenPart_eq_zero_inv_apply {S : Type*} [Semigroup S] {σ : S ≃* S} {k : S → ℂ} {x : S}
    (hk : evenPart σ k x = 0) : k (σ x) = -k x := by
  rw [evenPart_apply] at hk
  have hadd : k x + k (σ x) = 0 := by linear_combination 2 * hk
  exact eq_neg_of_add_eq_zero_right hadd

private lemma eq_evenPart_of_oddPart_eq_zero {S : Type*} [Semigroup S] {σ : S ≃* S}
    {k : S → ℂ} {x : S} (hk : oddPart σ k x = 0) : k x = evenPart σ k x := by
  have h := congrFun (evenPart_add_oddPart σ k) x
  simp only [Pi.add_apply, hk, add_zero] at h
  exact h.symm

private lemma eq_oddPart_of_evenPart_eq_zero {S : Type*} [Semigroup S] {σ : S ≃* S}
    {k : S → ℂ} {x : S} (hk : evenPart σ k x = 0) : k x = oddPart σ k x := by
  have h := congrFun (evenPart_add_oddPart σ k) x
  simp only [Pi.add_apply, hk, zero_add] at h
  exact h.symm

private lemma not_linearIndependent_pair_symm {S : Type*} {x y : S → ℂ}
    (h : ¬ LinearIndependent ℂ ![x, y]) : ¬ LinearIndependent ℂ ![y, x] := by
  rw [not_linearIndependent_pair_iff] at h ⊢
  rcases h with ⟨a, b, hab, hne⟩
  refine ⟨b, a, ?_, hne.symm⟩
  simpa [add_comm] using hab

private lemma not_linearIndependent_of_eq_smul {S : Type*} {f g : S → ℂ} {c : ℂ}
    (h : g = c • f) : ¬ LinearIndependent ℂ ![f, g] := by
  rw [not_linearIndependent_pair_iff]
  refine ⟨c, -1, ?_, Or.inr (neg_ne_zero.2 one_ne_zero)⟩
  ext x
  simp [h]

end ParityHelpers

section Lemma3_1

/-- If `f, g : S → ℂ` satisfy `f (x * σ y) = β * f x * f y - β * g x * g y` for an involutive
automorphism `σ : S ≃* S` and `β ≠ 0`, and `g ≠ 0` vanishes on `sqSet Set.univ`, then `![f, g]` is
linearly dependent over `ℂ`. -/
theorem not_linearIndependent_of_mul_inv_sub_zero_on_sqSet
    {S : Type*} [Semigroup S] (σ : S ≃* S) (hσ : Function.Involutive σ)
    {β : ℂ} {f g : S → ℂ}
    (hfeq : ∀ x y : S, f (x * σ y) = β * f x * f y - β * g x * g y)
    (hg0 : g ≠ 0) (hgsq : ∀ z ∈ sqSet (Set.univ : Set S), g z = 0)
    (hβ : β ≠ 0) : ¬ LinearIndependent ℂ ![f, g] := by
  by_cases hf0 : f = 0
  · rw [not_linearIndependent_pair_iff]
    refine ⟨1, 0, ?_, Or.inl one_ne_zero⟩
    simp [hf0]
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 hf0
    have hmul_eq : ∀ x y z : S, f (x * y) * f z = f x * f (σ y * z) := by
      intro x y z
      have h1 : f (x * y * σ z) = β * f (x * y) * f z := by
        have h := hfeq (x * y) z
        rw [hgsq (x * y) (mul_mem_sqSet_univ x y)] at h
        simpa using h
      have h2 : f (x * y * σ z) = β * f x * f (σ y * z) := by
        have h := hfeq x (σ y * z)
        have harg : x * σ (σ y * z) = x * y * σ z := by
          rw [map_mul, hσ y, mul_assoc]
        rw [harg, hgsq (σ y * z) (mul_mem_sqSet_univ (σ y) z)] at h
        simpa using h
      have h3 : β * (f (x * y) * f z - f x * f (σ y * z)) = 0 := by
        linear_combination h1.symm - h2.symm
      exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hβ)
    let φ : S → ℂ := fun y ↦ f (y * a) / f a
    have hphi : ∀ x y : S, f (x * σ y) = f x * φ y := by
      intro x y
      have h := hmul_eq x (σ y) a
      rw [hσ y] at h
      calc
        f (x * σ y) = (f (x * σ y) * f a) / f a := (mul_div_cancel_right₀ _ ha).symm
        _ = (f x * f (y * a)) / f a := by rw [h]
        _ = f x * φ y := by simp only [φ, mul_div_assoc]
    obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hg0
    rw [not_linearIndependent_pair_iff]
    refine ⟨β * f y₀ - φ y₀, -(β * g y₀), ?_, Or.inr (neg_ne_zero.2 (mul_ne_zero hβ hy₀))⟩
    ext x
    have hx := hfeq x y₀
    rw [hphi x y₀] at hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination -hx

/-- Symmetric form of `not_linearIndependent_of_mul_inv_sub_zero_on_sqSet` for `![g, f]`. -/
theorem not_linearIndependent_symm_of_mul_inv_sub_zero_on_sqSet
    {S : Type*} [Semigroup S] (σ : S ≃* S) (hσ : Function.Involutive σ)
    {β : ℂ} {f g : S → ℂ}
    (hfeq : ∀ x y : S, f (x * σ y) = β * f x * f y - β * g x * g y)
    (hg0 : g ≠ 0) (hgsq : ∀ z ∈ sqSet (Set.univ : Set S), g z = 0)
    (hβ : β ≠ 0) : ¬ LinearIndependent ℂ ![g, f] :=
  not_linearIndependent_pair_symm
    (not_linearIndependent_of_mul_inv_sub_zero_on_sqSet σ hσ hfeq hg0 hgsq hβ)

end Lemma3_1

section Lemma3_2

private lemma eq_zero_of_sum_four_smul_ne {S : Type*} [Semigroup S]
    {ψ₁ ψ₂ ψ₃ ψ₄ : S → ℂ}
    (hψ₁ : IsMultiplicative ψ₁) (hψ₁0 : ψ₁ ≠ 0)
    (hψ₂ : IsMultiplicative ψ₂) (hψ₂0 : ψ₂ ≠ 0)
    (hψ₃ : IsMultiplicative ψ₃) (hψ₃0 : ψ₃ ≠ 0)
    (hψ₄ : IsMultiplicative ψ₄) (hψ₄0 : ψ₄ ≠ 0)
    (h12 : ψ₁ ≠ ψ₂) (h13 : ψ₁ ≠ ψ₃) (h14 : ψ₁ ≠ ψ₄)
    {c₁ c₂ c₃ c₄ : ℂ}
    (hsum : c₁ • ψ₁ + c₂ • ψ₂ + c₃ • ψ₃ + c₄ • ψ₄ = 0) : c₁ = 0 := by
  classical
  let F : Finset (S → ℂ) := {ψ₁, ψ₂, ψ₃, ψ₄}
  let c : (S → ℂ) → ℂ := fun χ ↦
    (if χ = ψ₁ then c₁ else 0) + (if χ = ψ₂ then c₂ else 0) +
      (if χ = ψ₃ then c₃ else 0) + (if χ = ψ₄ then c₄ else 0)
  have hF : ∀ χ ∈ F, IsMultiplicative χ ∧ χ ≠ 0 := by
    intro χ hχ
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hχ
    rcases hχ with rfl | rfl | rfl | rfl
    · exact ⟨hψ₁, hψ₁0⟩
    · exact ⟨hψ₂, hψ₂0⟩
    · exact ⟨hψ₃, hψ₃0⟩
    · exact ⟨hψ₄, hψ₄0⟩
  have h1 : ψ₁ ∈ F := by simp [F]
  have h2 : ψ₂ ∈ F := by simp [F]
  have h3 : ψ₃ ∈ F := by simp [F]
  have h4 : ψ₄ ∈ F := by simp [F]
  have hsumF : ∑ χ ∈ F, c χ • χ = 0 := by
    have hsplit : ∑ χ ∈ F, c χ • χ =
        (∑ χ ∈ F, (if χ = ψ₁ then c₁ else 0) • χ) +
          (∑ χ ∈ F, (if χ = ψ₂ then c₂ else 0) • χ) +
          (∑ χ ∈ F, (if χ = ψ₃ then c₃ else 0) • χ) +
          (∑ χ ∈ F, (if χ = ψ₄ then c₄ else 0) • χ) := by
      simp only [c, add_smul, Finset.sum_add_distrib]
    have hterm : ∀ (ψ : S → ℂ) (α : ℂ), ψ ∈ F →
        ∑ χ ∈ F, (if χ = ψ then α else 0) • χ = α • ψ := by
      intro ψ α hψ
      rw [Finset.sum_eq_single ψ]
      · simp
      · intro χ _ hne
        simp [hne]
      · intro hnot
        exact absurd hψ hnot
    rw [hsplit, hterm ψ₁ c₁ h1, hterm ψ₂ c₂ h2, hterm ψ₃ c₃ h3, hterm ψ₄ c₄ h4]
    exact hsum
  have hc1 := eq_zero_of_sum_smul_isMultiplicative_eq_zero hF hsumF ψ₁ h1
  simpa [c, h12, h13, h14] using hc1

private lemma sum_two_smul_eq_zero_aux {S : Type*} [Semigroup S]
    {ψ₁ ψ₂ : S → ℂ} (hψ₁ : IsMultiplicative ψ₁) (hψ₁0 : ψ₁ ≠ 0)
    (hψ₂ : IsMultiplicative ψ₂) (hψ₂0 : ψ₂ ≠ 0) (hne : ψ₁ ≠ ψ₂)
    {c₁ c₂ : ℂ} (hsum : c₁ • ψ₁ + c₂ • ψ₂ = 0) : c₁ = 0 ∧ c₂ = 0 :=
  (linearIndependent_pair_iff.1
    (linearIndependent_pair_of_isMultiplicative_ne_zero hψ₁ hψ₁0 hψ₂ hψ₂0 hne)) c₁ c₂ hsum

/-- If `f = a₁ • χ₁ + a₂ • χ₂` is `σ`-even and `g = b₁ • χ₁ + b₂ • χ₂ ≠ 0` is `σ`-odd for distinct
non-zero multiplicative functions `χ₁, χ₂` and non-zero `a₁, a₂`, then `χ₁ = invDual σ χ₂`,
`a₁ = a₂`, and `b₁ + b₂ = 0`. -/
theorem invDual_eq_and_eq_of_isInvEven_of_isInvOdd
    {S : Type*} [Semigroup S] (σ : S ≃* S) (hσ : Function.Involutive σ)
    {χ₁ χ₂ g f : S → ℂ} {a₁ a₂ b₁ b₂ : ℂ}
    (hf : f = a₁ • χ₁ + a₂ • χ₂) (hg : g = b₁ • χ₁ + b₂ • χ₂)
    (hχ₁ : IsMultiplicative χ₁) (hχ₂ : IsMultiplicative χ₂)
    (hχ₁0 : χ₁ ≠ 0) (hχ₂0 : χ₂ ≠ 0) (hne : χ₁ ≠ χ₂)
    (hg0 : g ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hfe : IsInvEven σ f) (hgo : IsInvOdd σ g) :
    χ₁ = invDual σ χ₂ ∧ a₁ = a₂ ∧ b₁ + b₂ = 0 := by
  have hfeq : a₁ • χ₁ + a₂ • χ₂ + (-a₁) • invDual σ χ₁ + (-a₂) • invDual σ χ₂ = 0 := by
    have he := hfe.invDual_eq
    rw [hf, invDual_add, invDual_smul, invDual_smul] at he
    ext x
    have hx := congrFun he x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
    linear_combination -hx
  have hχ₁_dual : IsMultiplicative (invDual σ χ₁) := hχ₁.invDual σ
  have hχ₂_dual : IsMultiplicative (invDual σ χ₂) := hχ₂.invDual σ
  have hχ₁_dual0 : invDual σ χ₁ ≠ 0 := (invDual_ne_zero_iff σ).2 hχ₁0
  have hχ₂_dual0 : invDual σ χ₂ ≠ 0 := (invDual_ne_zero_iff σ).2 hχ₂0
  have hcase : χ₁ = invDual σ χ₁ ∨ χ₁ = invDual σ χ₂ := by
    by_contra hnot
    push Not at hnot
    exact ha₁ (eq_zero_of_sum_four_smul_ne hχ₁ hχ₁0 hχ₂ hχ₂0 hχ₁_dual hχ₁_dual0
      hχ₂_dual hχ₂_dual0 hne hnot.1 hnot.2 hfeq)
  have h12 : χ₁ = invDual σ χ₂ := by
    rcases hcase with h11 | h12
    · exfalso
      have h22 : χ₂ = invDual σ χ₂ := by
        by_contra hne2
        have hfeq2 : a₂ • χ₂ + (-a₂) • invDual σ χ₂ = 0 := by
          rw [← h11] at hfeq
          ext x
          have hx := congrFun hfeq x
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
          linear_combination hx
        have ha2_eq := (sum_two_smul_eq_zero_aux hχ₂ hχ₂0 hχ₂_dual hχ₂_dual0 hne2 hfeq2).1
        exact ha₂ ha2_eq
      have hgg : (2 : ℂ) • g = 0 := by
        have ho := hgo.invDual_eq
        rw [hg, invDual_add, invDual_smul, invDual_smul, ← h11, ← h22] at ho
        ext x
        have hx := congrFun ho x
        simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply, Pi.zero_apply,
          hg] at hx ⊢
        linear_combination hx
      have hgz : g = 0 := by
        ext x
        have hx := congrFun hgg x
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
        exact (mul_eq_zero.1 hx).resolve_left two_ne_zero_complex
      exact hg0 hgz
    · exact h12
  have h21 : invDual σ χ₁ = χ₂ := by rw [h12, invDual_invDual hσ χ₂]
  have hf_pair : (a₁ - a₂) • χ₁ + (a₂ - a₁) • χ₂ = 0 := by
    rw [h21, ← h12] at hfeq
    ext x
    have hx := congrFun hfeq x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
    linear_combination hx
  have ha_eq : a₁ = a₂ :=
    sub_eq_zero.1 (sum_two_smul_eq_zero_aux hχ₁ hχ₁0 hχ₂ hχ₂0 hne hf_pair).1
  have hg_pair : (b₁ + b₂) • χ₁ + (b₁ + b₂) • χ₂ = 0 := by
    have ho := hgo.invDual_eq
    rw [hg, invDual_add, invDual_smul, invDual_smul, h21, ← h12] at ho
    ext x
    have hx := congrFun ho x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.zero_apply] at hx ⊢
    linear_combination hx
  have hb_eq : b₁ + b₂ = 0 :=
    (sum_two_smul_eq_zero_aux hχ₁ hχ₁0 hχ₂ hχ₂0 hne hg_pair).1
  exact ⟨h12, ha_eq, hb_eq⟩

/-- If `f = a₁ • χ₁ + a₂ • χ₂` is `σ`-odd and `g = b₁ • χ₁ + b₂ • χ₂` is `σ`-even for distinct
non-zero multiplicative functions `χ₁, χ₂` and non-zero `a₁, a₂`, then `χ₁ = invDual σ χ₂`,
`a₁ + a₂ = 0`, and `b₁ = b₂`. -/
theorem invDual_eq_and_add_eq_zero_of_isInvOdd_of_isInvEven
    {S : Type*} [Semigroup S] (σ : S ≃* S) (hσ : Function.Involutive σ)
    {χ₁ χ₂ g f : S → ℂ} {a₁ a₂ b₁ b₂ : ℂ}
    (hf : f = a₁ • χ₁ + a₂ • χ₂) (hg : g = b₁ • χ₁ + b₂ • χ₂)
    (hχ₁ : IsMultiplicative χ₁) (hχ₂ : IsMultiplicative χ₂)
    (hχ₁0 : χ₁ ≠ 0) (hχ₂0 : χ₂ ≠ 0) (hne : χ₁ ≠ χ₂)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hfo : IsInvOdd σ f) (hge : IsInvEven σ g) :
    χ₁ = invDual σ χ₂ ∧ a₁ + a₂ = 0 ∧ b₁ = b₂ := by
  have hfeq : a₁ • χ₁ + a₂ • χ₂ + a₁ • invDual σ χ₁ + a₂ • invDual σ χ₂ = 0 := by
    have ho := hfo.invDual_eq
    rw [hf, invDual_add, invDual_smul, invDual_smul] at ho
    ext x
    have hx := congrFun ho x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.zero_apply] at hx ⊢
    linear_combination hx
  have hχ₁_dual : IsMultiplicative (invDual σ χ₁) := hχ₁.invDual σ
  have hχ₂_dual : IsMultiplicative (invDual σ χ₂) := hχ₂.invDual σ
  have hχ₁_dual0 : invDual σ χ₁ ≠ 0 := (invDual_ne_zero_iff σ).2 hχ₁0
  have hχ₂_dual0 : invDual σ χ₂ ≠ 0 := (invDual_ne_zero_iff σ).2 hχ₂0
  have hcase : χ₁ = invDual σ χ₁ ∨ χ₁ = invDual σ χ₂ := by
    by_contra hnot
    push Not at hnot
    exact ha₁ (eq_zero_of_sum_four_smul_ne hχ₁ hχ₁0 hχ₂ hχ₂0 hχ₁_dual hχ₁_dual0
      hχ₂_dual hχ₂_dual0 hne hnot.1 hnot.2 hfeq)
  have h12 : χ₁ = invDual σ χ₂ := by
    rcases hcase with h11 | h12
    · exfalso
      by_cases h12' : χ₁ = invDual σ χ₂
      · have hpair : (2 * a₁ + a₂) • χ₁ + a₂ • χ₂ = 0 := by
          rw [← h11, ← h12'] at hfeq
          ext x
          have hx := congrFun hfeq x
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
          linear_combination hx
        exact ha₂ (sum_two_smul_eq_zero_aux hχ₁ hχ₁0 hχ₂ hχ₂0 hne hpair).2
      · have hfour : (2 * a₁) • χ₁ + a₂ • χ₂ + a₂ • invDual σ χ₂ + (0 : ℂ) • χ₂ = 0 := by
          rw [← h11] at hfeq
          ext x
          have hx := congrFun hfeq x
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
          linear_combination hx
        have h2a1 := eq_zero_of_sum_four_smul_ne hχ₁ hχ₁0 hχ₂ hχ₂0 hχ₂_dual hχ₂_dual0
          hχ₂ hχ₂0 hne h12' hne hfour
        exact ha₁ ((mul_eq_zero.1 h2a1).resolve_left two_ne_zero_complex)
    · exact h12
  have h21 : invDual σ χ₁ = χ₂ := by rw [h12, invDual_invDual hσ χ₂]
  have hf_pair : (a₁ + a₂) • χ₁ + (a₁ + a₂) • χ₂ = 0 := by
    rw [h21, ← h12] at hfeq
    ext x
    have hx := congrFun hfeq x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
    linear_combination hx
  have ha_eq : a₁ + a₂ = 0 :=
    (sum_two_smul_eq_zero_aux hχ₁ hχ₁0 hχ₂ hχ₂0 hne hf_pair).1
  have hg_pair : (b₁ - b₂) • χ₁ + (b₂ - b₁) • χ₂ = 0 := by
    have he := hge.invDual_eq
    rw [hg, invDual_add, invDual_smul, invDual_smul, h21, ← h12] at he
    ext x
    have hx := congrFun he x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
    linear_combination -hx
  have hb_eq : b₁ = b₂ :=
    sub_eq_zero.1 (sum_two_smul_eq_zero_aux hχ₁ hχ₁0 hχ₂ hχ₂0 hne hg_pair).1
  exact ⟨h12, ha_eq, hb_eq⟩

/-- Coefficient relations for `f = a₁ • χ₁ + a₂ • χ₂` and `g = b₁ • χ₁ + b₂ • χ₂ ≠ 0` when
`χ₁, χ₂` are distinct non-zero multiplicative functions and `a₁, a₂ ≠ 0`, under opposite
`σ`-parities of `f` and `g`. -/
theorem eq_and_add_eq_zero_of_two_isMultiplicative
    {S : Type*} [Semigroup S] (σ : S ≃* S) (hσ : Function.Involutive σ)
    {χ₁ χ₂ g f : S → ℂ} {a₁ a₂ b₁ b₂ : ℂ}
    (hf : f = a₁ • χ₁ + a₂ • χ₂) (hg : g = b₁ • χ₁ + b₂ • χ₂)
    (hχ₁ : IsMultiplicative χ₁) (hχ₂ : IsMultiplicative χ₂)
    (hχ₁0 : χ₁ ≠ 0) (hχ₂0 : χ₂ ≠ 0) (hne : χ₁ ≠ χ₂)
    (hg0 : g ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    (IsInvEven σ f ∧ IsInvOdd σ g → a₁ = a₂ ∧ b₁ + b₂ = 0) ∧
    (IsInvOdd σ f ∧ IsInvEven σ g → a₁ + a₂ = 0 ∧ b₁ = b₂) := by
  refine ⟨fun ⟨hfe, hgo⟩ ↦ ?_, fun ⟨hfo, hge⟩ ↦ ?_⟩
  · exact (invDual_eq_and_eq_of_isInvEven_of_isInvOdd σ hσ hf hg hχ₁ hχ₂ hχ₁0 hχ₂0 hne
      hg0 ha₁ ha₂ hfe hgo).2
  · exact (invDual_eq_and_add_eq_zero_of_isInvOdd_of_isInvEven σ hσ hf hg hχ₁ hχ₂ hχ₁0 hχ₂0
      hne ha₁ ha₂ hfo hge).2

end Lemma3_2

section Lemma3_3

variable {S : Type*} [Semigroup S]

/-- For a solution `(g, f)` of `IsGenCosineLaw σ α g f`, the combination `g - α • f` satisfies
`(g - α • f) (x * σ y) = (g - α • f) (y * σ x)` for all `x, y : S`. -/
theorem IsGenCosineLaw.sub_smul_mul_inv_comm {σ : S ≃* S} {α : ℂ} {g f : S → ℂ}
    (hsol : IsGenCosineLaw σ α g f) (x y : S) :
    (g - α • f) (x * σ y) = (g - α • f) (y * σ x) := by
  have h1 := isGenCosineLaw_iff.1 hsol x y
  have h2 := isGenCosineLaw_iff.1 hsol y x
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination h1 - h2

/-- For a solution `(g, f)` of `IsGenCosineLaw σ α g f` with involutive `σ`, `g - α • f` is
`σ`-invariant on triple products `x * y * z`. -/
theorem IsGenCosineLaw.sub_smul_mul_three_eq_invDual {σ : S ≃* S} {α : ℂ} {g f : S → ℂ}
    (hsol : IsGenCosineLaw σ α g f) (hσ : Function.Involutive σ) (x y z : S) :
    (g - α • f) (x * y * z) = invDual σ (g - α • f) (x * y * z) := by
  have hcomm : ∀ u v : S, (g - α • f) (u * v) = invDual σ (g - α • f) (v * u) := by
    intro u v
    calc
      (g - α • f) (u * v) = (g - α • f) (u * σ (σ v)) := by rw [hσ v]
      _ = (g - α • f) (σ v * σ u) := hsol.sub_smul_mul_inv_comm u (σ v)
      _ = invDual σ (g - α • f) (v * u) := by rw [invDual_apply, map_mul]
  have hcomm_dual : ∀ u v : S, invDual σ (g - α • f) (u * v) = (g - α • f) (v * u) := by
    intro u v
    calc
      invDual σ (g - α • f) (u * v) = (g - α • f) (σ u * σ v) := by
        rw [invDual_apply, map_mul]
      _ = invDual σ (g - α • f) (σ v * σ u) := hcomm (σ u) (σ v)
      _ = (g - α • f) (v * u) := by rw [invDual_apply, map_mul, hσ v, hσ u]
  calc
    (g - α • f) (x * y * z) = invDual σ (g - α • f) (z * (x * y)) := hcomm (x * y) z
    _ = invDual σ (g - α • f) (z * x * y) := by rw [mul_assoc]
    _ = (g - α • f) (y * (z * x)) := hcomm_dual (z * x) y
    _ = (g - α • f) (y * z * x) := by rw [mul_assoc]
    _ = invDual σ (g - α • f) (x * (y * z)) := hcomm (y * z) x
    _ = invDual σ (g - α • f) (x * y * z) := by rw [mul_assoc]

private lemma IsGenCosineLaw.even_odd_cross_eq {σ : S ≃* S} {α : ℂ} {g f : S → ℂ}
    (hsol : IsGenCosineLaw σ α g f) (hσ : Function.Involutive σ) (x y z : S) :
    evenPart σ g x * oddPart σ g (y * z) - evenPart σ f x * oddPart σ f (y * z) =
      oddPart σ g x * evenPart σ g (y * z) - oddPart σ f x * evenPart σ f (y * z) := by
  have h1 : (g - α • f) (x * (y * z)) = g x * g (σ (y * z)) - f x * f (σ (y * z)) := by
    have h := isGenCosineLaw_iff.1 hsol x (σ (y * z))
    rw [hσ (y * z)] at h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination h
  have h2 : (g - α • f) (σ (x * y * z)) = g (σ x) * g (y * z) - f (σ x) * f (y * z) := by
    have h := isGenCosineLaw_iff.1 hsol (σ x) (y * z)
    rw [← map_mul, ← mul_assoc] at h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination h
  have h3 : g x * g (σ (y * z)) - f x * f (σ (y * z)) =
      g (σ x) * g (y * z) - f (σ x) * f (y * z) := by
    have hinv := hsol.sub_smul_mul_three_eq_invDual hσ x y z
    rw [invDual_apply, mul_assoc] at hinv
    rw [mul_assoc] at h2
    exact h1.symm.trans (hinv.trans h2)
  have h4 : (4 : ℂ) * ((evenPart σ g x * oddPart σ g (y * z) -
        evenPart σ f x * oddPart σ f (y * z)) -
      (oddPart σ g x * evenPart σ g (y * z) -
        oddPart σ f x * evenPart σ f (y * z))) = 0 := by
    simp only [evenPart_apply, oddPart_apply]
    linear_combination -2 * h3
  exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (by norm_num))

/-- First parity product identity for solutions of `IsGenCosineLaw`:
`evenPart σ g x * oddPart σ g (y * z) = evenPart σ f x * oddPart σ f (y * z)`. -/
theorem IsGenCosineLaw.evenPart_mul_oddPart_mul {σ : S ≃* S} {α : ℂ} {g f : S → ℂ}
    (hsol : IsGenCosineLaw σ α g f) (hσ : Function.Involutive σ) (x y z : S) :
    evenPart σ g x * oddPart σ g (y * z) = evenPart σ f x * oddPart σ f (y * z) := by
  have hx := hsol.even_odd_cross_eq hσ x y z
  have hsx := hsol.even_odd_cross_eq hσ (σ x) y z
  rw [evenPart_inv_apply hσ g x, evenPart_inv_apply hσ f x,
    oddPart_inv_apply hσ g x, oddPart_inv_apply hσ f x] at hsx
  have h2 : (2 : ℂ) * (evenPart σ g x * oddPart σ g (y * z) -
      evenPart σ f x * oddPart σ f (y * z)) = 0 := by
    linear_combination hx + hsx
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left two_ne_zero_complex)

/-- Second parity product identity for solutions of `IsGenCosineLaw`:
`evenPart σ g (y * z) * oddPart σ g x = evenPart σ f (y * z) * oddPart σ f x`. -/
theorem IsGenCosineLaw.evenPart_mul_mul_oddPart {σ : S ≃* S} {α : ℂ} {g f : S → ℂ}
    (hsol : IsGenCosineLaw σ α g f) (hσ : Function.Involutive σ) (x y z : S) :
    evenPart σ g (y * z) * oddPart σ g x = evenPart σ f (y * z) * oddPart σ f x := by
  have hx := hsol.even_odd_cross_eq hσ x y z
  have hzero := hsol.evenPart_mul_oddPart_mul hσ x y z
  have hsub : oddPart σ g x * evenPart σ g (y * z) -
      oddPart σ f x * evenPart σ f (y * z) = 0 := by
    linear_combination -hx + hzero
  rw [mul_comm (evenPart σ g (y * z)), mul_comm (evenPart σ f (y * z))]
  exact sub_eq_zero.1 hsub

/-- Combined key properties for solutions of `IsGenCosineLaw σ α g f` with involutive `σ`. -/
theorem IsGenCosineLaw.key_properties {σ : S ≃* S} {α : ℂ} {g f : S → ℂ}
    (hsol : IsGenCosineLaw σ α g f) (hσ : Function.Involutive σ) :
    (∀ x y : S, (g - α • f) (x * σ y) = (g - α • f) (y * σ x)) ∧
    (∀ x y z : S, (g - α • f) (x * y * z) = invDual σ (g - α • f) (x * y * z)) ∧
    (∀ x y z : S,
      evenPart σ g x * oddPart σ g (y * z) = evenPart σ f x * oddPart σ f (y * z) ∧
      evenPart σ g (y * z) * oddPart σ g x = evenPart σ f (y * z) * oddPart σ f x) :=
  ⟨hsol.sub_smul_mul_inv_comm, hsol.sub_smul_mul_three_eq_invDual hσ,
    fun x y z ↦ ⟨hsol.evenPart_mul_oddPart_mul hσ x y z,
      hsol.evenPart_mul_mul_oddPart hσ x y z⟩⟩

end Lemma3_3

section CosineAddParityElimination

/-- If linearly independent functions `u, w` satisfy `IsCosineAddLaw σ u w` with involutive `σ`,
have non-zero `σ`-odd parts vanishing on `sqSet Set.univ`, and `w` is proportional to `u` on
`sqSet Set.univ`, a contradiction follows. -/
theorem not_isCosineAddLaw_of_oddPart_zero_on_sqSet
    {S : Type*} [Semigroup S] {σ : S ≃* S} (hσ : Function.Involutive σ)
    {u w : S → ℂ} (huw : IsCosineAddLaw σ u w) (hlin : LinearIndependent ℂ ![u, w])
    (huo : oddPart σ u ≠ 0) (hwo : oddPart σ w ≠ 0)
    (husq : ∀ z ∈ sqSet (Set.univ : Set S), oddPart σ u z = 0)
    (hwsq : ∀ z ∈ sqSet (Set.univ : Set S), oddPart σ w z = 0)
    (hprop : ∃ c : ℂ, ∀ z ∈ sqSet (Set.univ : Set S), w z = c * u z) : False := by
  have heq := isCosineAddLaw_iff.1 huw
  obtain ⟨c, hc⟩ := hprop
  by_cases huz : ∀ z ∈ sqSet (Set.univ : Set S), u z = 0
  · have hu0 : u ≠ 0 := by
      intro h0
      apply huo
      ext x
      simp [oddPart_apply, h0]
    obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hu0
    have hdep : u = (w y₀ / u y₀) • w := by
      ext x
      have hx := heq x y₀
      rw [huz (x * σ y₀) (mul_mem_sqSet_univ x (σ y₀))] at hx
      calc
        u x = (u x * u y₀) / u y₀ := (mul_div_cancel_right₀ _ hy₀).symm
        _ = (w x * w y₀) / u y₀ := by rw [sub_eq_zero.1 hx.symm]
        _ = ((w y₀ / u y₀) • w) x := by
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
    exact (not_linearIndependent_pair_symm (not_linearIndependent_of_eq_smul hdep)) hlin
  · push Not at huz
    obtain ⟨z₀, hz₀_sq, hz₀_ne⟩ := huz
    have huz₀_inv : u (σ z₀) = u z₀ := oddPart_eq_zero_inv_apply (husq z₀ hz₀_sq)
    have hwz₀_inv : w (σ z₀) = w z₀ := oddPart_eq_zero_inv_apply (hwsq z₀ hz₀_sq)
    have hoddu_eq : oddPart σ u = c • oddPart σ w := by
      ext x
      have h1 : u (x * z₀) = u x * u z₀ - w x * w z₀ := by
        have h := heq x (σ z₀)
        rwa [hσ z₀, huz₀_inv, hwz₀_inv] at h
      have h2 : u (x * z₀) = u (σ x) * u z₀ - w (σ x) * w z₀ := by
        have h := heq (σ x) z₀
        have hinv : u (σ (x * z₀)) = u (x * z₀) :=
          oddPart_eq_zero_inv_apply (husq (x * z₀) (mul_mem_sqSet_univ x z₀))
        rwa [← map_mul, hinv] at h
      have h3 : ((u x - u (σ x)) - c * (w x - w (σ x))) * u z₀ = 0 := by
        have hcz := hc z₀ hz₀_sq
        linear_combination -h1 + h2 + (w x - w (σ x)) * hcz
      have h4 := (mul_eq_zero.1 h3).resolve_right hz₀_ne
      simp only [Pi.smul_apply, smul_eq_mul, oddPart_apply]
      linear_combination h4 / 2
    have heven_cross : ∀ x y : S,
        evenPart σ u x * oddPart σ u y = evenPart σ w x * oddPart σ w y := by
      have hsum : ∀ x y : S,
          evenPart σ u x * oddPart σ u y + oddPart σ u x * evenPart σ u y =
            evenPart σ w x * oddPart σ w y + oddPart σ w x * evenPart σ w y := by
        intro x y
        have h1 := heq x y
        have h2 := heq (σ x) (σ y)
        rw [hσ y] at h2
        have hinv : u (σ (x * σ y)) = u (x * σ y) :=
          oddPart_eq_zero_inv_apply (husq (x * σ y) (mul_mem_sqSet_univ x (σ y)))
        rw [map_mul, hσ y] at hinv
        have hdiff : (u x * u y - u (σ x) * u (σ y)) -
            (w x * w y - w (σ x) * w (σ y)) = 0 := by
          linear_combination -h1 + h2 - hinv
        have hdiv : (2 : ℂ) * ((evenPart σ u x * oddPart σ u y +
              oddPart σ u x * evenPart σ u y) -
            (evenPart σ w x * oddPart σ w y +
              oddPart σ w x * evenPart σ w y)) = 0 := by
          simp only [evenPart_apply, oddPart_apply]
          linear_combination hdiff
        exact sub_eq_zero.1 ((mul_eq_zero.1 hdiv).resolve_left two_ne_zero_complex)
      intro x y
      have hx := hsum x y
      have hsx := hsum (σ x) y
      rw [evenPart_inv_apply hσ u x, evenPart_inv_apply hσ w x,
        oddPart_inv_apply hσ u x, oddPart_inv_apply hσ w x] at hsx
      have h2 : (2 : ℂ) * (evenPart σ u x * oddPart σ u y -
          evenPart σ w x * oddPart σ w y) = 0 := by
        linear_combination hx + hsx
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left two_ne_zero_complex)
    obtain ⟨y₁, hy₁⟩ := Function.ne_iff.1 hwo
    have hevenw_eq : evenPart σ w = c • evenPart σ u := by
      ext x
      have hy := heven_cross x y₁
      have hoddu_y : oddPart σ u y₁ = c * oddPart σ w y₁ := by
        simpa using congrFun hoddu_eq y₁
      rw [hoddu_y] at hy
      have hsub : (evenPart σ w x - c * evenPart σ u x) * oddPart σ w y₁ = 0 := by
        linear_combination -hy
      exact sub_eq_zero.1 ((mul_eq_zero.1 hsub).resolve_right hy₁)
    have hc2 : 1 - c ^ 2 ≠ 0 := by
      intro hc2
      have hsq : c ^ 2 = 1 := by linear_combination -hc2
      have hw_eq : w = c • u := by
        have hwu : oddPart σ w = c • oddPart σ u := by
          ext x
          have hx := congrFun hoddu_eq x
          simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
          linear_combination -c * hx - oddPart σ w x * hsq
        rw [← evenPart_add_oddPart σ w, ← evenPart_add_oddPart σ u, hevenw_eq, hwu, smul_add]
      exact (not_linearIndependent_of_eq_smul hw_eq) hlin
    have hu_prod : ∀ a b : S,
        u (a * b) = (1 - c ^ 2) * (evenPart σ u a * evenPart σ u b +
          oddPart σ w a * oddPart σ w b) := by
      intro a b
      have h1 := heq a (σ b)
      rw [hσ b] at h1
      have ha_u : u a = evenPart σ u a + c * oddPart σ w a := by
        have h := congrFun (evenPart_add_oddPart σ u) a
        have ho := congrFun hoddu_eq a
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ho ⊢
        linear_combination -h + ho
      have hb_u : u (σ b) = evenPart σ u b - c * oddPart σ w b := by
        have h := congrFun (evenPart_add_oddPart σ u) (σ b)
        have ho := congrFun hoddu_eq (σ b)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ho
        rw [evenPart_inv_apply hσ u b, oddPart_inv_apply hσ u b] at h
        rw [oddPart_inv_apply hσ u b, oddPart_inv_apply hσ w b] at ho
        linear_combination -h + ho
      have ha_w : w a = c * evenPart σ u a + oddPart σ w a := by
        have h := congrFun (evenPart_add_oddPart σ w) a
        have he := congrFun hevenw_eq a
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h he ⊢
        linear_combination -h + he
      have hb_w : w (σ b) = c * evenPart σ u b - oddPart σ w b := by
        have h := congrFun (evenPart_add_oddPart σ w) (σ b)
        have he := congrFun hevenw_eq (σ b)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h he
        rw [evenPart_inv_apply hσ w b, oddPart_inv_apply hσ w b] at h
        rw [evenPart_inv_apply hσ w b, evenPart_inv_apply hσ u b] at he
        linear_combination -h + he
      rw [ha_u, hb_u, ha_w, hb_w] at h1
      linear_combination h1
    have hassoc : ∀ x y z : S,
        (1 - c ^ 2) ^ 2 * (oddPart σ w x * oddPart σ w y * evenPart σ u z -
          evenPart σ u x * oddPart σ w y * oddPart σ w z) = 0 := by
      intro x y z
      have hlhs : u ((x * y) * z) =
          (1 - c ^ 2) * u (x * y) * evenPart σ u z := by
        have h := heq (x * y) (σ z)
        rw [hσ z, hc (x * y) (mul_mem_sqSet_univ x y)] at h
        have hz_diff : u (σ z) - c * w (σ z) = (1 - c ^ 2) * evenPart σ u z := by
          have hz_u : u (σ z) = evenPart σ u z - c * oddPart σ w z := by
            have h0 := congrFun (evenPart_add_oddPart σ u) (σ z)
            have ho := congrFun hoddu_eq (σ z)
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 ho
            rw [evenPart_inv_apply hσ u z, oddPart_inv_apply hσ u z] at h0
            rw [oddPart_inv_apply hσ u z, oddPart_inv_apply hσ w z] at ho
            linear_combination -h0 + ho
          have hz_w : w (σ z) = c * evenPart σ u z - oddPart σ w z := by
            have h0 := congrFun (evenPart_add_oddPart σ w) (σ z)
            have he := congrFun hevenw_eq (σ z)
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 he
            rw [evenPart_inv_apply hσ w z, oddPart_inv_apply hσ w z] at h0
            rw [evenPart_inv_apply hσ w z, evenPart_inv_apply hσ u z] at he
            linear_combination -h0 + he
          linear_combination hz_u - c * hz_w
        linear_combination h + u (x * y) * hz_diff
      have hrhs : u (x * (y * z)) =
          (1 - c ^ 2) * evenPart σ u x * u (y * z) := by
        have h := heq x (σ (y * z))
        rw [hσ (y * z), oddPart_eq_zero_inv_apply (husq (y * z) (mul_mem_sqSet_univ y z)),
          oddPart_eq_zero_inv_apply (hwsq (y * z) (mul_mem_sqSet_univ y z)),
          hc (y * z) (mul_mem_sqSet_univ y z)] at h
        have hx_diff : u x - c * w x = (1 - c ^ 2) * evenPart σ u x := by
          have hx_u : u x = evenPart σ u x + c * oddPart σ w x := by
            have h0 := congrFun (evenPart_add_oddPart σ u) x
            have ho := congrFun hoddu_eq x
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 ho ⊢
            linear_combination -h0 + ho
          have hx_w : w x = c * evenPart σ u x + oddPart σ w x := by
            have h0 := congrFun (evenPart_add_oddPart σ w) x
            have he := congrFun hevenw_eq x
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 he ⊢
            linear_combination -h0 + he
          linear_combination hx_u - c * hx_w
        linear_combination h + u (y * z) * hx_diff
      have heq_assoc : u ((x * y) * z) = u (x * (y * z)) := by rw [mul_assoc]
      rw [hlhs, hrhs, hu_prod x y, hu_prod y z] at heq_assoc
      linear_combination heq_assoc
    have hcontra : oddPart σ w y₁ = 0 := by
      have hz := hassoc y₁ y₁ z₀
      have hc2_sq : (1 - c ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hc2
      have h1 := (mul_eq_zero.1 hz).resolve_left hc2_sq
      have hz0_e : evenPart σ u z₀ = u z₀ :=
        (eq_evenPart_of_oddPart_eq_zero (husq z₀ hz₀_sq)).symm
      have hz0_o : oddPart σ w z₀ = 0 := hwsq z₀ hz₀_sq
      rw [hz0_e, hz0_o, mul_zero, sub_zero] at h1
      exact mul_self_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hz₀_ne)
    exact hy₁ hcontra

/-- If linearly independent functions `u, w` satisfy `IsCosineAddLaw σ u w` with involutive `σ`,
`evenPart σ w ≠ 0`, `evenPart σ u = δ • evenPart σ w`, `evenPart σ w` and `evenPart σ u` vanish
on semigroup products, and `oddPart σ w` is non-zero on some product, a contradiction follows. -/
theorem not_isCosineAddLaw_of_evenPart_zero_on_sqSet
    {S : Type*} [Semigroup S] {σ : S ≃* S} (hσ : Function.Involutive σ)
    {u w : S → ℂ} (huw : IsCosineAddLaw σ u w) (hlin : LinearIndependent ℂ ![u, w])
    (hwe : evenPart σ w ≠ 0) (hδ : ∃ δ : ℂ, evenPart σ u = δ • evenPart σ w)
    (hwsq : ∀ y z : S, evenPart σ w (y * z) = 0)
    (husq : ∀ y z : S, evenPart σ u (y * z) = 0)
    (hwosq : ∃ y₀ z₀ : S, oddPart σ w (y₀ * z₀) ≠ 0) : False := by
  have heq := isCosineAddLaw_iff.1 huw
  obtain ⟨δ, hδ_eq⟩ := hδ
  have hsq_sum : ∀ x y : S,
      evenPart σ u x * evenPart σ u y - oddPart σ u x * oddPart σ u y =
        evenPart σ w x * evenPart σ w y - oddPart σ w x * oddPart σ w y := by
    intro x y
    have h1 := heq x (σ y)
    rw [hσ y] at h1
    have h2 := heq (σ x) y
    have hinv : u (σ (x * y)) = -u (x * y) := evenPart_eq_zero_inv_apply (husq x y)
    rw [map_mul] at hinv
    have hsum : (u x * u (σ y) + u (σ x) * u y) -
        (w x * w (σ y) + w (σ x) * w y) = 0 := by
      linear_combination -h1 - h2 + hinv
    have h2' : (2 : ℂ) * ((evenPart σ u x * evenPart σ u y - oddPart σ u x * oddPart σ u y) -
        (evenPart σ w x * evenPart σ w y - oddPart σ w x * oddPart σ w y)) = 0 := by
      simp only [evenPart_apply, oddPart_apply]
      linear_combination hsum
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2').resolve_left two_ne_zero_complex)
  have heven_mul : ∀ x y : S,
      evenPart σ u x * evenPart σ u y = evenPart σ w x * evenPart σ w y := by
    intro x y
    have hx := hsq_sum x y
    have hsx := hsq_sum (σ x) y
    rw [evenPart_inv_apply hσ u x, evenPart_inv_apply hσ w x,
      oddPart_inv_apply hσ u x, oddPart_inv_apply hσ w x] at hsx
    have h2 : (2 : ℂ) * (evenPart σ u x * evenPart σ u y -
        evenPart σ w x * evenPart σ w y) = 0 := by
      linear_combination hx + hsx
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left two_ne_zero_complex)
  have hodd_mul : ∀ x y : S,
      oddPart σ u x * oddPart σ u y = oddPart σ w x * oddPart σ w y := by
    intro x y
    have hx := hsq_sum x y
    have he := heven_mul x y
    linear_combination -hx + he
  obtain ⟨x₁, hx₁⟩ := Function.ne_iff.1 hwe
  have hδ2 : δ ^ 2 = 1 := by
    have h := heven_mul x₁ x₁
    have hx1_u : evenPart σ u x₁ = δ * evenPart σ w x₁ := by
      simpa using congrFun hδ_eq x₁
    rw [hx1_u] at h
    have hsub : (δ ^ 2 - 1) * (evenPart σ w x₁ * evenPart σ w x₁) = 0 := by
      linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 hsub).resolve_right (mul_ne_zero hx₁ hx₁))
  obtain ⟨y₀, z₀, hyz₀⟩ := hwosq
  have ha₀_u : oddPart σ u (y₀ * z₀) ≠ 0 := by
    intro h0
    have h := hodd_mul (y₀ * z₀) (y₀ * z₀)
    rw [h0, zero_mul] at h
    exact hyz₀ (mul_self_eq_zero.1 h.symm)
  let s : ℂ := oddPart σ w (y₀ * z₀) / oddPart σ u (y₀ * z₀)
  have hs_eq : oddPart σ u = s • oddPart σ w := by
    ext x
    have h := hodd_mul x (y₀ * z₀)
    simp only [Pi.smul_apply, smul_eq_mul, s]
    calc
      oddPart σ u x = (oddPart σ u x * oddPart σ u (y₀ * z₀)) / oddPart σ u (y₀ * z₀) :=
        (mul_div_cancel_right₀ _ ha₀_u).symm
      _ = (oddPart σ w x * oddPart σ w (y₀ * z₀)) / oddPart σ u (y₀ * z₀) := by rw [h]
      _ = oddPart σ w (y₀ * z₀) / oddPart σ u (y₀ * z₀) * oddPart σ w x := by ring
  have hs2 : s ^ 2 = 1 := by
    have h := hodd_mul (y₀ * z₀) (y₀ * z₀)
    have hu_a0 : oddPart σ u (y₀ * z₀) = s * oddPart σ w (y₀ * z₀) := by
      simpa using congrFun hs_eq (y₀ * z₀)
    rw [hu_a0] at h
    have hsub : (s ^ 2 - 1) * (oddPart σ w (y₀ * z₀) * oddPart σ w (y₀ * z₀)) = 0 := by
      linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 hsub).resolve_right (mul_ne_zero hyz₀ hyz₀))
  have hs_neg_δ : s = -δ := by
    have hprod : (s - δ) * (s + δ) = 0 := by linear_combination hs2 - hδ2
    rcases mul_eq_zero.1 hprod with hpos | hneg
    · exfalso
      have hsδ : s = δ := sub_eq_zero.1 hpos
      have huw_eq : u = δ • w := by
        rw [← evenPart_add_oddPart σ u, ← evenPart_add_oddPart σ w, hδ_eq, hs_eq, hsδ, smul_add]
      exact (not_linearIndependent_pair_symm (not_linearIndependent_of_eq_smul huw_eq)) hlin
    · exact eq_neg_of_add_eq_zero_left hneg
  have hu_form : ∀ x : S, u x = δ * (evenPart σ w x - oddPart σ w x) := by
    intro x
    have h0 := congrFun (evenPart_add_oddPart σ u) x
    have he := congrFun hδ_eq x
    have ho := congrFun hs_eq x
    rw [hs_neg_δ] at ho
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 he ho
    linear_combination -h0 + he + ho
  have hw_sq_formula : ∀ x y : S,
      w (x * y) = -2 * δ * (evenPart σ w x * oddPart σ w y - oddPart σ w x * evenPart σ w y) := by
    intro x y
    have hinv_u : u (σ (x * y)) = -u (x * y) := evenPart_eq_zero_inv_apply (husq x y)
    have hwu_xy : w (x * y) = -δ * u (x * y) := by
      have h1 : u (σ (x * y)) = δ * (evenPart σ w (x * y) + oddPart σ w (x * y)) := by
        have h0 := hu_form (σ (x * y))
        rw [evenPart_inv_apply hσ w (x * y), oddPart_inv_apply hσ w (x * y)] at h0
        linear_combination h0
      have hw_xy : w (x * y) = evenPart σ w (x * y) + oddPart σ w (x * y) :=
        (congrFun (evenPart_add_oddPart σ w) (x * y)).symm
      have h1' : u (σ (x * y)) = δ * w (x * y) := by linear_combination h1 - δ * hw_xy
      linear_combination δ * hinv_u - δ * h1' - w (x * y) * hδ2
    have huxy : u (x * y) =
        2 * (evenPart σ w x * oddPart σ w y - oddPart σ w x * evenPart σ w y) := by
      have h1 := heq x (σ y)
      rw [hσ y] at h1
      have hux : u x = δ * (evenPart σ w x - oddPart σ w x) := hu_form x
      have husy : u (σ y) = δ * (evenPart σ w y + oddPart σ w y) := by
        have h0 := hu_form (σ y)
        rw [evenPart_inv_apply hσ w y, oddPart_inv_apply hσ w y] at h0
        linear_combination h0
      have hwx : w x = evenPart σ w x + oddPart σ w x :=
        (congrFun (evenPart_add_oddPart σ w) x).symm
      have hwsy : w (σ y) = evenPart σ w y - oddPart σ w y := by
        have h0 := (congrFun (evenPart_add_oddPart σ w) (σ y)).symm
        simp only [Pi.add_apply] at h0
        rw [evenPart_inv_apply hσ w y, oddPart_inv_apply hσ w y] at h0
        exact h0
      rw [hux, husy, hwx, hwsy] at h1
      linear_combination h1 +
        (evenPart σ w x - oddPart σ w x) * (evenPart σ w y + oddPart σ w y) * hδ2
    linear_combination hwu_xy - δ * huxy
  have hcross_zero : ∀ x z : S,
      oddPart σ w x * evenPart σ w z - evenPart σ w x * oddPart σ w z = 0 := by
    intro x z
    have hlhs : w ((x * x₁) * z) =
        -4 * (evenPart σ w x * oddPart σ w x₁ - oddPart σ w x * evenPart σ w x₁) *
          evenPart σ w z := by
      have h := hw_sq_formula (x * x₁) z
      rw [hwsq x x₁, (eq_oddPart_of_evenPart_eq_zero (hwsq x x₁)).symm,
        hw_sq_formula x x₁] at h
      linear_combination h -
        4 * (evenPart σ w x * oddPart σ w x₁ - oddPart σ w x * evenPart σ w x₁) *
          evenPart σ w z * hδ2
    have hrhs : w (x * (x₁ * z)) =
        4 * evenPart σ w x *
          (evenPart σ w x₁ * oddPart σ w z - oddPart σ w x₁ * evenPart σ w z) := by
      have h := hw_sq_formula x (x₁ * z)
      rw [hwsq x₁ z, (eq_oddPart_of_evenPart_eq_zero (hwsq x₁ z)).symm,
        hw_sq_formula x₁ z] at h
      linear_combination h +
        4 * evenPart σ w x *
          (evenPart σ w x₁ * oddPart σ w z - oddPart σ w x₁ * evenPart σ w z) * hδ2
    have hassoc : w ((x * x₁) * z) = w (x * (x₁ * z)) := by rw [mul_assoc]
    rw [hlhs, hrhs] at hassoc
    have h4 : (4 : ℂ) * evenPart σ w x₁ *
        (oddPart σ w x * evenPart σ w z - evenPart σ w x * oddPart σ w z) = 0 := by
      linear_combination hassoc
    exact (mul_eq_zero.1 h4).resolve_left (mul_ne_zero (by norm_num) hx₁)
  have hw0 : w (y₀ * z₀) = 0 := by
    rw [hw_sq_formula y₀ z₀]
    have h := hcross_zero y₀ z₀
    linear_combination 2 * δ * h
  have ho0 : oddPart σ w (y₀ * z₀) = 0 := by
    rw [← eq_oddPart_of_evenPart_eq_zero (hwsq y₀ z₀)]
    exact hw0
  exact hyz₀ ho0

end CosineAddParityElimination

end Papers.arxiv_2210_08133
