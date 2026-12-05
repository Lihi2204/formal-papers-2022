module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana C. Briozzo, Colin Rogers, Domingo
   A. Tarzia, "A Class of Moving Boundary Problems with a Source Term. Application of a
   Reciprocal Transformation", arXiv:2207.08907, https://arxiv.org/abs/2207.08907. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Similarity Ordinary Differential Equation and Transcendental Root Equation

This module formalizes the similarity ODE basis, Wronskian uniqueness, and the transcendental
root equation `G(γ) = F(γ)` from Section 4 of Briozzo, Rogers, and Tarzia (`arXiv:2207.08907`).

## Main declarations

* `Papers.arxiv_2207_08907.similarityBasisPhi`, `Papers.arxiv_2207_08907.similarityBasisPsi`,
  `Papers.arxiv_2207_08907.similarityProfile`,
  `Papers.arxiv_2207_08907.similarityProfile_ode_uniqueness_on`, and
  `Papers.arxiv_2207_08907.similarityProfile_ode_uniqueness` — fundamental basis and uniqueness
  for the similarity ordinary differential equation `(1 / 2) η''(ξ) + ξ η'(ξ) - η(ξ) = 0`.
* `Papers.arxiv_2207_08907.transcendentalG`, `Papers.arxiv_2207_08907.transcendentalF`,
  `Papers.arxiv_2207_08907.existsUnique_similarityRoot`,
  `Papers.arxiv_2207_08907.similarityRoot`, and
  `Papers.arxiv_2207_08907.transcendentalG_eq_transcendentalF_iff_frac` — existence and
  uniqueness of the positive root `γ ∈ (0, q / L0)` of `G(γ) = F(γ)`.
* `Papers.arxiv_2207_08907.printed_eq_4_12_iff_gamma_eq_one`,
  `Papers.arxiv_2207_08907.printed_eq_4_12_counterexample`, and
  `Papers.arxiv_2207_08907.printed_eq_4_12_counterexample_pos_Tm0` — exact characterization
  (`γ = 1`) and counterexamples (including strictly positive `Tm0 = 1 < L0 = 2`) for the printed
  rational form `(4.12)` with `q / γ` in place of `q * γ`.

## Source correspondence

* `main.tex`: Section 4, equations `\eqref{d1}`–`\eqref{d81}` and
  the following unlabeled display equation `(4.14)` (`main.tex:450–452`).

## Formalization notes

* Printed `\eqref{d8}` (equation `(4.12)`, `main.tex:444`) writes `q / γ` in the left numerator,
  whereas `\eqref{d8c}` (`main.tex:432`) and `\eqref{d81}` (`main.tex:446`) require `q * γ`
  (`printed_eq_4_12_iff_gamma_eq_one` shows the printed `q / γ` equation agrees with `\eqref{d81}`
  at the similarity root `γ` if and only if `γ = 1`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_08907

open Set Filter
open scoped Topology

/-! ### Similarity ODE and fundamental basis -/

/-- First fundamental solution `φ(ξ) = exp (-ξ^2) + √π * ξ * erf ξ` of the similarity ODE. -/
def similarityBasisPhi (ξ : ℝ) : ℝ :=
  Real.exp (-ξ ^ 2) + Real.sqrt Real.pi * ξ * TauCeti.Real.erf ξ

theorem similarityBasisPhi_def (ξ : ℝ) :
    similarityBasisPhi ξ =
      Real.exp (-ξ ^ 2) + Real.sqrt Real.pi * ξ * TauCeti.Real.erf ξ := rfl

/-- Second fundamental solution `ψ(ξ) = ξ` of the similarity ODE. -/
def similarityBasisPsi (ξ : ℝ) : ℝ := ξ

theorem similarityBasisPsi_def (ξ : ℝ) : similarityBasisPsi ξ = ξ := rfl

/-- General linear combination `η(ξ) = A * φ(ξ) + B * ψ(ξ)` of the similarity basis functions. -/
def similarityProfile (A B ξ : ℝ) : ℝ :=
  A * similarityBasisPhi ξ + B * similarityBasisPsi ξ

theorem similarityProfile_def (A B ξ : ℝ) :
    similarityProfile A B ξ = A * similarityBasisPhi ξ + B * similarityBasisPsi ξ := rfl

@[simp]
theorem similarityBasisPhi_zero : similarityBasisPhi 0 = 1 := by
  simp [similarityBasisPhi]

@[simp]
theorem similarityBasisPsi_zero : similarityBasisPsi 0 = 0 := rfl

@[simp]
theorem similarityProfile_zero (A B : ℝ) : similarityProfile A B 0 = A := by
  simp [similarityProfile]

/-- First derivative `φ'(ξ) = √π * erf ξ` of the first similarity basis function. -/
theorem hasDerivAt_similarityBasisPhi (ξ : ℝ) :
    HasDerivAt similarityBasisPhi (Real.sqrt Real.pi * TauCeti.Real.erf ξ) ξ := by
  have hsq : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-2 * ξ) ξ :=
    (hasDerivAt_pow 2 ξ).fun_neg.congr_deriv (by ring)
  have h1 := (Real.hasDerivAt_exp (-ξ ^ 2)).comp ξ hsq
  have hl : HasDerivAt (fun x : ℝ ↦ Real.sqrt Real.pi * x) (Real.sqrt Real.pi) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (Real.sqrt Real.pi)
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.sqrt Real.pi * x * TauCeti.Real.erf x)
      (Real.sqrt Real.pi * TauCeti.Real.erf ξ +
        Real.sqrt Real.pi * ξ * (2 / Real.sqrt Real.pi * Real.exp (-ξ ^ 2))) ξ :=
    hl.fun_mul (TauCeti.Real.hasDerivAt_erf ξ)
  have hπ : Real.sqrt Real.pi ≠ 0 := by positivity
  exact (h1.fun_add h2).congr_deriv (by field_simp; ring)

theorem deriv_similarityBasisPhi (ξ : ℝ) :
    deriv similarityBasisPhi ξ = Real.sqrt Real.pi * TauCeti.Real.erf ξ :=
  (hasDerivAt_similarityBasisPhi ξ).deriv

/-- Second derivative `φ''(ξ) = 2 * exp (-ξ^2)` of the first similarity basis function. -/
theorem hasDerivAt_deriv_similarityBasisPhi (ξ : ℝ) :
    HasDerivAt (deriv similarityBasisPhi) (2 * Real.exp (-ξ ^ 2)) ξ := by
  have heq : deriv similarityBasisPhi = fun x ↦ Real.sqrt Real.pi * TauCeti.Real.erf x :=
    funext deriv_similarityBasisPhi
  rw [heq]
  have hπ : Real.sqrt Real.pi ≠ 0 := by positivity
  exact ((TauCeti.Real.hasDerivAt_erf ξ).const_mul (Real.sqrt Real.pi)).congr_deriv (by field_simp)

theorem deriv_deriv_similarityBasisPhi (ξ : ℝ) :
    deriv (deriv similarityBasisPhi) ξ = 2 * Real.exp (-ξ ^ 2) :=
  (hasDerivAt_deriv_similarityBasisPhi ξ).deriv

/-- The first basis function `φ` solves `(1 / 2) φ''(ξ) + ξ φ'(ξ) - φ(ξ) = 0`. -/
theorem similarityBasisPhi_ode (ξ : ℝ) :
    (1 / 2) * deriv (deriv similarityBasisPhi) ξ +
      ξ * deriv similarityBasisPhi ξ - similarityBasisPhi ξ = 0 := by
  rw [deriv_deriv_similarityBasisPhi, deriv_similarityBasisPhi]
  simp only [similarityBasisPhi]
  ring

/-- The second basis function `ψ(ξ) = ξ` solves `(1 / 2) ψ''(ξ) + ξ ψ'(ξ) - ψ(ξ) = 0`. -/
theorem similarityBasisPsi_ode (ξ : ℝ) :
    (1 / 2) * deriv (deriv similarityBasisPsi) ξ +
      ξ * deriv similarityBasisPsi ξ - similarityBasisPsi ξ = 0 := by
  have h1 : deriv similarityBasisPsi = fun _ : ℝ ↦ (1 : ℝ) :=
    funext fun x ↦ (hasDerivAt_id x).deriv
  rw [h1]
  simp [similarityBasisPsi]

/-- First derivative of the general similarity profile `A * φ(ξ) + B * ψ(ξ)`. -/
theorem hasDerivAt_similarityProfile (A B ξ : ℝ) :
    HasDerivAt (similarityProfile A B)
      (A * (Real.sqrt Real.pi * TauCeti.Real.erf ξ) + B) ξ := by
  have h1 := (hasDerivAt_similarityBasisPhi ξ).const_mul A
  have h2 : HasDerivAt (fun x : ℝ ↦ B * similarityBasisPsi x) B ξ := by
    simpa [similarityBasisPsi] using (hasDerivAt_id ξ).const_mul B
  exact h1.fun_add h2

theorem deriv_similarityProfile (A B ξ : ℝ) :
    deriv (similarityProfile A B) ξ = A * (Real.sqrt Real.pi * TauCeti.Real.erf ξ) + B :=
  (hasDerivAt_similarityProfile A B ξ).deriv

@[simp]
theorem deriv_similarityProfile_zero (A B : ℝ) :
    deriv (similarityProfile A B) 0 = B := by
  simp [deriv_similarityProfile]

/-- Second derivative of the general similarity profile `A * φ(ξ) + B * ψ(ξ)`. -/
theorem hasDerivAt_deriv_similarityProfile (A B ξ : ℝ) :
    HasDerivAt (deriv (similarityProfile A B)) (A * (2 * Real.exp (-ξ ^ 2))) ξ := by
  have heq : deriv (similarityProfile A B) =
      fun x ↦ A * (Real.sqrt Real.pi * TauCeti.Real.erf x) + B :=
    funext (deriv_similarityProfile A B)
  rw [heq]
  have hπ : Real.sqrt Real.pi ≠ 0 := by positivity
  refine ((((TauCeti.Real.hasDerivAt_erf ξ).const_mul (Real.sqrt Real.pi)).const_mul A).add_const
    B).congr_deriv ?_
  calc
    A * (Real.sqrt Real.pi * (2 / Real.sqrt Real.pi * Real.exp (-ξ ^ 2)))
        = A * (Real.sqrt Real.pi * (2 / Real.sqrt Real.pi) * Real.exp (-ξ ^ 2)) := by ring
    _ = A * (2 * Real.exp (-ξ ^ 2)) := by rw [mul_div_cancel₀ _ hπ]

theorem deriv_deriv_similarityProfile (A B ξ : ℝ) :
    deriv (deriv (similarityProfile A B)) ξ = A * (2 * Real.exp (-ξ ^ 2)) :=
  (hasDerivAt_deriv_similarityProfile A B ξ).deriv

/-- Every linear combination `A * φ + B * ψ` satisfies the similarity ODE. -/
theorem similarityProfile_ode (A B ξ : ℝ) :
    (1 / 2) * deriv (deriv (similarityProfile A B)) ξ +
      ξ * deriv (similarityProfile A B) ξ - similarityProfile A B ξ = 0 := by
  rw [deriv_deriv_similarityProfile, deriv_similarityProfile]
  simp only [similarityProfile, similarityBasisPhi, similarityBasisPsi]
  ring

private lemma wronskian_exp_deriv_zero {η f : ℝ → ℝ} {ξ : ℝ}
    (hη : HasDerivAt η (deriv η ξ) ξ)
    (hη' : HasDerivAt (deriv η) (deriv (deriv η) ξ) ξ)
    (hf : HasDerivAt f (deriv f ξ) ξ)
    (hf' : HasDerivAt (deriv f) (deriv (deriv f) ξ) ξ)
    (hodeη : (1 / 2) * deriv (deriv η) ξ + ξ * deriv η ξ - η ξ = 0)
    (hodef : (1 / 2) * deriv (deriv f) ξ + ξ * deriv f ξ - f ξ = 0) :
    deriv (fun x ↦ (deriv η x * f x - η x * deriv f x) * Real.exp (x ^ 2)) ξ = 0 := by
  have h1 : HasDerivAt (fun x ↦ deriv η x * f x - η x * deriv f x)
      (deriv (deriv η) ξ * f ξ + deriv η ξ * deriv f ξ -
        (deriv η ξ * deriv f ξ + η ξ * deriv (deriv f) ξ)) ξ :=
    (hη'.fun_mul hf).fun_sub (hη.fun_mul hf')
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ξ) ξ := by simpa using hasDerivAt_pow 2 ξ
  have h2 := (Real.hasDerivAt_exp (ξ ^ 2)).comp ξ hsq
  have hd2 := (h1.fun_mul h2).deriv
  dsimp only [Function.comp] at hd2
  rw [hd2]
  have hη2 : deriv (deriv η) ξ = 2 * η ξ - 2 * ξ * deriv η ξ := by linarith
  have hf2 : deriv (deriv f) ξ = 2 * f ξ - 2 * ξ * deriv f ξ := by linarith
  rw [hη2, hf2]
  ring

private lemma eq_at_zero_of_deriv_eq_zero_on {g : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hg_cont : ContinuousOn g (Icc 0 b))
    (hg_diff : DifferentiableOn ℝ g (Ioo 0 b))
    (hderiv : ∀ x ∈ Ioo 0 b, deriv g x = 0)
    {ξ : ℝ} (hξ : ξ ∈ Icc 0 b) :
    g ξ = g 0 := by
  rcases eq_or_lt_of_le hξ.1 with rfl | hpos
  · rfl
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hpos
      (hg_cont.mono
        (by rw [← max_eq_left hb.le]; exact Icc_subset_Icc_right (le_max_of_le_left hξ.2)))
      (hg_diff.mono (Ioo_subset_Ioo_right hξ.2))
    have hc_mem : c ∈ Ioo 0 b := ⟨hc.1, hc.2.trans_le hξ.2⟩
    rw [hderiv c hc_mem] at hslope
    have hne : ξ - 0 ≠ 0 := sub_ne_zero.mpr hpos.ne'
    have hsub : g ξ - g 0 = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
    linarith

/-- Uniqueness on `[0, b]` for solutions of the similarity ODE with given initial data at `0`. -/
theorem similarityProfile_ode_uniqueness_on {η : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hη_cont : ContinuousOn η (Icc 0 b))
    (hη_diff : DifferentiableOn ℝ η (Ioo 0 b))
    (hη'_cont : ContinuousOn (deriv η) (Icc 0 b))
    (hη'_diff : DifferentiableOn ℝ (deriv η) (Ioo 0 b))
    (hode : ∀ ξ ∈ Ioo 0 b,
      (1 / 2) * deriv (deriv η) ξ + ξ * deriv η ξ - η ξ = 0) :
    ∀ ξ ∈ Icc 0 b, η ξ = similarityProfile (η 0) (deriv η 0) ξ := by
  have hφ : Differentiable ℝ similarityBasisPhi :=
    fun x ↦ (hasDerivAt_similarityBasisPhi x).differentiableAt
  have hφ' : Differentiable ℝ (deriv similarityBasisPhi) :=
    fun x ↦ (hasDerivAt_deriv_similarityBasisPhi x).differentiableAt
  have hψ : Differentiable ℝ similarityBasisPsi := differentiable_id
  have hψ_deriv : ∀ x : ℝ, deriv similarityBasisPsi x = 1 :=
    fun x ↦ (hasDerivAt_id x).deriv
  have hψ' : Differentiable ℝ (deriv similarityBasisPsi) := by
    have heq : deriv similarityBasisPsi = fun _ : ℝ ↦ (1 : ℝ) := funext hψ_deriv
    rw [heq]
    exact differentiable_const 1
  have hexp_cont : ContinuousOn (fun x : ℝ ↦ Real.exp (x ^ 2)) (Icc 0 b) :=
    (Real.continuous_exp.comp (continuous_pow 2)).continuousOn
  have hexp_diff : DifferentiableOn ℝ (fun x : ℝ ↦ Real.exp (x ^ 2)) (Ioo 0 b) :=
    (Real.differentiable_exp.comp (differentiable_pow 2)).differentiableOn
  let g₁ : ℝ → ℝ := fun x ↦
    (deriv η x * similarityBasisPhi x - η x * deriv similarityBasisPhi x) * Real.exp (x ^ 2)
  let g₂ : ℝ → ℝ := fun x ↦
    (deriv η x * similarityBasisPsi x - η x * deriv similarityBasisPsi x) * Real.exp (x ^ 2)
  have hg₁_cont : ContinuousOn g₁ (Icc 0 b) :=
    ((hη'_cont.mul hφ.continuous.continuousOn).sub
      (hη_cont.mul hφ'.continuous.continuousOn)).mul hexp_cont
  have hg₁_diff : DifferentiableOn ℝ g₁ (Ioo 0 b) :=
    ((hη'_diff.mul hφ.differentiableOn).sub
      (hη_diff.mul hφ'.differentiableOn)).mul hexp_diff
  have hg₂_cont : ContinuousOn g₂ (Icc 0 b) :=
    ((hη'_cont.mul hψ.continuous.continuousOn).sub
      (hη_cont.mul hψ'.continuous.continuousOn)).mul hexp_cont
  have hg₂_diff : DifferentiableOn ℝ g₂ (Ioo 0 b) :=
    ((hη'_diff.mul hψ.differentiableOn).sub
      (hη_diff.mul hψ'.differentiableOn)).mul hexp_diff
  have hg₁_const : ∀ ξ ∈ Icc 0 b, g₁ ξ = deriv η 0 := fun ξ hξ ↦ by
    have h0 := eq_at_zero_of_deriv_eq_zero_on hb hg₁_cont hg₁_diff
      (fun x hx ↦ wronskian_exp_deriv_zero
        (hη_diff.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
        (hη'_diff.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
        (hφ x).hasDerivAt (hφ' x).hasDerivAt
        (hode x hx) (similarityBasisPhi_ode x)) hξ
    simpa [g₁, deriv_similarityBasisPhi] using h0
  have hg₂_const : ∀ ξ ∈ Icc 0 b, g₂ ξ = -η 0 := fun ξ hξ ↦ by
    have h0 := eq_at_zero_of_deriv_eq_zero_on hb hg₂_cont hg₂_diff
      (fun x hx ↦ wronskian_exp_deriv_zero
        (hη_diff.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
        (hη'_diff.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
        (hψ x).hasDerivAt (hψ' x).hasDerivAt
        (hode x hx) (similarityBasisPsi_ode x)) hξ
    simpa [g₂, similarityBasisPsi, hψ_deriv 0] using h0
  intro ξ hξ
  have h1 := hg₁_const ξ hξ
  have h2 := hg₂_const ξ hξ
  have hexp_mul : Real.exp (-ξ ^ 2) * Real.exp (ξ ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hcomb : similarityBasisPhi ξ * g₂ ξ - similarityBasisPsi ξ * g₁ ξ =
      similarityBasisPhi ξ * (-η 0) - similarityBasisPsi ξ * deriv η 0 := by
    rw [h1, h2]
  dsimp [g₁, g₂] at hcomb
  rw [deriv_similarityBasisPhi, hψ_deriv ξ] at hcomb
  simp only [similarityBasisPhi, similarityBasisPsi] at hcomb
  have hcomb' : -η ξ * (Real.exp (-ξ ^ 2) * Real.exp (ξ ^ 2)) =
      -(η 0 * Real.exp (-ξ ^ 2) +
        η 0 * Real.sqrt Real.pi * ξ * TauCeti.Real.erf ξ + deriv η 0 * ξ) := by
    linear_combination hcomb
  rw [hexp_mul] at hcomb'
  simp only [similarityProfile, similarityBasisPhi, similarityBasisPsi]
  linarith

/-- Global uniqueness for twice-differentiable solutions of the similarity ODE. -/
theorem similarityProfile_ode_uniqueness {η : ℝ → ℝ}
    (hη : Differentiable ℝ η) (hη' : Differentiable ℝ (deriv η))
    (hode : ∀ ξ : ℝ, (1 / 2) * deriv (deriv η) ξ + ξ * deriv η ξ - η ξ = 0) :
    η = similarityProfile (η 0) (deriv η 0) := by
  ext ξ
  rcases le_total 0 ξ with hξ | hξ
  · exact similarityProfile_ode_uniqueness_on (by positivity : 0 < ξ + 1)
      hη.continuous.continuousOn hη.differentiableOn
      hη'.continuous.continuousOn hη'.differentiableOn
      (fun x _ ↦ hode x) ξ ⟨hξ, by linarith⟩
  · let ηn : ℝ → ℝ := fun x ↦ η (-x)
    have hηn_deriv : deriv ηn = fun x ↦ -deriv η (-x) := by
      ext x
      exact (((hη (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).congr_deriv (by simp)).deriv
    have hηn : Differentiable ℝ ηn := hη.comp differentiable_neg
    have hηn' : Differentiable ℝ (deriv ηn) := by
      rw [hηn_deriv]
      exact (hη'.comp differentiable_neg).neg
    have hoden : ∀ x : ℝ, (1 / 2) * deriv (deriv ηn) x + x * deriv ηn x - ηn x = 0 := by
      intro x
      have hd2 : deriv (deriv ηn) x = deriv (deriv η) (-x) := by
        rw [hηn_deriv]
        exact ((((hη' (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).neg).congr_deriv
          (by simp)).deriv
      rw [hd2, hηn_deriv]
      dsimp [ηn]
      have hx := hode (-x)
      linarith
    have hval := similarityProfile_ode_uniqueness_on (by linarith : 0 < -ξ + 1)
      hηn.continuous.continuousOn hηn.differentiableOn
      hηn'.continuous.continuousOn hηn'.differentiableOn
      (fun x _ ↦ hoden x) (-ξ) ⟨by linarith, by linarith⟩
    have h0 : ηn 0 = η 0 := by simp [ηn]
    have hd0 : deriv ηn 0 = -deriv η 0 := by simp [hηn_deriv]
    have hneg : ηn (-ξ) = η ξ := by simp [ηn]
    rw [hneg, h0, hd0] at hval
    rw [hval]
    simp only [similarityProfile, similarityBasisPhi, similarityBasisPsi, TauCeti.Real.erf_neg]
    ring

/-! ### Transcendental root equation `G(γ) = F(γ)` -/

/-- Left-hand affine function `G(x) = q - L0 * x` in the transcendental equation for `γ`. -/
def transcendentalG (q L0 x : ℝ) : ℝ := q - L0 * x

theorem transcendentalG_def (q L0 x : ℝ) : transcendentalG q L0 x = q - L0 * x := rfl

/-- Right-hand transcendental function `F(x) = (Tm0 / 2 + L0 * x^2) * exp (x^2) * √π * erf x`. -/
def transcendentalF (L0 Tm0 x : ℝ) : ℝ :=
  (Tm0 / 2 + L0 * x ^ 2) * Real.exp (x ^ 2) * Real.sqrt Real.pi * TauCeti.Real.erf x

theorem transcendentalF_def (L0 Tm0 x : ℝ) :
    transcendentalF L0 Tm0 x =
      (Tm0 / 2 + L0 * x ^ 2) * Real.exp (x ^ 2) * Real.sqrt Real.pi * TauCeti.Real.erf x := rfl

@[simp]
theorem transcendentalG_zero (q L0 : ℝ) : transcendentalG q L0 0 = q := by
  simp [transcendentalG]

@[simp]
theorem transcendentalG_at_div (q : ℝ) {L0 : ℝ} (hL0 : L0 ≠ 0) :
    transcendentalG q L0 (q / L0) = 0 := by
  simp [transcendentalG, mul_div_cancel₀ q hL0]

@[simp]
theorem transcendentalF_zero (L0 Tm0 : ℝ) : transcendentalF L0 Tm0 0 = 0 := by
  simp [transcendentalF]

theorem transcendentalF_pos {L0 Tm0 x : ℝ} (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) (hx : 0 < x) :
    0 < transcendentalF L0 Tm0 x := by
  have h1 : 0 < Tm0 / 2 + L0 * x ^ 2 := by positivity
  have h2 : 0 < Real.exp (x ^ 2) := Real.exp_pos _
  have h3 : 0 < Real.sqrt Real.pi := by positivity
  have h4 : 0 < TauCeti.Real.erf x := TauCeti.Real.erf_pos hx
  exact mul_pos (mul_pos (mul_pos h1 h2) h3) h4

theorem transcendentalG_strictAnti (q : ℝ) {L0 : ℝ} (hL0 : 0 < L0) :
    StrictAnti (transcendentalG q L0) := by
  intro x y hxy
  simp only [transcendentalG]
  nlinarith

theorem transcendentalF_strictMonoOn {L0 Tm0 : ℝ} (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) :
    StrictMonoOn (transcendentalF L0 Tm0) (Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [transcendentalF_zero]
    exact transcendentalF_pos hL0 hTm0 hxy
  · have hypos : 0 < y := hxpos.trans hxy
    have hsq : x ^ 2 < y ^ 2 := by nlinarith
    have h1 : Tm0 / 2 + L0 * x ^ 2 < Tm0 / 2 + L0 * y ^ 2 := by nlinarith
    have h2 : Real.exp (x ^ 2) < Real.exp (y ^ 2) := Real.exp_lt_exp.mpr hsq
    have h3 : TauCeti.Real.erf x < TauCeti.Real.erf y := TauCeti.Real.strictMono_erf hxy
    have h1pos : 0 < Tm0 / 2 + L0 * x ^ 2 := by positivity
    have h2pos : 0 < Real.exp (x ^ 2) := Real.exp_pos _
    have h3pos : 0 < TauCeti.Real.erf x := TauCeti.Real.erf_pos hxpos
    have hπ : 0 < Real.sqrt Real.pi := by positivity
    have ha : (Tm0 / 2 + L0 * x ^ 2) * Real.exp (x ^ 2) <
        (Tm0 / 2 + L0 * y ^ 2) * Real.exp (y ^ 2) :=
      mul_lt_mul'' h1 h2 h1pos.le h2pos.le
    have hb : (Tm0 / 2 + L0 * x ^ 2) * Real.exp (x ^ 2) * Real.sqrt Real.pi <
        (Tm0 / 2 + L0 * y ^ 2) * Real.exp (y ^ 2) * Real.sqrt Real.pi :=
      mul_lt_mul_of_pos_right ha hπ
    exact mul_lt_mul'' hb h3 (mul_pos (mul_pos h1pos h2pos) hπ).le h3pos.le

private lemma sub_GF_strictMonoOn {q L0 Tm0 : ℝ} (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) :
    StrictMonoOn (fun x ↦ transcendentalF L0 Tm0 x - transcendentalG q L0 x) (Ici 0) := by
  intro x hx y hy hxy
  have hF := transcendentalF_strictMonoOn hL0 hTm0 hx hy hxy
  have hG := transcendentalG_strictAnti q hL0 hxy
  linarith

/-- Existence and uniqueness of the root `γ ∈ (0, q / L0)` of `G(γ) = F(γ)`. -/
theorem existsUnique_similarityRoot {q L0 Tm0 : ℝ} (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) :
    ∃! γ, 0 < γ ∧ γ < q / L0 ∧ transcendentalG q L0 γ = transcendentalF L0 Tm0 γ := by
  let h : ℝ → ℝ := fun x ↦ transcendentalF L0 Tm0 x - transcendentalG q L0 x
  have hh_cont : Continuous h := by
    unfold h transcendentalF transcendentalG
    fun_prop
  have hdiv_pos : 0 < q / L0 := div_pos hq hL0
  have hh0 : h 0 = -q := by simp [h]
  have hh1 : h (q / L0) = transcendentalF L0 Tm0 (q / L0) := by
    simp [h, transcendentalG_at_div q hL0.ne']
  have h0_mem : (0 : ℝ) ∈ Icc (h 0) (h (q / L0)) := by
    rw [hh0, hh1]
    exact ⟨by linarith, (transcendentalF_pos hL0 hTm0 hdiv_pos).le⟩
  obtain ⟨γ, hγ_mem, hγ_eq⟩ :=
    intermediate_value_Icc hdiv_pos.le hh_cont.continuousOn h0_mem
  have hγ_ne0 : γ ≠ 0 := by
    intro h0
    rw [h0, hh0] at hγ_eq
    linarith
  have hγ_ne1 : γ ≠ q / L0 := by
    intro h1
    rw [h1, hh1] at hγ_eq
    linarith [transcendentalF_pos hL0 hTm0 hdiv_pos]
  have hγ_pos : 0 < γ := lt_of_le_of_ne hγ_mem.1 (Ne.symm hγ_ne0)
  have hγ_lt : γ < q / L0 := lt_of_le_of_ne hγ_mem.2 hγ_ne1
  have hGF : transcendentalG q L0 γ = transcendentalF L0 Tm0 γ := by
    dsimp [h] at hγ_eq
    linarith
  refine ⟨γ, ⟨hγ_pos, hγ_lt, hGF⟩, ?_⟩
  intro γ' ⟨hγ'_pos, _, hGF'⟩
  have hh_mono : StrictMonoOn h (Ici 0) := sub_GF_strictMonoOn hL0 hTm0
  have heq_h : h γ' = h γ := by
    dsimp [h]
    linarith
  exact hh_mono.injOn hγ'_pos.le hγ_pos.le heq_h

/-- The unique similarity root `γ ∈ (0, q / L0)` satisfying `G(γ) = F(γ)`. -/
def similarityRoot {q L0 Tm0 : ℝ} (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) : ℝ :=
  Classical.choose (existsUnique_similarityRoot hq hL0 hTm0).exists

theorem similarityRoot_pos {q L0 Tm0 : ℝ} (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) :
    0 < similarityRoot hq hL0 hTm0 :=
  (Classical.choose_spec (existsUnique_similarityRoot hq hL0 hTm0).exists).1

theorem similarityRoot_lt {q L0 Tm0 : ℝ} (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) :
    similarityRoot hq hL0 hTm0 < q / L0 :=
  (Classical.choose_spec (existsUnique_similarityRoot hq hL0 hTm0).exists).2.1

theorem similarityRoot_eq {q L0 Tm0 : ℝ} (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) :
    transcendentalG q L0 (similarityRoot hq hL0 hTm0) =
      transcendentalF L0 Tm0 (similarityRoot hq hL0 hTm0) :=
  (Classical.choose_spec (existsUnique_similarityRoot hq hL0 hTm0).exists).2.2

theorem similarityRoot_unique {q L0 Tm0 γ : ℝ} (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0)
    (hγ : 0 < γ) (heq : transcendentalG q L0 γ = transcendentalF L0 Tm0 γ) :
    γ = similarityRoot hq hL0 hTm0 := by
  have hh_mono : StrictMonoOn
      (fun x ↦ transcendentalF L0 Tm0 x - transcendentalG q L0 x) (Ici 0) :=
    sub_GF_strictMonoOn hL0 hTm0
  apply hh_mono.injOn hγ.le (similarityRoot_pos hq hL0 hTm0).le
  dsimp only
  rw [heq, similarityRoot_eq hq hL0 hTm0]
  ring

/-- Corrected rational equivalence for the transcendental equation `G(γ) = F(γ)` when `γ > 0`. -/
theorem transcendentalG_eq_transcendentalF_iff_frac {q L0 Tm0 γ : ℝ} (hγ : 0 < γ) :
    transcendentalG q L0 γ = transcendentalF L0 Tm0 γ ↔
      (Tm0 / 2 + q * γ) /
          (Real.exp (-γ ^ 2) + Real.sqrt Real.pi * γ * TauCeti.Real.erf γ) =
        (-γ * L0 + q) / (Real.sqrt Real.pi * TauCeti.Real.erf γ) := by
  have herf : 0 < TauCeti.Real.erf γ := TauCeti.Real.erf_pos hγ
  have hπ : 0 < Real.sqrt Real.pi := by positivity
  have hd1 : Real.sqrt Real.pi * TauCeti.Real.erf γ ≠ 0 := by positivity
  have hd2 : Real.exp (-γ ^ 2) + Real.sqrt Real.pi * γ * TauCeti.Real.erf γ ≠ 0 := by positivity
  have hexp : Real.exp (-γ ^ 2) * Real.exp (γ ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_ne : Real.exp (-γ ^ 2) ≠ 0 := Real.exp_ne_zero _
  rw [div_eq_div_iff hd2 hd1]
  simp only [transcendentalG, transcendentalF]
  have hdiff : (Tm0 / 2 + q * γ) * (Real.sqrt Real.pi * TauCeti.Real.erf γ) -
      (-γ * L0 + q) * (Real.exp (-γ ^ 2) + Real.sqrt Real.pi * γ * TauCeti.Real.erf γ) =
      (Tm0 / 2 + L0 * γ ^ 2) * Real.sqrt Real.pi * TauCeti.Real.erf γ -
        Real.exp (-γ ^ 2) * (q - L0 * γ) := by ring
  constructor
  · intro h
    have hmul := congrArg (fun z ↦ Real.exp (-γ ^ 2) * z) h
    have h1 : Real.exp (-γ ^ 2) *
        ((Tm0 / 2 + L0 * γ ^ 2) * Real.exp (γ ^ 2) * Real.sqrt Real.pi * TauCeti.Real.erf γ) =
        (Real.exp (-γ ^ 2) * Real.exp (γ ^ 2)) *
          ((Tm0 / 2 + L0 * γ ^ 2) * Real.sqrt Real.pi * TauCeti.Real.erf γ) := by ring
    rw [h1, hexp, one_mul] at hmul
    linarith
  · intro h
    apply mul_left_cancel₀ hexp_ne
    have h1 : Real.exp (-γ ^ 2) *
        ((Tm0 / 2 + L0 * γ ^ 2) * Real.exp (γ ^ 2) * Real.sqrt Real.pi * TauCeti.Real.erf γ) =
        (Real.exp (-γ ^ 2) * Real.exp (γ ^ 2)) *
          ((Tm0 / 2 + L0 * γ ^ 2) * Real.sqrt Real.pi * TauCeti.Real.erf γ) := by ring
    rw [h1, hexp, one_mul]
    linarith

/-! ### Printed equation (4.12) characterization and counterexamples -/

/-- For `γ = similarityRoot hq hL0 hTm0`, the literal printed rational equation `(4.12)`
(`main.tex:444`) with `q / γ` in the left numerator holds if and only if `γ = 1`. -/
theorem printed_eq_4_12_iff_gamma_eq_one {q L0 Tm0 : ℝ}
    (hq : 0 < q) (hL0 : 0 < L0) (hTm0 : 0 ≤ Tm0) :
    let γ := similarityRoot hq hL0 hTm0;
    (Tm0 / 2 + q / γ) /
        (Real.exp (-γ ^ 2) + Real.sqrt Real.pi * γ * TauCeti.Real.erf γ) =
      (-γ * L0 + q) / (Real.sqrt Real.pi * TauCeti.Real.erf γ) ↔ γ = 1 := by
  intro γ
  have hγ : 0 < γ := similarityRoot_pos hq hL0 hTm0
  have heq : transcendentalG q L0 γ = transcendentalF L0 Tm0 γ :=
    similarityRoot_eq hq hL0 hTm0
  have htrue := (transcendentalG_eq_transcendentalF_iff_frac hγ).mp heq
  have hd : Real.exp (-γ ^ 2) + Real.sqrt Real.pi * γ * TauCeti.Real.erf γ ≠ 0 := by
    have herf : 0 < TauCeti.Real.erf γ := TauCeti.Real.erf_pos hγ
    have hπ : 0 < Real.sqrt Real.pi := by positivity
    positivity
  constructor
  · intro hprinted
    have hdiv_eq :
        (Tm0 / 2 + q / γ) /
            (Real.exp (-γ ^ 2) + Real.sqrt Real.pi * γ * TauCeti.Real.erf γ) =
          (Tm0 / 2 + q * γ) /
            (Real.exp (-γ ^ 2) + Real.sqrt Real.pi * γ * TauCeti.Real.erf γ) :=
      hprinted.trans htrue.symm
    have hnum : Tm0 / 2 + q / γ = Tm0 / 2 + q * γ := (div_left_inj₀ hd).mp hdiv_eq
    have hq_eq : q / γ = q * γ := by linarith
    have hmul : q * γ ^ 2 = q := by
      have h' := congrArg (fun z ↦ z * γ) hq_eq
      rw [div_mul_cancel₀ _ hγ.ne'] at h'
      linarith
    have hγ_sq : γ ^ 2 = 1 := mul_left_cancel₀ hq.ne' (by linarith)
    exact (sq_eq_one_iff.mp hγ_sq).resolve_right (by linarith)
  · intro h1
    have hq_eq : q / γ = q * γ := by rw [h1, div_one, mul_one]
    rw [hq_eq]
    exact htrue

/-- Counterexample showing that replacing `q * γ` by `q / γ` in the rational equation `(4.12)`
(`main.tex:444`) for `γ` yields an inequivalent equation. -/
theorem printed_eq_4_12_counterexample :
    let γ := similarityRoot (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) le_rfl;
    transcendentalG 1 2 γ = transcendentalF 2 0 γ ∧
      (0 / 2 + 1 / γ) /
          (Real.exp (-γ ^ 2) + Real.sqrt Real.pi * γ * TauCeti.Real.erf γ) ≠
        (-γ * 2 + 1) / (Real.sqrt Real.pi * TauCeti.Real.erf γ) := by
  intro γ
  have hγ : 0 < γ := similarityRoot_pos (by norm_num) (by norm_num) le_rfl
  have hγ_lt : γ < 1 / 2 := similarityRoot_lt (by norm_num) (by norm_num) le_rfl
  have heq : transcendentalG 1 2 γ = transcendentalF 2 0 γ :=
    similarityRoot_eq (by norm_num) (by norm_num) le_rfl
  refine ⟨heq, ?_⟩
  intro hbad
  have htrue := (transcendentalG_eq_transcendentalF_iff_frac hγ).mp heq
  have hd : Real.exp (-γ ^ 2) + Real.sqrt Real.pi * γ * TauCeti.Real.erf γ ≠ 0 := by
    have herf : 0 < TauCeti.Real.erf γ := TauCeti.Real.erf_pos hγ
    have hπ : 0 < Real.sqrt Real.pi := by positivity
    positivity
  have hnum : 0 / 2 + 1 / γ = 0 / 2 + 1 * γ := by
    have hdiv_eq : (0 / 2 + 1 / γ) /
        (Real.exp (-γ ^ 2) + Real.sqrt Real.pi * γ * TauCeti.Real.erf γ) =
        (0 / 2 + 1 * γ) /
          (Real.exp (-γ ^ 2) + Real.sqrt Real.pi * γ * TauCeti.Real.erf γ) :=
      hbad.trans htrue.symm
    exact (div_left_inj₀ hd).mp hdiv_eq
  have hγ_sq : γ ^ 2 = 1 := by
    have h1 : 1 / γ = γ := by linarith
    have h2 := congrArg (fun z ↦ z * γ) h1
    rw [div_mul_cancel₀ _ hγ.ne'] at h2
    linarith
  nlinarith

/-- Counterexample at `(q, L0, Tm0) = (1, 2, 1)` (with strictly positive `Tm0 = 1 < L0 = 2`):
the similarity root satisfies `γ ∈ (0, 1 / 2)` (hence `γ ≠ 1`), so `G(γ) = F(γ)` holds while the
printed rational equation `(4.12)` (`main.tex:444`) with `q / γ` fails. -/
theorem printed_eq_4_12_counterexample_pos_Tm0 :
    let γ :=
      similarityRoot (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (0 : ℝ) ≤ 1);
    0 < γ ∧ γ < 1 / 2 ∧
      transcendentalG 1 2 γ = transcendentalF 2 1 γ ∧
        (1 / 2 + 1 / γ) /
            (Real.exp (-γ ^ 2) + Real.sqrt Real.pi * γ * TauCeti.Real.erf γ) ≠
          (-γ * 2 + 1) / (Real.sqrt Real.pi * TauCeti.Real.erf γ) := by
  intro γ
  have hq : (0 : ℝ) < 1 := by norm_num
  have hL0 : (0 : ℝ) < 2 := by norm_num
  have hTm0 : (0 : ℝ) ≤ 1 := by norm_num
  have hγ : 0 < γ := similarityRoot_pos hq hL0 hTm0
  have hγ_lt : γ < 1 / 2 := similarityRoot_lt hq hL0 hTm0
  have heq : transcendentalG 1 2 γ = transcendentalF 2 1 γ := similarityRoot_eq hq hL0 hTm0
  refine ⟨hγ, hγ_lt, heq, ?_⟩
  intro hbad
  have hγ1 : γ = 1 := (printed_eq_4_12_iff_gamma_eq_one hq hL0 hTm0).mp hbad
  linarith

end Papers.arxiv_2207_08907
