module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalfa Douak, Pascal Maroni, "On a new
   class of 2-orthogonal polynomials, II_The integral representations", arXiv:2212.11949,
   https://arxiv.org/abs/2212.11949. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_11949.IntegralFunctionals

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Starlike Contour Reduction for `(S₂)` and Integration-by-Parts Reductions for `(S₃)`

This module formalizes the 3-ray complex starlike contour reduction for System `(S₂)` (Airy-type
Stokes rays, Section 4, lines 650–651 / Subcase I.2) and the real-axis integration-by-parts
reductions for System `(S₃)` (Situations 1c and 2c, equations (4.17)–(4.20) and (4.28)–(4.29) of
Douak–Maroni, `arXiv:2212.11949`).

## Main declarations

* Starlike 3-ray contour reduction for `(S₂)`:
  `Papers.«arxiv-2212.11949».system2_of_starlike`.
* System `(S₃)` IBP reductions:
  `Papers.«arxiv-2212.11949».system3_of_split_zero_univ`,
  `Papers.«arxiv-2212.11949».system3_of_smooth_univ`, and
  `Papers.«arxiv-2212.11949».system3_of_Ioi_dirac`.

## Source correspondence

* `main.tex`, Section 4:
  * Starlike contour `𝒮 = 𝒮₀ ∪ 𝒮₁ ∪ 𝒮₂` (lines 650–651, 746–762): `system2_of_starlike`.
  * Situation 1c ((4.17)–(4.20), lines 583–592): `system3_of_split_zero_univ`,
    `system3_of_smooth_univ`.
  * Situation 2c ((4.28)–(4.29), lines 625–629): `system3_of_Ioi_dirac`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11949

open Filter MeasureTheory Polynomial Set
open scoped Topology

/-! ### 1. 3-Ray Starlike Contour Reduction for System `(S₂)` -/

section StarlikeIBP

/-- **3-ray starlike contour reduction for System `(S₂)` (`ϑ = 0, χ = -X`)**:
If `ω ^ 3 = 1`, `1 + ω + ω ^ 2 = 0`, and `w₀, w₁ : ℝ → ℂ` satisfy `η * w₀'' t + t * w₀ t = 0`
and `w₁ t = -w₀' t` on `Ioi 0`, then `u₀ = ∑_{k < 3} ∫ f(ω^k t) w₀(t) dt` and
`u₁ = ∑_{k < 3} ω^(2k) ∫ f(ω^k t) w₁(t) dt` solve `(S₂)` on `ℂ[X]`. -/
theorem system2_of_starlike
    {ω : ℂ} (hω3 : ω ^ 3 = 1) (hωsum : 1 + ω + ω ^ 2 = 0)
    {η : ℂ} {w₀ w₀' w₀'' w₁ : ℝ → ℂ} {L₀ L₀' : ℂ}
    (hw₀ : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt w₀ (w₀' t) t)
    (hw₀' : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt w₀' (w₀'' t) t)
    (hint₀ : ∀ n : ℕ, IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n * w₀ t) (Ioi 0))
    (hint₁ : ∀ n : ℕ, IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n * w₁ t) (Ioi 0))
    (hlim0 : Tendsto w₀ (𝓝[>] 0) (𝓝 L₀))
    (hlim0' : Tendsto w₀' (𝓝[>] 0) (𝓝 L₀'))
    (htop₀ : ∀ n : ℕ, Tendsto (fun t : ℝ ↦ (t : ℂ) ^ n * w₀ t) atTop (𝓝 0))
    (htop₀' : ∀ n : ℕ, Tendsto (fun t : ℝ ↦ (t : ℂ) ^ n * w₀' t) atTop (𝓝 0))
    (hode : ∀ t ∈ Ioi (0 : ℝ), η * w₀'' t + (t : ℂ) * w₀ t = 0)
    (hrel : ∀ t ∈ Ioi (0 : ℝ), w₁ t = -w₀' t) :
    let u₀ := starlikeFunctional ω (fun _ ↦ 1) w₀ hint₀
    let u₁ := starlikeFunctional ω (fun k ↦ ω ^ (2 * k.1)) w₁ hint₁
    (η • distributionalDeriv (distributionalDeriv u₀) -
        distributionalDeriv (leftMulFunctional (varthetaPoly 0 0 0) u₀) -
        leftMulFunctional (chiPoly 0) u₀ = 0) ∧
      u₁ = -distributionalDeriv u₀ := by
  intro u₀ u₁
  have hvart0 : varthetaPoly (0 : ℂ) 0 0 = 0 := by simp [varthetaPoly_def]
  have hchi0 : chiPoly (0 : ℂ) = -X := by simp [chiPoly_def]
  have hsum1 : (∑ k : Fin 3, ω ^ k.1) = 0 := by
    rw [Fin.sum_univ_three]
    simpa [add_assoc] using hωsum
  have hsum2 : (∑ k : Fin 3, ω ^ (2 * k.1)) = 0 := by
    rw [Fin.sum_univ_three]
    have h4 : ω ^ (2 * 2) = ω := by
      rw [show 2 * 2 = 3 + 1 by rfl, pow_add, hω3, one_mul, pow_one]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, pow_zero, mul_one]
    rw [h4]
    linear_combination hωsum
  have hω_cube : ∀ k : ℕ, ω ^ k * ω ^ (2 * k) = 1 := fun k ↦ by
    rw [← pow_add, show k + 2 * k = 3 * k by omega, pow_mul, hω3, one_pow]
  have hcomp_deriv : ∀ (p : ℂ[X]) (z : ℂ) (t : ℝ),
      HasDerivAt (fun u : ℝ ↦ p.eval (z * (u : ℂ)))
        (z * p.derivative.eval (z * (t : ℂ))) t := fun p z t ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ z * (u : ℂ)) z t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
    exact ((p.hasDerivAt (z * (t : ℂ))).scomp t hlin).congr_deriv (smul_eq_mul _ _)
  refine ⟨LinearMap.ext fun f ↦ ?_, LinearMap.ext fun f ↦ ?_⟩
  · rw [system2_diff_eq_eval, LinearMap.zero_apply, hvart0, hchi0]
    simp only [u₀, starlikeFunctional_apply, one_mul, FPoly₂_eval, eval_zero, zero_mul, add_zero,
      eval_neg, eval_X, neg_mul, sub_neg_eq_add]
    have hray : ∀ k : Fin 3,
        ∫ t in Ioi (0 : ℝ),
          (η * (derivative (derivative f)).eval (ω ^ k.1 * (t : ℂ)) +
            (ω ^ k.1 * (t : ℂ)) * f.eval (ω ^ k.1 * (t : ℂ))) * w₀ t =
          -η * (ω ^ (2 * k.1) * f.derivative.eval 0 * L₀ - ω ^ k.1 * f.eval 0 * L₀') := by
      intro k
      let Hk : ℝ → ℂ := fun t ↦
        ω ^ k.1 * η *
          (ω ^ k.1 * f.derivative.eval (ω ^ k.1 * (t : ℂ)) * w₀ t -
            f.eval (ω ^ k.1 * (t : ℂ)) * w₀' t)
      have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt Hk
          ((η * (derivative (derivative f)).eval (ω ^ k.1 * (t : ℂ)) +
            (ω ^ k.1 * (t : ℂ)) * f.eval (ω ^ k.1 * (t : ℂ))) * w₀ t) t := by
        intro t ht
        have hf' := hcomp_deriv f.derivative (ω ^ k.1) t
        have hf := hcomp_deriv f (ω ^ k.1) t
        have h1 := ((hf'.const_mul (ω ^ k.1)).mul (hw₀ t ht)).sub (hf.mul (hw₀' t ht))
        convert h1.const_mul (ω ^ k.1 * η) using 1
        have h3 : ω ^ k.1 * ω ^ k.1 * ω ^ k.1 = 1 := by
          rw [← pow_add, ← pow_add, show k.1 + k.1 + k.1 = 3 * k.1 by omega, pow_mul, hω3, one_pow]
        have hode_t := hode t ht
        linear_combination (ω ^ k.1 * f.eval (ω ^ k.1 * (t : ℂ))) * hode_t -
          (η * (derivative (derivative f)).eval (ω ^ k.1 * (t : ℂ)) * w₀ t) * h3
      have hint_k : IntegrableOn
          (fun t : ℝ ↦
            (η * (derivative (derivative f)).eval (ω ^ k.1 * (t : ℂ)) +
              (ω ^ k.1 * (t : ℂ)) * f.eval (ω ^ k.1 * (t : ℂ))) * w₀ t) (Ioi 0) := by
        have heq : (fun t : ℝ ↦
            (η * (derivative (derivative f)).eval (ω ^ k.1 * (t : ℂ)) +
              (ω ^ k.1 * (t : ℂ)) * f.eval (ω ^ k.1 * (t : ℂ))) * w₀ t) =
            fun t : ℝ ↦
              (C η * derivative (derivative f) + X * f).eval (ω ^ k.1 * (t : ℂ)) * w₀ t := by
          ext t; simp only [eval_add, eval_mul, eval_C, eval_X]
        rw [heq]
        exact integrableOn_complex_eval_comp_mul hint₀ (ω ^ k.1)
          (C η * derivative (derivative f) + X * f)
      have hc0 : ContinuousAt (fun t : ℝ ↦ f.eval (ω ^ k.1 * (t : ℂ))) 0 :=
        (hcomp_deriv f (ω ^ k.1) 0).continuousAt
      have hc0' : ContinuousAt (fun t : ℝ ↦ f.derivative.eval (ω ^ k.1 * (t : ℂ))) 0 :=
        (hcomp_deriv f.derivative (ω ^ k.1) 0).continuousAt
      have h0 : Tendsto Hk (𝓝[>] 0)
          (𝓝 (ω ^ k.1 * η * (ω ^ k.1 * f.derivative.eval 0 * L₀ - f.eval 0 * L₀'))) := by
        have h0' := ((((hc0'.tendsto.mono_left nhdsWithin_le_nhds).const_mul (ω ^ k.1)).mul
          hlim0).sub ((hc0.tendsto.mono_left nhdsWithin_le_nhds).mul hlim0')).const_mul
          (ω ^ k.1 * η)
        simpa [Hk] using h0'
      have htop : Tendsto Hk atTop (𝓝 0) := by
        have ht1 := (tendsto_complex_eval_comp_mul_zero_of_pow htop₀ (ω ^ k.1)
          (C (ω ^ k.1) * f.derivative)).const_mul (ω ^ k.1 * η)
        have ht2 := (tendsto_complex_eval_comp_mul_zero_of_pow htop₀' (ω ^ k.1) f).const_mul
          (ω ^ k.1 * η)
        simpa [Hk, mul_sub, mul_assoc] using ht1.sub ht2
      have hI := integral_Ioi_of_hasDerivAt_nhdsGT_zero hderiv hint_k h0 htop
      rw [hI, show ω ^ (2 * k.1) = ω ^ k.1 * ω ^ k.1 by rw [← pow_add]; ring_nf]
      ring
    simp_rw [hray]
    have hf1 : (∑ k : Fin 3, -η * (ω ^ (2 * k.1) * f.derivative.eval 0 * L₀ -
        ω ^ k.1 * f.eval 0 * L₀')) =
        (-η * f.derivative.eval 0 * L₀) * (∑ k : Fin 3, ω ^ (2 * k.1)) +
          (η * f.eval 0 * L₀') * (∑ k : Fin 3, ω ^ k.1) := by
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hf1, hsum2, hsum1]
    ring
  · rw [LinearMap.neg_apply, distributionalDeriv_apply, neg_neg]
    simp only [u₀, u₁, starlikeFunctional_apply, one_mul]
    have hray : ∀ k : Fin 3,
        (ω ^ (2 * k.1) * ∫ t in Ioi (0 : ℝ), f.eval (ω ^ k.1 * (t : ℂ)) * w₁ t) -
          (∫ t in Ioi (0 : ℝ), f.derivative.eval (ω ^ k.1 * (t : ℂ)) * w₀ t) =
          ω ^ (2 * k.1) * (f.eval 0 * L₀) := by
      intro k
      let Gk : ℝ → ℂ := fun t ↦ ω ^ (2 * k.1) * (f.eval (ω ^ k.1 * (t : ℂ)) * w₀ t)
      have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt Gk
          (f.derivative.eval (ω ^ k.1 * (t : ℂ)) * w₀ t -
            ω ^ (2 * k.1) * (f.eval (ω ^ k.1 * (t : ℂ)) * w₁ t)) t := by
        intro t ht
        have hp := ((hcomp_deriv f (ω ^ k.1) t).mul (hw₀ t ht)).const_mul (ω ^ (2 * k.1))
        refine hp.congr_deriv ?_
        have hc : ω ^ k.1 * ω ^ (2 * k.1) = 1 := hω_cube k.1
        rw [hrel t ht]
        linear_combination (f.derivative.eval (ω ^ k.1 * (t : ℂ)) * w₀ t) * hc
      have hint_a : IntegrableOn (fun t : ℝ ↦ f.derivative.eval (ω ^ k.1 * (t : ℂ)) * w₀ t)
          (Ioi 0) := integrableOn_complex_eval_comp_mul hint₀ (ω ^ k.1) _
      have hint_b : IntegrableOn
          (fun t : ℝ ↦ ω ^ (2 * k.1) * (f.eval (ω ^ k.1 * (t : ℂ)) * w₁ t)) (Ioi 0) :=
        (integrableOn_complex_eval_comp_mul hint₁ (ω ^ k.1) f).const_mul (ω ^ (2 * k.1))
      have hint_ab : IntegrableOn
          (fun t : ℝ ↦ f.derivative.eval (ω ^ k.1 * (t : ℂ)) * w₀ t -
            ω ^ (2 * k.1) * (f.eval (ω ^ k.1 * (t : ℂ)) * w₁ t)) (Ioi 0) :=
        hint_a.sub hint_b
      have hc0 : ContinuousAt (fun t : ℝ ↦ f.eval (ω ^ k.1 * (t : ℂ))) 0 :=
        (hcomp_deriv f (ω ^ k.1) 0).continuousAt
      have h0 : Tendsto Gk (𝓝[>] 0) (𝓝 (ω ^ (2 * k.1) * (f.eval 0 * L₀))) := by
        have h0' := ((hc0.tendsto.mono_left nhdsWithin_le_nhds).mul hlim0).const_mul (ω ^ (2 * k.1))
        simpa [Gk] using h0'
      have htop : Tendsto Gk atTop (𝓝 0) := by
        simpa [Gk] using
          (tendsto_complex_eval_comp_mul_zero_of_pow htop₀ (ω ^ k.1) f).const_mul (ω ^ (2 * k.1))
      have hI := integral_Ioi_of_hasDerivAt_nhdsGT_zero hderiv hint_ab h0 htop
      rw [integral_sub hint_a hint_b, integral_const_mul] at hI
      rw [← neg_neg (ω ^ (2 * k.1) * (f.eval 0 * L₀)), ← hI]
      ring
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    calc (∑ k : Fin 3, ((ω ^ (2 * k.1) * ∫ t in Ioi (0 : ℝ),
            f.eval (ω ^ k.1 * (t : ℂ)) * w₁ t) -
            (∫ t in Ioi (0 : ℝ), f.derivative.eval (ω ^ k.1 * (t : ℂ)) * w₀ t)))
        = ∑ k : Fin 3, ω ^ (2 * k.1) * (f.eval 0 * L₀) :=
          Finset.sum_congr rfl fun k _ ↦ hray k
      _ = (∑ k : Fin 3, ω ^ (2 * k.1)) * (f.eval 0 * L₀) := by rw [← Finset.sum_mul]
      _ = 0 := by rw [hsum2, zero_mul]

end StarlikeIBP

/-! ### 2. System `(S₃)` Integration-by-Parts Reductions -/

section System3IBP

private theorem hasDerivAt_system3_H
    {σ τ : ℝ[X]} {w₀ w₀' : ℝ → ℝ} (f : ℝ[X])
    {s : Set ℝ} {x : ℝ} (hx : x ∈ s)
    (hw₀ : ∀ y ∈ s, HasDerivAt w₀ (w₀' y) y)
    (hode : σ.eval x * w₀' x + τ.eval x * w₀ x = 0) :
    HasDerivAt (fun t : ℝ ↦ σ.eval t * w₀ t * f.eval t)
      (-((FPoly₃ σ τ f).eval x * w₀ x)) x := by
  have hdσ : HasDerivAt (fun t ↦ σ.eval t) (σ.derivative.eval x) x := σ.hasDerivAt x
  have hdw₀ : HasDerivAt w₀ (w₀' x) x := hw₀ x hx
  have hdf : HasDerivAt (fun t ↦ f.eval t) (f.derivative.eval x) x := f.hasDerivAt x
  have hder := (hdσ.mul hdw₀).mul hdf
  refine hder.congr_deriv ?_
  rw [FPoly₃_eval]
  dsimp only [Pi.mul_apply]
  linear_combination f.eval x * hode

private theorem hasDerivAt_system3_Hrel
    {w₀ w₀' w₁ w₁' : ℝ → ℝ} {δ₀ : ℝ} (f : ℝ[X])
    {s : Set ℝ} {x : ℝ} (hx : x ∈ s)
    (hw₀ : ∀ y ∈ s, HasDerivAt w₀ (w₀' y) y)
    (hw₁ : ∀ y ∈ s, HasDerivAt w₁ (w₁' y) y)
    (hrel : δ₀ * w₁' x - w₁ x = w₀' x) :
    HasDerivAt (fun t : ℝ ↦ (δ₀ * w₁ t - w₀ t) * f.eval t)
      ((C δ₀ * f.derivative + f).eval x * w₁ x - f.derivative.eval x * w₀ x) x := by
  have hdw₀ : HasDerivAt w₀ (w₀' x) x := hw₀ x hx
  have hdw₁ : HasDerivAt w₁ (w₁' x) x := hw₁ x hx
  have hdf : HasDerivAt (fun t ↦ f.eval t) (f.derivative.eval x) x := f.hasDerivAt x
  have hder := ((hdw₁.const_mul δ₀).sub hdw₀).mul hdf
  refine hder.congr_deriv ?_
  simp only [Pi.sub_apply, eval_add, eval_mul, eval_C]
  linear_combination f.eval x * hrel

/-- **Situation 1c on `ℝ` split at `0`**: piecewise `C¹` weights `(w₀, w₁)` on `(-∞, 0)` and
`(0, ∞)` satisfy System `(S₃)` provided `σ w₀` and `δ₀ w₁ - w₀` match limits at `0⁻` and `0⁺`. -/
theorem system3_of_split_zero_univ
    {σ τ : ℝ[X]} {w₀ w₀' w₁ w₁' : ℝ → ℝ} {δ₀ Lσ Lrel : ℝ}
    (hw₀_left : ∀ x ∈ Iio (0 : ℝ), HasDerivAt w₀ (w₀' x) x)
    (hw₀_right : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt w₀ (w₀' x) x)
    (hw₁_left : ∀ x ∈ Iio (0 : ℝ), HasDerivAt w₁ (w₁' x) x)
    (hw₁_right : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt w₁ (w₁' x) x)
    (hint₀ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n * w₀ x))
    (hint₁ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n * w₁ x))
    (hlim0_σ_left : Tendsto (fun x : ℝ ↦ σ.eval x * w₀ x) (𝓝[<] 0) (𝓝 Lσ))
    (hlim0_σ_right : Tendsto (fun x : ℝ ↦ σ.eval x * w₀ x) (𝓝[>] 0) (𝓝 Lσ))
    (hlim0_rel_left : Tendsto (fun x : ℝ ↦ δ₀ * w₁ x - w₀ x) (𝓝[<] 0) (𝓝 Lrel))
    (hlim0_rel_right : Tendsto (fun x : ℝ ↦ δ₀ * w₁ x - w₀ x) (𝓝[>] 0) (𝓝 Lrel))
    (hbot₀ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀ x) atBot (𝓝 0))
    (htop₀ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀ x) atTop (𝓝 0))
    (hbot₁ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₁ x) atBot (𝓝 0))
    (htop₁ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₁ x) atTop (𝓝 0))
    (hode_left : ∀ x ∈ Iio (0 : ℝ), σ.eval x * w₀' x + τ.eval x * w₀ x = 0)
    (hode_right : ∀ x ∈ Ioi (0 : ℝ), σ.eval x * w₀' x + τ.eval x * w₀ x = 0)
    (hrel_left : ∀ x ∈ Iio (0 : ℝ), δ₀ * w₁' x - w₁ x = w₀' x)
    (hrel_right : ∀ x ∈ Ioi (0 : ℝ), δ₀ * w₁' x - w₁ x = w₀' x) :
    let u₀ := weightFunctional Set.univ w₀ (fun n ↦ (hint₀ n).integrableOn)
    let u₁ := weightFunctional Set.univ w₁ (fun n ↦ (hint₁ n).integrableOn)
    (leftMulFunctional σ (distributionalDeriv u₀) + leftMulFunctional τ u₀ = 0) ∧
      δ₀ • distributionalDeriv u₁ - u₁ = distributionalDeriv u₀ := by
  intro u₀ u₁
  refine ⟨LinearMap.ext fun f ↦ ?_, LinearMap.ext fun f ↦ ?_⟩
  · rw [system3_diff_eq_eval, LinearMap.zero_apply]
    simp only [u₀, weightFunctional_apply, setIntegral_univ]
    have hc_f : ContinuousAt (fun x : ℝ ↦ f.eval x) 0 := continuousAt_poly_eval f 0
    have h0L : Tendsto (fun t : ℝ ↦ σ.eval t * w₀ t * f.eval t) (𝓝[<] 0) (𝓝 (Lσ * f.eval 0)) :=
      hlim0_σ_left.mul (hc_f.tendsto.mono_left nhdsWithin_le_nhds)
    have h0R : Tendsto (fun t : ℝ ↦ σ.eval t * w₀ t * f.eval t) (𝓝[>] 0) (𝓝 (Lσ * f.eval 0)) :=
      hlim0_σ_right.mul (hc_f.tendsto.mono_left nhdsWithin_le_nhds)
    have hbot : Tendsto (fun t : ℝ ↦ σ.eval t * w₀ t * f.eval t) atBot (𝓝 0) :=
      (tendsto_eval_mul_zero_of_pow hbot₀ (σ * f)).congr fun t ↦ by simp; ring
    have htop : Tendsto (fun t : ℝ ↦ σ.eval t * w₀ t * f.eval t) atTop (𝓝 0) :=
      (tendsto_eval_mul_zero_of_pow htop₀ (σ * f)).congr fun t ↦ by simp; ring
    have hintF : Integrable (fun x : ℝ ↦ -((FPoly₃ σ τ f).eval x * w₀ x)) :=
      (integrable_eval_mul hint₀ _).neg
    have hI := integral_univ_split_zero_of_hasDerivAt
      (fun x hx ↦ hasDerivAt_system3_H f hx hw₀_left (hode_left x hx))
      (fun x hx ↦ hasDerivAt_system3_H f hx hw₀_right (hode_right x hx))
      hintF h0L h0R hbot htop
    rw [sub_self, integral_neg, neg_eq_zero] at hI
    exact hI
  · rw [system3_relation_eval, distributionalDeriv_apply]
    simp only [u₀, u₁, weightFunctional_apply, setIntegral_univ]
    have hint_a : Integrable (fun x : ℝ ↦ (C δ₀ * f.derivative + f).eval x * w₁ x) :=
      integrable_eval_mul hint₁ _
    have hint_b : Integrable (fun x : ℝ ↦ f.derivative.eval x * w₀ x) :=
      integrable_eval_mul hint₀ _
    have hint_ab : Integrable
        (fun x : ℝ ↦ (C δ₀ * f.derivative + f).eval x * w₁ x - f.derivative.eval x * w₀ x) :=
      hint_a.sub hint_b
    have hc_f : ContinuousAt (fun x : ℝ ↦ f.eval x) 0 := continuousAt_poly_eval f 0
    have h0L : Tendsto (fun t : ℝ ↦ (δ₀ * w₁ t - w₀ t) * f.eval t) (𝓝[<] 0)
        (𝓝 (Lrel * f.eval 0)) :=
      hlim0_rel_left.mul (hc_f.tendsto.mono_left nhdsWithin_le_nhds)
    have h0R : Tendsto (fun t : ℝ ↦ (δ₀ * w₁ t - w₀ t) * f.eval t) (𝓝[>] 0)
        (𝓝 (Lrel * f.eval 0)) :=
      hlim0_rel_right.mul (hc_f.tendsto.mono_left nhdsWithin_le_nhds)
    have hbot : Tendsto (fun t : ℝ ↦ (δ₀ * w₁ t - w₀ t) * f.eval t) atBot (𝓝 0) := by
      have h := (tendsto_eval_mul_zero_of_pow hbot₁ (C δ₀ * f)).sub
        (tendsto_eval_mul_zero_of_pow hbot₀ f)
      rw [sub_zero] at h
      refine h.congr fun t ↦ ?_
      simp only [eval_mul, eval_C]; ring
    have htop : Tendsto (fun t : ℝ ↦ (δ₀ * w₁ t - w₀ t) * f.eval t) atTop (𝓝 0) := by
      have h := (tendsto_eval_mul_zero_of_pow htop₁ (C δ₀ * f)).sub
        (tendsto_eval_mul_zero_of_pow htop₀ f)
      rw [sub_zero] at h
      refine h.congr fun t ↦ ?_
      simp only [eval_mul, eval_C]; ring
    have hI := integral_univ_split_zero_of_hasDerivAt
      (fun x hx ↦ hasDerivAt_system3_Hrel f hx hw₀_left hw₁_left (hrel_left x hx))
      (fun x hx ↦ hasDerivAt_system3_Hrel f hx hw₀_right hw₁_right (hrel_right x hx))
      hint_ab h0L h0R hbot htop
    rw [sub_self, integral_sub hint_a hint_b] at hI
    linarith [hI]

/-- **Situation 1c on `ℝ` (`C¹` everywhere)**: smooth weights `(w₀, w₁)` on `ℝ` satisfying
`σ w₀' + τ w₀ = 0` and `δ₀ w₁' - w₁ = w₀'` solve System `(S₃)`. -/
theorem system3_of_smooth_univ
    {σ τ : ℝ[X]} {w₀ w₀' w₁ w₁' : ℝ → ℝ} {δ₀ : ℝ}
    (hw₀ : ∀ x : ℝ, HasDerivAt w₀ (w₀' x) x)
    (hw₁ : ∀ x : ℝ, HasDerivAt w₁ (w₁' x) x)
    (hint₀ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n * w₀ x))
    (hint₁ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n * w₁ x))
    (hbot₀ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀ x) atBot (𝓝 0))
    (htop₀ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀ x) atTop (𝓝 0))
    (hbot₁ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₁ x) atBot (𝓝 0))
    (htop₁ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₁ x) atTop (𝓝 0))
    (hode : ∀ x : ℝ, σ.eval x * w₀' x + τ.eval x * w₀ x = 0)
    (hrel : ∀ x : ℝ, δ₀ * w₁' x - w₁ x = w₀' x) :
    let u₀ := weightFunctional Set.univ w₀ (fun n ↦ (hint₀ n).integrableOn)
    let u₁ := weightFunctional Set.univ w₁ (fun n ↦ (hint₁ n).integrableOn)
    (leftMulFunctional σ (distributionalDeriv u₀) + leftMulFunctional τ u₀ = 0) ∧
      δ₀ • distributionalDeriv u₁ - u₁ = distributionalDeriv u₀ := by
  exact system3_of_split_zero_univ (Lσ := σ.eval 0 * w₀ 0) (Lrel := δ₀ * w₁ 0 - w₀ 0)
    (fun x _ ↦ hw₀ x) (fun x _ ↦ hw₀ x) (fun x _ ↦ hw₁ x) (fun x _ ↦ hw₁ x)
    hint₀ hint₁
    (((σ.hasDerivAt 0).continuousAt.mul (hw₀ 0).continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
    (((σ.hasDerivAt 0).continuousAt.mul (hw₀ 0).continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
    ((((hw₁ 0).continuousAt.const_mul δ₀).sub (hw₀ 0).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds)
    ((((hw₁ 0).continuousAt.const_mul δ₀).sub (hw₀ 0).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds)
    hbot₀ htop₀ hbot₁ htop₁
    (fun x _ ↦ hode x) (fun x _ ↦ hode x) (fun x _ ↦ hrel x) (fun x _ ↦ hrel x)

/-- **Situation 2c (`Ioi 0` with Dirac masses `λ₀, λ₁`, equations (4.28)–(4.29))**:
integral-plus-Dirac functionals on `Ioi 0` satisfy System `(S₃)` under the ODE, relation, and
Dirac boundary conditions at `0⁺`. -/
theorem system3_of_Ioi_dirac
    {σ τ : ℝ[X]} {w₀ w₀' w₁ w₁' : ℝ → ℝ} {δ₀ lam₀ lam₁ Lσ Lrel : ℝ}
    (hw₀ : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt w₀ (w₀' x) x)
    (hw₁ : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt w₁ (w₁' x) x)
    (hint₀ : ∀ n : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ n * w₀ x) (Ioi 0))
    (hint₁ : ∀ n : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ n * w₁ x) (Ioi 0))
    (hlim0_σ : Tendsto (fun x : ℝ ↦ σ.eval x * w₀ x) (𝓝[>] 0) (𝓝 Lσ))
    (hlim0_rel : Tendsto (fun x : ℝ ↦ δ₀ * w₁ x - w₀ x) (𝓝[>] 0) (𝓝 Lrel))
    (htop₀ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀ x) atTop (𝓝 0))
    (htop₁ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₁ x) atTop (𝓝 0))
    (hode : ∀ x ∈ Ioi (0 : ℝ), σ.eval x * w₀' x + τ.eval x * w₀ x = 0)
    (hrel : ∀ x ∈ Ioi (0 : ℝ), δ₀ * w₁' x - w₁ x = w₀' x)
    (hlam0_σ : lam₀ * σ.eval 0 = 0)
    (hbc_val : Lσ + lam₀ * (τ.eval 0 - σ.derivative.eval 0) = 0)
    (hbc_rel_val : Lrel - lam₁ = 0)
    (hbc_rel_deriv : lam₀ - δ₀ * lam₁ = 0) :
    let u₀ := diracIntegralFunctional (Ioi 0) w₀ hint₀ lam₀
    let u₁ := diracIntegralFunctional (Ioi 0) w₁ hint₁ lam₁
    (leftMulFunctional σ (distributionalDeriv u₀) + leftMulFunctional τ u₀ = 0) ∧
      δ₀ • distributionalDeriv u₁ - u₁ = distributionalDeriv u₀ := by
  intro u₀ u₁
  refine ⟨LinearMap.ext fun f ↦ ?_, LinearMap.ext fun f ↦ ?_⟩
  · rw [system3_diff_eq_eval, LinearMap.zero_apply]
    simp only [u₀, diracIntegralFunctional_apply]
    have hc_f : ContinuousAt (fun x : ℝ ↦ f.eval x) 0 := continuousAt_poly_eval f 0
    have h0R : Tendsto (fun t : ℝ ↦ σ.eval t * w₀ t * f.eval t) (𝓝[>] 0) (𝓝 (Lσ * f.eval 0)) :=
      hlim0_σ.mul (hc_f.tendsto.mono_left nhdsWithin_le_nhds)
    have htop : Tendsto (fun t : ℝ ↦ σ.eval t * w₀ t * f.eval t) atTop (𝓝 0) :=
      (tendsto_eval_mul_zero_of_pow htop₀ (σ * f)).congr fun t ↦ by simp; ring
    have hintF : IntegrableOn (fun x : ℝ ↦ -((FPoly₃ σ τ f).eval x * w₀ x)) (Ioi 0) :=
      (integrableOn_eval_mul hint₀ _).neg
    have hI := integral_Ioi_of_hasDerivAt_nhdsGT_zero
      (fun x hx ↦ hasDerivAt_system3_H f hx hw₀ (hode x hx))
      hintF h0R htop
    rw [integral_neg] at hI
    simp only [FPoly₃_eval] at hI ⊢
    linear_combination -hI - f.derivative.eval 0 * hlam0_σ + f.eval 0 * hbc_val
  · rw [system3_relation_eval, distributionalDeriv_apply]
    simp only [u₀, u₁, diracIntegralFunctional_apply]
    have hint_a : IntegrableOn (fun x : ℝ ↦ (C δ₀ * f.derivative + f).eval x * w₁ x) (Ioi 0) :=
      integrableOn_eval_mul hint₁ _
    have hint_b : IntegrableOn (fun x : ℝ ↦ f.derivative.eval x * w₀ x) (Ioi 0) :=
      integrableOn_eval_mul hint₀ _
    have hint_ab : IntegrableOn
        (fun x : ℝ ↦ (C δ₀ * f.derivative + f).eval x * w₁ x - f.derivative.eval x * w₀ x)
        (Ioi 0) :=
      hint_a.sub hint_b
    have hc_f : ContinuousAt (fun x : ℝ ↦ f.eval x) 0 := continuousAt_poly_eval f 0
    have h0R : Tendsto (fun t : ℝ ↦ (δ₀ * w₁ t - w₀ t) * f.eval t) (𝓝[>] 0)
        (𝓝 (Lrel * f.eval 0)) :=
      hlim0_rel.mul (hc_f.tendsto.mono_left nhdsWithin_le_nhds)
    have htop : Tendsto (fun t : ℝ ↦ (δ₀ * w₁ t - w₀ t) * f.eval t) atTop (𝓝 0) := by
      have h := (tendsto_eval_mul_zero_of_pow htop₁ (C δ₀ * f)).sub
        (tendsto_eval_mul_zero_of_pow htop₀ f)
      rw [sub_zero] at h
      refine h.congr fun t ↦ ?_
      simp only [eval_mul, eval_C]; ring
    have hI := integral_Ioi_of_hasDerivAt_nhdsGT_zero
      (fun x hx ↦ hasDerivAt_system3_Hrel f hx hw₀ hw₁ (hrel x hx))
      hint_ab h0R htop
    rw [integral_sub hint_a hint_b] at hI
    simp only [eval_add, eval_mul, eval_C] at hI ⊢
    linear_combination -hI + f.eval 0 * hbc_rel_val + f.derivative.eval 0 * hbc_rel_deriv

end System3IBP

end Papers.arxiv_2212_11949

end
