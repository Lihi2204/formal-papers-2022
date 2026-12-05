module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carlet, Francisco Hernández Iglesias,
   "Infinite-dimensional Dubrovin-Frobenius manifolds and the Stokes phenomenon",
   arXiv:2203.13142 (v1), https://arxiv.org/abs/2203.13142. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Local Holomorphic Morse Coordinates and Saddle-Point Coefficients

This module formalizes the half-integer Gamma reflection identity, the canonical local
holomorphic Morse square-root coordinate `w(z)` and its holomorphic inverse, analytic Taylor
remainders, and the Taylor and residue representations of the saddle-point coefficients `d_n`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_13142.inv_two_mul_gamma_half_sub_nat`: Euler reflection identity
  `(2 * Γ(1/2 - n))⁻¹ = (-1)^n * Γ(n + 1/2) / (2π)`.
* `Papers.arxiv_2203_13142.morseCoord`,
  `Papers.arxiv_2203_13142.exists_morse_sqrt_coord`: canonical local holomorphic Morse
  square-root coordinate `w(z)` with `f(z) - f(z') = c * w(z)^2` and its holomorphic local
  inverse `zInv`.
* `Papers.arxiv_2203_13142.analyticAt_taylor_rem`: analytic Taylor remainder factorization at
  `0`.
* `Papers.arxiv_2203_13142.residueAt`, `Papers.arxiv_2203_13142.saddleCoeff`,
  `Papers.arxiv_2203_13142.saddleCoeff_neg_sqrt`,
  `Papers.arxiv_2203_13142.saddleCoeff_eq_iteratedDeriv`,
  `Papers.arxiv_2203_13142.saddleCoeff_eq_residueAt`: saddle-point asymptotic coefficients
  `d_n` and their residue representation on small circles around `z'`.

## Source correspondence

* `Stokes2DToda-20220324f.tex` (`arXiv:2203.13142v1`), Appendix A, Lemma A.1 (`lem:saddlepoint`,
  lines 1762–1834) and Remark A.2 (lines 1832–1834).

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2203_13142

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real

/-! ### 1. Half-integer Gamma reflection helper -/

/-- Euler reflection identity at half-integers:
`(2 * Γ(1/2 - n))⁻¹ = (-1)^n * Γ(n + 1/2) / (2π)`. -/
theorem inv_two_mul_gamma_half_sub_nat (n : ℕ) :
    (2 * Complex.Gamma ((1 / 2 : ℂ) - (n : ℂ)))⁻¹ =
      (-1 : ℂ) ^ n * Complex.Gamma ((n : ℂ) + 1 / 2) / (2 * Real.pi : ℂ) := by
  have href := Complex.Gamma_mul_Gamma_one_sub ((n : ℂ) + 1 / 2)
  have h1 : (1 : ℂ) - ((n : ℂ) + 1 / 2) = (1 / 2 : ℂ) - (n : ℂ) := by ring
  have hsin : Complex.sin ((Real.pi : ℂ) * ((n : ℂ) + 1 / 2)) = (-1 : ℂ) ^ n := by
    have heq : (Real.pi : ℂ) * ((n : ℂ) + 1 / 2) =
        (((n : ℝ) * Real.pi : ℝ) : ℂ) + (Real.pi : ℂ) / 2 := by push_cast; ring
    rw [heq, Complex.sin_add_pi_div_two, ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
    push_cast; rfl
  rw [h1, hsin] at href
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsign : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hprod : Complex.Gamma ((n : ℂ) + 1 / 2) * Complex.Gamma ((1 / 2 : ℂ) - (n : ℂ)) =
      (-1 : ℂ) ^ n * (Real.pi : ℂ) := by
    rw [href, div_eq_iff hsign]
    calc (Real.pi : ℂ) = 1 * (Real.pi : ℂ) := (one_mul _).symm
      _ = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (Real.pi : ℂ) := by rw [hsq]
      _ = (-1 : ℂ) ^ n * (Real.pi : ℂ) * (-1 : ℂ) ^ n := by ring
  have hGne : Complex.Gamma ((1 / 2 : ℂ) - (n : ℂ)) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hprod; exact mul_ne_zero hsign hpi hprod.symm
  have h2G_ne : 2 * Complex.Gamma ((1 / 2 : ℂ) - (n : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hGne
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hpi
  have hmul_eq : (2 * Complex.Gamma ((1 / 2 : ℂ) - (n : ℂ))) *
      ((-1 : ℂ) ^ n * Complex.Gamma ((n : ℂ) + 1 / 2)) = (2 * Real.pi : ℂ) := by
    calc (2 * Complex.Gamma ((1 / 2 : ℂ) - (n : ℂ))) *
          ((-1 : ℂ) ^ n * Complex.Gamma ((n : ℂ) + 1 / 2))
        = 2 * ((-1 : ℂ) ^ n * (Complex.Gamma ((n : ℂ) + 1 / 2) *
            Complex.Gamma ((1 / 2 : ℂ) - (n : ℂ)))) := by ring
      _ = 2 * ((-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * (Real.pi : ℂ))) := by rw [hprod]
      _ = 2 * (((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (Real.pi : ℂ)) := by ring
      _ = (2 * Real.pi : ℂ) := by rw [hsq, one_mul]
  rw [eq_div_iff h2pi_ne, ← hmul_eq, ← mul_assoc, inv_mul_cancel₀ h2G_ne, one_mul]

/-! ### 2. Local holomorphic Morse square-root coordinate -/

private def morseQuot (f : ℂ → ℂ) (z' : ℂ) : ℂ → ℂ :=
  dslope (dslope (fun z ↦ f z - f z') z') z'

/-- Canonical local holomorphic Morse square-root coordinate
`w(z) = (z - z') * exp (log (c⁻¹ * q(z)) / 2)` where `c = f''(z') / 2` and `q` is the double
difference quotient of `f - f(z')` at `z'`. -/
def morseCoord (f : ℂ → ℂ) (z' : ℂ) (z : ℂ) : ℂ :=
  (z - z') * Complex.exp
    (Complex.log ((deriv (deriv f) z' / 2)⁻¹ * morseQuot f z' z) / 2)

/-- Unapplied definitional equation for `morseCoord`. -/
theorem morseCoord_def (f : ℂ → ℂ) (z' : ℂ) :
    morseCoord f z' = fun z ↦
      (z - z') * Complex.exp (Complex.log
        ((deriv (deriv f) z' / 2)⁻¹ * dslope (dslope (fun w ↦ f w - f z') z') z' z) / 2) :=
  (rfl)

/-- Pointwise evaluation of `morseCoord`. -/
@[simp] theorem morseCoord_apply (f : ℂ → ℂ) (z' z : ℂ) :
    morseCoord f z' z =
      (z - z') * Complex.exp (Complex.log
        ((deriv (deriv f) z' / 2)⁻¹ * dslope (dslope (fun w ↦ f w - f z') z') z' z) / 2) :=
  (rfl)

private lemma morseQuot_spec {f : ℂ → ℂ} {z' : ℂ} (hf : AnalyticAt ℂ f z')
    (hf1 : deriv f z' = 0) :
    AnalyticAt ℂ (morseQuot f z') z' ∧
      (∀ z, f z - f z' = (z - z') ^ 2 * morseQuot f z' z) ∧
      morseQuot f z' z' = deriv (deriv f) z' / 2 := by
  set f₀ : ℂ → ℂ := fun z ↦ f z - f z'
  have hf₀ : AnalyticAt ℂ f₀ z' := hf.sub analyticAt_const
  have hf₀_d1 : deriv f₀ z' = 0 := by
    have : deriv f₀ z' = deriv f z' := deriv_sub_const (f z')
    rw [this, hf1]
  have hf₀_d2 : deriv (deriv f₀) z' = deriv (deriv f) z' := by
    have : deriv f₀ = deriv f := by ext z; exact deriv_sub_const (f z')
    rw [this]
  set q₁ : ℂ → ℂ := dslope f₀ z'
  have hq₁_an : AnalyticAt ℂ q₁ z' := hf₀.dslope z'
  have hq₁_0 : q₁ z' = 0 := by simp only [q₁, dslope_same, hf₀_d1]
  have hq_an : AnalyticAt ℂ (morseQuot f z') z' := hq₁_an.dslope z'
  have hfac : ∀ z, f z - f z' = (z - z') ^ 2 * morseQuot f z' z := fun z ↦ by
    have h1 : (z - z') * q₁ z = f₀ z - f₀ z' := sub_smul_dslope f₀ z' z
    have h2 : (z - z') * morseQuot f z' z = q₁ z - q₁ z' := sub_smul_dslope q₁ z' z
    simp only [f₀, sub_self, sub_zero] at h1
    rw [hq₁_0, sub_zero] at h2
    calc f z - f z' = (z - z') * q₁ z := h1.symm
      _ = (z - z') * ((z - z') * morseQuot f z' z) := by rw [h2]
      _ = (z - z') ^ 2 * morseQuot f z' z := by ring
  have hq_val : morseQuot f z' z' = deriv (deriv f) z' / 2 := by
    have hq_ev : ∀ᶠ z in 𝓝 z', DifferentiableAt ℂ (morseQuot f z') z :=
      hq_an.eventually_analyticAt.mono fun z hz ↦ hz.differentiableAt
    have hderiv_ev : deriv f₀ =ᶠ[𝓝 z']
        fun z ↦ 2 * (z - z') * morseQuot f z' z +
          (z - z') ^ 2 * deriv (morseQuot f z') z := by
      filter_upwards [hq_ev] with z hz
      have hsub : HasDerivAt (fun w ↦ (w - z') ^ 2) (2 * (z - z')) z := by
        simpa using ((hasDerivAt_id z).sub_const z').fun_pow 2
      have hmul : HasDerivAt (fun w ↦ (w - z') ^ 2 * morseQuot f z' w)
          (2 * (z - z') * morseQuot f z' z + (z - z') ^ 2 * deriv (morseQuot f z') z) z :=
        hsub.fun_mul hz.hasDerivAt
      have heq : (fun w ↦ (w - z') ^ 2 * morseQuot f z' w) = f₀ := by
        ext w; exact (hfac w).symm
      rw [heq] at hmul
      exact hmul.deriv
    have hq'_an : AnalyticAt ℂ (deriv (morseQuot f z')) z' := hq_an.deriv
    have hd1 : HasDerivAt (fun z ↦ 2 * (z - z') * morseQuot f z' z)
        (2 * morseQuot f z' z') z' := by
      have ha : HasDerivAt (fun z ↦ 2 * (z - z')) 2 z' := by
        simpa using ((hasDerivAt_id z').sub_const z').const_mul 2
      simpa using ha.fun_mul hq_an.differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (fun z ↦ (z - z') ^ 2 * deriv (morseQuot f z') z) 0 z' := by
      have ha : HasDerivAt (fun z ↦ (z - z') ^ 2) 0 z' := by
        simpa using ((hasDerivAt_id z').sub_const z').fun_pow 2
      simpa using ha.fun_mul hq'_an.differentiableAt.hasDerivAt
    have hd_sum : HasDerivAt (deriv f₀) (2 * morseQuot f z' z') z' := by
      simpa using (hd1.add hd2).congr_of_eventuallyEq hderiv_ev
    have h2 : deriv (deriv f) z' = 2 * morseQuot f z' z' := by
      rw [← hf₀_d2]; exact hd_sum.deriv
    rw [h2]; ring
  exact ⟨hq_an, hfac, hq_val⟩

/-- Existence of a holomorphic local inverse and disk bounds for the canonical Morse coordinate
`morseCoord f z'` at a simple critical point `z'`. -/
theorem exists_morse_sqrt_coord {f : ℂ → ℂ} {z' : ℂ}
    (hf : AnalyticAt ℂ f z') (hf1 : deriv f z' = 0) (hf2 : deriv (deriv f) z' ≠ 0) :
    let c := deriv (deriv f) z' / 2
    let w := morseCoord f z'
    ∃ (zInv : ℂ → ℂ) (r R : ℝ), 0 < r ∧ 0 < R ∧
      AnalyticOnNhd ℂ w (ball z' r) ∧ w z' = 0 ∧ deriv w z' = 1 ∧
      (∀ z ∈ ball z' r, f z - f z' = c * w z ^ 2) ∧
      AnalyticOnNhd ℂ zInv (ball 0 R) ∧ zInv 0 = z' ∧ deriv zInv 0 = 1 ∧
      (∀ u ∈ ball 0 R, w (zInv u) = u ∧ zInv u ∈ ball z' r) ∧
      (∀ z ∈ ball z' r, zInv (w z) = z) := by
  intro c w
  obtain ⟨hq_an, hfac, hq_val⟩ := morseQuot_spec hf hf1
  have hc_ne : c ≠ 0 := div_ne_zero hf2 (by norm_num)
  set ψ : ℂ → ℂ := fun z ↦ Complex.exp (Complex.log (c⁻¹ * morseQuot f z' z) / 2)
  have hcq_val : c⁻¹ * morseQuot f z' z' = 1 := by
    rw [hq_val, inv_mul_cancel₀ hc_ne]
  have h1_slit : (1 : ℂ) ∈ Complex.slitPlane := by
    simp [Complex.mem_slitPlane_iff]
  have hcq_an : AnalyticAt ℂ (fun z ↦ c⁻¹ * morseQuot f z' z) z' :=
    analyticAt_const.fun_mul hq_an
  have hlog_an : AnalyticAt ℂ (fun z ↦ Complex.log (c⁻¹ * morseQuot f z' z)) z' :=
    hcq_an.clog (by rw [hcq_val]; exact h1_slit)
  have hψ_an : AnalyticAt ℂ ψ z' :=
    (hlog_an.fun_div analyticAt_const (by norm_num)).cexp
  have hψ_val : ψ z' = 1 := by
    simp [ψ, hcq_val]
  have hw_eq : w = fun z ↦ (z - z') * ψ z := by
    ext z; simp [w, ψ, morseCoord_apply, morseQuot, c]
  have hw_an : AnalyticAt ℂ w z' := by
    rw [hw_eq]
    exact (analyticAt_id.sub analyticAt_const).fun_mul hψ_an
  have hw_0 : w z' = 0 := by simp [hw_eq]
  have hw_hd : HasDerivAt w 1 z' := by
    rw [hw_eq]
    have h1 : HasDerivAt (fun z ↦ z - z') 1 z' := (hasDerivAt_id z').sub_const z'
    simpa [hψ_val] using h1.fun_mul hψ_an.differentiableAt.hasDerivAt
  have hw_d1 : deriv w z' = 1 := hw_hd.deriv
  have hw_strict : HasStrictDerivAt w 1 z' := by
    have hstrict := hw_an.hasStrictDerivAt
    rwa [hw_d1] at hstrict
  set zInv : ℂ → ℂ := hw_strict.localInverse w 1 z' one_ne_zero
  have hzInv_0 : zInv 0 = z' := by
    rw [← hw_0]
    exact HasStrictFDerivAt.localInverse_apply_image _
  have hzInv_strict : HasStrictDerivAt zInv 1 0 := by
    simpa [hw_0] using hw_strict.to_localInverse
  have hzInv_d1 : deriv zInv 0 = 1 := hzInv_strict.hasDerivAt.deriv
  have hcq_ne_ev : ∀ᶠ z in 𝓝 z', c⁻¹ * morseQuot f z' z ≠ 0 :=
    hcq_an.continuousAt.eventually_ne (by rw [hcq_val]; exact one_ne_zero)
  have hw_dne_ev : ∀ᶠ z in 𝓝 z', deriv w z ≠ 0 :=
    hw_an.deriv.continuousAt.eventually_ne (by rw [hw_d1]; exact one_ne_zero)
  have hall_z : ∀ᶠ z in 𝓝 z',
      AnalyticAt ℂ w z ∧ c⁻¹ * morseQuot f z' z ≠ 0 ∧ deriv w z ≠ 0 ∧ zInv (w z) = z :=
    hw_an.eventually_analyticAt.and (hcq_ne_ev.and (hw_dne_ev.and
      (hw_strict.eventually_left_inverse one_ne_zero)))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff_ball.mp hall_z
  have hw_anOn : AnalyticOnNhd ℂ w (ball z' r) := fun z hz ↦ (hr_sub z hz).1
  have hquad : ∀ z ∈ ball z' r, f z - f z' = c * w z ^ 2 := fun z hz ↦ by
    have hne : c⁻¹ * morseQuot f z' z ≠ 0 := (hr_sub z hz).2.1
    have hψsq : ψ z ^ 2 = c⁻¹ * morseQuot f z' z := by
      simp only [ψ]
      rw [← Complex.exp_nat_mul]
      have : (2 : ℕ) * (Complex.log (c⁻¹ * morseQuot f z' z) / 2) =
          Complex.log (c⁻¹ * morseQuot f z' z) := by push_cast; ring
      rw [this, Complex.exp_log hne]
    rw [hw_eq, mul_pow, hψsq, hfac z]
    field_simp [hc_ne]
  have hleft : ∀ z ∈ ball z' r, zInv (w z) = z := fun z hz ↦ (hr_sub z hz).2.2.2
  have hzInv_mem_ev : ∀ᶠ u in 𝓝 (0 : ℂ), zInv u ∈ ball z' r := by
    have hcont : ContinuousAt zInv 0 := hzInv_strict.hasDerivAt.continuousAt
    rw [ContinuousAt, hzInv_0] at hcont
    exact hcont.eventually (Metric.ball_mem_nhds z' hr_pos)
  have hright_ev : ∀ᶠ u in 𝓝 (0 : ℂ), w (zInv u) = u := by
    simpa [hw_0] using hw_strict.eventually_right_inverse
  obtain ⟨R, hR_pos, hR_sub⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hright_ev.and hzInv_mem_ev)
  have hzInv_diff : DifferentiableOn ℂ zInv (ball 0 R) := by
    intro u hu
    obtain ⟨hru, hzu⟩ := hR_sub u hu
    have hstrict_z : HasStrictDerivAt w (deriv w (zInv u)) (zInv u) :=
      (hr_sub (zInv u) hzu).1.hasStrictDerivAt
    have hdne_z : deriv w (zInv u) ≠ 0 := (hr_sub (zInv u) hzu).2.2.1
    have hleft_ev : ∀ᶠ x in 𝓝 (zInv u), zInv (w x) = x :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hzu) hleft
    have hinv_u : HasStrictDerivAt zInv (deriv w (zInv u))⁻¹ (w (zInv u)) :=
      hstrict_z.to_local_left_inverse hdne_z hleft_ev
    rw [hru] at hinv_u
    exact hinv_u.hasDerivAt.differentiableAt.differentiableWithinAt
  have hzInv_anOn : AnalyticOnNhd ℂ zInv (ball 0 R) :=
    hzInv_diff.analyticOnNhd isOpen_ball
  exact ⟨zInv, r, R, hr_pos, hR_pos, hw_anOn, hw_0, hw_d1, hquad,
    hzInv_anOn, hzInv_0, hzInv_d1, hR_sub, hleft⟩

/-! ### 3. Taylor remainder, residues, and saddle-point coefficients -/

private lemma iteratedDeriv_pow_lt_zero (k m : ℕ) (hkm : k < m) :
    iteratedDeriv m (fun u : ℂ ↦ u ^ k) 0 = 0 := by
  induction k generalizing m with
  | zero =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [pow_zero]
      rw [iteratedDeriv_succ']
      have : deriv (fun _ : ℂ ↦ (1 : ℂ)) = 0 := by ext; simp
      rw [this, iteratedDeriv_const_zero]
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [iteratedDeriv_succ']
      have hderiv : deriv (fun u : ℂ ↦ u ^ (k + 1)) = fun u ↦ ((k + 1 : ℂ) * u ^ k) := by
        ext u; simp
      rw [hderiv, iteratedDeriv_const_mul_field, ih m (by omega), mul_zero]

private lemma iteratedDeriv_pow_mul_zero :
    ∀ (m : ℕ) {h : ℂ → ℂ}, AnalyticAt ℂ h 0 →
      iteratedDeriv m (fun u : ℂ ↦ u ^ m * h u) 0 = (m.factorial : ℂ) * h 0
  | 0, h, _ => by simp
  | m + 1, h, hh => by
    rw [iteratedDeriv_succ']
    let h₁ : ℂ → ℂ := fun u ↦ ((m + 1 : ℂ) * h u + u * deriv h u)
    have hh₁ : AnalyticAt ℂ h₁ 0 :=
      (analyticAt_const.fun_mul hh).add (analyticAt_id.fun_mul hh.deriv)
    have hderiv_ev : deriv (fun u : ℂ ↦ u ^ (m + 1) * h u) =ᶠ[𝓝 (0 : ℂ)]
        fun u ↦ u ^ m * h₁ u := by
      filter_upwards [hh.eventually_analyticAt] with u hu
      have h1 : HasDerivAt (fun x : ℂ ↦ x ^ (m + 1)) (((m + 1 : ℕ) : ℂ) * u ^ m) u := by
        simpa using (hasDerivAt_id u).fun_pow (m + 1)
      have hmul := (h1.fun_mul hu.differentiableAt.hasDerivAt).deriv
      rw [hmul]
      simp only [h₁, Nat.cast_add, Nat.cast_one]
      ring
    rw [Filter.EventuallyEq.iteratedDeriv_eq m hderiv_ev, iteratedDeriv_pow_mul_zero m hh₁]
    simp only [h₁, zero_mul, add_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    ring

/-- Analytic Taylor remainder factorization at `0`: every function analytic at `0` decomposes as
its degree-`< M` Taylor polynomial plus `u^M * h(u)` for some `h` analytic at `0`. -/
theorem analyticAt_taylor_rem {s : ℂ → ℂ} (hs : AnalyticAt ℂ s 0) :
    ∀ M : ℕ, ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧
      ∀ u, s u = (∑ k ∈ Finset.range M,
        iteratedDeriv k s 0 / (k.factorial : ℂ) * u ^ k) + u ^ M * h u
  | 0 => ⟨s, hs, fun u ↦ by simp⟩
  | M + 1 => by
    obtain ⟨h, hh, hdecomp⟩ := analyticAt_taylor_rem hs M
    have h0 : h 0 = iteratedDeriv M s 0 / (M.factorial : ℂ) := by
      have hEq : s = (fun u ↦ (∑ k ∈ Finset.range M,
          iteratedDeriv k s 0 / (k.factorial : ℂ) * u ^ k) + u ^ M * h u) := funext hdecomp
      have hpoly_an : AnalyticAt ℂ (fun u ↦ ∑ k ∈ Finset.range M,
          iteratedDeriv k s 0 / (k.factorial : ℂ) * u ^ k) 0 :=
        Finset.analyticAt_fun_sum _ fun k _ ↦ analyticAt_const.fun_mul (analyticAt_id.pow k)
      have hrem_an : AnalyticAt ℂ (fun u ↦ u ^ M * h u) 0 := (analyticAt_id.pow M).fun_mul hh
      have hadd := iteratedDeriv_fun_add (n := M) (hpoly_an.contDiffAt.of_le le_top)
        (hrem_an.contDiffAt.of_le le_top)
      have hL : iteratedDeriv M s 0 =
          iteratedDeriv M (fun u ↦ (∑ k ∈ Finset.range M,
            iteratedDeriv k s 0 / (k.factorial : ℂ) * u ^ k) + u ^ M * h u) 0 :=
        congrArg (fun f ↦ iteratedDeriv M f 0) hEq
      have hd_add : iteratedDeriv M s 0 =
          iteratedDeriv M (fun u ↦ ∑ k ∈ Finset.range M,
            iteratedDeriv k s 0 / (k.factorial : ℂ) * u ^ k) 0 +
          iteratedDeriv M (fun u ↦ u ^ M * h u) 0 :=
        hL.trans hadd
      have hd_poly : iteratedDeriv M (fun u ↦ ∑ k ∈ Finset.range M,
          iteratedDeriv k s 0 / (k.factorial : ℂ) * u ^ k) 0 = 0 := by
        rw [iteratedDeriv_fun_sum (fun k _ ↦
          ((analyticAt_const.fun_mul (analyticAt_id.pow k)).contDiffAt.of_le le_top))]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [iteratedDeriv_const_mul_field,
          iteratedDeriv_pow_lt_zero k M (Finset.mem_range.mp hk), mul_zero]
      rw [hd_poly, zero_add, iteratedDeriv_pow_mul_zero M hh] at hd_add
      have hfac_ne : (M.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
      rw [hd_add, mul_div_cancel_left₀ _ hfac_ne]
    refine ⟨dslope h 0, hh.dslope 0, fun u ↦ ?_⟩
    have hstep : u * dslope h 0 u = h u - h 0 := by
      simpa using sub_smul_dslope h 0 u
    rw [Finset.sum_range_succ, hdecomp u]
    have hhu : h u = h 0 + u * dslope h 0 u := by linear_combination -hstep
    rw [hhu, h0]
    ring

/-- Normalized Cauchy contour integral `(2πi)⁻¹ ∮_{C(z', r)} φ(z) dz` extracting the residue at
`z'` when `r > 0` is sufficiently small. -/
def residueAt (z' : ℂ) (φ : ℂ → ℂ) (r : ℝ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ z in C(z', r), φ z

/-- Unapplied definitional equation for `residueAt`. -/
theorem residueAt_def (z' : ℂ) (φ : ℂ → ℂ) :
    residueAt z' φ = fun r ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ z in C(z', r), φ z :=
  (rfl)

/-- Pointwise evaluation of `residueAt`. -/
@[simp] theorem residueAt_apply (z' : ℂ) (φ : ℂ → ℂ) (r : ℝ) :
    residueAt z' φ r = (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ z in C(z', r), φ z :=
  (rfl)

private def morseCoordInv (f : ℂ → ℂ) (z' : ℂ) : ℂ → ℂ := by
  classical
  exact if h : AnalyticAt ℂ f z' ∧ deriv f z' = 0 ∧ deriv (deriv f) z' ≠ 0 then
    (exists_morse_sqrt_coord h.1 h.2.1 h.2.2).choose
  else
    fun _ ↦ z'

private lemma morseCoordInv_spec {f : ℂ → ℂ} {z' : ℂ}
    (hf : AnalyticAt ℂ f z') (hf1 : deriv f z' = 0) (hf2 : deriv (deriv f) z' ≠ 0) :
    let c := deriv (deriv f) z' / 2
    let w := morseCoord f z'
    let zInv := morseCoordInv f z'
    ∃ (r R : ℝ), 0 < r ∧ 0 < R ∧
      AnalyticOnNhd ℂ w (ball z' r) ∧ w z' = 0 ∧ deriv w z' = 1 ∧
      (∀ z ∈ ball z' r, f z - f z' = c * w z ^ 2) ∧
      AnalyticOnNhd ℂ zInv (ball 0 R) ∧ zInv 0 = z' ∧ deriv zInv 0 = 1 ∧
      (∀ u ∈ ball 0 R, w (zInv u) = u ∧ zInv u ∈ ball z' r) ∧
      (∀ z ∈ ball z' r, zInv (w z) = z) := by
  classical
  have h : AnalyticAt ℂ f z' ∧ deriv f z' = 0 ∧ deriv (deriv f) z' ≠ 0 := ⟨hf, hf1, hf2⟩
  dsimp only [morseCoordInv]
  rw [dite_eq_left h]
  exact (exists_morse_sqrt_coord hf hf1 hf2).choose_spec

/-- The `n`-th saddle-point asymptotic coefficient `d_n` of Lemma A.1 in Taylor form:
`i (-1)^n Γ(n + 1/2) s_c^{-(2n+1)} (1/(2n)!) (d/du)^{2n}|_{u=0} (g(zInv u) zInv'(u))`. -/
def saddleCoeff (f g : ℂ → ℂ) (z' s_c : ℂ) (n : ℕ) : ℂ :=
  Complex.I * (-1 : ℂ) ^ n * Complex.Gamma ((n : ℂ) + 1 / 2) * (s_c ^ (2 * n + 1))⁻¹ *
    (iteratedDeriv (2 * n)
      (fun u ↦ g (morseCoordInv f z' u) * deriv (morseCoordInv f z') u) 0 /
      ((2 * n).factorial : ℂ))

/-- Flipping the branch sign `s_c ↦ -s_c` negates every saddle-point coefficient. -/
theorem saddleCoeff_neg_sqrt (f g : ℂ → ℂ) (z' s_c : ℂ) (n : ℕ) :
    saddleCoeff f g z' (-s_c) n = -saddleCoeff f g z' s_c n := by
  simp only [saddleCoeff, Odd.neg_pow (⟨n, rfl⟩ : Odd (2 * n + 1)), inv_neg]
  ring

/-- Taylor-derivative characterization of `saddleCoeff` using any holomorphic local inverse `zInv`
of `morseCoord f z'`. -/
theorem saddleCoeff_eq_iteratedDeriv {f g zInv : ℂ → ℂ} {z' s_c : ℂ} (n : ℕ)
    (hf : AnalyticAt ℂ f z') (hf1 : deriv f z' = 0) (hf2 : deriv (deriv f) z' ≠ 0)
    (hzInv_0 : zInv 0 = z') (hzInv_cont : ContinuousAt zInv 0)
    (hzInv_right : ∀ᶠ u in 𝓝 (0 : ℂ), morseCoord f z' (zInv u) = u) :
    saddleCoeff f g z' s_c n =
      Complex.I * (-1 : ℂ) ^ n * Complex.Gamma ((n : ℂ) + 1 / 2) * (s_c ^ (2 * n + 1))⁻¹ *
        (iteratedDeriv (2 * n) (fun u ↦ g (zInv u) * deriv zInv u) 0 /
          ((2 * n).factorial : ℂ)) := by
  obtain ⟨r, R, hr, hR, _, _, _, _, _, _, _, _, hleft⟩ := morseCoordInv_spec hf hf1 hf2
  have hmem : ∀ᶠ u in 𝓝 (0 : ℂ), zInv u ∈ ball z' r := by
    rw [ContinuousAt, hzInv_0] at hzInv_cont
    exact hzInv_cont.eventually (Metric.ball_mem_nhds z' hr)
  have heq : morseCoordInv f z' =ᶠ[𝓝 (0 : ℂ)] zInv := by
    filter_upwards [hzInv_right, hmem] with u hru hmu
    rw [← hleft (zInv u) hmu, hru]
  have hfun_eq : (fun u ↦ g (morseCoordInv f z' u) * deriv (morseCoordInv f z') u) =ᶠ[𝓝 (0 : ℂ)]
      fun u ↦ g (zInv u) * deriv zInv u := by
    filter_upwards [heq, heq.deriv] with u hu hdu
    rw [hu, hdu]
  simp only [saddleCoeff]
  rw [Filter.EventuallyEq.iteratedDeriv_eq (2 * n) hfun_eq]

private lemma circleIntegral_deriv_div_pow_eq_zero {w : ℂ → ℂ} {z' : ℂ} {ρ : ℝ} (k : ℕ)
    (hk : 1 ≤ k) (hρ : 0 < ρ)
    (hw_diff : ∀ z ∈ sphere z' ρ, DifferentiableAt ℂ w z)
    (hw_cont : ContinuousOn (deriv w) (sphere z' ρ))
    (hw_ne : ∀ z ∈ sphere z' ρ, w z ≠ 0) :
    (∮ z in C(z', ρ), deriv w z / w z ^ (k + 1)) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let F : ℂ → ℂ := fun z ↦ -(((m + 1 : ℕ) : ℂ) * w z ^ (m + 1))⁻¹
  have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hF_deriv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ F (circleMap z' ρ t))
        (deriv (circleMap z' ρ) θ • (deriv w (circleMap z' ρ θ) /
          w (circleMap z' ρ θ) ^ (m + 1 + 1))) θ := by
    intro θ _
    have hmem : circleMap z' ρ θ ∈ sphere z' ρ := circleMap_mem_sphere z' hρ.le θ
    have hne : w (circleMap z' ρ θ) ≠ 0 := hw_ne _ hmem
    have hpow_ne : ((m + 1 : ℕ) : ℂ) * w (circleMap z' ρ θ) ^ (m + 1) ≠ 0 :=
      mul_ne_zero hm_ne (pow_ne_zero _ hne)
    have hF_z : HasDerivAt F (deriv w (circleMap z' ρ θ) /
        w (circleMap z' ρ θ) ^ (m + 1 + 1)) (circleMap z' ρ θ) := by
      have h1 : HasDerivAt (fun z ↦ ((m + 1 : ℕ) : ℂ) * w z ^ (m + 1))
          (((m + 1 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) * w (circleMap z' ρ θ) ^ m *
            deriv w (circleMap z' ρ θ))) (circleMap z' ρ θ) := by
        simpa [mul_assoc] using
          ((hw_diff _ hmem).hasDerivAt.fun_pow (m + 1)).const_mul ((m + 1 : ℕ) : ℂ)
      have h2 := (h1.inv hpow_ne).neg
      convert h2 using 1
      rw [pow_succ (w (circleMap z' ρ θ)) (m + 1), pow_succ (w (circleMap z' ρ θ)) m]
      field_simp [hm_ne, hne]
    have hcm : HasDerivAt (circleMap z' ρ) (deriv (circleMap z' ρ) θ) θ := by
      rw [deriv_circleMap]; exact hasDerivAt_circleMap z' ρ θ
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hF_z.scomp θ hcm
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ deriv (circleMap z' ρ) θ • (deriv w (circleMap z' ρ θ) /
        w (circleMap z' ρ θ) ^ (m + 1 + 1))) volume 0 (2 * Real.pi) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by positivity)]
    have hcm_cont : Continuous (circleMap z' ρ) := continuous_circleMap z' ρ
    have hcm_maps : MapsTo (circleMap z' ρ) (Icc 0 (2 * Real.pi)) (sphere z' ρ) :=
      fun θ _ ↦ circleMap_mem_sphere z' hρ.le θ
    have hd_cm : Continuous (fun θ ↦ deriv (circleMap z' ρ) θ) := by
      have : (fun θ ↦ deriv (circleMap z' ρ) θ) = fun θ ↦ circleMap 0 ρ θ * I := by
        ext θ; exact deriv_circleMap z' ρ θ
      rw [this]
      exact (continuous_circleMap 0 ρ).mul continuous_const
    have hw_c : ContinuousOn (fun z ↦ w z) (sphere z' ρ) :=
      fun z hz ↦ (hw_diff z hz).continuousAt.continuousWithinAt
    refine (hd_cm.continuousOn).fun_smul ((hw_cont.comp hcm_cont.continuousOn hcm_maps).div
      ((hw_c.comp hcm_cont.continuousOn hcm_maps).pow _) fun θ _ ↦
        pow_ne_zero _ (hw_ne _ (circleMap_mem_sphere z' hρ.le θ)))
  rw [circleIntegral, intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
  simp [circleMap, Complex.exp_two_pi_mul_I]

/-- Residue representation of `saddleCoeff` on all sufficiently small circles around `z'`,
matching Eq. (A.3)/(A.21): `d_n = i (-1)^n Γ(n + 1/2) res_{z=z'} g(z)/(s_c w(z))^{2n+1} dz`. -/
theorem saddleCoeff_eq_residueAt {f g : ℂ → ℂ} {z' s_c : ℂ}
    (hf : AnalyticAt ℂ f z') (hf1 : deriv f z' = 0) (hf2 : deriv (deriv f) z' ≠ 0)
    (hg : AnalyticAt ℂ g z') (hs_c : s_c ^ 2 = deriv (deriv f) z' / 2) :
    ∃ ρ₀ > 0, ∀ (n : ℕ) (ρ : ℝ), ρ ∈ Ioo 0 ρ₀ →
      saddleCoeff f g z' s_c n =
        Complex.I * (-1 : ℂ) ^ n * Complex.Gamma ((n : ℂ) + 1 / 2) *
          residueAt z' (fun z ↦ g z / (s_c * morseCoord f z' z) ^ (2 * n + 1)) ρ := by
  obtain ⟨r, R, hr, hR, hw_anOn, hw_0, _, _, hzInv_anOn, hzInv_0, _, _, hleft⟩ :=
    morseCoordInv_spec hf hf1 hf2
  set w := morseCoord f z'
  set zInv := morseCoordInv f z'
  have hc_ne : deriv (deriv f) z' / 2 ≠ 0 := div_ne_zero hf2 (by norm_num)
  have hs_ne : s_c ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hs_c; exact hc_ne hs_c.symm
  obtain ⟨hq_an, _, hq_val⟩ := morseQuot_spec hf hf1
  set ψ : ℂ → ℂ := fun z ↦
    Complex.exp (Complex.log ((deriv (deriv f) z' / 2)⁻¹ * morseQuot f z' z) / 2)
  have hψ_an : AnalyticAt ℂ ψ z' := by
    have hcq_val : (deriv (deriv f) z' / 2)⁻¹ * morseQuot f z' z' = 1 := by
      rw [hq_val, inv_mul_cancel₀ hc_ne]
    have hcq_an : AnalyticAt ℂ (fun z ↦ (deriv (deriv f) z' / 2)⁻¹ * morseQuot f z' z) z' :=
      analyticAt_const.fun_mul hq_an
    have hlog : AnalyticAt ℂ (fun z ↦
        Complex.log ((deriv (deriv f) z' / 2)⁻¹ * morseQuot f z' z)) z' :=
      hcq_an.clog (by rw [hcq_val]; exact Complex.mem_slitPlane_iff.mpr (Or.inl one_pos))
    exact (hlog.fun_div analyticAt_const (by norm_num)).cexp
  have hψ_ne : ∀ z, ψ z ≠ 0 := fun z ↦ Complex.exp_ne_zero _
  have hw_fac : ∀ z, w z = (z - z') * ψ z := fun z ↦ rfl
  have hw_maps_ev : ∀ᶠ z in 𝓝 z', w z ∈ ball 0 R := by
    have hcont : ContinuousAt w z' := (hw_anOn z' (mem_ball_self hr)).continuousAt
    rw [ContinuousAt, hw_0] at hcont
    exact hcont.eventually (Metric.ball_mem_nhds 0 hR)
  have hall : ∀ᶠ z in 𝓝 z',
      z ∈ ball z' r ∧ w z ∈ ball 0 R ∧ AnalyticAt ℂ g z ∧ AnalyticAt ℂ ψ z :=
    Filter.Eventually.and (Metric.ball_mem_nhds z' hr)
      (hw_maps_ev.and (hg.eventually_analyticAt.and hψ_an.eventually_analyticAt))
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.eventually_nhds_iff_ball.mp hall
  refine ⟨ρ₀, hρ₀_pos, fun n ρ hρ ↦ ?_⟩
  have hρ_pos : 0 < ρ := hρ.1
  have hcb_sub : closedBall z' ρ ⊆ ball z' ρ₀ := closedBall_subset_ball hρ.2
  have hcb_r : closedBall z' ρ ⊆ ball z' r := fun z hz ↦ (hρ₀_sub z (hcb_sub hz)).1
  have hcb_wR : ∀ z ∈ closedBall z' ρ, w z ∈ ball 0 R := fun z hz ↦ (hρ₀_sub z (hcb_sub hz)).2.1
  have hcb_g : ∀ z ∈ closedBall z' ρ, AnalyticAt ℂ g z :=
    fun z hz ↦ (hρ₀_sub z (hcb_sub hz)).2.2.1
  have hcb_ψ : ∀ z ∈ closedBall z' ρ, AnalyticAt ℂ ψ z :=
    fun z hz ↦ (hρ₀_sub z (hcb_sub hz)).2.2.2
  set s : ℂ → ℂ := fun u ↦ g (zInv u) * deriv zInv u
  have hs_an0 : AnalyticAt ℂ s 0 := by
    have hzInv0 : AnalyticAt ℂ zInv 0 := hzInv_anOn 0 (mem_ball_self hR)
    have hgz : AnalyticAt ℂ (fun u ↦ g (zInv u)) 0 := by
      rw [← hzInv_0] at hg; exact hg.fun_comp hzInv0
    exact hgz.fun_mul hzInv0.deriv
  set m := 2 * n
  obtain ⟨hrem, hhrem_an, hrem_eq⟩ := analyticAt_taylor_rem hs_an0 (m + 1)
  have hsw : ∀ z ∈ closedBall z' ρ, s (w z) * deriv w z = g z := fun z hz ↦ by
    have hzr : z ∈ ball z' r := hcb_r hz
    have hwu : w z ∈ ball 0 R := hcb_wR z hz
    have hcomp : HasDerivAt (zInv ∘ w) (deriv zInv (w z) * deriv w z) z :=
      (hzInv_anOn (w z) hwu).differentiableAt.hasDerivAt.comp z
        (hw_anOn z hzr).differentiableAt.hasDerivAt
    have hcomp_id : HasDerivAt (zInv ∘ w) 1 z :=
      (hasDerivAt_id z).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hzr) hleft)
    have hprod : deriv zInv (w z) * deriv w z = 1 := hcomp.unique hcomp_id
    simp only [s, hleft z hzr, mul_assoc, hprod, mul_one]
  have hw_ne_punct : ∀ z ∈ closedBall z' ρ, z ≠ z' → w z ≠ 0 := fun z _ hne ↦ by
    rw [hw_fac z]; exact mul_ne_zero (sub_ne_zero.mpr hne) (hψ_ne z)
  have hrem_hol : ∀ z ∈ closedBall z' ρ, z ≠ z' →
      DifferentiableAt ℂ (fun x ↦ hrem (w x) * deriv w x) z := fun z hz hne ↦ by
    have hzr : z ∈ ball z' r := hcb_r hz
    have hwu : w z ∈ ball 0 R := hcb_wR z hz
    have hwne : w z ≠ 0 := hw_ne_punct z hz hne
    have hs_at : DifferentiableAt ℂ s (w z) := by
      have hg_at : DifferentiableAt ℂ g (zInv (w z)) := by
        rw [hleft z hzr]; exact (hcb_g z hz).differentiableAt
      exact (hg_at.comp (w z) (hzInv_anOn (w z) hwu).differentiableAt).fun_mul
        ((hzInv_anOn (w z) hwu).deriv.differentiableAt)
    have hrem_at : DifferentiableAt ℂ hrem (w z) := by
      have heq_rem : hrem =ᶠ[𝓝 (w z)] fun u ↦
          (s u - ∑ k ∈ Finset.range (m + 1),
            iteratedDeriv k s 0 / (k.factorial : ℂ) * u ^ k) / u ^ (m + 1) := by
        filter_upwards [isOpen_ne.mem_nhds hwne] with u hu
        have hu_pow : u ^ (m + 1) ≠ 0 := pow_ne_zero _ hu
        have := hrem_eq u
        rw [eq_div_iff hu_pow]; linear_combination -this
      have hnum : DifferentiableAt ℂ (fun u ↦ s u - ∑ k ∈ Finset.range (m + 1),
          iteratedDeriv k s 0 / (k.factorial : ℂ) * u ^ k) (w z) :=
        hs_at.sub (DifferentiableAt.fun_sum fun k _ ↦
          (differentiableAt_const _).fun_mul (differentiableAt_id.pow k))
      exact (hnum.div (differentiableAt_id.pow (m + 1)) (pow_ne_zero _ hwne)).congr_of_eventuallyEq
        heq_rem
    exact (hrem_at.comp z (hw_anOn z hzr).differentiableAt).fun_mul
      (hw_anOn z hzr).deriv.differentiableAt
  have hrem_cont : ContinuousOn (fun x ↦ hrem (w x) * deriv w x) (closedBall z' ρ) := by
    intro z hz
    by_cases hzz' : z = z'
    · have hz'r : z' ∈ ball z' r := hcb_r (by simpa [hzz'] using hz)
      rw [hzz']
      have hw0_cont : ContinuousAt w z' := (hw_anOn z' hz'r).continuousAt
      have h1 : ContinuousAt (fun x ↦ hrem (w x)) z' := by
        have : ContinuousAt hrem (w z') := by rw [hw_0]; exact hhrem_an.continuousAt
        exact this.comp hw0_cont
      exact (h1.mul (hw_anOn z' hz'r).deriv.continuousAt).continuousWithinAt
    · exact (hrem_hol z hz hzz').continuousAt.continuousWithinAt
  have hint_rem : (∮ z in C(z', ρ), hrem (w z) * deriv w z) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hρ_pos.le
      (Set.countable_singleton z') hrem_cont fun z ⟨hzb, hzne⟩ ↦
        hrem_hol z (ball_subset_closedBall hzb) (by simpa using hzne)
  have hint_log : (∮ z in C(z', ρ), deriv w z / w z) = 2 * Real.pi * Complex.I := by
    have hsplit : ∀ z ∈ sphere z' ρ,
        deriv w z / w z = (z - z')⁻¹ + deriv ψ z / ψ z := fun z hz ↦ by
      have hne : z - z' ≠ 0 := sub_ne_zero.mpr (by
        intro h0; rw [mem_sphere, h0, dist_self] at hz; linarith)
      have hdw : deriv w z = ψ z + (z - z') * deriv ψ z := by
        have h1 : HasDerivAt (fun x ↦ (x - z') * ψ x) (1 * ψ z + (z - z') * deriv ψ z) z :=
          ((hasDerivAt_id z).sub_const z').fun_mul
            (hcb_ψ z (sphere_subset_closedBall hz)).differentiableAt.hasDerivAt
        simpa [funext hw_fac] using h1.deriv
      rw [hdw, hw_fac z]
      field_simp [hne, hψ_ne z]
    rw [circleIntegral.integral_congr hρ_pos.le hsplit]
    have hint1 : CircleIntegrable (fun z ↦ (z - z')⁻¹) z' ρ := by
      refine ContinuousOn.circleIntegrable hρ_pos.le fun z hz ↦ ?_
      have hne : z - z' ≠ 0 := sub_ne_zero.mpr (by
        intro h0; rw [mem_sphere, h0, dist_self] at hz; linarith)
      exact ((continuousAt_id.sub continuousAt_const).inv₀ hne).continuousWithinAt
    have hint2 : CircleIntegrable (fun z ↦ deriv ψ z / ψ z) z' ρ := by
      refine ContinuousOn.circleIntegrable hρ_pos.le fun z hz ↦ ?_
      have hψz := hcb_ψ z (sphere_subset_closedBall hz)
      exact (hψz.deriv.continuousAt.div hψz.continuousAt (hψ_ne z)).continuousWithinAt
    have hadd_log := circleIntegral.integral_add hint1 hint2
    rw [hadd_log]
    have hψ_zero : (∮ z in C(z', ρ), deriv ψ z / ψ z) = 0 :=
      Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hρ_pos.le
        Set.countable_empty
        (fun z hz ↦ ((hcb_ψ z hz).deriv.continuousAt.div
          (hcb_ψ z hz).continuousAt (hψ_ne z)).continuousWithinAt)
        fun z ⟨hzb, _⟩ ↦
          ((hcb_ψ z (ball_subset_closedBall hzb)).deriv.differentiableAt.div
            (hcb_ψ z (ball_subset_closedBall hzb)).differentiableAt (hψ_ne z))
    rw [hψ_zero, add_zero, circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hρ_pos)]
  have hmain_int : (∮ z in C(z', ρ), g z / w z ^ (m + 1)) =
      2 * Real.pi * Complex.I * (iteratedDeriv m s 0 / (m.factorial : ℂ)) := by
    have hdecomp_sphere : ∀ z ∈ sphere z' ρ,
        g z / w z ^ (m + 1) =
          (∑ k ∈ Finset.range m,
            (iteratedDeriv k s 0 / (k.factorial : ℂ)) * (deriv w z / w z ^ (m - k + 1))) +
          (iteratedDeriv m s 0 / (m.factorial : ℂ)) * (deriv w z / w z) +
          hrem (w z) * deriv w z := fun z hz ↦ by
      have hzb : z ∈ closedBall z' ρ := sphere_subset_closedBall hz
      have hne : z ≠ z' := by
        intro h0; rw [mem_sphere, h0, dist_self] at hz; linarith
      have hwne : w z ≠ 0 := hw_ne_punct z hzb hne
      have h1 := hrem_eq (w z)
      have h2 : g z = s (w z) * deriv w z := (hsw z hzb).symm
      rw [h2, h1, Finset.sum_range_succ, add_mul, add_mul, Finset.sum_mul, add_div, add_div,
        Finset.sum_div]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkm : k < m := Finset.mem_range.mp hk
          have hexp : m + 1 = k + (m - k + 1) := by omega
          rw [hexp, pow_add]
          field_simp [pow_ne_zero _ hwne]
        · rw [pow_succ]
          field_simp [pow_ne_zero _ hwne]
      · field_simp [pow_ne_zero _ hwne]
    rw [circleIntegral.integral_congr hρ_pos.le hdecomp_sphere]
    have hw_sp_diff : ∀ z ∈ sphere z' ρ, DifferentiableAt ℂ w z :=
      fun z hz ↦ (hw_anOn z (hcb_r (sphere_subset_closedBall hz))).differentiableAt
    have hdw_sp_cont : ContinuousOn (deriv w) (sphere z' ρ) := fun z hz ↦
      (hw_anOn z (hcb_r (sphere_subset_closedBall hz))).deriv.continuousAt.continuousWithinAt
    have hw_sp_ne : ∀ z ∈ sphere z' ρ, w z ≠ 0 :=
      fun z hz ↦ hw_ne_punct z (sphere_subset_closedBall hz) (by
        intro h0; rw [mem_sphere, h0, dist_self] at hz; linarith)
    have hci_term : ∀ (a : ℂ) (j : ℕ),
        CircleIntegrable (fun z ↦ a * (deriv w z / w z ^ (j + 1))) z' ρ :=
      fun a j ↦ ContinuousOn.circleIntegrable hρ_pos.le
        (continuousOn_const.mul (hdw_sp_cont.div
          (ContinuousOn.pow (fun z hz ↦ (hw_sp_diff z hz).continuousAt.continuousWithinAt) (j + 1))
          fun z hz ↦ pow_ne_zero _ (hw_sp_ne z hz)))
    have hci_sum : ∀ N : ℕ, CircleIntegrable
        (fun z ↦ ∑ k ∈ Finset.range N,
          (iteratedDeriv k s 0 / (k.factorial : ℂ)) * (deriv w z / w z ^ (m - k + 1))) z' ρ :=
      fun N ↦ CircleIntegrable.fun_sum _ fun k _ ↦
        hci_term (iteratedDeriv k s 0 / (k.factorial : ℂ)) (m - k)
    have hci_mid : CircleIntegrable
        (fun z ↦ (iteratedDeriv m s 0 / (m.factorial : ℂ)) * (deriv w z / w z)) z' ρ := by
      simpa only [zero_add, pow_one] using hci_term (iteratedDeriv m s 0 / (m.factorial : ℂ)) 0
    have hci_rem : CircleIntegrable (fun z ↦ hrem (w z) * deriv w z) z' ρ :=
      (hrem_cont.mono sphere_subset_closedBall).circleIntegrable hρ_pos.le
    have hadd1 := circleIntegral.integral_add ((hci_sum m).fun_add hci_mid) hci_rem
    have hadd2 := circleIntegral.integral_add (hci_sum m) hci_mid
    have hsum_int : ∀ N : ℕ, (∮ z in C(z', ρ), ∑ k ∈ Finset.range N,
          (iteratedDeriv k s 0 / (k.factorial : ℂ)) * (deriv w z / w z ^ (m - k + 1))) =
        ∑ k ∈ Finset.range N, (∮ z in C(z', ρ),
          (iteratedDeriv k s 0 / (k.factorial : ℂ)) * (deriv w z / w z ^ (m - k + 1))) := by
      intro N
      induction N with
      | zero => simp [circleIntegral]
      | succ N ih =>
        simp_rw [Finset.sum_range_succ]
        rw [circleIntegral.integral_add (hci_sum N)
          (hci_term (iteratedDeriv N s 0 / (N.factorial : ℂ)) (m - N)), ih]
    rw [hadd1, hint_rem, add_zero, hadd2, hsum_int m]
    have hsum_zero : ∑ k ∈ Finset.range m,
        (∮ z in C(z', ρ),
          (iteratedDeriv k s 0 / (k.factorial : ℂ)) * (deriv w z / w z ^ (m - k + 1))) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [circleIntegral.integral_const_mul,
        circleIntegral_deriv_div_pow_eq_zero (m - k) (by have := Finset.mem_range.mp hk; omega)
          hρ_pos hw_sp_diff hdw_sp_cont hw_sp_ne, mul_zero]
    rw [hsum_zero, zero_add, circleIntegral.integral_const_mul, hint_log, mul_comm]
  have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  simp only [saddleCoeff, residueAt_apply]
  have hpull : (∮ z in C(z', ρ), g z / (s_c * w z) ^ (2 * n + 1)) =
      (s_c ^ (2 * n + 1))⁻¹ * (∮ z in C(z', ρ), g z / w z ^ (2 * n + 1)) := by
    rw [← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hρ_pos.le fun z _ ↦ ?_
    rw [mul_pow]; ring
  have hs_eq : (fun u ↦ g (morseCoordInv f z' u) * deriv (morseCoordInv f z') u) = s := rfl
  have hm_eq : 2 * n = m := rfl
  rw [hpull, hmain_int, hs_eq, hm_eq]
  field_simp [hpi_ne, pow_ne_zero (2 * n + 1) hs_ne]

end Papers.arxiv_2203_13142
