module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein Nassar, Andrew N. Norris, Guoliang
   Huang, "Waves over a periodic progressive modulation: A python tutorial", arXiv:2211.06294,
   https://arxiv.org/abs/2211.06294. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06294.CriticalModulation

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Heterogeneous Non-Parity Witness, Willis Dispersion, and Effective Wave PDE

This module formalizes the heterogeneous non-parity witness from Section 4.4 and the Willis
dispersion relation and wave operator from Section 4.5 (lines 703--720) of Nassar, Norris, and
Huang (`arXiv:2211.06294v1`) under standard Lean axioms:

1. **Heterogeneous non-parity witness (`hetero_nonparity_witness`)**:
   for `k(x) = ρ(x) = 2 + cos x` (`L = 2π`) and every `c ∈ (0, 1)`, both `s_+(c) + s_-(c) > 0`
   and `v_+(ŝ) + v_-(-ŝ) > 0`.
2. **Willis wave operator (`planeWave`, `willisWaveOperator`)**:
   exact action `willisWaveOperator_planeWave` of `k^e ∂_xx + 2 W ∂_xt - ρ^e ∂_tt` on plane
   waves `exp(i (q x - ω t))` and equivalence with `(ω - s_+ q)(ω - s_- q) = 0`
   (`willisWaveOperator_eq_zero_iff_dispersion_iff`).
3. **Willis coupling necessity (`continuum_willis_necessity`)**:
   `W ≠ 0 ↔ s_+ + s_- ≠ 0` (`willisCoupling_ne_zero_iff`), negative effective stiffness in the
   co-propagating regime (`willisStiff_neg_of_copropagating`), breakdown of the non-dispersive
   wave operator `k^e u_xx - ρ^e u_tt = 0` whenever `s_- < s_+` and `s_+ + s_- ≠ 0`, and
   recovery of the exact dispersion relation by the Willis wave equation.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.06294v1`), Section 4.4
and Section 4.5 (lines 703--720).

## Formalization Notes

None in this module (Erratum 3 and Erratum 4 are proved in `AcousticCovariance` and
`CriticalModulation`, respectively).
-/

public section

namespace Papers.arxiv_2211_06294

open Filter Topology

noncomputable section

/-! ### Heterogeneous Non-Parity Witness -/

section HeteroNonparity

/-- Concrete heterogeneous non-parity witness `k(x) = ρ(x) = 2 + cos x` (`L = 2π`) from
Section 4.4 & Section 4.5: for every `c ∈ (0, 1)`, BOTH `s_+(c) + s_-(c) > 0` AND
`shearedGroupVel k ρ (2π) c ŝ + shearedGroupVel k ρ (2π) c (-ŝ) > 0`. -/
theorem hetero_nonparity_witness {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    0 < modulatedAcousticPlus erratum4Stiff erratum4Stiff (2 * Real.pi) c +
      modulatedAcousticMinus erratum4Stiff erratum4Stiff (2 * Real.pi) c ∧
    0 < shearedGroupVel erratum4Stiff erratum4Stiff (2 * Real.pi) c
        (fictitiousAcousticSpeed erratum4Stiff erratum4Stiff (2 * Real.pi) c) +
      shearedGroupVel erratum4Stiff erratum4Stiff (2 * Real.pi) c
        (-fictitiousAcousticSpeed erratum4Stiff erratum4Stiff (2 * Real.pi) c) := by
  have hL : (0 : ℝ) < 2 * Real.pi := by positivity
  have hk_cont : ContinuousOn erratum4Stiff (Set.Icc 0 (2 * Real.pi)) :=
    contDiff_erratum4Stiff.continuous.continuousOn
  have hk_pos : ∀ x ∈ Set.Icc 0 (2 * Real.pi), 0 < erratum4Stiff x :=
    fun x _ ↦ erratum4Stiff_pos x
  have hs_eq : ∀ x, localSoundSpeed erratum4Stiff erratum4Stiff x = 1 := fun x ↦ by
    rw [localSoundSpeed_apply, div_self (erratum4Stiff_pos x).ne', Real.sqrt_one]
  have hc_abs : ∀ x ∈ Set.Icc 0 (2 * Real.pi),
      |c| < localSoundSpeed erratum4Stiff erratum4Stiff x :=
    fun x _ ↦ by rw [abs_of_pos hc0, hs_eq x]; exact hc1
  have hden_s : 1 - c ^ 2 ≠ 0 := by nlinarith
  have hden_p : 0 < 1 - c ^ 2 := by nlinarith
  have hα : cellAvg (2 * Real.pi)
      (fun x ↦ c / (localSoundSpeed erratum4Stiff erratum4Stiff x ^ 2 - c ^ 2)) =
      c / (1 - c ^ 2) :=
    (cellAvg_congr_Icc hL.le (fun x _ ↦ by rw [hs_eq x, one_pow])).trans (cellAvg_const hL.ne' _)
  have hβ : cellAvg (2 * Real.pi)
      (fun x ↦ localSoundSpeed erratum4Stiff erratum4Stiff x ^ 2 /
        (localSoundSpeed erratum4Stiff erratum4Stiff x ^ 2 - c ^ 2)) = (1 - c ^ 2)⁻¹ :=
    (cellAvg_congr_Icc hL.le (fun x _ ↦ by rw [hs_eq x, one_pow, one_div])).trans
      (cellAvg_const hL.ne' _)
  set M := cellAvg (2 * Real.pi) erratum4Stiff *
    cellAvg (2 * Real.pi) (fun x ↦ (erratum4Stiff x)⁻¹)
  have hnonconst : ∃ x₁ ∈ Set.Icc 0 (2 * Real.pi), ∃ x₂ ∈ Set.Icc 0 (2 * Real.pi),
      erratum4Stiff x₁ ≠ erratum4Stiff x₂ :=
    ⟨0, Set.left_mem_Icc.2 hL.le, Real.pi, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩,
      by simp [erratum4Stiff_apply]; norm_num⟩
  have hM_gt_one : 1 < M := one_lt_cellAvg_mul_cellAvg_inv hL hk_cont hk_pos hnonconst
  have hM_pos : 0 < M := lt_trans zero_lt_one hM_gt_one
  have hρ_bar : cellAvg (2 * Real.pi) (fictitiousDensity erratum4Stiff erratum4Stiff c) =
      (1 - c ^ 2)⁻¹ * cellAvg (2 * Real.pi) erratum4Stiff := by
    rw [← cellAvg_const_mul]
    exact cellAvg_congr_Icc hL.le fun x _ ↦ by
      rw [fictitiousDensity_apply, hs_eq x, one_pow, mul_one, div_eq_inv_mul]
  have hk_bar :
      cellAvg (2 * Real.pi) (fun x ↦ (fictitiousStiff erratum4Stiff erratum4Stiff c x)⁻¹) =
        (1 - c ^ 2)⁻¹ * cellAvg (2 * Real.pi) (fun x ↦ (erratum4Stiff x)⁻¹) := by
    rw [← cellAvg_const_mul]
    exact cellAvg_congr_Icc hL.le fun x _ ↦ by
      rw [fictitiousStiff_apply, hs_eq x, one_pow, div_one, mul_inv, mul_comm]
  have hsHat_sq : fictitiousAcousticSpeed erratum4Stiff erratum4Stiff (2 * Real.pi) c ^ 2 =
      (1 - c ^ 2) ^ 2 / M := by
    rw [fictitiousAcousticSpeed_sq hL hk_pos hk_pos hc_abs, hρ_bar, hk_bar]
    dsimp only [M]; field_simp [hden_s, hM_pos.ne']
  have hsHat_pos := fictitiousAcousticSpeed_pos hL hk_cont hk_cont hk_pos hk_pos hc_abs
  set sHat := fictitiousAcousticSpeed erratum4Stiff erratum4Stiff (2 * Real.pi) c
  have hsHat_lt : sHat < 1 - c ^ 2 := by
    have hsq : sHat ^ 2 < (1 - c ^ 2) ^ 2 := by
      rw [hsHat_sq]; exact div_lt_self (pow_pos hden_p 2) hM_gt_one
    exact lt_of_abs_lt (abs_lt_of_sq_lt_sq hsq hden_p.le)
  have hmul_lt_c : (c / (1 - c ^ 2)) * sHat < c := by
    calc
      (c / (1 - c ^ 2)) * sHat < (c / (1 - c ^ 2)) * (1 - c ^ 2) :=
        mul_lt_mul_of_pos_left hsHat_lt (div_pos hc0 hden_p)
      _ = c := div_mul_cancel₀ c hden_s
  have hmul_pos : 0 < (c / (1 - c ^ 2)) * sHat := mul_pos (div_pos hc0 hden_p) hsHat_pos
  have h1_pos : 0 < 1 + (c / (1 - c ^ 2)) * sHat := by linarith
  have h2_pos : 0 < 1 - (c / (1 - c ^ 2)) * sHat := by linarith
  have hshear_num : 0 < c - (c / (1 - c ^ 2)) * (1 + c * (c / (1 - c ^ 2))) * sHat ^ 2 := by
    have hsimp : 1 + c * (c / (1 - c ^ 2)) = (1 - c ^ 2)⁻¹ := by field_simp [hden_s]; ring
    have hprod : (c / (1 - c ^ 2)) * (1 + c * (c / (1 - c ^ 2))) * sHat ^ 2 = c / M := by
      rw [hsimp, hsHat_sq]; field_simp [hden_s, hM_pos.ne']
    rw [hprod]; linarith [div_lt_self hc0 hM_gt_one]
  have hshear_pos :
      0 < shearedGroupVel erratum4Stiff erratum4Stiff (2 * Real.pi) c sHat +
        shearedGroupVel erratum4Stiff erratum4Stiff (2 * Real.pi) c (-sHat) := by
    have hsum := shearedGroupVel_add_neg erratum4Stiff erratum4Stiff (2 * Real.pi) c sHat
      (by rw [hα]; exact h1_pos.ne') (by rw [hα]; exact h2_pos.ne')
    dsimp only at hsum; rw [hα] at hsum; rw [hsum]
    exact div_pos (mul_pos two_pos hshear_num) (mul_pos h1_pos h2_pos)
  have hmod_eq :
      modulatedAcousticPlus erratum4Stiff erratum4Stiff (2 * Real.pi) c +
        modulatedAcousticMinus erratum4Stiff erratum4Stiff (2 * Real.pi) c =
      shearedGroupVel erratum4Stiff erratum4Stiff (2 * Real.pi) c sHat +
        shearedGroupVel erratum4Stiff erratum4Stiff (2 * Real.pi) c (-sHat) := by
    rw [modulatedAcousticPlus_apply, modulatedAcousticMinus_apply,
      shearedGroupVel_apply, shearedGroupVel_apply, hα, hβ]
    set a := c / (1 - c ^ 2)
    have h1' : 1 + a * (-sHat) = 1 - a * sHat := by ring
    have h2' : 1 + sHat * a = 1 + a * sHat := by ring
    have h3' : 1 - sHat * a = 1 - a * sHat := by ring
    rw [h1', h2', h3']
    have ha1 : 1 + a * sHat ≠ 0 := h1_pos.ne'
    have ha2 : 1 - a * sHat ≠ 0 := h2_pos.ne'
    have hterm1 : (c + sHat * (1 - c ^ 2)⁻¹) / (1 + a * sHat) =
        c + sHat / (1 + a * sHat) := by
      rw [eq_comm, add_div' _ _ _ ha1]; congr 1
      calc
        c * (1 + a * sHat) + sHat = c + sHat * (1 + c * a) := by ring
        _ = c + sHat * (1 - c ^ 2)⁻¹ := by
          congr 2; dsimp only [a]; field_simp [hden_s]; ring
    have hterm2 : (c - sHat * (1 - c ^ 2)⁻¹) / (1 - a * sHat) =
        c + -sHat / (1 - a * sHat) := by
      rw [eq_comm, add_div' _ _ _ ha2]; congr 1
      calc
        c * (1 - a * sHat) + -sHat = c - sHat * (1 + c * a) := by ring
        _ = c - sHat * (1 - c ^ 2)⁻¹ := by
          congr 2; dsimp only [a]; field_simp [hden_s]; ring
    rw [hterm1, hterm2]
  exact ⟨hmod_eq ▸ hshear_pos, hshear_pos⟩

end HeteroNonparity

/-! ### Willis Dispersion Relation and Effective Wave PDE -/

section WillisWaveEquation

private lemma willisDispersion_factor_iff (s_p s_m ω q : ℝ) :
    (ω - s_p * q) * (ω - s_m * q) = 0 ↔
      ω ^ 2 - (s_p + s_m) * ω * q + s_m * s_p * q ^ 2 = 0 := by
  rw [show (ω - s_p * q) * (ω - s_m * q) =
    ω ^ 2 - (s_p + s_m) * ω * q + s_m * s_p * q ^ 2 by ring]

/-- Plane-wave field `u(x, t) = exp(i (q x - ω t))`. -/
def planeWave (q ω x t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((q : ℂ) * (x : ℂ) - (ω : ℂ) * (t : ℂ)))

theorem planeWave_def (q ω : ℝ) :
    planeWave q ω = fun (x t : ℝ) ↦
      Complex.exp (Complex.I * ((q : ℂ) * (x : ℂ) - (ω : ℂ) * (t : ℂ))) := by rfl

@[simp, grind =] theorem planeWave_apply (q ω x t : ℝ) :
    planeWave q ω x t =
      Complex.exp (Complex.I * ((q : ℂ) * (x : ℂ) - (ω : ℂ) * (t : ℂ))) := by
  rfl

/-- Effective Willis wave operator `k^e u_xx + 2 W u_xt - ρ^e u_tt` (`main.tex`, line 717). -/
def willisWaveOperator (k_e W ρ_e : ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (k_e : ℂ) * deriv (fun x' ↦ deriv (fun x'' ↦ u x'' t) x') x +
    2 * (W : ℂ) * deriv (fun t' ↦ deriv (fun x' ↦ u x' t') x) t -
    (ρ_e : ℂ) * deriv (fun t' ↦ deriv (fun t'' ↦ u x t'') t') t

theorem willisWaveOperator_def (k_e W ρ_e : ℝ) :
    willisWaveOperator k_e W ρ_e = fun u x t ↦
      (k_e : ℂ) * deriv (fun x' ↦ deriv (fun x'' ↦ u x'' t) x') x +
        2 * (W : ℂ) * deriv (fun t' ↦ deriv (fun x' ↦ u x' t') x) t -
        (ρ_e : ℂ) * deriv (fun t' ↦ deriv (fun t'' ↦ u x t'') t') t := by rfl

@[simp, grind =] theorem willisWaveOperator_apply (k_e W ρ_e : ℝ) (u : ℝ → ℝ → ℂ)
    (x t : ℝ) :
    willisWaveOperator k_e W ρ_e u x t =
      (k_e : ℂ) * deriv (fun x' ↦ deriv (fun x'' ↦ u x'' t) x') x +
        2 * (W : ℂ) * deriv (fun t' ↦ deriv (fun x' ↦ u x' t') x) t -
        (ρ_e : ℂ) * deriv (fun t' ↦ deriv (fun t'' ↦ u x t'') t') t := by rfl

private lemma hasDerivAt_planeWave_x (q ω x t : ℝ) :
    HasDerivAt (fun x' ↦ planeWave q ω x' t)
      (Complex.I * (q : ℂ) * planeWave q ω x t) x := by
  have h1 : HasDerivAt (fun x' : ℝ ↦ (x' : ℂ)) (1 : ℂ) x := (hasDerivAt_id x).ofReal_comp
  have harg : HasDerivAt (fun x' : ℝ ↦ Complex.I * ((q : ℂ) * (x' : ℂ) - (ω : ℂ) * (t : ℂ)))
      (Complex.I * (q : ℂ)) x := by
    convert ((h1.const_mul (q : ℂ)).sub_const ((ω : ℂ) * (t : ℂ))).const_mul Complex.I using 1
    simp
  simpa [planeWave_apply, mul_comm] using harg.cexp

private lemma hasDerivAt_planeWave_t (q ω x t : ℝ) :
    HasDerivAt (fun t' ↦ planeWave q ω x t')
      (-Complex.I * (ω : ℂ) * planeWave q ω x t) t := by
  have h1 : HasDerivAt (fun t' : ℝ ↦ (t' : ℂ)) (1 : ℂ) t := (hasDerivAt_id t).ofReal_comp
  have harg : HasDerivAt (fun t' : ℝ ↦ Complex.I * ((q : ℂ) * (x : ℂ) - (ω : ℂ) * (t' : ℂ)))
      (-Complex.I * (ω : ℂ)) t := by
    convert ((hasDerivAt_const t ((q : ℂ) * (x : ℂ))).sub (h1.const_mul (ω : ℂ))).const_mul
      Complex.I using 1
    ring
  simpa [planeWave_apply, mul_comm] using harg.cexp

/-- Exact evaluation of `willisWaveOperator` on the plane wave `exp(i (q x - ω t))`:
`(k^e ∂_xx + 2 W ∂_xt - ρ^e ∂_tt) exp(i(qx - ωt)) =`
`(ρ^e ω^2 + 2 W ω q - k^e q^2) exp(i(qx - ωt))`. -/
theorem willisWaveOperator_planeWave (k_e W ρ_e q ω x t : ℝ) :
    willisWaveOperator k_e W ρ_e (planeWave q ω) x t =
      (((ρ_e : ℂ) * (ω : ℂ) ^ 2 + 2 * (W : ℂ) * (ω : ℂ) * (q : ℂ) -
        (k_e : ℂ) * (q : ℂ) ^ 2) * planeWave q ω x t) := by
  have hdxx : deriv (fun x' ↦ deriv (fun x'' ↦ planeWave q ω x'' t) x') x =
      -((q : ℂ) ^ 2) * planeWave q ω x t := by
    rw [show (fun x' ↦ deriv (fun x'' ↦ planeWave q ω x'' t) x') =
      fun x' ↦ Complex.I * (q : ℂ) * planeWave q ω x' t from
        funext fun x' ↦ (hasDerivAt_planeWave_x q ω x' t).deriv]
    convert ((hasDerivAt_planeWave_x q ω x t).const_mul (Complex.I * (q : ℂ))).deriv using 1
    calc
      -((q : ℂ) ^ 2) * planeWave q ω x t
          = (Complex.I ^ 2) * (q : ℂ) ^ 2 * planeWave q ω x t := by rw [Complex.I_sq]; ring
      _ = Complex.I * (q : ℂ) * (Complex.I * (q : ℂ) * planeWave q ω x t) := by ring
  have hdxt : deriv (fun t' ↦ deriv (fun x' ↦ planeWave q ω x' t') x) t =
      (q : ℂ) * (ω : ℂ) * planeWave q ω x t := by
    rw [show (fun t' ↦ deriv (fun x' ↦ planeWave q ω x' t') x) =
      fun t' ↦ Complex.I * (q : ℂ) * planeWave q ω x t' from
        funext fun t' ↦ (hasDerivAt_planeWave_x q ω x t').deriv]
    convert ((hasDerivAt_planeWave_t q ω x t).const_mul (Complex.I * (q : ℂ))).deriv using 1
    calc
      (q : ℂ) * (ω : ℂ) * planeWave q ω x t
          = -(Complex.I ^ 2) * (q : ℂ) * (ω : ℂ) * planeWave q ω x t := by
            rw [Complex.I_sq]; ring
      _ = Complex.I * (q : ℂ) * (-Complex.I * (ω : ℂ) * planeWave q ω x t) := by ring
  have hdtt : deriv (fun t' ↦ deriv (fun t'' ↦ planeWave q ω x t'') t') t =
      -((ω : ℂ) ^ 2) * planeWave q ω x t := by
    rw [show (fun t' ↦ deriv (fun t'' ↦ planeWave q ω x t'') t') =
      fun t' ↦ -Complex.I * (ω : ℂ) * planeWave q ω x t' from
        funext fun t' ↦ (hasDerivAt_planeWave_t q ω x t').deriv]
    convert ((hasDerivAt_planeWave_t q ω x t).const_mul (-Complex.I * (ω : ℂ))).deriv using 1
    calc
      -((ω : ℂ) ^ 2) * planeWave q ω x t
          = (Complex.I ^ 2) * (ω : ℂ) ^ 2 * planeWave q ω x t := by rw [Complex.I_sq]; ring
      _ = -Complex.I * (ω : ℂ) * (-Complex.I * (ω : ℂ) * planeWave q ω x t) := by ring
  rw [willisWaveOperator_apply, hdxx, hdxt, hdtt]; ring

/-- A plane wave `exp(i(qx - ωt))` satisfies the Willis PDE
`k^e u_xx + 2 W u_xt - ρ^e u_tt = 0` at `(x, t)` iff
`ρ^e ω^2 + 2 W ω q - k^e q^2 = 0`. -/
theorem willisWaveOperator_planeWave_eq_zero_iff (k_e W ρ_e q ω x t : ℝ) :
    willisWaveOperator k_e W ρ_e (planeWave q ω) x t = 0 ↔
      ρ_e * ω ^ 2 + 2 * W * ω * q - k_e * q ^ 2 = 0 := by
  rw [willisWaveOperator_planeWave, mul_eq_zero, planeWave_apply,
    or_iff_left (Complex.exp_ne_zero _), show
      ((ρ_e : ℂ) * (ω : ℂ) ^ 2 + 2 * (W : ℂ) * (ω : ℂ) * (q : ℂ) -
        (k_e : ℂ) * (q : ℂ) ^ 2) =
        ((ρ_e * ω ^ 2 + 2 * W * ω * q - k_e * q ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_eq_zero]

/-- Exact equivalence between the Willis PDE dispersion law and the factored dispersion relation
`(ω - s_+ q)(ω - s_- q) = 0`. -/
theorem willisWaveOperator_eq_zero_iff_dispersion_iff (k_e W ρ_e s_p s_m : ℝ)
    (hρ : ρ_e ≠ 0) :
    (∀ q ω x t : ℝ,
      willisWaveOperator k_e W ρ_e (planeWave q ω) x t = 0 ↔
        (ω - s_p * q) * (ω - s_m * q) = 0) ↔
    (W / ρ_e = -(s_p + s_m) / 2 ∧ k_e / ρ_e = -(s_m * s_p)) := by
  constructor
  · intro hall
    have h1 := (hall 1 s_p 0 0).2 (by ring)
    have h2 := (hall 1 s_m 0 0).2 (by ring)
    rw [willisWaveOperator_planeWave_eq_zero_iff] at h1 h2
    by_cases hne : s_p = s_m
    · subst hne
      have h' : s_p ^ 2 + 2 * (W / ρ_e) * s_p - k_e / ρ_e = 0 := by
        field_simp [hρ] at h1 ⊢; linarith
      have hdouble :
          ∀ ω : ℝ, (ω - s_p) ^ 2 = 0 ↔ ω ^ 2 + 2 * (W / ρ_e) * ω - k_e / ρ_e = 0 := by
        intro ω; have hω := hall 1 ω 0 0; rw [willisWaveOperator_planeWave_eq_zero_iff] at hω
        rw [show (ω - s_p * 1) * (ω - s_p * 1) = (ω - s_p) ^ 2 by ring,
          show ρ_e * ω ^ 2 + 2 * W * ω * 1 - k_e * 1 ^ 2 =
            ρ_e * (ω ^ 2 + 2 * (W / ρ_e) * ω - k_e / ρ_e) by field_simp [hρ],
          mul_eq_zero, or_iff_right hρ] at hω
        exact hω.symm
      have hdisc : W / ρ_e = -s_p := by
        have : -s_p - 2 * (W / ρ_e) - s_p = 0 :=
          sq_eq_zero_iff.1 ((hdouble (-s_p - 2 * (W / ρ_e))).2 (by linarith))
        linarith
      exact ⟨by linarith, by rw [hdisc] at h'; linarith⟩
    · have hsub : (s_p - s_m) * (ρ_e * (s_p + s_m) + 2 * W) = 0 := by nlinarith
      have hW : W / ρ_e = -(s_p + s_m) / 2 := by
        have h2' : ρ_e * (s_p + s_m) + 2 * W = 0 :=
          (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hne)
        field_simp [hρ]; linarith
      have hk : k_e = ρ_e * s_p ^ 2 + 2 * W * s_p := by linarith
      have hW' : W = -((s_p + s_m) / 2) * ρ_e := by field_simp [hρ] at hW ⊢; linarith
      exact ⟨hW, by rw [hk, hW']; field_simp [hρ]; ring⟩
  · rintro ⟨hW, hk⟩ q ω x t
    rw [willisWaveOperator_planeWave_eq_zero_iff, willisDispersion_factor_iff]
    have hW' : W = -(s_p + s_m) * ρ_e / 2 := by field_simp [hρ] at hW ⊢; linarith
    have hk' : k_e = -(s_m * s_p) * ρ_e := by field_simp [hρ] at hk ⊢; linarith
    rw [hW', hk', show ρ_e * ω ^ 2 + 2 * (-(s_p + s_m) * ρ_e / 2) * ω * q -
        (-(s_m * s_p) * ρ_e) * q ^ 2 =
      ρ_e * (ω ^ 2 - (s_p + s_m) * ω * q + s_m * s_p * q ^ 2) by ring,
      mul_eq_zero, or_iff_right hρ]

/-- Coupling equivalence `W ≠ 0 ↔ s_+ + s_- ≠ 0` when `W / ρ^e = -(s_+ + s_-) / 2`
(`ρ^e ≠ 0`). -/
theorem willisCoupling_ne_zero_iff {W ρ_e s_p s_m : ℝ} (hρ : ρ_e ≠ 0)
    (hW : W / ρ_e = -(s_p + s_m) / 2) :
    W ≠ 0 ↔ s_p + s_m ≠ 0 := by
  have hW' : W = -(s_p + s_m) * ρ_e / 2 := by field_simp [hρ] at hW ⊢; linarith
  rw [hW']
  exact not_congr
    (by
      rw [div_eq_zero_iff, mul_eq_zero, neg_eq_zero]
      exact ⟨fun h ↦ (h.resolve_right two_ne_zero).resolve_right hρ, fun h ↦ Or.inl (Or.inl h)⟩)

/-- Negative effective stiffness ratio `k^e / ρ^e < 0` in the co-propagating regime
`0 < s_-`, `0 < s_+`. -/
theorem willisStiff_neg_of_copropagating {k_e ρ_e s_p s_m : ℝ}
    (hk : k_e / ρ_e = -(s_m * s_p)) (hsm : 0 < s_m) (hsp : 0 < s_p) :
    k_e / ρ_e < 0 := by
  rw [hk]; exact neg_neg_of_pos (mul_pos hsm hsp)

/-- Breakdown of the usual non-dispersive wave equation `k^e u_xx - ρ^e u_tt = 0` (`W = 0`)
whenever `s_- < s_+` and `s_+ + s_- ≠ 0` (`main.tex`, lines 703--708). -/
theorem nonWillisWaveOperator_fails_of_add_ne_zero {s_p s_m : ℝ}
    (hlt : s_m < s_p) (hadd : s_p + s_m ≠ 0) :
    ¬ ∃ (k_e ρ_e : ℝ), ρ_e ≠ 0 ∧
      willisWaveOperator k_e 0 ρ_e (planeWave 1 s_p) 0 0 = 0 ∧
      willisWaveOperator k_e 0 ρ_e (planeWave 1 s_m) 0 0 = 0 := by
  rintro ⟨k_e, ρ_e, hρ, hp, hm⟩
  rw [willisWaveOperator_planeWave_eq_zero_iff] at hp hm
  have hdiff : ρ_e * (s_p ^ 2 - s_m ^ 2) = 0 := by linarith
  have hsq : s_p ^ 2 - s_m ^ 2 = 0 := (mul_eq_zero.1 hdiff).resolve_left hρ
  exact (mul_eq_zero.1 (show (s_p - s_m) * (s_p + s_m) = 0 by linarith)).elim
    (fun h ↦ hlt.ne (by linarith)) hadd

/-- Continuum Willis breakdown theorem: for any medium with `0 ≤ c < min s`, whenever
`s_+ + s_- ≠ 0`, NO symmetric wave equation `k^e u_xx - ρ^e u_tt = 0` admits both branches
`s_±`, whereas the Willis wave equation with `W = -(s_+ + s_-) ρ^e / 2 ≠ 0` and
`k^e = -s_- s_+ ρ^e` recovers the exact dispersion relation `(ω - s_+ q)(ω - s_- q) = 0`. -/
theorem continuum_willis_necessity {k ρ : ℝ → ℝ} {L c : ℝ} (hL : 0 < L) (hc0 : 0 ≤ c)
    (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x)
    (hc : ∀ x ∈ Set.Icc 0 L, c < localSoundSpeed k ρ x)
    (hadd : modulatedAcousticPlus k ρ L c + modulatedAcousticMinus k ρ L c ≠ 0) :
    (¬ ∃ (k_e ρ_e : ℝ), ρ_e ≠ 0 ∧
      willisWaveOperator k_e 0 ρ_e (planeWave 1 (modulatedAcousticPlus k ρ L c)) 0 0 = 0 ∧
      willisWaveOperator k_e 0 ρ_e (planeWave 1 (modulatedAcousticMinus k ρ L c)) 0 0 = 0) ∧
    (∀ ρ_e : ℝ, ρ_e ≠ 0 →
      let s_p := modulatedAcousticPlus k ρ L c
      let s_m := modulatedAcousticMinus k ρ L c
      let W := -(s_p + s_m) * ρ_e / 2
      let k_e := -(s_m * s_p) * ρ_e
      W ≠ 0 ∧ ∀ q ω x t : ℝ,
        willisWaveOperator k_e W ρ_e (planeWave q ω) x t = 0 ↔
          (ω - s_p * q) * (ω - s_m * q) = 0) := by
  have hlt := modulatedAcousticMinus_lt_modulatedAcousticPlus
    hL hc0 hk_cont hρ_cont hk_pos hρ_pos hc
  refine ⟨nonWillisWaveOperator_fails_of_add_ne_zero hlt hadd, fun ρ_e hρ ↦ ?_⟩
  set s_p := modulatedAcousticPlus k ρ L c
  set s_m := modulatedAcousticMinus k ρ L c
  set W := -(s_p + s_m) * ρ_e / 2
  set k_e := -(s_m * s_p) * ρ_e
  have hW_rat : W / ρ_e = -(s_p + s_m) / 2 := by dsimp only [W]; field_simp [hρ]
  have hk_rat : k_e / ρ_e = -(s_m * s_p) := by dsimp only [k_e]; field_simp [hρ]
  exact ⟨(willisCoupling_ne_zero_iff hρ hW_rat).2 hadd,
    (willisWaveOperator_eq_zero_iff_dispersion_iff k_e W ρ_e s_p s_m hρ).2 ⟨hW_rat, hk_rat⟩⟩

end WillisWaveEquation

end

end Papers.arxiv_2211_06294
