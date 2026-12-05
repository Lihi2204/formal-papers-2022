module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abhishek Das, "Explicit structure of the vanishing viscosity limits with initial data consisting
of delta-distributions starting from two point sources", arXiv:2209.07142 (v1),
https://arxiv.org/abs/2209.07142. Original paper copyright (c) 2022 Abhishek Das, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_07142.ViscousSolution
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Heat Equations, Generalized Hopf–Cole Identities, and Viscous PDEs

Built on `Papers.arxiv_2209_07142.ViscousSolution`, this module formalizes the heat-kernel
derivatives, linear heat equations, generalized Hopf–Cole recovery identities, and viscous
modified adhesion PDEs from Abhishek Das's paper `arXiv:2209.07142v1` (Section 2):

* the spatial derivative `hasDerivAt_erfcKernel_x` of `erfcKernel`;
* the linear heat equations `V_t = (ε / 2) V_{xx}` (`heatV_pde`) and `S_t = (ε / 2) S_{xx}`
  (`heatS_pde`);
* the generalized Hopf–Cole identities `exp (-U^ε / ε) = V^ε`
  (`exp_neg_viscousPotentialU_div_eq_heatV`), `R^ε exp (-U^ε / ε) = S^ε`
  (`viscousPotentialR_mul_exp_eq_heatS`), `u^ε = -ε (∂_x V^ε) / V^ε`
  (`viscousVelocity_eq_hopfCole`), and `∂_x U^ε = u^ε`
  (`deriv_viscousPotentialU_eq_viscousVelocity`);
* exact PDE verification for the potential system (`viscousPotentialU_pde`,
  `viscousPotentialR_pde`) and the modified adhesion system (`viscousVelocity_pde`,
  `viscousDensity_pde`).

## Main declarations

* `Papers.arxiv_2209_07142.hasDerivAt_erfcKernel_x`: spatial derivative of `erfcKernel`.
* `Papers.arxiv_2209_07142.heatV_pde`, `Papers.arxiv_2209_07142.heatS_pde`: linear heat
  equations for `V^ε` and `S^ε` (`ε > 0`, `t > 0`).
* `Papers.arxiv_2209_07142.exp_neg_viscousPotentialU_div_eq_heatV`,
  `Papers.arxiv_2209_07142.viscousPotentialR_mul_exp_eq_heatS`,
  `Papers.arxiv_2209_07142.viscousVelocity_eq_hopfCole`,
  `Papers.arxiv_2209_07142.deriv_viscousPotentialU_eq_viscousVelocity`: generalized Hopf–Cole
  identities.
* `Papers.arxiv_2209_07142.viscousPotentialU_pde`,
  `Papers.arxiv_2209_07142.viscousPotentialR_pde`,
  `Papers.arxiv_2209_07142.viscousVelocity_pde`,
  `Papers.arxiv_2209_07142.viscousDensity_pde`: exact PDE identities for `ε > 0`, `t > 0`.

## Source correspondence

From `Interaction_between_two_delta_waves.tex`:

* Equations `\eqref{comms-3}`, `\eqref{comms-5}`, `\eqref{comms-7}`, and
  `\eqref{intro-11}`–`\eqref{intro-12}` (lines 807–947).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace Papers.arxiv_2209_07142

/-! ### 1. Heat-Kernel Derivatives and Linear Heat Equations -/

section HeatEquations

private def gaussKernel (p ε x t : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * t * ε)) * Real.exp (-((x - p) ^ 2 / (2 * t * ε)))

private def dgaussKernel (p ε x t : ℝ) : ℝ :=
  -((x - p) / (t * ε * Real.sqrt (2 * t * ε))) * Real.exp (-((x - p) ^ 2 / (2 * t * ε)))

private def ddgaussKernel (p ε x t : ℝ) : ℝ :=
  ((x - p) ^ 2 - t * ε) / (t ^ 2 * ε ^ 2 * Real.sqrt (2 * t * ε)) *
    Real.exp (-((x - p) ^ 2 / (2 * t * ε)))

/-- Spatial derivative of `erfcKernel p ε y t` at `x` for `ε > 0`, `t > 0`. -/
theorem hasDerivAt_erfcKernel_x (p : ℝ) {ε x t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun y ↦ erfcKernel p ε y t)
      ((1 / Real.sqrt (2 * t * ε)) * Real.exp (-((x - p) ^ 2 / (2 * t * ε)))) x := by
  have hSq : Real.sqrt (2 * t * ε) ^ 2 = 2 * t * ε := Real.sq_sqrt (by positivity)
  have hlin : HasDerivAt (fun y ↦ -(y - p) / Real.sqrt (2 * t * ε))
      (-1 / Real.sqrt (2 * t * ε)) x := by
    simpa using (((hasDerivAt_id x).sub_const p).neg.div_const (Real.sqrt (2 * t * ε)))
  simp_rw [erfcKernel_def]
  refine ((hasDerivAt_paperErfc (-(x - p) / Real.sqrt (2 * t * ε))).comp x hlin).congr_deriv ?_
  have hexp : -(-(x - p) / Real.sqrt (2 * t * ε)) ^ 2 = -((x - p) ^ 2 / (2 * t * ε)) := by
    rw [div_pow, neg_sq, hSq]
  rw [hexp]
  ring

private lemma hasDerivAt_fun_neg {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ -f y) (-f') x :=
  ((hasDerivAt_neg (f x)).comp x h).congr_deriv (by ring)

private lemma hasDerivAt_fun_inv {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) (hx : f x ≠ 0) :
    HasDerivAt (fun y ↦ (f y)⁻¹) (-f' / f x ^ 2) x :=
  ((hasDerivAt_inv hx).comp x h).congr_deriv (by ring)

private lemma hasDerivAt_fun_sq {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ f y ^ 2) (2 * f x * f') x :=
  ((hasDerivAt_pow 2 (f x)).comp x h).congr_deriv (by simp)

private lemma hasDerivAt_gaussKernel_x (p : ℝ) {ε x t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun y ↦ gaussKernel p ε y t) (dgaussKernel p ε x t) x := by
  have hS : Real.sqrt (2 * t * ε) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have harg : HasDerivAt (fun y ↦ -((y - p) ^ 2 / (2 * t * ε)))
      (-(2 * (x - p) / (2 * t * ε))) x := by
    have h := hasDerivAt_fun_neg ((((hasDerivAt_id x).sub_const p).pow 2).div_const (2 * t * ε))
    exact h.congr_deriv (by simp)
  refine ((harg.exp).const_mul (1 / Real.sqrt (2 * t * ε))).congr_deriv ?_
  dsimp only [dgaussKernel]
  field_simp [ht.ne', hε.ne', hS]

private lemma hasDerivAt_dgaussKernel_x (p : ℝ) {ε x t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun y ↦ dgaussKernel p ε y t) (ddgaussKernel p ε x t) x := by
  have hS : Real.sqrt (2 * t * ε) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hf : HasDerivAt (fun y ↦ -((y - p) / (t * ε * Real.sqrt (2 * t * ε))))
      (-(1 / (t * ε * Real.sqrt (2 * t * ε)))) x :=
    (hasDerivAt_fun_neg (((hasDerivAt_id x).sub_const p).div_const
      (t * ε * Real.sqrt (2 * t * ε)))).congr_deriv (by ring)
  have hg : HasDerivAt (fun y ↦ Real.exp (-((y - p) ^ 2 / (2 * t * ε))))
      (Real.exp (-((x - p) ^ 2 / (2 * t * ε))) * (-(2 * (x - p) / (2 * t * ε)))) x := by
    have h0 : HasDerivAt (fun y ↦ (y - p) ^ 2 / (2 * t * ε)) (2 * (x - p) / (2 * t * ε)) x :=
      ((((hasDerivAt_id x).sub_const p).pow 2).div_const (2 * t * ε)).congr_deriv (by simp)
    exact (hasDerivAt_fun_neg h0).exp
  refine (hf.mul hg).congr_deriv ?_
  dsimp only [ddgaussKernel]
  field_simp [ht.ne', hε.ne', hS]
  ring

private lemma hasDerivAt_erfcKernel_t (p : ℝ) {ε x t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun s ↦ erfcKernel p ε x s) ((ε / 2) * dgaussKernel p ε x t) t := by
  have h2tε : 0 < 2 * t * ε := by positivity
  have hS : Real.sqrt (2 * t * ε) ≠ 0 := (Real.sqrt_pos.mpr h2tε).ne'
  have hSq : Real.sqrt (2 * t * ε) ^ 2 = 2 * t * ε := Real.sq_sqrt h2tε.le
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (2 * s * ε)) (ε / Real.sqrt (2 * t * ε)) t := by
    have hlin : HasDerivAt (fun s ↦ 2 * s * ε) (2 * ε) t := by
      simpa [mul_assoc] using ((hasDerivAt_id t).const_mul 2).mul_const ε
    exact ((Real.hasDerivAt_sqrt h2tε.ne').comp t hlin).congr_deriv (by ring)
  have harg : HasDerivAt (fun s ↦ -(x - p) / Real.sqrt (2 * s * ε))
      ((x - p) * (ε / Real.sqrt (2 * t * ε)) / Real.sqrt (2 * t * ε) ^ 2) t := by
    simpa [div_eq_mul_inv] using
      ((hasDerivAt_fun_inv hsqrt hS).const_mul (-(x - p))).congr_deriv (by ring)
  simp_rw [erfcKernel_def]
  refine ((hasDerivAt_paperErfc (-(x - p) / Real.sqrt (2 * t * ε))).comp t harg).congr_deriv ?_
  dsimp only [dgaussKernel]
  have hexp : -(-(x - p) / Real.sqrt (2 * t * ε)) ^ 2 = -((x - p) ^ 2 / (2 * t * ε)) := by
    rw [div_pow, neg_sq, hSq]
  rw [hexp, hSq]
  field_simp [ht.ne', hε.ne', hS]

private lemma hasDerivAt_gaussKernel_t (p : ℝ) {ε x t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun s ↦ gaussKernel p ε x s) ((ε / 2) * ddgaussKernel p ε x t) t := by
  have h2tε : 0 < 2 * t * ε := by positivity
  have hS : Real.sqrt (2 * t * ε) ≠ 0 := (Real.sqrt_pos.mpr h2tε).ne'
  have hSq : Real.sqrt (2 * t * ε) ^ 2 = 2 * t * ε := Real.sq_sqrt h2tε.le
  have hlin : HasDerivAt (fun s ↦ 2 * s * ε) (2 * ε) t := by
    simpa [mul_assoc] using ((hasDerivAt_id t).const_mul 2).mul_const ε
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (2 * s * ε)) (ε / Real.sqrt (2 * t * ε)) t :=
    ((Real.hasDerivAt_sqrt h2tε.ne').comp t hlin).congr_deriv (by ring)
  have hinv : HasDerivAt (fun s ↦ 1 / Real.sqrt (2 * s * ε))
      (-(ε / Real.sqrt (2 * t * ε)) / Real.sqrt (2 * t * ε) ^ 2) t := by
    simpa only [one_div] using hasDerivAt_fun_inv hsqrt hS
  have hdiv2 : HasDerivAt (fun s ↦ -((x - p) ^ 2 / (2 * s * ε)))
      ((x - p) ^ 2 * (2 * ε) / (2 * t * ε) ^ 2) t := by
    simpa [div_eq_mul_inv] using
      (hasDerivAt_fun_neg ((hasDerivAt_fun_inv hlin h2tε.ne').const_mul
        ((x - p) ^ 2))).congr_deriv (by ring)
  refine (hinv.mul hdiv2.exp).congr_deriv ?_
  dsimp only [ddgaussKernel]
  rw [hSq]
  field_simp [ht.ne', hε.ne', hS]
  ring

private def heatVComb (u_a u_b ε aTerm bTerm : ℝ) : ℝ :=
  (1 / Real.sqrt Real.pi) *
    (-aTerm + Real.exp (-u_a / ε) * (aTerm - bTerm) +
      Real.exp (-(u_a + u_b) / ε) * bTerm)

private def heatSComb (u_a u_b ρ_c ρ_d ε cTerm bTerm dTerm : ℝ) : ℝ :=
  (1 / Real.sqrt Real.pi) *
    (ρ_c * Real.exp (-u_a / ε) * (cTerm - bTerm) +
      ρ_c * Real.exp (-(u_a + u_b) / ε) * (bTerm - dTerm) +
      (ρ_c + ρ_d) * Real.exp (-(u_a + u_b) / ε) * dTerm)

private lemma hasDerivAt_heatVComb0 {fA fB : ℝ → ℝ} {dA dB u_a u_b ε z : ℝ}
    (hA : HasDerivAt fA dA z) (hB : HasDerivAt fB dB z) :
    HasDerivAt (fun y ↦ (1 / Real.sqrt Real.pi) * (Real.sqrt Real.pi - fA y +
        Real.exp (-u_a / ε) * (fA y - fB y) + Real.exp (-(u_a + u_b) / ε) * fB y))
      (heatVComb u_a u_b ε dA dB) z :=
  (((hA.const_sub (Real.sqrt Real.pi)).add ((hA.sub hB).const_mul (Real.exp (-u_a / ε)))).add
    (hB.const_mul (Real.exp (-(u_a + u_b) / ε)))).const_mul (1 / Real.sqrt Real.pi)

private lemma hasDerivAt_heatVComb {fA fB : ℝ → ℝ} {dA dB u_a u_b ε z : ℝ}
    (hA : HasDerivAt fA dA z) (hB : HasDerivAt fB dB z) :
    HasDerivAt (fun y ↦ heatVComb u_a u_b ε (fA y) (fB y)) (heatVComb u_a u_b ε dA dB) z :=
  (((hasDerivAt_fun_neg hA).add ((hA.sub hB).const_mul (Real.exp (-u_a / ε)))).add
    (hB.const_mul (Real.exp (-(u_a + u_b) / ε)))).const_mul (1 / Real.sqrt Real.pi)

private lemma hasDerivAt_heatSComb {fC fB fD : ℝ → ℝ} {dC dB dD u_a u_b ρ_c ρ_d ε z : ℝ}
    (hC : HasDerivAt fC dC z) (hB : HasDerivAt fB dB z) (hD : HasDerivAt fD dD z) :
    HasDerivAt (fun y ↦ heatSComb u_a u_b ρ_c ρ_d ε (fC y) (fB y) (fD y))
      (heatSComb u_a u_b ρ_c ρ_d ε dC dB dD) z :=
  (((((hC.sub hB).const_mul (ρ_c * Real.exp (-u_a / ε))).add
    ((hB.sub hD).const_mul (ρ_c * Real.exp (-(u_a + u_b) / ε)))).add
    (hD.const_mul ((ρ_c + ρ_d) * Real.exp (-(u_a + u_b) / ε))))).const_mul
    (1 / Real.sqrt Real.pi)

private lemma heatVComb_scale (u_a u_b ε k dA dB : ℝ) :
    heatVComb u_a u_b ε (k * dA) (k * dB) = k * heatVComb u_a u_b ε dA dB := by
  simp only [heatVComb]; ring

private lemma heatSComb_scale (u_a u_b ρ_c ρ_d ε k dC dB dD : ℝ) :
    heatSComb u_a u_b ρ_c ρ_d ε (k * dC) (k * dB) (k * dD) =
      k * heatSComb u_a u_b ρ_c ρ_d ε dC dB dD := by
  simp only [heatSComb]; ring

private def heatV_x (a b u_a u_b ε x t : ℝ) : ℝ :=
  heatVComb u_a u_b ε (gaussKernel a ε x t) (gaussKernel b ε x t)

private def heatV_xx (a b u_a u_b ε x t : ℝ) : ℝ :=
  heatVComb u_a u_b ε (dgaussKernel a ε x t) (dgaussKernel b ε x t)

private def heatV_xxx (a b u_a u_b ε x t : ℝ) : ℝ :=
  heatVComb u_a u_b ε (ddgaussKernel a ε x t) (ddgaussKernel b ε x t)

private def heatS_x (c b d u_a u_b ρ_c ρ_d ε x t : ℝ) : ℝ :=
  heatSComb u_a u_b ρ_c ρ_d ε (gaussKernel c ε x t) (gaussKernel b ε x t) (gaussKernel d ε x t)

private def heatS_xx (c b d u_a u_b ρ_c ρ_d ε x t : ℝ) : ℝ :=
  heatSComb u_a u_b ρ_c ρ_d ε (dgaussKernel c ε x t) (dgaussKernel b ε x t)
    (dgaussKernel d ε x t)

private def heatS_xxx (c b d u_a u_b ρ_c ρ_d ε x t : ℝ) : ℝ :=
  heatSComb u_a u_b ρ_c ρ_d ε (ddgaussKernel c ε x t) (ddgaussKernel b ε x t)
    (ddgaussKernel d ε x t)

private lemma hasDerivAt_heatV_x {a b u_a u_b ε x t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun y ↦ heatV a b u_a u_b ε y t) (heatV_x a b u_a u_b ε x t) x := by
  simp_rw [heatV_def, viscousDenom_def, ← erfcKernel_def]
  exact hasDerivAt_heatVComb0 (hasDerivAt_erfcKernel_x a hε ht) (hasDerivAt_erfcKernel_x b hε ht)

private lemma hasDerivAt_heatV_xx {a b u_a u_b ε x t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun y ↦ heatV_x a b u_a u_b ε y t) (heatV_xx a b u_a u_b ε x t) x :=
  hasDerivAt_heatVComb (hasDerivAt_gaussKernel_x a hε ht) (hasDerivAt_gaussKernel_x b hε ht)

private lemma hasDerivAt_heatV_xxx {a b u_a u_b ε x t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun y ↦ heatV_xx a b u_a u_b ε y t) (heatV_xxx a b u_a u_b ε x t) x :=
  hasDerivAt_heatVComb (hasDerivAt_dgaussKernel_x a hε ht) (hasDerivAt_dgaussKernel_x b hε ht)

private lemma hasDerivAt_heatV_t {a b u_a u_b ε x t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun s ↦ heatV a b u_a u_b ε x s) ((ε / 2) * heatV_xx a b u_a u_b ε x t) t := by
  simp_rw [heatV_def, viscousDenom_def, ← erfcKernel_def]
  exact (hasDerivAt_heatVComb0 (hasDerivAt_erfcKernel_t a hε ht)
    (hasDerivAt_erfcKernel_t b hε ht)).congr_deriv (heatVComb_scale ..)

private lemma hasDerivAt_heatV_xt {a b u_a u_b ε x t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun s ↦ heatV_x a b u_a u_b ε x s) ((ε / 2) * heatV_xxx a b u_a u_b ε x t) t :=
  (hasDerivAt_heatVComb (hasDerivAt_gaussKernel_t a hε ht)
    (hasDerivAt_gaussKernel_t b hε ht)).congr_deriv (heatVComb_scale ..)

private lemma hasDerivAt_heatS_x {c b d u_a u_b ρ_c ρ_d ε x t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun y ↦ heatS c b d u_a u_b ρ_c ρ_d ε y t)
      (heatS_x c b d u_a u_b ρ_c ρ_d ε x t) x := by
  simp_rw [heatS_def, viscousNumS_def, ← erfcKernel_def]
  exact hasDerivAt_heatSComb (hasDerivAt_erfcKernel_x c hε ht) (hasDerivAt_erfcKernel_x b hε ht)
    (hasDerivAt_erfcKernel_x d hε ht)

private lemma hasDerivAt_heatS_xx {c b d u_a u_b ρ_c ρ_d ε x t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun y ↦ heatS_x c b d u_a u_b ρ_c ρ_d ε y t)
      (heatS_xx c b d u_a u_b ρ_c ρ_d ε x t) x :=
  hasDerivAt_heatSComb (hasDerivAt_gaussKernel_x c hε ht) (hasDerivAt_gaussKernel_x b hε ht)
    (hasDerivAt_gaussKernel_x d hε ht)

private lemma hasDerivAt_heatS_xxx {c b d u_a u_b ρ_c ρ_d ε x t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun y ↦ heatS_xx c b d u_a u_b ρ_c ρ_d ε y t)
      (heatS_xxx c b d u_a u_b ρ_c ρ_d ε x t) x :=
  hasDerivAt_heatSComb (hasDerivAt_dgaussKernel_x c hε ht) (hasDerivAt_dgaussKernel_x b hε ht)
    (hasDerivAt_dgaussKernel_x d hε ht)

private lemma hasDerivAt_heatS_t {c b d u_a u_b ρ_c ρ_d ε x t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun s ↦ heatS c b d u_a u_b ρ_c ρ_d ε x s)
      ((ε / 2) * heatS_xx c b d u_a u_b ρ_c ρ_d ε x t) t := by
  simp_rw [heatS_def, viscousNumS_def, ← erfcKernel_def]
  exact (hasDerivAt_heatSComb (hasDerivAt_erfcKernel_t c hε ht) (hasDerivAt_erfcKernel_t b hε ht)
    (hasDerivAt_erfcKernel_t d hε ht)).congr_deriv (heatSComb_scale ..)

private lemma hasDerivAt_heatS_xt {c b d u_a u_b ρ_c ρ_d ε x t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun s ↦ heatS_x c b d u_a u_b ρ_c ρ_d ε x s)
      ((ε / 2) * heatS_xxx c b d u_a u_b ρ_c ρ_d ε x t) t :=
  (hasDerivAt_heatSComb (hasDerivAt_gaussKernel_t c hε ht) (hasDerivAt_gaussKernel_t b hε ht)
    (hasDerivAt_gaussKernel_t d hε ht)).congr_deriv (heatSComb_scale ..)

/-- Linear heat equation `∂_t V^ε = (ε / 2) ∂_{xx} V^ε` for `ε > 0`, `t > 0`. -/
theorem heatV_pde {a b u_a u_b ε x t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    deriv (fun s ↦ heatV a b u_a u_b ε x s) t =
      (ε / 2) * deriv (deriv (fun y ↦ heatV a b u_a u_b ε y t)) x := by
  have h1 : deriv (fun y ↦ heatV a b u_a u_b ε y t) = fun y ↦ heatV_x a b u_a u_b ε y t :=
    funext fun y ↦ (hasDerivAt_heatV_x hε ht).deriv
  rw [h1, (hasDerivAt_heatV_t hε ht).deriv, (hasDerivAt_heatV_xx hε ht).deriv]

/-- Linear heat equation `∂_t S^ε = (ε / 2) ∂_{xx} S^ε` for `ε > 0`, `t > 0`. -/
theorem heatS_pde {c b d u_a u_b ρ_c ρ_d ε x t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    deriv (fun s ↦ heatS c b d u_a u_b ρ_c ρ_d ε x s) t =
      (ε / 2) * deriv (deriv (fun y ↦ heatS c b d u_a u_b ρ_c ρ_d ε y t)) x := by
  have h1 : deriv (fun y ↦ heatS c b d u_a u_b ρ_c ρ_d ε y t) =
      fun y ↦ heatS_x c b d u_a u_b ρ_c ρ_d ε y t :=
    funext fun y ↦ (hasDerivAt_heatS_x hε ht).deriv
  rw [h1, (hasDerivAt_heatS_t hε ht).deriv, (hasDerivAt_heatS_xx hε ht).deriv]

end HeatEquations

/-! ### 2. Generalized Hopf–Cole Identities and Modified Adhesion PDEs -/

section HopfColeAndPDEs

/-- Generalized Hopf–Cole recovery `exp (-U^ε / ε) = V^ε` for `a ≤ b` and `ε > 0`. -/
theorem exp_neg_viscousPotentialU_div_eq_heatV {a b u_a u_b ε x t : ℝ}
    (hab : a ≤ b) (hε : 0 < ε) :
    Real.exp (-viscousPotentialU a b u_a u_b ε x t / ε) = heatV a b u_a u_b ε x t := by
  rw [viscousPotentialU_def]
  have heq : -(-ε * Real.log (heatV a b u_a u_b ε x t)) / ε =
      Real.log (heatV a b u_a u_b ε x t) := by
    field_simp [hε.ne']
  rw [heq, Real.exp_log (heatV_pos hab)]

/-- Generalized Hopf–Cole product identity `R^ε * exp (-U^ε / ε) = S^ε` for `a ≤ b` and
`ε > 0`. -/
theorem viscousPotentialR_mul_exp_eq_heatS {a c b d u_a u_b ρ_c ρ_d ε x t : ℝ}
    (hab : a ≤ b) (hε : 0 < ε) :
    viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t *
        Real.exp (-viscousPotentialU a b u_a u_b ε x t / ε) =
      heatS c b d u_a u_b ρ_c ρ_d ε x t := by
  rw [viscousPotentialR_eq_heatS_div_heatV, exp_neg_viscousPotentialU_div_eq_heatV hab hε,
    div_mul_cancel₀ _ (heatV_pos hab).ne']

private lemma viscousVelocity_eq_neg_eps_mul_heatV_x_div {a b u_a u_b ε x t : ℝ}
    (hε : 0 < ε) (ht : 0 < t) :
    viscousVelocity a b u_a u_b ε x t =
      -ε * heatV_x a b u_a u_b ε x t / heatV a b u_a u_b ε x t := by
  rw [viscousVelocity_def, heatV_def, heatV_x, heatVComb, gaussKernel, gaussKernel]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hS : Real.sqrt (2 * t * ε) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hpi, hS]
  ring

/-- Hopf–Cole velocity formula `u^ε = -ε (∂_x V^ε) / V^ε` for `ε > 0`, `t > 0`. -/
theorem viscousVelocity_eq_hopfCole {a b u_a u_b ε x t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    viscousVelocity a b u_a u_b ε x t =
      -ε * deriv (fun y ↦ heatV a b u_a u_b ε y t) x / heatV a b u_a u_b ε x t := by
  rw [(hasDerivAt_heatV_x hε ht).deriv]
  exact viscousVelocity_eq_neg_eps_mul_heatV_x_div hε ht

/-- Potential-velocity relation `∂_x U^ε = u^ε` for `a ≤ b`, `ε > 0`, `t > 0`. -/
theorem deriv_viscousPotentialU_eq_viscousVelocity {a b u_a u_b ε x t : ℝ}
    (hab : a ≤ b) (hε : 0 < ε) (ht : 0 < t) :
    deriv (fun y ↦ viscousPotentialU a b u_a u_b ε y t) x =
      viscousVelocity a b u_a u_b ε x t := by
  have hd : HasDerivAt (fun y ↦ viscousPotentialU a b u_a u_b ε y t)
      (-ε * (heatV_x a b u_a u_b ε x t / heatV a b u_a u_b ε x t)) x := by
    simp only [viscousPotentialU_def]
    exact ((hasDerivAt_heatV_x hε ht).log (heatV_pos hab).ne').const_mul (-ε)
  rw [hd.deriv, viscousVelocity_eq_neg_eps_mul_heatV_x_div hε ht]
  ring

private lemma hasDerivAt_viscousPotentialU_x_fn {a b u_a u_b ε x t : ℝ}
    (hab : a ≤ b) (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun y ↦ -ε * heatV_x a b u_a u_b ε y t / heatV a b u_a u_b ε y t)
      (-ε * (heatV_xx a b u_a u_b ε x t * heatV a b u_a u_b ε x t -
        heatV_x a b u_a u_b ε x t * heatV_x a b u_a u_b ε x t) /
        heatV a b u_a u_b ε x t ^ 2) x := by
  have hnum : HasDerivAt (fun y ↦ -ε * heatV_x a b u_a u_b ε y t)
      (-ε * heatV_xx a b u_a u_b ε x t) x :=
    (hasDerivAt_heatV_xx hε ht).const_mul (-ε)
  have hden : HasDerivAt (fun y ↦ heatV a b u_a u_b ε y t) (heatV_x a b u_a u_b ε x t) x :=
    hasDerivAt_heatV_x hε ht
  refine (hnum.div hden (heatV_pos hab).ne').congr_deriv ?_
  ring

/-- Potential Burgers PDE `∂_t U^ε + (∂_x U^ε)^2 / 2 = (ε / 2) ∂_{xx} U^ε` for `a ≤ b`,
`ε > 0`, `t > 0`. -/
theorem viscousPotentialU_pde {a b u_a u_b ε x t : ℝ}
    (hab : a ≤ b) (hε : 0 < ε) (ht : 0 < t) :
    deriv (fun s ↦ viscousPotentialU a b u_a u_b ε x s) t +
        (deriv (fun y ↦ viscousPotentialU a b u_a u_b ε y t) x) ^ 2 / 2 =
      (ε / 2) * deriv (deriv (fun y ↦ viscousPotentialU a b u_a u_b ε y t)) x := by
  have hV_pos : heatV a b u_a u_b ε x t ≠ 0 := (heatV_pos hab).ne'
  have hUt : HasDerivAt (fun s ↦ viscousPotentialU a b u_a u_b ε x s)
      (-ε * ((ε / 2 * heatV_xx a b u_a u_b ε x t) / heatV a b u_a u_b ε x t)) t := by
    simp only [viscousPotentialU_def]
    exact ((hasDerivAt_heatV_t hε ht).log hV_pos).const_mul (-ε)
  have hUx : deriv (fun y ↦ viscousPotentialU a b u_a u_b ε y t) =
      fun y ↦ -ε * heatV_x a b u_a u_b ε y t / heatV a b u_a u_b ε y t := funext fun y ↦ by
    rw [deriv_viscousPotentialU_eq_viscousVelocity hab hε ht,
      viscousVelocity_eq_neg_eps_mul_heatV_x_div hε ht]
  rw [hUt.deriv, hUx, (hasDerivAt_viscousPotentialU_x_fn hab hε ht).deriv]
  field_simp [hV_pos]
  ring

private lemma deriv_viscousPotentialR_eq_fn {a c b d u_a u_b ρ_c ρ_d ε t : ℝ}
    (hab : a ≤ b) (hε : 0 < ε) (ht : 0 < t) :
    deriv (fun y ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε y t) =
      fun y ↦ (heatS_x c b d u_a u_b ρ_c ρ_d ε y t * heatV a b u_a u_b ε y t -
        heatS c b d u_a u_b ρ_c ρ_d ε y t * heatV_x a b u_a u_b ε y t) /
        heatV a b u_a u_b ε y t ^ 2 := by
  ext y
  simp_rw [viscousPotentialR_eq_heatS_div_heatV]
  exact ((hasDerivAt_heatS_x hε ht).div (hasDerivAt_heatV_x hε ht) (heatV_pos hab).ne').deriv

private lemma hasDerivAt_viscousPotentialR_x_fn {a c b d u_a u_b ρ_c ρ_d ε x t : ℝ}
    (hab : a ≤ b) (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt
      (fun y ↦ (heatS_x c b d u_a u_b ρ_c ρ_d ε y t * heatV a b u_a u_b ε y t -
        heatS c b d u_a u_b ρ_c ρ_d ε y t * heatV_x a b u_a u_b ε y t) /
        heatV a b u_a u_b ε y t ^ 2)
      (((heatS_xx c b d u_a u_b ρ_c ρ_d ε x t * heatV a b u_a u_b ε x t -
          heatS c b d u_a u_b ρ_c ρ_d ε x t * heatV_xx a b u_a u_b ε x t) *
          heatV a b u_a u_b ε x t ^ 2 -
        (heatS_x c b d u_a u_b ρ_c ρ_d ε x t * heatV a b u_a u_b ε x t -
          heatS c b d u_a u_b ρ_c ρ_d ε x t * heatV_x a b u_a u_b ε x t) *
          (2 * heatV a b u_a u_b ε x t * heatV_x a b u_a u_b ε x t)) /
        (heatV a b u_a u_b ε x t ^ 2) ^ 2) x := by
  have hS := hasDerivAt_heatS_x (c := c) (b := b) (d := d) (u_a := u_a) (u_b := u_b)
    (ρ_c := ρ_c) (ρ_d := ρ_d) (x := x) hε ht
  have hSx := hasDerivAt_heatS_xx (c := c) (b := b) (d := d) (u_a := u_a) (u_b := u_b)
    (ρ_c := ρ_c) (ρ_d := ρ_d) (x := x) hε ht
  have hV := hasDerivAt_heatV_x (a := a) (b := b) (u_a := u_a) (u_b := u_b) (x := x) hε ht
  have hVx := hasDerivAt_heatV_xx (a := a) (b := b) (u_a := u_a) (u_b := u_b) (x := x) hε ht
  have hnum : HasDerivAt
      (fun y ↦ heatS_x c b d u_a u_b ρ_c ρ_d ε y t * heatV a b u_a u_b ε y t -
        heatS c b d u_a u_b ρ_c ρ_d ε y t * heatV_x a b u_a u_b ε y t)
      (heatS_xx c b d u_a u_b ρ_c ρ_d ε x t * heatV a b u_a u_b ε x t -
        heatS c b d u_a u_b ρ_c ρ_d ε x t * heatV_xx a b u_a u_b ε x t) x :=
    ((hSx.mul hV).sub (hS.mul hVx)).congr_deriv (by ring)
  have hden : HasDerivAt (fun y ↦ heatV a b u_a u_b ε y t ^ 2)
      (2 * heatV a b u_a u_b ε x t * heatV_x a b u_a u_b ε x t) x :=
    hasDerivAt_fun_sq hV
  exact hnum.fun_div hden (pow_ne_zero 2 (heatV_pos hab).ne')

/-- Potential density PDE `∂_t R^ε + ∂_x R^ε ∂_x U^ε = (ε / 2) ∂_{xx} R^ε` for `a ≤ b`,
`ε > 0`, `t > 0`. -/
theorem viscousPotentialR_pde {a c b d u_a u_b ρ_c ρ_d ε x t : ℝ}
    (hab : a ≤ b) (hε : 0 < ε) (ht : 0 < t) :
    deriv (fun s ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x s) t +
        deriv (fun y ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε y t) x *
          deriv (fun y ↦ viscousPotentialU a b u_a u_b ε y t) x =
      (ε / 2) * deriv (deriv (fun y ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε y t)) x := by
  have hV_pos : heatV a b u_a u_b ε x t ≠ 0 := (heatV_pos hab).ne'
  have hRt : HasDerivAt (fun s ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x s)
      ((ε / 2 * heatS_xx c b d u_a u_b ρ_c ρ_d ε x t * heatV a b u_a u_b ε x t -
        heatS c b d u_a u_b ρ_c ρ_d ε x t * (ε / 2 * heatV_xx a b u_a u_b ε x t)) /
        heatV a b u_a u_b ε x t ^ 2) t := by
    simp_rw [viscousPotentialR_eq_heatS_div_heatV]
    exact (hasDerivAt_heatS_t hε ht).fun_div (hasDerivAt_heatV_t hε ht) hV_pos
  have hRx : deriv (fun y ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε y t) =
      fun y ↦ (heatS_x c b d u_a u_b ρ_c ρ_d ε y t * heatV a b u_a u_b ε y t -
        heatS c b d u_a u_b ρ_c ρ_d ε y t * heatV_x a b u_a u_b ε y t) /
        heatV a b u_a u_b ε y t ^ 2 :=
    deriv_viscousPotentialR_eq_fn hab hε ht
  have hRxx := hasDerivAt_viscousPotentialR_x_fn (a := a) (c := c) (b := b) (d := d)
    (u_a := u_a) (u_b := u_b) (ρ_c := ρ_c) (ρ_d := ρ_d) (x := x) hab hε ht
  rw [hRt.deriv, hRx, hRxx.deriv, deriv_viscousPotentialU_eq_viscousVelocity hab hε ht,
    viscousVelocity_eq_neg_eps_mul_heatV_x_div hε ht]
  field_simp [hV_pos]
  ring

/-- Viscous Burgers equation `∂_t u^ε + ∂_x ((u^ε)^2 / 2) = (ε / 2) ∂_{xx} u^ε` for `a ≤ b`,
`ε > 0`, `t > 0`. -/
theorem viscousVelocity_pde {a b u_a u_b ε x t : ℝ}
    (hab : a ≤ b) (hε : 0 < ε) (ht : 0 < t) :
    deriv (fun s ↦ viscousVelocity a b u_a u_b ε x s) t +
        deriv (fun y ↦ (viscousVelocity a b u_a u_b ε y t) ^ 2 / 2) x =
      (ε / 2) * deriv (deriv (fun y ↦ viscousVelocity a b u_a u_b ε y t)) x := by
  have hV_pos : heatV a b u_a u_b ε x t ≠ 0 := (heatV_pos hab).ne'
  let u_fn : ℝ → ℝ → ℝ := fun y s ↦ -ε * heatV_x a b u_a u_b ε y s / heatV a b u_a u_b ε y s
  let ux_fn : ℝ → ℝ := fun y ↦
    -ε * (heatV_xx a b u_a u_b ε y t * heatV a b u_a u_b ε y t -
      heatV_x a b u_a u_b ε y t * heatV_x a b u_a u_b ε y t) / heatV a b u_a u_b ε y t ^ 2
  have hu_t_ev : (fun s ↦ viscousVelocity a b u_a u_b ε x s) =ᶠ[𝓝 t] fun s ↦ u_fn x s := by
    filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
    exact viscousVelocity_eq_neg_eps_mul_heatV_x_div hε hs
  have hu_t : HasDerivAt (fun s ↦ u_fn x s)
      ((-ε * (ε / 2 * heatV_xxx a b u_a u_b ε x t) * heatV a b u_a u_b ε x t -
        (-ε * heatV_x a b u_a u_b ε x t) * (ε / 2 * heatV_xx a b u_a u_b ε x t)) /
        heatV a b u_a u_b ε x t ^ 2) t :=
    ((hasDerivAt_heatV_xt hε ht).const_mul (-ε)).fun_div (hasDerivAt_heatV_t hε ht) hV_pos
  have hu_x_pt : ∀ y : ℝ, viscousVelocity a b u_a u_b ε y t = u_fn y t := fun y ↦
    viscousVelocity_eq_neg_eps_mul_heatV_x_div hε ht
  have hux : ∀ y : ℝ, HasDerivAt (fun z ↦ u_fn z t) (ux_fn y) y := fun y ↦
    hasDerivAt_viscousPotentialU_x_fn hab hε ht
  have hu_sq : HasDerivAt (fun y ↦ (u_fn y t) ^ 2 / 2) (u_fn x t * ux_fn x) x :=
    ((hasDerivAt_fun_sq (hux x)).div_const 2).congr_deriv (by ring)
  have huxx : HasDerivAt ux_fn
      (((-ε * (heatV_xxx a b u_a u_b ε x t * heatV a b u_a u_b ε x t -
          heatV_x a b u_a u_b ε x t * heatV_xx a b u_a u_b ε x t)) *
          heatV a b u_a u_b ε x t ^ 2 -
        (-ε * (heatV_xx a b u_a u_b ε x t * heatV a b u_a u_b ε x t -
          heatV_x a b u_a u_b ε x t * heatV_x a b u_a u_b ε x t)) *
          (2 * heatV a b u_a u_b ε x t * heatV_x a b u_a u_b ε x t)) /
        (heatV a b u_a u_b ε x t ^ 2) ^ 2) x := by
    have hV := hasDerivAt_heatV_x (a := a) (b := b) (u_a := u_a) (u_b := u_b) (x := x) hε ht
    have hVx := hasDerivAt_heatV_xx (a := a) (b := b) (u_a := u_a) (u_b := u_b) (x := x) hε ht
    have hVxx := hasDerivAt_heatV_xxx (a := a) (b := b) (u_a := u_a) (u_b := u_b) (x := x) hε ht
    have hnum : HasDerivAt
        (fun y ↦ -ε * (heatV_xx a b u_a u_b ε y t * heatV a b u_a u_b ε y t -
          heatV_x a b u_a u_b ε y t * heatV_x a b u_a u_b ε y t))
        (-ε * (heatV_xxx a b u_a u_b ε x t * heatV a b u_a u_b ε x t -
          heatV_x a b u_a u_b ε x t * heatV_xx a b u_a u_b ε x t)) x :=
      (((hVxx.mul hV).sub (hVx.mul hVx)).const_mul (-ε)).congr_deriv (by ring)
    have hden : HasDerivAt (fun y ↦ heatV a b u_a u_b ε y t ^ 2)
        (2 * heatV a b u_a u_b ε x t * heatV_x a b u_a u_b ε x t) x :=
      hasDerivAt_fun_sq hV
    exact hnum.fun_div hden (pow_ne_zero 2 hV_pos)
  rw [hu_t_ev.deriv_eq, hu_t.deriv]
  simp_rw [hu_x_pt]
  have h1 : deriv (fun y ↦ u_fn y t) = ux_fn := funext fun y ↦ (hux y).deriv
  rw [hu_sq.deriv, h1, huxx.deriv]
  dsimp only [u_fn, ux_fn]
  field_simp [hV_pos]
  ring

/-- Viscous continuity PDE `∂_t ρ^ε + ∂_x (ρ^ε u^ε) = (ε / 2) ∂_{xx} ρ^ε` for `a ≤ b`,
`ε > 0`, `t > 0`. -/
theorem viscousDensity_pde {a c b d u_a u_b ρ_c ρ_d ε x t : ℝ}
    (hab : a ≤ b) (hε : 0 < ε) (ht : 0 < t) :
    deriv (fun s ↦ viscousDensity a c b d u_a u_b ρ_c ρ_d ε x s) t +
        deriv (fun y ↦ viscousDensity a c b d u_a u_b ρ_c ρ_d ε y t *
          viscousVelocity a b u_a u_b ε y t) x =
      (ε / 2) * deriv (deriv (fun y ↦ viscousDensity a c b d u_a u_b ρ_c ρ_d ε y t)) x := by
  have hV_pos : heatV a b u_a u_b ε x t ≠ 0 := (heatV_pos hab).ne'
  let N : ℝ → ℝ → ℝ := fun y s ↦
    heatS_x c b d u_a u_b ρ_c ρ_d ε y s * heatV a b u_a u_b ε y s -
      heatS c b d u_a u_b ρ_c ρ_d ε y s * heatV_x a b u_a u_b ε y s
  let D : ℝ → ℝ → ℝ := fun y s ↦ heatV a b u_a u_b ε y s ^ 2
  let ρ_fn : ℝ → ℝ → ℝ := fun y s ↦ N y s / D y s
  let Nx : ℝ → ℝ := fun y ↦
    heatS_xx c b d u_a u_b ρ_c ρ_d ε y t * heatV a b u_a u_b ε y t -
      heatS c b d u_a u_b ρ_c ρ_d ε y t * heatV_xx a b u_a u_b ε y t
  let Dx : ℝ → ℝ := fun y ↦ 2 * heatV a b u_a u_b ε y t * heatV_x a b u_a u_b ε y t
  let ρx_fn : ℝ → ℝ := fun y ↦ (Nx y * D y t - N y t * Dx y) / D y t ^ 2
  have hρ_eq_s : ∀ {s : ℝ}, 0 < s → ∀ y : ℝ,
      viscousDensity a c b d u_a u_b ρ_c ρ_d ε y s = ρ_fn y s := fun hs y ↦ by
    rw [viscousDensity_def, deriv_viscousPotentialR_eq_fn hab hε hs]
  have hρ_t_ev : (fun s ↦ viscousDensity a c b d u_a u_b ρ_c ρ_d ε x s) =ᶠ[𝓝 t]
      fun s ↦ ρ_fn x s := by
    filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
    exact hρ_eq_s hs x
  have hNt : HasDerivAt (fun s ↦ N x s)
      ((ε / 2 * heatS_xxx c b d u_a u_b ρ_c ρ_d ε x t) * heatV a b u_a u_b ε x t +
        heatS_x c b d u_a u_b ρ_c ρ_d ε x t * (ε / 2 * heatV_xx a b u_a u_b ε x t) -
        ((ε / 2 * heatS_xx c b d u_a u_b ρ_c ρ_d ε x t) * heatV_x a b u_a u_b ε x t +
          heatS c b d u_a u_b ρ_c ρ_d ε x t * (ε / 2 * heatV_xxx a b u_a u_b ε x t))) t :=
    ((hasDerivAt_heatS_xt hε ht).mul (hasDerivAt_heatV_t hε ht)).sub
      ((hasDerivAt_heatS_t hε ht).mul (hasDerivAt_heatV_xt hε ht))
  have hDt : HasDerivAt (fun s ↦ D x s)
      (2 * heatV a b u_a u_b ε x t * (ε / 2 * heatV_xx a b u_a u_b ε x t)) t :=
    hasDerivAt_fun_sq (hasDerivAt_heatV_t hε ht)
  have hρ_t : HasDerivAt (fun s ↦ ρ_fn x s)
      (((ε / 2 * heatS_xxx c b d u_a u_b ρ_c ρ_d ε x t * heatV a b u_a u_b ε x t +
          heatS_x c b d u_a u_b ρ_c ρ_d ε x t * (ε / 2 * heatV_xx a b u_a u_b ε x t) -
          (ε / 2 * heatS_xx c b d u_a u_b ρ_c ρ_d ε x t * heatV_x a b u_a u_b ε x t +
            heatS c b d u_a u_b ρ_c ρ_d ε x t * (ε / 2 * heatV_xxx a b u_a u_b ε x t))) *
          D x t -
        N x t * (2 * heatV a b u_a u_b ε x t * (ε / 2 * heatV_xx a b u_a u_b ε x t))) /
        D x t ^ 2) t :=
    hNt.fun_div hDt (pow_ne_zero 2 hV_pos)
  have hρ_x_fn : ∀ y : ℝ, HasDerivAt (fun z ↦ ρ_fn z t) (ρx_fn y) y := fun y ↦
    hasDerivAt_viscousPotentialR_x_fn hab hε ht
  have hS := hasDerivAt_heatS_x (c := c) (b := b) (d := d) (u_a := u_a) (u_b := u_b)
    (ρ_c := ρ_c) (ρ_d := ρ_d) (x := x) hε ht
  have hSx := hasDerivAt_heatS_xx (c := c) (b := b) (d := d) (u_a := u_a) (u_b := u_b)
    (ρ_c := ρ_c) (ρ_d := ρ_d) (x := x) hε ht
  have hSxx := hasDerivAt_heatS_xxx (c := c) (b := b) (d := d) (u_a := u_a) (u_b := u_b)
    (ρ_c := ρ_c) (ρ_d := ρ_d) (x := x) hε ht
  have hV := hasDerivAt_heatV_x (a := a) (b := b) (u_a := u_a) (u_b := u_b) (x := x) hε ht
  have hVx := hasDerivAt_heatV_xx (a := a) (b := b) (u_a := u_a) (u_b := u_b) (x := x) hε ht
  have hVxx := hasDerivAt_heatV_xxx (a := a) (b := b) (u_a := u_a) (u_b := u_b) (x := x) hε ht
  have hN_x : HasDerivAt (fun y ↦ N y t) (Nx x) x :=
    ((hSx.mul hV).sub (hS.mul hVx)).congr_deriv (by dsimp only [Nx]; ring)
  have hD_x : HasDerivAt (fun y ↦ D y t) (Dx x) x := hasDerivAt_fun_sq hV
  have hNx_x : HasDerivAt Nx
      (heatS_xxx c b d u_a u_b ρ_c ρ_d ε x t * heatV a b u_a u_b ε x t +
        heatS_xx c b d u_a u_b ρ_c ρ_d ε x t * heatV_x a b u_a u_b ε x t -
        (heatS_x c b d u_a u_b ρ_c ρ_d ε x t * heatV_xx a b u_a u_b ε x t +
          heatS c b d u_a u_b ρ_c ρ_d ε x t * heatV_xxx a b u_a u_b ε x t)) x :=
    (hSxx.mul hV).sub (hS.mul hVxx)
  have hDx_x : HasDerivAt Dx
      (2 * (heatV_x a b u_a u_b ε x t * heatV_x a b u_a u_b ε x t +
        heatV a b u_a u_b ε x t * heatV_xx a b u_a u_b ε x t)) x :=
    ((hV.const_mul 2).mul hVx).congr_deriv (by ring)
  have hnum2 : HasDerivAt (fun y ↦ Nx y * D y t - N y t * Dx y)
      ((heatS_xxx c b d u_a u_b ρ_c ρ_d ε x t * heatV a b u_a u_b ε x t +
          heatS_xx c b d u_a u_b ρ_c ρ_d ε x t * heatV_x a b u_a u_b ε x t -
          (heatS_x c b d u_a u_b ρ_c ρ_d ε x t * heatV_xx a b u_a u_b ε x t +
            heatS c b d u_a u_b ρ_c ρ_d ε x t * heatV_xxx a b u_a u_b ε x t)) * D x t -
        N x t * (2 * (heatV_x a b u_a u_b ε x t * heatV_x a b u_a u_b ε x t +
          heatV a b u_a u_b ε x t * heatV_xx a b u_a u_b ε x t))) x :=
    ((hNx_x.mul hD_x).sub (hN_x.mul hDx_x)).congr_deriv (by ring)
  have hρxx : HasDerivAt ρx_fn
      ((((heatS_xxx c b d u_a u_b ρ_c ρ_d ε x t * heatV a b u_a u_b ε x t +
            heatS_xx c b d u_a u_b ρ_c ρ_d ε x t * heatV_x a b u_a u_b ε x t -
            (heatS_x c b d u_a u_b ρ_c ρ_d ε x t * heatV_xx a b u_a u_b ε x t +
              heatS c b d u_a u_b ρ_c ρ_d ε x t * heatV_xxx a b u_a u_b ε x t)) * D x t -
          N x t * (2 * (heatV_x a b u_a u_b ε x t * heatV_x a b u_a u_b ε x t +
            heatV a b u_a u_b ε x t * heatV_xx a b u_a u_b ε x t))) * (D x t ^ 2) -
        (Nx x * D x t - N x t * Dx x) * (2 * D x t * Dx x)) / (D x t ^ 2) ^ 2) x :=
    hnum2.fun_div (hasDerivAt_fun_sq hD_x) (pow_ne_zero 2 (pow_ne_zero 2 hV_pos))
  let u_fn : ℝ → ℝ := fun y ↦ -ε * heatV_x a b u_a u_b ε y t / heatV a b u_a u_b ε y t
  let ux_fn : ℝ :=
    -ε * (heatV_xx a b u_a u_b ε x t * heatV a b u_a u_b ε x t -
      heatV_x a b u_a u_b ε x t * heatV_x a b u_a u_b ε x t) / heatV a b u_a u_b ε x t ^ 2
  have hu_pt : ∀ y : ℝ, viscousVelocity a b u_a u_b ε y t = u_fn y := fun y ↦
    viscousVelocity_eq_neg_eps_mul_heatV_x_div hε ht
  have hux : HasDerivAt u_fn ux_fn x := hasDerivAt_viscousPotentialU_x_fn hab hε ht
  have hρ_pt : ∀ y : ℝ, viscousDensity a c b d u_a u_b ρ_c ρ_d ε y t = ρ_fn y t := hρ_eq_s ht
  have hρu : HasDerivAt (fun y ↦ ρ_fn y t * u_fn y) (ρx_fn x * u_fn x + ρ_fn x t * ux_fn) x :=
    (hρ_x_fn x).mul hux
  have hρ_deriv : deriv (fun y ↦ ρ_fn y t) = ρx_fn := funext fun y ↦ (hρ_x_fn y).deriv
  rw [hρ_t_ev.deriv_eq, hρ_t.deriv]
  simp_rw [hρ_pt, hu_pt]
  rw [hρu.deriv, hρ_deriv, hρxx.deriv]
  dsimp only [ρ_fn, ρx_fn, N, D, Nx, Dx, u_fn, ux_fn]
  field_simp [hV_pos]
  ring

end HopfColeAndPDEs

end Papers.arxiv_2209_07142

end
