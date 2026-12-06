module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. M. Alvarenga, E. Cavalcanti, C. A.
   Linhares, J. A. Lourenço, J. R. P. Mahon, F. Reis, "Instantons and transseries of the Mathieu
   potential deformed by a $\mathcal{PT}$-symmetry parameter", arXiv:2207.14407 (v2),
   https://arxiv.org/abs/2207.14407, DOI: https://doi.org/10.1007/s13538-024-01593-w. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14407.Instantons

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Pöschl–Teller Fluctuation Determinant and Canonical Dilute Gas Factor $K$

Formalization of the Section 6 functional determinant ratio and fluctuation-determinant factor
$K$ (Eq. (33), `Text-Instanton.tex:306-309`) via Darboux factorization $L_1 = A^\dagger A$
and the Gelfand–Yaglom initial-value problem on $[-R, R]$.

## Main declarations

- `freeGelfandYaglom`, `freeGelfandYaglom_left`, `freeGelfandYaglom_deriv_left`,
  `freeGelfandYaglom_ode`.
- `poschlTellerGelfandYaglom`, `poschlTellerGelfandYaglom_left`,
  `poschlTellerGelfandYaglom_deriv_left`, `poschlTellerGelfandYaglom_ode`.
- `poschlTeller_gelfandYaglom_ratio_tendsto`, `poschlTeller_det_ratio_tendsto`: exact
  Gelfand–Yaglom determinant ratio $4\omega^2$ and square-root factor $2\omega$.
- `deformedFluctuationFactor`, `deformedFluctuationFactor_eq`,
  `deformedDiluteGasTransitionAmp`, `deformedDiluteGasTransitionAmp_eq_besselI`,
  `deformedDiluteGas_density_tendsto_zero`.
-/

public section

open Filter
open scoped Topology Real

namespace Papers.arxiv_2207_14407

/-- Free Gelfand–Yaglom Dirichlet solution $y_0(t) = \sinh(\kappa(t + R)) / \kappa$ on $[-R, R]$
with $y_0(-R) = 0$ and $y_0'(-R) = 1$, where $\kappa = \sqrt{\omega^2 - \lambda}$. -/
noncomputable def freeGelfandYaglom (ω lam R t : ℝ) : ℝ :=
  Real.sinh (Real.sqrt (ω ^ 2 - lam) * (t + R)) / Real.sqrt (ω ^ 2 - lam)

/-- Unfolds `freeGelfandYaglom`. -/
theorem freeGelfandYaglom_def (ω lam R t : ℝ) :
    freeGelfandYaglom ω lam R t =
      Real.sinh (Real.sqrt (ω ^ 2 - lam) * (t + R)) / Real.sqrt (ω ^ 2 - lam) := by rfl

private noncomputable def ptModePlus (ω κ t : ℝ) : ℝ :=
  (-κ + ω * Real.tanh (ω * t)) * Real.exp (κ * t)

private noncomputable def ptModeMinus (ω κ t : ℝ) : ℝ :=
  (κ + ω * Real.tanh (ω * t)) * Real.exp (-κ * t)

/-- Pöschl–Teller Gelfand–Yaglom Dirichlet solution on $[-R, R]$ solving
$(-d^2/dt^2 + \mathcal{V}''(x_{\mathcal{I}}(t), \delta) - \lambda)y = 0$ with $y(-R) = 0$ and
$y'(-R) = 1$ via Darboux factorization $L_1 = A^\dagger A$. -/
noncomputable def poschlTellerGelfandYaglom (ω lam R t : ℝ) : ℝ :=
  let κ := Real.sqrt (ω ^ 2 - lam)
  (ptModePlus ω κ (-R) * ptModeMinus ω κ t -
    ptModeMinus ω κ (-R) * ptModePlus ω κ t) / (-2 * κ * lam)

/-- Unfolds `poschlTellerGelfandYaglom`. -/
theorem poschlTellerGelfandYaglom_def (ω lam R t : ℝ) :
    poschlTellerGelfandYaglom ω lam R t =
      let κ := Real.sqrt (ω ^ 2 - lam)
      (((-κ + ω * Real.tanh (ω * (-R))) * Real.exp (κ * (-R))) *
          ((κ + ω * Real.tanh (ω * t)) * Real.exp (-κ * t)) -
        ((κ + ω * Real.tanh (ω * (-R))) * Real.exp (-κ * (-R))) *
          ((-κ + ω * Real.tanh (ω * t)) * Real.exp (κ * t))) / (-2 * κ * lam) := by rfl

private lemma hasDerivAt_tanh_mul (ω t : ℝ) :
    HasDerivAt (fun s ↦ Real.tanh (ω * s)) (ω * (1 - Real.tanh (ω * t) ^ 2)) t := by
  have hcosh : Real.cosh (ω * t) ≠ 0 := (Real.cosh_pos _).ne'
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hd : HasDerivAt (fun s ↦ Real.sinh (ω * s) / Real.cosh (ω * s))
      ((ω * Real.cosh (ω * t) * Real.cosh (ω * t) -
        Real.sinh (ω * t) * (ω * Real.sinh (ω * t))) / Real.cosh (ω * t) ^ 2) t :=
    (hlin.sinh.fun_div hlin.cosh hcosh).congr_deriv (by ring)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
    Real.tanh_eq_sinh_div_cosh (ω * s))).congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  have hhyp := Real.cosh_sq_sub_sinh_sq (ω * t)
  field_simp [hcosh]

private lemma ptModePlus_hasDerivAt (ω κ t : ℝ) :
    HasDerivAt (ptModePlus ω κ)
      ((ω ^ 2 * (1 - Real.tanh (ω * t) ^ 2) +
        κ * (-κ + ω * Real.tanh (ω * t))) * Real.exp (κ * t)) t := by
  have ht := hasDerivAt_tanh_mul ω t
  have hf := (ht.const_mul ω).const_add (-κ)
  have he : HasDerivAt (fun s ↦ Real.exp (κ * s)) (κ * Real.exp (κ * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul κ).exp
  refine (hf.fun_mul he).congr_deriv ?_; ring

private lemma ptModeMinus_hasDerivAt (ω κ t : ℝ) :
    HasDerivAt (ptModeMinus ω κ)
      ((ω ^ 2 * (1 - Real.tanh (ω * t) ^ 2) -
        κ * (κ + ω * Real.tanh (ω * t))) * Real.exp (-κ * t)) t := by
  have ht := hasDerivAt_tanh_mul ω t
  have hf := (ht.const_mul ω).const_add κ
  have he : HasDerivAt (fun s ↦ Real.exp (-κ * s)) (-κ * Real.exp (-κ * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-κ)).exp
  refine (hf.fun_mul he).congr_deriv ?_; ring

private lemma ptModePlus_ode (ω κ t : ℝ) :
    -deriv (deriv (ptModePlus ω κ)) t +
      ω ^ 2 * (1 - 2 / Real.cosh (ω * t) ^ 2) * ptModePlus ω κ t -
      (ω ^ 2 - κ ^ 2) * ptModePlus ω κ t = 0 := by
  have hd1 : deriv (ptModePlus ω κ) = fun s ↦
      (ω ^ 2 * (1 - Real.tanh (ω * s) ^ 2) +
        κ * (-κ + ω * Real.tanh (ω * s))) * Real.exp (κ * s) :=
    funext fun s ↦ (ptModePlus_hasDerivAt ω κ s).deriv
  have ht := hasDerivAt_tanh_mul ω t
  have hf := (((ht.fun_pow 2).const_sub 1).const_mul (ω ^ 2)).fun_add
    (((ht.const_mul ω).const_add (-κ)).const_mul κ)
  have he : HasDerivAt (fun s ↦ Real.exp (κ * s)) (κ * Real.exp (κ * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul κ).exp
  rw [hd1, (hf.fun_mul he).deriv]
  have hcosh : Real.cosh (ω * t) ≠ 0 := (Real.cosh_pos _).ne'
  have hsech2 : 2 / Real.cosh (ω * t) ^ 2 = 2 * (1 - Real.tanh (ω * t) ^ 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hhyp := Real.cosh_sq_sub_sinh_sq (ω * t)
    field_simp [hcosh]; linear_combination -hhyp
  rw [hsech2, ptModePlus]; ring

private lemma ptModeMinus_ode (ω κ t : ℝ) :
    -deriv (deriv (ptModeMinus ω κ)) t +
      ω ^ 2 * (1 - 2 / Real.cosh (ω * t) ^ 2) * ptModeMinus ω κ t -
      (ω ^ 2 - κ ^ 2) * ptModeMinus ω κ t = 0 := by
  have hd1 : deriv (ptModeMinus ω κ) = fun s ↦
      (ω ^ 2 * (1 - Real.tanh (ω * s) ^ 2) -
        κ * (κ + ω * Real.tanh (ω * s))) * Real.exp (-κ * s) :=
    funext fun s ↦ (ptModeMinus_hasDerivAt ω κ s).deriv
  have ht := hasDerivAt_tanh_mul ω t
  have hf := (((ht.fun_pow 2).const_sub 1).const_mul (ω ^ 2)).fun_sub
    (((ht.const_mul ω).const_add κ).const_mul κ)
  have he : HasDerivAt (fun s ↦ Real.exp (-κ * s)) (-κ * Real.exp (-κ * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-κ)).exp
  rw [hd1, (hf.fun_mul he).deriv]
  have hcosh : Real.cosh (ω * t) ≠ 0 := (Real.cosh_pos _).ne'
  have hsech2 : 2 / Real.cosh (ω * t) ^ 2 = 2 * (1 - Real.tanh (ω * t) ^ 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hhyp := Real.cosh_sq_sub_sinh_sq (ω * t)
    field_simp [hcosh]; linear_combination -hhyp
  rw [hsech2, ptModeMinus]; ring

/-- Boundary value `freeGelfandYaglom ω lam R (-R) = 0`. -/
theorem freeGelfandYaglom_left (ω lam R : ℝ) : freeGelfandYaglom ω lam R (-R) = 0 := by
  simp [freeGelfandYaglom]

/-- Initial slope `deriv (freeGelfandYaglom ω lam R) (-R) = 1` for `lam < ω ^ 2`. -/
theorem freeGelfandYaglom_deriv_left {ω lam : ℝ} (hlam : lam < ω ^ 2) (R : ℝ) :
    deriv (freeGelfandYaglom ω lam R) (-R) = 1 := by
  let κ := Real.sqrt (ω ^ 2 - lam)
  have hκ : κ ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hlam)).ne'
  have hlin : HasDerivAt (fun s : ℝ ↦ κ * (s + R)) κ (-R) := by
    simpa using ((hasDerivAt_id (-R)).add_const R).const_mul κ
  have hd : HasDerivAt (freeGelfandYaglom ω lam R) (Real.cosh (κ * (-R + R))) (-R) := by
    refine (hlin.sinh.div_const κ).congr_deriv ?_
    rw [mul_div_cancel_right₀ _ hκ]
  simpa using hd.deriv

/-- Free Gelfand–Yaglom ODE `(-d^2/dt^2 + ω^2 - lam) y = 0` for `lam < ω ^ 2`. -/
theorem freeGelfandYaglom_ode {ω lam : ℝ} (hlam : lam < ω ^ 2) (R t : ℝ) :
    -deriv (deriv (freeGelfandYaglom ω lam R)) t +
      ω ^ 2 * freeGelfandYaglom ω lam R t - lam * freeGelfandYaglom ω lam R t = 0 := by
  let κ := Real.sqrt (ω ^ 2 - lam)
  have hκ : κ ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hlam)).ne'
  have hlin (s : ℝ) : HasDerivAt (fun x : ℝ ↦ κ * (x + R)) κ s := by
    simpa using ((hasDerivAt_id s).add_const R).const_mul κ
  have hd1 : deriv (freeGelfandYaglom ω lam R) = fun s ↦ Real.cosh (κ * (s + R)) := by
    ext s
    exact ((hlin s).sinh.div_const κ |>.congr_deriv (mul_div_cancel_right₀ _ hκ)).deriv
  have hd2 : HasDerivAt (deriv (freeGelfandYaglom ω lam R))
      (κ * Real.sinh (κ * (t + R))) t := by
    rw [hd1]; simpa [mul_comm] using (hlin t).cosh
  rw [hd2.deriv, freeGelfandYaglom]
  have hsq : κ ^ 2 = ω ^ 2 - lam := Real.sq_sqrt (sub_pos.mpr hlam).le
  dsimp only [κ] at hκ hsq ⊢
  field_simp [hκ]; linear_combination -Real.sinh (κ * (t + R)) * hsq

/-- Boundary value `poschlTellerGelfandYaglom ω lam R (-R) = 0`. -/
theorem poschlTellerGelfandYaglom_left (ω lam R : ℝ) :
    poschlTellerGelfandYaglom ω lam R (-R) = 0 := by
  simp [poschlTellerGelfandYaglom, mul_comm, sub_self]

/-- Initial slope `deriv (poschlTellerGelfandYaglom ω lam R) (-R) = 1` for `lam < ω ^ 2`,
`lam ≠ 0`. -/
theorem poschlTellerGelfandYaglom_deriv_left {ω lam : ℝ} (hlam : lam < ω ^ 2)
    (hlam0 : lam ≠ 0) (R : ℝ) :
    deriv (poschlTellerGelfandYaglom ω lam R) (-R) = 1 := by
  let κ := Real.sqrt (ω ^ 2 - lam)
  have hκ : κ ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hlam)).ne'
  have hsq : κ ^ 2 = ω ^ 2 - lam := Real.sq_sqrt (sub_pos.mpr hlam).le
  have hd : HasDerivAt (poschlTellerGelfandYaglom ω lam R)
      ((ptModePlus ω κ (-R) *
          ((ω ^ 2 * (1 - Real.tanh (ω * (-R)) ^ 2) -
            κ * (κ + ω * Real.tanh (ω * (-R)))) * Real.exp (-κ * (-R))) -
        ptModeMinus ω κ (-R) *
          ((ω ^ 2 * (1 - Real.tanh (ω * (-R)) ^ 2) +
            κ * (-κ + ω * Real.tanh (ω * (-R)))) * Real.exp (κ * (-R)))) /
        (-2 * κ * lam)) (-R) :=
    (((ptModeMinus_hasDerivAt ω κ (-R)).const_mul (ptModePlus ω κ (-R))).fun_sub
      ((ptModePlus_hasDerivAt ω κ (-R)).const_mul (ptModeMinus ω κ (-R)))).div_const
      (-2 * κ * lam)
  rw [hd.deriv, ptModePlus, ptModeMinus]
  have hexp : Real.exp (κ * (-R)) * Real.exp (-κ * (-R)) = 1 := by
    rw [← Real.exp_add]; simp
  have hden : -2 * κ * lam ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hκ) hlam0
  rw [div_eq_one_iff_eq hden]
  calc _ = (Real.exp (κ * (-R)) * Real.exp (-κ * (-R))) * (-2 * κ * (ω ^ 2 - κ ^ 2)) := by ring
    _ = -2 * κ * lam := by rw [hexp, one_mul, hsq]; ring

/-- Exact Pöschl–Teller Gelfand–Yaglom ODE along the deformed instanton for `|δ| < 1`:
`-y'' + 𝒱''(x_I(t), δ) y - lam * y = 0`. -/
theorem poschlTellerGelfandYaglom_ode {δ lam : ℝ} (_hδ : |δ| < 1)
    (hlam : lam < instantonFreq δ ^ 2) (hlam0 : lam ≠ 0) (R t : ℝ) :
    -deriv (deriv (poschlTellerGelfandYaglom (instantonFreq δ) lam R)) t +
      deriv (deriv (deformedHermitianPotential δ)) (deformedInstanton δ t) *
        poschlTellerGelfandYaglom (instantonFreq δ) lam R t -
      lam * poschlTellerGelfandYaglom (instantonFreq δ) lam R t = 0 := by
  let ω := instantonFreq δ
  let κ := Real.sqrt (ω ^ 2 - lam)
  have hsq : κ ^ 2 = ω ^ 2 - lam := Real.sq_sqrt (sub_pos.mpr hlam).le
  have hlam_eq : lam = ω ^ 2 - κ ^ 2 := by linarith
  have hd1 : deriv (poschlTellerGelfandYaglom ω lam R) = fun s ↦
      (ptModePlus ω κ (-R) * deriv (ptModeMinus ω κ) s -
        ptModeMinus ω κ (-R) * deriv (ptModePlus ω κ) s) / (-2 * κ * lam) := by
    ext s
    have hm := ptModeMinus_hasDerivAt ω κ s
    have hp := ptModePlus_hasDerivAt ω κ s
    rw [hm.deriv, hp.deriv]
    exact (((hm.const_mul (ptModePlus ω κ (-R))).fun_sub
      (hp.const_mul (ptModeMinus ω κ (-R)))).div_const (-2 * κ * lam)).deriv
  have hdiff_m : DifferentiableAt ℝ (deriv (ptModeMinus ω κ)) t := by
    rw [show deriv (ptModeMinus ω κ) = fun s ↦ (ω ^ 2 * (1 - Real.tanh (ω * s) ^ 2) -
        κ * (κ + ω * Real.tanh (ω * s))) * Real.exp (-κ * s) from
      funext fun s ↦ (ptModeMinus_hasDerivAt ω κ s).deriv]
    have ht := (hasDerivAt_tanh_mul ω t).differentiableAt
    exact ((((ht.fun_pow 2).const_sub 1).const_mul (ω ^ 2)).fun_sub
      (((ht.const_mul ω).const_add κ).const_mul κ)).fun_mul
      ((differentiableAt_id.const_mul (-κ)).exp)
  have hdiff_p : DifferentiableAt ℝ (deriv (ptModePlus ω κ)) t := by
    rw [show deriv (ptModePlus ω κ) = fun s ↦ (ω ^ 2 * (1 - Real.tanh (ω * s) ^ 2) +
        κ * (-κ + ω * Real.tanh (ω * s))) * Real.exp (κ * s) from
      funext fun s ↦ (ptModePlus_hasDerivAt ω κ s).deriv]
    have ht := (hasDerivAt_tanh_mul ω t).differentiableAt
    exact ((((ht.fun_pow 2).const_sub 1).const_mul (ω ^ 2)).fun_add
      (((ht.const_mul ω).const_add (-κ)).const_mul κ)).fun_mul
      ((differentiableAt_id.const_mul κ).exp)
  have hd2 : deriv (deriv (poschlTellerGelfandYaglom ω lam R)) t =
      (ptModePlus ω κ (-R) * deriv (deriv (ptModeMinus ω κ)) t -
        ptModeMinus ω κ (-R) * deriv (deriv (ptModePlus ω κ)) t) / (-2 * κ * lam) := by
    rw [hd1]
    exact (((hdiff_m.hasDerivAt.const_mul (ptModePlus ω κ (-R))).fun_sub
      (hdiff_p.hasDerivAt.const_mul (ptModeMinus ω κ (-R)))).div_const (-2 * κ * lam)).deriv
  rw [deformedInstanton_second_deriv_potential δ t, hd2, poschlTellerGelfandYaglom]
  have hm0 := ptModeMinus_ode ω κ t
  have hp0 := ptModePlus_ode ω κ t
  have hlin : ptModePlus ω κ (-R) * deriv (deriv (ptModeMinus ω κ)) t -
      ptModeMinus ω κ (-R) * deriv (deriv (ptModePlus ω κ)) t =
      ptModePlus ω κ (-R) * (ω ^ 2 * (1 - 2 / Real.cosh (ω * t) ^ 2) * ptModeMinus ω κ t -
        (ω ^ 2 - κ ^ 2) * ptModeMinus ω κ t) -
      ptModeMinus ω κ (-R) * (ω ^ 2 * (1 - 2 / Real.cosh (ω * t) ^ 2) * ptModePlus ω κ t -
        (ω ^ 2 - κ ^ 2) * ptModePlus ω κ t) := by
    linear_combination -ptModePlus ω κ (-R) * hm0 + ptModeMinus ω κ (-R) * hp0
  have hκ_ne : κ ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hlam)).ne'
  have hden : -2 * κ * lam ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hκ_ne) hlam0
  rw [hlin]
  change (-((ptModePlus ω κ (-R) *
          (ω ^ 2 * (1 - 2 / Real.cosh (ω * t) ^ 2) * ptModeMinus ω κ t -
            (ω ^ 2 - κ ^ 2) * ptModeMinus ω κ t) -
        ptModeMinus ω κ (-R) *
          (ω ^ 2 * (1 - 2 / Real.cosh (ω * t) ^ 2) * ptModePlus ω κ t -
            (ω ^ 2 - κ ^ 2) * ptModePlus ω κ t)) / (-2 * κ * lam)) +
      ω ^ 2 * (1 - 2 / Real.cosh (ω * t) ^ 2) *
        ((ptModePlus ω κ (-R) * ptModeMinus ω κ t -
          ptModeMinus ω κ (-R) * ptModePlus ω κ t) / (-2 * κ * lam)) -
      lam * ((ptModePlus ω κ (-R) * ptModeMinus ω κ t -
          ptModeMinus ω κ (-R) * ptModePlus ω κ t) / (-2 * κ * lam))) = 0
  field_simp [hden]
  rw [hlam_eq]; ring

/-- Infinite-interval limit of the Gelfand–Yaglom determinant ratio
$\lim_{R \to \infty} y^{\mathrm{PT}}_\lambda(R) / y^{\mathrm{free}}_\lambda(R) =
(\sqrt{\omega^2 - \lambda} - \omega) / (\sqrt{\omega^2 - \lambda} + \omega)$ for $\omega > 0$
and $\lambda < 0$. -/
theorem poschlTeller_gelfandYaglom_ratio_tendsto {ω lam : ℝ} (hω : 0 < ω) (hlam : lam < 0) :
    Tendsto (fun R : ℝ ↦ poschlTellerGelfandYaglom ω lam R R / freeGelfandYaglom ω lam R R)
      atTop (𝓝 ((Real.sqrt (ω ^ 2 - lam) - ω) / (Real.sqrt (ω ^ 2 - lam) + ω))) := by
  let κ := Real.sqrt (ω ^ 2 - lam)
  have hκ : ω < κ := Real.lt_sqrt_of_sq_lt (by linarith)
  have hκ_pos : 0 < κ := hω.trans hκ
  have hsq : κ ^ 2 = ω ^ 2 - lam := Real.sq_sqrt (by nlinarith)
  have hlim_val : (κ - ω) / (κ + ω) = (κ - ω) ^ 2 / (-lam) := by
    have hlam_eq : -lam = (κ - ω) * (κ + ω) := by linarith
    rw [hlam_eq]
    field_simp [(add_pos hκ_pos hω).ne', (sub_pos.mpr hκ).ne']
  have hev : ∀ᶠ R : ℝ in atTop,
      poschlTellerGelfandYaglom ω lam R R / freeGelfandYaglom ω lam R R =
        ((κ - ω * Real.tanh (ω * R)) ^ 2 -
          (κ + ω * Real.tanh (ω * R)) ^ 2 * Real.exp (-4 * κ * R)) /
          (-lam * (1 - Real.exp (-4 * κ * R))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hnum_eq :
        ptModePlus ω κ (-R) * ptModeMinus ω κ R - ptModeMinus ω κ (-R) * ptModePlus ω κ R =
          (κ - ω * Real.tanh (ω * R)) ^ 2 * Real.exp (2 * κ * R) -
            (κ + ω * Real.tanh (ω * R)) ^ 2 * Real.exp (-2 * κ * R) := by
      simp only [ptModePlus, ptModeMinus]
      rw [show ω * -R = -(ω * R) by ring, Real.tanh_neg]
      have h1 : Real.exp (κ * -R) * Real.exp (-κ * R) = Real.exp (-2 * κ * R) := by
        rw [← Real.exp_add]; ring_nf
      have h2 : Real.exp (-κ * -R) * Real.exp (κ * R) = Real.exp (2 * κ * R) := by
        rw [← Real.exp_add]; ring_nf
      calc (-κ + ω * -Real.tanh (ω * R)) * Real.exp (κ * -R) *
              ((κ + ω * Real.tanh (ω * R)) * Real.exp (-κ * R)) -
            (κ + ω * -Real.tanh (ω * R)) * Real.exp (-κ * -R) *
              ((-κ + ω * Real.tanh (ω * R)) * Real.exp (κ * R))
          = (κ - ω * Real.tanh (ω * R)) ^ 2 * (Real.exp (-κ * -R) * Real.exp (κ * R)) -
              (κ + ω * Real.tanh (ω * R)) ^ 2 * (Real.exp (κ * -R) * Real.exp (-κ * R)) := by
            ring
        _ = _ := by rw [h1, h2]
    have hsinh : Real.sinh (κ * (R + R)) = (Real.exp (2 * κ * R) - Real.exp (-2 * κ * R)) / 2 := by
      rw [Real.sinh_eq]; ring_nf
    have he_ne : Real.exp (2 * κ * R) ≠ 0 := (Real.exp_pos _).ne'
    have he4 : Real.exp (-2 * κ * R) / Real.exp (2 * κ * R) = Real.exp (-4 * κ * R) := by
      rw [← Real.exp_sub]; ring_nf
    have hsub_ne : Real.exp (2 * κ * R) - Real.exp (-2 * κ * R) ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by nlinarith)).ne'
    rw [poschlTellerGelfandYaglom, freeGelfandYaglom]
    dsimp only [κ] at *
    rw [hnum_eq, hsinh, ← he4]
    field_simp [hκ_pos.ne', hlam.ne, he_ne, hsub_ne]
  have htanh : Tendsto (fun R : ℝ ↦ Real.tanh (ω * R)) atTop (𝓝 1) := by
    have ht_exp : Tendsto (fun R : ℝ ↦ Real.exp (-2 * ω * R)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    have heq : (fun R : ℝ ↦ Real.tanh (ω * R)) =
        fun R : ℝ ↦ (1 - Real.exp (-2 * ω * R)) / (1 + Real.exp (-2 * ω * R)) := by
      ext R; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hpos : Real.exp (ω * R) ≠ 0 := (Real.exp_pos _).ne'
      have hexp : Real.exp (-(ω * R)) = Real.exp (-2 * ω * R) * Real.exp (ω * R) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp]; field_simp [hpos]
    rw [heq]
    convert (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_exp).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add ht_exp) (by norm_num)) using 1
    simp
  have hexp4 : Tendsto (fun R : ℝ ↦ Real.exp (-4 * κ * R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have hnum_t : Tendsto (fun R : ℝ ↦ (κ - ω * Real.tanh (ω * R)) ^ 2 -
      (κ + ω * Real.tanh (ω * R)) ^ 2 * Real.exp (-4 * κ * R)) atTop (𝓝 ((κ - ω) ^ 2)) := by
    simpa using (((tendsto_const_nhds (x := κ)).sub (htanh.const_mul ω)).pow 2).sub
      ((((tendsto_const_nhds (x := κ)).add (htanh.const_mul ω)).pow 2).mul hexp4)
  have hden_t : Tendsto (fun R : ℝ ↦ -lam * (1 - Real.exp (-4 * κ * R))) atTop (𝓝 (-lam)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp4).const_mul (-lam)
  refine (Tendsto.congr' (hev.mono fun _ h ↦ h.symm)
    (hnum_t.div hden_t (neg_ne_zero.mpr hlam.ne))).trans ?_
  rw [hlim_val]

/-- Zero-mode-stripped functional determinant ratio:
$\lim_{\lambda \to 0^-} \frac{1}{-\lambda}
\frac{\sqrt{\omega^2 - \lambda} - \omega}{\sqrt{\omega^2 - \lambda} + \omega} =
\frac{1}{4\omega^2}$, establishing
$|\det(-\partial_t^2 + \omega^2) / \det'(-\partial_t^2 + \mathcal{V}''(x_{\mathcal{I}}))|^{1/2}
= 2\omega$. -/
theorem poschlTeller_det_ratio_tendsto {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun lam : ℝ ↦
      ((Real.sqrt (ω ^ 2 - lam) - ω) / (Real.sqrt (ω ^ 2 - lam) + ω)) / (-lam))
      (𝓝[<] 0) (𝓝 ((4 * ω ^ 2)⁻¹)) := by
  have hev : ∀ᶠ lam : ℝ in 𝓝[<] 0,
      ((Real.sqrt (ω ^ 2 - lam) - ω) / (Real.sqrt (ω ^ 2 - lam) + ω)) / (-lam) =
        ((Real.sqrt (ω ^ 2 - lam) + ω) ^ 2)⁻¹ := by
    filter_upwards [eventually_mem_nhdsWithin] with lam (hlam : lam < 0)
    have hκ_pos : 0 < Real.sqrt (ω ^ 2 - lam) := Real.sqrt_pos.mpr (by nlinarith)
    have hsq : Real.sqrt (ω ^ 2 - lam) ^ 2 = ω ^ 2 - lam := Real.sq_sqrt (by nlinarith)
    have hadd_ne : Real.sqrt (ω ^ 2 - lam) + ω ≠ 0 := (add_pos hκ_pos hω).ne'
    field_simp [hlam.ne, hadd_ne]; linarith
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hsqrt : Tendsto (fun lam : ℝ ↦ Real.sqrt (ω ^ 2 - lam)) (𝓝[<] 0) (𝓝 ω) := by
    have hsub : Tendsto (fun lam : ℝ ↦ ω ^ 2 - lam) (𝓝[<] 0) (𝓝 (ω ^ 2)) := by
      have h0 : Tendsto (fun lam : ℝ ↦ ω ^ 2 - lam) (𝓝 (0 : ℝ)) (𝓝 (ω ^ 2 - 0)) :=
        (tendsto_const_nhds (x := ω ^ 2)).sub tendsto_id
      rw [sub_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    simpa [Function.comp_def, Real.sqrt_sq hω.le] using
      (Real.continuous_sqrt.tendsto (ω ^ 2)).comp hsub
  rw [show (4 * ω ^ 2)⁻¹ = ((ω + ω) ^ 2)⁻¹ by ring]
  exact ((hsqrt.add tendsto_const_nhds).pow 2).inv₀ (by positivity)

/-- Canonical Eq. (33) fluctuation-determinant factor
$K(\delta, \hbar) = \left(\frac{S(\delta)}{2\pi\hbar}\right)^{1/2} \cdot 2\omega(\delta)$,
using
$|\det(-\partial_t^2 + \omega^2) / \det'(-\partial_t^2 + \mathcal{V}''(x_{\mathcal{I}}))|^{1/2}
= 2\omega$. -/
noncomputable def deformedFluctuationFactor (δ hbar : ℝ) : ℝ :=
  Real.sqrt (deformedInstantonAction δ / (2 * Real.pi * hbar)) * (2 * instantonFreq δ)

/-- Simplified closed form $K(\delta, \hbar) = 2\omega(\delta)\sqrt{\omega(\delta)/(\pi\hbar)}$
for $|\delta| \le 1$. -/
theorem deformedFluctuationFactor_eq {δ hbar : ℝ} (hδ : |δ| ≤ 1) :
    deformedFluctuationFactor δ hbar =
      2 * instantonFreq δ * Real.sqrt (instantonFreq δ / (Real.pi * hbar)) := by
  rw [deformedFluctuationFactor, deformedInstantonAction_eq_two_mul_freq hδ,
    show (2 * instantonFreq δ) / (2 * Real.pi * hbar) = instantonFreq δ / (Real.pi * hbar) by ring,
    mul_comm]

/-- Canonical $\delta$-deformed dilute-gas transition amplitude $\langle j_+ \mid e^{-HT/\hbar}
\mid j_- \rangle$ using `instantonFreq δ`, `deformedFluctuationFactor δ hbar`, and
`deformedInstantonAction δ`. -/
noncomputable def deformedDiluteGasTransitionAmp (δ hbar T : ℝ) (jPlus jMinus : ℤ) : ℝ :=
  diluteGasTransitionAmp (instantonFreq δ) (deformedFluctuationFactor δ hbar)
    (deformedInstantonAction δ) hbar T jPlus jMinus

/-- Closed-form modified Bessel representation of `deformedDiluteGasTransitionAmp`. -/
theorem deformedDiluteGasTransitionAmp_eq_besselI (δ hbar T : ℝ) (jPlus jMinus : ℤ) :
    deformedDiluteGasTransitionAmp δ hbar T jPlus jMinus =
      Real.sqrt (instantonFreq δ / (Real.pi * hbar)) * Real.exp (-(instantonFreq δ * T / 2)) *
        Real.besselI (jPlus - jMinus).natAbs
          (2 * (deformedFluctuationFactor δ hbar *
            Real.exp (-deformedInstantonAction δ / hbar) * T)) :=
  diluteGasTransitionAmp_eq_besselI _ _ _ _ _ _ _

/-- Exponential suppression of the canonical $\delta$-deformed dilute-gas instanton density
$K(\delta, \hbar) \exp(-S(\delta) / \hbar) \to 0$ as $\hbar \to 0^+$ for $|\delta| < 1$. -/
theorem deformedDiluteGas_density_tendsto_zero {δ : ℝ} (hδ : |δ| < 1) :
    Tendsto (fun hbar : ℝ ↦
      deformedFluctuationFactor δ hbar * Real.exp (-deformedInstantonAction δ / hbar))
      (𝓝[>] 0) (𝓝 0) := by
  let S := deformedInstantonAction δ
  have hS : 0 < S := by
    dsimp only [S]; rw [deformedInstantonAction_eq_two_mul_freq hδ.le]
    exact mul_pos two_pos (instantonFreq_pos hδ)
  let C : ℝ := Real.sqrt (S / (2 * Real.pi)) * (2 * instantonFreq δ)
  have hev : ∀ᶠ hbar : ℝ in 𝓝[>] 0,
      deformedFluctuationFactor δ hbar * Real.exp (-S / hbar) =
        C * (Real.exp (-S * hbar⁻¹) / hbar⁻¹ ^ (-(1 : ℝ) / 2)) := by
    filter_upwards [eventually_mem_nhdsWithin] with hbar (hh : 0 < hbar)
    rw [deformedFluctuationFactor,
      show S / (2 * Real.pi * hbar) = (S / (2 * Real.pi)) * hbar⁻¹ by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow hbar⁻¹,
      show (-(1 : ℝ)) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (inv_nonneg.mpr hh.le),
      div_inv_eq_mul, show -S / hbar = -S * hbar⁻¹ by ring]
    dsimp only [C]; ring
  have hinv : Tendsto (fun u : ℝ ↦ Real.exp (-S * u) / u ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) :=
    (isLittleO_exp_neg_mul_rpow_atTop hS (-(1 : ℝ) / 2)).tendsto_div_nhds_zero
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  simpa using (hinv.comp tendsto_inv_nhdsGT_zero).const_mul C

end Papers.arxiv_2207_14407
