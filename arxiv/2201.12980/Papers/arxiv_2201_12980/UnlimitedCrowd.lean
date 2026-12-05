module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahnuma Islam and Akif Ibraguimov
   (Akif Ibragimov), "Einstein's Brownian motion model for chemotactic system and traveling band",
   arXiv:2201.12980, https://arxiv.org/abs/2201.12980. Original paper copyright (c) 2022 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12980.UnlimitedNoCrowd

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Traveling-Band Bounds With Crowd Effect for Unlimited Substrates

Formalizes the crowd-perturbation parameter, the sharp logarithmic-Hessian bound `B`, the
exponential scaling rates `λ_-` and `λ_+`, the scaled PDE identities, and the sub- and
super-solution inequalities of Theorem 2 (`\label{thm_mod2}`) and Remark 2 from Subsection 4.2
(`\label{lim_alpha_neq_0}`, lines 409–486) of Rahnuma Islam and Akif Ibraguimov, *Einstein's
Brownian motion model for chemotactic system and traveling band* (`arXiv:2201.12980`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2201_12980.Chemotaxis`:

- **Crowd perturbation parameter, Hessian bound, and exponential rates**:
  - `crowdPerturbParam`, `crowdPerturbParam_def`,
    `crowdPerturbParam_apply`.
  - `logSubstrateHessianBound`, `logSubstrateHessianBound_def`,
    `logSubstrateHessianBound_apply`, `logSubstrateHessianBound_pos`.
  - `lambdaMinus`, `lambdaMinus_def`, `lambdaMinus_apply`,
    `lambdaPlus`, `lambdaPlus_def`, `lambdaPlus_apply`,
    `lambdaMinus_eq_neg_lambdaPlus`.
- **Logarithmic second derivative and sharp supremum bound**:
  - `deriv_deriv_log_prop1V_eq`, `abs_deriv_deriv_log_prop1V_le`.
  - `abs_deriv_deriv_log_travelingWave_le`,
    `exists_abs_deriv_deriv_log_travelingWave_eq`,
    `sSup_abs_deriv_deriv_log_travelingWave_eq`.
- **Exponentially scaled PDE operator identities**:
  - `chemotaxisCellOp_exp_mul`, `unlimitedSubstrateOp_exp_mul`,
    `chemotaxisCellOp_exp_mul_prop1`.
- **Sub- and super-solution inequalities and exponential envelopes**:
  - `thm_mod2_alpha_pos`, `thm_mod2`,
    `thm_mod2_remark_alpha_neg`, `thm_mod2_prop1`.

## Source correspondence

- `chemotaxis.tex` (Subsection 4.2 `\label{lim_alpha_neq_0}`,
  lines 409–486):
  - Line 415 ($\alpha = \gamma \tau - \beta$): `crowdPerturbParam`.
  - Eq. `\label{ln_constr}`: `logSubstrateHessianBound`,
    `logSubstrateHessianBound_pos`, `abs_deriv_deriv_log_travelingWave_le`,
    `exists_abs_deriv_deriv_log_travelingWave_eq`,
    `sSup_abs_deriv_deriv_log_travelingWave_eq`.
  - Eqs. `\label{lambda-}` and `\label{lambda+}`: `lambdaMinus`,
    `lambdaPlus`.
  - Lines 446–450: `deriv_deriv_log_prop1V_eq`, `chemotaxisCellOp_exp_mul`,
    `unlimitedSubstrateOp_exp_mul`, `chemotaxisCellOp_exp_mul_prop1`.
  - Theorem `\label{thm_mod2}`: `thm_mod2_alpha_pos`, `thm_mod2`,
    `thm_mod2_prop1`.
  - Remark 2 (line 479): `thm_mod2_remark_alpha_neg`.

Note: The PDE inequalities for `(u_±, v_±)` hold globally on `ℝ × ℝ`, while the baseline
exponential envelope comparisons `e^{\lambda_- t} u ≤ u ≤ e^{\lambda_+ t} u` (or
`u_+ ≤ u ≤ u_-` for `\alpha < 0`) hold for forward time `0 ≤ t`.
-/

@[expose] public section

namespace Papers.arxiv_2201_12980.Chemotaxis

open Filter
open scoped Topology

/-! ### 1. Crowd Perturbation Parameter, Hessian Bound, and Exponential Rates -/

/-- Crowd perturbation parameter $\alpha = \gamma \tau - \beta$ measuring departure from the
quorum-sensing balance $\gamma \tau = \beta$. -/
def crowdPerturbParam (τ β γ : ℝ) : ℝ :=
  γ * τ - β

/-- Definitional unfolding of `Chemotaxis.crowdPerturbParam`. -/
theorem crowdPerturbParam_def (τ β γ : ℝ) :
    crowdPerturbParam τ β γ = γ * τ - β :=
  rfl

/-- Evaluation formula for `Chemotaxis.crowdPerturbParam`. -/
@[simp, grind =]
theorem crowdPerturbParam_apply (τ β γ : ℝ) :
    crowdPerturbParam τ β γ = γ * τ - β :=
  rfl

/-- Sharp upper bound $B = \frac{1}{d - 1} \frac{\tau^2 c^2}{\mu^2}$ on
$\left|\frac{\partial^2 \ln v}{\partial x^2}\right|$ for no-crowd traveling-band solutions,
where $d = \frac{2\beta}{\mu}$ is `Chemotaxis.chemotaxisRatio`. Totalized to `0` when
$\mu = 0$ or $d = 1$. -/
noncomputable def logSubstrateHessianBound (τ β μ c : ℝ) : ℝ :=
  1 / (chemotaxisRatio β μ - 1) * (τ ^ 2 * c ^ 2 / μ ^ 2)

/-- Definitional unfolding of `Chemotaxis.logSubstrateHessianBound`. -/
theorem logSubstrateHessianBound_def (τ β μ c : ℝ) :
    logSubstrateHessianBound τ β μ c =
      1 / (chemotaxisRatio β μ - 1) * (τ ^ 2 * c ^ 2 / μ ^ 2) :=
  rfl

/-- Evaluation formula for `Chemotaxis.logSubstrateHessianBound`. -/
@[simp, grind =]
theorem logSubstrateHessianBound_apply (τ β μ c : ℝ) :
    logSubstrateHessianBound τ β μ c =
      1 / (chemotaxisRatio β μ - 1) * (τ ^ 2 * c ^ 2 / μ ^ 2) :=
  rfl

/-- Strict positivity of `Chemotaxis.logSubstrateHessianBound` whenever $\tau \ne 0$, $\mu \ne 0$,
$c \ne 0$, and $d = \frac{2\beta}{\mu} > 1$. -/
theorem logSubstrateHessianBound_pos {τ β μ c : ℝ}
    (hτ : τ ≠ 0) (hμ : μ ≠ 0) (hc : c ≠ 0) (hd : 1 < chemotaxisRatio β μ) :
    0 < logSubstrateHessianBound τ β μ c := by
  rw [logSubstrateHessianBound_def]
  have hd_sub : 0 < chemotaxisRatio β μ - 1 := sub_pos.mpr hd
  positivity

/-- Lower exponential scaling rate $\lambda_- = -\frac{\alpha B}{\tau}$ constructed from
$\alpha = \gamma \tau - \beta$ and $B = \mathrm{logSubstrateHessianBound}$. Totalized to `0`
when $\tau = 0$. -/
noncomputable def lambdaMinus (τ β μ γ c : ℝ) : ℝ :=
  -(crowdPerturbParam τ β γ * logSubstrateHessianBound τ β μ c / τ)

/-- Definitional unfolding of `Chemotaxis.lambdaMinus`. -/
theorem lambdaMinus_def (τ β μ γ c : ℝ) :
    lambdaMinus τ β μ γ c =
      -(crowdPerturbParam τ β γ * logSubstrateHessianBound τ β μ c / τ) :=
  rfl

/-- Evaluation formula for `Chemotaxis.lambdaMinus`. -/
@[simp, grind =]
theorem lambdaMinus_apply (τ β μ γ c : ℝ) :
    lambdaMinus τ β μ γ c =
      -(crowdPerturbParam τ β γ * logSubstrateHessianBound τ β μ c / τ) :=
  rfl

/-- Upper exponential scaling rate $\lambda_+ = \frac{\alpha B}{\tau}$ constructed from
$\alpha = \gamma \tau - \beta$ and $B = \mathrm{logSubstrateHessianBound}$. Totalized to `0`
when $\tau = 0$. -/
noncomputable def lambdaPlus (τ β μ γ c : ℝ) : ℝ :=
  crowdPerturbParam τ β γ * logSubstrateHessianBound τ β μ c / τ

/-- Definitional unfolding of `Chemotaxis.lambdaPlus`. -/
theorem lambdaPlus_def (τ β μ γ c : ℝ) :
    lambdaPlus τ β μ γ c =
      crowdPerturbParam τ β γ * logSubstrateHessianBound τ β μ c / τ :=
  rfl

/-- Evaluation formula for `Chemotaxis.lambdaPlus`. -/
@[simp, grind =]
theorem lambdaPlus_apply (τ β μ γ c : ℝ) :
    lambdaPlus τ β μ γ c =
      crowdPerturbParam τ β γ * logSubstrateHessianBound τ β μ c / τ :=
  rfl

/-- Symmetry relation $\lambda_- = -\lambda_+$ between `Chemotaxis.lambdaMinus` and
`Chemotaxis.lambdaPlus`. -/
theorem lambdaMinus_eq_neg_lambdaPlus (τ β μ γ c : ℝ) :
    lambdaMinus τ β μ γ c = -lambdaPlus τ β μ γ c :=
  rfl

/-! ### 2. Logarithmic Second Derivative and Sharp Supremum Bound -/

private lemma deriv_log_prop1V_profile {τ β μ c vInf : ℝ} (hvInf : 0 < vInf) :
    deriv (fun z ↦ Real.log (prop1V τ β μ c vInf z)) =
      fun z ↦ (1 / (chemotaxisRatio β μ - 1)) * (2 * τ * c / μ) *
        (1 + Real.exp ((2 * τ * c / μ) * z))⁻¹ := by
  set κ := 2 * τ * c / μ
  set p := -(1 / (chemotaxisRatio β μ - 1))
  have hlog_eq : (fun z ↦ Real.log (prop1V τ β μ c vInf z)) =
      fun z ↦ Real.log vInf + p * Real.log (1 + Real.exp (-κ * z)) := by
    ext z
    rw [prop1V_def]
    have hE1 : 0 < 1 + Real.exp (-κ * z) := add_pos one_pos (Real.exp_pos _)
    rw [Real.log_mul hvInf.ne' (Real.rpow_pos_of_pos hE1 _).ne', Real.log_rpow hE1]
  ext z
  rw [hlog_eq]
  have hlin : HasDerivAt (fun w ↦ -κ * w) (-κ) z := by
    simpa using (hasDerivAt_id z).const_mul (-κ)
  have hexp : HasDerivAt (fun w ↦ Real.exp (-κ * w)) (Real.exp (-κ * z) * (-κ)) z := hlin.exp
  have hadd : HasDerivAt (fun w ↦ 1 + Real.exp (-κ * w)) (Real.exp (-κ * z) * (-κ)) z :=
    hexp.const_add 1
  have hE1 : 0 < 1 + Real.exp (-κ * z) := add_pos one_pos (Real.exp_pos _)
  have hE2 : 0 < 1 + Real.exp (κ * z) := add_pos one_pos (Real.exp_pos _)
  have hlog : HasDerivAt (fun w ↦ Real.log (1 + Real.exp (-κ * w)))
      (Real.exp (-κ * z) * (-κ) / (1 + Real.exp (-κ * z))) z :=
    hadd.log hE1.ne'
  have htot : HasDerivAt (fun w ↦ Real.log vInf + p * Real.log (1 + Real.exp (-κ * w)))
      (p * (Real.exp (-κ * z) * (-κ) / (1 + Real.exp (-κ * z)))) z :=
    (hlog.const_mul p).const_add (Real.log vInf)
  rw [htot.deriv]
  have hexp_mul : Real.exp (-κ * z) * Real.exp (κ * z) = 1 := by
    rw [← Real.exp_add, show -κ * z + κ * z = 0 by ring, Real.exp_zero]
  have hfrac : Real.exp (-κ * z) / (1 + Real.exp (-κ * z)) = (1 + Real.exp (κ * z))⁻¹ := by
    field_simp [hE1.ne', hE2.ne']
    rw [← neg_mul]
    calc
      Real.exp (-κ * z) * (1 + Real.exp (κ * z))
          = Real.exp (-κ * z) + Real.exp (-κ * z) * Real.exp (κ * z) := by ring
      _ = Real.exp (-κ * z) + 1 := by rw [hexp_mul]
      _ = 1 + Real.exp (-κ * z) := by ring
  calc
    p * (Real.exp (-κ * z) * (-κ) / (1 + Real.exp (-κ * z)))
        = -p * κ * (Real.exp (-κ * z) / (1 + Real.exp (-κ * z))) := by ring
    _ = -p * κ * (1 + Real.exp (κ * z))⁻¹ := by rw [hfrac]
    _ = (1 / (chemotaxisRatio β μ - 1)) * κ * (1 + Real.exp (κ * z))⁻¹ := by
          dsimp only [p]
          ring

/-- Exact second spatial derivative formula for the logarithm of the normalized traveling-band
substrate wave `fun y ↦ Real.log (prop1V τ β μ c vInf (y - c * t))` when $v_\infty > 0$. -/
theorem deriv_deriv_log_prop1V_eq {τ β μ c vInf : ℝ} (hvInf : 0 < vInf) (x t : ℝ) :
    deriv (deriv (fun y ↦ Real.log (prop1V τ β μ c vInf (y - c * t)))) x =
      -(1 / (chemotaxisRatio β μ - 1)) * (4 * τ ^ 2 * c ^ 2 / μ ^ 2) *
        Real.exp ((2 * τ * c / μ) * (x - c * t)) *
        (1 + Real.exp ((2 * τ * c / μ) * (x - c * t))) ^ (-2 : ℤ) := by
  have htw : (fun y ↦ Real.log (prop1V τ β μ c vInf (y - c * t))) =
      fun y ↦ Real.log (travelingWave (prop1V τ β μ c vInf) c y t) :=
    rfl
  rw [htw, deriv_deriv_space_log_travelingWave, deriv_log_prop1V_profile hvInf]
  set κ := 2 * τ * c / μ
  set z := x - c * t
  have hlin : HasDerivAt (fun w ↦ κ * w) κ z := by
    simpa using (hasDerivAt_id z).const_mul κ
  have hexp : HasDerivAt (fun w ↦ Real.exp (κ * w)) (Real.exp (κ * z) * κ) z := hlin.exp
  have hadd : HasDerivAt (fun w ↦ 1 + Real.exp (κ * w)) (Real.exp (κ * z) * κ) z :=
    hexp.const_add 1
  have hE2 : 0 < 1 + Real.exp (κ * z) := add_pos one_pos (Real.exp_pos _)
  have hinv : HasDerivAt (fun w ↦ (1 + Real.exp (κ * w))⁻¹)
      (-(Real.exp (κ * z) * κ) / (1 + Real.exp (κ * z)) ^ 2) z :=
    hadd.inv hE2.ne'
  have htot : HasDerivAt (fun w ↦ (1 / (chemotaxisRatio β μ - 1)) * κ * (1 + Real.exp (κ * w))⁻¹)
      ((1 / (chemotaxisRatio β μ - 1)) * κ *
        (-(Real.exp (κ * z) * κ) / (1 + Real.exp (κ * z)) ^ 2)) z :=
    hinv.const_mul ((1 / (chemotaxisRatio β μ - 1)) * κ)
  rw [htot.deriv]
  have hzpow : (1 + Real.exp (κ * z)) ^ (-2 : ℤ) = ((1 + Real.exp (κ * z)) ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
  rw [hzpow]
  dsimp only [κ, z]
  ring

/-- Sharp pointwise upper bound
$\left|\frac{\partial^2}{\partial x^2} \ln v(x - c t)\right| \le B$ for the normalized substrate
profile `Chemotaxis.prop1V` when $v_\infty > 0$ and $d = \frac{2\beta}{\mu} > 1$. -/
theorem abs_deriv_deriv_log_prop1V_le {τ β μ c vInf : ℝ}
    (hvInf : 0 < vInf) (hd : 1 < chemotaxisRatio β μ) (x t : ℝ) :
    |deriv (deriv (fun y ↦ Real.log (prop1V τ β μ c vInf (y - c * t)))) x| ≤
      logSubstrateHessianBound τ β μ c := by
  rw [deriv_deriv_log_prop1V_eq hvInf x t, logSubstrateHessianBound_def]
  set E := Real.exp ((2 * τ * c / μ) * (x - c * t))
  have hE_pos : 0 < E := Real.exp_pos _
  have hE1_pos : 0 < 1 + E := add_pos one_pos hE_pos
  have hd_sub : 0 < chemotaxisRatio β μ - 1 := sub_pos.mpr hd
  have hzpow : (1 + E) ^ (-2 : ℤ) = ((1 + E) ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
  have hrew :
      -(1 / (chemotaxisRatio β μ - 1)) * (4 * τ ^ 2 * c ^ 2 / μ ^ 2) * E * (1 + E) ^ (-2 : ℤ) =
        -((1 / (chemotaxisRatio β μ - 1) * (τ ^ 2 * c ^ 2 / μ ^ 2)) * (4 * E / (1 + E) ^ 2)) := by
    rw [hzpow]
    ring
  rw [hrew, abs_neg, abs_of_nonneg (by positivity)]
  have h4E : 4 * E ≤ (1 + E) ^ 2 := by nlinarith [sq_nonneg (1 - E)]
  have hratio : 4 * E / (1 + E) ^ 2 ≤ 1 := div_le_one_of_le₀ h4E (by positivity)
  have hB_nonneg : 0 ≤ 1 / (chemotaxisRatio β μ - 1) * (τ ^ 2 * c ^ 2 / μ ^ 2) := by positivity
  calc
    (1 / (chemotaxisRatio β μ - 1) * (τ ^ 2 * c ^ 2 / μ ^ 2)) * (4 * E / (1 + E) ^ 2)
        ≤ (1 / (chemotaxisRatio β μ - 1) * (τ ^ 2 * c ^ 2 / μ ^ 2)) * 1 :=
      mul_le_mul_of_nonneg_left hratio hB_nonneg
    _ = 1 / (chemotaxisRatio β μ - 1) * (τ ^ 2 * c ^ 2 / μ ^ 2) := mul_one _

private lemma exists_prop1_shift_of_isClassical {τ β μ k c vInf : ℝ} {uProf vProf : ℝ → ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ) (hu : ContDiff ℝ 2 uProf) (hv : ContDiff ℝ 2 vProf)
    (hu_pos : ∀ ζ, 0 < uProf ζ) (hv_pos : ∀ ζ, 0 < vProf ζ)
    (hsol : IsClassicalUnlimitedNoCrowd τ β μ k
      (travelingWave uProf c) (travelingWave vProf c))
    (hu_top : Tendsto uProf atTop (𝓝 0)) (hu'_top : Tendsto (deriv uProf) atTop (𝓝 0))
    (hv_top : Tendsto vProf atTop (𝓝 vInf)) :
    ∃ ζ₀ : ℝ, ∀ y t : ℝ,
      deriv (deriv (fun z ↦ Real.log (travelingWave vProf c z t))) y =
        deriv (deriv (fun z ↦ Real.log (prop1V τ β μ c vInf (z - c * t)))) (y - ζ₀) := by
  rcases eq_unlimitedNoCrowd_of_isClassical hτ hμ hk hc hvInf hd hu hv hu_pos hv_pos hsol
      hu_top hu'_top hv_top with
    ⟨C₁, hC₁, _, hv_eq⟩
  refine ⟨(μ / (2 * τ * c)) * Real.log (C₁ / prop1C1 τ β μ k c vInf), fun y t ↦ ?_⟩
  set ζ₀ := (μ / (2 * τ * c)) * Real.log (C₁ / prop1C1 τ β μ k c vInf)
  let g : ℝ → ℝ := fun z ↦ Real.log (prop1V τ β μ c vInf (z - c * t))
  have hfun : (fun z ↦ Real.log (travelingWave vProf c z t)) = fun z ↦ g (z - ζ₀) := by
    ext z
    rw [travelingWave_def, hv_eq, unlimitedNoCrowdV_eq_prop1V_shift hτ hμ hk hc hC₁ hvInf hd]
    dsimp only [g]
    congr 2
    ring
  have hderiv1 : (deriv fun z ↦ g (z - ζ₀)) = fun z ↦ deriv g (z - ζ₀) := by
    ext z
    exact deriv_comp_sub_const g ζ₀ z
  rw [hfun, hderiv1]
  exact deriv_comp_sub_const (deriv g) ζ₀ y

/-- Pointwise bound
$\left|\frac{\partial^2}{\partial x^2} \ln v(x, t)\right| \le B$ for any positive $C^2$
traveling-band solution `(uProf, vProf)` of the unlimited-substrate no-crowd system satisfying
the asymptotic boundary conditions at $+\infty$. -/
theorem abs_deriv_deriv_log_travelingWave_le {τ β μ k c vInf : ℝ} {uProf vProf : ℝ → ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ) (hu : ContDiff ℝ 2 uProf) (hv : ContDiff ℝ 2 vProf)
    (hu_pos : ∀ ζ, 0 < uProf ζ) (hv_pos : ∀ ζ, 0 < vProf ζ)
    (hsol : IsClassicalUnlimitedNoCrowd τ β μ k
      (travelingWave uProf c) (travelingWave vProf c))
    (hu_top : Tendsto uProf atTop (𝓝 0)) (hu'_top : Tendsto (deriv uProf) atTop (𝓝 0))
    (hv_top : Tendsto vProf atTop (𝓝 vInf)) :
    ∀ x t, |deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y t))) x| ≤
      logSubstrateHessianBound τ β μ c := by
  rcases exists_prop1_shift_of_isClassical hτ hμ hk hc hvInf hd hu hv hu_pos hv_pos hsol
      hu_top hu'_top hv_top with
    ⟨ζ₀, hshift⟩
  intro x t
  rw [hshift x t]
  exact abs_deriv_deriv_log_prop1V_le hvInf hd (x - ζ₀) t

/-- Attainment of the bound $B$: there exists a space-time point `(x, t)` where
$\left|\frac{\partial^2}{\partial x^2} \ln v(x, t)\right| = B$ for any positive $C^2$
traveling-band solution `(uProf, vProf)` of the unlimited-substrate no-crowd system satisfying
the asymptotic boundary conditions at $+\infty$. -/
theorem exists_abs_deriv_deriv_log_travelingWave_eq {τ β μ k c vInf : ℝ} {uProf vProf : ℝ → ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ) (hu : ContDiff ℝ 2 uProf) (hv : ContDiff ℝ 2 vProf)
    (hu_pos : ∀ ζ, 0 < uProf ζ) (hv_pos : ∀ ζ, 0 < vProf ζ)
    (hsol : IsClassicalUnlimitedNoCrowd τ β μ k
      (travelingWave uProf c) (travelingWave vProf c))
    (hu_top : Tendsto uProf atTop (𝓝 0)) (hu'_top : Tendsto (deriv uProf) atTop (𝓝 0))
    (hv_top : Tendsto vProf atTop (𝓝 vInf)) :
    ∃ x t, |deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y t))) x| =
      logSubstrateHessianBound τ β μ c := by
  rcases exists_prop1_shift_of_isClassical hτ hμ hk hc hvInf hd hu hv hu_pos hv_pos hsol
      hu_top hu'_top hv_top with
    ⟨ζ₀, hshift⟩
  refine ⟨ζ₀, 0, ?_⟩
  rw [hshift ζ₀ 0, deriv_deriv_log_prop1V_eq hvInf (ζ₀ - ζ₀) 0, logSubstrateHessianBound_def]
  have harg : (2 * τ * c / μ) * (ζ₀ - ζ₀ - c * 0) = 0 := by ring
  rw [harg, Real.exp_zero]
  have hzpow : (1 + (1 : ℝ)) ^ (-2 : ℤ) = (1 / 4 : ℝ) := by norm_num
  rw [hzpow]
  have hd_sub : 0 < chemotaxisRatio β μ - 1 := sub_pos.mpr hd
  have hval : -(1 / (chemotaxisRatio β μ - 1)) * (4 * τ ^ 2 * c ^ 2 / μ ^ 2) * 1 * (1 / 4) =
      -(1 / (chemotaxisRatio β μ - 1) * (τ ^ 2 * c ^ 2 / μ ^ 2)) := by ring
  rw [hval, abs_neg, abs_of_nonneg (by positivity)]

/-- Exact supremum formula
$\sup_{(x, t) \in \mathbb{R}^2} \left|\frac{\partial^2}{\partial x^2} \ln v(x, t)\right| = B$
for any positive $C^2$ traveling-band solution `(uProf, vProf)` of the unlimited-substrate
no-crowd system satisfying the asymptotic boundary conditions at $+\infty$. -/
theorem sSup_abs_deriv_deriv_log_travelingWave_eq {τ β μ k c vInf : ℝ} {uProf vProf : ℝ → ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ) (hu : ContDiff ℝ 2 uProf) (hv : ContDiff ℝ 2 vProf)
    (hu_pos : ∀ ζ, 0 < uProf ζ) (hv_pos : ∀ ζ, 0 < vProf ζ)
    (hsol : IsClassicalUnlimitedNoCrowd τ β μ k
      (travelingWave uProf c) (travelingWave vProf c))
    (hu_top : Tendsto uProf atTop (𝓝 0)) (hu'_top : Tendsto (deriv uProf) atTop (𝓝 0))
    (hv_top : Tendsto vProf atTop (𝓝 vInf)) :
    sSup (Set.range fun p : ℝ × ℝ ↦
        |deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y p.2))) p.1|) =
      logSubstrateHessianBound τ β μ c := by
  have h_le := abs_deriv_deriv_log_travelingWave_le hτ hμ hk hc hvInf hd hu hv hu_pos hv_pos
    hsol hu_top hu'_top hv_top
  rcases exists_abs_deriv_deriv_log_travelingWave_eq hτ hμ hk hc hvInf hd hu hv hu_pos hv_pos
      hsol hu_top hu'_top hv_top with
    ⟨x₀, t₀, h_eq⟩
  have hne : (Set.range fun p : ℝ × ℝ ↦
      |deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y p.2))) p.1|).Nonempty :=
    ⟨_, (0, 0), rfl⟩
  have h_ub : ∀ z ∈ Set.range (fun p : ℝ × ℝ ↦
      |deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y p.2))) p.1|),
      z ≤ logSubstrateHessianBound τ β μ c := by
    rintro _ ⟨p, rfl⟩
    exact h_le p.1 p.2
  have h_bdd : BddAbove (Set.range fun p : ℝ × ℝ ↦
      |deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y p.2))) p.1|) :=
    ⟨logSubstrateHessianBound τ β μ c, h_ub⟩
  have h_mem : logSubstrateHessianBound τ β μ c ∈ Set.range (fun p : ℝ × ℝ ↦
      |deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y p.2))) p.1|) :=
    ⟨(x₀, t₀), h_eq⟩
  exact le_antisymm (csSup_le hne h_ub) (le_csSup h_bdd h_mem)

/-! ### 3. Exponentially Scaled PDE Operator Identities -/

/-- Exact action of the crowd-effect cell-density operator `Chemotaxis.chemotaxisCellOp` on the
exponentially scaled fields $(e^{\lambda_0 t} u, e^{\lambda_0 t} v)$ when `(u, v)` is a smooth
positive solution of the no-crowd cell equation `chemotaxisNoCrowdCellOp τ β μ u v x t = 0`. -/
theorem chemotaxisCellOp_exp_mul {τ β μ γ lam₀ : ℝ} {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : IsSmoothPositiveField u) (hv : IsSmoothPositiveField v)
    (hcell : chemotaxisNoCrowdCellOp τ β μ u v x t = 0) :
    chemotaxisCellOp τ β μ γ
        (fun y s ↦ Real.exp (lam₀ * s) * u y s)
        (fun y s ↦ Real.exp (lam₀ * s) * v y s) x t =
      (τ * lam₀ + crowdPerturbParam τ β γ * deriv (deriv (fun y ↦ Real.log (v y t))) x) *
        Real.exp (lam₀ * t) * u x t := by
  have hexp_t : HasDerivAt (fun s ↦ Real.exp (lam₀ * s)) (Real.exp (lam₀ * t) * lam₀) t := by
    have hlin : HasDerivAt (fun s ↦ lam₀ * s) lam₀ t := by
      simpa using (hasDerivAt_id t).const_mul lam₀
    exact hlin.exp
  have hu_t : HasDerivAt (fun s ↦ u x s) (deriv (fun s ↦ u x s) t) t :=
    (hu.differentiable_time x t).hasDerivAt
  have hdt : deriv (fun s ↦ Real.exp (lam₀ * s) * u x s) t =
      Real.exp (lam₀ * t) * lam₀ * u x t + Real.exp (lam₀ * t) * deriv (fun s ↦ u x s) t :=
    (hexp_t.mul hu_t).deriv
  have hdx_all : ∀ y, deriv (fun z ↦ Real.exp (lam₀ * t) * u z t) y =
      Real.exp (lam₀ * t) * deriv (fun z ↦ u z t) y := fun y ↦
    ((hu.differentiable_space t y).hasDerivAt.const_mul (Real.exp (lam₀ * t))).deriv
  have hdx : deriv (fun y ↦ Real.exp (lam₀ * t) * u y t) x =
      Real.exp (lam₀ * t) * deriv (fun y ↦ u y t) x :=
    hdx_all x
  have hdx_fun : (deriv fun y ↦ Real.exp (lam₀ * t) * u y t) =
      fun y ↦ Real.exp (lam₀ * t) * deriv (fun z ↦ u z t) y := by
    ext y
    exact hdx_all y
  have hdxx : deriv (deriv (fun y ↦ Real.exp (lam₀ * t) * u y t)) x =
      Real.exp (lam₀ * t) * deriv (deriv (fun y ↦ u y t)) x := by
    rw [hdx_fun]
    have hu'_x : HasDerivAt (deriv (fun z ↦ u z t)) (deriv (deriv (fun z ↦ u z t)) x) x :=
      ((hu.contDiff_space t).differentiable_deriv_two x).hasDerivAt
    exact (hu'_x.const_mul (Real.exp (lam₀ * t))).deriv
  have hlog_fun : (fun y ↦ Real.log (Real.exp (lam₀ * t) * v y t)) =
      fun y ↦ lam₀ * t + Real.log (v y t) := by
    ext y
    rw [Real.log_mul (Real.exp_pos _).ne' (hv.pos y t).ne', Real.log_exp]
  have hdlog_fun : (deriv fun y ↦ Real.log (Real.exp (lam₀ * t) * v y t)) =
      deriv (fun y ↦ Real.log (v y t)) := by
    ext y
    rw [hlog_fun]
    exact deriv_const_add (lam₀ * t)
  have hdlog : deriv (fun y ↦ Real.log (Real.exp (lam₀ * t) * v y t)) x =
      deriv (fun y ↦ Real.log (v y t)) x :=
    congrFun hdlog_fun x
  have hddlog : deriv (deriv (fun y ↦ Real.log (Real.exp (lam₀ * t) * v y t))) x =
      deriv (deriv (fun y ↦ Real.log (v y t))) x := by
    rw [hdlog_fun]
  have hdecomp := chemotaxisCellOp_eq_noCrowd_add_crowd (τ := τ) (β := β) (μ := μ) (γ := γ)
    hu hv x t
  rw [hcell, zero_add, chemotaxisCellOp_def] at hdecomp
  rw [chemotaxisCellOp_def, hdt, hdx, hdxx, hdlog, hddlog, crowdPerturbParam_def]
  calc
    τ * (Real.exp (lam₀ * t) * lam₀ * u x t + Real.exp (lam₀ * t) * deriv (fun s ↦ u x s) t) +
        β * deriv (fun y ↦ Real.log (v y t)) x * (Real.exp (lam₀ * t) * deriv (fun y ↦ u y t) x) -
        μ / 2 * (Real.exp (lam₀ * t) * deriv (deriv (fun y ↦ u y t)) x) +
        τ * γ * (Real.exp (lam₀ * t) * u x t) * deriv (deriv (fun y ↦ Real.log (v y t))) x
        = τ * lam₀ * Real.exp (lam₀ * t) * u x t + Real.exp (lam₀ * t) *
            (τ * deriv (fun s ↦ u x s) t +
              β * deriv (fun y ↦ Real.log (v y t)) x * deriv (fun y ↦ u y t) x -
              μ / 2 * deriv (deriv (fun y ↦ u y t)) x +
              τ * γ * u x t * deriv (deriv (fun y ↦ Real.log (v y t))) x) := by ring
    _ = τ * lam₀ * Real.exp (lam₀ * t) * u x t + Real.exp (lam₀ * t) *
          ((γ * τ - β) * u x t * deriv (deriv (fun y ↦ Real.log (v y t))) x) := by
          rw [hdecomp]
    _ = (τ * lam₀ + (γ * τ - β) * deriv (deriv (fun y ↦ Real.log (v y t))) x) *
          Real.exp (lam₀ * t) * u x t := by ring

/-- Exact action of the unlimited-substrate operator `Chemotaxis.unlimitedSubstrateOp` on the
exponentially scaled fields $(e^{\lambda_0 t} u, e^{\lambda_0 t} v)$ when `(u, v)` solves the
baseline substrate equation `unlimitedSubstrateOp k u v x t = 0` and `v` is smooth and
positive. -/
theorem unlimitedSubstrateOp_exp_mul {k lam₀ : ℝ} {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hv : IsSmoothPositiveField v) (hsub : unlimitedSubstrateOp k u v x t = 0) :
    unlimitedSubstrateOp k
        (fun y s ↦ Real.exp (lam₀ * s) * u y s)
        (fun y s ↦ Real.exp (lam₀ * s) * v y s) x t =
      lam₀ * Real.exp (lam₀ * t) * v x t := by
  have hexp_t : HasDerivAt (fun s ↦ Real.exp (lam₀ * s)) (Real.exp (lam₀ * t) * lam₀) t := by
    have hlin : HasDerivAt (fun s ↦ lam₀ * s) lam₀ t := by
      simpa using (hasDerivAt_id t).const_mul lam₀
    exact hlin.exp
  have hv_t : HasDerivAt (fun s ↦ v x s) (deriv (fun s ↦ v x s) t) t :=
    (hv.differentiable_time x t).hasDerivAt
  have hdt : deriv (fun s ↦ Real.exp (lam₀ * s) * v x s) t =
      Real.exp (lam₀ * t) * lam₀ * v x t + Real.exp (lam₀ * t) * deriv (fun s ↦ v x s) t :=
    (hexp_t.mul hv_t).deriv
  rw [unlimitedSubstrateOp_def] at hsub
  rw [unlimitedSubstrateOp_def, hdt]
  calc
    Real.exp (lam₀ * t) * lam₀ * v x t + Real.exp (lam₀ * t) * deriv (fun s ↦ v x s) t +
        k * (Real.exp (lam₀ * t) * u x t)
        = lam₀ * Real.exp (lam₀ * t) * v x t +
            Real.exp (lam₀ * t) * (deriv (fun s ↦ v x s) t + k * u x t) := by ring
    _ = lam₀ * Real.exp (lam₀ * t) * v x t := by rw [hsub, mul_zero, add_zero]

/-- Explicit expansion of `Chemotaxis.chemotaxisCellOp` on the exponentially scaled normalized
traveling-band profiles `(prop1U, prop1V)`. -/
theorem chemotaxisCellOp_exp_mul_prop1 {τ β μ γ k c vInf lam₀ : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ) (x t : ℝ) :
    chemotaxisCellOp τ β μ γ
        (fun y s ↦ Real.exp (lam₀ * s) * travelingWave (prop1U τ β μ k c vInf) c y s)
        (fun y s ↦ Real.exp (lam₀ * s) * travelingWave (prop1V τ β μ c vInf) c y s) x t =
      (τ * lam₀ - crowdPerturbParam τ β γ * (1 / (chemotaxisRatio β μ - 1)) *
          (4 * τ ^ 2 * c ^ 2 / μ ^ 2) * Real.exp ((2 * τ * c / μ) * (x - c * t)) *
          (1 + Real.exp ((2 * τ * c / μ) * (x - c * t))) ^ (-2 : ℤ)) *
        Real.exp (lam₀ * t) * travelingWave (prop1U τ β μ k c vInf) c x t := by
  have hcl := prop1_isClassical hτ hμ hk hc hvInf hd
  rw [isClassicalUnlimitedNoCrowd_def] at hcl
  rcases hcl with ⟨hu_field, hv_field, hcell, _⟩
  rw [chemotaxisCellOp_exp_mul hu_field hv_field (hcell x t)]
  have htw : (fun y ↦ Real.log (travelingWave (prop1V τ β μ c vInf) c y t)) =
      fun y ↦ Real.log (prop1V τ β μ c vInf (y - c * t)) :=
    rfl
  rw [htw, deriv_deriv_log_prop1V_eq hvInf x t]
  ring

/-! ### 4. Sub- and Super-Solution Inequalities and Exponential Envelopes -/

private lemma exp_envelope_of_le_zero_le {u : ℝ → ℝ → ℝ} (hu_nonneg : ∀ x t, 0 ≤ u x t)
    {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ ≤ 0) (hlam₂ : 0 ≤ lam₂) {x t : ℝ} (ht : 0 ≤ t) :
    Real.exp (lam₁ * t) * u x t ≤ u x t ∧ u x t ≤ Real.exp (lam₂ * t) * u x t := by
  have hexp₁ : Real.exp (lam₁ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hlam₁ ht)
  have hexp₂ : 1 ≤ Real.exp (lam₂ * t) := Real.one_le_exp (mul_nonneg hlam₂ ht)
  refine ⟨?_, ?_⟩
  · calc
      Real.exp (lam₁ * t) * u x t ≤ 1 * u x t := mul_le_mul_of_nonneg_right hexp₁ (hu_nonneg x t)
      _ = u x t := one_mul _
  · calc
      u x t = 1 * u x t := (one_mul _).symm
      _ ≤ Real.exp (lam₂ * t) * u x t := mul_le_mul_of_nonneg_right hexp₂ (hu_nonneg x t)

private lemma scaled_ineq_from_coeffs {τ β μ γ k lamMinus' lamPlus' : ℝ}
    {u v : ℝ → ℝ → ℝ}
    (hu : IsSmoothPositiveField u) (hv : IsSmoothPositiveField v)
    (hcell : ∀ x t, chemotaxisNoCrowdCellOp τ β μ u v x t = 0)
    (hsub : ∀ x t, unlimitedSubstrateOp k u v x t = 0)
    (h_plus : ∀ x t,
      0 ≤ τ * lamPlus' + crowdPerturbParam τ β γ * deriv (deriv (fun y ↦ Real.log (v y t))) x)
    (h_minus : ∀ x t,
      τ * lamMinus' + crowdPerturbParam τ β γ * deriv (deriv (fun y ↦ Real.log (v y t))) x ≤ 0)
    (hlam₁ : lamMinus' ≤ 0) (hlam₂ : 0 ≤ lamPlus') :
    (∀ x t, 0 ≤ chemotaxisCellOp τ β μ γ
      (fun y s ↦ Real.exp (lamPlus' * s) * u y s)
      (fun y s ↦ Real.exp (lamPlus' * s) * v y s) x t) ∧
    (∀ x t, chemotaxisCellOp τ β μ γ
      (fun y s ↦ Real.exp (lamMinus' * s) * u y s)
      (fun y s ↦ Real.exp (lamMinus' * s) * v y s) x t ≤ 0) ∧
    (∀ x t, 0 ≤ unlimitedSubstrateOp k
      (fun y s ↦ Real.exp (lamPlus' * s) * u y s)
      (fun y s ↦ Real.exp (lamPlus' * s) * v y s) x t) ∧
    (∀ x t, unlimitedSubstrateOp k
      (fun y s ↦ Real.exp (lamMinus' * s) * u y s)
      (fun y s ↦ Real.exp (lamMinus' * s) * v y s) x t ≤ 0) ∧
    (∀ x t, 0 ≤ t →
      Real.exp (lamMinus' * t) * u x t ≤ u x t ∧
      u x t ≤ Real.exp (lamPlus' * t) * u x t ∧
      Real.exp (lamMinus' * t) * v x t ≤ v x t ∧
      v x t ≤ Real.exp (lamPlus' * t) * v x t) := by
  refine ⟨fun x t ↦ ?_, fun x t ↦ ?_, fun x t ↦ ?_, fun x t ↦ ?_, fun x t ht ↦ ?_⟩
  · rw [chemotaxisCellOp_exp_mul hu hv (hcell x t)]
    exact mul_nonneg (mul_nonneg (h_plus x t) (Real.exp_pos _).le) (hu.pos x t).le
  · rw [chemotaxisCellOp_exp_mul hu hv (hcell x t)]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (h_minus x t) (Real.exp_pos _).le) (hu.pos x t).le
  · rw [unlimitedSubstrateOp_exp_mul hv (hsub x t)]
    exact mul_nonneg (mul_nonneg hlam₂ (Real.exp_pos _).le) (hv.pos x t).le
  · rw [unlimitedSubstrateOp_exp_mul hv (hsub x t)]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hlam₁ (Real.exp_pos _).le) (hv.pos x t).le
  · have hu_env := exp_envelope_of_le_zero_le (fun y s ↦ (hu.pos y s).le) hlam₁ hlam₂ (x := x) ht
    have hv_env := exp_envelope_of_le_zero_le (fun y s ↦ (hv.pos y s).le) hlam₁ hlam₂ (x := x) ht
    exact ⟨hu_env.1, hu_env.2, hv_env.1, hv_env.2⟩

/-- **Sub- and super-solution inequalities for positive crowd perturbation ($\alpha > 0$)**:
for any positive $C^2$ traveling-band solution `(uProf, vProf)` of the unlimited-substrate no-crowd
system satisfying the asymptotic boundary conditions at $+\infty$, the rates
`Chemotaxis.lambdaMinus` ($\lambda_- < 0$) and `Chemotaxis.lambdaPlus` ($\lambda_+ > 0$) yield
exponentially scaled fields $(u_\pm, v_\pm)$ satisfying the crowd-effect PDE sub- and
super-solution inequalities on all of $\mathbb{R} \times \mathbb{R}$, together with the pointwise
exponential envelope for $t \ge 0$. -/
theorem thm_mod2_alpha_pos {τ β μ γ k c vInf : ℝ} {uProf vProf : ℝ → ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ) (hα : 0 < crowdPerturbParam τ β γ)
    (hu : ContDiff ℝ 2 uProf) (hv : ContDiff ℝ 2 vProf)
    (hu_pos : ∀ ζ, 0 < uProf ζ) (hv_pos : ∀ ζ, 0 < vProf ζ)
    (hsol : IsClassicalUnlimitedNoCrowd τ β μ k
      (travelingWave uProf c) (travelingWave vProf c))
    (hu_top : Tendsto uProf atTop (𝓝 0)) (hu'_top : Tendsto (deriv uProf) atTop (𝓝 0))
    (hv_top : Tendsto vProf atTop (𝓝 vInf)) :
    sSup (Set.range fun p : ℝ × ℝ ↦
        |deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y p.2))) p.1|) =
      logSubstrateHessianBound τ β μ c ∧
    0 < logSubstrateHessianBound τ β μ c ∧
    lambdaMinus τ β μ γ c < 0 ∧
    0 < lambdaPlus τ β μ γ c ∧
    (∀ x t, 0 ≤ chemotaxisCellOp τ β μ γ
      (fun y s ↦ Real.exp (lambdaPlus τ β μ γ c * s) * travelingWave uProf c y s)
      (fun y s ↦ Real.exp (lambdaPlus τ β μ γ c * s) * travelingWave vProf c y s) x t) ∧
    (∀ x t, chemotaxisCellOp τ β μ γ
      (fun y s ↦ Real.exp (lambdaMinus τ β μ γ c * s) * travelingWave uProf c y s)
      (fun y s ↦ Real.exp (lambdaMinus τ β μ γ c * s) * travelingWave vProf c y s) x t ≤ 0) ∧
    (∀ x t, 0 ≤ unlimitedSubstrateOp k
      (fun y s ↦ Real.exp (lambdaPlus τ β μ γ c * s) * travelingWave uProf c y s)
      (fun y s ↦ Real.exp (lambdaPlus τ β μ γ c * s) * travelingWave vProf c y s) x t) ∧
    (∀ x t, unlimitedSubstrateOp k
      (fun y s ↦ Real.exp (lambdaMinus τ β μ γ c * s) * travelingWave uProf c y s)
      (fun y s ↦ Real.exp (lambdaMinus τ β μ γ c * s) * travelingWave vProf c y s) x t ≤ 0) ∧
    (∀ x t, 0 ≤ t →
      Real.exp (lambdaMinus τ β μ γ c * t) * travelingWave uProf c x t ≤
        travelingWave uProf c x t ∧
      travelingWave uProf c x t ≤
        Real.exp (lambdaPlus τ β μ γ c * t) * travelingWave uProf c x t ∧
      Real.exp (lambdaMinus τ β μ γ c * t) * travelingWave vProf c x t ≤
        travelingWave vProf c x t ∧
      travelingWave vProf c x t ≤
        Real.exp (lambdaPlus τ β μ γ c * t) * travelingWave vProf c x t) := by
  have hsSup := sSup_abs_deriv_deriv_log_travelingWave_eq hτ hμ hk hc hvInf hd hu hv
    hu_pos hv_pos hsol hu_top hu'_top hv_top
  have hB_pos := logSubstrateHessianBound_pos hτ.ne' hμ.ne' hc.ne' hd
  have h_le := abs_deriv_deriv_log_travelingWave_le hτ hμ hk hc hvInf hd hu hv
    hu_pos hv_pos hsol hu_top hu'_top hv_top
  have h_plus_pos : 0 < lambdaPlus τ β μ γ c := by
    rw [lambdaPlus_def]
    positivity
  have h_minus_neg : lambdaMinus τ β μ γ c < 0 := by
    rw [lambdaMinus_eq_neg_lambdaPlus]
    exact neg_lt_zero.mpr h_plus_pos
  have hcl := hsol
  rw [isClassicalUnlimitedNoCrowd_def] at hcl
  rcases hcl with ⟨hu_field, hv_field, hcell, hsub⟩
  have hineqs := scaled_ineq_from_coeffs (γ := γ) hu_field hv_field hcell hsub
    (lamMinus' := lambdaMinus τ β μ γ c) (lamPlus' := lambdaPlus τ β μ γ c)
    (fun x t ↦ ?_) (fun x t ↦ ?_) h_minus_neg.le h_plus_pos.le
  · exact ⟨hsSup, hB_pos, h_minus_neg, h_plus_pos, hineqs⟩
  · have hb := abs_le.mp (h_le x t)
    rw [lambdaPlus_def]
    have hmul : τ * (crowdPerturbParam τ β γ * logSubstrateHessianBound τ β μ c / τ) +
        crowdPerturbParam τ β γ *
          deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y t))) x =
        crowdPerturbParam τ β γ * (logSubstrateHessianBound τ β μ c +
          deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y t))) x) := by
      field_simp [hτ.ne']
    rw [hmul]
    exact mul_nonneg hα.le (by linarith [hb.1])
  · have hb := abs_le.mp (h_le x t)
    rw [lambdaMinus_def]
    have hmul : τ * (-(crowdPerturbParam τ β γ * logSubstrateHessianBound τ β μ c / τ)) +
        crowdPerturbParam τ β γ *
          deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y t))) x =
        crowdPerturbParam τ β γ * (deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y t))) x -
          logSubstrateHessianBound τ β μ c) := by
      field_simp [hτ.ne']
      ring
    rw [hmul]
    exact mul_nonpos_of_nonneg_of_nonpos hα.le (by linarith [hb.2])

/-- **Sub- and super-solution inequalities for arbitrary crowd perturbation
$\gamma \in \mathbb{R}$**: for any positive $C^2$ traveling-band solution `(uProf, vProf)` of the
unlimited-substrate no-crowd system satisfying the asymptotic boundary conditions at $+\infty$,
there exist rates `lamMinus' ≤ 0 ≤ lamPlus'` whose exponentially scaled fields satisfy the
crowd-effect PDE sub- and super-solution inequalities for all `(x, t) : ℝ × ℝ` and bracket
`(u, v)` for `0 ≤ t`. -/
theorem thm_mod2 {τ β μ k c vInf : ℝ} (γ : ℝ) {uProf vProf : ℝ → ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ)
    (hu : ContDiff ℝ 2 uProf) (hv : ContDiff ℝ 2 vProf)
    (hu_pos : ∀ ζ, 0 < uProf ζ) (hv_pos : ∀ ζ, 0 < vProf ζ)
    (hsol : IsClassicalUnlimitedNoCrowd τ β μ k
      (travelingWave uProf c) (travelingWave vProf c))
    (hu_top : Tendsto uProf atTop (𝓝 0)) (hu'_top : Tendsto (deriv uProf) atTop (𝓝 0))
    (hv_top : Tendsto vProf atTop (𝓝 vInf)) :
    sSup (Set.range fun p : ℝ × ℝ ↦
        |deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y p.2))) p.1|) =
      logSubstrateHessianBound τ β μ c ∧
    0 < logSubstrateHessianBound τ β μ c ∧
    ∃ lamMinus' lamPlus' : ℝ,
      lamMinus' ≤ 0 ∧ 0 ≤ lamPlus' ∧
      (∀ x t, 0 ≤ chemotaxisCellOp τ β μ γ
        (fun y s ↦ Real.exp (lamPlus' * s) * travelingWave uProf c y s)
        (fun y s ↦ Real.exp (lamPlus' * s) * travelingWave vProf c y s) x t) ∧
      (∀ x t, chemotaxisCellOp τ β μ γ
        (fun y s ↦ Real.exp (lamMinus' * s) * travelingWave uProf c y s)
        (fun y s ↦ Real.exp (lamMinus' * s) * travelingWave vProf c y s) x t ≤ 0) ∧
      (∀ x t, 0 ≤ unlimitedSubstrateOp k
        (fun y s ↦ Real.exp (lamPlus' * s) * travelingWave uProf c y s)
        (fun y s ↦ Real.exp (lamPlus' * s) * travelingWave vProf c y s) x t) ∧
      (∀ x t, unlimitedSubstrateOp k
        (fun y s ↦ Real.exp (lamMinus' * s) * travelingWave uProf c y s)
        (fun y s ↦ Real.exp (lamMinus' * s) * travelingWave vProf c y s) x t ≤ 0) ∧
      (∀ x t, 0 ≤ t →
        Real.exp (lamMinus' * t) * travelingWave uProf c x t ≤
          travelingWave uProf c x t ∧
        travelingWave uProf c x t ≤
          Real.exp (lamPlus' * t) * travelingWave uProf c x t ∧
        Real.exp (lamMinus' * t) * travelingWave vProf c x t ≤
          travelingWave vProf c x t ∧
        travelingWave vProf c x t ≤
          Real.exp (lamPlus' * t) * travelingWave vProf c x t) := by
  have hsSup := sSup_abs_deriv_deriv_log_travelingWave_eq hτ hμ hk hc hvInf hd hu hv
    hu_pos hv_pos hsol hu_top hu'_top hv_top
  have hB_pos := logSubstrateHessianBound_pos hτ.ne' hμ.ne' hc.ne' hd
  have h_le := abs_deriv_deriv_log_travelingWave_le hτ hμ hk hc hvInf hd hu hv
    hu_pos hv_pos hsol hu_top hu'_top hv_top
  have hcl := hsol
  rw [isClassicalUnlimitedNoCrowd_def] at hcl
  rcases hcl with ⟨hu_field, hv_field, hcell, hsub⟩
  set B := logSubstrateHessianBound τ β μ c
  set α := crowdPerturbParam τ β γ
  set lamMinus' := -(|α| * B / τ)
  set lamPlus' := |α| * B / τ
  have hlam₁ : lamMinus' ≤ 0 := neg_nonpos.mpr (by positivity)
  have hlam₂ : 0 ≤ lamPlus' := by positivity
  refine ⟨hsSup, hB_pos, lamMinus', lamPlus', hlam₁, hlam₂, ?_⟩
  refine scaled_ineq_from_coeffs (γ := γ) hu_field hv_field hcell hsub
    (lamMinus' := lamMinus') (lamPlus' := lamPlus') (fun x t ↦ ?_) (fun x t ↦ ?_) hlam₁ hlam₂
  · have hprod : |α * deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y t))) x| ≤
        |α| * B := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h_le x t) (abs_nonneg α)
    have hneg : -(α * deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y t))) x) ≤
        |α| * B :=
      (neg_le_abs _).trans hprod
    have hmul : τ * lamPlus' + α * deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y t))) x =
        |α| * B + α * deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y t))) x := by
      dsimp only [lamPlus']
      field_simp [hτ.ne']
    linarith
  · have hprod : |α * deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y t))) x| ≤
        |α| * B := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h_le x t) (abs_nonneg α)
    have hpos : α * deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y t))) x ≤ |α| * B :=
      (le_abs_self _).trans hprod
    have hmul : τ * lamMinus' + α * deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y t))) x =
        -(|α| * B) + α * deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y t))) x := by
      dsimp only [lamMinus']
      field_simp [hτ.ne']
    linarith

/-- **Negative crowd perturbation reversal**: when $\alpha = \gamma \tau - \beta < 0$, the roles
of `Chemotaxis.lambdaPlus` ($\lambda_+ < 0$) and `Chemotaxis.lambdaMinus` ($\lambda_- > 0$)
reverse, so $(u_+, v_+)$ becomes the sub-solution, $(u_-, v_-)$ becomes the super-solution on all
of $\mathbb{R} \times \mathbb{R}$, and $u_+ \le u \le u_-$, $v_+ \le v \le v_-$ for $0 \le t$. -/
theorem thm_mod2_remark_alpha_neg {τ β μ γ k c vInf : ℝ} {uProf vProf : ℝ → ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ) (hα : crowdPerturbParam τ β γ < 0)
    (hu : ContDiff ℝ 2 uProf) (hv : ContDiff ℝ 2 vProf)
    (hu_pos : ∀ ζ, 0 < uProf ζ) (hv_pos : ∀ ζ, 0 < vProf ζ)
    (hsol : IsClassicalUnlimitedNoCrowd τ β μ k
      (travelingWave uProf c) (travelingWave vProf c))
    (hu_top : Tendsto uProf atTop (𝓝 0)) (hu'_top : Tendsto (deriv uProf) atTop (𝓝 0))
    (hv_top : Tendsto vProf atTop (𝓝 vInf)) :
    lambdaPlus τ β μ γ c < 0 ∧
    0 < lambdaMinus τ β μ γ c ∧
    (∀ x t, chemotaxisCellOp τ β μ γ
      (fun y s ↦ Real.exp (lambdaPlus τ β μ γ c * s) * travelingWave uProf c y s)
      (fun y s ↦ Real.exp (lambdaPlus τ β μ γ c * s) * travelingWave vProf c y s) x t ≤ 0) ∧
    (∀ x t, 0 ≤ chemotaxisCellOp τ β μ γ
      (fun y s ↦ Real.exp (lambdaMinus τ β μ γ c * s) * travelingWave uProf c y s)
      (fun y s ↦ Real.exp (lambdaMinus τ β μ γ c * s) * travelingWave vProf c y s) x t) ∧
    (∀ x t, unlimitedSubstrateOp k
      (fun y s ↦ Real.exp (lambdaPlus τ β μ γ c * s) * travelingWave uProf c y s)
      (fun y s ↦ Real.exp (lambdaPlus τ β μ γ c * s) * travelingWave vProf c y s) x t ≤ 0) ∧
    (∀ x t, 0 ≤ unlimitedSubstrateOp k
      (fun y s ↦ Real.exp (lambdaMinus τ β μ γ c * s) * travelingWave uProf c y s)
      (fun y s ↦ Real.exp (lambdaMinus τ β μ γ c * s) * travelingWave vProf c y s) x t) ∧
    (∀ x t, 0 ≤ t →
      Real.exp (lambdaPlus τ β μ γ c * t) * travelingWave uProf c x t ≤
        travelingWave uProf c x t ∧
      travelingWave uProf c x t ≤
        Real.exp (lambdaMinus τ β μ γ c * t) * travelingWave uProf c x t ∧
      Real.exp (lambdaPlus τ β μ γ c * t) * travelingWave vProf c x t ≤
        travelingWave vProf c x t ∧
      travelingWave vProf c x t ≤
        Real.exp (lambdaMinus τ β μ γ c * t) * travelingWave vProf c x t) := by
  have hB_pos := logSubstrateHessianBound_pos hτ.ne' hμ.ne' hc.ne' hd
  have h_le := abs_deriv_deriv_log_travelingWave_le hτ hμ hk hc hvInf hd hu hv
    hu_pos hv_pos hsol hu_top hu'_top hv_top
  have h_plus_neg : lambdaPlus τ β μ γ c < 0 := by
    rw [lambdaPlus_def]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hα hB_pos) hτ
  have h_minus_pos : 0 < lambdaMinus τ β μ γ c := by
    rw [lambdaMinus_eq_neg_lambdaPlus]
    exact neg_pos.mpr h_plus_neg
  have hcl := hsol
  rw [isClassicalUnlimitedNoCrowd_def] at hcl
  rcases hcl with ⟨hu_field, hv_field, hcell, hsub⟩
  have hineqs := scaled_ineq_from_coeffs (γ := γ) hu_field hv_field hcell hsub
    (lamMinus' := lambdaPlus τ β μ γ c) (lamPlus' := lambdaMinus τ β μ γ c)
    (fun x t ↦ ?_) (fun x t ↦ ?_) h_plus_neg.le h_minus_pos.le
  · rcases hineqs with ⟨h_cell_minus, h_cell_plus, h_sub_minus, h_sub_plus, h_env⟩
    exact ⟨h_plus_neg, h_minus_pos, h_cell_plus, h_cell_minus, h_sub_plus, h_sub_minus, h_env⟩
  · have hb := abs_le.mp (h_le x t)
    rw [lambdaMinus_def]
    have hmul : τ * (-(crowdPerturbParam τ β γ * logSubstrateHessianBound τ β μ c / τ)) +
        crowdPerturbParam τ β γ *
          deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y t))) x =
        crowdPerturbParam τ β γ * (deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y t))) x -
          logSubstrateHessianBound τ β μ c) := by
      field_simp [hτ.ne']
      ring
    rw [hmul]
    exact mul_nonneg_of_nonpos_of_nonpos hα.le (by linarith [hb.2])
  · have hb := abs_le.mp (h_le x t)
    rw [lambdaPlus_def]
    have hmul : τ * (crowdPerturbParam τ β γ * logSubstrateHessianBound τ β μ c / τ) +
        crowdPerturbParam τ β γ *
          deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y t))) x =
        crowdPerturbParam τ β γ * (logSubstrateHessianBound τ β μ c +
          deriv (deriv (fun y ↦ Real.log (travelingWave vProf c y t))) x) := by
      field_simp [hτ.ne']
    rw [hmul]
    exact mul_nonpos_of_nonpos_of_nonneg hα.le (by linarith [hb.1])

private lemma prop1C1_pos_here {τ β μ k c vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ) :
    0 < prop1C1 τ β μ k c vInf := by
  rw [prop1C1_def]
  have hd_sub : 0 < chemotaxisRatio β μ - 1 := sub_pos.mpr hd
  have hvpow : 0 < vInf ^ (-(chemotaxisRatio β μ) + 1) := Real.rpow_pos_of_pos hvInf _
  positivity

/-- Concrete non-vacuous specialization of `Chemotaxis.thm_mod2_alpha_pos` to the normalized
traveling-band profiles `Chemotaxis.prop1U` and `Chemotaxis.prop1V`. -/
theorem thm_mod2_prop1 {τ β μ γ k c vInf : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hvInf : 0 < vInf)
    (hd : 1 < chemotaxisRatio β μ) (hα : 0 < crowdPerturbParam τ β γ) :
    sSup (Set.range fun p : ℝ × ℝ ↦
        |deriv (deriv (fun y ↦
          Real.log (travelingWave (prop1V τ β μ c vInf) c y p.2))) p.1|) =
      logSubstrateHessianBound τ β μ c ∧
    0 < logSubstrateHessianBound τ β μ c ∧
    lambdaMinus τ β μ γ c < 0 ∧
    0 < lambdaPlus τ β μ γ c ∧
    (∀ x t, 0 ≤ chemotaxisCellOp τ β μ γ
      (fun y s ↦ Real.exp (lambdaPlus τ β μ γ c * s) *
        travelingWave (prop1U τ β μ k c vInf) c y s)
      (fun y s ↦ Real.exp (lambdaPlus τ β μ γ c * s) *
        travelingWave (prop1V τ β μ c vInf) c y s) x t) ∧
    (∀ x t, chemotaxisCellOp τ β μ γ
      (fun y s ↦ Real.exp (lambdaMinus τ β μ γ c * s) *
        travelingWave (prop1U τ β μ k c vInf) c y s)
      (fun y s ↦ Real.exp (lambdaMinus τ β μ γ c * s) *
        travelingWave (prop1V τ β μ c vInf) c y s) x t ≤ 0) ∧
    (∀ x t, 0 ≤ unlimitedSubstrateOp k
      (fun y s ↦ Real.exp (lambdaPlus τ β μ γ c * s) *
        travelingWave (prop1U τ β μ k c vInf) c y s)
      (fun y s ↦ Real.exp (lambdaPlus τ β μ γ c * s) *
        travelingWave (prop1V τ β μ c vInf) c y s) x t) ∧
    (∀ x t, unlimitedSubstrateOp k
      (fun y s ↦ Real.exp (lambdaMinus τ β μ γ c * s) *
        travelingWave (prop1U τ β μ k c vInf) c y s)
      (fun y s ↦ Real.exp (lambdaMinus τ β μ γ c * s) *
        travelingWave (prop1V τ β μ c vInf) c y s) x t ≤ 0) ∧
    (∀ x t, 0 ≤ t →
      Real.exp (lambdaMinus τ β μ γ c * t) *
        travelingWave (prop1U τ β μ k c vInf) c x t ≤
          travelingWave (prop1U τ β μ k c vInf) c x t ∧
      travelingWave (prop1U τ β μ k c vInf) c x t ≤
        Real.exp (lambdaPlus τ β μ γ c * t) *
          travelingWave (prop1U τ β μ k c vInf) c x t ∧
      Real.exp (lambdaMinus τ β μ γ c * t) *
        travelingWave (prop1V τ β μ c vInf) c x t ≤
          travelingWave (prop1V τ β μ c vInf) c x t ∧
      travelingWave (prop1V τ β μ c vInf) c x t ≤
        Real.exp (lambdaPlus τ β μ γ c * t) *
          travelingWave (prop1V τ β μ c vInf) c x t) := by
  have hu_cd : ContDiff ℝ 2 (prop1U τ β μ k c vInf) :=
    (contDiff_prop1U τ β μ k c vInf).of_le (by norm_num)
  have hv_cd : ContDiff ℝ 2 (prop1V τ β μ c vInf) :=
    (contDiff_prop1V τ β μ c vInf).of_le (by norm_num)
  have hu_eq : prop1U τ β μ k c vInf =
      unlimitedNoCrowdU τ β μ k c (prop1C1 τ β μ k c vInf) vInf := by
    ext ζ
    exact prop1U_eq_unlimitedNoCrowdU hτ hμ hk hc hvInf hd ζ
  have hu_top : Tendsto (prop1U τ β μ k c vInf) atTop (𝓝 0) := by
    rw [hu_eq]
    exact unlimitedNoCrowd_tendsto_u_atTop hτ hμ hc hvInf hd
  have hu'_top : Tendsto (deriv (prop1U τ β μ k c vInf)) atTop (𝓝 0) := by
    rw [hu_eq]
    exact unlimitedNoCrowd_tendsto_deriv_u_atTop hτ hμ hk hc
      (prop1C1_pos_here hτ hμ hk hc hvInf hd) hvInf hd
  exact thm_mod2_alpha_pos hτ hμ hk hc hvInf hd hα hu_cd hv_cd
    (prop1U_pos hτ hμ hk hc hvInf hd) (prop1V_pos hvInf)
    (prop1_isClassical hτ hμ hk hc hvInf hd) hu_top hu'_top
    (prop1V_tendsto_atTop hτ hμ hc)

end Papers.arxiv_2201_12980.Chemotaxis

end
