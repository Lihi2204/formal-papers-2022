module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Qi, "An efficient numerical algorithm
   for the moment neural activation", arXiv:2212.01480 (v1), https://arxiv.org/abs/2212.01480.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01480.DawsonFunctions

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Moment Neural Activation and Exact Partial Derivatives

Definitions, positivity and monotonicity properties, closed-form linear response representation,
and exact first-order partial derivatives of the moment neural activation for leaky
integrate-and-fire (LIF) neurons driven by Gaussian white-noise synaptic currents.

## Main declarations

- `Papers.«arxiv-2212.01480».LIFNeuron`, `Papers.«arxiv-2212.01480».LIFNeuron.Admissible`,
  `Papers.«arxiv-2212.01480».paperLIFNeuron`: LIF neuron parameter structure, admissibility
  predicate, and default biological parameter values.
- `Papers.«arxiv-2212.01480».upperBound`, `Papers.«arxiv-2212.01480».lowerBound`,
  `Papers.«arxiv-2212.01480».meanISI`, `Papers.«arxiv-2212.01480».varISI`,
  `Papers.«arxiv-2212.01480».meanISI_eq_integral`,
  `Papers.«arxiv-2212.01480».varISI_eq_integral`: integration limits and inter-spike interval
  (ISI) mean and variance in integral and primitive forms.
- `Papers.«arxiv-2212.01480».firingRate`, `Papers.«arxiv-2212.01480».firingVar`,
  `Papers.«arxiv-2212.01480».firingStd`, `Papers.«arxiv-2212.01480».momentActivation`,
  `Papers.«arxiv-2212.01480».linearResponse`, `Papers.«arxiv-2212.01480».outputCorrelation`,
  `Papers.«arxiv-2212.01480».outputCovariance`: moment neural activation map, linear response
  coefficient, and pairwise output correlation and covariance.
- `Papers.«arxiv-2212.01480».lowerBound_lt_upperBound`, `Papers.«arxiv-2212.01480».meanISI_pos`,
  `Papers.«arxiv-2212.01480».varISI_pos`, `Papers.«arxiv-2212.01480».firingRate_pos`,
  `Papers.«arxiv-2212.01480».firingVar_pos`, `Papers.«arxiv-2212.01480».firingStd_pos`,
  `Papers.«arxiv-2212.01480».linearResponse_eq_closedForm`,
  `Papers.«arxiv-2212.01480».linearResponse_pos`: positivity and closed-form linear response.
- `Papers.«arxiv-2212.01480».hasDerivAt_firingRate_mean`,
  `Papers.«arxiv-2212.01480».hasDerivAt_firingRate_std`,
  `Papers.«arxiv-2212.01480».hasDerivAt_firingStd_mean`,
  `Papers.«arxiv-2212.01480».hasDerivAt_firingStd_std`,
  `Papers.«arxiv-2212.01480».hasDerivAt_linearResponse_mean`,
  `Papers.«arxiv-2212.01480».hasDerivAt_linearResponse_std`: exact partial derivatives of
  $\mu$, $\sigma$, and $\chi$ with respect to $\bar{\mu}$ and $\bar{\sigma}$.

## Source correspondence

- `algorithms/moment_activation.tex` (`arXiv:2212.01480v1`):
  - `\label{eq:LIF}`: `LIFNeuron`, `LIFNeuron.Admissible`, `paperLIFNeuron`.
  - `\label{eq:mu}`, `\label{eq:sigma}`: `firingRate`, `firingVar`, `firingStd`,
    `momentActivation`.
  - `\label{eq:mean_isi}`, `\label{eq:var_isi}`: `upperBound`, `lowerBound`, `meanISI`,
    `meanISI_eq_integral`, `varISI`, `varISI_eq_integral`.
  - `\label{eq:linear_res}`: `linearResponse`, `outputCorrelation`, `outputCovariance`.
- `algorithms/derivatives.tex` (`arXiv:2212.01480v1`):
  - Appendix Eqs. (1)–(6): `hasDerivAt_firingRate_mean`, `hasDerivAt_firingRate_std`,
    `hasDerivAt_firingStd_mean`, `hasDerivAt_firingStd_std`,
    `hasDerivAt_linearResponse_mean`, `hasDerivAt_linearResponse_std`, and `deriv_*` corollaries.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_01480

/-! ### LIF neuron parameters -/

/-- Parameters of a leaky integrate-and-fire (LIF) neuron: leak conductance `L`, firing threshold
`Vth`, reset potential `Vres`, and refractory period `Tref`. -/
@[ext]
structure LIFNeuron where
  /-- Leak conductance $L$ (in $\mathrm{ms}^{-1}$). -/
  L : ℝ
  /-- Firing threshold potential $V_{\mathrm{th}}$ (in $\mathrm{mV}$). -/
  Vth : ℝ
  /-- Reset potential $V_{\mathrm{res}}$ (in $\mathrm{mV}$). -/
  Vres : ℝ
  /-- Absolute refractory period $T_{\mathrm{ref}}$ (in $\mathrm{ms}$). -/
  Tref : ℝ

/-- Admissibility predicate for LIF neuron parameters: positive conductance, reset strictly below
threshold, and nonnegative refractory period. -/
@[expose] def LIFNeuron.Admissible (p : LIFNeuron) : Prop :=
  0 < p.L ∧ p.Vres < p.Vth ∧ 0 ≤ p.Tref

/-- Unfolding lemma for `LIFNeuron.Admissible`. -/
theorem LIFNeuron.Admissible_def (p : LIFNeuron) :
    p.Admissible = (0 < p.L ∧ p.Vres < p.Vth ∧ 0 ≤ p.Tref) := rfl

/-- Default biological LIF neuron parameters (`L = 0.05`, `Vth = 20`, `Vres = 0`, `Tref = 5`). -/
@[expose] def paperLIFNeuron : LIFNeuron := ⟨0.05, 20, 0, 5⟩

/-- Unfolding lemma for `paperLIFNeuron`. -/
theorem paperLIFNeuron_def : paperLIFNeuron = ⟨0.05, 20, 0, 5⟩ := rfl

/-- The default biological parameter set `paperLIFNeuron` is admissible. -/
theorem paperLIFNeuron_admissible : paperLIFNeuron.Admissible := by
  rw [LIFNeuron.Admissible_def, paperLIFNeuron_def]
  norm_num

/-! ### Integration bounds, ISI moments, and moment activation definitions -/

/-- Upper integration bound $I_{\mathrm{ub}}(\bar{\mu}, \bar{\sigma}) =
\frac{V_{\mathrm{th}} L - \bar{\mu}}{\sqrt{L}\bar{\sigma}}$. -/
@[expose] def upperBound (p : LIFNeuron) (m s : ℝ) : ℝ :=
  (p.Vth * p.L - m) / (Real.sqrt p.L * s)

/-- Unfolding lemma for `upperBound`. -/
theorem upperBound_def (p : LIFNeuron) (m s : ℝ) :
    upperBound p m s = (p.Vth * p.L - m) / (Real.sqrt p.L * s) := rfl

/-- Lower integration bound $I_{\mathrm{lb}}(\bar{\mu}, \bar{\sigma}) =
\frac{V_{\mathrm{res}} L - \bar{\mu}}{\sqrt{L}\bar{\sigma}}$. -/
@[expose] def lowerBound (p : LIFNeuron) (m s : ℝ) : ℝ :=
  (p.Vres * p.L - m) / (Real.sqrt p.L * s)

/-- Unfolding lemma for `lowerBound`. -/
theorem lowerBound_def (p : LIFNeuron) (m s : ℝ) :
    lowerBound p m s = (p.Vres * p.L - m) / (Real.sqrt p.L * s) := rfl

/-- Mean inter-spike interval $\mathbb{E}[T] = \frac{2}{L}[G(I_{\mathrm{ub}}) -
G(I_{\mathrm{lb}})]$. -/
@[expose] def meanISI (p : LIFNeuron) (m s : ℝ) : ℝ :=
  (2 / p.L) * (dawsonIntG (upperBound p m s) - dawsonIntG (lowerBound p m s))

/-- Unfolding lemma for `meanISI`. -/
theorem meanISI_def (p : LIFNeuron) (m s : ℝ) :
    meanISI p m s =
      (2 / p.L) * (dawsonIntG (upperBound p m s) - dawsonIntG (lowerBound p m s)) := rfl

/-- Integral representation of the mean inter-spike interval
$\mathbb{E}[T] = \frac{2}{L} \int_{I_{\mathrm{lb}}}^{I_{\mathrm{ub}}} g(u)\,du$
(`moment_activation.tex` Eq. `eq:mean_isi`). -/
theorem meanISI_eq_integral (p : LIFNeuron) (m s : ℝ) :
    meanISI p m s = (2 / p.L) * ∫ u in lowerBound p m s..upperBound p m s, dawsonG u := by
  rw [meanISI_def, dawsonIntG_sub_eq_integral]

/-- Variance of the inter-spike interval $\mathrm{Var}[T] = \frac{8}{L^2}[H(I_{\mathrm{ub}}) -
H(I_{\mathrm{lb}})]$. -/
@[expose] def varISI (p : LIFNeuron) (m s : ℝ) : ℝ :=
  (8 / p.L ^ 2) * (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))

/-- Unfolding lemma for `varISI`. -/
theorem varISI_def (p : LIFNeuron) (m s : ℝ) :
    varISI p m s =
      (8 / p.L ^ 2) * (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)) := rfl

/-- Integral representation of the inter-spike interval variance
$\mathrm{Var}[T] = \frac{8}{L^2} \int_{I_{\mathrm{lb}}}^{I_{\mathrm{ub}}} h(u)\,du$
(`moment_activation.tex` Eq. `eq:var_isi`). -/
theorem varISI_eq_integral (p : LIFNeuron) (m s : ℝ) :
    varISI p m s = (8 / p.L ^ 2) * ∫ u in lowerBound p m s..upperBound p m s, dawsonH u := by
  rw [varISI_def, dawsonIntH_sub_eq_integral]

/-- Mean output firing rate $\mu = \frac{1}{T_{\mathrm{ref}} + \mathbb{E}[T]}$. -/
@[expose] def firingRate (p : LIFNeuron) (m s : ℝ) : ℝ :=
  1 / (p.Tref + meanISI p m s)

/-- Unfolding lemma for `firingRate`. -/
theorem firingRate_def (p : LIFNeuron) (m s : ℝ) :
    firingRate p m s = 1 / (p.Tref + meanISI p m s) := rfl

/-- Output firing variability (variance) $\sigma^2 = \mu^3 \mathrm{Var}[T]$. -/
@[expose] def firingVar (p : LIFNeuron) (m s : ℝ) : ℝ :=
  (firingRate p m s) ^ 3 * varISI p m s

/-- Unfolding lemma for `firingVar`. -/
theorem firingVar_def (p : LIFNeuron) (m s : ℝ) :
    firingVar p m s = (firingRate p m s) ^ 3 * varISI p m s := rfl

/-- Output firing standard deviation $\sigma = \sqrt{\sigma^2}$. -/
@[expose] def firingStd (p : LIFNeuron) (m s : ℝ) : ℝ :=
  Real.sqrt (firingVar p m s)

/-- Unfolding lemma for `firingStd`. -/
theorem firingStd_def (p : LIFNeuron) (m s : ℝ) :
    firingStd p m s = Real.sqrt (firingVar p m s) := rfl

/-- Single-neuron moment activation map $\phi(\bar{\mu}, \bar{\sigma}) = (\mu, \sigma^2)$. -/
@[expose] def momentActivation (p : LIFNeuron) (m s : ℝ) : ℝ × ℝ :=
  (firingRate p m s, firingVar p m s)

/-- Unfolding lemma for `momentActivation`. -/
theorem momentActivation_def (p : LIFNeuron) (m s : ℝ) :
    momentActivation p m s = (firingRate p m s, firingVar p m s) := rfl

/-- Linear response coefficient $\chi(\bar{\mu}, \bar{\sigma}) =
\frac{\bar{\sigma}}{\sigma} \frac{\partial \mu}{\partial \bar{\mu}}$. -/
@[expose] def linearResponse (p : LIFNeuron) (m s : ℝ) : ℝ :=
  (s / firingStd p m s) * deriv (fun x ↦ firingRate p x s) m

/-- Unfolding lemma for `linearResponse`. -/
theorem linearResponse_def (p : LIFNeuron) (m s : ℝ) :
    linearResponse p m s = (s / firingStd p m s) * deriv (fun x ↦ firingRate p x s) m := rfl

/-- Pairwise output correlation $\rho_{ij} = \chi(\bar{\mu}_i, \bar{\sigma}_i)
\chi(\bar{\mu}_j, \bar{\sigma}_j) \bar{\rho}_{ij}$. -/
@[expose] def outputCorrelation (pi pj : LIFNeuron) (mi si mj sj rhoBar : ℝ) : ℝ :=
  linearResponse pi mi si * linearResponse pj mj sj * rhoBar

/-- Unfolding lemma for `outputCorrelation`. -/
theorem outputCorrelation_def (pi pj : LIFNeuron) (mi si mj sj rhoBar : ℝ) :
    outputCorrelation pi pj mi si mj sj rhoBar =
      linearResponse pi mi si * linearResponse pj mj sj * rhoBar := rfl

/-- Pairwise output covariance $C_{ij} = \rho_{ij} \sigma_i \sigma_j$. -/
@[expose] def outputCovariance (pi pj : LIFNeuron) (mi si mj sj rhoBar : ℝ) : ℝ :=
  outputCorrelation pi pj mi si mj sj rhoBar * firingStd pi mi si * firingStd pj mj sj

/-- Unfolding lemma for `outputCovariance`. -/
theorem outputCovariance_def (pi pj : LIFNeuron) (mi si mj sj rhoBar : ℝ) :
    outputCovariance pi pj mi si mj sj rhoBar =
      outputCorrelation pi pj mi si mj sj rhoBar * firingStd pi mi si * firingStd pj mj sj := rfl

/-! ### Positivity and monotonicity properties -/

/-- For valid LIF parameters and `0 < s`, the lower integration bound is strictly less than the
upper integration bound. -/
theorem lowerBound_lt_upperBound {p : LIFNeuron} (hp : p.Admissible) (m : ℝ) {s : ℝ} (hs : 0 < s) :
    lowerBound p m s < upperBound p m s := by
  rcases hp with ⟨hL, hV, _⟩
  rw [lowerBound_def, upperBound_def]
  have hsqrt : 0 < Real.sqrt p.L := Real.sqrt_pos.mpr hL
  apply div_lt_div_of_pos_right _ (mul_pos hsqrt hs)
  nlinarith

/-- For valid LIF parameters and `0 < s`, the mean inter-spike interval `meanISI` is strictly
positive. -/
theorem meanISI_pos {p : LIFNeuron} (hp : p.Admissible) (m : ℝ) {s : ℝ} (hs : 0 < s) :
    0 < meanISI p m s := by
  rw [meanISI_def]
  exact mul_pos (div_pos two_pos hp.1)
    (sub_pos.mpr (strictMono_dawsonIntG (lowerBound_lt_upperBound hp m hs)))

/-- For valid LIF parameters and `0 < s`, the inter-spike interval variance `varISI` is strictly
positive. -/
theorem varISI_pos {p : LIFNeuron} (hp : p.Admissible) (m : ℝ) {s : ℝ} (hs : 0 < s) :
    0 < varISI p m s := by
  rw [varISI_def]
  exact mul_pos (div_pos (by norm_num) (pow_pos hp.1 2))
    (sub_pos.mpr (strictMono_dawsonIntH (lowerBound_lt_upperBound hp m hs)))

/-- For valid LIF parameters and `0 < s`, the mean firing rate `firingRate` is strictly
positive. -/
theorem firingRate_pos {p : LIFNeuron} (hp : p.Admissible) (m : ℝ) {s : ℝ} (hs : 0 < s) :
    0 < firingRate p m s := by
  rw [firingRate_def]
  exact one_div_pos.mpr (add_pos_of_nonneg_of_pos hp.2.2 (meanISI_pos hp m hs))

/-- For valid LIF parameters and `0 < s`, the firing variance `firingVar` is strictly positive. -/
theorem firingVar_pos {p : LIFNeuron} (hp : p.Admissible) (m : ℝ) {s : ℝ} (hs : 0 < s) :
    0 < firingVar p m s := by
  rw [firingVar_def]
  exact mul_pos (pow_pos (firingRate_pos hp m hs) 3) (varISI_pos hp m hs)

/-- For valid LIF parameters and `0 < s`, the firing standard deviation `firingStd` is strictly
positive. -/
theorem firingStd_pos {p : LIFNeuron} (hp : p.Admissible) (m : ℝ) {s : ℝ} (hs : 0 < s) :
    0 < firingStd p m s := by
  rw [firingStd_def]
  exact Real.sqrt_pos.mpr (firingVar_pos hp m hs)

/-- For valid LIF parameters and `0 < s`, `(firingStd p m s) ^ 2 = firingVar p m s`. -/
theorem firingStd_sq {p : LIFNeuron} (hp : p.Admissible) (m : ℝ) {s : ℝ} (hs : 0 < s) :
    (firingStd p m s) ^ 2 = firingVar p m s := by
  rw [firingStd_def]
  exact Real.sq_sqrt (firingVar_pos hp m hs).le

/-! ### Partial derivatives of integration bounds and ISI moments -/

private theorem hasDerivAt_upperBound_mean (p : LIFNeuron) (m s : ℝ) :
    HasDerivAt (fun x ↦ upperBound p x s) (-(1 / (Real.sqrt p.L * s))) m := by
  have hnum : HasDerivAt (fun x ↦ p.Vth * p.L - x) (-1) m := by
    simpa using (hasDerivAt_id m).const_sub (p.Vth * p.L)
  refine (hnum.div_const (Real.sqrt p.L * s)).congr_deriv ?_
  ring

private theorem hasDerivAt_lowerBound_mean (p : LIFNeuron) (m s : ℝ) :
    HasDerivAt (fun x ↦ lowerBound p x s) (-(1 / (Real.sqrt p.L * s))) m := by
  have hnum : HasDerivAt (fun x ↦ p.Vres * p.L - x) (-1) m := by
    simpa using (hasDerivAt_id m).const_sub (p.Vres * p.L)
  refine (hnum.div_const (Real.sqrt p.L * s)).congr_deriv ?_
  ring

private theorem hasDerivAt_upperBound_std {p : LIFNeuron} (hp : p.Admissible) (m : ℝ)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y ↦ upperBound p m y) (-(upperBound p m s / s)) s := by
  have hsqrt : Real.sqrt p.L ≠ 0 := (Real.sqrt_pos.mpr hp.1).ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hden : HasDerivAt (fun y ↦ Real.sqrt p.L * y) (Real.sqrt p.L) s := by
    simpa using (hasDerivAt_id s).const_mul (Real.sqrt p.L)
  have hinv := (hden.inv (mul_ne_zero hsqrt hs0)).const_mul (p.Vth * p.L - m)
  refine (hinv.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp [upperBound_def, div_eq_mul_inv])).congr_deriv ?_
  rw [upperBound_def]
  field_simp [hsqrt, hs0]

private theorem hasDerivAt_lowerBound_std {p : LIFNeuron} (hp : p.Admissible) (m : ℝ)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y ↦ lowerBound p m y) (-(lowerBound p m s / s)) s := by
  have hsqrt : Real.sqrt p.L ≠ 0 := (Real.sqrt_pos.mpr hp.1).ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hden : HasDerivAt (fun y ↦ Real.sqrt p.L * y) (Real.sqrt p.L) s := by
    simpa using (hasDerivAt_id s).const_mul (Real.sqrt p.L)
  have hinv := (hden.inv (mul_ne_zero hsqrt hs0)).const_mul (p.Vres * p.L - m)
  refine (hinv.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp [lowerBound_def, div_eq_mul_inv])).congr_deriv ?_
  rw [lowerBound_def]
  field_simp [hsqrt, hs0]

private theorem hasDerivAt_meanISI_mean (p : LIFNeuron) (m s : ℝ) :
    HasDerivAt (fun x ↦ meanISI p x s)
      (-(2 / (p.L * Real.sqrt p.L * s)) *
        (dawsonG (upperBound p m s) - dawsonG (lowerBound p m s))) m := by
  have hu := (hasDerivAt_dawsonIntG (upperBound p m s)).comp m
    (hasDerivAt_upperBound_mean p m s)
  have hl := (hasDerivAt_dawsonIntG (lowerBound p m s)).comp m
    (hasDerivAt_lowerBound_mean p m s)
  refine ((hu.sub hl).const_mul (2 / p.L)).congr_deriv ?_
  ring

private theorem hasDerivAt_meanISI_std {p : LIFNeuron} (hp : p.Admissible) (m : ℝ)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y ↦ meanISI p m y)
      (-(2 / (p.L * s)) *
        (dawsonG (upperBound p m s) * upperBound p m s -
          dawsonG (lowerBound p m s) * lowerBound p m s)) s := by
  have hu := (hasDerivAt_dawsonIntG (upperBound p m s)).comp s
    (hasDerivAt_upperBound_std hp m hs)
  have hl := (hasDerivAt_dawsonIntG (lowerBound p m s)).comp s
    (hasDerivAt_lowerBound_std hp m hs)
  refine ((hu.sub hl).const_mul (2 / p.L)).congr_deriv ?_
  ring

private theorem hasDerivAt_varISI_mean (p : LIFNeuron) (m s : ℝ) :
    HasDerivAt (fun x ↦ varISI p x s)
      (-(8 / (p.L ^ 2 * Real.sqrt p.L * s)) *
        (dawsonH (upperBound p m s) - dawsonH (lowerBound p m s))) m := by
  have hu := (hasDerivAt_dawsonIntH (upperBound p m s)).comp m
    (hasDerivAt_upperBound_mean p m s)
  have hl := (hasDerivAt_dawsonIntH (lowerBound p m s)).comp m
    (hasDerivAt_lowerBound_mean p m s)
  refine ((hu.sub hl).const_mul (8 / p.L ^ 2)).congr_deriv ?_
  ring

private theorem hasDerivAt_varISI_std {p : LIFNeuron} (hp : p.Admissible) (m : ℝ)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y ↦ varISI p m y)
      (-(8 / (p.L ^ 2 * s)) *
        (dawsonH (upperBound p m s) * upperBound p m s -
          dawsonH (lowerBound p m s) * lowerBound p m s)) s := by
  have hu := (hasDerivAt_dawsonIntH (upperBound p m s)).comp s
    (hasDerivAt_upperBound_std hp m hs)
  have hl := (hasDerivAt_dawsonIntH (lowerBound p m s)).comp s
    (hasDerivAt_lowerBound_std hp m hs)
  refine ((hu.sub hl).const_mul (8 / p.L ^ 2)).congr_deriv ?_
  ring

/-! ### Partial derivatives of mean firing rate (`derivatives.tex` Eqs. (1)–(2)) -/

/-- Exact partial derivative of the mean firing rate with respect to the mean input current
(`derivatives.tex` Eq. (1)). -/
theorem hasDerivAt_firingRate_mean {p : LIFNeuron} (hp : p.Admissible) (m : ℝ)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun x ↦ firingRate p x s)
      ((2 / (p.L * Real.sqrt p.L)) * ((firingRate p m s) ^ 2 / s) *
        (dawsonG (upperBound p m s) - dawsonG (lowerBound p m s))) m := by
  have hden_pos : 0 < p.Tref + meanISI p m s :=
    add_pos_of_nonneg_of_pos hp.2.2 (meanISI_pos hp m hs)
  have hden := (hasDerivAt_meanISI_mean p m s).const_add p.Tref
  have hinv := hden.inv hden_pos.ne'
  refine (hinv.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [firingRate_def, one_div])).congr_deriv ?_
  have hL0 : p.L ≠ 0 := hp.1.ne'
  have hsqrt0 : Real.sqrt p.L ≠ 0 := (Real.sqrt_pos.mpr hp.1).ne'
  have hs0 : s ≠ 0 := hs.ne'
  rw [firingRate_def]
  field_simp [hden_pos.ne', hL0, hsqrt0, hs0]

/-- `deriv` corollary for `hasDerivAt_firingRate_mean`. -/
theorem deriv_firingRate_mean {p : LIFNeuron} (hp : p.Admissible) (m : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (fun x ↦ firingRate p x s) m =
      (2 / (p.L * Real.sqrt p.L)) * ((firingRate p m s) ^ 2 / s) *
        (dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)) :=
  (hasDerivAt_firingRate_mean hp m hs).deriv

/-- Exact partial derivative of the mean firing rate with respect to the input standard deviation
(`derivatives.tex` Eq. (2)). -/
theorem hasDerivAt_firingRate_std {p : LIFNeuron} (hp : p.Admissible) (m : ℝ)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y ↦ firingRate p m y)
      ((2 / p.L) * ((firingRate p m s) ^ 2 / s) *
        (dawsonG (upperBound p m s) * upperBound p m s -
          dawsonG (lowerBound p m s) * lowerBound p m s)) s := by
  have hden_pos : 0 < p.Tref + meanISI p m s :=
    add_pos_of_nonneg_of_pos hp.2.2 (meanISI_pos hp m hs)
  have hden := (hasDerivAt_meanISI_std hp m hs).const_add p.Tref
  have hinv := hden.inv hden_pos.ne'
  refine (hinv.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp [firingRate_def, one_div])).congr_deriv ?_
  have hL0 : p.L ≠ 0 := hp.1.ne'
  have hs0 : s ≠ 0 := hs.ne'
  rw [firingRate_def]
  field_simp [hden_pos.ne', hL0, hs0]

/-- `deriv` corollary for `hasDerivAt_firingRate_std`. -/
theorem deriv_firingRate_std {p : LIFNeuron} (hp : p.Admissible) (m : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (fun y ↦ firingRate p m y) s =
      (2 / p.L) * ((firingRate p m s) ^ 2 / s) *
        (dawsonG (upperBound p m s) * upperBound p m s -
          dawsonG (lowerBound p m s) * lowerBound p m s) :=
  (hasDerivAt_firingRate_std hp m hs).deriv

/-- Closed-form expression for the linear response coefficient `linearResponse` for valid LIF
parameters and `0 < s`. -/
theorem linearResponse_eq_closedForm {p : LIFNeuron} (hp : p.Admissible) (m : ℝ)
    {s : ℝ} (hs : 0 < s) :
    linearResponse p m s =
      (s / firingStd p m s) *
        ((2 / (p.L * Real.sqrt p.L)) * ((firingRate p m s) ^ 2 / s) *
          (dawsonG (upperBound p m s) - dawsonG (lowerBound p m s))) := by
  rw [linearResponse_def, deriv_firingRate_mean hp m hs]

/-- For valid LIF parameters and `0 < s`, the linear response coefficient `linearResponse` is
strictly positive. -/
theorem linearResponse_pos {p : LIFNeuron} (hp : p.Admissible) (m : ℝ) {s : ℝ} (hs : 0 < s) :
    0 < linearResponse p m s := by
  rw [linearResponse_eq_closedForm hp m hs]
  have hL : 0 < p.L := hp.1
  have hsqrt : 0 < Real.sqrt p.L := Real.sqrt_pos.mpr hL
  have hrate : 0 < firingRate p m s := firingRate_pos hp m hs
  have hstd : 0 < firingStd p m s := firingStd_pos hp m hs
  have hdg : 0 < dawsonG (upperBound p m s) - dawsonG (lowerBound p m s) :=
    sub_pos.mpr (strictMono_dawsonG (lowerBound_lt_upperBound hp m hs))
  positivity

/-! ### Partial derivatives of firing variability (`derivatives.tex` Eqs. (3)–(4)) -/

/-- Exact partial derivative of the firing standard deviation with respect to the mean input
current (`derivatives.tex` Eq. (3)). -/
theorem hasDerivAt_firingStd_mean {p : LIFNeuron} (hp : p.Admissible) (m : ℝ)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun x ↦ firingStd p x s)
      ((3 / (p.L * Real.sqrt p.L)) * (firingStd p m s / s) * firingRate p m s *
          (dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)) -
        (1 / (2 * Real.sqrt p.L)) * (firingStd p m s / s) *
          ((dawsonH (upperBound p m s) - dawsonH (lowerBound p m s)) /
            (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)))) m := by
  have hrate_pow := (hasDerivAt_firingRate_mean hp m hs).pow 3
  have hmul := hrate_pow.mul (hasDerivAt_varISI_mean p m s)
  have hvar : HasDerivAt (fun x ↦ firingVar p x s)
      ((3 * (firingRate p m s) ^ 2 *
          ((2 / (p.L * Real.sqrt p.L)) * ((firingRate p m s) ^ 2 / s) *
            (dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)))) * varISI p m s +
        (firingRate p m s) ^ 3 *
          (-(8 / (p.L ^ 2 * Real.sqrt p.L * s)) *
            (dawsonH (upperBound p m s) - dawsonH (lowerBound p m s)))) m := by
    refine (hmul.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [firingVar_def])).congr_deriv ?_
    norm_num
  have hstd := hvar.sqrt (firingVar_pos hp m hs).ne'
  refine hstd.congr_deriv ?_
  have hL0 : p.L ≠ 0 := hp.1.ne'
  have hsqrt0 : Real.sqrt p.L ≠ 0 := (Real.sqrt_pos.mpr hp.1).ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hrate0 : firingRate p m s ≠ 0 := (firingRate_pos hp m hs).ne'
  have hstd0 : firingStd p m s ≠ 0 := (firingStd_pos hp m hs).ne'
  have hvar0 : varISI p m s ≠ 0 := (varISI_pos hp m hs).ne'
  have hdH0 : dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s) ≠ 0 :=
    (sub_pos.mpr (strictMono_dawsonIntH (lowerBound_lt_upperBound hp m hs))).ne'
  have hsq : firingStd p m s ^ 2 = (firingRate p m s) ^ 3 * varISI p m s := by
    rw [firingStd_sq hp m hs, firingVar_def]
  have hquot :
      (-(8 / (p.L ^ 2 * Real.sqrt p.L * s)) *
          (dawsonH (upperBound p m s) - dawsonH (lowerBound p m s))) / varISI p m s =
        -(1 / (Real.sqrt p.L * s)) *
          ((dawsonH (upperBound p m s) - dawsonH (lowerBound p m s)) /
            (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))) := by
    rw [varISI_def]
    field_simp [hL0, hsqrt0, hs0, hdH0]
  change _ / (2 * firingStd p m s) = _
  calc
    ((3 * (firingRate p m s) ^ 2 *
        ((2 / (p.L * Real.sqrt p.L)) * ((firingRate p m s) ^ 2 / s) *
          (dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)))) * varISI p m s +
      (firingRate p m s) ^ 3 *
        (-(8 / (p.L ^ 2 * Real.sqrt p.L * s)) *
          (dawsonH (upperBound p m s) - dawsonH (lowerBound p m s)))) /
      (2 * firingStd p m s)
      = ((firingRate p m s) ^ 3 * varISI p m s) *
          ((3 / (p.L * Real.sqrt p.L)) * (firingRate p m s / (s * firingStd p m s)) *
              (dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)) +
            (1 / (2 * firingStd p m s)) *
              ((-(8 / (p.L ^ 2 * Real.sqrt p.L * s)) *
                (dawsonH (upperBound p m s) - dawsonH (lowerBound p m s))) / varISI p m s)) := by
          field_simp [hrate0, hstd0, hvar0, hL0, hsqrt0, hs0]
    _ = firingStd p m s ^ 2 *
          ((3 / (p.L * Real.sqrt p.L)) * (firingRate p m s / (s * firingStd p m s)) *
              (dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)) +
            (1 / (2 * firingStd p m s)) *
              (-(1 / (Real.sqrt p.L * s)) *
                ((dawsonH (upperBound p m s) - dawsonH (lowerBound p m s)) /
                  (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))))) := by
          rw [← hsq, hquot]
    _ = (3 / (p.L * Real.sqrt p.L)) * (firingStd p m s / s) * firingRate p m s *
          (dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)) -
        (1 / (2 * Real.sqrt p.L)) * (firingStd p m s / s) *
          ((dawsonH (upperBound p m s) - dawsonH (lowerBound p m s)) /
            (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))) := by
          field_simp [hL0, hsqrt0, hs0, hstd0, hdH0]
          ring

/-- `deriv` corollary for `hasDerivAt_firingStd_mean`. -/
theorem deriv_firingStd_mean {p : LIFNeuron} (hp : p.Admissible) (m : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (fun x ↦ firingStd p x s) m =
      (3 / (p.L * Real.sqrt p.L)) * (firingStd p m s / s) * firingRate p m s *
          (dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)) -
        (1 / (2 * Real.sqrt p.L)) * (firingStd p m s / s) *
          ((dawsonH (upperBound p m s) - dawsonH (lowerBound p m s)) /
            (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))) :=
  (hasDerivAt_firingStd_mean hp m hs).deriv

/-- Exact partial derivative of the firing standard deviation with respect to the input standard
deviation (`derivatives.tex` Eq. (4)). -/
theorem hasDerivAt_firingStd_std {p : LIFNeuron} (hp : p.Admissible) (m : ℝ)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y ↦ firingStd p m y)
      ((3 / p.L) * (firingStd p m s / s) * firingRate p m s *
          (dawsonG (upperBound p m s) * upperBound p m s -
            dawsonG (lowerBound p m s) * lowerBound p m s) -
        (1 / 2) * (firingStd p m s / s) *
          ((dawsonH (upperBound p m s) * upperBound p m s -
            dawsonH (lowerBound p m s) * lowerBound p m s) /
            (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)))) s := by
  have hrate_pow := (hasDerivAt_firingRate_std hp m hs).pow 3
  have hmul := hrate_pow.mul (hasDerivAt_varISI_std hp m hs)
  have hvar : HasDerivAt (fun y ↦ firingVar p m y)
      ((3 * (firingRate p m s) ^ 2 *
          ((2 / p.L) * ((firingRate p m s) ^ 2 / s) *
            (dawsonG (upperBound p m s) * upperBound p m s -
              dawsonG (lowerBound p m s) * lowerBound p m s))) * varISI p m s +
        (firingRate p m s) ^ 3 *
          (-(8 / (p.L ^ 2 * s)) *
            (dawsonH (upperBound p m s) * upperBound p m s -
              dawsonH (lowerBound p m s) * lowerBound p m s))) s := by
    refine (hmul.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [firingVar_def])).congr_deriv ?_
    norm_num
  have hstd := hvar.sqrt (firingVar_pos hp m hs).ne'
  refine hstd.congr_deriv ?_
  have hL0 : p.L ≠ 0 := hp.1.ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hrate0 : firingRate p m s ≠ 0 := (firingRate_pos hp m hs).ne'
  have hstd0 : firingStd p m s ≠ 0 := (firingStd_pos hp m hs).ne'
  have hvar0 : varISI p m s ≠ 0 := (varISI_pos hp m hs).ne'
  have hdH0 : dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s) ≠ 0 :=
    (sub_pos.mpr (strictMono_dawsonIntH (lowerBound_lt_upperBound hp m hs))).ne'
  have hsq : firingStd p m s ^ 2 = (firingRate p m s) ^ 3 * varISI p m s := by
    rw [firingStd_sq hp m hs, firingVar_def]
  have hquot :
      (-(8 / (p.L ^ 2 * s)) *
          (dawsonH (upperBound p m s) * upperBound p m s -
            dawsonH (lowerBound p m s) * lowerBound p m s)) / varISI p m s =
        -(1 / s) *
          ((dawsonH (upperBound p m s) * upperBound p m s -
            dawsonH (lowerBound p m s) * lowerBound p m s) /
            (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))) := by
    rw [varISI_def]
    field_simp [hL0, hs0, hdH0]
  change _ / (2 * firingStd p m s) = _
  calc
    ((3 * (firingRate p m s) ^ 2 *
        ((2 / p.L) * ((firingRate p m s) ^ 2 / s) *
          (dawsonG (upperBound p m s) * upperBound p m s -
            dawsonG (lowerBound p m s) * lowerBound p m s))) * varISI p m s +
      (firingRate p m s) ^ 3 *
        (-(8 / (p.L ^ 2 * s)) *
          (dawsonH (upperBound p m s) * upperBound p m s -
            dawsonH (lowerBound p m s) * lowerBound p m s))) /
      (2 * firingStd p m s)
      = ((firingRate p m s) ^ 3 * varISI p m s) *
          ((3 / p.L) * (firingRate p m s / (s * firingStd p m s)) *
              (dawsonG (upperBound p m s) * upperBound p m s -
                dawsonG (lowerBound p m s) * lowerBound p m s) +
            (1 / (2 * firingStd p m s)) *
              ((-(8 / (p.L ^ 2 * s)) *
                (dawsonH (upperBound p m s) * upperBound p m s -
                  dawsonH (lowerBound p m s) * lowerBound p m s)) / varISI p m s)) := by
          field_simp [hrate0, hstd0, hvar0, hL0, hs0]
    _ = firingStd p m s ^ 2 *
          ((3 / p.L) * (firingRate p m s / (s * firingStd p m s)) *
              (dawsonG (upperBound p m s) * upperBound p m s -
                dawsonG (lowerBound p m s) * lowerBound p m s) +
            (1 / (2 * firingStd p m s)) *
              (-(1 / s) *
                ((dawsonH (upperBound p m s) * upperBound p m s -
                  dawsonH (lowerBound p m s) * lowerBound p m s) /
                  (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))))) := by
          rw [← hsq, hquot]
    _ = (3 / p.L) * (firingStd p m s / s) * firingRate p m s *
          (dawsonG (upperBound p m s) * upperBound p m s -
            dawsonG (lowerBound p m s) * lowerBound p m s) -
        (1 / 2) * (firingStd p m s / s) *
          ((dawsonH (upperBound p m s) * upperBound p m s -
            dawsonH (lowerBound p m s) * lowerBound p m s) /
            (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))) := by
          field_simp [hL0, hs0, hstd0, hdH0]
          ring

/-- `deriv` corollary for `hasDerivAt_firingStd_std`. -/
theorem deriv_firingStd_std {p : LIFNeuron} (hp : p.Admissible) (m : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (fun y ↦ firingStd p m y) s =
      (3 / p.L) * (firingStd p m s / s) * firingRate p m s *
          (dawsonG (upperBound p m s) * upperBound p m s -
            dawsonG (lowerBound p m s) * lowerBound p m s) -
        (1 / 2) * (firingStd p m s / s) *
          ((dawsonH (upperBound p m s) * upperBound p m s -
            dawsonH (lowerBound p m s) * lowerBound p m s) /
            (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))) :=
  (hasDerivAt_firingStd_std hp m hs).deriv

/-! ### Partial derivatives of linear response (`derivatives.tex` Eqs. (5)–(6)) -/

private theorem linearResponse_closedForm_of_pos {p : LIFNeuron} (hp : p.Admissible)
    (x y : ℝ) (hy : 0 < y) :
    linearResponse p x y =
      (2 / (p.L * Real.sqrt p.L)) * ((firingRate p x y) ^ 2 / firingStd p x y) *
        (dawsonG (upperBound p x y) - dawsonG (lowerBound p x y)) := by
  rw [linearResponse_eq_closedForm hp x hy]
  have hy0 : y ≠ 0 := hy.ne'
  field_simp [hy0]

/-- Exact partial derivative of the linear response coefficient with respect to the mean input
current (`derivatives.tex` Eq. (5)). -/
theorem hasDerivAt_linearResponse_mean {p : LIFNeuron} (hp : p.Admissible) (m : ℝ)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun x ↦ linearResponse p x s)
      ((1 / 2) * (linearResponse p m s / firingRate p m s) *
          ((2 / (p.L * Real.sqrt p.L)) * ((firingRate p m s) ^ 2 / s) *
            (dawsonG (upperBound p m s) - dawsonG (lowerBound p m s))) -
        (Real.sqrt 2 / p.L) *
          Real.sqrt (firingRate p m s /
            (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))) *
          (upperBound p m s * dawsonG (upperBound p m s) -
            lowerBound p m s * dawsonG (lowerBound p m s)) * (1 / s) +
        (1 / (2 * Real.sqrt p.L)) * linearResponse p m s *
          ((dawsonH (upperBound p m s) - dawsonH (lowerBound p m s)) /
            (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))) * (1 / s)) m := by
  have hrate2 := (hasDerivAt_firingRate_mean hp m hs).pow 2
  have hquot := hrate2.div (hasDerivAt_firingStd_mean hp m hs) (firingStd_pos hp m hs).ne'
  have hgu := (hasDerivAt_dawsonG (upperBound p m s)).comp m
    (hasDerivAt_upperBound_mean p m s)
  have hgl := (hasDerivAt_dawsonG (lowerBound p m s)).comp m
    (hasDerivAt_lowerBound_mean p m s)
  have hprod := (hquot.mul (hgu.sub hgl)).const_mul (2 / (p.L * Real.sqrt p.L))
  refine (hprod.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by
      rw [linearResponse_closedForm_of_pos hp x s hs]
      simp
      ring)).congr_deriv ?_
  simp only [Function.comp_def, Pi.div_apply, Pi.pow_apply, Pi.sub_apply,
    Nat.add_one_sub_one, Nat.cast_ofNat]
  rw [linearResponse_closedForm_of_pos hp m s hs]
  have hL0 : p.L ≠ 0 := hp.1.ne'
  have hsqrt0 : Real.sqrt p.L ≠ 0 := (Real.sqrt_pos.mpr hp.1).ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hrate_pos : 0 < firingRate p m s := firingRate_pos hp m hs
  have hrate0 : firingRate p m s ≠ 0 := hrate_pos.ne'
  have hdH_pos : 0 < dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s) :=
    sub_pos.mpr (strictMono_dawsonIntH (lowerBound_lt_upperBound hp m hs))
  have hdH0 : dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s) ≠ 0 := hdH_pos.ne'
  have hsqrt_div : Real.sqrt (firingRate p m s /
      (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))) =
      Real.sqrt (firingRate p m s) /
        Real.sqrt (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)) :=
    Real.sqrt_div hrate_pos.le _
  have hstd_eq : firingStd p m s =
      (2 * Real.sqrt 2 / p.L) * firingRate p m s *
        (Real.sqrt (firingRate p m s) *
          Real.sqrt (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))) := by
    rw [firingStd_def, firingVar_def, varISI_def]
    have h8 : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
    have hpow3 : (firingRate p m s) ^ 3 = (firingRate p m s) ^ 2 * firingRate p m s := by ring
    have hnonneg : 0 ≤ 2 / p.L * firingRate p m s :=
      mul_nonneg (div_nonneg zero_le_two hp.1.le) hrate_pos.le
    rw [h8, hpow3,
      show (firingRate p m s) ^ 2 * firingRate p m s *
          (2 ^ 2 * 2 / p.L ^ 2 *
            (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))) =
          (2 / p.L * firingRate p m s) ^ 2 *
            (2 * (firingRate p m s *
              (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)))) by ring,
      Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hnonneg,
      Real.sqrt_mul zero_le_two,
      Real.sqrt_mul hrate_pos.le]
    ring
  rw [hsqrt_div, hstd_eq]
  have hsqrtR0 : Real.sqrt (firingRate p m s) ≠ 0 := (Real.sqrt_pos.mpr hrate_pos).ne'
  have hsqrtH0 : Real.sqrt (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)) ≠ 0 :=
    (Real.sqrt_pos.mpr hdH_pos).ne'
  have hsqrt20 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hL0, hsqrt0, hs0, hrate0, hdH0, hsqrtR0, hsqrtH0, hsqrt20]
  rw [Real.sq_sqrt hp.1.le, Real.sq_sqrt zero_le_two, Real.sq_sqrt hrate_pos.le]
  ring

/-- `deriv` corollary for `hasDerivAt_linearResponse_mean`. -/
theorem deriv_linearResponse_mean {p : LIFNeuron} (hp : p.Admissible) (m : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (fun x ↦ linearResponse p x s) m =
      (1 / 2) * (linearResponse p m s / firingRate p m s) *
          ((2 / (p.L * Real.sqrt p.L)) * ((firingRate p m s) ^ 2 / s) *
            (dawsonG (upperBound p m s) - dawsonG (lowerBound p m s))) -
        (Real.sqrt 2 / p.L) *
          Real.sqrt (firingRate p m s /
            (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))) *
          (upperBound p m s * dawsonG (upperBound p m s) -
            lowerBound p m s * dawsonG (lowerBound p m s)) * (1 / s) +
        (1 / (2 * Real.sqrt p.L)) * linearResponse p m s *
          ((dawsonH (upperBound p m s) - dawsonH (lowerBound p m s)) /
            (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))) * (1 / s) :=
  (hasDerivAt_linearResponse_mean hp m hs).deriv

/-- Exact partial derivative of the linear response coefficient with respect to the input standard
deviation (`derivatives.tex` Eq. (6)). -/
theorem hasDerivAt_linearResponse_std {p : LIFNeuron} (hp : p.Admissible) (m : ℝ)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y ↦ linearResponse p m y)
      ((1 / 2) * (linearResponse p m s / firingRate p m s) *
          ((2 / p.L) * ((firingRate p m s) ^ 2 / s) *
            (dawsonG (upperBound p m s) * upperBound p m s -
              dawsonG (lowerBound p m s) * lowerBound p m s)) -
        (linearResponse p m s / s) *
          ((2 * (upperBound p m s) ^ 2 * dawsonG (upperBound p m s) -
            2 * (lowerBound p m s) ^ 2 * dawsonG (lowerBound p m s) +
            upperBound p m s - lowerBound p m s) /
            (dawsonG (upperBound p m s) - dawsonG (lowerBound p m s))) +
        (1 / 2) * (linearResponse p m s / s) *
          ((upperBound p m s * dawsonH (upperBound p m s) -
            lowerBound p m s * dawsonH (lowerBound p m s)) /
            (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)))) s := by
  have hrate2 := (hasDerivAt_firingRate_std hp m hs).pow 2
  have hquot := hrate2.div (hasDerivAt_firingStd_std hp m hs) (firingStd_pos hp m hs).ne'
  have hgu := (hasDerivAt_dawsonG (upperBound p m s)).comp s
    (hasDerivAt_upperBound_std hp m hs)
  have hgl := (hasDerivAt_dawsonG (lowerBound p m s)).comp s
    (hasDerivAt_lowerBound_std hp m hs)
  have hprod := (hquot.mul (hgu.sub hgl)).const_mul (2 / (p.L * Real.sqrt p.L))
  refine (hprod.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_gt_nhds hs] with y hy
    rw [linearResponse_closedForm_of_pos hp m y hy]
    simp
    ring
  · simp only [Function.comp_def, Pi.div_apply, Pi.pow_apply, Pi.sub_apply,
      Nat.add_one_sub_one, Nat.cast_ofNat]
    rw [linearResponse_closedForm_of_pos hp m s hs]
    have hL0 : p.L ≠ 0 := hp.1.ne'
    have hsqrt0 : Real.sqrt p.L ≠ 0 := (Real.sqrt_pos.mpr hp.1).ne'
    have hs0 : s ≠ 0 := hs.ne'
    have hrate0 : firingRate p m s ≠ 0 := (firingRate_pos hp m hs).ne'
    have hstd0 : firingStd p m s ≠ 0 := (firingStd_pos hp m hs).ne'
    have hdg0 : dawsonG (upperBound p m s) - dawsonG (lowerBound p m s) ≠ 0 :=
      (sub_pos.mpr (strictMono_dawsonG (lowerBound_lt_upperBound hp m hs))).ne'
    have hdH0 : dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s) ≠ 0 :=
      (sub_pos.mpr (strictMono_dawsonIntH (lowerBound_lt_upperBound hp m hs))).ne'
    field_simp [hL0, hsqrt0, hs0, hrate0, hstd0, hdg0, hdH0]
    ring

/-- `deriv` corollary for `hasDerivAt_linearResponse_std`. -/
theorem deriv_linearResponse_std {p : LIFNeuron} (hp : p.Admissible) (m : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (fun y ↦ linearResponse p m y) s =
      (1 / 2) * (linearResponse p m s / firingRate p m s) *
          ((2 / p.L) * ((firingRate p m s) ^ 2 / s) *
            (dawsonG (upperBound p m s) * upperBound p m s -
              dawsonG (lowerBound p m s) * lowerBound p m s)) -
        (linearResponse p m s / s) *
          ((2 * (upperBound p m s) ^ 2 * dawsonG (upperBound p m s) -
            2 * (lowerBound p m s) ^ 2 * dawsonG (lowerBound p m s) +
            upperBound p m s - lowerBound p m s) /
            (dawsonG (upperBound p m s) - dawsonG (lowerBound p m s))) +
        (1 / 2) * (linearResponse p m s / s) *
          ((upperBound p m s * dawsonH (upperBound p m s) -
            lowerBound p m s * dawsonH (lowerBound p m s)) /
            (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))) :=
  (hasDerivAt_linearResponse_std hp m hs).deriv

end Papers.arxiv_2212_01480
