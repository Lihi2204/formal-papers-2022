module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charly Andral, Randal Douc, Hugo Marival,
   Christian P. Robert, "The importance Markov chain", arXiv:2207.08271,
   https://arxiv.org/abs/2207.08271, DOI: https://doi.org/10.1016/j.spa.2024.104316. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.IntegerVariance
public import Papers.arxiv_2207_08271.ExtendedChain.Basic

import Mathlib.MeasureTheory.Function.Floor

/-!
# Pseudo-Marginal Importance Markov Chains and Effective Sample Size Asymptotics

Formalization of Sections 5 and 6.1.2 of Charly Andral, Randal Douc, Hugo Marival, and
Christian P. Robert, *The Importance Markov Chain*
(`arxiv2_main.tex`, lines 984–1061 and 1094–1136):
1. **Pseudo-marginal within IMC**: `Papers.«arxiv-2207.08271».IsUnbiasedDensityKernel`,
   `Papers.«arxiv-2207.08271».pmPlugInKernel`, `Papers.«arxiv-2207.08271».pmRepKernel`,
   `Papers.«arxiv-2207.08271».pmRemRepKernel`, preservation of
   `Papers.«arxiv-2207.08271».IsUnbiasedRepKernel`,
   stationarity and `X`-marginal `π` of `Papers.«arxiv-2207.08271».imcInvariantMeasure`, and uniform
   exponential moment bounds for bounded density estimators.
2. **Variance of `pmRepKernel`**: `MemLp` square-integrability, exact law-of-total-variance
   decomposition, the `+ 1/4` upper bound, and recovery of the minimum integer variance when
   `T_π x = Measure.dirac (p x)`.
3. **Fully pseudo-marginal IMC**: `Papers.«arxiv-2207.08271».fullPmInstMeasure` and
   `Papers.«arxiv-2207.08271».fullPmTargetMeasure` on `X × ℝ × ℝ`, `IsProbabilityMeasure` and exact
   `X`-marginals, absolute continuity and Radon–Nikodym weight `κ * v / u` under almost-everywhere
   positive instrumental estimates, `Papers.«arxiv-2207.08271».fullPmOptRepKernel`, extended IMC
   invariance
   and `X`-marginal `π`, plus a sharpness counterexample when `T_π₀` places mass at `0`.
4. **Unnormalized scaling and Effective Sample Size asymptotics (`κ → ∞`)**: algebraic and
   measure-level unnormalized scaling identities, `Papers.«arxiv-2207.08271».imcDiscreteESS` and
   `Papers.«arxiv-2207.08271».imcImportanceESS`, pathwise, coupled almost-sure (`Filter.atTop` on
   `ℝ`),
   and sequential almost-sure convergence as `κ → ∞`, and `[Nontrivial]` `Bool` witnesses.

## Main declarations

* `Papers.«arxiv-2207.08271».IsUnbiasedDensityKernel`,
  `Papers.«arxiv-2207.08271».isUnbiasedDensityKernel_iff`,
  `Papers.«arxiv-2207.08271».IsUnbiasedDensityKernel.integrable_id`,
  `Papers.«arxiv-2207.08271».IsUnbiasedDensityKernel.integral_id_eq`,
  `Papers.«arxiv-2207.08271».pmPlugInKernel`,
  `Papers.«arxiv-2207.08271».pmRepKernel`, `Papers.«arxiv-2207.08271».pmRemRepKernel`,
  `Papers.«arxiv-2207.08271».isUnbiasedRepKernel_pmRepKernel`,
  `Papers.«arxiv-2207.08271».imcWeight_withDensity_ae_eq`,
  `Papers.«arxiv-2207.08271».invariant_imcKernel_pmRepKernel`,
  `Papers.«arxiv-2207.08271».map_fst_imcInvariantMeasure_pmRepKernel`,
  `Papers.«arxiv-2207.08271».lintegral_ofReal_pow_pmRepKernel_le`,
  `Papers.«arxiv-2207.08271».exists_lintegral_ofReal_pow_pmRepKernel_le`.
* `Papers.«arxiv-2207.08271».memLp_natCast_pmRepKernel`,
  `Papers.«arxiv-2207.08271».variance_natCast_pmRepKernel`,
  `Papers.«arxiv-2207.08271».variance_natCast_pmRepKernel_le`,
  `Papers.«arxiv-2207.08271».pmRepKernel_of_dirac`,
  `Papers.«arxiv-2207.08271».variance_natCast_pmRepKernel_of_dirac`.
* `Papers.«arxiv-2207.08271».fullPmInstMeasure`, `Papers.«arxiv-2207.08271».fullPmTargetMeasure`,
  `Papers.«arxiv-2207.08271».map_fst_fullPmInstMeasure`,
  `Papers.«arxiv-2207.08271».map_fst_fullPmTargetMeasure`,
  `Papers.«arxiv-2207.08271».absolutelyContinuous_fullPmTargetMeasure`,
  `Papers.«arxiv-2207.08271».imcWeight_fullPmTargetMeasure_ae_eq`,
  `Papers.«arxiv-2207.08271».fullPmOptRepKernel`,
  `Papers.«arxiv-2207.08271».invariant_imcKernel_fullPmMeasure`,
  `Papers.«arxiv-2207.08271».map_fst_fst_imcInvariantMeasure_fullPmMeasure`,
  `Papers.«arxiv-2207.08271».exists_not_absolutelyContinuous_fullPmTargetMeasure_bool`.
* `Papers.«arxiv-2207.08271».unnormalized_weight_scaling`,
  `Papers.«arxiv-2207.08271».imcWeight_smul_ae_eq`,
  `Papers.«arxiv-2207.08271».imcDiscreteESS`, `Papers.«arxiv-2207.08271».imcImportanceESS`,
  `Papers.«arxiv-2207.08271».ae_abs_sub_le_one_of_map_eq_shiftedBernoulliNatMeasure`,
  `Papers.«arxiv-2207.08271».tendsto_imcDiscreteESS_atTop`,
  `Papers.«arxiv-2207.08271».tendsto_imcSelfNormalized_atTop`,
  `Papers.«arxiv-2207.08271».ae_tendsto_imcDiscreteESS_atTop`,
  `Papers.«arxiv-2207.08271».ae_tendsto_imcSelfNormalized_atTop`,
  `Papers.«arxiv-2207.08271».ae_tendsto_imcDiscreteESS_seq`,
  `Papers.«arxiv-2207.08271».ae_tendsto_imcSelfNormalized_seq`,
  `Papers.«arxiv-2207.08271».shiftedBernoulliCoupling`,
  `Papers.«arxiv-2207.08271».exists_nontrivial_pmRepKernel_bool`,
  `Papers.«arxiv-2207.08271».exists_not_isUnbiasedDensityKernel_bool`,
  `Papers.«arxiv-2207.08271».exists_not_isUnbiasedRepKernel_pmRepKernel_bool`.

## Source correspondence

* `arxiv2_main.tex`:
  * Section 5.1.1 (lines 990–1023, `\label{hyp:unbiased}`, `\label{hyp:majoration N}`):
    `IsUnbiasedDensityKernel`, `pmPlugInKernel`, `pmRepKernel`, `pmRemRepKernel`,
    `isUnbiasedRepKernel_pmRepKernel`, `imcWeight_withDensity_ae_eq`,
    `invariant_imcKernel_pmRepKernel`, `map_fst_imcInvariantMeasure_pmRepKernel`,
    `lintegral_ofReal_pow_pmRepKernel_le`, `exists_lintegral_ofReal_pow_pmRepKernel_le`.
  * Section 5.1.2 (lines 1024–1034): `memLp_natCast_pmRepKernel`, `variance_natCast_pmRepKernel`,
    `variance_natCast_pmRepKernel_le`, `pmRepKernel_of_dirac`,
    `variance_natCast_pmRepKernel_of_dirac`.
  * Section 5.2 (lines 1035–1061): `fullPmInstMeasure`, `fullPmTargetMeasure`,
    `lintegral_fullPmInstMeasure`, `lintegral_fullPmTargetMeasure`, `map_fst_fullPmInstMeasure`,
    `map_fst_fullPmTargetMeasure`, `absolutelyContinuous_fullPmTargetMeasure`,
    `imcWeight_fullPmTargetMeasure_ae_eq`, `fullPmOptRepKernel`,
    `invariant_imcKernel_fullPmMeasure`, `map_fst_fst_imcInvariantMeasure_fullPmMeasure`.
  * Section 6.1.2 (`\label{subsec:choice:kappa}`, `\label{eq:lim:ESS}`, lines 1094–1136):
    `unnormalized_weight_scaling`, `imcWeight_smul_ae_eq`, `imcDiscreteESS`, `imcImportanceESS`,
    `ae_abs_sub_le_one_of_map_eq_shiftedBernoulliNatMeasure`, `tendsto_imcDiscreteESS_atTop`,
    `tendsto_imcSelfNormalized_atTop`, `ae_tendsto_imcDiscreteESS_atTop`,
    `ae_tendsto_imcSelfNormalized_atTop`, `ae_tendsto_imcDiscreteESS_seq`,
    `ae_tendsto_imcSelfNormalized_seq`.

## Formalization notes

In `arxiv2_main.tex`, Section 5.2 (lines 1039 and 1053),
`T_{\tilde\pi}(x, \cdot)` is only assumed to be supported on `[0, \infty)` with mean
`\tilde\pi(x)` while line 1053 writes
`\varrho_\kappa(x, u, v) = \kappa \frac{d\Pi}{d\tilde\Pi}(x, u, v) = \kappa \frac{v}{u}`.
If `T_{\tilde\pi}(x, \{0\}) > 0` on a set of positive `\mu`-measure where `\pi(x) > 0`, then
`\tilde\Pi` assigns zero mass to `X \times \{0\} \times \mathbb{R}` whereas `\Pi` assigns positive
mass, violating `\Pi \ll \tilde\Pi` (`exists_not_absolutelyContinuous_fullPmTargetMeasure_bool`).
Adding `\forall x, \forall^{\mathrm{ae}} u \partial(T_{\pi_0} x), 0 < u` restores
`\Pi \ll \tilde\Pi` and `\kappa v / u` (`absolutelyContinuous_fullPmTargetMeasure`,
`imcWeight_fullPmTargetMeasure_ae_eq`).
-/

public section

open Filter Function MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory

open ProbabilityTheory

namespace Papers.arxiv_2207_08271

/-! ### 1. Pseudo-Marginal within IMC -/

section PseudoMarginalWithinIMC

variable {X : Type*} [MeasurableSpace X]

/-- Unbiasedness predicate for a nonnegative density-estimator Markov kernel `T : Kernel X ℝ`
targeting `p : X → ℝ`: `T` is Markov, `0 ≤ p x`, `T x` is supported on `[0, ∞)`, and
`∫⁻ w, ENNReal.ofReal w ∂(T x) = ENNReal.ofReal (p x)` for every `x`. -/
def IsUnbiasedDensityKernel (T : Kernel X ℝ) (p : X → ℝ) : Prop :=
  IsMarkovKernel T ∧ (∀ x, 0 ≤ p x) ∧ (∀ x, ∀ᵐ w ∂(T x), 0 ≤ w) ∧
    ∀ x, ∫⁻ w, ENNReal.ofReal w ∂(T x) = ENNReal.ofReal (p x)

theorem isUnbiasedDensityKernel_def (T : Kernel X ℝ) (p : X → ℝ) :
    IsUnbiasedDensityKernel T p =
      (IsMarkovKernel T ∧ (∀ x, 0 ≤ p x) ∧ (∀ x, ∀ᵐ w ∂(T x), 0 ≤ w) ∧
        ∀ x, ∫⁻ w, ENNReal.ofReal w ∂(T x) = ENNReal.ofReal (p x)) := by rfl

@[simp, grind =]
theorem isUnbiasedDensityKernel_iff {T : Kernel X ℝ} {p : X → ℝ} :
    IsUnbiasedDensityKernel T p ↔
      IsMarkovKernel T ∧ (∀ x, 0 ≤ p x) ∧ (∀ x, ∀ᵐ w ∂(T x), 0 ≤ w) ∧
        ∀ x, ∫⁻ w, ENNReal.ofReal w ∂(T x) = ENNReal.ofReal (p x) := by rfl

/-- Projection to `IsMarkovKernel T` from `IsUnbiasedDensityKernel T p`. -/
theorem IsUnbiasedDensityKernel.isMarkovKernel {T : Kernel X ℝ} {p : X → ℝ}
    (h : IsUnbiasedDensityKernel T p) : IsMarkovKernel T := h.1

/-- Pointwise nonnegativity `0 ≤ p x` from `IsUnbiasedDensityKernel T p`. -/
theorem IsUnbiasedDensityKernel.nonneg {T : Kernel X ℝ} {p : X → ℝ}
    (h : IsUnbiasedDensityKernel T p) (x : X) : 0 ≤ p x := h.2.1 x

/-- Almost-everywhere nonnegativity of draws from `T x` under `IsUnbiasedDensityKernel T p`. -/
theorem IsUnbiasedDensityKernel.ae_nonneg {T : Kernel X ℝ} {p : X → ℝ}
    (h : IsUnbiasedDensityKernel T p) (x : X) : ∀ᵐ w ∂(T x), 0 ≤ w := h.2.2.1 x

/-- Exact `ℝ≥0∞` first-moment identity for `IsUnbiasedDensityKernel T p`. -/
theorem IsUnbiasedDensityKernel.lintegral_ofReal_eq {T : Kernel X ℝ} {p : X → ℝ}
    (h : IsUnbiasedDensityKernel T p) (x : X) :
    ∫⁻ w, ENNReal.ofReal w ∂(T x) = ENNReal.ofReal (p x) := h.2.2.2 x

/-- Any target function `p` admitting an unbiased density kernel `T` is measurable. -/
theorem IsUnbiasedDensityKernel.measurable_density {T : Kernel X ℝ} {p : X → ℝ}
    (h : IsUnbiasedDensityKernel T p) : Measurable p := by
  have heq : p = fun x ↦ (∫⁻ w, ENNReal.ofReal w ∂(T x)).toReal :=
    funext fun x ↦ by rw [h.lintegral_ofReal_eq x, ENNReal.toReal_ofReal (h.nonneg x)]
  rw [heq]
  exact ((Measure.measurable_lintegral ENNReal.measurable_ofReal).comp T.measurable).ennreal_toReal

/-- Under `IsUnbiasedDensityKernel T p`, `id : ℝ → ℝ` is Bochner integrable under `T x`. -/
theorem IsUnbiasedDensityKernel.integrable_id {T : Kernel X ℝ} {p : X → ℝ}
    (h : IsUnbiasedDensityKernel T p) (x : X) : Integrable id (T x) := by
  refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]; dsimp only [id_eq]
  have hae : (fun w : ℝ ↦ ‖w‖ₑ) =ᵐ[T x] fun w ↦ ENNReal.ofReal w := by
    filter_upwards [h.ae_nonneg x] with w hw using Real.eNorm_of_nonneg hw
  rw [lintegral_congr_ae hae, h.lintegral_ofReal_eq x]
  exact ENNReal.ofReal_lt_top

/-- Under `IsUnbiasedDensityKernel T p`, the Bochner expectation `∫ w, w ∂(T x)` equals `p x`. -/
theorem IsUnbiasedDensityKernel.integral_id_eq {T : Kernel X ℝ} {p : X → ℝ}
    (h : IsUnbiasedDensityKernel T p) (x : X) : ∫ w, w ∂(T x) = p x := by
  rw [integral_eq_lintegral_of_nonneg_ae (h.ae_nonneg x) measurable_id.aestronglyMeasurable,
    h.lintegral_ofReal_eq x, ENNReal.toReal_ofReal (h.nonneg x)]

/-- Equivalence characterizing `IsUnbiasedDensityKernel T p` via `Integrable id (T x)` and
`∫ w, w ∂(T x) = p x` together with almost-everywhere nonnegativity. -/
theorem isUnbiasedDensityKernel_iff_integrable_integral {T : Kernel X ℝ} {p : X → ℝ} :
    IsUnbiasedDensityKernel T p ↔
      IsMarkovKernel T ∧ (∀ x, ∀ᵐ w ∂(T x), 0 ≤ w) ∧
        ∀ x, Integrable id (T x) ∧ ∫ w, w ∂(T x) = p x :=
  ⟨fun h ↦ ⟨h.isMarkovKernel, h.ae_nonneg, fun x ↦ ⟨h.integrable_id x, h.integral_id_eq x⟩⟩,
    fun ⟨hM, hae, hint⟩ ↦ ⟨hM, fun x ↦ (hint x).2 ▸ integral_nonneg_of_ae (hae x), hae,
      fun x ↦ (hint x).2 ▸ (ofReal_integral_eq_lintegral_ofReal (hint x).1 (hae x)).symm⟩⟩

/-- A deterministic kernel `Kernel.deterministic p hp` for nonnegative `p` is unbiased. -/
theorem isUnbiasedDensityKernel_deterministic {p : X → ℝ} (hp : Measurable p)
    (hnn : ∀ x, 0 ≤ p x) : IsUnbiasedDensityKernel (Kernel.deterministic p hp) p := by
  rw [isUnbiasedDensityKernel_iff]
  refine ⟨inferInstance, hnn, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [Kernel.deterministic_apply, ae_dirac_iff measurableSet_Ici]; exact hnn x
  · rw [Kernel.deterministic_apply, lintegral_dirac]

/-- Plug-in shifted-Bernoulli Markov kernel `R̃_ψ : Kernel (X × ℝ) ℕ` mapping `(x, w)` to
`shiftedBernoulliNatMeasure (max 0 (κ * w / p₀ x))` when `Measurable p₀`, else `dirac 0`. -/
noncomputable def pmPlugInKernel (p₀ : X → ℝ) (κ : ℝ) : Kernel (X × ℝ) ℕ :=
  @dite _ (Measurable p₀) (Classical.propDecidable _)
    (fun hp₀ ↦ shiftedBernoulliNatKernel (fun xw : X × ℝ ↦ max 0 (κ * xw.2 / p₀ xw.1))
      (measurable_const.max ((measurable_const.mul measurable_snd).div (hp₀.comp measurable_fst))))
    (fun _ ↦ Kernel.const (X × ℝ) (Measure.dirac 0))

theorem pmPlugInKernel_def (p₀ : X → ℝ) (κ : ℝ) :
    pmPlugInKernel p₀ κ = @dite _ (Measurable p₀) (Classical.propDecidable _)
      (fun hp₀ ↦ shiftedBernoulliNatKernel (fun xw : X × ℝ ↦ max 0 (κ * xw.2 / p₀ xw.1))
        (measurable_const.max
          ((measurable_const.mul measurable_snd).div (hp₀.comp measurable_fst))))
      (fun _ ↦ Kernel.const (X × ℝ) (Measure.dirac 0)) := by rfl

/-- When `p₀` is measurable, `pmPlugInKernel p₀ κ` equals `shiftedBernoulliNatKernel`. -/
theorem pmPlugInKernel_eq_shiftedBernoulliNatKernel {p₀ : X → ℝ} (hp₀ : Measurable p₀) (κ : ℝ) :
    pmPlugInKernel p₀ κ = shiftedBernoulliNatKernel (fun xw : X × ℝ ↦ max 0 (κ * xw.2 / p₀ xw.1))
      (measurable_const.max
        ((measurable_const.mul measurable_snd).div (hp₀.comp measurable_fst))) :=
  dite_eq_left hp₀

theorem pmPlugInKernel_of_not_measurable {p₀ : X → ℝ} (hp₀ : ¬ Measurable p₀) (κ : ℝ) :
    pmPlugInKernel p₀ κ = Kernel.const (X × ℝ) (Measure.dirac 0) := dite_eq_right hp₀

/-- `pmPlugInKernel p₀ κ` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelPmPlugInKernel (p₀ : X → ℝ) (κ : ℝ) :
    IsMarkovKernel (pmPlugInKernel p₀ κ) := by
  by_cases hp₀ : Measurable p₀
  · rw [pmPlugInKernel_eq_shiftedBernoulliNatKernel hp₀]; infer_instance
  · rw [pmPlugInKernel_of_not_measurable hp₀]; infer_instance

theorem pmPlugInKernel_apply_of_measurable {p₀ : X → ℝ} (hp₀ : Measurable p₀) (κ : ℝ) (xw : X × ℝ) :
    pmPlugInKernel p₀ κ xw = shiftedBernoulliNatMeasure (max 0 (κ * xw.2 / p₀ xw.1)) := by
  rw [pmPlugInKernel_eq_shiftedBernoulliNatKernel hp₀, shiftedBernoulliNatKernel_apply]

@[simp, grind =]
theorem pmPlugInKernel_apply {p₀ : X → ℝ} (hp₀ : Measurable p₀) {κ w : ℝ} (hκ : 0 ≤ κ)
    (hw : 0 ≤ w) {x : X} (hx : 0 < p₀ x) :
    pmPlugInKernel p₀ κ (x, w) = shiftedBernoulliNatMeasure (κ * w / p₀ x) := by
  rw [pmPlugInKernel_apply_of_measurable hp₀, max_eq_right (div_nonneg (mul_nonneg hκ hw) hx.le)]

/-- Conditional `ℝ≥0∞` first moment of `pmPlugInKernel p₀ κ` at `(x, w)`. -/
theorem lintegral_natCast_pmPlugInKernel {p₀ : X → ℝ} (hp₀ : Measurable p₀) {κ w : ℝ}
    (hκ : 0 ≤ κ) (hw : 0 ≤ w) {x : X} (hx : 0 < p₀ x) :
    ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂(pmPlugInKernel p₀ κ (x, w)) = ENNReal.ofReal (κ * w / p₀ x) := by
  rw [pmPlugInKernel_apply hp₀ hκ hw hx,
    lintegral_natCast_shiftedBernoulliNatMeasure (div_nonneg (mul_nonneg hκ hw) hx.le)]

/-- Conditional Bochner expectation of `pmPlugInKernel p₀ κ` at `(x, w)`. -/
theorem integral_natCast_pmPlugInKernel {p₀ : X → ℝ} (hp₀ : Measurable p₀) {κ w : ℝ}
    (hκ : 0 ≤ κ) (hw : 0 ≤ w) {x : X} (hx : 0 < p₀ x) :
    ∫ n : ℕ, (n : ℝ) ∂(pmPlugInKernel p₀ κ (x, w)) = κ * w / p₀ x := by
  rw [pmPlugInKernel_apply hp₀ hκ hw hx,
    integral_natCast_shiftedBernoulliNatMeasure (div_nonneg (mul_nonneg hκ hw) hx.le)]

/-- Conditional variance of `pmPlugInKernel p₀ κ` at `(x, w)`. -/
theorem variance_natCast_pmPlugInKernel {p₀ : X → ℝ} (hp₀ : Measurable p₀) {κ w : ℝ}
    (hκ : 0 ≤ κ) (hw : 0 ≤ w) {x : X} (hx : 0 < p₀ x) :
    variance (fun n : ℕ ↦ (n : ℝ)) (pmPlugInKernel p₀ κ (x, w)) =
      Int.fract (κ * w / p₀ x) * (1 - Int.fract (κ * w / p₀ x)) := by
  rw [pmPlugInKernel_apply hp₀ hκ hw hx, variance_natCast_shiftedBernoulliNatMeasure]

/-- Integrated pseudo-marginal replica kernel
`R̃_pm = pmPlugInKernel p₀ κ ∘ₖ (Kernel.id ×ₖ T_π)`. -/
noncomputable def pmRepKernel (p₀ : X → ℝ) (κ : ℝ) (T_π : Kernel X ℝ) : Kernel X ℕ :=
  pmPlugInKernel p₀ κ ∘ₖ (Kernel.id ×ₖ T_π)

theorem pmRepKernel_def (p₀ : X → ℝ) (κ : ℝ) (T_π : Kernel X ℝ) :
    pmRepKernel p₀ κ T_π = pmPlugInKernel p₀ κ ∘ₖ (Kernel.id ×ₖ T_π) := by rfl

/-- When `T_π` is a Markov kernel, `pmRepKernel p₀ κ T_π` is a Markov kernel. -/
instance instIsMarkovKernelPmRepKernel (p₀ : X → ℝ) (κ : ℝ) (T_π : Kernel X ℝ)
    [IsMarkovKernel T_π] : IsMarkovKernel (pmRepKernel p₀ κ T_π) := by
  rw [pmRepKernel_def]; infer_instance

/-- For every kernel `T_π : Kernel X ℝ`, `pmRepKernel p₀ κ T_π` is an s-finite kernel. -/
instance instIsSFiniteKernelPmRepKernel (p₀ : X → ℝ) (κ : ℝ) (T_π : Kernel X ℝ) :
    IsSFiniteKernel (pmRepKernel p₀ κ T_π) := by
  rw [pmRepKernel_def]; infer_instance

/-- Lebesgue integral representation of `pmRepKernel p₀ κ T_π x` as a mixture over `w ~ T_π x`. -/
theorem lintegral_pmRepKernel (p₀ : X → ℝ) (κ : ℝ) (T_π : Kernel X ℝ) [IsSFiniteKernel T_π]
    (x : X) (f : ℕ → ℝ≥0∞) :
    ∫⁻ n : ℕ, f n ∂(pmRepKernel p₀ κ T_π x) =
      ∫⁻ w : ℝ, (∫⁻ n : ℕ, f n ∂pmPlugInKernel p₀ κ (x, w)) ∂(T_π x) := by
  have hf : Measurable f := measurable_of_countable f
  have hinner : Measurable fun xw : X × ℝ ↦ ∫⁻ n : ℕ, f n ∂pmPlugInKernel p₀ κ xw :=
    (Measure.measurable_lintegral hf).comp (pmPlugInKernel p₀ κ).measurable
  rw [pmRepKernel_def, Kernel.comp_apply,
    Measure.lintegral_bind (pmPlugInKernel p₀ κ).aemeasurable hf.aemeasurable,
    Kernel.prod_apply, lintegral_prod _ hinner.aemeasurable, Kernel.id_apply,
    lintegral_dirac' _ hinner.lintegral_prod_right']

@[simp, grind =]
theorem pmRepKernel_apply (p₀ : X → ℝ) (κ : ℝ) (T_π : Kernel X ℝ) [IsSFiniteKernel T_π]
    (x : X) (s : Set ℕ) :
    pmRepKernel p₀ κ T_π x s = ∫⁻ w : ℝ, pmPlugInKernel p₀ κ (x, w) s ∂(T_π x) := by
  rw [← lintegral_indicator_one MeasurableSet.of_discrete, lintegral_pmRepKernel]
  exact lintegral_congr fun w ↦ lintegral_indicator_one MeasurableSet.of_discrete

theorem pmRepKernel_singleton (p₀ : X → ℝ) (κ : ℝ) (T_π : Kernel X ℝ) [IsSFiniteKernel T_π]
    (x : X) (n : ℕ) :
    pmRepKernel p₀ κ T_π x {n} = ∫⁻ w : ℝ, pmPlugInKernel p₀ κ (x, w) {n} ∂(T_π x) :=
  pmRepKernel_apply p₀ κ T_π x {n}

/-- Shifted remaining-replica Markov kernel `R_pm = remRepKernel (pmRepKernel p₀ κ T_π)`. -/
noncomputable def pmRemRepKernel (p₀ : X → ℝ) (κ : ℝ) (T_π : Kernel X ℝ) : Kernel X ℕ :=
  remRepKernel (pmRepKernel p₀ κ T_π)

theorem pmRemRepKernel_def (p₀ : X → ℝ) (κ : ℝ) (T_π : Kernel X ℝ) :
    pmRemRepKernel p₀ κ T_π = remRepKernel (pmRepKernel p₀ κ T_π) := by rfl

/-- `pmRemRepKernel p₀ κ T_π` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelPmRemRepKernel (p₀ : X → ℝ) (κ : ℝ) (T_π : Kernel X ℝ) :
    IsMarkovKernel (pmRemRepKernel p₀ κ T_π) := by
  rw [pmRemRepKernel_def]; infer_instance

/-- Singleton evaluation of `pmRemRepKernel p₀ κ T_π x` when `pmRepKernel p₀ κ T_π x [1, ∞) ≠ 0`. -/
theorem pmRemRepKernel_apply_singleton_of_ne_zero {p₀ : X → ℝ} {κ : ℝ} {T_π : Kernel X ℝ}
    [IsMarkovKernel T_π] {x : X} (h0 : pmRepKernel p₀ κ T_π x (Set.Ici 1) ≠ 0) (n : ℕ) :
    pmRemRepKernel p₀ κ T_π x {n} =
      pmRepKernel p₀ κ T_π x {n + 1} / pmRepKernel p₀ κ T_π x (Set.Ici 1) := by
  rw [pmRemRepKernel_def]; exact remRepKernel_apply_singleton_of_ne_zero h0 n

/-- Product identity relating `repAcceptProb`, `pmRemRepKernel`, and shifted `pmRepKernel` atoms. -/
theorem ofReal_repAcceptProb_mul_pmRemRepKernel_singleton (p₀ : X → ℝ) (κ : ℝ)
    (T_π : Kernel X ℝ) [IsMarkovKernel T_π] (x : X) (n : ℕ) :
    ENNReal.ofReal (repAcceptProb (pmRepKernel p₀ κ T_π) x) * pmRemRepKernel p₀ κ T_π x {n} =
      pmRepKernel p₀ κ T_π x {n + 1} := by
  rw [pmRemRepKernel_def]; exact ofReal_repAcceptProb_mul_remRepKernel_singleton _ x n

/-- Lebesgue integral formula for `pmRemRepKernel p₀ κ T_π x` when positive acceptance holds. -/
theorem lintegral_pmRemRepKernel_of_ne_zero {p₀ : X → ℝ} {κ : ℝ} {T_π : Kernel X ℝ}
    [IsMarkovKernel T_π] {x : X} (h0 : pmRepKernel p₀ κ T_π x (Set.Ici 1) ≠ 0) (f : ℕ → ℝ≥0∞) :
    ∫⁻ n : ℕ, f n ∂(pmRemRepKernel p₀ κ T_π x) =
      (∑' n : ℕ, f n * pmRepKernel p₀ κ T_π x {n + 1}) / pmRepKernel p₀ κ T_π x (Set.Ici 1) := by
  rw [lintegral_countable' f, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun n ↦ ?_
  rw [pmRemRepKernel_apply_singleton_of_ne_zero h0 n, div_eq_mul_inv, mul_assoc]

/-- **Unbiasedness of the pseudo-marginal replica kernel**: if `p₀` is measurable and strictly
positive everywhere, `0 ≤ κ`, and `T_π` is an unbiased density-estimator kernel for `p`, then
`pmRepKernel p₀ κ T_π` satisfies `IsUnbiasedRepKernel` with weight `x ↦ κ * p x / p₀ x`. -/
theorem isUnbiasedRepKernel_pmRepKernel {p₀ p : X → ℝ} (hp₀ : Measurable p₀)
    (hp₀_pos : ∀ x, 0 < p₀ x) {κ : ℝ} (hκ : 0 ≤ κ) {T_π : Kernel X ℝ}
    (hT : IsUnbiasedDensityKernel T_π p) :
    IsUnbiasedRepKernel (pmRepKernel p₀ κ T_π) (fun x ↦ κ * p x / p₀ x) := by
  have : IsMarkovKernel T_π := hT.isMarkovKernel
  rw [isUnbiasedRepKernel_iff]
  refine ⟨inferInstance,
    fun x ↦ div_nonneg (mul_nonneg hκ (hT.nonneg x)) (hp₀_pos x).le, fun x ↦ ?_⟩
  rw [lintegral_pmRepKernel]
  have hae : (fun w : ℝ ↦ ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂pmPlugInKernel p₀ κ (x, w)) =ᵐ[T_π x]
      fun w ↦ ENNReal.ofReal (κ / p₀ x) * ENNReal.ofReal w := by
    filter_upwards [hT.ae_nonneg x] with w hw
    rw [lintegral_natCast_pmPlugInKernel hp₀ hκ hw (hp₀_pos x),
      show κ * w / p₀ x = (κ / p₀ x) * w by ring,
      ENNReal.ofReal_mul (div_nonneg hκ (hp₀_pos x).le)]
  rw [lintegral_congr_ae hae, lintegral_const_mul _ ENNReal.measurable_ofReal,
    hT.lintegral_ofReal_eq x, ← ENNReal.ofReal_mul (div_nonneg hκ (hp₀_pos x).le),
    show (κ / p₀ x) * p x = κ * p x / p₀ x by ring]

/-- Exact measure identity factoring `μ.withDensity (fun x ↦ ENNReal.ofReal (p x))` through
`μ.withDensity (fun x ↦ ENNReal.ofReal (p₀ x))` when `p₀` is strictly positive everywhere. -/
theorem withDensity_eq_withDensity_div (μ : Measure X) {p p₀ : X → ℝ} (hp : Measurable p)
    (hp₀ : Measurable p₀) (hp₀_pos : ∀ x, 0 < p₀ x) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (p x)) =
      (μ.withDensity (fun x ↦ ENNReal.ofReal (p₀ x))).withDensity
        (fun x ↦ ENNReal.ofReal (p x / p₀ x)) := by
  rw [← withDensity_mul μ (f := fun x ↦ ENNReal.ofReal (p₀ x))
    (g := fun x ↦ ENNReal.ofReal (p x / p₀ x))
    (ENNReal.measurable_ofReal.comp hp₀) (ENNReal.measurable_ofReal.comp (hp.div hp₀))]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hp₀_pos x).le, mul_div_cancel₀ (p x) (hp₀_pos x).ne']

/-- When `p₀` is measurable and strictly positive everywhere and `p` is measurable,
`μ.withDensity (fun x ↦ ENNReal.ofReal (p x)) ≪ μ.withDensity (fun x ↦ ENNReal.ofReal (p₀ x))`. -/
theorem absolutelyContinuous_withDensity_of_pos (μ : Measure X) {p p₀ : X → ℝ}
    (hp : Measurable p) (hp₀ : Measurable p₀) (hp₀_pos : ∀ x, 0 < p₀ x) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (p x)) ≪
      μ.withDensity (fun x ↦ ENNReal.ofReal (p₀ x)) := by
  rw [withDensity_eq_withDensity_div μ hp hp₀ hp₀_pos]
  exact withDensity_absolutelyContinuous _ _

/-- Almost-everywhere agreement `(fun x ↦ κ * p x / p₀ x) =ᵐ[π₀] imcWeight π π₀ κ` for density
measures `π` and `π₀` with respect to `μ` when `p₀ > 0` and `p ≥ 0`. -/
theorem imcWeight_withDensity_ae_eq (μ : Measure X) [SigmaFinite μ] {p p₀ : X → ℝ}
    (hp : Measurable p) (hp_nn : ∀ x, 0 ≤ p x) (hp₀ : Measurable p₀) (hp₀_pos : ∀ x, 0 < p₀ x)
    (κ : ℝ) :
    (fun x ↦ κ * p x / p₀ x) =ᵐ[μ.withDensity (fun x ↦ ENNReal.ofReal (p₀ x))]
      imcWeight (μ.withDensity (fun x ↦ ENNReal.ofReal (p x)))
        (μ.withDensity (fun x ↦ ENNReal.ofReal (p₀ x))) κ := by
  have hrn : (μ.withDensity (fun x ↦ ENNReal.ofReal (p x))).rnDeriv
      (μ.withDensity (fun x ↦ ENNReal.ofReal (p₀ x))) =ᵐ[
        μ.withDensity (fun x ↦ ENNReal.ofReal (p₀ x))] fun x ↦ ENNReal.ofReal (p x / p₀ x) := by
    conv_lhs => rw [withDensity_eq_withDensity_div μ hp hp₀ hp₀_pos]
    exact Measure.rnDeriv_withDensity _ (ENNReal.measurable_ofReal.comp (hp.div hp₀))
  filter_upwards [hrn] with x hx
  rw [imcWeight_apply, hx, ENNReal.toReal_ofReal (div_nonneg (hp_nn x) (hp₀_pos x).le),
    mul_div_assoc]

/-- Under `IsUnbiasedDensityKernel T_π p` and density measures `π, π₀` with respect to `μ`,
`imcInvariantMeasure π₀ (pmRepKernel p₀ κ T_π) κ` is a probability measure for `0 < κ`. -/
theorem isProbabilityMeasure_imcInvariantMeasure_pmRepKernel (μ : Measure X) [SigmaFinite μ]
    {p p₀ : X → ℝ} (hp₀ : Measurable p₀) (hp₀_pos : ∀ x, 0 < p₀ x) {κ : ℝ} (hκ : 0 < κ)
    {T_π : Kernel X ℝ} (hT : IsUnbiasedDensityKernel T_π p)
    [IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (p x)))] :
    IsProbabilityMeasure (imcInvariantMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
      (pmRepKernel p₀ κ T_π) κ) :=
  isProbabilityMeasure_imcInvariantMeasure
    (absolutelyContinuous_withDensity_of_pos μ hT.measurable_density hp₀ hp₀_pos) hκ
    (imcWeight_withDensity_ae_eq μ hT.measurable_density hT.nonneg hp₀ hp₀_pos κ)
    (isUnbiasedRepKernel_pmRepKernel hp₀ hp₀_pos hκ.le hT)

/-- Invariance of `imcInvariantMeasure` under `imcKernel Q (pmRepKernel p₀ κ T_π)`. -/
theorem invariant_imcKernel_pmRepKernel {π₀ : Measure X} [IsFiniteMeasure π₀]
    {Q : Kernel X X} [IsMarkovKernel Q] (hQ : Q.Invariant π₀) (p₀ : X → ℝ) (κ : ℝ)
    (T_π : Kernel X ℝ) [IsMarkovKernel T_π] :
    (imcKernel Q (pmRepKernel p₀ κ T_π)).Invariant
      (imcInvariantMeasure π₀ (pmRepKernel p₀ κ T_π) κ) :=
  invariant_imcKernel_imcInvariantMeasure hQ κ

/-- First-marginal exactness and stationarity for the pseudo-marginal extended IMC. -/
theorem map_fst_imcInvariantMeasure_pmRepKernel (μ : Measure X) [SigmaFinite μ]
    {p p₀ : X → ℝ} (hp₀ : Measurable p₀) (hp₀_pos : ∀ x, 0 < p₀ x) {κ : ℝ} (hκ : 0 < κ)
    {T_π : Kernel X ℝ} (hT : IsUnbiasedDensityKernel T_π p)
    [IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (p x)))]
    [IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))]
    {Q : Kernel X X} [IsMarkovKernel Q]
    (hQ : Q.Invariant (μ.withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))) :
    let barPi := imcInvariantMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
      (pmRepKernel p₀ κ T_π) κ
    IsProbabilityMeasure barPi ∧
      (imcKernel Q (pmRepKernel p₀ κ T_π)).Invariant barPi ∧
      barPi.map Prod.fst = μ.withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
  have : IsMarkovKernel T_π := hT.isMarkovKernel
  exact ⟨isProbabilityMeasure_imcInvariantMeasure_pmRepKernel μ hp₀ hp₀_pos hκ hT,
    invariant_imcKernel_pmRepKernel hQ p₀ κ T_π,
    map_fst_imcInvariantMeasure
      (absolutelyContinuous_withDensity_of_pos μ hT.measurable_density hp₀ hp₀_pos) hκ
      (imcWeight_withDensity_ae_eq μ hT.measurable_density hT.nonneg hp₀ hp₀_pos κ)
      (isUnbiasedRepKernel_pmRepKernel hp₀ hp₀_pos hκ.le hT)⟩

/-- **Bounded-estimator exponential moment bound**: if `0 ≤ B` uniformly bounds `κ * w / p₀ x`
almost everywhere under `T_π x` for all `x : X`, then for every `β₀ > 1`,
`∫⁻ n, ENNReal.ofReal (β₀ ^ n) ∂(pmRepKernel p₀ κ T_π x) ≤ ENNReal.ofReal (β₀ ^ (⌊B⌋₊ + 1))`. -/
theorem lintegral_ofReal_pow_pmRepKernel_le {p₀ : X → ℝ} {κ : ℝ} {T_π : Kernel X ℝ}
    [IsMarkovKernel T_π] {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ x, ∀ᵐ w ∂(T_π x), κ * w / p₀ x ≤ B) {β₀ : ℝ} (hβ₀ : 1 < β₀) (x : X) :
    ∫⁻ n : ℕ, ENNReal.ofReal (β₀ ^ n) ∂(pmRepKernel p₀ κ T_π x) ≤
      ENNReal.ofReal (β₀ ^ (⌊B⌋₊ + 1)) := by
  rw [lintegral_pmRepKernel]
  have hβ₁ : 1 ≤ β₀ := hβ₀.le
  have hae : ∀ᵐ w ∂(T_π x),
      (∫⁻ n : ℕ, ENNReal.ofReal (β₀ ^ n) ∂pmPlugInKernel p₀ κ (x, w)) ≤
        ENNReal.ofReal (β₀ ^ (⌊B⌋₊ + 1)) := by
    filter_upwards [hbdd x] with w hw
    by_cases hp₀ : Measurable p₀
    · rw [pmPlugInKernel_apply_of_measurable hp₀, lintegral_shiftedBernoulliNatMeasure]
      set ρ := max 0 (κ * w / p₀ x)
      have hfl : ⌊ρ⌋₊ ≤ ⌊B⌋₊ := Nat.floor_mono (max_le hB hw)
      have hp0 : ENNReal.ofReal (β₀ ^ ⌊ρ⌋₊) ≤ ENNReal.ofReal (β₀ ^ (⌊B⌋₊ + 1)) :=
        ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hβ₁ (hfl.trans (Nat.le_succ _)))
      have hp1 : ENNReal.ofReal (β₀ ^ (⌊ρ⌋₊ + 1)) ≤ ENNReal.ofReal (β₀ ^ (⌊B⌋₊ + 1)) :=
        ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hβ₁ (Nat.add_le_add_right hfl 1))
      calc ENNReal.ofReal (1 - Int.fract ρ) * ENNReal.ofReal (β₀ ^ ⌊ρ⌋₊) +
            ENNReal.ofReal (Int.fract ρ) * ENNReal.ofReal (β₀ ^ (⌊ρ⌋₊ + 1))
        _ ≤ ENNReal.ofReal (1 - Int.fract ρ) * ENNReal.ofReal (β₀ ^ (⌊B⌋₊ + 1)) +
              ENNReal.ofReal (Int.fract ρ) * ENNReal.ofReal (β₀ ^ (⌊B⌋₊ + 1)) := by gcongr
        _ = (ENNReal.ofReal (1 - Int.fract ρ) + ENNReal.ofReal (Int.fract ρ)) *
              ENNReal.ofReal (β₀ ^ (⌊B⌋₊ + 1)) := (add_mul _ _ _).symm
        _ = ENNReal.ofReal (β₀ ^ (⌊B⌋₊ + 1)) := by
            rw [← ENNReal.ofReal_add (sub_nonneg.mpr (Int.fract_lt_one ρ).le)
              (Int.fract_nonneg ρ), sub_add_cancel, ENNReal.ofReal_one, one_mul]
    · rw [pmPlugInKernel_of_not_measurable hp₀, Kernel.const_apply, lintegral_dirac, pow_zero]
      exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hβ₁)
  exact (lintegral_mono_ae hae).trans_eq (by simp)

/-- Existential form of the bounded-estimator exponential moment bound. -/
theorem exists_lintegral_ofReal_pow_pmRepKernel_le {p₀ : X → ℝ} {κ : ℝ} {T_π : Kernel X ℝ}
    [IsMarkovKernel T_π] (hbdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ∀ᵐ w ∂(T_π x), κ * w / p₀ x ≤ B)
    {β₀ : ℝ} (hβ₀ : 1 < β₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      ∫⁻ n : ℕ, ENNReal.ofReal (β₀ ^ n) ∂(pmRepKernel p₀ κ T_π x) ≤
        ENNReal.ofReal (β₀ ^ (⌊B⌋₊ + 1)) := by
  obtain ⟨B, hB, hBw⟩ := hbdd
  exact ⟨B, hB, lintegral_ofReal_pow_pmRepKernel_le hB hBw hβ₀⟩

end PseudoMarginalWithinIMC

/-! ### 2. Variance Decomposition of `pmRepKernel` -/

section PseudoMarginalVariance

variable {X : Type*} [MeasurableSpace X]

private lemma integrable_fract_profile (μ : Measure ℝ) [IsFiniteMeasure μ] (c : ℝ) :
    Integrable (fun w : ℝ ↦ Int.fract (c * w) * (1 - Int.fract (c * w))) μ := by
  have hm : Measurable fun w : ℝ ↦ Int.fract (c * w) * (1 - Int.fract (c * w)) :=
    (measurable_fract.comp (measurable_const.mul measurable_id)).mul
      (measurable_const.sub (measurable_fract.comp (measurable_const.mul measurable_id)))
  exact (integrable_const (1 / 4 : ℝ)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (fract_mul_one_sub_fract_nonneg (c * w))]
      exact fract_mul_one_sub_fract_le_one_fourth (c * w))

private lemma lintegral_ofReal_sq_pmRepKernel {p₀ p : X → ℝ} (hp₀ : Measurable p₀)
    (hp₀_pos : ∀ x, 0 < p₀ x) {κ : ℝ} (hκ : 0 ≤ κ) {T_π : Kernel X ℝ}
    (hT : IsUnbiasedDensityKernel T_π p) {x : X} (hLp : MemLp id 2 (T_π x)) :
    ∫⁻ n : ℕ, ENNReal.ofReal ((n : ℝ) ^ 2) ∂(pmRepKernel p₀ κ T_π x) =
      ENNReal.ofReal
        ((κ / p₀ x) ^ 2 * (∫ w : ℝ, w ^ 2 ∂(T_π x)) +
          ∫ w : ℝ, Int.fract (κ * w / p₀ x) * (1 - Int.fract (κ * w / p₀ x)) ∂(T_π x)) := by
  have : IsMarkovKernel T_π := hT.isMarkovKernel
  let c := κ / p₀ x
  let g : ℝ → ℝ := fun w ↦ Int.fract (κ * w / p₀ x) * (1 - Int.fract (κ * w / p₀ x))
  have hg_eq : g = fun w ↦ Int.fract (c * w) * (1 - Int.fract (c * w)) :=
    funext fun w ↦ by simp only [g, c, mul_div_right_comm]
  have hg_int : Integrable g (T_π x) := hg_eq ▸ integrable_fract_profile (T_π x) c
  have hsq_int : Integrable (fun w : ℝ ↦ c ^ 2 * w ^ 2) (T_π x) :=
    hLp.integrable_sq.const_mul (c ^ 2)
  have hsum_int : Integrable (fun w : ℝ ↦ c ^ 2 * w ^ 2 + g w) (T_π x) := hsq_int.add hg_int
  rw [lintegral_pmRepKernel]
  have hae : (fun w : ℝ ↦ ∫⁻ n : ℕ, ENNReal.ofReal ((n : ℝ) ^ 2) ∂pmPlugInKernel p₀ κ (x, w)) =ᵐ[
        T_π x]
      fun w ↦ ENNReal.ofReal (c ^ 2 * w ^ 2 + g w) := by
    filter_upwards [hT.ae_nonneg x] with w hw
    have hcw : 0 ≤ κ * w / p₀ x := div_nonneg (mul_nonneg hκ hw) (hp₀_pos x).le
    rw [pmPlugInKernel_apply hp₀ hκ hw (hp₀_pos x),
      ← ofReal_integral_eq_lintegral_ofReal
        (integrable_shiftedBernoulliNatMeasure _ _) (ae_of_all _ fun n ↦ sq_nonneg (n : ℝ)),
      integral_sq_natCast_shiftedBernoulliNatMeasure hcw]
    congr 1; dsimp only [c, g]; ring
  rw [lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal hsum_int
      (ae_of_all _ fun w ↦ add_nonneg (mul_nonneg (sq_nonneg c) (sq_nonneg w))
        (fract_mul_one_sub_fract_nonneg _)),
    integral_add hsq_int hg_int, integral_const_mul]

/-- Square-integrability `MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (pmRepKernel p₀ κ T_π x)` of the
pseudo-marginal replica count whenever `MemLp id 2 (T_π x)`. -/
theorem memLp_natCast_pmRepKernel {p₀ p : X → ℝ} (hp₀ : Measurable p₀)
    (hp₀_pos : ∀ x, 0 < p₀ x) {κ : ℝ} (hκ : 0 ≤ κ) {T_π : Kernel X ℝ}
    (hT : IsUnbiasedDensityKernel T_π p) {x : X} (hLp : MemLp id 2 (T_π x)) :
    MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (pmRepKernel p₀ κ T_π x) := by
  have : IsMarkovKernel T_π := hT.isMarkovKernel
  rw [memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable]
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  have heq : (fun n : ℕ ↦ ‖(n : ℝ) ^ 2‖ₑ) = fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ 2) :=
    funext fun n ↦ Real.eNorm_of_nonneg (sq_nonneg (n : ℝ))
  rw [heq, lintegral_ofReal_sq_pmRepKernel hp₀ hp₀_pos hκ hT hLp]
  exact ENNReal.ofReal_lt_top

/-- Bochner expectation of `pmRepKernel p₀ κ T_π x` under `IsUnbiasedDensityKernel T_π p`. -/
theorem integral_natCast_pmRepKernel {p₀ p : X → ℝ} (hp₀ : Measurable p₀)
    (hp₀_pos : ∀ x, 0 < p₀ x) {κ : ℝ} (hκ : 0 ≤ κ) {T_π : Kernel X ℝ}
    (hT : IsUnbiasedDensityKernel T_π p) (x : X) :
    ∫ n : ℕ, (n : ℝ) ∂(pmRepKernel p₀ κ T_π x) = κ * p x / p₀ x := by
  have hunb := isUnbiasedRepKernel_pmRepKernel hp₀ hp₀_pos hκ hT
  have : IsMarkovKernel T_π := hT.isMarkovKernel
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun n : ℕ ↦ Nat.cast_nonneg n)
    (measurable_of_countable _).aestronglyMeasurable]
  have hcast : (fun n : ℕ ↦ ENNReal.ofReal (n : ℝ)) = fun n : ℕ ↦ (n : ℝ≥0∞) :=
    funext fun n ↦ ENNReal.ofReal_natCast n
  rw [hcast, hunb.lintegral_eq x, ENNReal.toReal_ofReal (hunb.nonneg x)]

/-- **Law-of-total-variance decomposition for `pmRepKernel`**: when `T_π` is an unbiased density
kernel for `p` with `MemLp id 2 (T_π x)`, the variance of `pmRepKernel p₀ κ T_π x` splits into
`(κ / p₀ x) ^ 2 * variance id (T_π x)` plus the expected fractional-part profile under `T_π x`. -/
theorem variance_natCast_pmRepKernel {p₀ p : X → ℝ} (hp₀ : Measurable p₀)
    (hp₀_pos : ∀ x, 0 < p₀ x) {κ : ℝ} (hκ : 0 ≤ κ) {T_π : Kernel X ℝ}
    (hT : IsUnbiasedDensityKernel T_π p) {x : X} (hLp : MemLp id 2 (T_π x)) :
    variance (fun n : ℕ ↦ (n : ℝ)) (pmRepKernel p₀ κ T_π x) =
      (κ / p₀ x) ^ 2 * variance id (T_π x) +
        ∫ w : ℝ, Int.fract (κ * w / p₀ x) * (1 - Int.fract (κ * w / p₀ x)) ∂(T_π x) := by
  have : IsMarkovKernel T_π := hT.isMarkovKernel
  rw [variance_eq_sub (memLp_natCast_pmRepKernel hp₀ hp₀_pos hκ hT hLp)]
  have h2nd : ∫ n : ℕ, (n : ℝ) ^ 2 ∂(pmRepKernel p₀ κ T_π x) =
      (κ / p₀ x) ^ 2 * (∫ w : ℝ, w ^ 2 ∂(T_π x)) +
        ∫ w : ℝ, Int.fract (κ * w / p₀ x) * (1 - Int.fract (κ * w / p₀ x)) ∂(T_π x) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun n : ℕ ↦ sq_nonneg (n : ℝ))
        (measurable_of_countable _).aestronglyMeasurable,
      lintegral_ofReal_sq_pmRepKernel hp₀ hp₀_pos hκ hT hLp,
      ENNReal.toReal_ofReal (add_nonneg
        (mul_nonneg (sq_nonneg _) (integral_nonneg fun w ↦ sq_nonneg w))
        (integral_nonneg fun w ↦ fract_mul_one_sub_fract_nonneg _))]
  have hvarW : variance id (T_π x) = (∫ w : ℝ, w ^ 2 ∂(T_π x)) - p x ^ 2 := by
    rw [variance_eq_sub hLp]; simp only [Pi.pow_apply, id_eq, hT.integral_id_eq x]
  change (∫ n : ℕ, (n : ℝ) ^ 2 ∂(pmRepKernel p₀ κ T_π x)) -
      (∫ n : ℕ, (n : ℝ) ∂(pmRepKernel p₀ κ T_π x)) ^ 2 = _
  rw [h2nd, integral_natCast_pmRepKernel hp₀ hp₀_pos hκ hT x, hvarW]
  ring

/-- **Variance upper bound for `pmRepKernel`**: bounding the fractional-part profile by `1 / 4`
gives `variance ≤ (κ / p₀ x) ^ 2 * variance id (T_π x) + 1 / 4`. -/
theorem variance_natCast_pmRepKernel_le {p₀ p : X → ℝ} (hp₀ : Measurable p₀)
    (hp₀_pos : ∀ x, 0 < p₀ x) {κ : ℝ} (hκ : 0 ≤ κ) {T_π : Kernel X ℝ}
    (hT : IsUnbiasedDensityKernel T_π p) {x : X} (hLp : MemLp id 2 (T_π x)) :
    variance (fun n : ℕ ↦ (n : ℝ)) (pmRepKernel p₀ κ T_π x) ≤
      (κ / p₀ x) ^ 2 * variance id (T_π x) + 1 / 4 := by
  have : IsMarkovKernel T_π := hT.isMarkovKernel
  rw [variance_natCast_pmRepKernel hp₀ hp₀_pos hκ hT hLp]
  have hg_eq : (fun w : ℝ ↦ Int.fract (κ * w / p₀ x) * (1 - Int.fract (κ * w / p₀ x))) =
      fun w ↦ Int.fract ((κ / p₀ x) * w) * (1 - Int.fract ((κ / p₀ x) * w)) :=
    funext fun w ↦ by simp only [mul_div_right_comm]
  have hg_int : Integrable
      (fun w : ℝ ↦ Int.fract (κ * w / p₀ x) * (1 - Int.fract (κ * w / p₀ x))) (T_π x) :=
    hg_eq ▸ integrable_fract_profile (T_π x) (κ / p₀ x)
  have hle : (∫ w : ℝ, Int.fract (κ * w / p₀ x) * (1 - Int.fract (κ * w / p₀ x)) ∂(T_π x)) ≤
      1 / 4 :=
    (integral_mono hg_int (integrable_const _) fun _ ↦
      fract_mul_one_sub_fract_le_one_fourth _).trans_eq (by simp)
  linarith

/-- Deterministic specialization of `pmRepKernel` when `T_π x = Measure.dirac (p x)`. -/
theorem pmRepKernel_of_dirac {p₀ p : X → ℝ} (hp₀ : Measurable p₀) {κ : ℝ} (hκ : 0 ≤ κ)
    {T_π : Kernel X ℝ} [IsSFiniteKernel T_π] {x : X} (hx : 0 < p₀ x) (hp_nn : 0 ≤ p x)
    (hdirac : T_π x = Measure.dirac (p x)) :
    pmRepKernel p₀ κ T_π x = shiftedBernoulliNatMeasure (κ * p x / p₀ x) := by
  ext s _
  have hm : Measurable fun w : ℝ ↦ pmPlugInKernel p₀ κ (x, w) s :=
    ((pmPlugInKernel p₀ κ).measurable_coe MeasurableSet.of_discrete).comp
      (measurable_const.prodMk measurable_id)
  rw [pmRepKernel_apply, hdirac, lintegral_dirac' (f := fun w ↦ pmPlugInKernel p₀ κ (x, w) s)
    (p x) hm, pmPlugInKernel_apply hp₀ hκ hp_nn hx]

/-- Deterministic specialization of the variance of `pmRepKernel` when `T_π x = dirac (p x)`. -/
theorem variance_natCast_pmRepKernel_of_dirac {p₀ p : X → ℝ} (hp₀ : Measurable p₀) {κ : ℝ}
    (hκ : 0 ≤ κ) {T_π : Kernel X ℝ} [IsSFiniteKernel T_π] {x : X} (hx : 0 < p₀ x)
    (hp_nn : 0 ≤ p x) (hdirac : T_π x = Measure.dirac (p x)) :
    variance (fun n : ℕ ↦ (n : ℝ)) (pmRepKernel p₀ κ T_π x) =
      Int.fract (κ * p x / p₀ x) * (1 - Int.fract (κ * p x / p₀ x)) := by
  rw [pmRepKernel_of_dirac hp₀ hκ hx hp_nn hdirac, variance_natCast_shiftedBernoulliNatMeasure]

end PseudoMarginalVariance

/-! ### 3. Fully Pseudo-Marginal IMC -/

section FullyPseudoMarginalIMC

variable {X : Type*} [MeasurableSpace X]

/-- Extended instrumental measure `Π̃(dx du dv) = μ(dx) T_π₀(x, du) u T_π(x, dv)` on `X × ℝ × ℝ`. -/
noncomputable def fullPmInstMeasure (μ : Measure X) (T_π₀ T_π : Kernel X ℝ) :
    Measure (X × ℝ × ℝ) :=
  (μ.compProd (T_π₀ ×ₖ T_π)).withDensity (fun xuv ↦ ENNReal.ofReal xuv.2.1)

theorem fullPmInstMeasure_def (μ : Measure X) (T_π₀ T_π : Kernel X ℝ) :
    fullPmInstMeasure μ T_π₀ T_π =
      (μ.compProd (T_π₀ ×ₖ T_π)).withDensity (fun xuv ↦ ENNReal.ofReal xuv.2.1) := by rfl

/-- Extended target measure `Π(dx du dv) = μ(dx) T_π₀(x, du) T_π(x, dv) v` on `X × ℝ × ℝ`. -/
noncomputable def fullPmTargetMeasure (μ : Measure X) (T_π₀ T_π : Kernel X ℝ) :
    Measure (X × ℝ × ℝ) :=
  (μ.compProd (T_π₀ ×ₖ T_π)).withDensity (fun xuv ↦ ENNReal.ofReal xuv.2.2)

theorem fullPmTargetMeasure_def (μ : Measure X) (T_π₀ T_π : Kernel X ℝ) :
    fullPmTargetMeasure μ T_π₀ T_π =
      (μ.compProd (T_π₀ ×ₖ T_π)).withDensity (fun xuv ↦ ENNReal.ofReal xuv.2.2) := by rfl

/-- Iterated Lebesgue integral formula for `fullPmInstMeasure μ T_π₀ T_π`. -/
theorem lintegral_fullPmInstMeasure (μ : Measure X) [SFinite μ] (T_π₀ T_π : Kernel X ℝ)
    [IsSFiniteKernel T_π₀] [IsSFiniteKernel T_π] {f : X × ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ xuv, f xuv ∂(fullPmInstMeasure μ T_π₀ T_π) =
      ∫⁻ x, ∫⁻ u, ENNReal.ofReal u * (∫⁻ v, f (x, u, v) ∂(T_π x)) ∂(T_π₀ x) ∂μ := by
  have hm_u : Measurable fun xuv : X × ℝ × ℝ ↦ ENNReal.ofReal xuv.2.1 :=
    ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_snd)
  have hm_prod : Measurable fun xuv : X × ℝ × ℝ ↦ ENNReal.ofReal xuv.2.1 * f xuv := hm_u.mul hf
  rw [fullPmInstMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hm_u hf]
  simp only [Pi.mul_apply]
  rw [Measure.lintegral_compProd hm_prod]
  refine lintegral_congr fun x ↦ ?_
  have hm_sec : Measurable fun uv : ℝ × ℝ ↦ ENNReal.ofReal uv.1 * f (x, uv) :=
    hm_prod.comp (measurable_const.prodMk measurable_id)
  rw [Kernel.prod_apply, lintegral_prod _ hm_sec.aemeasurable]
  refine lintegral_congr fun u ↦ ?_
  dsimp only
  exact lintegral_const_mul (ENNReal.ofReal u)
    (hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))

/-- Iterated Lebesgue integral formula for `fullPmTargetMeasure μ T_π₀ T_π`. -/
theorem lintegral_fullPmTargetMeasure (μ : Measure X) [SFinite μ] (T_π₀ T_π : Kernel X ℝ)
    [IsSFiniteKernel T_π₀] [IsSFiniteKernel T_π] {f : X × ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ xuv, f xuv ∂(fullPmTargetMeasure μ T_π₀ T_π) =
      ∫⁻ x, ∫⁻ u, ∫⁻ v, ENNReal.ofReal v * f (x, u, v) ∂(T_π x) ∂(T_π₀ x) ∂μ := by
  have hm_v : Measurable fun xuv : X × ℝ × ℝ ↦ ENNReal.ofReal xuv.2.2 :=
    ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_snd)
  have hm_prod : Measurable fun xuv : X × ℝ × ℝ ↦ ENNReal.ofReal xuv.2.2 * f xuv := hm_v.mul hf
  rw [fullPmTargetMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hm_v hf]
  simp only [Pi.mul_apply]
  rw [Measure.lintegral_compProd hm_prod]
  refine lintegral_congr fun x ↦ ?_
  have hm_sec : Measurable fun uv : ℝ × ℝ ↦ ENNReal.ofReal uv.2 * f (x, uv) :=
    hm_prod.comp (measurable_const.prodMk measurable_id)
  rw [Kernel.prod_apply, lintegral_prod _ hm_sec.aemeasurable]

/-- Exact `X`-marginal of `fullPmInstMeasure μ T_π₀ T_π`. -/
theorem map_fst_fullPmInstMeasure (μ : Measure X) [SFinite μ] {T_π₀ : Kernel X ℝ} {p₀ : X → ℝ}
    (hT₀ : IsUnbiasedDensityKernel T_π₀ p₀) (T_π : Kernel X ℝ) [IsMarkovKernel T_π] :
    (fullPmInstMeasure μ T_π₀ T_π).map Prod.fst =
      μ.withDensity (fun x ↦ ENNReal.ofReal (p₀ x)) := by
  have : IsMarkovKernel T_π₀ := hT₀.isMarkovKernel
  ext A hA
  rw [Measure.map_apply measurable_fst hA, ← lintegral_indicator_one (measurable_fst hA),
    lintegral_fullPmInstMeasure μ T_π₀ T_π (measurable_one.indicator (measurable_fst hA)),
    withDensity_apply _ hA, ← lintegral_indicator hA]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · have hpt : ∀ u v : ℝ, (Prod.fst ⁻¹' A).indicator (1 : X × ℝ × ℝ → ℝ≥0∞) (x, u, v) = 1 :=
      fun _ _ ↦ indicator_of_mem (show (x, _, _) ∈ Prod.fst ⁻¹' A from hx) _
    simp_rw [hpt, lintegral_const, measure_univ, one_mul, mul_one]
    rw [indicator_of_mem hx, hT₀.lintegral_ofReal_eq x]
  · have hpt : ∀ u v : ℝ, (Prod.fst ⁻¹' A).indicator (1 : X × ℝ × ℝ → ℝ≥0∞) (x, u, v) = 0 :=
      fun _ _ ↦ indicator_of_notMem (show (x, _, _) ∉ Prod.fst ⁻¹' A from hx) _
    simp_rw [hpt]; simp [hx]

/-- Exact `X`-marginal of `fullPmTargetMeasure μ T_π₀ T_π`. -/
theorem map_fst_fullPmTargetMeasure (μ : Measure X) [SFinite μ] (T_π₀ : Kernel X ℝ)
    [IsMarkovKernel T_π₀] {T_π : Kernel X ℝ} {p : X → ℝ} (hT : IsUnbiasedDensityKernel T_π p) :
    (fullPmTargetMeasure μ T_π₀ T_π).map Prod.fst =
      μ.withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
  have : IsMarkovKernel T_π := hT.isMarkovKernel
  ext A hA
  rw [Measure.map_apply measurable_fst hA, ← lintegral_indicator_one (measurable_fst hA),
    lintegral_fullPmTargetMeasure μ T_π₀ T_π (measurable_one.indicator (measurable_fst hA)),
    withDensity_apply _ hA, ← lintegral_indicator hA]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · have hpt : ∀ u v : ℝ, (Prod.fst ⁻¹' A).indicator (1 : X × ℝ × ℝ → ℝ≥0∞) (x, u, v) = 1 :=
      fun _ _ ↦ indicator_of_mem (show (x, _, _) ∈ Prod.fst ⁻¹' A from hx) _
    simp_rw [hpt, mul_one, hT.lintegral_ofReal_eq x, lintegral_const, measure_univ, mul_one]
    rw [indicator_of_mem hx]
  · have hpt : ∀ u v : ℝ, (Prod.fst ⁻¹' A).indicator (1 : X × ℝ × ℝ → ℝ≥0∞) (x, u, v) = 0 :=
      fun _ _ ↦ indicator_of_notMem (show (x, _, _) ∉ Prod.fst ⁻¹' A from hx) _
    simp_rw [hpt]; simp [hx]

/-- `fullPmInstMeasure μ T_π₀ T_π` is a probability measure whenever its `X`-marginal is. -/
theorem isProbabilityMeasure_fullPmInstMeasure (μ : Measure X) [SFinite μ] {T_π₀ : Kernel X ℝ}
    {p₀ : X → ℝ} (hT₀ : IsUnbiasedDensityKernel T_π₀ p₀) (T_π : Kernel X ℝ) [IsMarkovKernel T_π]
    [IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))] :
    IsProbabilityMeasure (fullPmInstMeasure μ T_π₀ T_π) := by
  have hmap := congrArg (fun ν : Measure X ↦ ν Set.univ) (map_fst_fullPmInstMeasure μ hT₀ T_π)
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at hmap
  exact ⟨hmap.trans measure_univ⟩

/-- `fullPmTargetMeasure μ T_π₀ T_π` is a probability measure whenever its `X`-marginal is. -/
theorem isProbabilityMeasure_fullPmTargetMeasure (μ : Measure X) [SFinite μ] (T_π₀ : Kernel X ℝ)
    [IsMarkovKernel T_π₀] {T_π : Kernel X ℝ} {p : X → ℝ} (hT : IsUnbiasedDensityKernel T_π p)
    [IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (p x)))] :
    IsProbabilityMeasure (fullPmTargetMeasure μ T_π₀ T_π) := by
  have hmap := congrArg (fun ν : Measure X ↦ ν Set.univ) (map_fst_fullPmTargetMeasure μ T_π₀ hT)
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at hmap
  exact ⟨hmap.trans measure_univ⟩

private lemma sigmaFinite_compProd_of_isMarkovKernel (μ : Measure X) [SigmaFinite μ]
    {Y : Type*} [MeasurableSpace Y] (K : Kernel X Y) [IsMarkovKernel K] :
    SigmaFinite (μ.compProd K) :=
  ⟨⟨{ set := fun n ↦ spanningSets μ n ×ˢ Set.univ
      set_mem := fun _ ↦ trivial
      finite := fun n ↦ by
        rw [Measure.compProd_apply_prod (measurableSet_spanningSets μ n) MeasurableSet.univ]
        simp [measure_spanningSets_lt_top μ n]
      spanning := by
        ext ⟨x, _⟩; simp only [mem_iUnion, mem_prod, mem_univ, and_true, iff_true]
        exact mem_iUnion.mp (by rw [iUnion_spanningSets μ]; trivial) }⟩⟩

/-- Exact density representation `Π = Π̃.withDensity (fun xuv ↦ ENNReal.ofReal (xuv.2.2 / xuv.2.1))`
when `T_π₀ x` is almost everywhere supported on `(0, ∞)` for all `x : X`. -/
theorem fullPmTargetMeasure_eq_withDensity_fullPmInstMeasure (μ : Measure X)
    (T_π₀ T_π : Kernel X ℝ) [IsSFiniteKernel T_π₀] [IsSFiniteKernel T_π]
    (hu_pos : ∀ x, ∀ᵐ u ∂(T_π₀ x), 0 < u) :
    fullPmTargetMeasure μ T_π₀ T_π =
      (fullPmInstMeasure μ T_π₀ T_π).withDensity
        (fun xuv ↦ ENNReal.ofReal (xuv.2.2 / xuv.2.1)) := by
  have hm_u : Measurable fun xuv : X × ℝ × ℝ ↦ ENNReal.ofReal xuv.2.1 :=
    ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_snd)
  have hm_r : Measurable fun xuv : X × ℝ × ℝ ↦ ENNReal.ofReal (xuv.2.2 / xuv.2.1) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_snd.comp measurable_snd).div (measurable_fst.comp measurable_snd))
  rw [fullPmInstMeasure_def, fullPmTargetMeasure_def,
    ← withDensity_mul (μ.compProd (T_π₀ ×ₖ T_π)) hm_u hm_r]
  have hae_pos : ∀ᵐ xuv ∂(μ.compProd (T_π₀ ×ₖ T_π)), 0 < xuv.2.1 := by
    refine Measure.ae_compProd_of_ae_ae
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd))
      (ae_of_all _ fun x ↦ ?_)
    rw [Kernel.prod_apply, ae_iff,
      show {uv : ℝ × ℝ | ¬ 0 < uv.1} = {u : ℝ | ¬ 0 < u} ×ˢ Set.univ by ext ⟨u, v⟩; simp,
      Measure.prod_prod, ae_iff.mp (hu_pos x), zero_mul]
  refine withDensity_congr_ae ?_
  filter_upwards [hae_pos] with xuv hxuv
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul hxuv.le, mul_div_cancel₀ _ hxuv.ne']

/-- **Absolute continuity in fully pseudo-marginal IMC**: if `∀ x, ∀ᵐ u ∂(T_π₀ x), 0 < u`, then
`fullPmTargetMeasure μ T_π₀ T_π ≪ fullPmInstMeasure μ T_π₀ T_π`. -/
theorem absolutelyContinuous_fullPmTargetMeasure (μ : Measure X) (T_π₀ T_π : Kernel X ℝ)
    [IsSFiniteKernel T_π₀] [IsSFiniteKernel T_π] (hu_pos : ∀ x, ∀ᵐ u ∂(T_π₀ x), 0 < u) :
    fullPmTargetMeasure μ T_π₀ T_π ≪ fullPmInstMeasure μ T_π₀ T_π := by
  rw [fullPmTargetMeasure_eq_withDensity_fullPmInstMeasure μ T_π₀ T_π hu_pos]
  exact withDensity_absolutelyContinuous _ _

/-- **Extended Radon–Nikodym weight for fully pseudo-marginal IMC**: under `SigmaFinite μ` and
Markov kernels `T_π₀, T_π` with `∀ x, ∀ᵐ u ∂(T_π₀ x), 0 < u` and `∀ x, ∀ᵐ v ∂(T_π x), 0 ≤ v`,
`imcWeight` equals `(x, u, v) ↦ κ * v / u` almost everywhere under `fullPmInstMeasure`. -/
theorem imcWeight_fullPmTargetMeasure_ae_eq (μ : Measure X) [SigmaFinite μ]
    (T_π₀ T_π : Kernel X ℝ) [IsMarkovKernel T_π₀] [IsMarkovKernel T_π]
    (hu_pos : ∀ x, ∀ᵐ u ∂(T_π₀ x), 0 < u) (hv_nn : ∀ x, ∀ᵐ v ∂(T_π x), 0 ≤ v) (κ : ℝ) :
    imcWeight (fullPmTargetMeasure μ T_π₀ T_π) (fullPmInstMeasure μ T_π₀ T_π) κ =ᵐ[
        fullPmInstMeasure μ T_π₀ T_π]
      fun xuv ↦ κ * xuv.2.2 / xuv.2.1 := by
  have hsf_base : SigmaFinite (μ.compProd (T_π₀ ×ₖ T_π)) :=
    sigmaFinite_compProd_of_isMarkovKernel μ (T_π₀ ×ₖ T_π)
  have hsf_inst : SigmaFinite (fullPmInstMeasure μ T_π₀ T_π) := by
    rw [fullPmInstMeasure_def]; infer_instance
  have hm_r : Measurable fun xuv : X × ℝ × ℝ ↦ ENNReal.ofReal (xuv.2.2 / xuv.2.1) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_snd.comp measurable_snd).div (measurable_fst.comp measurable_snd))
  have hrn : (fullPmTargetMeasure μ T_π₀ T_π).rnDeriv (fullPmInstMeasure μ T_π₀ T_π) =ᵐ[
        fullPmInstMeasure μ T_π₀ T_π]
      fun xuv ↦ ENNReal.ofReal (xuv.2.2 / xuv.2.1) := by
    conv_lhs => rw [fullPmTargetMeasure_eq_withDensity_fullPmInstMeasure μ T_π₀ T_π hu_pos]
    exact Measure.rnDeriv_withDensity _ hm_r
  have hae_ratio_nn : ∀ᵐ xuv ∂(fullPmInstMeasure μ T_π₀ T_π), 0 ≤ xuv.2.2 / xuv.2.1 := by
    have habs_inst : fullPmInstMeasure μ T_π₀ T_π ≪ μ.compProd (T_π₀ ×ₖ T_π) := by
      rw [fullPmInstMeasure_def]; exact withDensity_absolutelyContinuous _ _
    refine habs_inst.ae_le (Measure.ae_compProd_of_ae_ae
      (measurableSet_le measurable_const
        ((measurable_snd.comp measurable_snd).div (measurable_fst.comp measurable_snd)))
      (ae_of_all _ fun x ↦ ?_))
    rw [Kernel.prod_apply]
    have hae_u : ∀ᵐ uv : ℝ × ℝ ∂(T_π₀ x).prod (T_π x), 0 < uv.1 := by
      rw [ae_iff, show {uv : ℝ × ℝ | ¬ 0 < uv.1} = {u : ℝ | ¬ 0 < u} ×ˢ Set.univ by
        ext ⟨u, v⟩; simp, Measure.prod_prod, ae_iff.mp (hu_pos x), zero_mul]
    have hae_v : ∀ᵐ uv : ℝ × ℝ ∂(T_π₀ x).prod (T_π x), 0 ≤ uv.2 := by
      rw [ae_iff, show {uv : ℝ × ℝ | ¬ 0 ≤ uv.2} = Set.univ ×ˢ {v : ℝ | ¬ 0 ≤ v} by
        ext ⟨u, v⟩; simp, Measure.prod_prod, ae_iff.mp (hv_nn x), mul_zero]
    filter_upwards [hae_u, hae_v] with uv huv1 huv2 using div_nonneg huv2 huv1.le
  filter_upwards [hrn, hae_ratio_nn] with xuv hxuv hnn
  rw [imcWeight_apply, hxuv, ENNReal.toReal_ofReal hnn, mul_div_assoc]

/-- Optimal shifted-Bernoulli replica kernel on `X × ℝ × ℝ` for fully pseudo-marginal IMC. -/
noncomputable def fullPmOptRepKernel (κ : ℝ) : Kernel (X × ℝ × ℝ) ℕ :=
  shiftedBernoulliNatKernel (fun xuv : X × ℝ × ℝ ↦ max 0 (κ * xuv.2.2 / xuv.2.1))
    (measurable_const.max ((measurable_const.mul (measurable_snd.comp measurable_snd)).div
      (measurable_fst.comp measurable_snd)))

theorem fullPmOptRepKernel_def (κ : ℝ) :
    fullPmOptRepKernel (X := X) κ =
      shiftedBernoulliNatKernel (fun xuv : X × ℝ × ℝ ↦ max 0 (κ * xuv.2.2 / xuv.2.1))
        (measurable_const.max ((measurable_const.mul (measurable_snd.comp measurable_snd)).div
          (measurable_fst.comp measurable_snd))) := by rfl

@[simp, grind =]
theorem fullPmOptRepKernel_apply (κ : ℝ) (xuv : X × ℝ × ℝ) :
    fullPmOptRepKernel κ xuv = shiftedBernoulliNatMeasure (max 0 (κ * xuv.2.2 / xuv.2.1)) := by
  rw [fullPmOptRepKernel_def, shiftedBernoulliNatKernel_apply]

/-- `fullPmOptRepKernel κ` is a Markov kernel on `X × ℝ × ℝ`. -/
instance instIsMarkovKernelFullPmOptRepKernel (κ : ℝ) :
    IsMarkovKernel (fullPmOptRepKernel (X := X) κ) := by
  rw [fullPmOptRepKernel_def]; infer_instance

/-- `fullPmOptRepKernel κ` satisfies `IsUnbiasedRepKernel` with weight
`xuv ↦ max 0 (κ * xuv.2.2 / xuv.2.1)`. -/
theorem isUnbiasedRepKernel_fullPmOptRepKernel (κ : ℝ) :
    IsUnbiasedRepKernel (fullPmOptRepKernel (X := X) κ)
      (fun xuv ↦ max 0 (κ * xuv.2.2 / xuv.2.1)) := by
  rw [isUnbiasedRepKernel_iff]
  refine ⟨inferInstance, fun _ ↦ le_max_left 0 _, fun xuv ↦ ?_⟩
  rw [fullPmOptRepKernel_apply, lintegral_natCast_shiftedBernoulliNatMeasure (le_max_left 0 _)]

/-- Stationarity of `imcInvariantMeasure (fullPmInstMeasure μ T_π₀ T_π) R₀ κ` under
`imcKernel Q R₀` for any instrumental kernel `Q` leaving `fullPmInstMeasure` invariant. -/
theorem invariant_imcKernel_fullPmMeasure (μ : Measure X) [SFinite μ] {T_π₀ : Kernel X ℝ}
    {p₀ : X → ℝ} (hT₀ : IsUnbiasedDensityKernel T_π₀ p₀) (T_π : Kernel X ℝ) [IsMarkovKernel T_π]
    [IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))]
    {Q : Kernel (X × ℝ × ℝ) (X × ℝ × ℝ)} [IsMarkovKernel Q]
    (hQ : Q.Invariant (fullPmInstMeasure μ T_π₀ T_π))
    (R₀ : Kernel (X × ℝ × ℝ) ℕ) [IsSubMarkovKernel R₀] (κ : ℝ) :
    (imcKernel Q R₀).Invariant
      (imcInvariantMeasure (fullPmInstMeasure μ T_π₀ T_π) R₀ κ) := by
  have : IsProbabilityMeasure (fullPmInstMeasure μ T_π₀ T_π) :=
    isProbabilityMeasure_fullPmInstMeasure μ hT₀ T_π
  exact invariant_imcKernel_imcInvariantMeasure hQ κ

/-- **Full stationarity and `X`-marginal theorem for fully pseudo-marginal IMC**: under unbiased
density kernels `T_π₀` (almost everywhere positive) and `T_π` for probability densities `p₀, p`,
`0 < κ`, and `R₀` unbiased for `xuv ↦ max 0 (κ * xuv.2.2 / xuv.2.1)`,
`imcInvariantMeasure (fullPmInstMeasure μ T_π₀ T_π) R₀ κ` is an `imcKernel Q R₀`-invariant
probability measure with `(X × ℝ × ℝ)`-marginal `fullPmTargetMeasure` and `X`-marginal `π`. -/
theorem map_fst_fst_imcInvariantMeasure_fullPmMeasure (μ : Measure X) [SigmaFinite μ]
    {T_π₀ T_π : Kernel X ℝ} {p₀ p : X → ℝ}
    (hT₀ : IsUnbiasedDensityKernel T_π₀ p₀) (hT : IsUnbiasedDensityKernel T_π p)
    (hu_pos : ∀ x, ∀ᵐ u ∂(T_π₀ x), 0 < u)
    [IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))]
    [IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (p x)))]
    {κ : ℝ} (hκ : 0 < κ) {R₀ : Kernel (X × ℝ × ℝ) ℕ}
    (hunb : IsUnbiasedRepKernel R₀ (fun xuv ↦ max 0 (κ * xuv.2.2 / xuv.2.1)))
    {Q : Kernel (X × ℝ × ℝ) (X × ℝ × ℝ)} [IsMarkovKernel Q]
    (hQ : Q.Invariant (fullPmInstMeasure μ T_π₀ T_π)) :
    let barPi := imcInvariantMeasure (fullPmInstMeasure μ T_π₀ T_π) R₀ κ
    IsProbabilityMeasure barPi ∧
      (imcKernel Q R₀).Invariant barPi ∧
      barPi.map Prod.fst = fullPmTargetMeasure μ T_π₀ T_π ∧
      barPi.map (fun q ↦ q.1.1) = μ.withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
  have : IsMarkovKernel T_π₀ := hT₀.isMarkovKernel
  have : IsMarkovKernel T_π := hT.isMarkovKernel
  have : IsMarkovKernel R₀ := hunb.isMarkovKernel
  have hprob_inst : IsProbabilityMeasure (fullPmInstMeasure μ T_π₀ T_π) :=
    isProbabilityMeasure_fullPmInstMeasure μ hT₀ T_π
  have hprob_targ : IsProbabilityMeasure (fullPmTargetMeasure μ T_π₀ T_π) :=
    isProbabilityMeasure_fullPmTargetMeasure μ T_π₀ hT
  have habs := absolutelyContinuous_fullPmTargetMeasure μ T_π₀ T_π hu_pos
  have hw_ae := imcWeight_fullPmTargetMeasure_ae_eq μ T_π₀ T_π hu_pos hT.ae_nonneg κ
  have hϱ : (fun xuv : X × ℝ × ℝ ↦ max 0 (κ * xuv.2.2 / xuv.2.1)) =ᵐ[
      fullPmInstMeasure μ T_π₀ T_π]
      imcWeight (fullPmTargetMeasure μ T_π₀ T_π) (fullPmInstMeasure μ T_π₀ T_π) κ := by
    filter_upwards [hw_ae] with xuv hxuv
    rw [max_eq_right (hxuv ▸ imcWeight_nonneg _ _ hκ.le xuv), hxuv]
  have hmap1 : (imcInvariantMeasure (fullPmInstMeasure μ T_π₀ T_π) R₀ κ).map Prod.fst =
      fullPmTargetMeasure μ T_π₀ T_π :=
    map_fst_imcInvariantMeasure habs hκ hϱ hunb
  refine ⟨isProbabilityMeasure_imcInvariantMeasure habs hκ hϱ hunb,
    invariant_imcKernel_fullPmMeasure μ hT₀ T_π hQ R₀ κ, hmap1, ?_⟩
  have hcomp : (fun q : (X × ℝ × ℝ) × ℕ ↦ q.1.1) = Prod.fst ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map measurable_fst measurable_fst, hmap1,
    map_fst_fullPmTargetMeasure μ T_π₀ hT]

end FullyPseudoMarginalIMC

/-! ### 4. Unnormalized Scaling and Effective Sample Size Asymptotics (`κ → ∞`) -/

section EffectiveSampleSize

/-- **Unnormalized weight scaling identity**: evaluating the importance ratio with unnormalized
densities `Z * p x` and `Z₀ * p₀ x` rescales the multiplier `κ` to `κ * (Z / Z₀)`. -/
theorem unnormalized_weight_scaling {X : Type*} (κ Z Z₀ : ℝ) (p p₀ : X → ℝ) (x : X) :
    κ * ((Z * p x) / (Z₀ * p₀ x)) = (κ * (Z / Z₀)) * (p x / p₀ x) := by
  rw [mul_div_mul_comm, mul_assoc]

/-- Plug-in shifted-Bernoulli invariance under unnormalized scaling (`0 < Z₀`). -/
theorem pmPlugInKernel_unnormalized_apply {X : Type*} [MeasurableSpace X] {p₀ : X → ℝ}
    (hp₀ : Measurable p₀) {κ Z Z₀ w : ℝ} (hκ : 0 ≤ κ) (hZ : 0 ≤ Z) (hZ₀ : 0 < Z₀)
    (hw : 0 ≤ w) {x : X} (hx : 0 < p₀ x) :
    pmPlugInKernel (fun y ↦ Z₀ * p₀ y) κ (x, Z * w) =
      pmPlugInKernel p₀ (κ * (Z / Z₀)) (x, w) := by
  rw [pmPlugInKernel_apply (hp₀.const_mul Z₀) hκ (mul_nonneg hZ hw) (mul_pos hZ₀ hx),
    pmPlugInKernel_apply hp₀ (mul_nonneg hκ (div_nonneg hZ hZ₀.le)) hw hx]
  congr 1
  rw [mul_assoc κ, mul_div_mul_comm]; ring

/-- Measure-level unnormalized scaling identity for `imcWeight`: scaling `π` by `Z ≥ 0` and `π₀` by
`Z₀ > 0` rescales `imcWeight` from `κ` to `κ * (Z / Z₀)` almost everywhere under `π₀`. -/
theorem imcWeight_smul_ae_eq {X : Type*} [MeasurableSpace X] (π π₀ : Measure X)
    [SigmaFinite π] [SigmaFinite π₀] (habs : π ≪ π₀) {Z Z₀ : ℝ} (hZ : 0 ≤ Z) (hZ₀ : 0 < Z₀)
    (κ : ℝ) :
    imcWeight (ENNReal.ofReal Z • π) (ENNReal.ofReal Z₀ • π₀) κ =ᵐ[π₀]
      imcWeight π π₀ (κ * (Z / Z₀)) := by
  have hc₀_ne : ENNReal.ofReal Z₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hZ₀).ne'
  have hsf_smul : SigmaFinite (ENNReal.ofReal Z₀ • π₀) := by
    rw [← withDensity_const (μ := π₀) (ENNReal.ofReal Z₀)]; infer_instance
  have heq_wd : ENNReal.ofReal Z • π = (ENNReal.ofReal Z₀ • π₀).withDensity
      (fun x ↦ ENNReal.ofReal (Z / Z₀) * π.rnDeriv π₀ x) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq π π₀ habs]
    ext s hs
    rw [smul_apply, withDensity_apply _ hs, withDensity_apply _ hs, smul_eq_mul,
      Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
      lintegral_const_mul _ (π.measurable_rnDeriv π₀), ← mul_assoc,
      ← ENNReal.ofReal_mul hZ₀.le, mul_div_cancel₀ Z hZ₀.ne']
  have hrn_smul : (ENNReal.ofReal Z • π).rnDeriv (ENNReal.ofReal Z₀ • π₀) =ᵐ[
      ENNReal.ofReal Z₀ • π₀] fun x ↦ ENNReal.ofReal (Z / Z₀) * π.rnDeriv π₀ x := by
    conv_lhs => rw [heq_wd]
    exact Measure.rnDeriv_withDensity _ (measurable_const.mul (π.measurable_rnDeriv π₀))
  have habs_smul : π₀ ≪ ENNReal.ofReal Z₀ • π₀ := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [smul_apply, smul_eq_mul, mul_eq_zero] at hs; exact hs.resolve_left hc₀_ne
  filter_upwards [habs_smul.ae_le hrn_smul] with x hx
  rw [imcWeight_apply, imcWeight_apply, hx, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg hZ hZ₀.le), mul_assoc]

/-- Discretized Effective Sample Size `ESS_κ = (∑ i, N i)^2 / ∑ i, (N i)^2`. -/
noncomputable def imcDiscreteESS {m : ℕ} (N : Fin m → ℕ) : ℝ :=
  (∑ i, (N i : ℝ)) ^ 2 / ∑ i, (N i : ℝ) ^ 2

theorem imcDiscreteESS_def {m : ℕ} (N : Fin m → ℕ) :
    imcDiscreteESS N = (∑ i, (N i : ℝ)) ^ 2 / ∑ i, (N i : ℝ) ^ 2 := by rfl

@[simp, grind =] theorem imcDiscreteESS_apply {m : ℕ} (N : Fin m → ℕ) :
    imcDiscreteESS N = (∑ i, (N i : ℝ)) ^ 2 / ∑ i, (N i : ℝ) ^ 2 := by rfl

/-- Importance Sampling Effective Sample Size `ESS_IS = (∑ i, w i)^2 / ∑ i, (w i)^2`. -/
noncomputable def imcImportanceESS {m : ℕ} (w : Fin m → ℝ) : ℝ := (∑ i, w i) ^ 2 / ∑ i, (w i) ^ 2

theorem imcImportanceESS_def {m : ℕ} (w : Fin m → ℝ) :
    imcImportanceESS w = (∑ i, w i) ^ 2 / ∑ i, (w i) ^ 2 := by rfl

@[simp, grind =] theorem imcImportanceESS_apply {m : ℕ} (w : Fin m → ℝ) :
    imcImportanceESS w = (∑ i, w i) ^ 2 / ∑ i, (w i) ^ 2 := by rfl

/-- `imcDiscreteESS N` coincides with `imcImportanceESS (fun i ↦ (N i : ℝ))`. -/
theorem imcDiscreteESS_eq_imcImportanceESS {m : ℕ} (N : Fin m → ℕ) :
    imcDiscreteESS N = imcImportanceESS (fun i ↦ (N i : ℝ)) := by rfl

/-- Scale invariance of `imcImportanceESS` under multiplication by any `c ≠ 0`. -/
theorem imcImportanceESS_const_mul {m : ℕ} (w : Fin m → ℝ) {c : ℝ} (hc : c ≠ 0) :
    imcImportanceESS (fun i ↦ c * w i) = imcImportanceESS w := by
  rw [imcImportanceESS_apply, imcImportanceESS_apply, ← Finset.mul_sum, mul_pow]
  have hsq : (∑ i, (c * w i) ^ 2) = c ^ 2 * ∑ i, (w i) ^ 2 := by
    simp_rw [mul_pow]; exact (Finset.mul_sum _ _ _).symm
  rw [hsq, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

private lemma sum_sq_pos_of_sum_pos {m : ℕ} {w : Fin m → ℝ} (hw_pos : 0 < ∑ i, w i) :
    0 < ∑ i, (w i) ^ 2 := by
  have ⟨i₀, hi₀⟩ : ∃ i : Fin m, 0 < w i := by
    by_contra! hall; linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ hall i]
  exact (sq_pos_of_pos hi₀).trans_le
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (w i)) (Finset.mem_univ i₀))

/-- Standard bounds `1 ≤ imcImportanceESS w ≤ m` for nonnegative `w : Fin m → ℝ` with `0 < ∑ w`. -/
theorem imcImportanceESS_mem_Icc {m : ℕ} {w : Fin m → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_pos : 0 < ∑ i, w i) : imcImportanceESS w ∈ Set.Icc 1 (m : ℝ) := by
  have hden : 0 < ∑ i, (w i) ^ 2 := sum_sq_pos_of_sum_pos hw_pos
  rw [mem_Icc, imcImportanceESS_apply, one_le_div hden, div_le_iff₀ hden]
  exact ⟨Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hw_nn i,
    by simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m ↦ (1 : ℝ)) w⟩

/-- Any `ℕ`-valued random variable `Y : Ω → ℕ` with pushforward law `shiftedBernoulliNatMeasure ρ`
for `0 ≤ ρ` satisfies `|(Y ω : ℝ) - ρ| ≤ 1` almost surely. -/
theorem ae_abs_sub_le_one_of_map_eq_shiftedBernoulliNatMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hY_meas : AEMeasurable Y P) (hlaw : P.map Y = shiftedBernoulliNatMeasure ρ) :
    ∀ᵐ ω ∂P, |(Y ω : ℝ) - ρ| ≤ 1 := by
  have hfl_add : (⌊ρ⌋₊ : ℝ) + Int.fract ρ = ρ := by
    have hfloor : (⌊ρ⌋₊ : ℝ) = (⌊ρ⌋ : ℝ) := by exact_mod_cast Int.natCast_floor_eq_floor hρ
    rw [hfloor, Int.floor_add_fract]
  have hae_nat : ∀ᵐ n : ℕ ∂shiftedBernoulliNatMeasure ρ, |(n : ℝ) - ρ| ≤ 1 := by
    rw [ae_iff, shiftedBernoulliNatMeasure_apply]
    have h0 : |(⌊ρ⌋₊ : ℝ) - ρ| ≤ 1 := by
      rw [show (⌊ρ⌋₊ : ℝ) - ρ = -Int.fract ρ by linarith, abs_neg,
        abs_of_nonneg (Int.fract_nonneg ρ)]; exact (Int.fract_lt_one ρ).le
    have h1 : |((⌊ρ⌋₊ + 1 : ℕ) : ℝ) - ρ| ≤ 1 := by
      push_cast; rw [show (⌊ρ⌋₊ : ℝ) + 1 - ρ = 1 - Int.fract ρ by linarith,
        abs_of_nonneg (sub_nonneg.mpr (Int.fract_lt_one ρ).le)]; linarith [Int.fract_nonneg ρ]
    rw [indicator_of_notMem (show ⌊ρ⌋₊ ∉ {n : ℕ | ¬ |(n : ℝ) - ρ| ≤ 1} from fun hc ↦ hc h0),
      indicator_of_notMem (show ⌊ρ⌋₊ + 1 ∉ {n : ℕ | ¬ |(n : ℝ) - ρ| ≤ 1} from fun hc ↦ hc h1),
      add_zero]
  rw [← hlaw] at hae_nat
  exact (ae_map_iff hY_meas MeasurableSet.of_discrete).mp hae_nat

/-- Finite-coordinate corollary: if each `N ω i` has law `shiftedBernoulliNatMeasure (κ * w i)`
for `0 ≤ κ` and `0 ≤ w i`, then `∀ᵐ ω ∂P, ∀ i, |(N ω i : ℝ) - κ * w i| ≤ 1`. -/
theorem ae_forall_abs_sub_le_one_of_map_eq_shiftedBernoulliNatMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ} {w : Fin m → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    {κ : ℝ} (hκ : 0 ≤ κ) {N : Ω → Fin m → ℕ}
    (hN_meas : ∀ i, AEMeasurable (fun ω ↦ N ω i) P)
    (hlaw : ∀ i, P.map (fun ω ↦ N ω i) = shiftedBernoulliNatMeasure (κ * w i)) :
    ∀ᵐ ω ∂P, ∀ i, |(N ω i : ℝ) - κ * w i| ≤ 1 := by
  rw [ae_all_iff]
  exact fun i ↦ ae_abs_sub_le_one_of_map_eq_shiftedBernoulliNatMeasure
    (mul_nonneg hκ (hw_nn i)) (hN_meas i) (hlaw i)

private lemma tendsto_div_scale_of_abs_sub_le_one {ι : Type*} {l : Filter ι} {m : ℕ}
    {w : Fin m → ℝ} {s : ι → ℝ} (hs : Tendsto s l atTop) {N : ι → Fin m → ℕ}
    (hN : ∀ᶠ a in l, ∀ i, |(N a i : ℝ) - s a * w i| ≤ 1) (i : Fin m) :
    Tendsto (fun a ↦ (N a i : ℝ) / s a) l (𝓝 (w i)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1s : Tendsto (fun a ↦ (1 : ℝ) / s a) l (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1s
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hN, hs.eventually_gt_atTop (0 : ℝ)] with a ha_bdd ha_pos
  rw [Real.norm_eq_abs, show (N a i : ℝ) / s a - w i = ((N a i : ℝ) - s a * w i) / s a by
    field_simp [ha_pos.ne'], abs_div, abs_of_pos ha_pos]
  exact div_le_div_of_nonneg_right (ha_bdd i) ha_pos.le

private lemma tendsto_imcDiscreteESS_of_tendsto_atTop {ι : Type*} {l : Filter ι} {m : ℕ}
    {w : Fin m → ℝ} (hw_pos : 0 < ∑ i, w i) {s : ι → ℝ} (hs : Tendsto s l atTop)
    {N : ι → Fin m → ℕ} (hN : ∀ᶠ a in l, ∀ i, |(N a i : ℝ) - s a * w i| ≤ 1) :
    Tendsto (fun a ↦ imcDiscreteESS (N a)) l (𝓝 (imcImportanceESS w)) := by
  have hden_pos : 0 < ∑ i, (w i) ^ 2 := sum_sq_pos_of_sum_pos hw_pos
  have hi := tendsto_div_scale_of_abs_sub_le_one hs hN
  have hnum : Tendsto (fun a ↦ (∑ i, (N a i : ℝ) / s a) ^ 2) l (𝓝 ((∑ i, w i) ^ 2)) :=
    (tendsto_finsetSum Finset.univ fun i _ ↦ hi i).pow 2
  have hden : Tendsto (fun a ↦ ∑ i, ((N a i : ℝ) / s a) ^ 2) l (𝓝 (∑ i, (w i) ^ 2)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ (hi i).pow 2
  have hquot : Tendsto
      (fun a ↦ (∑ i, (N a i : ℝ) / s a) ^ 2 / ∑ i, ((N a i : ℝ) / s a) ^ 2) l
      (𝓝 (imcImportanceESS w)) := by
    rw [imcImportanceESS_apply]; exact hnum.div hden hden_pos.ne'
  refine hquot.congr' ?_
  filter_upwards [hs.eventually_gt_atTop (0 : ℝ)] with a ha
  have ha2 : s a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  rw [imcDiscreteESS_apply, ← Finset.sum_div, div_pow]
  have hsum_sq : (∑ i, ((N a i : ℝ) / s a) ^ 2) = (∑ i, (N a i : ℝ) ^ 2) / s a ^ 2 := by
    simp_rw [div_pow]; exact (Finset.sum_div _ _ _).symm
  rw [hsum_sq, div_div_div_cancel_right₀ ha2]

private lemma tendsto_imcSelfNormalized_of_tendsto_atTop {ι : Type*} {l : Filter ι} {m : ℕ}
    {w : Fin m → ℝ} (hw_pos : 0 < ∑ i, w i) {s : ι → ℝ} (hs : Tendsto s l atTop)
    {N : ι → Fin m → ℕ} (hN : ∀ᶠ a in l, ∀ i, |(N a i : ℝ) - s a * w i| ≤ 1)
    (h_val : Fin m → ℝ) :
    Tendsto (fun a ↦ (∑ i, (N a i : ℝ) * h_val i) / ∑ i, (N a i : ℝ)) l
      (𝓝 (∑ i, (w i / ∑ j, w j) * h_val i)) := by
  have hi := tendsto_div_scale_of_abs_sub_le_one hs hN
  have hnum : Tendsto (fun a ↦ ∑ i, ((N a i : ℝ) / s a) * h_val i) l (𝓝 (∑ i, w i * h_val i)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ (hi i).mul_const (h_val i)
  have hden : Tendsto (fun a ↦ ∑ i, (N a i : ℝ) / s a) l (𝓝 (∑ j, w j)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ hi i
  have hlim_eq : (∑ i, w i * h_val i) / (∑ j, w j) = ∑ i, (w i / ∑ j, w j) * h_val i := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hquot : Tendsto
      (fun a ↦ (∑ i, ((N a i : ℝ) / s a) * h_val i) / ∑ i, (N a i : ℝ) / s a) l
      (𝓝 (∑ i, (w i / ∑ j, w j) * h_val i)) := by
    rw [← hlim_eq]; exact hnum.div hden hw_pos.ne'
  refine hquot.congr' ?_
  filter_upwards [hs.eventually_gt_atTop (0 : ℝ)] with a ha
  have hnum_eq : (∑ i, ((N a i : ℝ) / s a) * h_val i) = (∑ i, (N a i : ℝ) * h_val i) / s a := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hnum_eq, ← Finset.sum_div, div_div_div_cancel_right₀ ha.ne']

/-- **Deterministic `κ → ∞` Effective Sample Size convergence**: if eventually for large `κ`,
`∀ i, |(N κ i : ℝ) - κ * w i| ≤ 1` with `0 < ∑ i, w i`, then
`imcDiscreteESS (N κ) → imcImportanceESS w` as `κ → ∞`. -/
theorem tendsto_imcDiscreteESS_atTop {m : ℕ} {w : Fin m → ℝ} (hw_pos : 0 < ∑ i, w i)
    {N : ℝ → Fin m → ℕ} (hN : ∀ᶠ κ : ℝ in atTop, ∀ i, |(N κ i : ℝ) - κ * w i| ≤ 1) :
    Tendsto (fun κ : ℝ ↦ imcDiscreteESS (N κ)) atTop (𝓝 (imcImportanceESS w)) :=
  tendsto_imcDiscreteESS_of_tendsto_atTop hw_pos tendsto_id hN

/-- **Deterministic `κ → ∞` self-normalized replica estimator convergence**: if eventually for
large `κ`, `∀ i, |(N κ i : ℝ) - κ * w i| ≤ 1` with `0 < ∑ i, w i`, then for every observable
`h_val : Fin m → ℝ`, `(∑ i, N κ i * h_val i) / ∑ i, N κ i → ∑ i, (w i / ∑ j, w j) * h_val i`
as `κ → ∞`. -/
theorem tendsto_imcSelfNormalized_atTop {m : ℕ} {w : Fin m → ℝ} (hw_pos : 0 < ∑ i, w i)
    {N : ℝ → Fin m → ℕ} (hN : ∀ᶠ κ : ℝ in atTop, ∀ i, |(N κ i : ℝ) - κ * w i| ≤ 1)
    (h_val : Fin m → ℝ) :
    Tendsto (fun κ : ℝ ↦ (∑ i, (N κ i : ℝ) * h_val i) / ∑ i, (N κ i : ℝ)) atTop
      (𝓝 (∑ i, (w i / ∑ j, w j) * h_val i)) :=
  tendsto_imcSelfNormalized_of_tendsto_atTop hw_pos tendsto_id hN h_val

/-- **Almost-sure `κ → ∞` Effective Sample Size convergence (`Filter.atTop` on `ℝ`)**. -/
theorem ae_tendsto_imcDiscreteESS_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {w : Fin m → ℝ} (hw_pos : 0 < ∑ i, w i) {N : ℝ → Ω → Fin m → ℕ}
    (hN : ∀ᵐ ω ∂P, ∀ᶠ κ : ℝ in atTop, ∀ i, |(N κ ω i : ℝ) - κ * w i| ≤ 1) :
    ∀ᵐ ω ∂P, Tendsto (fun κ : ℝ ↦ imcDiscreteESS (N κ ω)) atTop (𝓝 (imcImportanceESS w)) := by
  filter_upwards [hN] with ω hω using tendsto_imcDiscreteESS_atTop hw_pos hω

/-- **Almost-sure `κ → ∞` self-normalized estimator convergence (`Filter.atTop` on `ℝ`)**. -/
theorem ae_tendsto_imcSelfNormalized_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {w : Fin m → ℝ} (hw_pos : 0 < ∑ i, w i) {N : ℝ → Ω → Fin m → ℕ}
    (hN : ∀ᵐ ω ∂P, ∀ᶠ κ : ℝ in atTop, ∀ i, |(N κ ω i : ℝ) - κ * w i| ≤ 1)
    (h_val : Fin m → ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun κ : ℝ ↦ (∑ i, (N κ ω i : ℝ) * h_val i) / ∑ i, (N κ ω i : ℝ)) atTop
      (𝓝 (∑ i, (w i / ∑ j, w j) * h_val i)) := by
  filter_upwards [hN] with ω hω using tendsto_imcSelfNormalized_atTop hw_pos hω h_val

/-- **Sequential almost-sure `κ_k → ∞` Effective Sample Size convergence** for any sequence
`κ : ℕ → ℝ` tending to `+∞`, requiring only marginal bounds at each `κ k > 0`. -/
theorem ae_tendsto_imcDiscreteESS_seq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {w : Fin m → ℝ} (hw_pos : 0 < ∑ i, w i) {κ : ℕ → ℝ}
    (hκ_top : Tendsto κ atTop atTop) {N : ℝ → Ω → Fin m → ℕ}
    (hN : ∀ k : ℕ, 0 < κ k → ∀ᵐ ω ∂P, ∀ i, |(N (κ k) ω i : ℝ) - κ k * w i| ≤ 1) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ imcDiscreteESS (N (κ k) ω)) atTop
      (𝓝 (imcImportanceESS w)) := by
  have hae_all : ∀ᵐ ω ∂P, ∀ k : ℕ, 0 < κ k → ∀ i, |(N (κ k) ω i : ℝ) - κ k * w i| ≤ 1 := by
    rw [ae_all_iff]; intro k
    by_cases hk : 0 < κ k
    · filter_upwards [hN k hk] with ω hω _ using hω
    · exact ae_of_all _ fun _ hpos ↦ (hk hpos).elim
  filter_upwards [hae_all] with ω hω
  refine tendsto_imcDiscreteESS_of_tendsto_atTop hw_pos hκ_top ?_
  filter_upwards [hκ_top.eventually_gt_atTop (0 : ℝ)] with k hk using hω k hk

/-- **Sequential almost-sure `κ_k → ∞` self-normalized estimator convergence** for any sequence
`κ : ℕ → ℝ` tending to `+∞`, requiring only marginal bounds at each `κ k > 0`. -/
theorem ae_tendsto_imcSelfNormalized_seq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {w : Fin m → ℝ} (hw_pos : 0 < ∑ i, w i) {κ : ℕ → ℝ}
    (hκ_top : Tendsto κ atTop atTop) {N : ℝ → Ω → Fin m → ℕ}
    (hN : ∀ k : ℕ, 0 < κ k → ∀ᵐ ω ∂P, ∀ i, |(N (κ k) ω i : ℝ) - κ k * w i| ≤ 1)
    (h_val : Fin m → ℝ) :
    ∀ᵐ ω ∂P,
      Tendsto (fun k : ℕ ↦ (∑ i, (N (κ k) ω i : ℝ) * h_val i) / ∑ i, (N (κ k) ω i : ℝ)) atTop
        (𝓝 (∑ i, (w i / ∑ j, w j) * h_val i)) := by
  have hae_all : ∀ᵐ ω ∂P, ∀ k : ℕ, 0 < κ k → ∀ i, |(N (κ k) ω i : ℝ) - κ k * w i| ≤ 1 := by
    rw [ae_all_iff]; intro k
    by_cases hk : 0 < κ k
    · filter_upwards [hN k hk] with ω hω _ using hω
    · exact ae_of_all _ fun _ hpos ↦ (hk hpos).elim
  filter_upwards [hae_all] with ω hω
  refine tendsto_imcSelfNormalized_of_tendsto_atTop hw_pos hκ_top ?_ h_val
  filter_upwards [hκ_top.eventually_gt_atTop (0 : ℝ)] with k hk using hω k hk

/-- Canonical common-random-numbers coupling for `shiftedBernoulliNatMeasure (κ * w i)` across all
`κ : ℝ`: outputs `⌊κ * w i⌋₊ + 1` if `U ω i < Int.fract (κ * w i)` and `⌊κ * w i⌋₊` otherwise. -/
noncomputable def shiftedBernoulliCoupling {Ω : Type*} {m : ℕ} (w : Fin m → ℝ)
    (U : Ω → Fin m → ℝ) (κ : ℝ) (ω : Ω) (i : Fin m) : ℕ :=
  @ite _ (U ω i < Int.fract (κ * w i)) (Classical.propDecidable _)
    (⌊κ * w i⌋₊ + 1) ⌊κ * w i⌋₊

theorem shiftedBernoulliCoupling_def {Ω : Type*} {m : ℕ} (w : Fin m → ℝ)
    (U : Ω → Fin m → ℝ) (κ : ℝ) (ω : Ω) (i : Fin m) :
    shiftedBernoulliCoupling w U κ ω i =
      @ite _ (U ω i < Int.fract (κ * w i)) (Classical.propDecidable _)
        (⌊κ * w i⌋₊ + 1) ⌊κ * w i⌋₊ := by rfl

/-- Pointwise across all `ω : Ω` and all `κ ≥ 0`, `shiftedBernoulliCoupling` stays within `1` of
`κ * w i` when `0 ≤ w i`, guaranteeing `Filter.atTop` ESS and self-normalized convergence on `ℝ`. -/
theorem abs_shiftedBernoulliCoupling_sub_le_one {Ω : Type*} {m : ℕ} {w : Fin m → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (U : Ω → Fin m → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (ω : Ω) (i : Fin m) :
    |(shiftedBernoulliCoupling w U κ ω i : ℝ) - κ * w i| ≤ 1 := by
  have hfl_add : (⌊κ * w i⌋₊ : ℝ) + Int.fract (κ * w i) = κ * w i := by
    have hfloor : (⌊κ * w i⌋₊ : ℝ) = (⌊κ * w i⌋ : ℝ) := by
      exact_mod_cast Int.natCast_floor_eq_floor (mul_nonneg hκ (hw_nn i))
    rw [hfloor, Int.floor_add_fract]
  rw [shiftedBernoulliCoupling_def]
  split_ifs
  · push_cast
    rw [show (⌊κ * w i⌋₊ : ℝ) + 1 - κ * w i = 1 - Int.fract (κ * w i) by linarith,
      abs_of_nonneg (sub_nonneg.mpr (Int.fract_lt_one _).le)]
    linarith [Int.fract_nonneg (κ * w i)]
  · rw [show (⌊κ * w i⌋₊ : ℝ) - κ * w i = -Int.fract (κ * w i) by linarith, abs_neg,
      abs_of_nonneg (Int.fract_nonneg _)]
    linarith [Int.fract_lt_one (κ * w i)]

/-- When `U · i` has pushforward law `uniformMeasure 0 1` under `P`,
`shiftedBernoulliCoupling w U κ · i` has pushforward law `shiftedBernoulliNatMeasure (κ * w i)`. -/
theorem map_shiftedBernoulliCoupling_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (w : Fin m → ℝ) (U : Ω → Fin m → ℝ) (κ : ℝ) (i : Fin m)
    (hU_meas : Measurable (fun ω ↦ U ω i))
    (hU_law : P.map (fun ω ↦ U ω i) = uniformMeasure 0 1) :
    P.map (fun ω ↦ shiftedBernoulliCoupling w U κ ω i) =
      shiftedBernoulliNatMeasure (κ * w i) := by
  let ρ := κ * w i
  let g : ℝ → ℕ := fun u ↦
    @ite _ (u < Int.fract ρ) (Classical.propDecidable _) (⌊ρ⌋₊ + 1) ⌊ρ⌋₊
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  have hcomp : (fun ω ↦ shiftedBernoulliCoupling w U κ ω i) = g ∘ (fun ω ↦ U ω i) := rfl
  rw [hcomp, ← Measure.map_map hg_meas hU_meas, hU_law]
  refine Measure.ext_iff_singleton.mpr fun n ↦ ?_
  rw [Measure.map_apply hg_meas (measurableSet_singleton n), shiftedBernoulliNatMeasure_singleton]
  by_cases hn0 : n = ⌊ρ⌋₊
  · subst hn0
    have hpre : g ⁻¹' {⌊ρ⌋₊} = Set.Ici (Int.fract ρ) := by ext u; simp [g]
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim, hpre,
      uniformMeasure_Ici zero_lt_one (Int.fract_nonneg ρ), sub_zero, div_one]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (hn0 hc).elim]
    by_cases hn1 : n = ⌊ρ⌋₊ + 1
    · subst hn1
      have hpre : g ⁻¹' {⌊ρ⌋₊ + 1} = Set.Iio (Int.fract ρ) := by ext u; simp [g]
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim, hpre,
        uniformMeasure_Iio zero_lt_one (Int.fract_lt_one ρ).le, sub_zero, sub_zero, div_one]
    · have hpre : g ⁻¹' {n} = ∅ := by
        ext u; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false, g]
        split_ifs <;> omega
      rw [ite_eq_right_iff.mpr fun hc ↦ (hn1 hc).elim, hpre, measure_empty]

end EffectiveSampleSize

/-! ### 5. `[Nontrivial]` Witnesses and Erratum Counterexample on `Bool` -/

section Witnesses

private noncomputable def halfDiracAdd (a b : ℝ) : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b

private instance instIsProbabilityMeasureHalfDiracAdd (a b : ℝ) :
    IsProbabilityMeasure (halfDiracAdd a b) :=
  ⟨by simp [halfDiracAdd, ENNReal.inv_two_add_inv_two]⟩

private lemma ae_nonneg_halfDiracAdd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ᵐ w ∂(halfDiracAdd a b), 0 ≤ w := by rw [ae_iff]; simp [halfDiracAdd, ha, hb]

private lemma lintegral_ofReal_halfDiracAdd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫⁻ w, ENNReal.ofReal w ∂(halfDiracAdd a b) = ENNReal.ofReal ((a + b) / 2) := by
  have h2inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two]; norm_num
  simp only [halfDiracAdd, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul, h2inv]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) ha) (mul_nonneg (by norm_num) hb)]
  congr 1; ring

private lemma variance_id_halfDiracAdd_pos {a b : ℝ} (hab : a ≠ b) :
    0 < variance id (halfDiracAdd a b) := by
  have h2ne : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have h_int : ∀ f : ℝ → ℝ, Integrable f (halfDiracAdd a b) := fun f ↦
    ((integrable_dirac (by simp)).smul_measure h2ne).add_measure
      ((integrable_dirac (by simp)).smul_measure h2ne)
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (h_int _))]
  simp only [Pi.pow_apply, id_eq]
  have h2to : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by norm_num
  have h_eval : ∀ f : ℝ → ℝ, ∫ w, f w ∂(halfDiracAdd a b) = (f a + f b) / 2 := fun f ↦ by
    rw [halfDiracAdd, integral_add_measure ((integrable_dirac (by simp)).smul_measure h2ne)
        ((integrable_dirac (by simp)).smul_measure h2ne),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, h2to]
    simp only [smul_eq_mul]; ring
  rw [h_eval (fun w ↦ w ^ 2), h_eval (fun w ↦ w),
    show ((a ^ 2 + b ^ 2) / 2) - ((a + b) / 2) ^ 2 = ((a - b) / 2) ^ 2 by ring]
  exact sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hab) two_ne_zero)

/-- **Sharpness counterexample for the positivity guard in fully pseudo-marginal IMC**: on
`[Nontrivial]` `Bool`, when `T_π₀` places mass `1 / 2` at `0` and `1 / 2` at `2` while `T_π` is
`dirac 1`, both `T_π₀` and `T_π` satisfy `IsUnbiasedDensityKernel` for `1`, yet
`¬ (fullPmTargetMeasure μ T_π₀ T_π ≪ fullPmInstMeasure μ T_π₀ T_π)`. -/
theorem exists_not_absolutelyContinuous_fullPmTargetMeasure_bool :
    ∃ (μ : Measure Bool) (T_π₀ T_π : Kernel Bool ℝ) (p₀ p : Bool → ℝ),
      Nontrivial Bool ∧ SigmaFinite μ ∧
      IsUnbiasedDensityKernel T_π₀ p₀ ∧ IsUnbiasedDensityKernel T_π p ∧
      (∀ b, 0 < p₀ b) ∧ (∀ b, 0 < p b) ∧
      IsProbabilityMeasure (fullPmInstMeasure μ T_π₀ T_π) ∧
      IsProbabilityMeasure (fullPmTargetMeasure μ T_π₀ T_π) ∧
      ¬ (fullPmTargetMeasure μ T_π₀ T_π ≪ fullPmInstMeasure μ T_π₀ T_π) := by
  let μ : Measure Bool := uniformBoolMeasure
  let T_π₀ : Kernel Bool ℝ := Kernel.const Bool (halfDiracAdd 0 2)
  let T_π : Kernel Bool ℝ := Kernel.const Bool (Measure.dirac (1 : ℝ))
  have hT₀ : IsUnbiasedDensityKernel T_π₀ (fun _ ↦ 1) := by
    rw [isUnbiasedDensityKernel_iff]
    refine ⟨inferInstance, fun _ ↦ zero_le_one, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [Kernel.const_apply]; exact ae_nonneg_halfDiracAdd le_rfl zero_le_two
    · rw [Kernel.const_apply, lintegral_ofReal_halfDiracAdd le_rfl zero_le_two]; norm_num
  have hT : IsUnbiasedDensityKernel T_π (fun _ ↦ 1) := by
    rw [isUnbiasedDensityKernel_iff]
    refine ⟨inferInstance, fun _ ↦ zero_le_one, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [Kernel.const_apply, ae_dirac_iff measurableSet_Ici]; exact zero_le_one
    · rw [Kernel.const_apply, lintegral_dirac]
  have hwd : μ.withDensity (fun _ : Bool ↦ ENNReal.ofReal (1 : ℝ)) = μ := by simp
  have hprob_wd : IsProbabilityMeasure (μ.withDensity (fun _ : Bool ↦ ENNReal.ofReal (1 : ℝ))) := by
    rw [hwd]; infer_instance
  refine ⟨μ, T_π₀, T_π, fun _ ↦ 1, fun _ ↦ 1, inferInstance, inferInstance, hT₀, hT,
    fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    isProbabilityMeasure_fullPmInstMeasure μ hT₀ T_π,
    isProbabilityMeasure_fullPmTargetMeasure μ T_π₀ hT, fun habs ↦ ?_⟩
  let S : Set (Bool × ℝ × ℝ) := Set.univ ×ˢ (({0} : Set ℝ) ×ˢ Set.univ)
  have hS : MeasurableSet S :=
    MeasurableSet.univ.prod ((measurableSet_singleton (0 : ℝ)).prod MeasurableSet.univ)
  have hinst0 : fullPmInstMeasure μ T_π₀ T_π S = 0 := by
    rw [← lintegral_indicator_one hS,
      lintegral_fullPmInstMeasure μ T_π₀ T_π (measurable_one.indicator hS)]
    have hpt : ∀ (b : Bool) (u : ℝ),
        ENNReal.ofReal u * (∫⁻ v, S.indicator 1 (b, u, v) ∂T_π b) = 0 := fun b u ↦ by
      by_cases hu : u = 0
      · simp [hu]
      · simp [show ∀ v : ℝ, (b, u, v) ∉ S from fun _ hmem ↦ hu hmem.2.1]
    simp_rw [hpt]; simp
  have htarg_pos : fullPmTargetMeasure μ T_π₀ T_π S ≠ 0 := by
    rw [← lintegral_indicator_one hS,
      lintegral_fullPmTargetMeasure μ T_π₀ T_π (measurable_one.indicator hS)]
    have hinner : ∀ (b : Bool) (u : ℝ),
        (∫⁻ v, ENNReal.ofReal v * S.indicator 1 (b, u, v) ∂T_π b) =
          ({0} : Set ℝ).indicator 1 u := fun b u ↦ by
      rw [Kernel.const_apply, lintegral_dirac]
      by_cases hu : u = 0
      · subst hu; simp [S]
      · simp [hu, show (b, u, (1 : ℝ)) ∉ S from fun hmem ↦ hu hmem.2.1]
    have hu_eval : ∀ b : Bool, (∫⁻ u, ({0} : Set ℝ).indicator 1 u ∂T_π₀ b) = 2⁻¹ := fun b ↦ by
      rw [Kernel.const_apply, lintegral_indicator_one (measurableSet_singleton 0)]
      simp [halfDiracAdd]
    simp_rw [hinner, hu_eval, lintegral_const, measure_univ, mul_one]
    exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top
  exact htarg_pos (habs hinst0)

/-- Concrete `[Nontrivial]` positive witness on `Bool` with a genuinely non-deterministic
(`variance > 0`) unbiased density estimator `T_π`, exercising `IsUnbiasedDensityKernel`,
`pmRepKernel`, `isUnbiasedRepKernel_pmRepKernel`, and `map_fst_imcInvariantMeasure_pmRepKernel`. -/
theorem exists_nontrivial_pmRepKernel_bool :
    ∃ (μ : Measure Bool) (p p₀ : Bool → ℝ) (T_π : Kernel Bool ℝ)
      (Q : Kernel Bool Bool) (κ : ℝ),
      Nontrivial Bool ∧ 0 < κ ∧ IsUnbiasedDensityKernel T_π p ∧
      (∀ b : Bool, 0 < variance id (T_π b)) ∧
      IsUnbiasedRepKernel (pmRepKernel p₀ κ T_π) (fun b ↦ κ * p b / p₀ b) ∧
      IsProbabilityMeasure
        (imcInvariantMeasure (μ.withDensity (fun b ↦ ENNReal.ofReal (p₀ b)))
          (pmRepKernel p₀ κ T_π) κ) ∧
      (imcKernel Q (pmRepKernel p₀ κ T_π)).Invariant
        (imcInvariantMeasure (μ.withDensity (fun b ↦ ENNReal.ofReal (p₀ b)))
          (pmRepKernel p₀ κ T_π) κ) ∧
      (imcInvariantMeasure (μ.withDensity (fun b ↦ ENNReal.ofReal (p₀ b)))
        (pmRepKernel p₀ κ T_π) κ).map Prod.fst =
          μ.withDensity (fun b ↦ ENNReal.ofReal (p b)) := by
  let μ : Measure Bool := uniformBoolMeasure
  let p₀ : Bool → ℝ := fun _ ↦ 1
  let p : Bool → ℝ := fun b ↦ if b then 4 / 3 else 2 / 3
  let T_π : Kernel Bool ℝ :=
    { toFun := fun b ↦ if b then halfDiracAdd (2 / 3) 2 else halfDiracAdd (1 / 3) 1
      measurable' := measurable_of_countable _ }
  have hT_markov : IsMarkovKernel T_π := ⟨fun b ↦ by cases b <;> dsimp [T_π] <;> infer_instance⟩
  have hT : IsUnbiasedDensityKernel T_π p := by
    rw [isUnbiasedDensityKernel_iff]
    refine ⟨hT_markov, fun b ↦ by cases b <;> norm_num [p],
      fun b ↦ by cases b <;> exact ae_nonneg_halfDiracAdd (by norm_num) (by norm_num),
      fun b ↦ by
        cases b <;> {
          change ∫⁻ w, ENNReal.ofReal w ∂(halfDiracAdd _ _) = _
          rw [lintegral_ofReal_halfDiracAdd (by norm_num) (by norm_num)]; norm_num [p] }⟩
  have hvar_pos : ∀ b : Bool, 0 < variance id (T_π b) := fun b ↦ by
    cases b <;> exact variance_id_halfDiracAdd_pos (by norm_num)
  have hwd0 : μ.withDensity (fun b ↦ ENNReal.ofReal (p₀ b)) = μ := by simp [p₀]
  have hprob0 : IsProbabilityMeasure (μ.withDensity (fun b ↦ ENNReal.ofReal (p₀ b))) := by
    rw [hwd0]; infer_instance
  have hprob1 : IsProbabilityMeasure (μ.withDensity (fun b ↦ ENNReal.ofReal (p b))) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_fintype,
      Fintype.sum_bool, uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
    have h2inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two]; norm_num
    rw [h2inv, show p true = 4 / 3 from rfl, show p false = 2 / 3 from rfl,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4 / 3),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hQ_inv : swapBoolKernel.Invariant (μ.withDensity (fun b ↦ ENNReal.ofReal (p₀ b))) := by
    rw [hwd0]; exact invariant_swapBoolKernel_uniformBoolMeasure
  have hκ : (0 : ℝ) < 3 / 2 := by norm_num
  obtain ⟨hprob_bar, hinv_bar, hmap_bar⟩ :=
    map_fst_imcInvariantMeasure_pmRepKernel μ measurable_const (fun _ ↦ zero_lt_one) hκ hT hQ_inv
  exact ⟨μ, p, p₀, T_π, swapBoolKernel, 3 / 2, inferInstance, hκ, hT, hvar_pos,
    isUnbiasedRepKernel_pmRepKernel measurable_const (fun _ ↦ zero_lt_one) hκ.le hT,
    hprob_bar, hinv_bar, hmap_bar⟩

/-- Concrete `[Nontrivial]` negative witness on `Bool` refuting `IsUnbiasedDensityKernel`. -/
theorem exists_not_isUnbiasedDensityKernel_bool :
    ∃ (T : Kernel Bool ℝ) (p : Bool → ℝ),
      Nontrivial Bool ∧ IsMarkovKernel T ∧ (∀ b, 0 ≤ p b) ∧ (∀ b, ∀ᵐ w ∂(T b), 0 ≤ w) ∧
        ¬ IsUnbiasedDensityKernel T p := by
  refine ⟨Kernel.const Bool (Measure.dirac (0 : ℝ)), fun _ ↦ 1, inferInstance, inferInstance,
    fun _ ↦ zero_le_one, fun _ ↦ ?_, fun h ↦ ?_⟩
  · rw [Kernel.const_apply, ae_dirac_iff measurableSet_Ici]
  · have h0 := h.lintegral_ofReal_eq true; simp at h0

/-- Concrete `[Nontrivial]` negative witness on `Bool` refuting `IsUnbiasedRepKernel` for
`pmRepKernel` when the density estimator `T_π` is biased. -/
theorem exists_not_isUnbiasedRepKernel_pmRepKernel_bool :
    ∃ (p p₀ : Bool → ℝ) (κ : ℝ) (T_π : Kernel Bool ℝ),
      Nontrivial Bool ∧ 0 < κ ∧ (∀ b, 0 < p₀ b) ∧ (∀ b, 0 ≤ p b) ∧
      IsMarkovKernel (pmRepKernel p₀ κ T_π) ∧
      ¬ IsUnbiasedRepKernel (pmRepKernel p₀ κ T_π) (fun b ↦ κ * p b / p₀ b) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, 1, Kernel.const Bool (Measure.dirac (2 : ℝ)),
    inferInstance, zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ zero_le_one, inferInstance, fun h ↦ ?_⟩
  have hlin := h.lintegral_eq true
  rw [pmRepKernel_of_dirac (p := fun _ ↦ (2 : ℝ)) measurable_const zero_le_one zero_lt_one
    (by norm_num) (Kernel.const_apply _ _),
    lintegral_natCast_shiftedBernoulliNatMeasure (by norm_num)] at hlin
  norm_num at hlin

end Witnesses

end Papers.arxiv_2207_08271
