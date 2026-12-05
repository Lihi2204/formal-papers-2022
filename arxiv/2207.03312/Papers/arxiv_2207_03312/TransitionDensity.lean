module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Backhoff-Veraguas, Clara Unterberger,
   "On the specific relative entropy between martingale diffusions on the line",
   arXiv:2207.03312v2, https://arxiv.org/abs/2207.03312, DOI: https://doi.org/10.1214/23-ecp548.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.Bridge
public import Papers.arxiv_2207_03312.MarkovProperty

import PaperLib.Probability.StochasticCalculus.Girsanov
import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Global Transition Density Representation and Two-Sided Heat-Kernel Estimates

This module constructs the canonical continuous everywhere-positive transition density function
for one-dimensional martingale diffusions $dM_t = \sigma(M_t)\,\mathrm{d}B_t$ under
`Papers.«arxiv-2207.03312».IsBoundedC2Coeff` and proves the global geodesic and Euclidean Gaussian
transition density bounds in `arXiv:2207.03312`:

1. **Explicit constants, Lamperti potential, and reduced-potential bounds**:
   `densityUpperConst`, `densityLowerConst`, `lampertiPotential`, joint continuity, two-sided
   bounds, and the counterexample `exists_counterexample_lemma1_proof_step_delta_mul`.
2. **FTC identity, Girsanov–Itô representation, and expectation upper bound**:
   `integral_lampertiReducedDrift_zero`, `exp_integral_lampertiReducedDrift_zero`,
   `lintegral_comp_solvesMartingaleDiffSDE_eq_girsanov`,
   `integral_comp_solvesMartingaleDiffSDE_eq_girsanov`, and
   `integral_comp_solvesMartingaleDiffSDE_le_exp_mul`.
3. **Brownian-bridge density, kernel identification, and global heat-kernel bounds**:
   `lampertiBridgeFactor`, `martingaleTransitionDensity`, `diffKernel_eq_withDensity`,
   `solvesMartingaleDiffSDE_map_eval_eq_withDensity`, `martingaleTransitionDensity_bounds`,
   `exists_martingaleTransitionDensity_bounds`, `martingaleTransitionDensity_euclidean_bounds`,
   and `exists_martingaleTransitionDensity_euclidean_bounds`.

## Source correspondence

* `arXiv:2207.03312v2` (`Preprint.tex`):
  * Lemma 1 (ll. 174–184) and proof (ll. 190–266, Equations (4)–(6)):
    `densityUpperConst`, `densityLowerConst`, `lampertiPotential`, `lampertiBridgeFactor`,
    `martingaleTransitionDensity`, `integral_comp_solvesMartingaleDiffSDE_eq_girsanov`,
    `integral_comp_solvesMartingaleDiffSDE_le_exp_mul`, `diffKernel_eq_withDensity`,
    `martingaleTransitionDensity_bounds`, `exists_martingaleTransitionDensity_bounds`.
  * Lemma 2 (ll. 402–409): `martingaleTransitionDensity_euclidean_bounds`,
    `exists_martingaleTransitionDensity_euclidean_bounds`.

## Formalization notes

* `Preprint.tex` ll. 258 & 265 (proof of Lemma 1): bounding $\frac{1}{2}(\sigma\sigma'')$
  from below uses $\sigma < \delta^{-1}$ and $|\sigma''| < L$, giving
  $-b' - b^2 \ge -(L/(2\delta) + L^2/4)$ and $C_2 = L/(4\delta) + L^2/8$ rather than
  $-(L\delta/2 + L^2/4)$ and $L\delta/4 + L^2/8$
  (`exists_counterexample_lemma1_proof_step_delta_mul`). Lemma 1 (`∃ C₁ C₂`) holds intact.
-/

public section

namespace Papers.arxiv_2207_03312

open ProbabilityTheory Filter MeasureTheory Set Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### 1. Explicit constants, Lamperti potential, bounds, and proof-step counterexample -/

section PotentialBounds

/-- Upper exponential growth constant $L / (4\delta)$ for the transition density bound. -/
def densityUpperConst (δ L : ℝ) : ℝ := L / (4 * δ)

/-- Definitional expansion of `densityUpperConst`. -/
theorem densityUpperConst_def (δ L : ℝ) : densityUpperConst δ L = L / (4 * δ) := by rfl

/-- Strict positivity of `densityUpperConst δ L` under `IsBoundedC2Coeff δ L σ`. -/
theorem densityUpperConst_pos {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ) :
    0 < densityUpperConst δ L := div_pos hσ.L_pos (mul_pos (by norm_num) hσ.delta_pos)

/-- Lower exponential decay constant $L / (4\delta) + L^2 / 8$ for the transition density bound. -/
def densityLowerConst (δ L : ℝ) : ℝ := L / (4 * δ) + L ^ 2 / 8

/-- Definitional expansion of `densityLowerConst`. -/
theorem densityLowerConst_def (δ L : ℝ) : densityLowerConst δ L = L / (4 * δ) + L ^ 2 / 8 := by rfl

/-- `densityUpperConst δ L` is bounded above by `densityLowerConst δ L`. -/
theorem densityUpperConst_le_densityLowerConst (δ L : ℝ) :
    densityUpperConst δ L ≤ densityLowerConst δ L := by
  rw [densityUpperConst_def, densityLowerConst_def]; nlinarith [sq_nonneg L]

/-- Strict positivity of `densityLowerConst δ L` under `IsBoundedC2Coeff δ L σ`. -/
theorem densityLowerConst_pos {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ) :
    0 < densityLowerConst δ L :=
  (densityUpperConst_pos hσ).trans_le (densityUpperConst_le_densityLowerConst δ L)

private lemma lampertiTransform_eq_sub_zero {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hσ_pos : ∀ u : ℝ, 0 < σ u) (x u : ℝ) :
    lampertiTransform σ x u = lampertiTransform σ 0 u - lampertiTransform σ 0 x := by
  have hint : Continuous (fun v ↦ (σ v)⁻¹) := hσ.inv₀ fun v ↦ (hσ_pos v).ne'
  rw [lampertiTransform_apply, lampertiTransform_apply, lampertiTransform_apply,
    intervalIntegral.integral_interval_sub_left (hint.intervalIntegrable 0 u)
      (hint.intervalIntegrable 0 x)]

private lemma lampertiInv_eq_zero_anchor {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (x z : ℝ) : lampertiInv σ x z = lampertiInv σ 0 (z + lampertiTransform σ 0 x) := by
  have h1 : lampertiTransform σ x (lampertiInv σ 0 (z + lampertiTransform σ 0 x)) = z := by
    rw [lampertiTransform_eq_sub_zero hσ.continuous hσ.pos, lampertiTransform_lampertiInv hσ]; ring
  calc lampertiInv σ x z
      = lampertiInv σ x (lampertiTransform σ x (lampertiInv σ 0 (z + lampertiTransform σ 0 x))) :=
        by rw [h1]
    _ = lampertiInv σ 0 (z + lampertiTransform σ 0 x) :=
        lampertiInv_lampertiTransform hσ.contDiff_one hσ.pos x _

private lemma lampertiReducedDrift_zero_shift {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (x z : ℝ) :
    lampertiReducedDrift 0 σ x z = lampertiReducedDrift 0 σ 0 (z + lampertiTransform σ 0 x) := by
  rw [lampertiReducedDrift_zero_apply, lampertiReducedDrift_zero_apply,
    lampertiInv_eq_zero_anchor hσ]

/-- Reduced Girsanov–Itô potential $-\frac{1}{2}(b'(z) + b(z)^2)$ anchored at `x`. -/
def lampertiPotential (σ : ℝ → ℝ) (x z : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (deriv (lampertiReducedDrift 0 σ x) z + (lampertiReducedDrift 0 σ x z) ^ 2)

/-- Definitional expansion of `lampertiPotential`. -/
theorem lampertiPotential_def (σ : ℝ → ℝ) : lampertiPotential σ = fun x z ↦
    -(1 / 2 : ℝ) * (deriv (lampertiReducedDrift 0 σ x) z + (lampertiReducedDrift 0 σ x z) ^ 2) :=
  by rfl

/-- Pointwise evaluation of `lampertiPotential`. -/
@[simp, grind =]
theorem lampertiPotential_apply (σ : ℝ → ℝ) (x z : ℝ) : lampertiPotential σ x z =
    -(1 / 2 : ℝ) * (deriv (lampertiReducedDrift 0 σ x) z + (lampertiReducedDrift 0 σ x z) ^ 2) :=
  by rfl

/-- Explicit expression for `lampertiPotential` in terms of `σ`, `σ'`, `σ''`, and `lampertiInv`. -/
theorem lampertiPotential_eq_of_isBoundedC2Coeff {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x z : ℝ) :
    lampertiPotential σ x z =
      (1 / 4 : ℝ) * (deriv (deriv σ) (lampertiInv σ x z) * σ (lampertiInv σ x z)) -
        (1 / 8 : ℝ) * (deriv σ (lampertiInv σ x z)) ^ 2 := by
  rw [lampertiPotential_apply, deriv_lampertiReducedDrift_zero hσ x z,
    lampertiReducedDrift_zero_apply σ x z]; ring

/-- Joint continuity of `(x, z) ↦ lampertiPotential σ x z` on `ℝ × ℝ` under `IsBoundedC2Coeff`. -/
theorem continuous_lampertiPotential_prod {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ) :
    Continuous (fun p : ℝ × ℝ ↦ lampertiPotential σ p.1 p.2) := by
  have hΨ : Continuous (fun p : ℝ × ℝ ↦ lampertiInv σ p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ lampertiInv σ p.1 p.2) =
        fun p ↦ lampertiInv σ 0 (p.2 + lampertiTransform σ 0 p.1) :=
      funext fun p ↦ lampertiInv_eq_zero_anchor hσ p.1 p.2
    rw [heq]
    exact (contDiff_lampertiInv_of_isBoundedC2Coeff hσ 0).continuous.comp (continuous_snd.add
      ((contDiff_lampertiTransform hσ.contDiff_one hσ.pos 0).continuous.comp continuous_fst))
  have heq : (fun p : ℝ × ℝ ↦ lampertiPotential σ p.1 p.2) = fun p : ℝ × ℝ ↦
      (1 / 4 : ℝ) * (deriv (deriv σ) (lampertiInv σ p.1 p.2) * σ (lampertiInv σ p.1 p.2)) -
        (1 / 8 : ℝ) * (deriv σ (lampertiInv σ p.1 p.2)) ^ 2 :=
    funext fun p ↦ lampertiPotential_eq_of_isBoundedC2Coeff hσ p.1 p.2
  rw [heq]
  exact ((continuous_const (X := ℝ × ℝ) (y := (1 / 4 : ℝ))).mul
    ((hσ.continuous_deriv_deriv.comp hΨ).mul (hσ.continuous.comp hΨ))).sub
      ((continuous_const (X := ℝ × ℝ) (y := (1 / 8 : ℝ))).mul
        ((hσ.continuous_deriv.comp hΨ).pow 2))

/-- Continuity of `z ↦ lampertiPotential σ x z` under `IsBoundedC2Coeff`. -/
theorem continuous_lampertiPotential {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (x : ℝ) : Continuous (lampertiPotential σ x) := by
  have hΨ := (contDiff_lampertiInv_of_isBoundedC2Coeff hσ x).continuous
  have heq : lampertiPotential σ x = fun z ↦
      (1 / 4 : ℝ) * (deriv (deriv σ) (lampertiInv σ x z) * σ (lampertiInv σ x z)) -
        (1 / 8 : ℝ) * (deriv σ (lampertiInv σ x z)) ^ 2 :=
    funext (lampertiPotential_eq_of_isBoundedC2Coeff hσ x)
  rw [heq]
  exact ((continuous_const (X := ℝ) (y := (1 / 4 : ℝ))).mul
    ((hσ.continuous_deriv_deriv.comp hΨ).mul (hσ.continuous.comp hΨ))).sub
      ((continuous_const (X := ℝ) (y := (1 / 8 : ℝ))).mul ((hσ.continuous_deriv.comp hΨ).pow 2))

/-- Global upper bound `lampertiPotential σ x z ≤ densityUpperConst δ L`. -/
theorem lampertiPotential_le {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ) (x z : ℝ) :
    lampertiPotential σ x z ≤ densityUpperConst δ L := by
  rw [lampertiPotential_apply, densityUpperConst_def]
  have hdiv : L / (4 * δ) = (1 / 2) * (L / (2 * δ)) := by ring
  linarith [neg_abs_le (deriv (lampertiReducedDrift 0 σ x) z),
    abs_deriv_lampertiReducedDrift_zero_le hσ x z, sq_nonneg (lampertiReducedDrift 0 σ x z)]

/-- Global lower bound `-densityLowerConst δ L ≤ lampertiPotential σ x z`. -/
theorem neg_densityLowerConst_le_lampertiPotential {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x z : ℝ) :
    -densityLowerConst δ L ≤ lampertiPotential σ x z := by
  have hd := (le_abs_self _).trans (abs_deriv_lampertiReducedDrift_zero_le hσ x z)
  have hb_sq : (lampertiReducedDrift 0 σ x z) ^ 2 ≤ (L / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_lampertiReducedDrift_zero_le hσ x z) 2
  rw [lampertiPotential_apply, densityLowerConst_def]
  have hdiv : L / (4 * δ) = (1 / 2) * (L / (2 * δ)) := by ring
  nlinarith

/-- Uniformly elliptic $C^2$ regularity witness `u ↦ 2 + Real.cos u` for `(δ, L) = (1 / 4, 2)`. -/
theorem isBoundedC2Coeff_two_add_cos :
    IsBoundedC2Coeff (1 / 4) 2 (fun u : ℝ ↦ 2 + Real.cos u) := by
  have hd1 : deriv (fun u : ℝ ↦ 2 + Real.cos u) = fun u ↦ -Real.sin u :=
    funext fun u ↦ ((Real.hasDerivAt_cos u).const_add 2).deriv
  have hd2 : deriv (deriv (fun u : ℝ ↦ 2 + Real.cos u)) = fun u ↦ -Real.cos u := by
    rw [hd1]; exact funext fun u ↦ (Real.hasDerivAt_sin u).neg.deriv
  refine isBoundedC2Coeff_of_bounds (by norm_num) (by norm_num)
    (contDiff_const.add Real.contDiff_cos) (fun u ↦ by
      have hc := Real.cos_mem_Icc u
      constructor <;> linarith [hc.1, hc.2, show (1 / 4 : ℝ)⁻¹ = 4 by norm_num])
    (M₁ := 1) (by norm_num) (fun u ↦ by rw [hd1, abs_neg]; exact Real.abs_sin_le_one u)
    (M₂ := 1) (by norm_num) (fun u ↦ by rw [hd2, abs_neg]; exact Real.abs_cos_le_one u)

/-- Genuine-carrier counterexample showing that `-b'(0) - b(0)^2` falls strictly below
`-(L * δ / 2 + L ^ 2 / 4)` for `σ(u) = 2 + cos u` under `IsBoundedC2Coeff (1 / 4) 2 σ`. -/
theorem exists_counterexample_lemma1_proof_step_delta_mul :
    let σ : ℝ → ℝ := fun u ↦ 2 + Real.cos u
    IsBoundedC2Coeff (1 / 4) 2 σ ∧
      -deriv (lampertiReducedDrift 0 σ 0) 0 - (lampertiReducedDrift 0 σ 0 0) ^ 2 <
        -((2 : ℝ) * (1 / 4) / 2 + (2 : ℝ) ^ 2 / 4) := by
  intro σ
  have hσ := isBoundedC2Coeff_two_add_cos
  have hΨ0 : lampertiInv σ 0 0 = 0 := by
    simpa only [lampertiTransform_self] using
      lampertiInv_lampertiTransform hσ.contDiff_one hσ.pos 0 0
  have hd1 : deriv σ = fun u ↦ -Real.sin u :=
    funext fun u ↦ ((Real.hasDerivAt_cos u).const_add 2).deriv
  have hd2 : deriv (deriv σ) 0 = -1 := by rw [hd1]; simp
  have hb0 : lampertiReducedDrift 0 σ 0 0 = 0 := by
    rw [lampertiReducedDrift_zero_apply, hΨ0, hd1]; simp
  have hdb0 : deriv (lampertiReducedDrift 0 σ 0) 0 = 3 / 2 := by
    rw [deriv_lampertiReducedDrift_zero hσ 0 0, hΨ0, hd2, Real.cos_zero]; norm_num
  exact ⟨hσ, by rw [hdb0, hb0]; norm_num⟩

end PotentialBounds

/-! ### 2. FTC identity, Girsanov–Itô representation, and expectation upper bound -/

section GirsanovItoRepresentation

private abbrev gluedNatFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → C(unitInterval, ℝ))) :=
  Filtration.natural gluedWienerProcess fun s ↦ (measurable_gluedWienerProcess s).stronglyMeasurable

private lemma isFilteredPreBrownian_glued :
    IsFilteredPreBrownianReal gluedNatFiltration gluedWienerProcess stdWienerInfinitePi :=
  isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural _

private lemma hasDerivAt_neg_half_log_sigma_lampertiInv {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x u : ℝ) :
    HasDerivAt (fun z ↦ -(1 / 2 : ℝ) * (Real.log (σ (lampertiInv σ x z)) - Real.log (σ x)))
      (lampertiReducedDrift 0 σ x u) u := by
  have hdσ : HasDerivAt σ (deriv σ (lampertiInv σ x u)) (lampertiInv σ x u) :=
    (hσ.contDiff_two.differentiable (by decide) _).hasDerivAt
  have hdlog := (hdσ.comp u (hasDerivAt_lampertiInv_of_isBoundedC2Coeff hσ x u)).log (hσ.ne_zero _)
  dsimp only [Function.comp_apply] at hdlog
  rw [mul_div_cancel_right₀ _ (hσ.ne_zero _)] at hdlog
  simpa only [lampertiReducedDrift_zero_apply] using
    (hdlog.sub_const (Real.log (σ x))).const_mul (-(1 / 2 : ℝ))

/-- Closed-form primitive of `lampertiReducedDrift 0 σ x` via the logarithm of `σ ∘ lampertiInv`. -/
theorem integral_lampertiReducedDrift_zero {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x z : ℝ) :
    (∫ u in (0 : ℝ)..z, lampertiReducedDrift 0 σ x u) =
      -(1 / 2 : ℝ) * Real.log (σ (lampertiInv σ x z) / σ x) := by
  have hΨ0 : lampertiInv σ x 0 = x := by
    simpa only [lampertiTransform_self] using
      lampertiInv_lampertiTransform hσ.contDiff_one hσ.pos x x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hasDerivAt_neg_half_log_sigma_lampertiInv hσ x u)
      ((lipschitzWith_lampertiReducedDrift_zero hσ x).continuous.intervalIntegrable 0 z),
    hΨ0, sub_self, mul_zero, sub_zero, Real.log_div (hσ.ne_zero _) (hσ.ne_zero _)]

/-- Exponential form of the primitive of `lampertiReducedDrift 0 σ x`. -/
theorem exp_integral_lampertiReducedDrift_zero {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x z : ℝ) :
    Real.exp (∫ u in (0 : ℝ)..z, lampertiReducedDrift 0 σ x u) =
      Real.sqrt (σ x / σ (lampertiInv σ x z)) := by
  rw [integral_lampertiReducedDrift_zero hσ x z, Real.log_div (hσ.ne_zero _) (hσ.ne_zero _),
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos (hσ.pos x) (hσ.pos _)),
    Real.log_div (hσ.ne_zero _) (hσ.ne_zero _)]
  congr 1; ring

private lemma map_coe_nnvolume_Ioc_zero (T : ℝ≥0) :
    (nnvolume.restrict (Ioc 0 T)).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) (T : ℝ)) := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (T : ℝ) = Ioc 0 T := by
    ext s; simp [NNReal.coe_le_coe]
  have hsub : Ioc (0 : ℝ) (T : ℝ) ⊆ Ici (0 : ℝ) := fun _ hx ↦ hx.1.le
  rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
    map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]

private lemma integrableOn_Ioc_nnvolume_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    IntegrableOn f (Ioc 0 T) nnvolume := by
  have hint : IntegrableOn (fun s : ℝ ↦ f s.toNNReal) (Ioc (0 : ℝ) (T : ℝ)) volume :=
    (hf.comp continuous_real_toNNReal).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [IntegrableOn, ← map_coe_nnvolume_Ioc_zero] at hint
  exact (NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mp hint).congr
    (.of_forall fun s ↦ by simp [Real.toNNReal_coe])

private lemma integral_Ioc_nnvolume_eq_intervalIntegral {f : ℝ≥0 → ℝ} (T : ℝ≥0) :
    (∫ s in Ioc 0 T, f s ∂nnvolume) = ∫ s in (0 : ℝ)..(T : ℝ), f s.toNNReal := by
  have hmap := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := nnvolume.restrict (Ioc 0 T)) (g := fun s : ℝ ↦ f s.toNNReal)
  rw [map_coe_nnvolume_Ioc_zero] at hmap
  rw [intervalIntegral.integral_of_le T.coe_nonneg, hmap]
  exact integral_congr_ae (.of_forall fun s ↦ by simp [Real.toNNReal_coe])

private lemma isStronglyPredictable_reducedDrift_glued {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) :
    IsStronglyPredictable gluedNatFiltration
      (fun s ω ↦ lampertiReducedDrift 0 σ x (gluedWienerProcess s ω)) :=
  (lipschitzWith_lampertiReducedDrift_zero hσ x).continuous.comp_stronglyMeasurable
    ((Filtration.stronglyAdapted_natural _).isStronglyPredictable_of_continuous
      continuous_gluedWienerProcess)

private lemma ae_stochasticExp_lampertiReducedDrift_eq {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) :
    ∀ᵐ ω ∂stdWienerInfinitePi, ∀ T : ℝ≥0,
      isFilteredPreBrownian_glued.stochasticExp
          (fun s ω' ↦ lampertiReducedDrift 0 σ x (gluedWienerProcess s ω')) T ω =
        Real.exp ((∫ u in (0 : ℝ)..(gluedWienerProcess T ω), lampertiReducedDrift 0 σ x u) +
          ∫ s in (0 : ℝ)..(T : ℝ), lampertiPotential σ x (gluedWienerProcess s.toNNReal ω)) := by
  let b := lampertiReducedDrift 0 σ x
  let F : ℝ → ℝ := fun z ↦ -(1 / 2 : ℝ) * (Real.log (σ (lampertiInv σ x z)) - Real.log (σ x))
  have hF_eq : ∀ z : ℝ, F z = ∫ u in (0 : ℝ)..z, b u := fun z ↦ by
    rw [integral_lampertiReducedDrift_zero hσ x z, Real.log_div (hσ.ne_zero _) (hσ.ne_zero _)]
  have hF_cd : ContDiff ℝ 2 F := contDiff_const.mul
    (((hσ.contDiff_two.comp (contDiff_lampertiInv_of_isBoundedC2Coeff hσ x)).log
      fun _ ↦ hσ.ne_zero _).sub contDiff_const)
  have hdF : deriv F = b := funext fun z ↦ (hasDerivAt_neg_half_log_sigma_lampertiInv hσ x z).deriv
  have hB_ito := IsItoProcess.of_brownian isFilteredPreBrownian_glued
    (.of_forall continuous_gluedWienerProcess)
    ((Filtration.stronglyAdapted_natural _).isStronglyPredictable_of_continuous
      continuous_gluedWienerProcess)
  have hF_ito : IsItoProcess gluedNatFiltration gluedWienerProcess stdWienerInfinitePi
      (fun t ω ↦ F (gluedWienerProcess t ω))
      (fun t ω ↦ (1 / 2 : ℝ) * deriv b (gluedWienerProcess t ω))
      (fun t ω ↦ b (gluedWienerProcess t ω)) := by
    convert hB_ito.comp_contDiff hF_cd using 1 <;> (ext t ω; simp [hdF])
  filter_upwards [hF_ito.eq_indist] with ω hito T
  have hF0 : F (gluedWienerProcess 0 ω) = 0 := by
    rw [gluedWienerProcess_zero, hF_eq 0, intervalIntegral.integral_same]
  have hH_loc :
      isFilteredPreBrownian_glued.localItoIntegral (fun s ω' ↦ b (gluedWienerProcess s ω')) T ω =
        (∫ u in (0 : ℝ)..(gluedWienerProcess T ω), b u) -
          ∫ s in Ioc 0 T, (1 / 2 : ℝ) * deriv b (gluedWienerProcess s ω) ∂nnvolume := by
    have hit := hito T; rw [← hF_eq, hit, hF0, zero_add]; linarith
  have hcont_db : Continuous (deriv b) := by
    rw [← hdF]; exact (hF_cd.deriv' (n := 1)).continuous_deriv (by decide)
  have hint1 := integrableOn_Ioc_nnvolume_of_continuous
    (f := fun s ↦ (1 / 2 : ℝ) * deriv b (gluedWienerProcess s ω))
    (continuous_const.mul (hcont_db.comp (continuous_gluedWienerProcess ω))) T
  have hint2 := integrableOn_Ioc_nnvolume_of_continuous
    (f := fun s ↦ (1 / 2 : ℝ) * (b (gluedWienerProcess s ω)) ^ 2) (continuous_const.mul
      (((lipschitzWith_lampertiReducedDrift_zero hσ x).continuous.comp
        (continuous_gluedWienerProcess ω)).pow 2)) T
  rw [isFilteredPreBrownian_glued.stochasticExp_apply, itoQuadVar_apply, hH_loc,
    ← integral_const_mul]; congr 1
  have hcomb : -((∫ s in Ioc 0 T, (1 / 2 : ℝ) * deriv b (gluedWienerProcess s ω) ∂nnvolume) +
        ∫ s in Ioc 0 T, (1 / 2 : ℝ) * (b (gluedWienerProcess s ω)) ^ 2 ∂nnvolume) =
      ∫ s in (0 : ℝ)..(T : ℝ), lampertiPotential σ x (gluedWienerProcess s.toNNReal ω) := by
    rw [← integral_add hint1 hint2, ← integral_neg,
      ← integral_Ioc_nnvolume_eq_intervalIntegral
        (f := fun s ↦ lampertiPotential σ x (gluedWienerProcess s ω)) T]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [lampertiPotential_apply]; ring
  linarith

private lemma diffKernel_eq_map_girsanovMeasure {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (t : unitInterval) (x : ℝ) :
    let H := fun s ω ↦ lampertiReducedDrift 0 σ x (gluedWienerProcess s ω)
    let T := unitInterval.toNNReal t
    diffKernel σ t x =
      (girsanovMeasure stdWienerInfinitePi (isFilteredPreBrownian_glued.stochasticExp H) T).map
        (fun ω ↦ lampertiInv σ x (gluedWienerProcess T ω)) := by
  intro H T
  let b := lampertiReducedDrift 0 σ x
  let b₀ := lampertiReducedDrift 0 σ 0
  let y₀ := lampertiTransform σ 0 x
  have hH_sp := isStronglyPredictable_reducedDrift_glued hσ x
  have hH_lbi : LocallyBrownianIntegrable gluedNatFiltration stdWienerInfinitePi H :=
    BrownianIntegrable.locallyBrownianIntegrable ⟨hH_sp, fun S ↦
      MemLp.of_bound (hH_sp.mono gluedNatFiltration.predictable_le_prod).aestronglyMeasurable
        (L / 2) (.of_forall fun _ ↦
          (Real.norm_eq_abs _).trans_le (abs_lampertiReducedDrift_zero_le hσ x _))⟩
  obtain ⟨_, _, _, _, hWH_br⟩ :=
    isFilteredPreBrownian_glued.isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc
      (.of_forall continuous_gluedWienerProcess) hH_lbi (T := T) (K := L / 2)
      fun s _ ω ↦ abs_lampertiReducedDrift_zero_le hσ x (gluedWienerProcess s ω)
  let W_H := girsanovDrift gluedWienerProcess H T
  have hWH_cont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ W_H s ω) := fun ω ↦ by
    have hprim := intervalIntegral.continuous_primitive (fun a c ↦
      ((lipschitzWith_lampertiReducedDrift_zero hσ x).continuous.comp
        ((continuous_gluedWienerProcess ω).comp continuous_real_toNNReal)).intervalIntegrable
          (μ := volume) a c) 0
    have heq : (fun s : ℝ≥0 ↦ W_H s ω) = fun s : ℝ≥0 ↦ gluedWienerProcess s ω -
        ∫ r in (0 : ℝ)..((min s T : ℝ≥0) : ℝ), b (gluedWienerProcess r.toNNReal ω) := by
      ext s; dsimp only [W_H]; rw [girsanovDrift_apply, integral_Ioc_nnvolume_eq_intervalIntegral]
    rw [heq]; exact (continuous_gluedWienerProcess ω).sub (hprim.comp
      (NNReal.continuous_coe.comp (continuous_id.min (continuous_const (y := T)))))
  let γ_H := unitIntervalRestrict W_H hWH_cont
  have hlaw_γH := hasLaw_unitIntervalRestrict_stdWienerMeasure hWH_br.1 hWH_cont
  have hpath_eq : ∀ ω,
      lampertiInv σ x (gluedWienerProcess T ω) = lampertiPathFlow σ x (γ_H ω) t := fun ω ↦ by
    let w_B : ℝ≥0 → ℝ := fun s ↦
      gluedWienerProcess s ω - ∫ r in (0 : ℝ)..(s : ℝ), b (gluedWienerProcess r.toNNReal ω)
    have hUB_sol : SolvesPathwiseAdditiveSDE b₀ y₀ w_B (fun s ↦ gluedWienerProcess s ω + y₀) := by
      refine ⟨(continuous_gluedWienerProcess ω).add continuous_const, fun s ↦ ?_⟩
      have hcongr : (∫ r in (0 : ℝ)..(s : ℝ), b₀ (gluedWienerProcess r.toNNReal ω + y₀)) =
          ∫ r in (0 : ℝ)..(s : ℝ), b (gluedWienerProcess r.toNNReal ω) :=
        intervalIntegral.integral_congr fun r _ ↦
          (lampertiReducedDrift_zero_shift hσ x (gluedWienerProcess r.toNNReal ω)).symm
      have hwB0 : w_B 0 = 0 := by simp [w_B, gluedWienerProcess_zero]
      rw [hcongr, hwB0]; dsimp only [w_B]; ring
    have hlip₀ := lipschitzWith_lampertiReducedDrift_zero hσ 0
    have hb₀ : ∀ y₁ y₂, |b₀ y₁ - b₀ y₂| ≤ (L / (2 * δ)) * |y₁ - y₂| := fun y₁ y₂ ↦ by
      simpa only [Real.dist_eq, NNReal.coe_mk] using hlip₀.dist_le_mul y₁ y₂
    have hT_le : T ≤ 1 := NNReal.coe_le_coe.mp (unitInterval.le_one t)
    have hΔ : ∀ s ≤ T,
        |(w_B s - w_B 0) - (unitPathExtend (γ_H ω) s - unitPathExtend (γ_H ω) 0)| ≤ 0 :=
      fun s hs ↦ by
        have hu_s : unitPathExtend (γ_H ω) s = w_B s := by
          rw [unitPathExtend_of_le_one (γ_H ω) (hs.trans hT_le), unitIntervalRestrict_apply]
          change W_H s ω = w_B s; dsimp only [W_H]
          rw [girsanovDrift_apply, min_eq_left hs, integral_Ioc_nnvolume_eq_intervalIntegral]
        have hu_0 : unitPathExtend (γ_H ω) 0 = w_B 0 := by
          rw [unitPathExtend_zero, unitIntervalRestrict_apply]
          change W_H 0 ω = w_B 0; dsimp only [W_H, w_B]
          rw [girsanovDrift_zero, gluedWienerProcess_zero]; simp
        rw [hu_s, hu_0, sub_self, abs_zero]
    have hgron := abs_sub_le_of_solvesPathwiseAdditiveSDE_of_bound
      (div_nonneg hσ.L_pos.le (mul_pos two_pos hσ.delta_pos).le) hb₀ hUB_sol
      (hlip₀.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution y₀
        (continuous_unitPathExtend (γ_H ω))) (T := T) (Δ := 0) hΔ le_rfl
    rw [sub_self, abs_zero, add_zero, mul_zero] at hgron
    rw [lampertiInv_eq_zero_anchor hσ x (gluedWienerProcess T ω), lampertiPathFlow_apply hσ]
    exact congrArg (lampertiInv σ 0) (sub_eq_zero.mp (abs_nonpos_iff.mp hgron))
  have hm_eval := (measurable_coordProc t).comp (continuous_lampertiPathFlow hσ x).measurable
  rw [diffKernel_apply hσ t x, canonicalDiffLaw_def,
    Measure.map_map (measurable_coordProc t) (continuous_lampertiPathFlow hσ x).measurable,
    ← hlaw_γH.map_eq,
    AEMeasurable.map_map_of_aemeasurable hm_eval.aemeasurable hlaw_γH.aemeasurable]
  exact Measure.map_congr (.of_forall fun ω ↦ (hpath_eq ω).symm)

private lemma solvesMartingaleDiffSDE_map_eval_eq_diffKernel
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ' : Filtration ℝ≥0 mΩ} {B' : ℝ≥0 → Ω → ℝ}
    {S : Measure Ω} {hB' : IsFilteredPreBrownianReal ℱ' B' S} {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) {x : ℝ} {M : ℝ≥0 → Ω → ℝ}
    (hM : SolvesMartingaleDiffSDE ℱ' B' S hB' σ x M) (tu : unitInterval) :
    S.map (M (unitInterval.toNNReal tu)) = diffKernel σ tu x := by
  have h1 := processUnitLaw_map_coordProc S hM.ae_continuous
    (fun s ↦ ((hM.adapted s).mono (ℱ'.le s) le_rfl).aemeasurable) tu
  rw [hM.processUnitLaw_eq_canonicalDiffLaw hσ, ← diffKernel_apply hσ tu x] at h1
  exact h1.symm

private lemma solvesMartingaleDiffSDE_map_eval_eq_girsanov
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ' : Filtration ℝ≥0 mΩ} {B' : ℝ≥0 → Ω → ℝ}
    {S : Measure Ω} {hB' : IsFilteredPreBrownianReal ℱ' B' S} {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) {x : ℝ} {M : ℝ≥0 → Ω → ℝ}
    (hM : SolvesMartingaleDiffSDE ℱ' B' S hB' σ x M) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    S.map (M t.toNNReal) =
      (girsanovMeasure stdWienerInfinitePi (isFilteredPreBrownian_glued.stochasticExp
        (fun s ω ↦ lampertiReducedDrift 0 σ x (gluedWienerProcess s ω))) t.toNNReal).map
        (fun ω ↦ lampertiInv σ x (gluedWienerProcess t.toNNReal ω)) := by
  let tu : unitInterval := ⟨t, ⟨ht.1.le, ht.2⟩⟩
  have hT_eq : unitInterval.toNNReal tu = t.toNNReal := by
    ext; exact (Real.coe_toNNReal t ht.1.le).symm
  rw [← hT_eq, solvesMartingaleDiffSDE_map_eval_eq_diffKernel hσ hM tu,
    diffKernel_eq_map_girsanovMeasure hσ tu x, hT_eq]

/-- Nonnegative measurable expectation identity (`lintegral` form) for `M_t^x` via Girsanov's
theorem and Itô's formula under `IsBoundedC2Coeff`. -/
theorem lintegral_comp_solvesMartingaleDiffSDE_eq_girsanov
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ' : Filtration ℝ≥0 mΩ} {B' : ℝ≥0 → Ω → ℝ}
    {S : Measure Ω} {hB' : IsFilteredPreBrownianReal ℱ' B' S} {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) {x : ℝ} {M : ℝ≥0 → Ω → ℝ}
    (hM : SolvesMartingaleDiffSDE ℱ' B' S hB' σ x M)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω', Φ (M t.toNNReal ω') ∂S =
      ∫⁻ ω, Φ (lampertiInv σ x (gluedWienerProcess t.toNNReal ω)) *
        ENNReal.ofReal (Real.exp
          ((∫ u in (0 : ℝ)..(gluedWienerProcess t.toNNReal ω), lampertiReducedDrift 0 σ x u) +
            ∫ s in (0 : ℝ)..t, lampertiPotential σ x (gluedWienerProcess s.toNNReal ω)))
        ∂stdWienerInfinitePi := by
  have hZ_meas : Measurable (isFilteredPreBrownian_glued.stochasticExp
      (fun s ω ↦ lampertiReducedDrift 0 σ x (gluedWienerProcess s ω)) t.toNNReal) :=
    ((isFilteredPreBrownian_glued.stronglyAdapted_stochasticExp
      (isStronglyPredictable_reducedDrift_glued hσ x) t.toNNReal).mono
      (gluedNatFiltration.le _)).measurable
  have hΨB_meas : Measurable (fun ω ↦ lampertiInv σ x (gluedWienerProcess t.toNNReal ω)) :=
    (contDiff_lampertiInv_of_isBoundedC2Coeff hσ x).continuous.measurable.comp
      (measurable_gluedWienerProcess t.toNNReal)
  rw [← lintegral_map' hΦ.aemeasurable (((hM.adapted _).mono (ℱ'.le _) le_rfl).aemeasurable),
    solvesMartingaleDiffSDE_map_eval_eq_girsanov hσ hM ht, lintegral_map hΦ hΨB_meas,
    girsanovMeasure_def, lintegral_withDensity_eq_lintegral_mul₀ (μ := stdWienerInfinitePi)
      (g := fun ω ↦ Φ (lampertiInv σ x (gluedWienerProcess t.toNNReal ω)))
      hZ_meas.ennreal_ofReal.aemeasurable (hΦ.comp hΨB_meas).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_stochasticExp_lampertiReducedDrift_eq hσ x] with ω hω
  dsimp only [Pi.mul_apply]; rw [hω t.toNNReal, Real.coe_toNNReal t ht.1.le, mul_comm]

/-- Borel expectation identity for `M_t^x` via Girsanov's theorem and Itô's formula under
`IsBoundedC2Coeff`. -/
theorem integral_comp_solvesMartingaleDiffSDE_eq_girsanov
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ' : Filtration ℝ≥0 mΩ} {B' : ℝ≥0 → Ω → ℝ}
    {S : Measure Ω} {hB' : IsFilteredPreBrownianReal ℱ' B' S} {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) {x : ℝ} {M : ℝ≥0 → Ω → ℝ}
    (hM : SolvesMartingaleDiffSDE ℱ' B' S hB' σ x M)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) {Φ : ℝ → ℝ} (hΦ_meas : Measurable Φ) :
    ∫ ω', Φ (M t.toNNReal ω') ∂S =
      ∫ ω, Φ (lampertiInv σ x (gluedWienerProcess t.toNNReal ω)) *
        Real.exp
          ((∫ u in (0 : ℝ)..(gluedWienerProcess t.toNNReal ω), lampertiReducedDrift 0 σ x u) +
            ∫ s in (0 : ℝ)..t, lampertiPotential σ x (gluedWienerProcess s.toNNReal ω))
        ∂stdWienerInfinitePi := by
  let Z := isFilteredPreBrownian_glued.stochasticExp
    (fun s ω ↦ lampertiReducedDrift 0 σ x (gluedWienerProcess s ω))
  have hZ_meas : Measurable (Z t.toNNReal) :=
    ((isFilteredPreBrownian_glued.stronglyAdapted_stochasticExp
      (isStronglyPredictable_reducedDrift_glued hσ x) t.toNNReal).mono
      (gluedNatFiltration.le _)).measurable
  have hΨB_meas : Measurable (fun ω ↦ lampertiInv σ x (gluedWienerProcess t.toNNReal ω)) :=
    (contDiff_lampertiInv_of_isBoundedC2Coeff hσ x).continuous.measurable.comp
      (measurable_gluedWienerProcess t.toNNReal)
  have hset := setIntegral_girsanovMeasure_eq (P := stdWienerInfinitePi) (Z := Z) (T := t.toNNReal)
    hZ_meas.aemeasurable (.of_forall fun ω ↦ isFilteredPreBrownian_glued.stochasticExp_nonneg _ _ ω)
    MeasurableSet.univ (fun ω ↦ Φ (lampertiInv σ x (gluedWienerProcess t.toNNReal ω)))
  simp only [Measure.restrict_univ, smul_eq_mul] at hset
  rw [← integral_map (((hM.adapted _).mono (ℱ'.le _) le_rfl).aemeasurable)
      hΦ_meas.aestronglyMeasurable,
    solvesMartingaleDiffSDE_map_eval_eq_girsanov hσ hM ht,
    integral_map (f := Φ) hΨB_meas.aemeasurable hΦ_meas.aestronglyMeasurable, hset]
  refine integral_congr_ae ?_
  filter_upwards [ae_stochasticExp_lampertiReducedDrift_eq hσ x] with ω hω
  dsimp only [Z]; rw [hω t.toNNReal, Real.coe_toNNReal t ht.1.le, mul_comm]

/-- Nonnegative bounded Borel expectation upper bound with exponential prefactor
`Real.exp (densityUpperConst δ L * t)` under `IsBoundedC2Coeff`. -/
theorem integral_comp_solvesMartingaleDiffSDE_le_exp_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ' : Filtration ℝ≥0 mΩ} {B' : ℝ≥0 → Ω → ℝ}
    {S : Measure Ω} {hB' : IsFilteredPreBrownianReal ℱ' B' S} {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) {x : ℝ} {M : ℝ≥0 → Ω → ℝ}
    (hM : SolvesMartingaleDiffSDE ℱ' B' S hB' σ x M)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) {Φ : ℝ → ℝ} (hΦ_meas : Measurable Φ)
    (hΦ_nn : ∀ y : ℝ, 0 ≤ Φ y) {C : ℝ} (hΦ_bdd : ∀ y : ℝ, |Φ y| ≤ C) :
    ∫ ω', Φ (M t.toNNReal ω') ∂S ≤
      Real.exp (densityUpperConst δ L * t) *
        ∫ ω, Φ (lampertiInv σ x (gluedWienerProcess t.toNNReal ω)) *
          Real.exp (∫ u in (0 : ℝ)..(gluedWienerProcess t.toNNReal ω),
            lampertiReducedDrift 0 σ x u) ∂stdWienerInfinitePi := by
  rw [integral_comp_solvesMartingaleDiffSDE_eq_girsanov hσ hM ht hΦ_meas, ← integral_const_mul]
  have hΨB_meas : Measurable (fun ω ↦ lampertiInv σ x (gluedWienerProcess t.toNNReal ω)) :=
    (contDiff_lampertiInv_of_isBoundedC2Coeff hσ x).continuous.measurable.comp
      (measurable_gluedWienerProcess t.toNNReal)
  have hexp_meas : Measurable (fun ω ↦ Real.exp
      (∫ u in (0 : ℝ)..(gluedWienerProcess t.toNNReal ω), lampertiReducedDrift 0 σ x u)) := by
    simp_rw [exp_integral_lampertiReducedDrift_zero hσ]
    exact Real.continuous_sqrt.measurable.comp
      (measurable_const.div (hσ.continuous.measurable.comp hΨB_meas))
  have hZ_meas : Measurable (isFilteredPreBrownian_glued.stochasticExp
      (fun s ω ↦ lampertiReducedDrift 0 σ x (gluedWienerProcess s ω)) t.toNNReal) :=
    ((isFilteredPreBrownian_glued.stronglyAdapted_stochasticExp
      (isStronglyPredictable_reducedDrift_glued hσ x) t.toNNReal).mono
      (gluedNatFiltration.le _)).measurable
  have haesm_lhs : AEStronglyMeasurable (fun ω ↦
      Φ (lampertiInv σ x (gluedWienerProcess t.toNNReal ω)) *
        Real.exp
          ((∫ u in (0 : ℝ)..(gluedWienerProcess t.toNNReal ω), lampertiReducedDrift 0 σ x u) +
            ∫ s in (0 : ℝ)..t, lampertiPotential σ x (gluedWienerProcess s.toNNReal ω)))
      stdWienerInfinitePi := by
    refine ((hΦ_meas.comp hΨB_meas).mul hZ_meas).aestronglyMeasurable.congr ?_
    filter_upwards [ae_stochasticExp_lampertiReducedDrift_eq hσ x] with ω hω
    dsimp only [Pi.mul_apply, Function.comp_apply]
    rw [hω t.toNNReal, Real.coe_toNNReal t ht.1.le]
  have hexp_le : ∀ ω, Real.exp (∫ s in (0 : ℝ)..t,
      lampertiPotential σ x (gluedWienerProcess s.toNNReal ω)) ≤
      Real.exp (densityUpperConst δ L * t) := fun ω ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hle := intervalIntegral.integral_mono_on ht.1.le
      (((continuous_lampertiPotential hσ x).comp ((continuous_gluedWienerProcess ω).comp
        continuous_real_toNNReal)).intervalIntegrable (μ := volume) 0 t)
      intervalIntegrable_const fun s _ ↦ lampertiPotential_le hσ x _
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hle
  have hbase_int : Integrable (fun ω ↦ Φ (lampertiInv σ x (gluedWienerProcess t.toNNReal ω)) *
      Real.exp (∫ u in (0 : ℝ)..(gluedWienerProcess t.toNNReal ω), lampertiReducedDrift 0 σ x u))
      stdWienerInfinitePi := by
    refine MemLp.integrable one_le_two (MemLp.of_bound
      ((hΦ_meas.comp hΨB_meas).mul hexp_meas).aestronglyMeasurable
      (max C 0 * Real.sqrt (δ⁻¹ * δ⁻¹)) (.of_forall fun ω ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      exp_integral_lampertiReducedDrift_zero hσ, div_eq_mul_inv]
    exact mul_le_mul ((hΦ_bdd _).trans (le_max_left C 0))
      (Real.sqrt_le_sqrt (mul_le_mul (hσ.lt_delta_inv x).le
        (inv_anti₀ hσ.delta_pos (hσ.delta_lt _).le)
        (inv_pos.mpr (hσ.pos _)).le (inv_pos.mpr hσ.delta_pos).le))
      (Real.sqrt_nonneg _) (le_max_right C 0)
  have hpt : ∀ ω, Φ (lampertiInv σ x (gluedWienerProcess t.toNNReal ω)) *
      Real.exp
        ((∫ u in (0 : ℝ)..(gluedWienerProcess t.toNNReal ω), lampertiReducedDrift 0 σ x u) +
          ∫ s in (0 : ℝ)..t, lampertiPotential σ x (gluedWienerProcess s.toNNReal ω)) ≤
      Real.exp (densityUpperConst δ L * t) *
        (Φ (lampertiInv σ x (gluedWienerProcess t.toNNReal ω)) *
          Real.exp (∫ u in (0 : ℝ)..(gluedWienerProcess t.toNNReal ω),
            lampertiReducedDrift 0 σ x u)) := fun ω ↦ by
    rw [Real.exp_add]
    have hnn := mul_nonneg (hΦ_nn (lampertiInv σ x (gluedWienerProcess t.toNNReal ω)))
      (Real.exp_nonneg (∫ u in (0 : ℝ)..(gluedWienerProcess t.toNNReal ω),
        lampertiReducedDrift 0 σ x u))
    nlinarith [hexp_le ω]
  refine integral_mono
    ((hbase_int.const_mul (Real.exp (densityUpperConst δ L * t))).mono' haesm_lhs
      (.of_forall fun ω ↦ ?_))
    (hbase_int.const_mul _) hpt
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hΦ_nn _) (Real.exp_nonneg _))]; exact hpt ω

end GirsanovItoRepresentation

/-! ### 3. Brownian-bridge density formula, kernel identification, and heat-kernel estimates -/

section TransitionDensity

private lemma continuous_unitPathExtend_uncurry :
    Continuous (fun p : C(unitInterval, ℝ) × ℝ ↦ unitPathExtend p.1 p.2.toNNReal) := by
  simp_rw [unitPathExtend_apply]
  exact continuous_eval.comp (continuous_fst.prodMk (Continuous.subtype_mk
    ((NNReal.continuous_coe.comp
      (continuous_real_toNNReal.comp continuous_snd)).min (continuous_const (y := (1 : ℝ)))) _))

private lemma continuous_brownianBridge_glued (T : ℝ≥0) (ω : ℕ → C(unitInterval, ℝ)) :
    Continuous (fun s : ℝ≥0 ↦ brownianBridge T gluedWienerProcess s ω) := by
  rcases eq_or_lt_of_le (zero_le (a := T)) with rfl | hT
  · simp only [brownianBridge_zero_horizon]; exact continuous_const (y := (0 : ℝ))
  · simp_rw [brownianBridge_eq_min hT]
    exact ((continuous_gluedWienerProcess ω).comp
        (continuous_id.min (continuous_const (y := T)))).sub
      (((NNReal.continuous_coe.comp (continuous_id.min (continuous_const (y := T)))).div_const
        (T : ℝ)).mul (continuous_const (y := gluedWienerProcess T ω)))

private lemma measurable_brownianBridge_glued (T s : ℝ≥0) :
    Measurable (brownianBridge T gluedWienerProcess s) := by
  by_cases hs : s < T
  · rw [funext (brownianBridge_of_lt hs gluedWienerProcess)]
    exact (measurable_gluedWienerProcess s).sub
      (measurable_const.mul (measurable_gluedWienerProcess T))
  · rw [funext (brownianBridge_of_ge (not_lt.mp hs) gluedWienerProcess)]; exact measurable_const

private lemma continuous_bridge_potential_uncurry {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (t x : ℝ) :
    Continuous (fun p : C(unitInterval, ℝ) × ℝ ↦
      Real.exp (∫ s in (0 : ℝ)..t,
        lampertiPotential σ x ((s / t) * p.2 + unitPathExtend p.1 s.toNNReal))) :=
  Real.continuous_exp.comp
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun (p : C(unitInterval, ℝ) × ℝ) s ↦
        lampertiPotential σ x ((s / t) * p.2 + unitPathExtend p.1 s.toNNReal))
      ((continuous_lampertiPotential hσ x).comp
        (((continuous_snd.div_const t).mul (continuous_snd.comp continuous_fst)).add
          (continuous_unitPathExtend_uncurry.comp
            ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))) 0 t)

/-- Brownian-bridge expectation correction factor on `(0, 1]` for the Lamperti-transformed
martingale diffusion potential, defaulting cleanly to `1` outside `(0, 1]`. -/
def lampertiBridgeFactor (σ : ℝ → ℝ) (t x z : ℝ) : ℝ :=
  if 0 < t ∧ t ≤ 1 then
    ∫ ω, Real.exp (∫ s in (0 : ℝ)..t,
      lampertiPotential σ x
        ((s / t) * z + brownianBridge t.toNNReal gluedWienerProcess s.toNNReal ω))
      ∂stdWienerInfinitePi
  else 1

/-- Definitional expansion of `lampertiBridgeFactor`. -/
theorem lampertiBridgeFactor_def (σ : ℝ → ℝ) (t x z : ℝ) :
    lampertiBridgeFactor σ t x z =
      if 0 < t ∧ t ≤ 1 then
        ∫ ω, Real.exp (∫ s in (0 : ℝ)..t,
          lampertiPotential σ x
            ((s / t) * z + brownianBridge t.toNNReal gluedWienerProcess s.toNNReal ω))
          ∂stdWienerInfinitePi
      else 1 := by rfl

/-- Evaluation of `lampertiBridgeFactor σ t x z` for `t ∈ Set.Ioc (0 : ℝ) 1`. -/
theorem lampertiBridgeFactor_of_mem_Ioc (σ : ℝ → ℝ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (x z : ℝ) :
    lampertiBridgeFactor σ t x z =
      ∫ ω, Real.exp (∫ s in (0 : ℝ)..t,
        lampertiPotential σ x
          ((s / t) * z + brownianBridge t.toNNReal gluedWienerProcess s.toNNReal ω))
        ∂stdWienerInfinitePi := by
  rw [lampertiBridgeFactor_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht.1, ht.2⟩ h]

private lemma exp_bridge_potential_bounds_and_integrable {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (x z : ℝ) :
    (∀ ω, Real.exp (-densityLowerConst δ L * t) ≤
        Real.exp (∫ s in (0 : ℝ)..t, lampertiPotential σ x
          ((s / t) * z + brownianBridge t.toNNReal gluedWienerProcess s.toNNReal ω)) ∧
      Real.exp (∫ s in (0 : ℝ)..t, lampertiPotential σ x
          ((s / t) * z + brownianBridge t.toNNReal gluedWienerProcess s.toNNReal ω)) ≤
        Real.exp (densityUpperConst δ L * t)) ∧
    Integrable (fun ω ↦ Real.exp (∫ s in (0 : ℝ)..t, lampertiPotential σ x
      ((s / t) * z + brownianBridge t.toNNReal gluedWienerProcess s.toNNReal ω)))
      stdWienerInfinitePi := by
  have hp : ∀ ω,
      Real.exp (-densityLowerConst δ L * t) ≤
        Real.exp (∫ s in (0 : ℝ)..t, lampertiPotential σ x
          ((s / t) * z + brownianBridge t.toNNReal gluedWienerProcess s.toNNReal ω)) ∧
      Real.exp (∫ s in (0 : ℝ)..t, lampertiPotential σ x
          ((s / t) * z + brownianBridge t.toNNReal gluedWienerProcess s.toNNReal ω)) ≤
        Real.exp (densityUpperConst δ L * t) := fun ω ↦ by
    have hint : IntervalIntegrable (fun s ↦ lampertiPotential σ x
        ((s / t) * z + brownianBridge t.toNNReal gluedWienerProcess s.toNNReal ω)) volume 0 t :=
      ((continuous_lampertiPotential hσ x).comp
        (((continuous_id.div_const t).mul (continuous_const (X := ℝ) (y := z))).add
          ((continuous_brownianBridge_glued t.toNNReal ω).comp
            continuous_real_toNNReal))).intervalIntegrable (μ := volume) 0 t
    have hlo := intervalIntegral.integral_mono_on ht.1.le intervalIntegrable_const hint
      fun s _ ↦ neg_densityLowerConst_le_lampertiPotential hσ x _
    have hhi := intervalIntegral.integral_mono_on ht.1.le hint intervalIntegrable_const
      fun s _ ↦ lampertiPotential_le hσ x _
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_comm t (-densityLowerConst δ L)] at hlo
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_comm t (densityUpperConst δ L)] at hhi
    exact ⟨Real.exp_le_exp.mpr hlo, Real.exp_le_exp.mpr hhi⟩
  let β := unitIntervalRestrict (brownianBridge t.toNNReal gluedWienerProcess)
    (continuous_brownianBridge_glued t.toNNReal)
  have hmeas : Measurable (fun ω ↦ Real.exp (∫ s in (0 : ℝ)..t, lampertiPotential σ x
      ((s / t) * z + brownianBridge t.toNNReal gluedWienerProcess s.toNNReal ω))) := by
    have heq : (fun ω ↦ Real.exp (∫ s in (0 : ℝ)..t, lampertiPotential σ x
          ((s / t) * z + brownianBridge t.toNNReal gluedWienerProcess s.toNNReal ω))) =
        (fun γ ↦ Real.exp (∫ s in (0 : ℝ)..t,
          lampertiPotential σ x ((s / t) * z + unitPathExtend γ s.toNNReal))) ∘ β := by
      ext ω; dsimp only [Function.comp_apply]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1.le] at hs
      rw [unitPathExtend_of_le_one (β ω) (Real.toNNReal_le_one.mpr (hs.2.trans ht.2)),
        unitIntervalRestrict_apply]; rfl
    rw [heq]; exact ((continuous_bridge_potential_uncurry hσ t x).comp
      (continuous_id.prodMk (continuous_const (y := z)))).measurable.comp
      (measurable_unitIntervalRestrict _ (measurable_brownianBridge_glued t.toNNReal))
  refine ⟨hp, MemLp.integrable one_le_two (MemLp.of_bound hmeas.aestronglyMeasurable
    (Real.exp (densityUpperConst δ L * t)) (.of_forall fun ω ↦ ?_))⟩
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact (hp ω).2

/-- Two-sided global bounds on `lampertiBridgeFactor σ t x z` for `t ∈ Set.Ioc (0 : ℝ) 1`. -/
theorem lampertiBridgeFactor_bounds {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (x z : ℝ) :
    Real.exp (-densityLowerConst δ L * t) ≤ lampertiBridgeFactor σ t x z ∧
      lampertiBridgeFactor σ t x z ≤ Real.exp (densityUpperConst δ L * t) := by
  rw [lampertiBridgeFactor_of_mem_Ioc σ ht x z]
  obtain ⟨hp, hint⟩ := exp_bridge_potential_bounds_and_integrable hσ ht x z
  have hlo := integral_mono (integrable_const _) hint fun ω ↦ (hp ω).1
  have hhi := integral_mono hint (integrable_const _) fun ω ↦ (hp ω).2
  simp only [integral_const, probReal_univ, one_smul] at hlo hhi; exact ⟨hlo, hhi⟩

/-- Strict positivity of `lampertiBridgeFactor σ t x z` under `IsBoundedC2Coeff`. -/
theorem lampertiBridgeFactor_pos {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (t x z : ℝ) : 0 < lampertiBridgeFactor σ t x z := by
  by_cases ht : 0 < t ∧ t ≤ 1
  · exact (Real.exp_pos _).trans_le (lampertiBridgeFactor_bounds hσ ht x z).1
  · rw [lampertiBridgeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht]; exact zero_lt_one

/-- Joint continuity of `(x, z) ↦ lampertiBridgeFactor σ t x z` on `ℝ × ℝ`. -/
theorem continuous_lampertiBridgeFactor_prod {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (t : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ lampertiBridgeFactor σ t p.1 p.2) := by
  by_cases ht : 0 < t ∧ t ≤ 1
  · simp_rw [lampertiBridgeFactor_of_mem_Ioc σ ht]
    refine MeasureTheory.continuous_of_dominated
      (fun p ↦ (exp_bridge_potential_bounds_and_integrable hσ ht p.1 p.2).2.aestronglyMeasurable)
      (bound := fun _ ↦ Real.exp (densityUpperConst δ L * t))
      (fun p ↦ .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact ((exp_bridge_potential_bounds_and_integrable hσ ht p.1 p.2).1 ω).2)
      (integrable_const _) (.of_forall fun ω ↦ ?_)
    have hinner : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ lampertiPotential σ q.1.1
        ((q.2 / t) * q.1.2 + brownianBridge t.toNNReal gluedWienerProcess q.2.toNNReal ω)) :=
      (continuous_lampertiPotential_prod hσ).comp
        ((continuous_fst.comp continuous_fst).prodMk
          (((continuous_snd.div_const t).mul (continuous_snd.comp continuous_fst)).add
            ((continuous_brownianBridge_glued t.toNNReal ω).comp
              (continuous_real_toNNReal.comp continuous_snd))))
    exact Real.continuous_exp.comp
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun (p : ℝ × ℝ) s ↦ lampertiPotential σ p.1
          ((s / t) * p.2 + brownianBridge t.toNNReal gluedWienerProcess s.toNNReal ω))
        hinner 0 t)
  · have heq : (fun p : ℝ × ℝ ↦ lampertiBridgeFactor σ t p.1 p.2) = fun _ : ℝ × ℝ ↦ (1 : ℝ) :=
      funext fun _ ↦ by rw [lampertiBridgeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    rw [heq]; exact continuous_const

/-- Canonical continuous transition density function $p(t, x, y)$ of the martingale diffusion
$dM_t = \sigma(M_t)\,\mathrm{d}B_t$ on `(0, 1]`, defaulting to `0` outside `(0, 1]` or outside
the `IsBoundedC2Coeff` domain. -/
def martingaleTransitionDensity (σ : ℝ → ℝ) (t x y : ℝ) : ℝ := by
  classical
  exact if 0 < t ∧ t ≤ 1 ∧ (∃ δ L, IsBoundedC2Coeff δ L σ) then
    (1 / Real.sqrt (2 * Real.pi * t)) * Real.sqrt (σ x / σ y) * (1 / σ y) *
      Real.exp (-lampertiDist σ x y ^ 2 / (2 * t)) *
      lampertiBridgeFactor σ t x (lampertiTransform σ x y)
  else 0

/-- Definitional expansion of `martingaleTransitionDensity`. -/
theorem martingaleTransitionDensity_def (σ : ℝ → ℝ) (t x y : ℝ) :
    martingaleTransitionDensity σ t x y = by
      classical
      exact if 0 < t ∧ t ≤ 1 ∧ (∃ δ L, IsBoundedC2Coeff δ L σ) then
        (1 / Real.sqrt (2 * Real.pi * t)) * Real.sqrt (σ x / σ y) * (1 / σ y) *
          Real.exp (-lampertiDist σ x y ^ 2 / (2 * t)) *
          lampertiBridgeFactor σ t x (lampertiTransform σ x y)
      else 0 := by rfl

/-- Explicit formula for `martingaleTransitionDensity σ t x y` under `IsBoundedC2Coeff` and
`t ∈ Set.Ioc (0 : ℝ) 1`. -/
theorem martingaleTransitionDensity_of_isBoundedC2Coeff {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (x y : ℝ) :
    martingaleTransitionDensity σ t x y =
      (1 / Real.sqrt (2 * Real.pi * t)) * Real.sqrt (σ x / σ y) * (1 / σ y) *
        Real.exp (-lampertiDist σ x y ^ 2 / (2 * t)) *
        lampertiBridgeFactor σ t x (lampertiTransform σ x y) := by
  classical
  rw [martingaleTransitionDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht.1, ht.2, δ, L, hσ⟩ h]

/-- Strict positivity of `martingaleTransitionDensity σ t x y` for `t ∈ Set.Ioc (0 : ℝ) 1` under
`IsBoundedC2Coeff`. -/
theorem martingaleTransitionDensity_pos {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (x y : ℝ) :
    0 < martingaleTransitionDensity σ t x y := by
  rw [martingaleTransitionDensity_of_isBoundedC2Coeff hσ ht]
  have hp1 := div_pos one_pos (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) ht.1))
  have hp2 := Real.sqrt_pos.mpr (div_pos (hσ.pos x) (hσ.pos y))
  have hp3 := div_pos one_pos (hσ.pos y)
  have hp4 := lampertiBridgeFactor_pos hσ t x (lampertiTransform σ x y)
  positivity

/-- Nonnegativity of `martingaleTransitionDensity σ t x y` for all `(σ, t, x, y)`. -/
theorem martingaleTransitionDensity_nonneg (σ : ℝ → ℝ) (t x y : ℝ) :
    0 ≤ martingaleTransitionDensity σ t x y := by
  classical
  by_cases h : 0 < t ∧ t ≤ 1 ∧ ∃ δ L, IsBoundedC2Coeff δ L σ
  · obtain ⟨ht0, ht1, _, _, hσ⟩ := h; exact (martingaleTransitionDensity_pos hσ ⟨ht0, ht1⟩ x y).le
  · rw [martingaleTransitionDensity_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

/-- Joint continuity of `(x, y) ↦ martingaleTransitionDensity σ t x y` on `ℝ × ℝ`. -/
theorem continuous_martingaleTransitionDensity_prod (σ : ℝ → ℝ) (t : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ martingaleTransitionDensity σ t p.1 p.2) := by
  classical
  by_cases h : 0 < t ∧ t ≤ 1 ∧ ∃ δ L, IsBoundedC2Coeff δ L σ
  · obtain ⟨ht0, ht1, _, _, hσ⟩ := h
    have hΛ_cont : Continuous (fun p : ℝ × ℝ ↦ lampertiTransform σ p.1 p.2) := by
      have heq : (fun p : ℝ × ℝ ↦ lampertiTransform σ p.1 p.2) =
          fun p ↦ lampertiTransform σ 0 p.2 - lampertiTransform σ 0 p.1 :=
        funext fun p ↦ lampertiTransform_eq_sub_zero hσ.continuous hσ.pos p.1 p.2
      rw [heq]; have hc0 := (contDiff_lampertiTransform hσ.contDiff_one hσ.pos 0).continuous
      exact (hc0.comp continuous_snd).sub (hc0.comp continuous_fst)
    have hd_cont : Continuous (fun p : ℝ × ℝ ↦ lampertiDist σ p.1 p.2) := by
      have heq : (fun p : ℝ × ℝ ↦ lampertiDist σ p.1 p.2) =
          fun p ↦ |lampertiTransform σ p.1 p.2| := funext fun p ↦ by
        rw [lampertiDist_eq_abs_lampertiTransform hσ.continuous hσ.pos p.1 p.1 p.2,
          lampertiTransform_self, sub_zero]
      rw [heq]; exact continuous_abs.comp hΛ_cont
    simp_rw [martingaleTransitionDensity_of_isBoundedC2Coeff hσ ⟨ht0, ht1⟩]
    exact (((continuous_const.mul (Real.continuous_sqrt.comp
        ((hσ.continuous.comp continuous_fst).div (hσ.continuous.comp continuous_snd)
          fun p ↦ hσ.ne_zero p.2))).mul
      ((continuous_const (X := ℝ × ℝ) (y := (1 : ℝ))).div
        (hσ.continuous.comp continuous_snd) fun p ↦ hσ.ne_zero p.2)).mul
      (Real.continuous_exp.comp (((hd_cont.pow 2).neg).div_const (2 * t)))).mul
      ((continuous_lampertiBridgeFactor_prod hσ t).comp (continuous_fst.prodMk hΛ_cont))
  · have heq : (fun p : ℝ × ℝ ↦ martingaleTransitionDensity σ t p.1 p.2) = fun _ : ℝ × ℝ ↦ 0 :=
      funext fun _ ↦ by
        rw [martingaleTransitionDensity_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    rw [heq]; exact continuous_const

/-- Continuity of `y ↦ martingaleTransitionDensity σ t x y` for every `σ`, `t`, and `x`. -/
@[fun_prop]
theorem continuous_martingaleTransitionDensity (σ : ℝ → ℝ) (t x : ℝ) :
    Continuous (martingaleTransitionDensity σ t x) :=
  (continuous_martingaleTransitionDensity_prod σ t).comp
    ((continuous_const (X := ℝ) (y := x)).prodMk continuous_id)

/-- Joint Borel measurability of `(x, y) ↦ martingaleTransitionDensity σ t x y` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_martingaleTransitionDensity_prod (σ : ℝ → ℝ) (t : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ martingaleTransitionDensity σ t p.1 p.2) :=
  (continuous_martingaleTransitionDensity_prod σ t).measurable

/-- Borel measurability of `y ↦ martingaleTransitionDensity σ t x y`. -/
@[fun_prop]
theorem measurable_martingaleTransitionDensity (σ : ℝ → ℝ) (t x : ℝ) :
    Measurable (martingaleTransitionDensity σ t x) :=
  (continuous_martingaleTransitionDensity σ t x).measurable

/-- Exact identification of the Markov transition kernel `diffKernel σ t x` as Lebesgue measure
weighted by `martingaleTransitionDensity σ (t : ℝ) x` for `t : unitInterval` with `0 < (t : ℝ)`. -/
theorem diffKernel_eq_withDensity {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    {t : unitInterval} (ht0 : 0 < (t : ℝ)) (x : ℝ) :
    diffKernel σ t x =
      volume.withDensity (fun y ↦ ENNReal.ofReal (martingaleTransitionDensity σ (t : ℝ) x y)) := by
  have ht_mem : (t : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht0, unitInterval.le_one t⟩
  let T : ℝ≥0 := unitInterval.toNNReal t
  have hT_pos : 0 < T := NNReal.coe_pos.mp ht0
  have ht_toNN : (t : ℝ).toNNReal = T := by ext; exact Real.coe_toNNReal (t : ℝ) t.2.1
  let β := unitIntervalRestrict (brownianBridge T gluedWienerProcess)
    (continuous_brownianBridge_glued T)
  have hβ_comap : @Measurable (ℕ → C(unitInterval, ℝ)) C(unitInterval, ℝ)
      (MeasurableSpace.comap (fun ω s ↦ brownianBridge T gluedWienerProcess s ω) inferInstance)
      _ β := by
    have hmsp : (ContinuousMap.measurableSpace : MeasurableSpace C(unitInterval, ℝ)) =
        ⨆ u : unitInterval, (inferInstance : MeasurableSpace ℝ).comap (coordProc u) :=
      measurableSpace_continuousMap_eq_iSup_comap_coordProc
    rw [measurable_iff_comap_le, hmsp, MeasurableSpace.comap_iSup, iSup_le_iff]
    intro u; rw [MeasurableSpace.comap_comp]
    have hcomp : coordProc u ∘ β = Function.eval (unitInterval.toNNReal u) ∘
        fun ω s ↦ brownianBridge T gluedWienerProcess s ω := by
      ext ω; dsimp only [Function.comp_apply, β]; rw [coordProc_apply, unitIntervalRestrict_apply]
      rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply (unitInterval.toNNReal u)).comap_le
  have hβ_meas : Measurable β :=
    hβ_comap.mono (measurable_pi_iff.mpr (measurable_brownianBridge_glued T)).comap_le le_rfl
  have hind : IndepFun β (gluedWienerProcess T) stdWienerInfinitePi :=
    indep_of_indep_of_le (indepFun_brownianBridge_eval isPreBrownianReal_gluedWienerProcess hT_pos)
      hβ_comap.comap_le le_rfl
  let G : C(unitInterval, ℝ) → ℝ → ℝ := fun γ z ↦
    Real.exp (∫ s in (0 : ℝ)..(t : ℝ),
      lampertiPotential σ x ((s / (t : ℝ)) * z + unitPathExtend γ s.toNNReal))
  have hG_cont : Continuous (Function.uncurry G) := continuous_bridge_potential_uncurry hσ (t : ℝ) x
  have hbridge_int : ∀ z : ℝ, (∫⁻ γ, ENNReal.ofReal (G γ z) ∂(stdWienerInfinitePi.map β)) =
      ENNReal.ofReal (lampertiBridgeFactor σ (t : ℝ) x z) := fun z ↦ by
    have hGβ : (fun ω ↦ G (β ω) z) = fun ω ↦ Real.exp (∫ s in (0 : ℝ)..(t : ℝ),
        lampertiPotential σ x
          ((s / (t : ℝ)) * z + brownianBridge (t : ℝ).toNNReal gluedWienerProcess s.toNNReal ω)) :=
      funext fun ω ↦ by
        dsimp only [G]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht0.le] at hs
        rw [ht_toNN, unitPathExtend_of_le_one (β ω)
          (Real.toNNReal_le_one.mpr (hs.2.trans ht_mem.2)), unitIntervalRestrict_apply]; rfl
    have hint_F : Integrable (fun ω ↦ G (β ω) z) stdWienerInfinitePi := by
      rw [hGβ]; exact (exp_bridge_potential_bounds_and_integrable hσ ht_mem x z).2
    have hGz_meas : Measurable (fun γ ↦ ENNReal.ofReal (G γ z)) :=
      (hG_cont.comp (continuous_id.prodMk
        (continuous_const (X := C(unitInterval, ℝ)) (y := z)))).measurable.ennreal_ofReal
    rw [lintegral_map hGz_meas hβ_meas,
      ← ofReal_integral_eq_lintegral_ofReal hint_F (.of_forall fun _ ↦ (Real.exp_pos _).le),
      hGβ, lampertiBridgeFactor_of_mem_Ioc σ ht_mem x z]
  have hΨ_cont := (contDiff_lampertiInv_of_isBoundedC2Coeff hσ x).continuous
  have hΨ_meas := hΨ_cont.measurable
  refine Measure.ext fun A hA ↦ ?_
  have hM := solvesMartingaleDiffSDE_canonicalDiffProcess hσ x
  have h1 := lintegral_comp_solvesMartingaleDiffSDE_eq_girsanov hσ hM ht_mem
    (Φ := A.indicator 1) (measurable_const.indicator hA)
  have hlhs : ∫⁻ ω', A.indicator (1 : ℝ → ℝ≥0∞)
      (canonicalDiffProcess σ x (t : ℝ).toNNReal ω') ∂stdWienerInfinitePi =
      diffKernel σ t x A := by
    rw [← lintegral_map (f := A.indicator (1 : ℝ → ℝ≥0∞)) (measurable_const.indicator hA)
        ((hM.adapted _).mono ((Filtration.natural _ _).le _) le_rfl),
      ht_toNN, solvesMartingaleDiffSDE_map_eval_eq_diffKernel hσ hM t, lintegral_indicator_one hA]
  rw [hlhs] at h1; simp_rw [ht_toNN] at h1
  let Hprod : C(unitInterval, ℝ) × ℝ → ℝ≥0∞ := fun p ↦ A.indicator 1 (lampertiInv σ x p.2) *
    ENNReal.ofReal (Real.sqrt (σ x / σ (lampertiInv σ x p.2)) * G p.1 p.2)
  have hsqrt_cont : Continuous (fun z ↦ Real.sqrt (σ x / σ (lampertiInv σ x z))) :=
    Real.continuous_sqrt.comp ((continuous_const (X := ℝ) (y := σ x)).div
      (hσ.continuous.comp hΨ_cont) fun _ ↦ hσ.ne_zero _)
  have hHprod_meas : Measurable Hprod :=
    ((measurable_const.indicator hA).comp (hΨ_meas.comp measurable_snd)).mul
      (((hsqrt_cont.measurable.comp measurable_snd).mul hG_cont.measurable).ennreal_ofReal)
  have hsec : ∀ ω, (∫ s in (0 : ℝ)..(t : ℝ),
        lampertiPotential σ x (gluedWienerProcess s.toNNReal ω)) =
      ∫ s in (0 : ℝ)..(t : ℝ), lampertiPotential σ x
        ((s / (t : ℝ)) * gluedWienerProcess T ω + unitPathExtend (β ω) s.toNNReal) := fun ω ↦ by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht0.le] at hs
    have hsT : s.toNNReal ≤ T := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1]; exact hs.2
    rw [eq_brownianBridge_add_secant_of_le hT_pos hsT gluedWienerProcess ω,
      Real.coe_toNNReal s hs.1, show (T : ℝ) = (t : ℝ) from rfl,
      unitPathExtend_of_le_one (β ω) (Real.toNNReal_le_one.mpr (hs.2.trans ht_mem.2)),
      unitIntervalRestrict_apply, add_comm]; rfl
  have hcongr_ω : ∀ ω, A.indicator (1 : ℝ → ℝ≥0∞) (lampertiInv σ x (gluedWienerProcess T ω)) *
      ENNReal.ofReal (Real.exp
        ((∫ u in (0 : ℝ)..(gluedWienerProcess T ω), lampertiReducedDrift 0 σ x u) +
          ∫ s in (0 : ℝ)..(t : ℝ), lampertiPotential σ x (gluedWienerProcess s.toNNReal ω))) =
      Hprod (β ω, gluedWienerProcess T ω) := fun ω ↦ by
    dsimp only [Hprod, G]; rw [Real.exp_add, exp_integral_lampertiReducedDrift_zero hσ, hsec ω]
  simp_rw [hcongr_ω] at h1
  rw [h1, ← lintegral_map hHprod_meas (hβ_meas.prodMk (measurable_gluedWienerProcess T)),
    hind.map_prod_eq_prod_map_map hβ_meas.aemeasurable
      (measurable_gluedWienerProcess T).aemeasurable,
    (isPreBrownianReal_gluedWienerProcess.hasLaw_eval T).map_eq,
    lintegral_prod_symm _ hHprod_meas.aemeasurable]
  have hinner : ∀ z : ℝ, (∫⁻ γ, Hprod (γ, z) ∂(stdWienerInfinitePi.map β)) =
      A.indicator 1 (lampertiInv σ x z) * ENNReal.ofReal
        (Real.sqrt (σ x / σ (lampertiInv σ x z)) * lampertiBridgeFactor σ (t : ℝ) x z) := fun z ↦ by
    have hpull : ∀ γ, Hprod (γ, z) = (A.indicator 1 (lampertiInv σ x z) *
        ENNReal.ofReal (Real.sqrt (σ x / σ (lampertiInv σ x z)))) * ENNReal.ofReal (G γ z) :=
      fun _ ↦ by dsimp only [Hprod]; rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_assoc]
    have hGz_meas : Measurable (fun γ ↦ ENNReal.ofReal (G γ z)) :=
      (hG_cont.comp (continuous_id.prodMk
        (continuous_const (X := C(unitInterval, ℝ)) (y := z)))).measurable.ennreal_ofReal
    simp_rw [hpull]
    rw [lintegral_const_mul _ hGz_meas, hbridge_int z, mul_assoc,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  simp_rw [hinner]
  have hpdf_meas : Measurable (gaussianPDFReal 0 T) := by
    rw [gaussianPDFReal_def]; exact (continuous_const.mul (Real.continuous_exp.comp
      ((((continuous_id.sub (continuous_const (y := (0 : ℝ)))).pow 2).neg).div_const _))).measurable
  have hrhs_meas : Measurable (fun y ↦ A.indicator 1 (lampertiInv σ x y) * ENNReal.ofReal
      (Real.sqrt (σ x / σ (lampertiInv σ x y)) * lampertiBridgeFactor σ (t : ℝ) x y)) :=
    ((measurable_const.indicator hA).comp hΨ_meas).mul
      ((hsqrt_cont.mul ((continuous_lampertiBridgeFactor_prod hσ (t : ℝ)).comp
        ((continuous_const (X := ℝ) (y := x)).prodMk continuous_id))).measurable.ennreal_ofReal)
  rw [gaussianReal_of_var_ne_zero 0 hT_pos.ne', gaussianPDF_def,
    lintegral_withDensity_eq_lintegral_mul₀ (μ := volume) hpdf_meas.ennreal_ofReal.aemeasurable
      hrhs_meas.aemeasurable]
  let e := lampertiOrderIsoOfBounded hσ.contDiff_one hσ.pos (fun u ↦ (hσ.lt_delta_inv u).le) x
  have himg : lampertiInv σ x ⁻¹' A = lampertiTransform σ x '' A := by
    rw [← (lampertiInv_eq_orderIso_symm_of_isBoundedC2Coeff hσ x).symm,
      ← funext (lampertiOrderIsoOfBounded_apply hσ.contDiff_one hσ.pos
        (fun u ↦ (hσ.lt_delta_inv u).le) x)]
    exact (e.toEquiv.image_eq_preimage_symm A).symm
  let g : ℝ → ℝ := fun z ↦ gaussianPDFReal 0 T z *
    (Real.sqrt (σ x / σ (lampertiInv σ x z)) * lampertiBridgeFactor σ (t : ℝ) x z)
  have hlhs_set : (∫⁻ z, (fun w ↦ ENNReal.ofReal (gaussianPDFReal 0 T w)) z *
      (A.indicator 1 (lampertiInv σ x z) * ENNReal.ofReal
        (Real.sqrt (σ x / σ (lampertiInv σ x z)) * lampertiBridgeFactor σ (t : ℝ) x z))) =
      ∫⁻ z in lampertiTransform σ x '' A, ENNReal.ofReal (g z) := by
    rw [← himg, ← lintegral_indicator (hΨ_meas hA)]; refine lintegral_congr fun z ↦ ?_
    by_cases hz : lampertiInv σ x z ∈ A
    · have hz' : z ∈ lampertiInv σ x ⁻¹' A := hz
      simp [hz, hz', g, ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 T z)]
    · have hz' : z ∉ lampertiInv σ x ⁻¹' A := hz; simp [hz, hz']
  dsimp only [Pi.mul_apply]
  rw [hlhs_set, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hA
    (fun y _ ↦ (hasDerivAt_lampertiTransform hσ.contDiff_one hσ.pos x y).hasDerivWithinAt)
    ((strictMono_lampertiTransform hσ.contDiff_one hσ.pos x).monotone.monotoneOn A),
    withDensity_apply _ hA]
  refine setLIntegral_congr_fun hA fun y _ ↦ ?_
  have hsq : (lampertiTransform σ x y - 0) ^ 2 = lampertiDist σ x y ^ 2 := by
    rw [sub_zero, ← sq_abs, lampertiDist_eq_abs_lampertiTransform hσ.continuous hσ.pos x x y,
      lampertiTransform_self, sub_zero]
  rw [← ENNReal.ofReal_mul (div_pos one_pos (hσ.pos y)).le]; congr 1; dsimp only [g]
  rw [lampertiInv_lampertiTransform hσ.contDiff_one hσ.pos x y, gaussianPDFReal_def]; dsimp only
  rw [hsq, show (T : ℝ) = (t : ℝ) from rfl,
    martingaleTransitionDensity_of_isBoundedC2Coeff hσ ht_mem x y]; ring

/-- Marginal law identification: for any solution `M` of `SolvesMartingaleDiffSDE ℱ B S hB σ x M`
and `t ∈ Set.Ioc (0 : ℝ) 1`, the law of `M t.toNNReal` under `S` has Lebesgue density
`martingaleTransitionDensity σ t x`. -/
theorem solvesMartingaleDiffSDE_map_eval_eq_withDensity
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    {S : Measure Ω} {hB : IsFilteredPreBrownianReal ℱ B S} {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) {x : ℝ} {M : ℝ≥0 → Ω → ℝ}
    (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    S.map (M t.toNNReal) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (martingaleTransitionDensity σ t x y)) := by
  let tu : unitInterval := ⟨t, ⟨ht.1.le, ht.2⟩⟩
  have hT_eq : unitInterval.toNNReal tu = t.toNNReal := by
    ext; exact (Real.coe_toNNReal t ht.1.le).symm
  rw [← hT_eq, solvesMartingaleDiffSDE_map_eval_eq_diffKernel hσ hM tu,
    diffKernel_eq_withDensity hσ ht.1 x]

/-- Nonnegative measurable expectation formula against `martingaleTransitionDensity σ t x` for any
solution `M` of `SolvesMartingaleDiffSDE ℱ B S hB σ x M`. -/
theorem lintegral_comp_solvesMartingaleDiffSDE_eq_density
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    {S : Measure Ω} {hB : IsFilteredPreBrownianReal ℱ B S} {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) {x : ℝ} {M : ℝ≥0 → Ω → ℝ}
    (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (M t.toNNReal ω) ∂S =
      ∫⁻ y, ENNReal.ofReal (martingaleTransitionDensity σ t x y) * Φ y := by
  rw [← lintegral_map' hΦ.aemeasurable (((hM.adapted _).mono (ℱ.le _) le_rfl).aemeasurable),
    solvesMartingaleDiffSDE_map_eval_eq_withDensity hσ hM ht,
    lintegral_withDensity_eq_lintegral_mul₀ (μ := volume)
      (measurable_martingaleTransitionDensity σ t x).ennreal_ofReal.aemeasurable hΦ.aemeasurable]
  rfl

/-- Bochner expectation formula against `martingaleTransitionDensity σ t x` for any solution `M`
of `SolvesMartingaleDiffSDE ℱ B S hB σ x M`. -/
theorem integral_comp_solvesMartingaleDiffSDE_eq_density
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    {S : Measure Ω} {hB : IsFilteredPreBrownianReal ℱ B S} {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) {x : ℝ} {M : ℝ≥0 → Ω → ℝ}
    (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    ∫ ω, Φ (M t.toNNReal ω) ∂S = ∫ y, martingaleTransitionDensity σ t x y * Φ y := by
  rw [← integral_map (((hM.adapted _).mono (ℱ.le _) le_rfl).aemeasurable)
      hΦ.aestronglyMeasurable,
    solvesMartingaleDiffSDE_map_eval_eq_withDensity hσ hM ht,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_martingaleTransitionDensity σ t x).ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun y ↦ by
    dsimp only
    rw [ENNReal.toReal_ofReal (martingaleTransitionDensity_nonneg σ t x y), smul_eq_mul])

/-- Integrability of `y ↦ martingaleTransitionDensity σ t x y` with respect to Lebesgue measure. -/
theorem integrable_martingaleTransitionDensity (σ : ℝ → ℝ) (t x : ℝ) :
    Integrable (martingaleTransitionDensity σ t x) volume := by
  classical
  by_cases h : 0 < t ∧ t ≤ 1 ∧ ∃ δ L, IsBoundedC2Coeff δ L σ
  · obtain ⟨ht0, ht1, _, _, hσ⟩ := h
    have huniv : (diffKernel σ ⟨t, ⟨ht0.le, ht1⟩⟩ x) univ = 1 := measure_univ
    rw [diffKernel_eq_withDensity hσ ht0 x, withDensity_apply _ .univ, Measure.restrict_univ]
      at huniv
    refine ⟨(measurable_martingaleTransitionDensity σ t x).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall (martingaleTransitionDensity_nonneg σ t x)), huniv]
    exact ENNReal.one_lt_top
  · have heq : martingaleTransitionDensity σ t x = 0 := funext fun _ ↦ by
      rw [martingaleTransitionDensity_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]; rfl
    rw [heq]; exact integrable_zero _ _ _

/-- Normalization `∫ y, martingaleTransitionDensity σ t x y = 1` for `t ∈ Set.Ioc (0 : ℝ) 1` under
`IsBoundedC2Coeff`. -/
theorem integral_martingaleTransitionDensity {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (x : ℝ) :
    ∫ y, martingaleTransitionDensity σ t x y = 1 := by
  have huniv : (diffKernel σ ⟨t, ⟨ht.1.le, ht.2⟩⟩ x) univ = 1 := measure_univ
  rw [diffKernel_eq_withDensity hσ ht.1 x, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_martingaleTransitionDensity σ t x)
      (.of_forall (martingaleTransitionDensity_nonneg σ t x))] at huniv
  simpa [ENNReal.toReal_ofReal (integral_nonneg (martingaleTransitionDensity_nonneg σ t x))] using
    congrArg ENNReal.toReal huniv

/-- Uniqueness of the continuous transition density: any nonnegative continuous Lebesgue density
for `diffKernel σ t x` (`0 < (t : ℝ)`) coincides everywhere with
`martingaleTransitionDensity σ (t : ℝ) x`. -/
theorem eq_martingaleTransitionDensity_of_continuous_withDensity {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) {t : unitInterval} (ht0 : 0 < (t : ℝ)) {x : ℝ}
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_nn : ∀ y : ℝ, 0 ≤ q y)
    (hq_eq : diffKernel σ t x = volume.withDensity (fun y ↦ ENNReal.ofReal (q y))) :
    q = martingaleTransitionDensity σ (t : ℝ) x := by
  rw [diffKernel_eq_withDensity hσ ht0 x] at hq_eq
  have hae : q =ᵐ[volume] martingaleTransitionDensity σ (t : ℝ) x := by
    filter_upwards [(withDensity_eq_iff_of_sigmaFinite (μ := volume)
      (measurable_martingaleTransitionDensity σ (t : ℝ) x).ennreal_ofReal.aemeasurable
      hq_cont.measurable.ennreal_ofReal.aemeasurable).mp hq_eq] with y hy
    simpa only [ENNReal.toReal_ofReal (hq_nn y),
      ENNReal.toReal_ofReal (martingaleTransitionDensity_nonneg σ (t : ℝ) x y)] using
      (congrArg ENNReal.toReal hy).symm
  exact (hq_cont.ae_eq_iff_eq volume (continuous_martingaleTransitionDensity σ (t : ℝ) x)).mp hae

/-- Global non-asymptotic geodesic Gaussian bounds on `martingaleTransitionDensity` with explicit
constants `densityUpperConst δ L` and `densityLowerConst δ L`. -/
theorem martingaleTransitionDensity_bounds {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (x y : ℝ) :
    Real.exp (-densityLowerConst δ L * t) * (1 / Real.sqrt (2 * Real.pi * t)) *
        Real.sqrt (σ x / σ y) * (1 / σ y) * Real.exp (-lampertiDist σ x y ^ 2 / (2 * t)) ≤
      martingaleTransitionDensity σ t x y ∧
    martingaleTransitionDensity σ t x y ≤
      Real.exp (densityUpperConst δ L * t) * (1 / Real.sqrt (2 * Real.pi * t)) *
        Real.sqrt (σ x / σ y) * (1 / σ y) * Real.exp (-lampertiDist σ x y ^ 2 / (2 * t)) := by
  rw [martingaleTransitionDensity_of_isBoundedC2Coeff hσ ht x y]
  obtain ⟨hlo, hhi⟩ := lampertiBridgeFactor_bounds hσ ht x (lampertiTransform σ x y)
  have hpre : 0 ≤ (1 / Real.sqrt (2 * Real.pi * t)) * Real.sqrt (σ x / σ y) * (1 / σ y) *
      Real.exp (-lampertiDist σ x y ^ 2 / (2 * t)) := by
    have := hσ.pos x; have := hσ.pos y; have := ht.1; positivity
  constructor <;> nlinarith

/-- Existential statement of the global geodesic Gaussian transition density bounds with constants
`C₁` and `C₂` depending only on `δ` and `L`. -/
theorem exists_martingaleTransitionDensity_bounds (δ L : ℝ) :
    ∃ C₁ C₂ : ℝ, ∀ σ : ℝ → ℝ, IsBoundedC2Coeff δ L σ →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x y : ℝ,
        Real.exp (-C₂ * t) * (1 / Real.sqrt (2 * Real.pi * t)) *
            Real.sqrt (σ x / σ y) * (1 / σ y) * Real.exp (-lampertiDist σ x y ^ 2 / (2 * t)) ≤
          martingaleTransitionDensity σ t x y ∧
        martingaleTransitionDensity σ t x y ≤
          Real.exp (C₁ * t) * (1 / Real.sqrt (2 * Real.pi * t)) *
            Real.sqrt (σ x / σ y) * (1 / σ y) * Real.exp (-lampertiDist σ x y ^ 2 / (2 * t)) :=
  ⟨densityUpperConst δ L, densityLowerConst δ L, fun _ hσ _ ht x y ↦
    martingaleTransitionDensity_bounds hσ ht x y⟩

/-- Global Euclidean Gaussian transition density bounds with explicit constant
`densityLowerConst δ L` under `IsBoundedC2Coeff δ L σ`. -/
theorem martingaleTransitionDensity_euclidean_bounds {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (x y : ℝ) :
    Real.exp (-densityLowerConst δ L * t) * (δ ^ 2 / Real.sqrt (2 * Real.pi * t)) *
        Real.exp (-(x - y) ^ 2 / (2 * t * δ ^ 2)) ≤
      martingaleTransitionDensity σ t x y ∧
    martingaleTransitionDensity σ t x y ≤
      Real.exp (densityLowerConst δ L * t) * (1 / (δ ^ 2 * Real.sqrt (2 * Real.pi * t))) *
        Real.exp (-δ ^ 2 * (x - y) ^ 2 / (2 * t)) := by
  obtain ⟨hlo, hhi⟩ := martingaleTransitionDensity_bounds hσ ht x y
  obtain ⟨hd_lo, hd_hi⟩ := lampertiDist_bounds_of_isBoundedC2Coeff hσ x y
  have hδ := hσ.delta_pos
  have ht0 := ht.1
  have hrt : 0 < Real.sqrt (2 * Real.pi * t) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) ht0)
  have hinv_lo : δ ≤ 1 / σ y := by
    rw [one_div]; have h := inv_anti₀ (hσ.pos y) (hσ.lt_delta_inv y).le; rwa [inv_inv] at h
  have hinv_hi : 1 / σ y ≤ δ⁻¹ := by rw [one_div]; exact inv_anti₀ hδ (hσ.delta_lt y).le
  have hsqrt_lo : δ ≤ Real.sqrt (σ x / σ y) := by
    rw [← Real.sqrt_sq hδ.le]; refine Real.sqrt_le_sqrt ?_
    calc δ ^ 2 = δ * δ := sq δ
      _ ≤ σ x * (1 / σ y) := mul_le_mul (hσ.delta_lt x).le hinv_lo hδ.le (hσ.pos x).le
      _ = σ x / σ y := by ring
  have hsqrt_hi : Real.sqrt (σ x / σ y) ≤ δ⁻¹ := by
    rw [← Real.sqrt_sq (inv_pos.mpr hδ).le]; refine Real.sqrt_le_sqrt ?_
    calc σ x / σ y = σ x * (1 / σ y) := by ring
      _ ≤ δ⁻¹ * δ⁻¹ := mul_le_mul (hσ.lt_delta_inv x).le hinv_hi
          (div_nonneg zero_le_one (hσ.pos y).le) (inv_pos.mpr hδ).le
      _ = (δ⁻¹) ^ 2 := (sq δ⁻¹).symm
  have hexp_lo : Real.exp (-(x - y) ^ 2 / (2 * t * δ ^ 2)) ≤
      Real.exp (-lampertiDist σ x y ^ 2 / (2 * t)) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq : lampertiDist σ x y ^ 2 ≤ (x - y) ^ 2 / δ ^ 2 := by
      refine (pow_le_pow_left₀ (lampertiDist_nonneg σ x y) hd_hi 2).trans_eq ?_
      rw [mul_pow, sq_abs]; field_simp [hδ.ne']
    rw [neg_div, neg_div, neg_le_neg_iff,
      div_le_div_iff₀ (mul_pos two_pos ht0) (mul_pos (mul_pos two_pos ht0) (pow_pos hδ 2))]
    calc lampertiDist σ x y ^ 2 * (2 * t * δ ^ 2)
        = (lampertiDist σ x y ^ 2 * δ ^ 2) * (2 * t) := by ring
      _ ≤ ((x - y) ^ 2 / δ ^ 2 * δ ^ 2) * (2 * t) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (sq_nonneg δ))
          (mul_pos two_pos ht0).le
      _ = (x - y) ^ 2 * (2 * t) := by rw [div_mul_cancel₀ _ (pow_ne_zero 2 hδ.ne')]
  have hexp_hi : Real.exp (-lampertiDist σ x y ^ 2 / (2 * t)) ≤
      Real.exp (-δ ^ 2 * (x - y) ^ 2 / (2 * t)) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq := pow_le_pow_left₀ (mul_nonneg hδ.le (abs_nonneg _)) hd_lo 2
    rw [mul_pow, sq_abs] at hsq; rw [div_le_div_iff_of_pos_right (mul_pos two_pos ht0)]; linarith
  have hC_hi := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (densityUpperConst_le_densityLowerConst δ L) ht0.le)
  have hprod_nn := mul_nonneg (Real.sqrt_nonneg (σ x / σ y)) (div_nonneg zero_le_one (hσ.pos y).le)
  have hprod_lo : δ ^ 2 ≤ Real.sqrt (σ x / σ y) * (1 / σ y) :=
    (sq δ).trans_le (mul_le_mul hsqrt_lo hinv_lo hδ.le (Real.sqrt_nonneg _))
  have hprod_hi : Real.sqrt (σ x / σ y) * (1 / σ y) ≤ 1 / δ ^ 2 :=
    (mul_le_mul hsqrt_hi hinv_hi (div_nonneg zero_le_one (hσ.pos y).le)
      (inv_pos.mpr hδ).le).trans_eq (by field_simp [hδ.ne'])
  constructor
  · refine le_trans ?_ hlo
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul hprod_lo hexp_lo (Real.exp_nonneg _) hprod_nn)
      (mul_nonneg (Real.exp_nonneg (-densityLowerConst δ L * t)) (div_nonneg zero_le_one hrt.le))
    convert hm using 1 <;> ring
  · refine hhi.trans ?_
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul hC_hi
      (mul_le_mul hprod_hi hexp_hi (Real.exp_nonneg _) (div_nonneg zero_le_one (sq_nonneg δ)))
      (mul_nonneg hprod_nn (Real.exp_nonneg _)) (Real.exp_nonneg _)) (div_nonneg zero_le_one hrt.le)
    convert hm using 1 <;> ring

/-- Existential statement of the global Euclidean Gaussian transition density bounds with a
constant `C` depending only on `δ` and `L`. -/
theorem exists_martingaleTransitionDensity_euclidean_bounds (δ L : ℝ) :
    ∃ C : ℝ, ∀ σ : ℝ → ℝ, IsBoundedC2Coeff δ L σ →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x y : ℝ,
        Real.exp (-C * t) * (δ ^ 2 / Real.sqrt (2 * Real.pi * t)) *
            Real.exp (-(x - y) ^ 2 / (2 * t * δ ^ 2)) ≤
          martingaleTransitionDensity σ t x y ∧
        martingaleTransitionDensity σ t x y ≤
          Real.exp (C * t) * (1 / (δ ^ 2 * Real.sqrt (2 * Real.pi * t))) *
            Real.exp (-δ ^ 2 * (x - y) ^ 2 / (2 * t)) :=
  ⟨densityLowerConst δ L, fun _ hσ _ ht x y ↦
    martingaleTransitionDensity_euclidean_bounds hσ ht x y⟩

end TransitionDensity

end

end Papers.arxiv_2207_03312

end
