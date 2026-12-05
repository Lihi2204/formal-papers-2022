module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Chang Hung, "Generalization of
   Completely Monotone Conjecture for Tsallis entropy", arXiv:2212.09269v1,
   https://arxiv.org/abs/2212.09269. Original paper Copyright (c) 2022 Li-Chang Hung, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09269.FifthOrder
public import Papers.arxiv_2212_09269.FourthOrder
public import Papers.arxiv_2212_09269.SecondOrder
public import Papers.arxiv_2212_09269.ThirdOrder

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Completely Monotone Property for Tsallis and Shannon Entropy up to Order Five

Synthesis of the main completely monotone property (`\thlabel{thm: CMC conjecture for n=1 to 4}` and
Table 1) of Li-Chang Hung, *"Generalization of Completely Monotone Conjecture for Tsallis entropy"*
(`arXiv:2212.09269v1`), assembling orders `n = 1, 2, 3, 4, 5` for Tsallis differential entropy and
orders `n = 1, 2, 3, 4` for Shannon differential entropy along the Cauchy heat flow, together with
concrete intended-domain joint non-vacuity on Gaussian probability densities and the full Cauchy
counterexample bundle for `α = 1 / 2`.

## Main declarations

* `tsallisCMCInterval`, `iteratedDeriv_one_tsallisDiffEntropy_nonneg`,
  `iteratedDeriv_one_shannonDiffEntropy_nonneg`
* `completelyMonotone_tsallisDiffEntropy_one_to_five`,
  `completelyMonotone_tsallisDiffEntropy_one_to_five_of_one_lt`,
  `completelyMonotone_shannonDiffEntropy_one_to_four`
* `cauchy_standing_assumptions_and_divergent_half_tsallis`
* `hasAlphaHeatDecay_isotropicGaussianPDF`, `gaussian_satisfies_all_cmc_hypotheses`,
  `completelyMonotone_tsallisDiffEntropy_gaussian`

## Source correspondence (`arXiv:2212.09269v1`)

* `\thlabel{thm: CMC conjecture for n=1 to 4}` and Table 1 (,
  `main.tex:394-426`): `tsallisCMCInterval`, `completelyMonotone_tsallisDiffEntropy_one_to_five`,
  `completelyMonotone_tsallisDiffEntropy_one_to_five_of_one_lt`.
* Shannon recovery remark for `n = 1, 2, 3, 4` (`main.tex:437`):
  `completelyMonotone_shannonDiffEntropy_one_to_four`.

## Formalization Notes

For `α ∈ (0, 1)` (`n = 1, 2, 3`), `cauchy_standing_assumptions_and_divergent_half_tsallis` shows
that the Cauchy density `g(y) = (π(1 + y^2))⁻¹` satisfies all standing assumptions (`main.tex:369`),
belongs to `(thirdOrderThreshold, 1)` at `α = 1 / 2`, yet has `∫⁻ u(t, x)^{1/2} dx = ∞` for every
`t > 0`. At the Shannon limit `α = 1`, `not_integrable_mul_log_heatSolution_inv_log_sq`
(`TailIntegrability.lean`) constructs `g(y) = (2(e + |y|)(log(e + |y|))^2)⁻¹` satisfying all
standing assumptions while `u(t, ·) log u(t, ·) ∉ L¹(ℝ)` for all `t > 0`. `HasAlphaHeatDecay α g`
repairs both regimes (power moment `q > (1 - α)/α` for `0 < α < 1` and polylogarithmic moments
for `α = 1`), while `α > 1` holds with no additional tail assumption. See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2212_09269

open Filter MeasureTheory Real Set
open scoped Topology

noncomputable section

section MasterCMCTheorem

/-- Admissible Tsallis parameter interval `I_n` for order `n ∈ {1, 2, 3, 4, 5}` along the Cauchy
heat flow:
* `n = 1`: `(0, 1) ∪ (1, ∞)`
* `n = 2`: `(0, 1) ∪ (1, 3]`
* `n = 3`: `(thirdOrderThreshold, 1) ∪ (1, 2]` (`thirdOrderThreshold ≈ 0.389214`)
* `n = 4`: `(1, 2)`
* `n = 5`: `(fifthOrderThreshold, 2)` (`fifthOrderThreshold = 17 / 11 ∈ (1.54, 1.55)`)
* `0` or `n ≥ 6`: `∅`. -/
def tsallisCMCInterval : ℕ → Set ℝ
  | 1 => Ioo 0 1 ∪ Ioi 1
  | 2 => Ioo 0 1 ∪ Ioc 1 3
  | 3 => Ioo thirdOrderThreshold 1 ∪ Ioc 1 2
  | 4 => Ioo 1 2
  | 5 => Ioo fifthOrderThreshold 2
  | _ => ∅

@[simp] theorem tsallisCMCInterval_one : tsallisCMCInterval 1 = Ioo 0 1 ∪ Ioi 1 := rfl

@[simp] theorem tsallisCMCInterval_two : tsallisCMCInterval 2 = Ioo 0 1 ∪ Ioc 1 3 := rfl

@[simp] theorem tsallisCMCInterval_three :
    tsallisCMCInterval 3 = Ioo thirdOrderThreshold 1 ∪ Ioc 1 2 := rfl

@[simp] theorem tsallisCMCInterval_four : tsallisCMCInterval 4 = Ioo 1 2 := rfl

@[simp] theorem tsallisCMCInterval_five : tsallisCMCInterval 5 = Ioo fifthOrderThreshold 2 := rfl

/-- Nonnegativity of the first iterated time derivative of Tsallis differential entropy along the
Cauchy heat flow for `α ∈ (0, 1) ∪ (1, ∞)` under `HasAlphaHeatDecay α g`. -/
theorem iteratedDeriv_one_tsallisDiffEntropy_nonneg {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hα : α ∈ Ioo (0 : ℝ) 1 ∪ Ioi 1) (hdec : HasAlphaHeatDecay α g) {t : ℝ} (ht : 0 < t) :
    0 ≤ iteratedDeriv 1 (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g s)) t := by
  have hα₀ : 0 < α := by rcases hα with ⟨h0, _⟩ | h1 <;> [linarith; linarith [mem_Ioi.mp h1]]
  have hα₁ : α ≠ 1 := by rcases hα with ⟨_, h1⟩ | h1 <;> [linarith; linarith [mem_Ioi.mp h1]]
  obtain ⟨hd, hnn⟩ := hasDerivAt_tsallisDiffEntropy_heatSolution hgc hM hg hα₀ hα₁ hdec ht
  rwa [iteratedDeriv_one, hd.deriv]

/-- Nonnegativity of the first iterated time derivative of Shannon differential entropy along the
Cauchy heat flow under `HasAlphaHeatDecay 1 g`. -/
theorem iteratedDeriv_one_shannonDiffEntropy_nonneg {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hdec : HasAlphaHeatDecay 1 g) {t : ℝ} (ht : 0 < t) :
    0 ≤ iteratedDeriv 1
      (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatSolution g s)) t := by
  rw [iteratedDeriv_one, (hasDerivAt_shannonDiffEntropy_heatSolution hgc hM hg hdec ht).deriv]
  exact mul_nonneg (by positivity) (integral_nonneg fun x ↦
    mul_nonneg (nonneg_heatSolution hg.nonneg t x) (sq_nonneg _))

/-- **Completely monotone property for Tsallis differential entropy up to order five**:
for every bounded continuous probability density `g`, every order `n ∈ {1, 2, 3, 4, 5}`, every
`α ∈ tsallisCMCInterval n` satisfying `HasAlphaHeatDecay α g` (which holds automatically whenever
`α > 1`), and every `t > 0`,
`0 ≤ (-1)^(n + 1) * (d^n / dt^n) H_α[u(t)]`. -/
theorem completelyMonotone_tsallisDiffEntropy_one_to_five {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    {n : ℕ} (hn : n ∈ ({1, 2, 3, 4, 5} : Finset ℕ))
    {α : ℝ} (hα : α ∈ tsallisCMCInterval n) (hdec : HasAlphaHeatDecay α g)
    {t : ℝ} (ht : 0 < t) :
    0 ≤ (-1 : ℝ) ^ (n + 1) *
      iteratedDeriv n (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g s)) t := by
  fin_cases hn
  · simpa using iteratedDeriv_one_tsallisDiffEntropy_nonneg hgc hM hg hα hdec ht
  · have h := iteratedDeriv_two_tsallisDiffEntropy_nonpos hgc hM hg hα hdec ht
    rw [show (-1 : ℝ) ^ (2 + 1) = -1 by norm_num]; linarith
  · have h := iteratedDeriv_three_tsallisDiffEntropy_nonneg hgc hM hg hα hdec ht
    rw [show (-1 : ℝ) ^ (3 + 1) = 1 by norm_num]; linarith
  · have h := iteratedDeriv_four_tsallisDiffEntropy_nonpos hgc hM hg hα ht
    rw [show (-1 : ℝ) ^ (4 + 1) = -1 by norm_num]; linarith
  · have h := iteratedDeriv_five_tsallisDiffEntropy_nonneg hgc hM hg hα ht
    rw [show (-1 : ℝ) ^ (5 + 1) = 1 by norm_num]; linarith

/-- Unconditional completely monotone property for Tsallis differential entropy across all `α > 1`
in `tsallisCMCInterval n` (`n ∈ {1, 2, 3, 4, 5}`), requiring only that `g` be a bounded continuous
probability density. -/
theorem completelyMonotone_tsallisDiffEntropy_one_to_five_of_one_lt {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    {n : ℕ} (hn : n ∈ ({1, 2, 3, 4, 5} : Finset ℕ))
    {α : ℝ} (hα1 : 1 < α) (hα : α ∈ tsallisCMCInterval n) {t : ℝ} (ht : 0 < t) :
    0 ≤ (-1 : ℝ) ^ (n + 1) *
      iteratedDeriv n (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g s)) t :=
  completelyMonotone_tsallisDiffEntropy_one_to_five hgc hM hg hn hα
    (hasAlphaHeatDecay_of_one_lt hα1 g) ht

/-- Completely monotone property for Shannon differential entropy (`α = 1`) along the Cauchy heat
flow for orders `n ∈ {1, 2, 3, 4}` under `HasAlphaHeatDecay 1 g`:
`0 ≤ (-1)^(n + 1) * (d^n / dt^n) H_1[u(t)]`. -/
theorem completelyMonotone_shannonDiffEntropy_one_to_four {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hdec : HasAlphaHeatDecay 1 g)
    {n : ℕ} (hn : n ∈ ({1, 2, 3, 4} : Finset ℕ)) {t : ℝ} (ht : 0 < t) :
    0 ≤ (-1 : ℝ) ^ (n + 1) * iteratedDeriv n
      (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatSolution g s)) t := by
  fin_cases hn
  · simpa using iteratedDeriv_one_shannonDiffEntropy_nonneg hgc hM hg hdec ht
  · have h := iteratedDeriv_two_shannonDiffEntropy_nonpos hgc hM hg hdec ht
    rw [show (-1 : ℝ) ^ (2 + 1) = -1 by norm_num]; linarith
  · have h := iteratedDeriv_three_shannonDiffEntropy_nonneg hgc hM hg hdec ht
    rw [show (-1 : ℝ) ^ (3 + 1) = 1 by norm_num]; linarith
  · have h := iteratedDeriv_four_shannonDiffEntropy_nonpos hgc hM hg hdec ht
    rw [show (-1 : ℝ) ^ (4 + 1) = -1 by norm_num]; linarith

end MasterCMCTheorem

section CauchyCounterexampleAndNonVacuity

/-- Complete Cauchy counterexample bundle at `α = 1 / 2`: `g(y) = (π(1 + y^2))⁻¹` is a bounded
continuous probability density and `1 / 2` lies in `tsallisCMCInterval n` for each `n ∈ {1, 2, 3}`,
yet for every `t > 0` the power `u(t, ·)^{1/2}` is not `L¹`-integrable and its Lebesgue integral
diverges to `⊤`. -/
theorem cauchy_standing_assumptions_and_divergent_half_tsallis :
    let g : ℝ → ℝ := fun y ↦ (π * (1 + y ^ 2))⁻¹
    Continuous g ∧ (∀ y : ℝ, |g y| ≤ π⁻¹) ∧ InformationTheory.IsProbabilityDensity g ∧
      (1 / 2 : ℝ) ∈ tsallisCMCInterval 1 ∧
      (1 / 2 : ℝ) ∈ tsallisCMCInterval 2 ∧
      (1 / 2 : ℝ) ∈ tsallisCMCInterval 3 ∧
      ∀ {t : ℝ}, 0 < t →
        ¬ Integrable (fun x : ℝ ↦ (heatSolution g t x) ^ (1 / 2 : ℝ)) volume ∧
          (∫⁻ x : ℝ, ENNReal.ofReal ((heatSolution g t x) ^ (1 / 2 : ℝ))) = ⊤ := by
  intro g
  have h1y_pos : ∀ y : ℝ, 0 < 1 + y ^ 2 := fun y ↦ add_pos_of_pos_of_nonneg one_pos (sq_nonneg y)
  have hgc : Continuous g :=
    (continuous_const.mul (continuous_const.add (continuous_pow 2))).inv₀ fun y ↦
      (mul_pos Real.pi_pos (h1y_pos y)).ne'
  have hbd : ∀ y : ℝ, |g y| ≤ π⁻¹ := fun y ↦ by
    dsimp only [g]
    rw [abs_of_pos (inv_pos.mpr (mul_pos Real.pi_pos (h1y_pos y)))]
    exact inv_anti₀ Real.pi_pos (by nlinarith [Real.pi_pos, sq_nonneg y])
  have hg_pd : InformationTheory.IsProbabilityDensity g :=
    InformationTheory.isProbabilityDensity_cauchy_not_hasFiniteSecondMoment.1
  have hmem3 : (1 / 2 : ℝ) ∈ tsallisCMCInterval 3 :=
    Or.inl ⟨by linarith [thirdOrderThreshold_mem_Ioo.2], by norm_num⟩
  refine ⟨hgc, hbd, hg_pd, Or.inl ⟨by norm_num, by norm_num⟩, Or.inl ⟨by norm_num, by norm_num⟩,
    hmem3, fun {t} ht ↦ ?_⟩
  have hnot := not_integrable_rpow_half_heatSolution_cauchy ht
  refine ⟨hnot, ?_⟩
  by_contra hlt_top
  apply hnot
  have hc0 : Continuous (heatSolution g t) :=
    (continuous_heatSolution hgc hbd).comp (continuous_const.prodMk continuous_id)
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (heatSolution g t x) ^ (1 / 2 : ℝ)) volume :=
    (hc0.rpow_const fun x ↦ Or.inl (pos_heatSolution hgc hg_pd ht x).ne').aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦
    Real.rpow_nonneg (nonneg_heatSolution hg_pd.nonneg t x) _)]
  exact lt_top_iff_ne_top.mpr hlt_top

/-- Every isotropic Gaussian probability density `isotropicGaussianPDF v` (`v > 0`) satisfies
`HasAlphaHeatDecay α` for **all** `α > 0`. -/
theorem hasAlphaHeatDecay_isotropicGaussianPDF {v α : ℝ} (hv : 0 < v) (hα : 0 < α) :
    HasAlphaHeatDecay α (InformationTheory.isotropicGaussianPDF v) := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · refine Or.inr (Or.inr ⟨hα, hlt, (1 - α) / α + 1, by linarith, ?_⟩)
    let q : ℝ := (1 - α) / α + 1
    have hq0 : 0 ≤ q := by dsimp only [q]; positivity [sub_nonneg.mpr hlt.le]
    let C : ℝ := (2 * π * v) ^ (-(1 : ℝ) / 2) * Real.exp (v * q ^ 2)
    have hdom : Integrable (fun y : ℝ ↦ C * Real.exp (-(1 / (4 * v)) * y ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * v))).const_mul C
    have hgc : Continuous (InformationTheory.isotropicGaussianPDF v : ℝ → ℝ) :=
      (InformationTheory.contDiff_isotropicGaussianPDF (E := ℝ) v (k := 0)).continuous
    have hmeas : AEStronglyMeasurable
        (fun y : ℝ ↦ (1 + |y|) ^ q * InformationTheory.isotropicGaussianPDF v y) volume :=
      (((continuous_const.add continuous_abs).rpow_const fun _ ↦
        Or.inr hq0).mul hgc).aestronglyMeasurable
    refine hdom.mono' hmeas (ae_of_all _ fun y ↦ ?_)
    have hnn_g := InformationTheory.isotropicGaussianPDF_nonneg v y
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) q) hnn_g),
      InformationTheory.isotropicGaussianPDF_apply hv y, Module.finrank_self, Nat.cast_one,
      Real.norm_eq_abs, sq_abs]
    have h1y : (1 + |y|) ^ q ≤ Real.exp (q * |y|) := by
      calc (1 + |y|) ^ q ≤ (Real.exp |y|) ^ q :=
            Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp |y|]) hq0
        _ = Real.exp (q * |y|) := by rw [← Real.exp_mul, mul_comm]
    have hexp_le : q * |y| - y ^ 2 / (2 * v) ≤ v * q ^ 2 - (1 / (4 * v)) * y ^ 2 := by
      have hsq : 0 ≤ (|y| - 2 * v * q) ^ 2 := sq_nonneg _
      have hv4 : 0 < 4 * v := by positivity
      rw [← sub_nonneg]
      have hident : v * q ^ 2 - (1 / (4 * v)) * y ^ 2 - (q * |y| - y ^ 2 / (2 * v)) =
          (|y| - 2 * v * q) ^ 2 / (4 * v) := by
        field_simp [hv.ne']
        nlinarith [sq_abs y]
      rw [hident]
      exact div_nonneg hsq hv4.le
    calc (1 + |y|) ^ q * ((2 * π * v) ^ (-(1 : ℝ) / 2) * Real.exp (-y ^ 2 / (2 * v)))
        = (2 * π * v) ^ (-(1 : ℝ) / 2) * ((1 + |y|) ^ q * Real.exp (-y ^ 2 / (2 * v))) := by ring
      _ ≤ (2 * π * v) ^ (-(1 : ℝ) / 2) * (Real.exp (q * |y|) * Real.exp (-y ^ 2 / (2 * v))) := by
          gcongr
      _ = (2 * π * v) ^ (-(1 : ℝ) / 2) * Real.exp (q * |y| - y ^ 2 / (2 * v)) := by
          rw [← Real.exp_add]; congr 2; ring
      _ ≤ (2 * π * v) ^ (-(1 : ℝ) / 2) * Real.exp (v * q ^ 2 - (1 / (4 * v)) * y ^ 2) := by
          gcongr
      _ = C * Real.exp (-(1 / (4 * v)) * y ^ 2) := by
          dsimp only [C]
          rw [show v * q ^ 2 - (1 / (4 * v)) * y ^ 2 = v * q ^ 2 + (-(1 / (4 * v)) * y ^ 2) by ring,
            Real.exp_add]
          ring
  · exact hasAlphaHeatDecay_of_hasFiniteSecondMoment (by norm_num : (1 / 3 : ℝ) < 1)
      (InformationTheory.hasFiniteSecondMoment_isotropicGaussianPDF (E := ℝ) hv)
  · exact hasAlphaHeatDecay_of_one_lt hgt _

/-- **Intended-domain joint non-vacuity**: the concrete standard Gaussian probability density
`isotropicGaussianPDF 1` jointly satisfies continuity, uniform boundedness, `IsProbabilityDensity`,
and `HasAlphaHeatDecay α` simultaneously for **every** `α > 0`. -/
theorem gaussian_satisfies_all_cmc_hypotheses :
    let g : ℝ → ℝ := InformationTheory.isotropicGaussianPDF 1
    Continuous g ∧
      (∀ y : ℝ, |g y| ≤ (2 * π) ^ (-(1 : ℝ) / 2)) ∧
      InformationTheory.IsProbabilityDensity g ∧
      ∀ {α : ℝ}, 0 < α → HasAlphaHeatDecay α g := by
  intro g
  refine ⟨(InformationTheory.contDiff_isotropicGaussianPDF (E := ℝ) 1 (k := 0)).continuous,
    fun y ↦ ?_, InformationTheory.isProbabilityDensity_isotropicGaussianPDF (E := ℝ) one_pos,
    fun hα ↦ hasAlphaHeatDecay_isotropicGaussianPDF one_pos hα⟩
  dsimp only [g]
  rw [abs_of_nonneg (InformationTheory.isotropicGaussianPDF_nonneg 1 y),
    InformationTheory.isotropicGaussianPDF_apply one_pos y, Module.finrank_self, Nat.cast_one]
  simp only [mul_one]
  have hexp : Real.exp (-‖y‖ ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by norm_num))
  have hc_nn : 0 ≤ (2 * π) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_nonneg (mul_pos two_pos Real.pi_pos).le _
  exact (mul_le_mul_of_nonneg_left hexp hc_nn).trans_eq (mul_one _)

/-- Concrete specialization of the completely monotone property to the standard Gaussian initial
density `isotropicGaussianPDF 1` across all `n ∈ {1, 2, 3, 4, 5}`, all `α ∈ tsallisCMCInterval n`
(both `0 < α < 1` and `α > 1`), and all `t > 0`. -/
theorem completelyMonotone_tsallisDiffEntropy_gaussian
    {n : ℕ} (hn : n ∈ ({1, 2, 3, 4, 5} : Finset ℕ))
    {α : ℝ} (hα : α ∈ tsallisCMCInterval n) {t : ℝ} (ht : 0 < t) :
    0 ≤ (-1 : ℝ) ^ (n + 1) * iteratedDeriv n
      (fun s : ℝ ↦ tsallisDiffEntropy α
        (heatSolution (InformationTheory.isotropicGaussianPDF 1) s)) t := by
  rcases gaussian_satisfies_all_cmc_hypotheses with ⟨hgc, hM, hg, hdec⟩
  have hα_pos : 0 < α := by
    fin_cases hn
    · rcases hα with ⟨h0, _⟩ | h1 <;> [linarith; linarith [mem_Ioi.mp h1]]
    · rcases hα with ⟨h0, _⟩ | ⟨h1, _⟩ <;> linarith
    · rcases hα with ⟨h0, _⟩ | ⟨h1, _⟩ <;> linarith [thirdOrderThreshold_pos]
    · exact zero_lt_one.trans hα.1
    · have := fifthOrderThreshold_mem_Ioo.1; linarith [hα.1]
  exact completelyMonotone_tsallisDiffEntropy_one_to_five hgc hM hg hn hα (hdec hα_pos) ht

end CauchyCounterexampleAndNonVacuity

end
end Papers.arxiv_2212_09269
