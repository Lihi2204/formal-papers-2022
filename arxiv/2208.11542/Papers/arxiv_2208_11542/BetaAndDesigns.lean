module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky,
   "Improving exploration strategies in large dimensions and rate of convergence of global
   random search algorithms", arXiv:2208.11542 (v2), https://arxiv.org/abs/2208.11542. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.FourParamBeta
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2208_11542.Defs
public import TauCeti.Probability.Distributions.Arcsine.Basic
public import TauCeti.Probability.Distributions.Arcsine.PDF
public import TauCeti.Probability.Distributions.Beta.Basic

import PaperLib.InformationTheory.Coding.PlotkinGriesmer
import PaperLib.InformationTheory.Coding.SpherePacking
import PaperLib.Probability.Distributions.UniformSphere
import Papers.arxiv_2208_11542.JensenBounds
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Moments.Pi

/-!
# Symmetric Beta Priors and Nested Quarter-Cube Exploration Designs

This module formalizes non-uniform symmetric Beta and arcsine target priors together with scaled
`δ`-cube sampling distributions, proves the high-dimensional coverage dichotomy (`δ`-effect) under
symmetric Beta and arcsine priors, and develops the coding-theoretic analysis of nested
quarter-cube vertex exploration designs for Noonan and Zhigljavsky, *Improving exploration
strategies in large dimensions and rate of convergence of global random search algorithms*,
`arXiv:2208.11542v2`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2208.11542».symBetaDensity`, `Papers.«arxiv-2208.11542».scaledSymBetaDensity`,
  `Papers.«arxiv-2208.11542».scaledSymBetaMeasure` (specializing
  `ProbabilityTheory.fourParamBetaMeasure`),
  `Papers.«arxiv-2208.11542».scaledSymBetaMeasure_eq_withDensity`,
  `Papers.«arxiv-2208.11542».integral_id_scaledSymBetaMeasure`,
  `Papers.«arxiv-2208.11542».variance_id_scaledSymBetaMeasure`: 1D symmetric Beta and `δ`-cube
  rescaled densities/laws, arcsine and uniform specializations, and exact moments.
* `Papers.«arxiv-2208.11542».symBetaCubeMeasure`, `Papers.«arxiv-2208.11542».symBetaPriorMeasure`
  (with `α = 1` equal to `EuclideanSpace.unitCubeMeasure`),
  `Papers.«arxiv-2208.11542».tendsto_expectedCoverage_symBeta_dichotomy`,
  `Papers.«arxiv-2208.11542».tendsto_expectedCoverage_arcsine_dichotomy`: `d`-dimensional product
  measures and sharp high-dimensional `0`–`1` coverage dichotomy for `0 < δ < 1` vs. `δ = 1`.
* `Papers.«arxiv-2208.11542».vertexToBool`, `Papers.«arxiv-2208.11542».boolToVertex`,
  `Papers.«arxiv-2208.11542».quarterCubeEquivBool`, `Papers.«arxiv-2208.11542».vertexHammingDist`,
  `Papers.«arxiv-2208.11542».IsNestedQuarterCubeDesign`,
  `Papers.«arxiv-2208.11542».IsNestedQuarterCubeDesign.prefix`: `{1/4, 3/4}^d ≃ (Fin d → Bool)`,
  Euclidean–Hamming identities, and nested center-plus-vertex exploration designs.
* `Papers.«arxiv-2208.11542».plotkin_bound_nestedQuarterCubeDesign`,
  `Papers.«arxiv-2208.11542».plotkin_bound_nestedQuarterCubeDesign_even`,
  `Papers.«arxiv-2208.11542».plotkin_bound_nestedQuarterCubeDesign_odd`,
  `Papers.«arxiv-2208.11542».paperHammingBound`,
  `Papers.«arxiv-2208.11542».paperHammingBound_twentyOne_five`,
  `Papers.«arxiv-2208.11542».paperHammingBound_int_twentyOne_five`,
  `Papers.«arxiv-2208.11542».counterexample_paper_hamming_bound_d21_n5`,
  `Papers.«arxiv-2208.11542».exists_nestedQuarterCubeDesign_d21_n5_k14`,
  `Papers.«arxiv-2208.11542».exists_extend_nestedQuarterCubeDesign`,
  `Papers.«arxiv-2208.11542».exists_nestedQuarterCubeDesign_gilbert_varshamov`: binary Plotkin
  bounds, `(21, 5)` disproof and sharp `k = 14` simplex-code witness, and greedy Gilbert–Varshamov
  extension and existence.

## Source correspondence

Corresponds to `global_random_search.tex` (`arXiv:2208.11542v2`):
* Section 4.3 (`\label{sec:delta1_3}`, lines 1058–1113, Figures 21–24): symmetric Beta and arcsine
  priors, rescaled `δ`-cube densities/measures, and high-dimensional coverage dichotomy.
* Section 6 (lines 1318–1320): `{1/4, 3/4}^d` Hamming geometry, nested designs, Plotkin bounds,
  `paperHammingBound`, and Gilbert–Varshamov existence.

## Formalization notes

In `arXiv:2208.11542v2`, Section 6 (lines 1318–1320), for `d > 20` and `1 < n_max < 2 ^ d`, the
authors state that after `x_1 = 1/2`, the remaining `n_max - 1` points can be chosen from
`{1/4, 3/4}^d` at pairwise Hamming distance at least `⌊d - log_2(n_max - 1)⌋ + 1`. By the binary
Plotkin bound (`plotkin_bound_nestedQuarterCubeDesign`), `2 * k * (n_max - 2) ≤ d * (n_max - 1)`
for `n_max ≥ 3`. At `(d, n_max) = (21, 5)` (`21 > 20`, `1 < 5 < 2 ^ 21`), the stated bound equals
`20`, yet no design exists for `k ≥ 15` (`counterexample_paper_hamming_bound_d21_n5`) while `k = 14`
is achieved (`exists_nestedQuarterCubeDesign_d21_n5_k14`). The Gilbert–Varshamov condition
`(n_max - 2) * ∑_{j < k} C(d, j) < 2 ^ d` yields nested designs for all `n_max ≥ 1`
(`exists_nestedQuarterCubeDesign_gilbert_varshamov`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_11542

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal

/-! ### 1. One-dimensional symmetric Beta and rescaled `δ`-cube densities and measures -/

/-- One-dimensional symmetric Beta probability density `p_α(t) = betaPDFReal α α t` on `(0, 1)`. -/
noncomputable def symBetaDensity (α t : ℝ) : ℝ := ProbabilityTheory.betaPDFReal α α t

theorem symBetaDensity_def (α t : ℝ) :
    symBetaDensity α t = ProbabilityTheory.betaPDFReal α α t := by rfl

/-- On `(0, 1)`, `symBetaDensity α t` equals `t ^ (α - 1) * (1 - t) ^ (α - 1) / Beta(α, α)`. -/
theorem symBetaDensity_of_mem_Ioo (α : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    symBetaDensity α t = t ^ (α - 1) * (1 - t) ^ (α - 1) / ProbabilityTheory.beta α α := by
  rw [symBetaDensity_def, ProbabilityTheory.betaPDFReal,
    ite_eq_left_iff.mpr fun h ↦ (h (mem_Ioo.mp ht)).elim]; ring

/-- Outside `(0, 1)`, `symBetaDensity α t` vanishes. -/
theorem symBetaDensity_of_notMem_Ioo (α : ℝ) {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    symBetaDensity α t = 0 := by
  rw [symBetaDensity_def, ProbabilityTheory.betaPDFReal,
    ite_eq_right_iff.mpr fun h ↦ (ht (mem_Ioo.mpr h)).elim]

/-- For `0 < α` and `t ∈ (0, 1)`, `symBetaDensity α t` is strictly positive. -/
theorem symBetaDensity_pos {α t : ℝ} (hα : 0 < α) (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < symBetaDensity α t :=
  ProbabilityTheory.betaPDFReal_pos ht.1 ht.2 hα hα

/-- At `α = 1 / 2`, the symmetric Beta density coincides with the arcsine density on `(0, 1)`. -/
theorem symBetaDensity_one_half (t : ℝ) :
    symBetaDensity (1 / 2) t = TauCeti.Probability.arcsinePDFReal t :=
  (TauCeti.Probability.arcsinePDFReal_eq_betaPDFReal t).symm

/-- At `α = 1`, the symmetric Beta density equals `1` at every point of `(0, 1)`. -/
theorem symBetaDensity_one_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    symBetaDensity 1 t = 1 := by
  rw [symBetaDensity_of_mem_Ioo 1 ht, ProbabilityTheory.beta_one_left zero_lt_one]; simp

/-- Rescaled symmetric Beta density `p_{α, δ}(t)` supported on `((1 - δ) / 2, (1 + δ) / 2)`. -/
noncomputable def scaledSymBetaDensity (α δ t : ℝ) : ℝ :=
  if (1 - δ) / 2 < t ∧ t < (1 + δ) / 2 then
    (2 * (2 * δ) ^ (1 - 2 * α) / ProbabilityTheory.beta α α) * (δ ^ 2 - (2 * t - 1) ^ 2) ^ (α - 1)
  else 0

theorem scaledSymBetaDensity_def (α δ t : ℝ) :
    scaledSymBetaDensity α δ t =
      if (1 - δ) / 2 < t ∧ t < (1 + δ) / 2 then
        (2 * (2 * δ) ^ (1 - 2 * α) / ProbabilityTheory.beta α α) *
          (δ ^ 2 - (2 * t - 1) ^ 2) ^ (α - 1)
      else 0 := by rfl

/-- Exact affine rescaling relation between `scaledSymBetaDensity α δ` and `symBetaDensity α` for
`0 < δ`. -/
theorem scaledSymBetaDensity_eq_inv_mul_symBetaDensity (α : ℝ) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    scaledSymBetaDensity α δ t = δ⁻¹ * symBetaDensity α ((t - (1 - δ) / 2) / δ) := by
  set u : ℝ := (t - (1 - δ) / 2) / δ
  have hcond : ((1 - δ) / 2 < t ∧ t < (1 + δ) / 2) ↔ (0 < u ∧ u < 1) := by
    dsimp only [u]; rw [div_pos_iff_of_pos_right hδ, div_lt_iff₀ hδ]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  by_cases ht : (1 - δ) / 2 < t ∧ t < (1 + δ) / 2
  · have hu : 0 < u ∧ u < 1 := hcond.mp ht
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have h2δ : 0 < 2 * δ := by positivity
    have hquad : δ ^ 2 - (2 * t - 1) ^ 2 = (2 * δ) ^ 2 * (u * (1 - u)) := by
      have : t = (1 - δ) / 2 + δ * u := by dsimp only [u]; field_simp [hδ.ne']; ring
      rw [this]; ring
    have hrpow : (δ ^ 2 - (2 * t - 1) ^ 2) ^ (α - 1) =
        (2 * δ) ^ (2 * α - 2) * (u ^ (α - 1) * (1 - u) ^ (α - 1)) := by
      rw [hquad, Real.mul_rpow (sq_nonneg _) (mul_nonneg hu.1.le h1u.le),
        Real.mul_rpow hu.1.le h1u.le, ← Real.rpow_natCast (2 * δ) 2, ← Real.rpow_mul h2δ.le]
      congr 2; ring
    have hscale : 2 * ((2 * δ) ^ (1 - 2 * α) * (2 * δ) ^ (2 * α - 2)) = δ⁻¹ := by
      rw [← Real.rpow_add h2δ, show (1 - 2 * α) + (2 * α - 2) = (-1 : ℝ) by ring, Real.rpow_neg_one]
      field_simp [hδ.ne']
    rw [scaledSymBetaDensity_def, ite_eq_left_iff.mpr fun h ↦ (h ht).elim,
      symBetaDensity_of_mem_Ioo α hu, hrpow]
    linear_combination (u ^ (α - 1) * (1 - u) ^ (α - 1) / ProbabilityTheory.beta α α) * hscale
  · rw [scaledSymBetaDensity_def, ite_eq_right_iff.mpr fun h ↦ (ht h).elim,
      symBetaDensity_of_notMem_Ioo α fun h ↦ ht (hcond.mpr h), mul_zero]

/-- At `α = 1` and `0 < δ`, `scaledSymBetaDensity 1 δ` equals `δ⁻¹` on
`((1 - δ) / 2, (1 + δ) / 2)`. -/
theorem scaledSymBetaDensity_one_of_mem_Ioo {δ t : ℝ} (hδ : 0 < δ)
    (ht : t ∈ Ioo ((1 - δ) / 2) ((1 + δ) / 2)) : scaledSymBetaDensity 1 δ t = δ⁻¹ := by
  rw [scaledSymBetaDensity_eq_inv_mul_symBetaDensity 1 hδ t, symBetaDensity_one_of_mem_Ioo, mul_one]
  exact ⟨div_pos (by linarith [ht.1]) hδ, (div_lt_iff₀ hδ).mpr (by linarith [ht.2])⟩

/-- One-dimensional probability law on `[1/2 - δ/2, 1/2 + δ/2]` specializing
`ProbabilityTheory.fourParamBetaMeasure α α ((1 - δ) / 2) ((1 + δ) / 2)`. -/
noncomputable abbrev scaledSymBetaMeasure (α δ : ℝ) : Measure ℝ :=
  ProbabilityTheory.fourParamBetaMeasure α α ((1 - δ) / 2) ((1 + δ) / 2)

/-- For `0 < δ`, `scaledSymBetaMeasure α δ` has Lebesgue density `scaledSymBetaDensity α δ`. -/
theorem scaledSymBetaMeasure_eq_withDensity (α : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    scaledSymBetaMeasure α δ =
      volume.withDensity (fun t ↦ ENNReal.ofReal (scaledSymBetaDensity α δ t)) := by
  have hfun : (fun x : ℝ ↦ (1 - δ) / 2 + ((1 + δ) / 2 - (1 - δ) / 2) * x) =
      fun u : ℝ ↦ (1 - δ) / 2 + δ * u := funext fun _ ↦ by ring
  dsimp only [scaledSymBetaMeasure]
  rw [ProbabilityTheory.fourParamBetaMeasure_def, hfun,
    TauCeti.Probability.betaMeasure_eq_withDensity_ofReal α α,
    TauCeti.Probability.map_affine_withDensity_volume _ hδ.ne']
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.affineDensity_apply, abs_of_pos hδ,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le),
    scaledSymBetaDensity_eq_inv_mul_symBetaDensity α hδ t, symBetaDensity_def]

/-- At `δ = 1`, `scaledSymBetaMeasure α 1` recovers `betaMeasure α α`. -/
@[simp] theorem scaledSymBetaMeasure_one_right (α : ℝ) :
    scaledSymBetaMeasure α 1 = ProbabilityTheory.betaMeasure α α := by
  dsimp only [scaledSymBetaMeasure]
  rw [show (1 - (1 : ℝ)) / 2 = 0 by norm_num, show (1 + (1 : ℝ)) / 2 = 1 by norm_num,
    ProbabilityTheory.fourParamBetaMeasure_zero_one α α]

/-- At `(α, δ) = (1 / 2, 1)`, `scaledSymBetaMeasure (1 / 2) 1` is `arcsineMeasure`. -/
theorem scaledSymBetaMeasure_one_half_one :
    scaledSymBetaMeasure (1 / 2) 1 = TauCeti.Probability.arcsineMeasure := by
  rw [scaledSymBetaMeasure_one_right, TauCeti.Probability.arcsineMeasure_eq_betaMeasure]

/-- At `α = 1` and `0 < δ`, `scaledSymBetaMeasure 1 δ` coincides with `coordUniformMeasure δ`. -/
theorem scaledSymBetaMeasure_one_left {δ : ℝ} (hδ : 0 < δ) :
    scaledSymBetaMeasure 1 δ = coordUniformMeasure δ := by
  rw [scaledSymBetaMeasure_eq_withDensity 1 hδ]
  have hind : (fun t : ℝ ↦ ENNReal.ofReal (scaledSymBetaDensity 1 δ t)) =
      (Ioo (1 / 2 - δ / 2) (1 / 2 + δ / 2)).indicator (fun _ ↦ ENNReal.ofReal δ⁻¹) := by
    ext t
    have hIoo : Ioo ((1 - δ) / 2) ((1 + δ) / 2) = Ioo (1 / 2 - δ / 2) (1 / 2 + δ / 2) := by
      congr 1 <;> ring
    by_cases ht : t ∈ Ioo (1 / 2 - δ / 2) (1 / 2 + δ / 2)
    · rw [indicator_of_mem ht, scaledSymBetaDensity_one_of_mem_Ioo hδ (hIoo.symm ▸ ht)]
    · rw [indicator_of_notMem ht, scaledSymBetaDensity_def,
        ite_eq_right_iff.mpr fun h : _ ∧ _ ↦ (ht (hIoo ▸ h)).elim, ENNReal.ofReal_zero]
  rw [hind, withDensity_indicator measurableSet_Ioo, withDensity_const,
    Measure.restrict_congr_set Ioo_ae_eq_Icc]
  ext s hs
  rw [smul_apply, Measure.restrict_apply hs, smul_eq_mul,
    show coordUniformMeasure δ = volume[|Icc (1 / 2 - δ / 2) (1 / 2 + δ / 2)] from
      ProbabilityTheory.uniformMeasure_eq_cond_Icc _ _,
    ProbabilityTheory.cond_apply measurableSet_Icc volume s, Real.volume_Icc,
    show 1 / 2 + δ / 2 - (1 / 2 - δ / 2) = δ by ring,
    ENNReal.ofReal_inv_of_pos hδ, Set.inter_comm]

/-- For `0 < α`, the mean of `scaledSymBetaMeasure α δ` is `1 / 2` for every `δ`. -/
theorem integral_id_scaledSymBetaMeasure {α : ℝ} (hα : 0 < α) (δ : ℝ) :
    ∫ t, t ∂scaledSymBetaMeasure α δ = 1 / 2 := by
  rw [ProbabilityTheory.integral_id_fourParamBetaMeasure hα hα ((1 - δ) / 2) ((1 + δ) / 2)]
  field_simp [hα.ne']; ring

/-- For `0 < α`, the variance of `scaledSymBetaMeasure α δ` equals `δ ^ 2 / (4 * (2 * α + 1))`. -/
theorem variance_id_scaledSymBetaMeasure {α : ℝ} (hα : 0 < α) (δ : ℝ) :
    variance id (scaledSymBetaMeasure α δ) = δ ^ 2 / (4 * (2 * α + 1)) := by
  rw [ProbabilityTheory.variance_id_fourParamBetaMeasure hα hα ((1 - δ) / 2) ((1 + δ) / 2)]
  field_simp [hα.ne', show 2 * α + 1 ≠ 0 by linarith]; ring

/-! ### 2. `d`-dimensional product Beta laws and high-dimensional coverage dichotomy -/

/-- `d`-dimensional product probability measure on `C_δ ⊆ ℝ^d` with i.i.d. coordinates drawn from
`scaledSymBetaMeasure α δ`. -/
noncomputable def symBetaCubeMeasure (d : ℕ) (α δ : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ scaledSymBetaMeasure α δ).map (@WithLp.toLp 2 (Fin d → ℝ))

theorem symBetaCubeMeasure_def (d : ℕ) (α δ : ℝ) :
    symBetaCubeMeasure d α δ =
      (Measure.pi fun _ : Fin d ↦ scaledSymBetaMeasure α δ).map (@WithLp.toLp 2 (Fin d → ℝ)) := by
  rfl

/-- `d`-dimensional symmetric Beta prior measure on `[0, 1]^d` (`δ = 1`). -/
noncomputable def symBetaPriorMeasure (d : ℕ) (α : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  symBetaCubeMeasure d α 1

theorem symBetaPriorMeasure_def (d : ℕ) (α : ℝ) :
    symBetaPriorMeasure d α = symBetaCubeMeasure d α 1 := by rfl

/-- For `0 < α`, `symBetaCubeMeasure d α δ` is a probability measure on `ℝ^d`. -/
theorem isProbabilityMeasure_symBetaCubeMeasure (d : ℕ) {α : ℝ} (hα : 0 < α) (δ : ℝ) :
    IsProbabilityMeasure (symBetaCubeMeasure d α δ) := by
  have := ProbabilityTheory.isProbabilityMeasure_fourParamBetaMeasure hα hα
    ((1 - δ) / 2) ((1 + δ) / 2)
  exact ⟨by rw [symBetaCubeMeasure_def,
    Measure.map_apply (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- For `0 < α`, `symBetaPriorMeasure d α` is a probability measure on `ℝ^d`. -/
theorem isProbabilityMeasure_symBetaPriorMeasure (d : ℕ) {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (symBetaPriorMeasure d α) :=
  isProbabilityMeasure_symBetaCubeMeasure d hα 1

/-- At `α = 1` and `0 < δ`, `symBetaCubeMeasure d 1 δ` recovers `deltaCubeMeasure d δ`. -/
theorem symBetaCubeMeasure_one_left (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    symBetaCubeMeasure d 1 δ = deltaCubeMeasure d δ := by
  rw [symBetaCubeMeasure_def]; simp_rw [scaledSymBetaMeasure_one_left hδ]
  rw [← (measurePreserving_ofLp_deltaCubeMeasure d hδ).map_eq,
    Measure.map_map (PiLp.continuous_toLp 2 _).measurable (PiLp.continuous_ofLp 2 _).measurable]
  simp [Function.comp_def]

/-- At `α = 1`, `symBetaPriorMeasure d 1` recovers `EuclideanSpace.unitCubeMeasure d`. -/
theorem symBetaPriorMeasure_one (d : ℕ) :
    symBetaPriorMeasure d 1 = EuclideanSpace.unitCubeMeasure d := by
  rw [symBetaPriorMeasure_def, symBetaCubeMeasure_one_left d zero_lt_one, deltaCubeMeasure_one]

/-- At `α = 1 / 2`, `symBetaPriorMeasure d (1 / 2)` is the `d`-fold product of `arcsineMeasure`. -/
theorem symBetaPriorMeasure_one_half (d : ℕ) :
    symBetaPriorMeasure d (1 / 2) =
      (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.arcsineMeasure).map
        (@WithLp.toLp 2 (Fin d → ℝ)) := by
  rw [symBetaPriorMeasure_def, symBetaCubeMeasure_def]; simp_rw [scaledSymBetaMeasure_one_half_one]

private lemma ae_mem_Icc_prod_scaledSymBetaMeasure {α δ : ℝ} (hα : 0 < α) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) :
    ∀ᵐ p ∂(scaledSymBetaMeasure α 1).prod (scaledSymBetaMeasure α δ),
      p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 := by
  have := ProbabilityTheory.isProbabilityMeasure_fourParamBetaMeasure hα hα
    ((1 - 1) / 2) ((1 + 1) / 2)
  have := ProbabilityTheory.isProbabilityMeasure_fourParamBetaMeasure hα hα
    ((1 - δ) / 2) ((1 + δ) / 2)
  have h1 : ∀ᵐ t ∂scaledSymBetaMeasure α 1, t ∈ Icc (0 : ℝ) 1 :=
    (ProbabilityTheory.ae_mem_Icc_fourParamBetaMeasure
      (by norm_num : (1 - (1 : ℝ)) / 2 ≤ (1 + 1) / 2)).mono fun _ ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hδ : ∀ᵐ t ∂scaledSymBetaMeasure α δ, t ∈ Icc (0 : ℝ) 1 :=
    (ProbabilityTheory.ae_mem_Icc_fourParamBetaMeasure
      (by linarith : (1 - δ) / 2 ≤ (1 + δ) / 2)).mono fun _ ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact (Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae hδ)

private lemma integral_sq_sub_prod_scaledSymBetaMeasure {α δ : ℝ} (hα : 0 < α) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) :
    ∫ p, (p.1 - p.2) ^ 2 ∂(scaledSymBetaMeasure α 1).prod (scaledSymBetaMeasure α δ) =
      (1 + δ ^ 2) / (4 * (2 * α + 1)) := by
  let μ₁ := scaledSymBetaMeasure α 1
  let μ₂ := scaledSymBetaMeasure α δ
  have := ProbabilityTheory.isProbabilityMeasure_fourParamBetaMeasure hα hα
    ((1 - 1) / 2) ((1 + 1) / 2)
  have := ProbabilityTheory.isProbabilityMeasure_fourParamBetaMeasure hα hα
    ((1 - δ) / 2) ((1 + δ) / 2)
  have hmean : ∫ t, (t - 1 / 2) ∂μ₁ = 0 := by
    have hint : Integrable (fun t : ℝ ↦ t) μ₁ :=
      Integrable.of_mem_Icc ((1 - (1 : ℝ)) / 2) ((1 + 1) / 2) aemeasurable_id
        (ProbabilityTheory.ae_mem_Icc_fourParamBetaMeasure (by norm_num))
    rw [integral_sub hint (integrable_const (1 / 2)), integral_id_scaledSymBetaMeasure hα 1,
      integral_const, smul_eq_mul, probReal_univ, one_mul, sub_self]
  have hvar (δ' : ℝ) :
      ∫ t, (t - 1 / 2) ^ 2 ∂scaledSymBetaMeasure α δ' = δ' ^ 2 / (4 * (2 * α + 1)) := by
    have := ProbabilityTheory.isProbabilityMeasure_fourParamBetaMeasure hα hα
      ((1 - δ') / 2) ((1 + δ') / 2)
    have hv := variance_eq_integral (μ := scaledSymBetaMeasure α δ') aemeasurable_id
    simp only [id_eq] at hv
    rw [variance_id_scaledSymBetaMeasure hα δ', integral_id_scaledSymBetaMeasure hα δ'] at hv
    exact hv.symm
  have hae := ae_mem_Icc_prod_scaledSymBetaMeasure hα hδ0 hδ1
  have hb1 : Integrable (fun p : ℝ × ℝ ↦ (p.1 - 1 / 2) ^ 2) (μ₁.prod μ₂) :=
    Integrable.of_mem_Icc 0 1 (by fun_prop)
      (hae.mono fun _ hp ↦ ⟨sq_nonneg _, by nlinarith [hp.1.1, hp.1.2]⟩)
  have hb2 : Integrable (fun p : ℝ × ℝ ↦ (p.2 - 1 / 2) ^ 2) (μ₁.prod μ₂) :=
    Integrable.of_mem_Icc 0 1 (by fun_prop)
      (hae.mono fun _ hp ↦ ⟨sq_nonneg _, by nlinarith [hp.2.1, hp.2.2]⟩)
  have hb12 : Integrable (fun p : ℝ × ℝ ↦ (p.1 - 1 / 2) ^ 2 + (p.2 - 1 / 2) ^ 2) (μ₁.prod μ₂) :=
    hb1.add hb2
  have hbc : Integrable (fun p : ℝ × ℝ ↦ 2 * ((p.1 - 1 / 2) * (p.2 - 1 / 2))) (μ₁.prod μ₂) :=
    Integrable.of_mem_Icc (-1) 1 (by fun_prop) (hae.mono fun _ hp ↦
      ⟨by nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2],
        by nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]⟩)
  have hdecomp : ∫ p, (p.1 - p.2) ^ 2 ∂μ₁.prod μ₂ =
      (∫ p, (p.1 - 1 / 2) ^ 2 ∂μ₁.prod μ₂) + (∫ p, (p.2 - 1 / 2) ^ 2 ∂μ₁.prod μ₂) -
        2 * ∫ p, (p.1 - 1 / 2) * (p.2 - 1 / 2) ∂μ₁.prod μ₂ := by
    rw [← integral_const_mul, ← integral_add hb1 hb2, ← integral_sub hb12 hbc]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by dsimp only; ring)
  have hi1 : ∫ p, (p.1 - 1 / 2) ^ 2 ∂μ₁.prod μ₂ = 1 ^ 2 / (4 * (2 * α + 1)) := by
    have hmul := integral_prod_mul (μ := μ₁) (ν := μ₂)
      (fun u : ℝ ↦ (u - 1 / 2) ^ 2) (fun _ : ℝ ↦ (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, one_smul] at hmul; exact hmul.trans (hvar 1)
  have hi2 : ∫ p, (p.2 - 1 / 2) ^ 2 ∂μ₁.prod μ₂ = δ ^ 2 / (4 * (2 * α + 1)) := by
    have hmul := integral_prod_mul (μ := μ₁) (ν := μ₂)
      (fun _ : ℝ ↦ (1 : ℝ)) (fun v : ℝ ↦ (v - 1 / 2) ^ 2)
    simp only [one_mul, integral_const, probReal_univ, one_smul] at hmul; exact hmul.trans (hvar δ)
  have hic : ∫ p, (p.1 - 1 / 2) * (p.2 - 1 / 2) ∂μ₁.prod μ₂ = 0 := by
    rw [integral_prod_mul (μ := μ₁) (ν := μ₂) (fun u : ℝ ↦ u - 1 / 2) (fun v : ℝ ↦ v - 1 / 2),
      hmean, zero_mul]
  change ∫ p, (p.1 - p.2) ^ 2 ∂μ₁.prod μ₂ = _; rw [hdecomp, hi1, hi2, hic]; ring
private lemma dist_prob_symBeta_eq_pi_prob (d : ℕ) {α δ r : ℝ} (hα : 0 < α) (hr : 0 ≤ r) :
    ((symBetaPriorMeasure d α).prod (symBetaCubeMeasure d α δ)).real {p | dist p.1 p.2 ≤ r} =
      (Measure.pi fun _ : Fin d ↦ (scaledSymBetaMeasure α 1).prod (scaledSymBetaMeasure α δ)).real
        {ω | ∑ j : Fin d, ((ω j).1 - (ω j).2) ^ 2 ≤ r ^ 2} := by
  have := ProbabilityTheory.isProbabilityMeasure_fourParamBetaMeasure hα hα
    ((1 - 1) / 2) ((1 + 1) / 2)
  have := ProbabilityTheory.isProbabilityMeasure_fourParamBetaMeasure hα hα
    ((1 - δ) / 2) ((1 + δ) / 2)
  have hm_to : Measurable (@WithLp.toLp 2 (Fin d → ℝ)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  have hmp : MeasurePreserving
      (fun ω : Fin d → ℝ × ℝ ↦ (WithLp.toLp 2 fun i ↦ (ω i).1, WithLp.toLp 2 fun i ↦ (ω i).2))
      (Measure.pi fun _ : Fin d ↦ (scaledSymBetaMeasure α 1).prod (scaledSymBetaMeasure α δ))
      ((symBetaPriorMeasure d α).prod (symBetaCubeMeasure d α δ)) :=
    (MeasurePreserving.prod ⟨hm_to, rfl⟩ ⟨hm_to, rfl⟩).comp
      (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)
        (fun _ ↦ scaledSymBetaMeasure α 1) (fun _ ↦ scaledSymBetaMeasure α δ))
  let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := {p | dist p.1 p.2 ≤ r}
  have hms : MeasurableSet S :=
    (isClosed_le (continuous_fst.dist continuous_snd) continuous_const).measurableSet
  change ((symBetaPriorMeasure d α).prod (symBetaCubeMeasure d α δ)).real S = _
  rw [Measure.real, ← hmp.measure_preimage hms.nullMeasurableSet, ← Measure.real]
  congr 1; ext ω; simp only [S, mem_preimage, mem_ofPred_eq]
  rw [← sq_le_sq₀ dist_nonneg hr, dist_eq_norm, norm_sub_sq_eq_sum]
private lemma pair_avg_sq_deviation_le {α δ ε : ℝ} (hα : 0 < α) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hε : 0 < ε) {d : ℕ} (hd : 1 ≤ d) :
    (Measure.pi fun _ : Fin d ↦ (scaledSymBetaMeasure α 1).prod (scaledSymBetaMeasure α δ)).real
      {ω | ε ≤ |(∑ j : Fin d, ((ω j).1 - (ω j).2) ^ 2) / (d : ℝ) -
        (1 + δ ^ 2) / (4 * (2 * α + 1))|} ≤ 1 / 4 / ((d : ℝ) * ε ^ 2) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have := ProbabilityTheory.isProbabilityMeasure_fourParamBetaMeasure hα hα
    ((1 - 1) / 2) ((1 + 1) / 2)
  have := ProbabilityTheory.isProbabilityMeasure_fourParamBetaMeasure hα hα
    ((1 - δ) / 2) ((1 + δ) / 2)
  have hψ_01 : ∀ᵐ p ∂(scaledSymBetaMeasure α 1).prod (scaledSymBetaMeasure α δ),
      (p.1 - p.2) ^ 2 ∈ Icc (0 : ℝ) 1 :=
    (ae_mem_Icc_prod_scaledSymBetaMeasure hα hδ0 hδ1).mono fun _ hp ↦
      ⟨sq_nonneg _, by nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]⟩
  have hdev := TauCeti.measureReal_pi_deviation_le (ι := Fin d)
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2).aemeasurable hψ_01 hε
  rwa [Fintype.card_fin, integral_sq_sub_prod_scaledSymBetaMeasure hα hδ0 hδ1] at hdev
private lemma expectedCoverage_ge_joint_dist_prob {d : ℕ}
    (P_target P_sample : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P_target] [IsProbabilityMeasure P_sample] (n : ℕ) [NeZero n] (r : ℝ) :
    (P_target.prod P_sample).real {p | dist p.1 p.2 ≤ r} ≤
      expectedCoverage P_target P_sample n r := by
  have hm_ball :
      Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ P_sample.real (closedBall u r)) := by
    have hs : MeasurableSet
        {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | dist p.1 p.2 ≤ r} :=
      (isClosed_le (continuous_fst.dist continuous_snd) continuous_const).measurableSet
    have hpre : ∀ u : EuclideanSpace ℝ (Fin d),
        closedBall u r = Prod.mk u ⁻¹' {p | dist p.1 p.2 ≤ r} := fun u ↦ by ext x; simp [dist_comm]
    simp_rw [Measure.real, hpre]
    exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hs)
  rw [joint_dist_prob_eq_integral, expectedCoverage_eq_integral_cond]
  refine integral_mono (Integrable.of_mem_Icc 0 1 hm_ball.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩))
    (Integrable.of_mem_Icc 0 1
      (measurable_const.sub ((measurable_const.sub hm_ball).pow_const n)).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦
        ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr measureReal_le_one)
          (sub_le_self 1 measureReal_nonneg)),
        sub_le_self 1 (pow_nonneg (sub_nonneg.mpr measureReal_le_one) n)⟩)) fun u ↦ ?_
  have hp0 : 0 ≤ 1 - P_sample.real (closedBall u r) := sub_nonneg.mpr measureReal_le_one
  have hp1 : 1 - P_sample.real (closedBall u r) ≤ 1 := sub_le_self 1 measureReal_nonneg
  linarith [pow_le_of_le_one hp0 hp1 (NeZero.ne n)]
private lemma tendsto_joint_dist_prob_one_symBeta {α δ c : ℝ} (hα : 0 < α) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hc0 : 0 < c) (hmean_lt : (1 + δ ^ 2) / (4 * (2 * α + 1)) < c ^ 2) :
    Tendsto (fun d : ℕ ↦
      ((symBetaPriorMeasure d α).prod (symBetaCubeMeasure d α δ)).real
        {p | dist p.1 p.2 ≤ c * √(d : ℝ)}) atTop (nhds 1) := by
  let μψ : ℝ := (1 + δ ^ 2) / (4 * (2 * α + 1))
  let ε : ℝ := c ^ 2 - μψ
  have hε : 0 < ε := sub_pos.mpr hmean_lt
  have htail : Tendsto (fun d : ℕ ↦ 1 - 1 / 4 / ((d : ℝ) * ε ^ 2)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (Tendsto.atTop_mul_const (by positivity : 0 < ε ^ 2) tendsto_natCast_atTop_atTop))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htail tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have := ProbabilityTheory.isProbabilityMeasure_fourParamBetaMeasure hα hα
      ((1 - 1) / 2) ((1 + 1) / 2)
    have := ProbabilityTheory.isProbabilityMeasure_fourParamBetaMeasure hα hα
      ((1 - δ) / 2) ((1 + δ) / 2)
    rw [dist_prob_symBeta_eq_pi_prob d hα (by positivity)]
    let T : Set (Fin d → ℝ × ℝ) :=
      {ω | ∑ j : Fin d, ((ω j).1 - (ω j).2) ^ 2 ≤ (c * √(d : ℝ)) ^ 2}
    have hmsT : MeasurableSet T := (isClosed_le (by fun_prop) continuous_const).measurableSet
    change 1 - 1 / 4 / ((d : ℝ) * ε ^ 2) ≤ (Measure.pi _).real T
    rw [← compl_compl T, probReal_compl_eq_one_sub hmsT.compl]
    refine sub_le_sub_left ((measureReal_mono ?_ (measure_ne_top _ _)).trans
      (pair_avg_sq_deviation_le hα hδ0 hδ1 hε hd)) 1
    intro ω hω; simp only [T, mem_compl_iff, mem_ofPred_eq, not_le, mul_pow,
      Real.sq_sqrt hd_pos.le] at hω ⊢
    have hdiv : c ^ 2 < (∑ j : Fin d, ((ω j).1 - (ω j).2) ^ 2) / (d : ℝ) :=
      (lt_div_iff₀ hd_pos).mpr hω
    exact (by dsimp [ε, μψ]; linarith : ε ≤ _ - μψ).trans (le_abs_self _)
  · filter_upwards with d
    have := isProbabilityMeasure_symBetaPriorMeasure d hα
    have := isProbabilityMeasure_symBetaCubeMeasure d hα δ
    exact measureReal_le_one
private lemma tendsto_joint_dist_prob_zero_symBeta {α c : ℝ} (hα : 0 < α) (hc0 : 0 ≤ c)
    (hmean_gt : c ^ 2 < 1 / (2 * (2 * α + 1))) :
    Tendsto (fun d : ℕ ↦
      ((symBetaPriorMeasure d α).prod (symBetaPriorMeasure d α)).real
        {p | dist p.1 p.2 ≤ c * √(d : ℝ)}) atTop (nhds 0) := by
  let μψ : ℝ := (1 + 1 ^ 2) / (4 * (2 * α + 1))
  let ε : ℝ := μψ - c ^ 2
  have hμ_eq : μψ = 1 / (2 * (2 * α + 1)) := by
    dsimp [μψ]; field_simp [show 2 * α + 1 ≠ 0 by linarith]; ring
  have hε : 0 < ε := by dsimp [ε]; linarith
  have htail : Tendsto (fun d : ℕ ↦ 1 / 4 / ((d : ℝ) * ε ^ 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.atTop_mul_const (by positivity : 0 < ε ^ 2) tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail ?_ ?_
  · filter_upwards with d; exact measureReal_nonneg
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have := ProbabilityTheory.isProbabilityMeasure_fourParamBetaMeasure hα hα
      ((1 - 1) / 2) ((1 + 1) / 2)
    nth_rw 2 [symBetaPriorMeasure_def]
    rw [dist_prob_symBeta_eq_pi_prob d hα (by positivity)]
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (pair_avg_sq_deviation_le hα zero_le_one le_rfl hε hd)
    intro ω hω; simp only [mem_ofPred_eq, mul_pow, Real.sq_sqrt hd_pos.le] at hω ⊢
    have hdiv : (∑ j : Fin d, ((ω j).1 - (ω j).2) ^ 2) / (d : ℝ) ≤ c ^ 2 :=
      (div_le_iff₀ hd_pos).mpr hω
    exact (by dsimp [ε, μψ]; linarith : ε ≤ -(_ - μψ)).trans (neg_le_abs _)

/-- High-dimensional non-uniform coverage dichotomy (`δ`-effect) under a symmetric Beta prior: for
`0 < α`, `0 < δ < 1`, and `n ≥ 1`, at every radius `c * √d` with
`√((1 + δ ^ 2) / (4 * (2 * α + 1))) < c < √(1 / (2 * (2 * α + 1)))`, expected coverage under
`δ`-cube Beta sampling tends to `1` while full-cube prior sampling tends to `0` as `d → ∞`. -/
theorem tendsto_expectedCoverage_symBeta_dichotomy {α δ : ℝ} (hα : 0 < α) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (n : ℕ) [NeZero n] :
    (1 + δ ^ 2) / (4 * (2 * α + 1)) < 1 / (2 * (2 * α + 1)) ∧
    ∀ c ∈ Ioo (√((1 + δ ^ 2) / (4 * (2 * α + 1)))) (√(1 / (2 * (2 * α + 1)))),
      Tendsto (fun d ↦ expectedCoverage (symBetaPriorMeasure d α)
        (symBetaCubeMeasure d α δ) n (c * √(d : ℝ))) atTop (nhds 1) ∧
      Tendsto (fun d ↦ expectedCoverage (symBetaPriorMeasure d α)
        (symBetaPriorMeasure d α) n (c * √(d : ℝ))) atTop (nhds 0) := by
  have hden : 0 < 2 * α + 1 := by linarith
  have hgap : (1 + δ ^ 2) / (4 * (2 * α + 1)) < 1 / (2 * (2 * α + 1)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [show δ ^ 2 < 1 by nlinarith]
  refine ⟨hgap, fun c hc ↦ ⟨?_, ?_⟩⟩
  · have hc_pos : 0 < c := (Real.sqrt_nonneg _).trans_lt hc.1
    have hcsq_gt : (1 + δ ^ 2) / (4 * (2 * α + 1)) < c ^ 2 := by
      have := (sq_lt_sq₀ (Real.sqrt_nonneg _) hc_pos.le).mpr hc.1
      rwa [Real.sq_sqrt (by positivity)] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_joint_dist_prob_one_symBeta hα hδ0.le hδ1.le hc_pos hcsq_gt)
      tendsto_const_nhds ?_ ?_
    · filter_upwards with d
      have := isProbabilityMeasure_symBetaPriorMeasure d hα
      have := isProbabilityMeasure_symBetaCubeMeasure d hα δ
      exact expectedCoverage_ge_joint_dist_prob _ _ n _
    · filter_upwards with d
      have := isProbabilityMeasure_symBetaPriorMeasure d hα
      have := isProbabilityMeasure_symBetaCubeMeasure d hα δ
      rw [expectedCoverage_def]; exact measureReal_le_one
  · have hc_pos : 0 < c := (Real.sqrt_nonneg _).trans_lt hc.1
    have hcsq_lt : c ^ 2 < 1 / (2 * (2 * α + 1)) := by
      have := (sq_lt_sq₀ hc_pos.le (Real.sqrt_nonneg _)).mpr hc.2
      rwa [Real.sq_sqrt (by positivity)] at this
    have hub : Tendsto (fun d ↦
        1 - (1 - ((symBetaPriorMeasure d α).prod (symBetaPriorMeasure d α)).real
          {p | dist p.1 p.2 ≤ c * √(d : ℝ)}) ^ n) atTop (nhds 0) := by
      have hcont : Continuous (fun p : ℝ ↦ 1 - (1 - p) ^ n) := by fun_prop
      have hval : (1 : ℝ) - (1 - 0) ^ n = 0 := by simp
      exact hval ▸ (hcont.tendsto 0).comp
        (tendsto_joint_dist_prob_zero_symBeta hα hc_pos.le hcsq_lt)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
    · filter_upwards with d; rw [expectedCoverage_def]; exact measureReal_nonneg
    · filter_upwards with d
      have := isProbabilityMeasure_symBetaPriorMeasure d hα
      exact expectedCoverage_le_average_jensen _ _ n _

/-- High-dimensional coverage dichotomy (`δ`-effect) under the product arcsine prior (`α = 1 / 2`),
where `(1 + δ ^ 2) / 8 < 1 / 4`. -/
theorem tendsto_expectedCoverage_arcsine_dichotomy {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (n : ℕ) [NeZero n] :
    (1 + δ ^ 2) / 8 < 1 / 4 ∧
    ∀ c ∈ Ioo (√((1 + δ ^ 2) / 8)) (√(1 / 4)),
      Tendsto (fun d ↦ expectedCoverage (symBetaPriorMeasure d (1 / 2))
        (symBetaCubeMeasure d (1 / 2) δ) n (c * √(d : ℝ))) atTop (nhds 1) ∧
      Tendsto (fun d ↦ expectedCoverage (symBetaPriorMeasure d (1 / 2))
        (symBetaPriorMeasure d (1 / 2)) n (c * √(d : ℝ))) atTop (nhds 0) := by
  have h := tendsto_expectedCoverage_symBeta_dichotomy (by norm_num : (0 : ℝ) < 1 / 2) hδ0 hδ1 n
  rwa [show (4 : ℝ) * (2 * (1 / 2) + 1) = 8 by norm_num,
    show (2 : ℝ) * (2 * (1 / 2) + 1) = 4 by norm_num] at h

/-! ### 3. Quarter-cube vertex geometry and Hamming bijection -/

/-- Coordinatewise Boolean encoding `i ↦ decide (x i = 3 / 4)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def vertexToBool (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Fin d → Bool :=
  fun i ↦ decide (x i = 3 / 4)
theorem vertexToBool_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    vertexToBool d x = fun i ↦ decide (x i = 3 / 4) := by rfl
@[simp] theorem vertexToBool_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    vertexToBool d x i = decide (x i = 3 / 4) := by rfl

/-- Coordinatewise embedding sending `b : Fin d → Bool` to `{1/4, 3/4}^d`. -/
noncomputable def boolToVertex (d : ℕ) (b : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ if b i then (3 / 4 : ℝ) else 1 / 4)
theorem boolToVertex_def (d : ℕ) (b : Fin d → Bool) :
    boolToVertex d b = WithLp.toLp 2 (fun i ↦ if b i then (3 / 4 : ℝ) else 1 / 4) := by rfl
@[simp] theorem boolToVertex_apply (d : ℕ) (b : Fin d → Bool) (i : Fin d) :
    boolToVertex d b i = if b i then (3 / 4 : ℝ) else 1 / 4 := by rfl

/-- Every vector produced by `boolToVertex d` belongs to `quarterCubeVertices d`. -/
theorem boolToVertex_mem_quarterCubeVertices (d : ℕ) (b : Fin d → Bool) :
    boolToVertex d b ∈ quarterCubeVertices d := by
  rw [mem_quarterCubeVertices]; intro i; rw [boolToVertex_apply]; cases b i <;> simp

@[simp] theorem vertexToBool_boolToVertex (d : ℕ) (b : Fin d → Bool) :
    vertexToBool d (boolToVertex d b) = b := by
  ext i; rw [vertexToBool_apply, boolToVertex_apply]; cases b i <;> norm_num

theorem boolToVertex_vertexToBool {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ quarterCubeVertices d) : boolToVertex d (vertexToBool d x) = x := by
  ext i; rw [boolToVertex_apply, vertexToBool_apply]
  rcases mem_quarterCubeVertices.mp hx i with h | h <;> rw [h] <;> norm_num

/-- Canonical bijection between `quarterCubeVertices d = {1/4, 3/4}^d` and `Fin d → Bool`. -/
noncomputable def quarterCubeEquivBool (d : ℕ) : quarterCubeVertices d ≃ (Fin d → Bool) where
  toFun x := vertexToBool d x.1
  invFun b := ⟨boolToVertex d b, boolToVertex_mem_quarterCubeVertices d b⟩
  left_inv x := Subtype.ext (boolToVertex_vertexToBool x.2)
  right_inv b := vertexToBool_boolToVertex d b
@[simp] theorem quarterCubeEquivBool_apply (d : ℕ) (x : quarterCubeVertices d) :
    quarterCubeEquivBool d x = vertexToBool d x.1 := by rfl
@[simp] theorem quarterCubeEquivBool_symm_apply_coe (d : ℕ) (b : Fin d → Bool) :
    ((quarterCubeEquivBool d).symm b : EuclideanSpace ℝ (Fin d)) = boolToVertex d b := by rfl

/-- Cardinality of `quarterCubeVertices d` equals `2 ^ d`. -/
theorem natCard_quarterCubeVertices (d : ℕ) : Nat.card (quarterCubeVertices d) = 2 ^ d := by
  rw [Nat.card_congr (quarterCubeEquivBool d), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- Coordinate Hamming distance `|{i : Fin d | x i ≠ y i}|` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def vertexHammingDist {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin d ↦ x i ≠ y i).card
theorem vertexHammingDist_def {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    vertexHammingDist x y =
      by classical exact (Finset.univ.filter fun i : Fin d ↦ x i ≠ y i).card := by rfl
theorem vertexHammingDist_symm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    vertexHammingDist x y = vertexHammingDist y x := by
  classical simp only [vertexHammingDist_def]; congr 1; ext i; simp [ne_comm]
@[simp] theorem vertexHammingDist_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    vertexHammingDist x x = 0 := by classical simp [vertexHammingDist_def]
theorem vertexHammingDist_le {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    vertexHammingDist x y ≤ d := by
  classical rw [vertexHammingDist_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin d)

/-- On `quarterCubeVertices d`, `vertexHammingDist` agrees with `hammingDist` via `vertexToBool`. -/
theorem vertexHammingDist_eq_hammingDist_vertexToBool {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ quarterCubeVertices d) (hy : y ∈ quarterCubeVertices d) :
    vertexHammingDist x y = hammingDist (vertexToBool d x) (vertexToBool d y) := by
  classical
  rw [vertexHammingDist_def, hammingDist]; congr 1; refine Finset.filter_congr fun i _ ↦ ?_
  rw [vertexToBool_apply, vertexToBool_apply]
  rcases mem_quarterCubeVertices.mp hx i with hx' | hx' <;>
    rcases mem_quarterCubeVertices.mp hy i with hy' | hy' <;> rw [hx', hy'] <;> norm_num

/-- Squared Euclidean distance on `{1/4, 3/4}^d` equals one fourth of `vertexHammingDist`. -/
theorem dist_sq_quarterCubeVertices {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ quarterCubeVertices d) (hy : y ∈ quarterCubeVertices d) :
    dist x y ^ 2 = (vertexHammingDist x y : ℝ) / 4 := by
  classical
  rw [dist_eq_norm, norm_sub_sq_eq_sum, vertexHammingDist_def]
  have hcoord : ∀ i : Fin d, (x i - y i) ^ 2 = if x i ≠ y i then (1 / 4 : ℝ) else 0 := fun i ↦ by
    rcases mem_quarterCubeVertices.mp hx i with hx' | hx' <;>
      rcases mem_quarterCubeVertices.mp hy i with hy' | hy' <;> rw [hx', hy'] <;> norm_num
  simp_rw [hcoord, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Euclidean distance between vertices of `{1/4, 3/4}^d` equals `√(vertexHammingDist x y) / 2`. -/
theorem dist_quarterCubeVertices {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ quarterCubeVertices d) (hy : y ∈ quarterCubeVertices d) :
    dist x y = √(vertexHammingDist x y : ℝ) / 2 := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_quarterCubeVertices hx hy,
    Real.sqrt_div (Nat.cast_nonneg _), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by positivity)]

/-- Every vertex of `{1/4, 3/4}^d` lies at distance `√d / 4` from `constVec d (1 / 2)`. -/
theorem dist_quarterCubeVertex_center {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ quarterCubeVertices d) : dist x (constVec d (1 / 2)) = √(d : ℝ) / 4 := by
  have hsq : dist x (constVec d (1 / 2)) ^ 2 = (d : ℝ) / 16 := by
    rw [dist_eq_norm, norm_sub_constVec_sq]
    have hterm : ∀ i : Fin d, (x i - 1 / 2) ^ 2 = (1 / 16 : ℝ) := fun i ↦ by
      rcases mem_quarterCubeVertices.mp hx i with hx' | hx' <;> rw [hx'] <;> norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_div (Nat.cast_nonneg _),
    show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]

/-! ### 4. Nested quarter-cube designs and binary Plotkin upper bounds -/

/-- Nested quarter-cube exploration design: `n_max ≥ 1`, `pts 0 = constVec d (1 / 2)`, and the
remaining `n_max - 1` points are distinct vertices of `{1/4, 3/4}^d` at Hamming distance `≥ k`. -/
def IsNestedQuarterCubeDesign (d n_max k : ℕ)
    (pts : Fin n_max → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ h0 : 0 < n_max, pts ⟨0, h0⟩ = constVec d (1 / 2) ∧
    (∀ j : Fin n_max, 0 < j.1 → pts j ∈ quarterCubeVertices d) ∧
    (∀ i j : Fin n_max, 0 < i.1 → 0 < j.1 → i ≠ j →
      pts i ≠ pts j ∧ k ≤ vertexHammingDist (pts i) (pts j))
theorem isNestedQuarterCubeDesign_def (d n_max k : ℕ)
    (pts : Fin n_max → EuclideanSpace ℝ (Fin d)) :
    IsNestedQuarterCubeDesign d n_max k pts =
      (∃ h0 : 0 < n_max, pts ⟨0, h0⟩ = constVec d (1 / 2) ∧
        (∀ j : Fin n_max, 0 < j.1 → pts j ∈ quarterCubeVertices d) ∧
        (∀ i j : Fin n_max, 0 < i.1 → 0 < j.1 → i ≠ j →
          pts i ≠ pts j ∧ k ≤ vertexHammingDist (pts i) (pts j))) := by rfl
@[simp] theorem isNestedQuarterCubeDesign_iff {d n_max k : ℕ}
    {pts : Fin n_max → EuclideanSpace ℝ (Fin d)} :
    IsNestedQuarterCubeDesign d n_max k pts ↔
      ∃ h0 : 0 < n_max, pts ⟨0, h0⟩ = constVec d (1 / 2) ∧
        (∀ j : Fin n_max, 0 < j.1 → pts j ∈ quarterCubeVertices d) ∧
        (∀ i j : Fin n_max, 0 < i.1 → 0 < j.1 → i ≠ j →
          pts i ≠ pts j ∧ k ≤ vertexHammingDist (pts i) (pts j)) := by rfl

/-- Any prefix of length `1 ≤ m ≤ n_max` of a nested quarter-cube design is again a nested
quarter-cube design with minimum vertex Hamming distance `k`. -/
theorem IsNestedQuarterCubeDesign.prefix {d n_max k m : ℕ}
    {pts : Fin n_max → EuclideanSpace ℝ (Fin d)}
    (h : IsNestedQuarterCubeDesign d n_max k pts) (hm1 : 1 ≤ m) (hm : m ≤ n_max) :
    IsNestedQuarterCubeDesign d m k (fun j : Fin m ↦ pts (Fin.castLE hm j)) := by
  obtain ⟨h0, hcenter, hvert, hsep⟩ := h
  exact ⟨hm1, hcenter, fun j hj ↦ hvert (Fin.castLE hm j) hj, fun i j hi hj hij ↦
    hsep (Fin.castLE hm i) (Fin.castLE hm j) hi hj fun heq ↦ hij (Fin.castLE_injective hm heq)⟩

private noncomputable def designBoolCode {d n_max : ℕ}
    (pts : Fin n_max → EuclideanSpace ℝ (Fin d)) : Set (Fin d → Bool) :=
  Set.range fun j : {j : Fin n_max // 0 < j.1} ↦ vertexToBool d (pts j.1)
private lemma natCard_designBoolCode_and_le_minDist {d n_max k : ℕ}
    {pts : Fin n_max → EuclideanSpace ℝ (Fin d)} (hn : 3 ≤ n_max)
    (h : IsNestedQuarterCubeDesign d n_max k pts) :
    Nat.card (designBoolCode pts) = n_max - 1 ∧ k ≤ (designBoolCode pts).hammingMinDist := by
  obtain ⟨h0, _, hvert, hsep⟩ := h
  let f : {j : Fin n_max // 0 < j.1} → (Fin d → Bool) := fun j ↦ vertexToBool d (pts j.1)
  have hinj : Function.Injective f := fun u v huv ↦ by
    by_contra huv_ne
    have hpt_ne := (hsep u.1 v.1 u.2 v.2 fun heq ↦ huv_ne (Subtype.ext heq)).1
    exact hpt_ne (by rw [← boolToVertex_vertexToBool (hvert u.1 u.2),
      ← boolToVertex_vertexToBool (hvert v.1 v.2), show vertexToBool d (pts u.1) = _ from huv])
  have hcard : Nat.card (designBoolCode pts) = n_max - 1 := by
    have heq : (Finset.univ.filter fun j : Fin n_max ↦ 0 < j.1) = Finset.univ.erase ⟨0, h0⟩ := by
      ext j; simp [Fin.ext_iff, Nat.pos_iff_ne_zero]
    rw [designBoolCode, Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card,
      Fintype.card_subtype, heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hnontriv : (designBoolCode pts).Nontrivial := by
    let u₁ : {j : Fin n_max // 0 < j.1} := ⟨⟨1, by omega⟩, by simp⟩
    let u₂ : {j : Fin n_max // 0 < j.1} := ⟨⟨2, by omega⟩, by simp⟩
    exact ⟨f u₁, ⟨u₁, rfl⟩, f u₂, ⟨u₂, rfl⟩, fun heq ↦ by have := hinj heq; simp [u₁, u₂] at this⟩
  refine ⟨hcard, (Set.le_hammingMinDist_iff hnontriv).mpr fun _ ⟨u, hu⟩ _ ⟨v, hv⟩ hne ↦ ?_⟩
  subst hu hv; rw [← vertexHammingDist_eq_hammingDist_vertexToBool (hvert u.1 u.2) (hvert v.1 v.2)]
  exact (hsep u.1 v.1 u.2 v.2 fun heq ↦ hne (congrArg f (Subtype.ext heq))).2

/-- General binary Plotkin upper bound on nested quarter-cube designs (`n_max ≥ 3`). -/
theorem plotkin_bound_nestedQuarterCubeDesign {d n_max k : ℕ}
    {pts : Fin n_max → EuclideanSpace ℝ (Fin d)} (hn : 3 ≤ n_max)
    (h : IsNestedQuarterCubeDesign d n_max k pts) : 2 * k * (n_max - 2) ≤ d * (n_max - 1) := by
  obtain ⟨hcard, hk⟩ := natCard_designBoolCode_and_le_minDist hn h
  have hplot := TauCeti.plotkin_mul_sub_one_le (designBoolCode pts)
  rw [Fintype.card_bool, Fintype.card_fin, hcard, show n_max - 1 - 1 = n_max - 2 by omega,
    show 2 - 1 = 1 by rfl, mul_one] at hplot
  exact (Nat.mul_le_mul_right (n_max - 2) (Nat.mul_le_mul_left 2 hk)).trans hplot

/-- Even-codeword binary Plotkin sharpening (`n_max = 2 * m + 1`, `1 ≤ m`). -/
theorem plotkin_bound_nestedQuarterCubeDesign_even {d n_max m k : ℕ}
    {pts : Fin n_max → EuclideanSpace ℝ (Fin d)} (hm : 1 ≤ m) (hn : n_max = 2 * m + 1)
    (h : IsNestedQuarterCubeDesign d n_max k pts) : k * (2 * m - 1) ≤ d * m := by
  obtain ⟨hcard, hk⟩ := natCard_designBoolCode_and_le_minDist (by omega) h
  have hplot := TauCeti.plotkin_binary_even Fintype.card_bool
    (by omega : Nat.card (designBoolCode pts) = 2 * m) hm
  rw [Fintype.card_fin] at hplot; exact (Nat.mul_le_mul_right (2 * m - 1) hk).trans hplot

/-- Odd-codeword binary Plotkin sharpening (`n_max = 2 * m + 2`, `1 ≤ m`). -/
theorem plotkin_bound_nestedQuarterCubeDesign_odd {d n_max m k : ℕ}
    {pts : Fin n_max → EuclideanSpace ℝ (Fin d)} (hm : 1 ≤ m) (hn : n_max = 2 * m + 2)
    (h : IsNestedQuarterCubeDesign d n_max k pts) : k * (2 * m + 1) ≤ d * (m + 1) := by
  obtain ⟨hcard, hk⟩ := natCard_designBoolCode_and_le_minDist (by omega) h
  have hplot := TauCeti.plotkin_binary_odd Fintype.card_bool
    (by omega : Nat.card (designBoolCode pts) = 2 * m + 1) hm
  rw [Fintype.card_fin] at hplot; exact (Nat.mul_le_mul_right (2 * m + 1) hk).trans hplot

/-! ### 5. Disproof of the unscaled logarithmic bound at `(21, 5)` and sharp `k = 14` witness -/

/-- Unscaled logarithmic Hamming-distance threshold `⌊d - log_2 (n_max - 1)⌋₊ + 1`. -/
noncomputable def paperHammingBound (d n_max : ℕ) : ℕ :=
  ⌊(d : ℝ) - Real.logb 2 ((n_max : ℝ) - 1)⌋₊ + 1
theorem paperHammingBound_def (d n_max : ℕ) :
    paperHammingBound d n_max = ⌊(d : ℝ) - Real.logb 2 ((n_max : ℝ) - 1)⌋₊ + 1 := by rfl

private lemma logb_two_four : Real.logb 2 ((5 : ℝ) - 1) = 2 := by
  rw [show (5 : ℝ) - 1 = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]; norm_num

/-- At `(d, n_max) = (21, 5)`, `paperHammingBound 21 5 = 20`. -/
theorem paperHammingBound_twentyOne_five : paperHammingBound 21 5 = 20 := by
  rw [paperHammingBound_def, show ((5 : ℕ) : ℝ) - 1 = (5 : ℝ) - 1 by norm_num, logb_two_four,
    show ((21 : ℕ) : ℝ) - 2 = (19 : ℕ) by norm_num, Nat.floor_natCast]

/-- Integer-floor form at `(d, n_max) = (21, 5)`: `⌊21 - log_2 (5 - 1)⌋ + 1 = 20`. -/
theorem paperHammingBound_int_twentyOne_five :
    ⌊(21 : ℝ) - Real.logb 2 ((5 : ℝ) - 1)⌋ + 1 = (paperHammingBound 21 5 : ℤ) ∧
      ⌊(21 : ℝ) - Real.logb 2 ((5 : ℝ) - 1)⌋ + 1 = (20 : ℤ) := by
  have hint : ⌊(21 : ℝ) - Real.logb 2 ((5 : ℝ) - 1)⌋ + 1 = (20 : ℤ) := by
    rw [logb_two_four, show (21 : ℝ) - 2 = ((19 : ℤ) : ℝ) by norm_num, Int.floor_intCast]; norm_num
  exact ⟨by rw [hint, paperHammingBound_twentyOne_five]; norm_num, hint⟩

/-- Genuine-carrier counterexample at `(d, n_max) = (21, 5)`: `paperHammingBound 21 5 = 20`, yet no
nested quarter-cube design exists for any `k ≥ 15`. -/
theorem counterexample_paper_hamming_bound_d21_n5 :
    (20 < 21 ∧ 1 < 5 ∧ 5 < 2 ^ 21) ∧ paperHammingBound 21 5 = 20 ∧
    (∀ k ≥ 15, ¬ ∃ pts, IsNestedQuarterCubeDesign 21 5 k pts) ∧
    ¬ ∃ pts, IsNestedQuarterCubeDesign 21 5 (paperHammingBound 21 5) pts := by
  have hno : ∀ k ≥ 15, ¬ ∃ pts, IsNestedQuarterCubeDesign 21 5 k pts := fun k hk ⟨pts, hpts⟩ ↦ by
    have := plotkin_bound_nestedQuarterCubeDesign (by norm_num : 3 ≤ 5) hpts; omega
  exact ⟨⟨by omega, by omega, by norm_num⟩, paperHammingBound_twentyOne_five, hno,
    paperHammingBound_twentyOne_five.symm ▸ hno 20 (by omega)⟩

private def simplexCodeword21 : Fin 4 → Fin 21 → Bool
  | ⟨0, _⟩ => fun _ ↦ false
  | ⟨1, _⟩ => fun i ↦ decide (i.1 < 14)
  | ⟨2, _⟩ => fun i ↦ decide (i.1 < 7 ∨ 14 ≤ i.1)
  | ⟨3, _⟩ => fun i ↦ decide (7 ≤ i.1)
private lemma hammingDist_simplexCodeword21 :
    ∀ a b : Fin 4, a ≠ b → hammingDist (simplexCodeword21 a) (simplexCodeword21 b) = 14 := by
  decide

/-- Sharpness at `(d, n_max) = (21, 5)`: the `[21, 2, 14]` binary simplex code yields an explicit
5-point nested quarter-cube design attaining `k = 14`. -/
theorem exists_nestedQuarterCubeDesign_d21_n5_k14 :
    ∃ pts : Fin 5 → EuclideanSpace ℝ (Fin 21), IsNestedQuarterCubeDesign 21 5 14 pts := by
  let pts : Fin 5 → EuclideanSpace ℝ (Fin 21) :=
    Fin.cons (constVec 21 (1 / 2)) (fun a : Fin 4 ↦ boolToVertex 21 (simplexCodeword21 a))
  refine ⟨pts, ⟨by omega, rfl, ?_, ?_⟩⟩
  · exact Fin.cases (fun h ↦ by simp at h)
      (fun a _ ↦ boolToVertex_mem_quarterCubeVertices 21 (simplexCodeword21 a))
  · refine Fin.cases (fun _ h _ _ ↦ by simp at h) fun a ↦
      Fin.cases (fun _ h _ ↦ by simp at h) fun b _ _ hij ↦ ?_
    simp only [pts, Fin.cons_succ]
    have hdist : vertexHammingDist (boolToVertex 21 (simplexCodeword21 a))
        (boolToVertex 21 (simplexCodeword21 b)) = 14 := by
      rw [vertexHammingDist_eq_hammingDist_vertexToBool
        (boolToVertex_mem_quarterCubeVertices 21 _) (boolToVertex_mem_quarterCubeVertices 21 _),
        vertexToBool_boolToVertex, vertexToBool_boolToVertex]
      exact hammingDist_simplexCodeword21 a b fun heq ↦ hij (congrArg Fin.succ heq)
    exact ⟨fun heq ↦ by rw [heq, vertexHammingDist_self] at hdist; omega, by omega⟩

/-! ### 6. Greedy Gilbert–Varshamov nested extension and existence -/

private lemma card_binary_hammingBall {d k : ℕ} (hk : 1 ≤ k) (b : Fin d → Bool) :
    (TauCeti.hammingBall b (k - 1)).card = ∑ j ∈ Finset.range k, d.choose j := by
  rw [TauCeti.card_hammingBall, Fintype.card_bool, Fintype.card_fin,
    TauCeti.hammingBallVolume_def, show k - 1 + 1 = k by omega]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Greedy single-point Gilbert–Varshamov extension of a nested quarter-cube design. -/
theorem exists_extend_nestedQuarterCubeDesign {d m k : ℕ}
    {pts : Fin m → EuclideanSpace ℝ (Fin d)} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hpts : IsNestedQuarterCubeDesign d m k pts)
    (hvol : (m - 1) * (∑ j ∈ Finset.range k, d.choose j) < 2 ^ d) :
    ∃ x ∈ quarterCubeVertices d, IsNestedQuarterCubeDesign d (m + 1) k (Fin.snoc pts x) := by
  obtain ⟨h0, hcenter, hvert, hsep⟩ := hpts
  let I : Finset (Fin m) := Finset.univ.erase ⟨0, hm⟩
  let forbidden : Finset (Fin d → Bool) :=
    I.biUnion fun j ↦ TauCeti.hammingBall (vertexToBool d (pts j)) (k - 1)
  have hforb_lt : forbidden.card < (Finset.univ : Finset (Fin d → Bool)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    refine Finset.card_biUnion_le.trans_lt ?_
    rw [Finset.sum_congr rfl fun _ _ ↦ card_binary_hammingBall hk _, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, smul_eq_mul]
    exact hvol
  have hex_b : ∃ b : Fin d → Bool, b ∉ forbidden := by
    by_contra hall; push Not at hall
    exact (Finset.card_le_card (fun b _ ↦ hall b : Finset.univ ⊆ forbidden)).not_gt hforb_lt
  obtain ⟨b, hb⟩ := hex_b
  let x := boolToVertex d b
  have hx_vert : x ∈ quarterCubeVertices d := boolToVertex_mem_quarterCubeVertices d b
  have hx_sep : ∀ j : Fin m, 0 < j.1 → pts j ≠ x ∧ k ≤ vertexHammingDist (pts j) x := fun j hj ↦ by
    have hjI : j ∈ I := by simp [I, Fin.ext_iff, hj.ne']
    have hb_not : b ∉ TauCeti.hammingBall (vertexToBool d (pts j)) (k - 1) := fun hmem ↦
      hb (Finset.mem_biUnion.mpr ⟨j, hjI, hmem⟩)
    rw [TauCeti.mem_hammingBall, not_le] at hb_not
    have hk_le : k ≤ vertexHammingDist (pts j) x := by
      rw [vertexHammingDist_eq_hammingDist_vertexToBool (hvert j hj) hx_vert,
        vertexToBool_boolToVertex]; omega
    exact ⟨fun heq ↦ by rw [heq, vertexHammingDist_self] at hk_le; omega, hk_le⟩
  refine ⟨x, hx_vert, Nat.succ_pos m, ?_, ?_, ?_⟩
  · have h0_eq : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = Fin.castSucc ⟨0, hm⟩ := rfl
    rw [h0_eq, Fin.snoc_castSucc]; exact hcenter
  · exact Fin.lastCases (fun _ ↦ by rw [Fin.snoc_last]; exact hx_vert)
      (fun j' hj' ↦ by rw [Fin.snoc_castSucc]; exact hvert j' hj')
  · refine Fin.lastCases (Fin.lastCases (fun _ _ hne ↦ (hne rfl).elim) fun j' _ hj' _ ↦ ?_)
      fun i' ↦ Fin.lastCases (fun hi' _ _ ↦ ?_) fun j' hi' hj' hne ↦ ?_
    · rw [Fin.snoc_last, Fin.snoc_castSucc, vertexHammingDist_symm]
      exact ⟨(hx_sep j' hj').1.symm, (hx_sep j' hj').2⟩
    · rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hx_sep i' hi'
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hsep i' j' hi' hj' fun heq ↦ hne (congrArg Fin.castSucc heq)

/-- Gilbert–Varshamov existence of nested quarter-cube exploration designs whenever `1 ≤ n_max`,
`1 ≤ k`, and `(n_max - 2) * ∑_{j < k} C(d, j) < 2 ^ d`. -/
theorem exists_nestedQuarterCubeDesign_gilbert_varshamov (d n_max k : ℕ) (hn : 1 ≤ n_max)
    (hk : 1 ≤ k) (hvol : (n_max - 2) * (∑ j ∈ Finset.range k, d.choose j) < 2 ^ d) :
    ∃ pts : Fin n_max → EuclideanSpace ℝ (Fin d), IsNestedQuarterCubeDesign d n_max k pts := by
  induction n_max, hn using Nat.le_induction with
  | base =>
    exact ⟨fun _ ↦ constVec d (1 / 2), zero_lt_one, rfl, fun _ hj ↦ by omega,
      fun _ _ hi _ _ ↦ by omega⟩
  | succ m hm ih =>
    obtain ⟨pts, hpts⟩ := ih ((Nat.mul_le_mul_right _ (by omega : m - 2 ≤ m + 1 - 2)).trans_lt hvol)
    obtain ⟨x, _, hsnoc⟩ := exists_extend_nestedQuarterCubeDesign hm hk hpts
      ((show m + 1 - 2 = m - 1 by omega) ▸ hvol)
    exact ⟨Fin.snoc pts x, hsnoc⟩

end Papers.arxiv_2208_11542
