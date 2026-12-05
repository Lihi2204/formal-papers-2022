module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abel Jansma, "Higher-Order Interactions and
   Their Duals Reveal Synergy and Logical Dependence beyond Shannon-Information",
   arXiv:2205.04440 (v2), https://arxiv.org/abs/2205.04440, DOI:
   https://doi.org/10.3390/e25040648. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2205_04440.MobiusEntropy
public import Papers.arxiv_2205_04440.ModelFreeInteractions

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Causal DAG Dynamics, Gaussian Threshold Rounding, and Association Metrics

This module formalizes Section 4.2, Figure 4, and Appendix A.2 of `infoPaper_for_arxiv.tex`
(Abel Jansma, *"Higher-Order Interactions and Their Duals Reveal Synergy and Logical Dependence
beyond Shannon-Information"*, `arXiv:2205.04440v2`, *Entropy* 2023):

- **Gaussian noise and threshold rounding**: `gaussianUpperTail v t` measuring the upper-tail
  probability `P(ε ≥ t)` of a centered real Gaussian `ProbabilityTheory.gaussianReal 0 v` under
  threshold rounding `1[x + ε ≥ 1/2] = 1[ε ≥ 1/2 - x]`, with reflection symmetry
  `gaussianUpperTail_neg`, median `gaussianUpperTail_zero`, non-degeneracy
  `gaussianUpperTail_pos_and_lt_one`, strict antitonicity `gaussianUpperTail_strictAnti`,
  `gaussianUpperTail_half_lt`, and the simulation noise bound
  `gaussianUpperTail_sim_gt_three_quarters` at `σ = 2 / 5` (`v = 4 / 25`).
- **Six three-node causal DAG dynamics**: `CausalScenario` (`chain`, `fork`, `addCollider`,
  `multCollider`, `addColliderChain`, `multColliderChain`), exact generative distributions
  `scenarioPMF` over `Fin 3 → Bool`, and strict positivity `scenarioPMF_pos`.
- **Exact closed-form MFIs and 6-way separation**: exact formulas and signs for
  `(I_{01}, I_{02}, I_{12}, I_{012})` across all six dynamics (`mfi_scenario_chain`,
  `mfi_scenario_fork`, `mfi_scenario_addCollider`, `mfi_scenario_multCollider`,
  `mfi_scenario_addColliderChain`, `mfi_scenario_multColliderChain`), including negative
  parental interaction `I_{01} < 0` in colliders (Berkson's paradox) and positive 3-point
  interaction `I_{012} > 0` under multiplicative dynamics, together with 6-way injectivity
  `scenario_mfiSignPattern_injective` for all `p ∈ (0, 1)` and `v ≠ 0`.
- **Degeneracy of DAGs, correlation, partial correlation, and mutual information**:
  formalization of `dagEdges`, `boolCov`, `boolPartialCovNumer`, and `higherMutualInfo` sign
  structures at `p = 1 / 2`, proving that the six dynamics collapse to 4 DAGs, 2 covariance sign
  patterns, 4 partial-covariance sign patterns (colliding on additive vs multiplicative colliders
  and additive vs multiplicative collider-chains), and 2 pairwise mutual-information sign patterns
  (with strictly negative 3-way co-information `higherMutualInfo P {0, 1, 2} < 0` on both
  colliders), accompanied by a domain-authentic simulation witness `causalDAGs_simulation_witness`
  at `p = 1 / 2, v = 4 / 25`.

## Main declarations

- `Papers.«arxiv-2205.04440».gaussianUpperTail`,
  `Papers.«arxiv-2205.04440».gaussianUpperTail_neg`,
  `Papers.«arxiv-2205.04440».gaussianUpperTail_zero`,
  `Papers.«arxiv-2205.04440».gaussianUpperTail_pos_and_lt_one`,
  `Papers.«arxiv-2205.04440».gaussianUpperTail_strictAnti`,
  `Papers.«arxiv-2205.04440».gaussianUpperTail_half_lt`,
  `Papers.«arxiv-2205.04440».gaussianUpperTail_sim_gt_three_quarters`.
- `Papers.«arxiv-2205.04440».CausalScenario`,
  `Papers.«arxiv-2205.04440».scenarioWeight`,
  `Papers.«arxiv-2205.04440».scenarioPMF`,
  `Papers.«arxiv-2205.04440».scenarioPMF_pos`.
- `Papers.«arxiv-2205.04440».mfi_scenario_chain`,
  `Papers.«arxiv-2205.04440».mfi_scenario_fork`,
  `Papers.«arxiv-2205.04440».mfi_scenario_addCollider`,
  `Papers.«arxiv-2205.04440».mfi_scenario_multCollider`,
  `Papers.«arxiv-2205.04440».mfi_scenario_addColliderChain`,
  `Papers.«arxiv-2205.04440».mfi_scenario_multColliderChain`,
  `Papers.«arxiv-2205.04440».AssocSign`,
  `Papers.«arxiv-2205.04440».mfiSignPattern`,
  `Papers.«arxiv-2205.04440».scenario_mfiSignPattern_injective`.
- `Papers.«arxiv-2205.04440».dagEdges`,
  `Papers.«arxiv-2205.04440».boolCov`,
  `Papers.«arxiv-2205.04440».boolPartialCovNumer`,
  `Papers.«arxiv-2205.04440».card_image_dagEdges`,
  `Papers.«arxiv-2205.04440».card_image_covSignTuple`,
  `Papers.«arxiv-2205.04440».card_image_partialCovSignTuple`,
  `Papers.«arxiv-2205.04440».card_image_pairwiseMISignTuple`,
  `Papers.«arxiv-2205.04440».collider_mi_collision`,
  `Papers.«arxiv-2205.04440».causalDAGs_simulation_witness`.

## Source correspondence

In `infoPaper_for_arxiv.tex` (`arXiv:2205.04440v2`, *Entropy* 2023):
- Section 4.2 (threshold-rounded Gaussian DAG dynamics): `gaussianUpperTail`,
  `gaussianUpperTail_neg`, `gaussianUpperTail_zero`, `gaussianUpperTail_pos_and_lt_one`,
  `gaussianUpperTail_strictAnti`, `gaussianUpperTail_half_lt`, `CausalScenario`,
  `scenarioWeight`, `scenarioPMF`, `scenarioPMF_pos`.
- Section 4.2 (Figure 4, rightmost MFI column) & Appendix A.2: `mfi_scenario_chain`,
  `mfi_scenario_fork`, `mfi_scenario_addCollider`, `mfi_scenario_multCollider`,
  `mfi_scenario_addColliderChain`, `mfi_scenario_multColliderChain`,
  `scenario_mfiSignPattern_injective`.
- Section 4.2 (Figure 4, DAG, Correlation, Partial Correlation, and Mutual Information columns) &
  Appendix A.2 (at `p = 0.5, σ = 0.4`): `gaussianUpperTail_sim_gt_three_quarters`, `dagEdges`,
  `card_image_dagEdges`, `boolCov`, `card_image_covSignTuple`, `boolPartialCovNumer`,
  `card_image_partialCovSignTuple`, `collider_mi_collision`, `noncollider_pairwiseMI_pos`,
  `card_image_pairwiseMISignTuple`, `causalDAGs_simulation_witness`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2205_04440

/-! ### 1. Real Gaussian noise and threshold rounding -/

section GaussianThreshold

/-- Upper-tail probability `P(ε ≥ t)` of a centered real Gaussian distribution
`ProbabilityTheory.gaussianReal 0 v` with variance `v : ℝ≥0`. Under threshold rounding
`1[x + ε ≥ 1/2] = 1[ε ≥ 1/2 - x]`, parent signal `x` activates a child with probability
`gaussianUpperTail v (1 / 2 - x)`. -/
def gaussianUpperTail (v : ℝ≥0) (t : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianReal 0 v).real (Set.Ici t)

/-- Definitional unfolding of `gaussianUpperTail`. -/
theorem gaussianUpperTail_def (v : ℝ≥0) (t : ℝ) :
    gaussianUpperTail v t = (ProbabilityTheory.gaussianReal 0 v).real (Set.Ici t) := rfl

/-- Reflection symmetry of centered Gaussian upper tails: `P(ε ≥ -t) = 1 - P(ε ≥ t)` whenever
`v ≠ 0`. -/
theorem gaussianUpperTail_neg {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    gaussianUpperTail v (-t) = 1 - gaussianUpperTail v t := by
  have hsing : gaussianReal 0 v {t} = 0 :=
    gaussianReal_absolutelyContinuous 0 hv Real.volume_singleton
  have hmap : (gaussianReal 0 v).map (fun x : ℝ ↦ -x) = gaussianReal 0 v := by
    simpa using gaussianReal_map_neg (μ := 0) (v := v)
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ici (-t) = Set.Iic t := by
    ext x; simp
  have hle : gaussianReal 0 v (Set.Iic t) = gaussianReal 0 v (Set.Ici (-t)) := by
    calc gaussianReal 0 v (Set.Iic t)
      _ = gaussianReal 0 v ((fun x : ℝ ↦ -x) ⁻¹' Set.Ici (-t)) := by rw [hpre]
      _ = ((gaussianReal 0 v).map (fun x : ℝ ↦ -x)) (Set.Ici (-t)) :=
          (Measure.map_apply measurable_neg measurableSet_Ici).symm
      _ = gaussianReal 0 v (Set.Ici (-t)) := by rw [hmap]
  have hsum : gaussianReal 0 v (Set.Iic t) + gaussianReal 0 v (Set.Ici t) = 1 := by
    have h := measure_union_add_inter (μ := gaussianReal 0 v)
      (Set.Ici t) (measurableSet_Iic : MeasurableSet (Set.Iic t))
    rw [Set.Ici_union_Iic, Set.Ici_inter_Iic, Set.Icc_self, measure_univ, hsing, add_zero] at h
    rw [add_comm] at h
    exact h.symm
  have hsum_real : gaussianUpperTail v (-t) + gaussianUpperTail v t = 1 := by
    simp only [gaussianUpperTail_def, Measure.real]
    rw [← hle, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hsum,
      ENNReal.toReal_one]
  linarith

/-- Median of a nondegenerate centered Gaussian: `gaussianUpperTail v 0 = 1 / 2` for `v ≠ 0`. -/
@[simp, grind =]
theorem gaussianUpperTail_zero {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianUpperTail v 0 = 1 / 2 := by
  have h := gaussianUpperTail_neg hv 0
  rw [neg_zero] at h
  linarith

private lemma gaussianUpperTail_pos {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    0 < gaussianUpperTail v t := by
  rw [gaussianUpperTail_def, Measure.real]
  refine ENNReal.toReal_pos (fun h0 ↦ ?_) (measure_ne_top _ _)
  have hvol : volume (Set.Ici t) = 0 := gaussianReal_absolutelyContinuous' 0 hv h0
  simp at hvol

/-- Strict positivity and non-degeneracy of centered Gaussian upper tails:
`0 < gaussianUpperTail v t ∧ gaussianUpperTail v t < 1` for `v ≠ 0`. -/
theorem gaussianUpperTail_pos_and_lt_one {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    0 < gaussianUpperTail v t ∧ gaussianUpperTail v t < 1 := by
  refine ⟨gaussianUpperTail_pos hv t, ?_⟩
  have h := gaussianUpperTail_pos hv (-t)
  rw [gaussianUpperTail_neg hv t] at h
  linarith

/-- Strict antitonicity of centered Gaussian upper tails for `v ≠ 0`. -/
theorem gaussianUpperTail_strictAnti {v : ℝ≥0} (hv : v ≠ 0) :
    StrictAnti (gaussianUpperTail v) := by
  intro s t hst
  rw [gaussianUpperTail_def, gaussianUpperTail_def, Measure.real, Measure.real]
  have hsub : Set.Ici t ⊆ Set.Ici s := Set.Ici_subset_Ici.mpr hst.le
  have hdiff : Set.Ici s \ Set.Ici t = Set.Ico s t := by
    ext x; simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_Ico, not_le]
  have hmeas : gaussianReal 0 v (Set.Ici s) =
      gaussianReal 0 v (Set.Ici t) + gaussianReal 0 v (Set.Ico s t) := by
    rw [← hdiff, ← measure_union disjoint_sdiff_self_right
      (measurableSet_Ici.diff measurableSet_Ici), Set.union_sdiff_cancel hsub]
  have hpos : 0 < (gaussianReal 0 v (Set.Ico s t)).toReal := by
    refine ENNReal.toReal_pos (fun h0 ↦ ?_) (measure_ne_top _ _)
    have hvol : volume (Set.Ico s t) = 0 := gaussianReal_absolutelyContinuous' 0 hv h0
    rw [Real.volume_Ico, ENNReal.ofReal_eq_zero] at hvol
    linarith
  rw [hmeas, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  linarith

/-- For any nonzero variance `v ≠ 0`, `1 / 2 < gaussianUpperTail v (-1 / 2)`. -/
theorem gaussianUpperTail_half_lt {v : ℝ≥0} (hv : v ≠ 0) :
    (1 / 2 : ℝ) < gaussianUpperTail v (-1 / 2) := by
  rw [← gaussianUpperTail_zero hv]
  exact gaussianUpperTail_strictAnti hv (by norm_num)

/-- Simulation noise bound at `σ = 2 / 5` (`v = 4 / 25`):
`(3 / 4 : ℝ) < gaussianUpperTail (4 / 25) (-1 / 2)`. -/
theorem gaussianUpperTail_sim_gt_three_quarters :
    (3 / 4 : ℝ) < gaussianUpperTail (4 / 25) (-1 / 2) := by
  have hv : (4 / 25 : ℝ≥0) ≠ 0 := by norm_num
  have hneg : gaussianUpperTail (4 / 25) (-1 / 2) = 1 - gaussianUpperTail (4 / 25) (1 / 2) := by
    have h := gaussianUpperTail_neg hv (1 / 2)
    rwa [show -(1 / 2 : ℝ) = -1 / 2 by ring] at h
  suffices htail : gaussianUpperTail (4 / 25) (1 / 2) < 1 / 4 by linarith
  have hreal : gaussianUpperTail (4 / 25) (1 / 2) =
      ∫ x in Set.Ioi (1 / 2), gaussianPDFReal 0 (4 / 25) x := by
    rw [gaussianUpperTail_def, Measure.real, gaussianReal_apply_eq_integral 0 hv (Set.Ici (1 / 2)),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _)]
    exact setIntegral_congr_set Ioi_ae_eq_Ici.symm
  let c : ℝ := √(2 * ((4 / 25 : ℝ≥0) : ℝ) / Real.pi)
  let F : ℝ → ℝ := fun x ↦ -c * Real.exp (-x ^ 2 / (2 * ((4 / 25 : ℝ≥0) : ℝ)))
  let g : ℝ → ℝ := fun x ↦ 2 * x * gaussianPDFReal 0 (4 / 25) x
  have hderiv : ∀ x ∈ Set.Ici (1 / 2 : ℝ), HasDerivAt F (g x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / (2 * ((4 / 25 : ℝ≥0) : ℝ)))
        (-(2 * x ^ 1) / (2 * ((4 / 25 : ℝ≥0) : ℝ))) x :=
      ((hasDerivAt_pow 2 x).neg).div_const _
    have h2 : HasDerivAt F
        (-c * (Real.exp (-x ^ 2 / (2 * ((4 / 25 : ℝ≥0) : ℝ))) *
          (-(2 * x ^ 1) / (2 * ((4 / 25 : ℝ≥0) : ℝ))))) x :=
      h1.exp.const_mul (-c)
    refine h2.congr_deriv ?_
    simp only [g, gaussianPDFReal, sub_zero, c]
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hc_eq : √(2 * ((4 / 25 : ℝ≥0) : ℝ) / Real.pi) / ((4 / 25 : ℝ≥0) : ℝ) =
        2 * (√(2 * Real.pi * ((4 / 25 : ℝ≥0) : ℝ)))⁻¹ := by
      have hsq : (√(2 * ((4 / 25 : ℝ≥0) : ℝ) / Real.pi) / ((4 / 25 : ℝ≥0) : ℝ)) ^ 2 =
          (2 * (√(2 * Real.pi * ((4 / 25 : ℝ≥0) : ℝ)))⁻¹) ^ 2 := by
        rw [div_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    calc
      -√(2 * ((4 / 25 : ℝ≥0) : ℝ) / Real.pi) *
          (Real.exp (-x ^ 2 / (2 * ((4 / 25 : ℝ≥0) : ℝ))) *
            (-(2 * x ^ 1) / (2 * ((4 / 25 : ℝ≥0) : ℝ))))
        = x * (√(2 * ((4 / 25 : ℝ≥0) : ℝ) / Real.pi) / ((4 / 25 : ℝ≥0) : ℝ)) *
            Real.exp (-x ^ 2 / (2 * ((4 / 25 : ℝ≥0) : ℝ))) := by ring
      _ = x * (2 * (√(2 * Real.pi * ((4 / 25 : ℝ≥0) : ℝ)))⁻¹) *
            Real.exp (-x ^ 2 / (2 * ((4 / 25 : ℝ≥0) : ℝ))) := by rw [hc_eq]
      _ = 2 * x * ((√(2 * Real.pi * ((4 / 25 : ℝ≥0) : ℝ)))⁻¹ *
            Real.exp (-x ^ 2 / (2 * ((4 / 25 : ℝ≥0) : ℝ)))) := by ring
  have hg_nonneg : ∀ x ∈ Set.Ioi (1 / 2 : ℝ), 0 ≤ g x := fun x hx ↦
    mul_nonneg (mul_nonneg (by norm_num) (by linarith [hx.out])) (gaussianPDFReal_nonneg _ _ _)
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun x : ℝ ↦ x ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num)
    have hlin : Filter.Tendsto (fun y : ℝ ↦ -(25 / 8 : ℝ) * y) Filter.atTop Filter.atBot :=
      Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num)
    have hexp : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * ((4 / 25 : ℝ≥0) : ℝ))))
        Filter.atTop (nhds 0) := by
      have hcomp : (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * ((4 / 25 : ℝ≥0) : ℝ)))) =
          Real.exp ∘ (fun y : ℝ ↦ -(25 / 8 : ℝ) * y) ∘ (fun x : ℝ ↦ x ^ 2) := by
        ext x; simp only [Function.comp_apply]; norm_num; ring
      rw [hcomp]
      exact Real.tendsto_exp_atBot.comp (hlin.comp hpow)
    simpa [F] using hexp.const_mul (-c)
  have hg_int : IntegrableOn g (Set.Ioi (1 / 2)) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hg_nonneg htend
  have hg_eq : ∫ x in Set.Ioi (1 / 2), g x = 0 - F (1 / 2) :=
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg_int htend
  have hle : ∫ x in Set.Ioi (1 / 2), gaussianPDFReal 0 (4 / 25) x ≤
      ∫ x in Set.Ioi (1 / 2), g x := by
    refine setIntegral_mono_on (integrable_gaussianPDFReal 0 (4 / 25)).integrableOn hg_int
      measurableSet_Ioi fun x hx ↦ ?_
    have hx1 : (1 : ℝ) ≤ 2 * x := by linarith [hx.out]
    calc
      gaussianPDFReal 0 (4 / 25) x = 1 * gaussianPDFReal 0 (4 / 25) x := (one_mul _).symm
      _ ≤ (2 * x) * gaussianPDFReal 0 (4 / 25) x :=
          mul_le_mul_of_nonneg_right hx1 (gaussianPDFReal_nonneg _ _ _)
  have hF_eval : 0 - F (1 / 2) = √(8 / (25 * Real.pi)) * Real.exp (-25 / 32) := by
    simp only [F, c, zero_sub, neg_mul, neg_neg]
    rw [show (2 * ((4 / 25 : ℝ≥0) : ℝ) / Real.pi) = 8 / (25 * Real.pi) by norm_num; ring,
      show (-(1 / 2 : ℝ) ^ 2 / (2 * ((4 / 25 : ℝ≥0) : ℝ))) = -25 / 32 by norm_num]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsqrt : √(8 / (25 * Real.pi)) < √(8 / 75) :=
    Real.sqrt_lt_sqrt (by positivity)
      (div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith [hpi]))
  have hexp_le : Real.exp (-25 / 32) ≤ 32 / 57 := by
    have h1 : (57 / 32 : ℝ) ≤ Real.exp (25 / 32) := by
      linarith [Real.add_one_le_exp (25 / 32 : ℝ)]
    rw [show (-25 / 32 : ℝ) = -(25 / 32) by ring, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by simpa using h1)
  have hprod : √(8 / (25 * Real.pi)) * Real.exp (-25 / 32) < √(8 / 75) * (32 / 57) :=
    mul_lt_mul hsqrt hexp_le (Real.exp_pos _) (by positivity)
  have hnum : √(8 / 75) * (32 / 57) < 1 / 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32 / 57), ← Real.sqrt_mul (by norm_num)]
    exact (Real.sqrt_lt_sqrt (by positivity)
      (by norm_num : (8 / 75 : ℝ) * (32 / 57) ^ 2 < (1 / 4) ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  linarith

end GaussianThreshold

/-! ### 2. Six three-node causal DAG dynamics -/

section CausalScenarios

/-- The six three-node causal DAG dynamics studied in Section 4.2 and Appendix A.2 of Jansma
(`arXiv:2205.04440v2`), ordered on `Fin 3` (`0 = A`, `1 = B`, `2 = C`). -/
inductive CausalScenario : Type
  | chain
  | fork
  | addCollider
  | multCollider
  | addColliderChain
  | multColliderChain
  deriving DecidableEq, Repr

instance : Fintype CausalScenario where
  elems := {.chain, .fork, .addCollider, .multCollider, .addColliderChain, .multColliderChain}
  complete s := by cases s <;> simp

/-- Real value (`1` or `0`) of a Boolean state. -/
def boolReal (b : Bool) : ℝ := if b then 1 else 0

/-- Bernoulli mass weight (`p` for `true`, `1 - p` for `false`). -/
def bernoulliWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- Gaussian threshold-rounding transition weight `P(X = b | mean)` for `1[mean + ε ≥ 1/2]`. -/
def thresholdWeight (v : ℝ≥0) (mean : ℝ) (b : Bool) : ℝ :=
  if b then gaussianUpperTail v (1 / 2 - mean) else 1 - gaussianUpperTail v (1 / 2 - mean)

private lemma bernoulliWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bernoulliWeight p b := by
  cases b <;> simp [bernoulliWeight] <;> linarith

private lemma bernoulliWeight_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) :
    0 < bernoulliWeight p b := by
  cases b <;> simp [bernoulliWeight] <;> linarith

private lemma thresholdWeight_nonneg (v : ℝ≥0) (mean : ℝ) (b : Bool) :
    0 ≤ thresholdWeight v mean b := by
  have h0 : 0 ≤ gaussianUpperTail v (1 / 2 - mean) := measureReal_nonneg
  have h1 : gaussianUpperTail v (1 / 2 - mean) ≤ 1 := by
    have huniv : (gaussianReal 0 v).real Set.univ = 1 := probReal_univ
    rw [gaussianUpperTail_def, ← huniv]
    exact measureReal_mono (Set.subset_univ _)
  cases b <;> simp [thresholdWeight] <;> linarith

private lemma thresholdWeight_pos {v : ℝ≥0} (hv : v ≠ 0) (mean : ℝ) (b : Bool) :
    0 < thresholdWeight v mean b := by
  obtain ⟨h0, h1⟩ := gaussianUpperTail_pos_and_lt_one hv (1 / 2 - mean)
  cases b <;> simp [thresholdWeight] <;> linarith

private lemma sum_bernoulliWeight (p : ℝ) : ∑ b : Bool, bernoulliWeight p b = 1 := by
  rw [Fintype.sum_bool]; simp [bernoulliWeight]

private lemma sum_thresholdWeight (v : ℝ≥0) (mean : ℝ) :
    ∑ b : Bool, thresholdWeight v mean b = 1 := by
  rw [Fintype.sum_bool]; simp [thresholdWeight]

private def fin3BoolEquiv : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun x := (x 0, x 1, x 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv x := funext fun i ↦ by fin_cases i <;> rfl
  right_inv t := by ext <;> rfl

private lemma sum_fin3_bool {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Bool) → M) :
    ∑ x : Fin 3 → Bool, f x = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f ![a, b, c] := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv fin3BoolEquiv f (fun t ↦ f ![t.1, t.2.1, t.2.2])
    fun x ↦ congrArg f (fin3BoolEquiv.left_inv x).symm

/-- Joint probability weight on `Fin 3 → Bool` for causal DAG scenario `s`, orphan Bernoulli
parameter `p`, and Gaussian noise variance `v : ℝ≥0`. -/
def scenarioWeight (s : CausalScenario) (p : ℝ) (v : ℝ≥0) (x : Fin 3 → Bool) : ℝ :=
  match s with
  | .chain =>
      bernoulliWeight p (x 0) * thresholdWeight v (boolReal (x 0)) (x 1) *
        thresholdWeight v (boolReal (x 1)) (x 2)
  | .fork =>
      bernoulliWeight p (x 0) * thresholdWeight v (boolReal (x 0)) (x 1) *
        thresholdWeight v (boolReal (x 0)) (x 2)
  | .addCollider =>
      bernoulliWeight p (x 0) * bernoulliWeight p (x 1) *
        thresholdWeight v ((boolReal (x 0) + boolReal (x 1)) / 2) (x 2)
  | .multCollider =>
      bernoulliWeight p (x 0) * bernoulliWeight p (x 1) *
        thresholdWeight v (boolReal (x 0) * boolReal (x 1)) (x 2)
  | .addColliderChain =>
      bernoulliWeight p (x 0) * thresholdWeight v (boolReal (x 0)) (x 1) *
        thresholdWeight v ((boolReal (x 0) + boolReal (x 1)) / 2) (x 2)
  | .multColliderChain =>
      bernoulliWeight p (x 0) * thresholdWeight v (boolReal (x 0)) (x 1) *
        thresholdWeight v (boolReal (x 0) * boolReal (x 1)) (x 2)

/-- Definitional unfolding of `scenarioWeight`. -/
theorem scenarioWeight_def (s : CausalScenario) (p : ℝ) (v : ℝ≥0) (x : Fin 3 → Bool) :
    scenarioWeight s p v x =
      match s with
      | .chain =>
          bernoulliWeight p (x 0) * thresholdWeight v (boolReal (x 0)) (x 1) *
            thresholdWeight v (boolReal (x 1)) (x 2)
      | .fork =>
          bernoulliWeight p (x 0) * thresholdWeight v (boolReal (x 0)) (x 1) *
            thresholdWeight v (boolReal (x 0)) (x 2)
      | .addCollider =>
          bernoulliWeight p (x 0) * bernoulliWeight p (x 1) *
            thresholdWeight v ((boolReal (x 0) + boolReal (x 1)) / 2) (x 2)
      | .multCollider =>
          bernoulliWeight p (x 0) * bernoulliWeight p (x 1) *
            thresholdWeight v (boolReal (x 0) * boolReal (x 1)) (x 2)
      | .addColliderChain =>
          bernoulliWeight p (x 0) * thresholdWeight v (boolReal (x 0)) (x 1) *
            thresholdWeight v ((boolReal (x 0) + boolReal (x 1)) / 2) (x 2)
      | .multColliderChain =>
          bernoulliWeight p (x 0) * thresholdWeight v (boolReal (x 0)) (x 1) *
            thresholdWeight v (boolReal (x 0) * boolReal (x 1)) (x 2) :=
  rfl

/-- Nonnegativity of `scenarioWeight` for `0 ≤ p ≤ 1`. -/
theorem scenarioWeight_nonneg (s : CausalScenario) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v : ℝ≥0) (x : Fin 3 → Bool) : 0 ≤ scenarioWeight s p v x := by
  cases s <;>
    exact mul_nonneg (mul_nonneg (bernoulliWeight_nonneg hp0 hp1 _)
      (by first | exact bernoulliWeight_nonneg hp0 hp1 _ | exact thresholdWeight_nonneg _ _ _))
      (thresholdWeight_nonneg _ _ _)

private lemma vec3_zero {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_one {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

/-- Normalization of `scenarioWeight` over `Fin 3 → Bool`. -/
theorem sum_scenarioWeight (s : CausalScenario) (p : ℝ) (v : ℝ≥0) :
    ∑ x : Fin 3 → Bool, scenarioWeight s p v x = 1 := by
  rw [sum_fin3_bool]
  cases s <;>
    simp only [scenarioWeight, vec3_zero, vec3_one, vec3_two] <;>
    simp only [← Finset.mul_sum, sum_thresholdWeight, sum_bernoulliWeight, mul_one]

/-- Joint probability mass function on `Fin 3 → Bool` for causal DAG scenario `s`, orphan
Bernoulli probability `p ∈ (0, 1)`, and Gaussian noise variance `v : ℝ≥0`. -/
def scenarioPMF (s : CausalScenario) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (v : ℝ≥0) :
    PMF (Fin 3 → Bool) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (scenarioWeight s p v x))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ scenarioWeight_nonneg s hp0.le hp1.le v x,
        sum_scenarioWeight, ENNReal.ofReal_one])

/-- Definitional unfolding of `scenarioPMF` as a function `(Fin 3 → Bool) → ℝ≥0∞`. -/
theorem scenarioPMF_def (s : CausalScenario) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (v : ℝ≥0) :
    (scenarioPMF s p hp0 hp1 v : (Fin 3 → Bool) → ℝ≥0∞) =
      fun x ↦ ENNReal.ofReal (scenarioWeight s p v x) :=
  funext fun x ↦ PMF.ofFintype_apply _ x

/-- Real-valued probability evaluation of `scenarioPMF`. -/
@[simp, grind =]
theorem scenarioPMF_apply_toReal (s : CausalScenario) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (v : ℝ≥0) (x : Fin 3 → Bool) :
    (scenarioPMF s p hp0 hp1 v x).toReal = scenarioWeight s p v x := by
  rw [scenarioPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (scenarioWeight_nonneg s hp0.le hp1.le v x)]

/-- Strict positivity of `scenarioPMF` on all 8 Boolean states whenever `v ≠ 0`. -/
theorem scenarioPMF_pos (s : CausalScenario) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {v : ℝ≥0} (hv : v ≠ 0) (x : Fin 3 → Bool) :
    0 < (scenarioPMF s p hp0 hp1 v x).toReal := by
  rw [scenarioPMF_apply_toReal]
  cases s <;>
    exact mul_pos (mul_pos (bernoulliWeight_pos hp0 hp1 _)
      (by first | exact bernoulliWeight_pos hp0 hp1 _ | exact thresholdWeight_pos hv _ _))
      (thresholdWeight_pos hv _ _)

end CausalScenarios

/-! ### 3. Closed-form MFIs and 6-way separation -/

section ClosedFormMFIs

private lemma gaussianUpperTail_half_eq {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianUpperTail v (1 / 2) = 1 - gaussianUpperTail v (-1 / 2) := by
  have h := gaussianUpperTail_neg hv (-1 / 2)
  rwa [show -(-1 / 2 : ℝ) = 1 / 2 by ring] at h

private lemma boolReal_true : boolReal true = 1 := rfl
private lemma boolReal_false : boolReal false = 0 := rfl
private lemma thresholdWeight_true (v : ℝ≥0) (m : ℝ) :
    thresholdWeight v m true = gaussianUpperTail v (1 / 2 - m) := rfl
private lemma thresholdWeight_false (v : ℝ≥0) (m : ℝ) :
    thresholdWeight v m false = 1 - gaussianUpperTail v (1 / 2 - m) := rfl

private lemma thresholdWeight_boolReal_eq {v : ℝ≥0} (hv : v ≠ 0) (parent child : Bool) :
    thresholdWeight v (boolReal parent) child =
      if child = parent then gaussianUpperTail v (-1 / 2)
      else 1 - gaussianUpperTail v (-1 / 2) := by
  have hneg := gaussianUpperTail_half_eq hv
  cases parent <;> cases child
  · rw [thresholdWeight_false, boolReal_false, sub_zero, hneg, sub_sub_cancel]; rfl
  · rw [thresholdWeight_true, boolReal_false, sub_zero, hneg]; rfl
  · rw [thresholdWeight_false, boolReal_true, show (1 / 2 - 1 : ℝ) = -1 / 2 by ring]; rfl
  · rw [thresholdWeight_true, boolReal_true, show (1 / 2 - 1 : ℝ) = -1 / 2 by ring]; rfl

private lemma thresholdWeight_add_eq {v : ℝ≥0} (hv : v ≠ 0) (a b c : Bool) :
    thresholdWeight v ((boolReal a + boolReal b) / 2) c =
      if a = b then
        (if c = a then gaussianUpperTail v (-1 / 2) else 1 - gaussianUpperTail v (-1 / 2))
      else 1 / 2 := by
  have hneg := gaussianUpperTail_half_eq hv
  have hzero : gaussianUpperTail v 0 = 1 / 2 := gaussianUpperTail_zero hv
  have e00 : (1 / 2 - (0 + 0) / 2 : ℝ) = 1 / 2 := by ring
  have e01 : (1 / 2 - (0 + 1) / 2 : ℝ) = 0 := by ring
  have e10 : (1 / 2 - (1 + 0) / 2 : ℝ) = 0 := by ring
  have e11 : (1 / 2 - (1 + 1) / 2 : ℝ) = -1 / 2 := by ring
  have e12 : (1 - 1 / 2 : ℝ) = 1 / 2 := by ring
  cases a <;> cases b <;> cases c
  · rw [thresholdWeight_false, boolReal_false, e00, hneg, sub_sub_cancel]; rfl
  · rw [thresholdWeight_true, boolReal_false, e00, hneg]; rfl
  · rw [thresholdWeight_false, boolReal_false, boolReal_true, e01, hzero, e12]; rfl
  · rw [thresholdWeight_true, boolReal_false, boolReal_true, e01, hzero]; rfl
  · rw [thresholdWeight_false, boolReal_true, boolReal_false, e10, hzero, e12]; rfl
  · rw [thresholdWeight_true, boolReal_true, boolReal_false, e10, hzero]; rfl
  · rw [thresholdWeight_false, boolReal_true, e11]; rfl
  · rw [thresholdWeight_true, boolReal_true, e11]; rfl

private lemma thresholdWeight_mul_eq {v : ℝ≥0} (hv : v ≠ 0) (a b c : Bool) :
    thresholdWeight v (boolReal a * boolReal b) c =
      if c = (a && b) then gaussianUpperTail v (-1 / 2)
      else 1 - gaussianUpperTail v (-1 / 2) := by
  have hneg := gaussianUpperTail_half_eq hv
  have e00 : (1 / 2 - 0 * 0 : ℝ) = 1 / 2 := by ring
  have e01 : (1 / 2 - 0 * 1 : ℝ) = 1 / 2 := by ring
  have e10 : (1 / 2 - 1 * 0 : ℝ) = 1 / 2 := by ring
  have e11 : (1 / 2 - 1 * 1 : ℝ) = -1 / 2 := by ring
  cases a <;> cases b <;> cases c
  · rw [thresholdWeight_false, boolReal_false, e00, hneg, sub_sub_cancel]; rfl
  · rw [thresholdWeight_true, boolReal_false, e00, hneg]; rfl
  · rw [thresholdWeight_false, boolReal_false, boolReal_true, e01, hneg, sub_sub_cancel]; rfl
  · rw [thresholdWeight_true, boolReal_false, boolReal_true, e01, hneg]; rfl
  · rw [thresholdWeight_false, boolReal_true, boolReal_false, e10, hneg, sub_sub_cancel]; rfl
  · rw [thresholdWeight_true, boolReal_true, boolReal_false, e10, hneg]; rfl
  · rw [thresholdWeight_false, boolReal_true, e11]; rfl
  · rw [thresholdWeight_true, boolReal_true, e11]; rfl

private lemma mfi_fin3_pair_01 (q : PMF (Fin 3 → Bool)) (hq : ∀ x, 0 < (q x).toReal) :
    mfi q {0, 1} = Real.log (((q ![true, true, false]).toReal *
      (q ![false, false, false]).toReal) /
      ((q ![true, false, false]).toReal * (q ![false, true, false]).toReal)) := by
  rw [mfi_pair q (by decide : (0 : Fin 3) ≠ 1) (hq _) (hq _) (hq _) (hq _),
    show (fun m : Fin 3 ↦ decide (m = 0 ∨ m = 1)) = ![true, true, false] by decide,
    show (fun _ : Fin 3 ↦ false) = ![false, false, false] by decide,
    show (fun m : Fin 3 ↦ decide (m = 0)) = ![true, false, false] by decide,
    show (fun m : Fin 3 ↦ decide (m = 1)) = ![false, true, false] by decide]

private lemma mfi_fin3_pair_02 (q : PMF (Fin 3 → Bool)) (hq : ∀ x, 0 < (q x).toReal) :
    mfi q {0, 2} = Real.log (((q ![true, false, true]).toReal *
      (q ![false, false, false]).toReal) /
      ((q ![true, false, false]).toReal * (q ![false, false, true]).toReal)) := by
  rw [mfi_pair q (by decide : (0 : Fin 3) ≠ 2) (hq _) (hq _) (hq _) (hq _),
    show (fun m : Fin 3 ↦ decide (m = 0 ∨ m = 2)) = ![true, false, true] by decide,
    show (fun _ : Fin 3 ↦ false) = ![false, false, false] by decide,
    show (fun m : Fin 3 ↦ decide (m = 0)) = ![true, false, false] by decide,
    show (fun m : Fin 3 ↦ decide (m = 2)) = ![false, false, true] by decide]

private lemma mfi_fin3_pair_12 (q : PMF (Fin 3 → Bool)) (hq : ∀ x, 0 < (q x).toReal) :
    mfi q {1, 2} = Real.log (((q ![false, true, true]).toReal *
      (q ![false, false, false]).toReal) /
      ((q ![false, true, false]).toReal * (q ![false, false, true]).toReal)) := by
  rw [mfi_pair q (by decide : (1 : Fin 3) ≠ 2) (hq _) (hq _) (hq _) (hq _),
    show (fun m : Fin 3 ↦ decide (m = 1 ∨ m = 2)) = ![false, true, true] by decide,
    show (fun _ : Fin 3 ↦ false) = ![false, false, false] by decide,
    show (fun m : Fin 3 ↦ decide (m = 1)) = ![false, true, false] by decide,
    show (fun m : Fin 3 ↦ decide (m = 2)) = ![false, false, true] by decide]

private lemma mfi_fin3_triple (q : PMF (Fin 3 → Bool)) (hq : ∀ x, 0 < (q x).toReal) :
    mfi q {0, 1, 2} = Real.log (((q ![true, true, true]).toReal *
      (q ![true, false, false]).toReal * (q ![false, true, false]).toReal *
      (q ![false, false, true]).toReal) /
      ((q ![false, false, false]).toReal * (q ![false, true, true]).toReal *
        (q ![true, false, true]).toReal * (q ![true, true, false]).toReal)) := by
  rw [mfi_triple q (by decide) (by decide) (by decide) (hq _) (hq _) (hq _) (hq _)
      (hq _) (hq _) (hq _) (hq _),
    show (fun m : Fin 3 ↦ decide (m = 0 ∨ m = 1 ∨ m = 2)) = ![true, true, true] by decide,
    show (fun m : Fin 3 ↦ decide (m = 0)) = ![true, false, false] by decide,
    show (fun m : Fin 3 ↦ decide (m = 1)) = ![false, true, false] by decide,
    show (fun m : Fin 3 ↦ decide (m = 2)) = ![false, false, true] by decide,
    show (fun _ : Fin 3 ↦ false) = ![false, false, false] by decide,
    show (fun m : Fin 3 ↦ decide (m = 1 ∨ m = 2)) = ![false, true, true] by decide,
    show (fun m : Fin 3 ↦ decide (m = 0 ∨ m = 2)) = ![true, false, true] by decide,
    show (fun m : Fin 3 ↦ decide (m = 0 ∨ m = 1)) = ![true, true, false] by decide]

private lemma scenario_mfi_tuple_aux (s : CausalScenario) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {v : ℝ≥0} (hv : v ≠ 0) :
    let P := scenarioPMF s p hp0 hp1 v
    let θ := gaussianUpperTail v (-1 / 2)
    let L := Real.log (θ / (1 - θ))
    (mfi P {0, 1}, mfi P {0, 2}, mfi P {1, 2}, mfi P {0, 1, 2}) =
      match s with
      | .chain => (2 * L, 0, 2 * L, 0)
      | .fork => (2 * L, 2 * L, 0, 0)
      | .addCollider => (Real.log (4 * θ * (1 - θ)), L, L, 0)
      | .multCollider => (-L, 0, 0, 2 * L)
      | .addColliderChain => (L + Real.log (4 * θ ^ 2), L, L, 0)
      | .multColliderChain => (L, 0, 0, 2 * L) := by
  intro P θ L
  have hpos := scenarioPMF_pos s hp0 hp1 hv
  have hθ_lt : θ < 1 := (gaussianUpperTail_pos_and_lt_one hv (-1 / 2)).2
  have hθ_pos : 0 < θ := (gaussianUpperTail_pos_and_lt_one hv (-1 / 2)).1
  have h1θ_ne : (1 - θ : ℝ) ≠ 0 := sub_ne_zero.mpr hθ_lt.ne'
  have hp_ne : p ≠ 0 := hp0.ne'
  have h1p_ne : (1 - p : ℝ) ≠ 0 := sub_ne_zero.mpr hp1.ne'
  have hθ_eq : gaussianUpperTail v (-1 / 2) = θ := rfl
  have hL : L = Real.log (θ / (1 - θ)) := rfl
  have h2L : (2 : ℝ) * Real.log (θ / (1 - θ)) = Real.log ((θ / (1 - θ)) ^ 2) := by
    rw [Real.log_pow]; norm_num
  have hnegL : -Real.log (θ / (1 - θ)) = Real.log ((1 - θ) / θ) := by
    rw [← Real.log_inv, inv_div]
  have haddC : Real.log (θ / (1 - θ)) + Real.log (4 * θ ^ 2) =
      Real.log (4 * θ ^ 3 / (1 - θ)) := by
    rw [← Real.log_mul (div_pos hθ_pos (sub_pos.mpr hθ_lt)).ne' (by positivity)]
    congr 1; ring
  have h0 : (0 : ℝ) = Real.log 1 := Real.log_one.symm
  rw [mfi_fin3_pair_01 P hpos, mfi_fin3_pair_02 P hpos, mfi_fin3_pair_12 P hpos,
    mfi_fin3_triple P hpos]
  cases s <;>
    simp only [P, scenarioPMF_apply_toReal, scenarioWeight, bernoulliWeight,
      thresholdWeight_boolReal_eq hv, thresholdWeight_add_eq hv, thresholdWeight_mul_eq hv,
      vec3_zero, vec3_one, vec3_two, ↓reduceIte,
      Bool.true_eq_false, Bool.false_eq_true, Bool.and_self, Bool.and_false, Bool.false_and]
  all_goals
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    try rw [hL]
    try first | rw [h2L] | rw [hnegL] | rw [haddC] | rw [h0]
    congr 1; simp_rw [hθ_eq]; field_simp
  all_goals norm_num

/-- Exact closed-form 2- and 3-point MFIs for `CausalScenario.chain` (`A → B → C`). -/
theorem mfi_scenario_chain {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {v : ℝ≥0} (hv : v ≠ 0) :
    let P := scenarioPMF .chain p hp0 hp1 v
    let L := Real.log (gaussianUpperTail v (-1 / 2) / (1 - gaussianUpperTail v (-1 / 2)))
    (mfi P {0, 1}, mfi P {0, 2}, mfi P {1, 2}, mfi P {0, 1, 2}) = (2 * L, 0, 2 * L, 0) :=
  scenario_mfi_tuple_aux .chain hp0 hp1 hv

/-- Exact closed-form 2- and 3-point MFIs for `CausalScenario.fork` (`B ← A → C`). -/
theorem mfi_scenario_fork {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {v : ℝ≥0} (hv : v ≠ 0) :
    let P := scenarioPMF .fork p hp0 hp1 v
    let L := Real.log (gaussianUpperTail v (-1 / 2) / (1 - gaussianUpperTail v (-1 / 2)))
    (mfi P {0, 1}, mfi P {0, 2}, mfi P {1, 2}, mfi P {0, 1, 2}) = (2 * L, 2 * L, 0, 0) :=
  scenario_mfi_tuple_aux .fork hp0 hp1 hv

/-- Exact closed-form 2- and 3-point MFIs for `CausalScenario.addCollider`
(`A → C ← B`, additive). -/
theorem mfi_scenario_addCollider {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {v : ℝ≥0} (hv : v ≠ 0) :
    let P := scenarioPMF .addCollider p hp0 hp1 v
    let θ := gaussianUpperTail v (-1 / 2)
    let L := Real.log (θ / (1 - θ))
    (mfi P {0, 1}, mfi P {0, 2}, mfi P {1, 2}, mfi P {0, 1, 2}) =
      (Real.log (4 * θ * (1 - θ)), L, L, 0) :=
  scenario_mfi_tuple_aux .addCollider hp0 hp1 hv

/-- Exact closed-form 2- and 3-point MFIs for `CausalScenario.multCollider`
(`A → C ← B`, multiplicative). -/
theorem mfi_scenario_multCollider {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {v : ℝ≥0} (hv : v ≠ 0) :
    let P := scenarioPMF .multCollider p hp0 hp1 v
    let L := Real.log (gaussianUpperTail v (-1 / 2) / (1 - gaussianUpperTail v (-1 / 2)))
    (mfi P {0, 1}, mfi P {0, 2}, mfi P {1, 2}, mfi P {0, 1, 2}) = (-L, 0, 0, 2 * L) :=
  scenario_mfi_tuple_aux .multCollider hp0 hp1 hv

/-- Exact closed-form 2- and 3-point MFIs for `CausalScenario.addColliderChain`
(`A → B → C, A → C`, additive). -/
theorem mfi_scenario_addColliderChain {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {v : ℝ≥0} (hv : v ≠ 0) :
    let P := scenarioPMF .addColliderChain p hp0 hp1 v
    let θ := gaussianUpperTail v (-1 / 2)
    let L := Real.log (θ / (1 - θ))
    (mfi P {0, 1}, mfi P {0, 2}, mfi P {1, 2}, mfi P {0, 1, 2}) =
      (L + Real.log (4 * θ ^ 2), L, L, 0) :=
  scenario_mfi_tuple_aux .addColliderChain hp0 hp1 hv

/-- Exact closed-form 2- and 3-point MFIs for `CausalScenario.multColliderChain`
(`A → B → C, A → C`, multiplicative). -/
theorem mfi_scenario_multColliderChain {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {v : ℝ≥0} (hv : v ≠ 0) :
    let P := scenarioPMF .multColliderChain p hp0 hp1 v
    let L := Real.log (gaussianUpperTail v (-1 / 2) / (1 - gaussianUpperTail v (-1 / 2)))
    (mfi P {0, 1}, mfi P {0, 2}, mfi P {1, 2}, mfi P {0, 1, 2}) = (L, 0, 0, 2 * L) :=
  scenario_mfi_tuple_aux .multColliderChain hp0 hp1 hv

/-- Qualitative sign of an association metric (`neg` for `< 0`, `zero` for `= 0`,
`pos` for `> 0`). -/
inductive AssocSign : Type
  | neg
  | zero
  | pos
  deriving DecidableEq, Repr

instance : Fintype AssocSign where
  elems := {.neg, .zero, .pos}
  complete s := by cases s <;> simp

/-- Sign classifier `assocSign x` mapping negative reals to `.neg`, `0` to `.zero`, and positive
reals to `.pos`. -/
def assocSign (x : ℝ) : AssocSign :=
  if x < 0 then .neg else if 0 < x then .pos else .zero

@[simp, grind =]
theorem assocSign_neg {x : ℝ} (hx : x < 0) : assocSign x = .neg := ite_eq_left hx

@[simp, grind =]
theorem assocSign_zero : assocSign 0 = .zero := by simp [assocSign]

@[simp, grind =]
theorem assocSign_pos {x : ℝ} (hx : 0 < x) : assocSign x = .pos := by
  rw [assocSign, ite_eq_right hx.not_gt, ite_eq_left hx]

private lemma pos_of_assocSign_pos {x : ℝ} (hx : assocSign x = .pos) : 0 < x := by
  by_contra hle
  rw [not_lt] at hle
  rcases lt_or_eq_of_le hle with hlt | rfl
  · simp [assocSign_neg hlt] at hx
  · simp at hx

private lemma neg_of_assocSign_neg {x : ℝ} (hx : assocSign x = .neg) : x < 0 := by
  by_contra hge
  rw [not_lt] at hge
  rcases lt_or_eq_of_le hge with hgt | rfl
  · simp [assocSign_pos hgt] at hx
  · simp at hx

/-- 4-tuple of MFI signs `(I_{01}, I_{02}, I_{12}, I_{012})` for a 3-variable Boolean PMF. -/
def mfiSignTuple (P : PMF (Fin 3 → Bool)) : AssocSign × AssocSign × AssocSign × AssocSign :=
  (assocSign (mfi P {0, 1}), assocSign (mfi P {0, 2}),
    assocSign (mfi P {1, 2}), assocSign (mfi P {0, 1, 2}))

/-- MFI sign tuple of causal scenario `s` at orphan parameter `p` and noise variance `v`. -/
def mfiSignPattern (s : CausalScenario) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (v : ℝ≥0) :
    AssocSign × AssocSign × AssocSign × AssocSign :=
  mfiSignTuple (scenarioPMF s p hp0 hp1 v)

private lemma log_odds_pos {v : ℝ≥0} (hv : v ≠ 0) :
    0 < Real.log (gaussianUpperTail v (-1 / 2) / (1 - gaussianUpperTail v (-1 / 2))) := by
  have hhalf := gaussianUpperTail_half_lt hv
  have hlt := (gaussianUpperTail_pos_and_lt_one hv (-1 / 2)).2
  refine Real.log_pos ?_
  rw [one_lt_div (sub_pos.mpr hlt)]
  linarith

private lemma log_berkson_neg {v : ℝ≥0} (hv : v ≠ 0) :
    Real.log (4 * gaussianUpperTail v (-1 / 2) * (1 - gaussianUpperTail v (-1 / 2))) < 0 := by
  set θ := gaussianUpperTail v (-1 / 2)
  have hhalf : 1 / 2 < θ := gaussianUpperTail_half_lt hv
  have hlt : θ < 1 := (gaussianUpperTail_pos_and_lt_one hv (-1 / 2)).2
  have hpos : 0 < 4 * θ * (1 - θ) := by positivity
  have hlt1 : 4 * θ * (1 - θ) < 1 := by
    have hsq : 0 < (2 * θ - 1) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  exact Real.log_neg hpos hlt1

private lemma log_four_sq_pos {v : ℝ≥0} (hv : v ≠ 0) :
    0 < Real.log (4 * gaussianUpperTail v (-1 / 2) ^ 2) := by
  have hhalf := gaussianUpperTail_half_lt hv
  refine Real.log_pos ?_
  nlinarith

/-- Berkson's paradox negative 2-point MFI `mfi P {0, 1} < 0` in `CausalScenario.addCollider`. -/
theorem mfi_addCollider_01_neg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {v : ℝ≥0} (hv : v ≠ 0) :
    mfi (scenarioPMF .addCollider p hp0 hp1 v) {0, 1} < 0 := by
  have h := congrArg Prod.fst (mfi_scenario_addCollider hp0 hp1 hv)
  dsimp only at h
  rw [h]
  exact log_berkson_neg hv

/-- Positive 3-point MFI `0 < mfi P {0, 1, 2}` in `CausalScenario.multCollider`. -/
theorem mfi_multCollider_012_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {v : ℝ≥0} (hv : v ≠ 0) :
    0 < mfi (scenarioPMF .multCollider p hp0 hp1 v) {0, 1, 2} := by
  have h := congrArg (fun t ↦ t.2.2.2) (mfi_scenario_multCollider hp0 hp1 hv)
  dsimp only at h
  rw [h]
  linarith [log_odds_pos hv]

/-- Exact MFI sign classification across all six causal scenarios for `v ≠ 0`. -/
theorem mfiSignPattern_eq (s : CausalScenario) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {v : ℝ≥0} (hv : v ≠ 0) :
    mfiSignPattern s p hp0 hp1 v =
      match s with
      | .chain => (.pos, .zero, .pos, .zero)
      | .fork => (.pos, .pos, .zero, .zero)
      | .addCollider => (.neg, .pos, .pos, .zero)
      | .multCollider => (.neg, .zero, .zero, .pos)
      | .addColliderChain => (.pos, .pos, .pos, .zero)
      | .multColliderChain => (.pos, .zero, .zero, .pos) := by
  have hL : 0 < Real.log (gaussianUpperTail v (-1 / 2) / (1 - gaussianUpperTail v (-1 / 2))) :=
    log_odds_pos hv
  have h2L : 0 < 2 * Real.log (gaussianUpperTail v (-1 / 2) /
      (1 - gaussianUpperTail v (-1 / 2))) := by linarith
  have hnegL : -Real.log (gaussianUpperTail v (-1 / 2) /
      (1 - gaussianUpperTail v (-1 / 2))) < 0 := by linarith
  have hB : Real.log (4 * gaussianUpperTail v (-1 / 2) *
      (1 - gaussianUpperTail v (-1 / 2))) < 0 := log_berkson_neg hv
  have h4 : 0 < Real.log (4 * gaussianUpperTail v (-1 / 2) ^ 2) := log_four_sq_pos hv
  have haddL : 0 < Real.log (gaussianUpperTail v (-1 / 2) /
      (1 - gaussianUpperTail v (-1 / 2))) +
      Real.log (4 * gaussianUpperTail v (-1 / 2) ^ 2) := by linarith
  have htup := scenario_mfi_tuple_aux s hp0 hp1 hv
  dsimp only at htup
  have e1 := congrArg Prod.fst htup
  have e2 := congrArg (fun t ↦ t.2.1) htup
  have e3 := congrArg (fun t ↦ t.2.2.1) htup
  have e4 := congrArg (fun t ↦ t.2.2.2) htup
  cases s <;> dsimp only at e1 e2 e3 e4 <;>
    rw [mfiSignPattern, mfiSignTuple, e1, e2, e3, e4]
  · rw [assocSign_pos h2L, assocSign_zero]
  · rw [assocSign_pos h2L, assocSign_zero]
  · rw [assocSign_neg hB, assocSign_pos hL, assocSign_zero]
  · rw [assocSign_neg hnegL, assocSign_zero, assocSign_pos h2L]
  · rw [assocSign_pos haddL, assocSign_pos hL, assocSign_zero]
  · rw [assocSign_pos hL, assocSign_zero, assocSign_pos h2L]

/-- **6-way separation by MFIs**: for every `p ∈ (0, 1)` and nonzero Gaussian variance `v ≠ 0`,
the 4-tuple of MFI signs `(I_{01}, I_{02}, I_{12}, I_{012})` is injective across all six causal
DAG scenarios. -/
theorem scenario_mfiSignPattern_injective {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {v : ℝ≥0} (hv : v ≠ 0) :
    Function.Injective (fun s : CausalScenario ↦ mfiSignPattern s p hp0 hp1 v) := by
  intro s₁ s₂ h
  dsimp only at h
  rw [mfiSignPattern_eq s₁ hp0 hp1 hv, mfiSignPattern_eq s₂ hp0 hp1 hv] at h
  cases s₁ <;> cases s₂ <;> first | rfl | cases h

/-- All six causal DAG scenarios produce distinct MFI sign tuples (`card = 6`). -/
theorem card_image_mfiSignPattern {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {v : ℝ≥0} (hv : v ≠ 0) :
    (Finset.univ.image (fun s : CausalScenario ↦ mfiSignPattern s p hp0 hp1 v)).card = 6 := by
  rw [Finset.card_image_of_injective _ (scenario_mfiSignPattern_injective hp0 hp1 hv),
    Finset.card_univ]
  rfl

end ClosedFormMFIs

/-! ### 4. Causal graphs, correlation, partial correlation, and mutual information -/

section ComparisonWithOtherMetrics

/-- Directed edge set `(parent, child) ∈ Fin 3 × Fin 3` of each causal DAG scenario. -/
def dagEdges : CausalScenario → Finset (Fin 3 × Fin 3)
  | .chain => {(0, 1), (1, 2)}
  | .fork => {(0, 1), (0, 2)}
  | .addCollider => {(0, 2), (1, 2)}
  | .multCollider => {(0, 2), (1, 2)}
  | .addColliderChain => {(0, 1), (0, 2), (1, 2)}
  | .multColliderChain => {(0, 1), (0, 2), (1, 2)}

/-- Additive and multiplicative colliders share the same underlying DAG. -/
theorem dagEdges_addCollider_eq_multCollider :
    dagEdges .addCollider = dagEdges .multCollider := rfl

/-- Additive and multiplicative collider-chains share the same underlying DAG. -/
theorem dagEdges_addColliderChain_eq_multColliderChain :
    dagEdges .addColliderChain = dagEdges .multColliderChain := rfl

/-- The six causal dynamics inhabit only four distinct causal DAGs. -/
theorem card_image_dagEdges : (Finset.univ.image dagEdges).card = 4 := by decide

/-- Real indicator `1[b = true]` of a Boolean variable. -/
def boolInd (b : Bool) : ℝ := if b then 1 else 0

/-- Expectation `E_P[X_i]` of coordinate `i : Fin 3` under `P : PMF (Fin 3 → Bool)`. -/
def boolExpect (P : PMF (Fin 3 → Bool)) (i : Fin 3) : ℝ :=
  ∑ x : Fin 3 → Bool, (P x).toReal * boolInd (x i)

/-- Pairwise product expectation `E_P[X_i X_j]` under `P : PMF (Fin 3 → Bool)`. -/
def boolProdExpect (P : PMF (Fin 3 → Bool)) (i j : Fin 3) : ℝ :=
  ∑ x : Fin 3 → Bool, (P x).toReal * boolInd (x i) * boolInd (x j)

/-- Covariance `Cov_P(X_i, X_j) = E_P[X_i X_j] - E_P[X_i] E_P[X_j]`. -/
def boolCov (P : PMF (Fin 3 → Bool)) (i j : Fin 3) : ℝ :=
  boolProdExpect P i j - boolExpect P i * boolExpect P j

private lemma boolCov_symm (P : PMF (Fin 3 → Bool)) (i j : Fin 3) :
    boolCov P i j = boolCov P j i := by
  rw [boolCov, boolCov, boolProdExpect, boolProdExpect, mul_comm (boolExpect P i)]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- Unnormalized partial covariance numerator
`Cov_P(X_i, X_j) * Cov_P(X_k, X_k) - Cov_P(X_i, X_k) * Cov_P(X_j, X_k)` for `(X_i, X_j)`
given `X_k`, which shares the exact sign of the partial correlation `ρ_{ij · k}`. -/
def boolPartialCovNumer (P : PMF (Fin 3 → Bool)) (i j k : Fin 3) : ℝ :=
  boolCov P i j * boolCov P k k - boolCov P i k * boolCov P j k

/-- Pairwise covariance sign triple `(Cov(0, 1), Cov(0, 2), Cov(1, 2))`. -/
def covSignTuple (P : PMF (Fin 3 → Bool)) : AssocSign × AssocSign × AssocSign :=
  (assocSign (boolCov P 0 1), assocSign (boolCov P 0 2), assocSign (boolCov P 1 2))

/-- Pairwise partial-covariance sign triple `(01·2, 02·1, 12·0)`. -/
def partialCovSignTuple (P : PMF (Fin 3 → Bool)) : AssocSign × AssocSign × AssocSign :=
  (assocSign (boolPartialCovNumer P 0 1 2), assocSign (boolPartialCovNumer P 0 2 1),
    assocSign (boolPartialCovNumer P 1 2 0))

/-- Pairwise mutual-information sign triple `(MI(0, 1), MI(0, 2), MI(1, 2))`. -/
def pairwiseMISignTuple (P : PMF (Fin 3 → Bool)) : AssocSign × AssocSign × AssocSign :=
  (assocSign (higherMutualInfo P.toMeasure {0, 1}),
    assocSign (higherMutualInfo P.toMeasure {0, 2}),
    assocSign (higherMutualInfo P.toMeasure {1, 2}))

/-- Full 4-component mutual-information sign tuple `(MI(0, 1), MI(0, 2), MI(1, 2), MI(0, 1, 2))`. -/
def miSignTuple (P : PMF (Fin 3 → Bool)) : AssocSign × AssocSign × AssocSign × AssocSign :=
  (assocSign (higherMutualInfo P.toMeasure {0, 1}),
    assocSign (higherMutualInfo P.toMeasure {0, 2}),
    assocSign (higherMutualInfo P.toMeasure {1, 2}),
    assocSign (higherMutualInfo P.toMeasure {0, 1, 2}))

private lemma boolExpect_eq_sum (P : PMF (Fin 3 → Bool)) (i : Fin 3) :
    boolExpect P i = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
      if (![a, b, c] : Fin 3 → Bool) i then (P ![a, b, c]).toReal else 0 := by
  rw [boolExpect, sum_fin3_bool]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  cases (![a, b, c] : Fin 3 → Bool) i <;> simp [boolInd]

private lemma boolProdExpect_eq_sum (P : PMF (Fin 3 → Bool)) (i j : Fin 3) :
    boolProdExpect P i j = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
      if (![a, b, c] : Fin 3 → Bool) i && (![a, b, c] : Fin 3 → Bool) j
      then (P ![a, b, c]).toReal else 0 := by
  rw [boolProdExpect, sum_fin3_bool]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  cases (![a, b, c] : Fin 3 → Bool) i <;> cases (![a, b, c] : Fin 3 → Bool) j <;> simp [boolInd]

private lemma prod3_eq {α β γ : Type*} {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ}
    (h : (a₁, b₁, c₁) = (a₂, b₂, c₂)) : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ :=
  ⟨congrArg Prod.fst h, congrArg (fun t ↦ t.2.1) h, congrArg (fun t ↦ t.2.2) h⟩

private lemma scenario_half_cov_tuple (s : CausalScenario) {v : ℝ≥0} (hv : v ≠ 0) :
    let P := scenarioPMF s (1 / 2) (by norm_num) (by norm_num) v
    let δ := gaussianUpperTail v (-1 / 2) - 1 / 2
    (boolCov P 0 1, boolCov P 0 2, boolCov P 1 2) =
      match s with
      | .chain => (δ / 2, δ ^ 2, δ / 2)
      | .fork => (δ / 2, δ / 2, δ ^ 2)
      | .addCollider => (0, δ / 4, δ / 4)
      | .multCollider => (0, δ / 4, δ / 4)
      | .addColliderChain => (δ / 2, δ / 4 + δ ^ 2 / 2, δ / 4 + δ ^ 2 / 2)
      | .multColliderChain => (δ / 2, δ / 4 + δ ^ 2 / 2, δ / 4 + δ ^ 2 / 2) := by
  intro P δ
  cases s <;>
    simp only [P, δ, boolCov, boolProdExpect_eq_sum, boolExpect_eq_sum, Fintype.sum_bool,
      scenarioPMF_apply_toReal, scenarioWeight, bernoulliWeight,
      thresholdWeight_boolReal_eq hv, thresholdWeight_add_eq hv, thresholdWeight_mul_eq hv,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte,
      Bool.true_eq_false, Bool.false_eq_true, Bool.and_self, Bool.and_false, Bool.false_and] <;>
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private lemma scenario_half_var_tuple (s : CausalScenario) {v : ℝ≥0} (hv : v ≠ 0) :
    let P := scenarioPMF s (1 / 2) (by norm_num) (by norm_num) v
    let δ := gaussianUpperTail v (-1 / 2) - 1 / 2
    (boolCov P 0 0, boolCov P 1 1, boolCov P 2 2) =
      match s with
      | .chain => (1 / 4, 1 / 4, 1 / 4)
      | .fork => (1 / 4, 1 / 4, 1 / 4)
      | .addCollider => (1 / 4, 1 / 4, 1 / 4)
      | .multCollider => (1 / 4, 1 / 4, 1 / 4 - δ ^ 2 / 4)
      | .addColliderChain => (1 / 4, 1 / 4, 1 / 4)
      | .multColliderChain => (1 / 4, 1 / 4, 1 / 4 - δ ^ 2 * (1 - 2 * δ) ^ 2 / 4) := by
  intro P δ
  cases s <;>
    simp only [P, δ, boolCov, boolProdExpect_eq_sum, boolExpect_eq_sum, Fintype.sum_bool,
      scenarioPMF_apply_toReal, scenarioWeight, bernoulliWeight,
      thresholdWeight_boolReal_eq hv, thresholdWeight_add_eq hv, thresholdWeight_mul_eq hv,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte,
      Bool.true_eq_false, Bool.false_eq_true, Bool.and_self, Bool.and_false, Bool.false_and] <;>
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Exact Pearson covariance sign classification at `p = 1 / 2` across all six scenarios:
only two patterns (`(+, +, +)` and `(0, +, +)`) arise. -/
theorem covSignTuple_eq (s : CausalScenario) {v : ℝ≥0} (hv : v ≠ 0) :
    covSignTuple (scenarioPMF s (1 / 2) (by norm_num) (by norm_num) v) =
      match s with
      | .chain => (.pos, .pos, .pos)
      | .fork => (.pos, .pos, .pos)
      | .addCollider => (.zero, .pos, .pos)
      | .multCollider => (.zero, .pos, .pos)
      | .addColliderChain => (.pos, .pos, .pos)
      | .multColliderChain => (.pos, .pos, .pos) := by
  set δ := gaussianUpperTail v (-1 / 2) - 1 / 2
  have hδ : 0 < δ := sub_pos.mpr (gaussianUpperTail_half_lt hv)
  have hδ_eq : gaussianUpperTail v (-1 / 2) - 1 / 2 = δ := rfl
  have hcov := scenario_half_cov_tuple s hv
  dsimp only at hcov
  obtain ⟨e1, e2, e3⟩ := prod3_eq hcov
  have hp1 : 0 < δ / 2 := by positivity
  have hp2 : 0 < δ ^ 2 := by positivity
  have hp3 : 0 < δ / 4 := by positivity
  have hp4 : 0 < δ / 4 + δ ^ 2 / 2 := by positivity
  cases s <;> dsimp only at e1 e2 e3 <;> rw [covSignTuple, e1, e2, e3, hδ_eq]
  · rw [assocSign_pos hp1, assocSign_pos hp2]
  · rw [assocSign_pos hp1, assocSign_pos hp2]
  · rw [assocSign_zero, assocSign_pos hp3]
  · rw [assocSign_zero, assocSign_pos hp3]
  · rw [assocSign_pos hp1, assocSign_pos hp4]
  · rw [assocSign_pos hp1, assocSign_pos hp4]

/-- Pearson covariance collapses to only two distinct sign patterns at `p = 1 / 2`. -/
theorem card_image_covSignTuple {v : ℝ≥0} (hv : v ≠ 0) :
    (Finset.univ.image
      (fun s : CausalScenario ↦
        covSignTuple (scenarioPMF s (1 / 2) (by norm_num) (by norm_num) v))).card = 2 := by
  have himg : Finset.univ.image
      (fun s : CausalScenario ↦
        covSignTuple (scenarioPMF s (1 / 2) (by norm_num) (by norm_num) v)) =
      {(.pos, .pos, .pos), (.zero, .pos, .pos)} := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨s, rfl⟩
      rw [covSignTuple_eq s hv]
      cases s <;> simp
    · rintro (rfl | rfl)
      · exact ⟨.chain, covSignTuple_eq .chain hv⟩
      · exact ⟨.addCollider, covSignTuple_eq .addCollider hv⟩
  rw [himg]
  decide

/-- Exact partial-covariance sign classification at `p = 1 / 2` across all six scenarios:
the six dynamics collapse to four distinct sign triples. -/
theorem partialCovSignTuple_eq (s : CausalScenario) {v : ℝ≥0} (hv : v ≠ 0) :
    partialCovSignTuple (scenarioPMF s (1 / 2) (by norm_num) (by norm_num) v) =
      match s with
      | .chain => (.pos, .zero, .pos)
      | .fork => (.pos, .pos, .zero)
      | .addCollider => (.neg, .pos, .pos)
      | .multCollider => (.neg, .pos, .pos)
      | .addColliderChain => (.pos, .pos, .pos)
      | .multColliderChain => (.pos, .pos, .pos) := by
  set P := scenarioPMF s (1 / 2) (by norm_num) (by norm_num) v
  set δ := gaussianUpperTail v (-1 / 2) - 1 / 2
  have hδ_eq : gaussianUpperTail v (-1 / 2) - 1 / 2 = δ := rfl
  have hδ0 : 0 < δ := sub_pos.mpr (gaussianUpperTail_half_lt hv)
  have hδ1 : δ < 1 / 2 := by
    dsimp [δ]
    linarith [(gaussianUpperTail_pos_and_lt_one hv (-1 / 2)).2]
  have h12δ : 0 < 1 - 2 * δ := by linarith
  have hp_chain2 : 0 < (δ / 4 + δ ^ 2 / 2) * (1 / 4) - δ / 2 * (δ / 4 + δ ^ 2 / 2) := by
    have hfac : (δ / 4 + δ ^ 2 / 2) * (1 / 4) - δ / 2 * (δ / 4 + δ ^ 2 / 2) =
        δ * (1 - 2 * δ) * (1 + 2 * δ) / 16 := by ring
    rw [hfac]
    positivity
  have hcov := scenario_half_cov_tuple s hv
  have hvar := scenario_half_var_tuple s hv
  dsimp only at hcov hvar
  obtain ⟨c01, c02, c12⟩ := prod3_eq hcov
  obtain ⟨v0, v1, v2⟩ := prod3_eq hvar
  cases s <;> dsimp only at c01 c02 c12 v0 v1 v2 <;>
    rw [partialCovSignTuple, boolPartialCovNumer, boolPartialCovNumer, boolPartialCovNumer,
      boolCov_symm P 2 0, boolCov_symm P 2 1, boolCov_symm P 1 0,
      c01, c02, c12, v0, v1, v2, hδ_eq]
  · have hpos1 : 0 < δ / 2 * (1 / 4) - δ ^ 2 * (δ / 2) := by nlinarith
    have hpos2 : 0 < δ / 2 * (1 / 4) - δ / 2 * δ ^ 2 := by nlinarith
    have hz : δ ^ 2 * (1 / 4) - δ / 2 * (δ / 2) = 0 := by ring
    rw [assocSign_pos hpos1, hz, assocSign_zero, assocSign_pos hpos2]
  · have hpos : 0 < δ / 2 * (1 / 4) - δ / 2 * δ ^ 2 := by nlinarith
    have hz : δ ^ 2 * (1 / 4) - δ / 2 * (δ / 2) = 0 := by ring
    rw [assocSign_pos hpos, hz, assocSign_zero]
  · have hneg : (0 : ℝ) * (1 / 4) - δ / 4 * (δ / 4) < 0 := by nlinarith
    have hpos : 0 < δ / 4 * (1 / 4) - (0 : ℝ) * (δ / 4) := by nlinarith
    rw [assocSign_neg hneg, assocSign_pos hpos]
  · have hneg : (0 : ℝ) * (1 / 4 - δ ^ 2 / 4) - δ / 4 * (δ / 4) < 0 := by nlinarith
    have hpos : 0 < δ / 4 * (1 / 4) - (0 : ℝ) * (δ / 4) := by nlinarith
    rw [assocSign_neg hneg, assocSign_pos hpos]
  · have hp1 : 0 < δ / 2 * (1 / 4) - (δ / 4 + δ ^ 2 / 2) * (δ / 4 + δ ^ 2 / 2) := by
      have hfac : δ / 2 * (1 / 4) - (δ / 4 + δ ^ 2 / 2) * (δ / 4 + δ ^ 2 / 2) =
          δ * (2 - δ * (1 + 2 * δ) ^ 2) / 16 := by ring
      have hlt2 : 0 < 2 - δ * (1 + 2 * δ) ^ 2 := by nlinarith
      rw [hfac]
      positivity
    rw [assocSign_pos hp1, assocSign_pos hp_chain2]
  · have hp1 : 0 < δ / 2 * (1 / 4 - δ ^ 2 * (1 - 2 * δ) ^ 2 / 4) -
        (δ / 4 + δ ^ 2 / 2) * (δ / 4 + δ ^ 2 / 2) := by
      set u : ℝ := 1 - 2 * δ
      have hu0 : 0 < u := h12δ
      have hu1 : u < 1 := by dsimp [u]; linarith
      have hfac : δ / 2 * (1 / 4 - δ ^ 2 * (1 - 2 * δ) ^ 2 / 4) -
          (δ / 4 + δ ^ 2 / 2) * (δ / 4 + δ ^ 2 / 2) =
          δ * u * (2 + 6 * (1 - u) + u ^ 2 * (3 - u)) / 32 := by
        dsimp [u]; ring
      have hpoly : 0 < 2 + 6 * (1 - u) + u ^ 2 * (3 - u) := by nlinarith
      rw [hfac]
      positivity
    rw [assocSign_pos hp1, assocSign_pos hp_chain2]

/-- Partial correlation numerator sign collision on additive vs multiplicative colliders
at `p = 1 / 2`: both are `< 0` on `(0, 1 | 2)` and `> 0` on `(0, 2 | 1)` and `(1, 2 | 0)`. -/
theorem collider_partialCov_collision {v : ℝ≥0} (hv : v ≠ 0) :
    let P_add := scenarioPMF .addCollider (1 / 2) (by norm_num) (by norm_num) v
    let P_mult := scenarioPMF .multCollider (1 / 2) (by norm_num) (by norm_num) v
    boolPartialCovNumer P_add 0 1 2 < 0 ∧
      0 < boolPartialCovNumer P_add 0 2 1 ∧
      0 < boolPartialCovNumer P_add 1 2 0 ∧
      boolPartialCovNumer P_mult 0 1 2 < 0 ∧
      0 < boolPartialCovNumer P_mult 0 2 1 ∧
      0 < boolPartialCovNumer P_mult 1 2 0 ∧
      partialCovSignTuple P_add = partialCovSignTuple P_mult := by
  have h1 := partialCovSignTuple_eq .addCollider hv
  have h2 := partialCovSignTuple_eq .multCollider hv
  exact ⟨neg_of_assocSign_neg (congrArg Prod.fst h1),
    pos_of_assocSign_pos (congrArg (fun t ↦ t.2.1) h1),
    pos_of_assocSign_pos (congrArg (fun t ↦ t.2.2) h1),
    neg_of_assocSign_neg (congrArg Prod.fst h2),
    pos_of_assocSign_pos (congrArg (fun t ↦ t.2.1) h2),
    pos_of_assocSign_pos (congrArg (fun t ↦ t.2.2) h2),
    h1.trans h2.symm⟩

/-- Partial correlation numerator sign collision on additive vs multiplicative collider-chains
at `p = 1 / 2`: all three pairs are strictly positive (`> 0`) for every `v ≠ 0` (and in
particular whenever `gaussianUpperTail v (-1 / 2) > 3 / 4`). -/
theorem colliderChain_partialCov_collision {v : ℝ≥0} (hv : v ≠ 0) :
    let P_add := scenarioPMF .addColliderChain (1 / 2) (by norm_num) (by norm_num) v
    let P_mult := scenarioPMF .multColliderChain (1 / 2) (by norm_num) (by norm_num) v
    0 < boolPartialCovNumer P_add 0 1 2 ∧
      0 < boolPartialCovNumer P_add 0 2 1 ∧
      0 < boolPartialCovNumer P_add 1 2 0 ∧
      0 < boolPartialCovNumer P_mult 0 1 2 ∧
      0 < boolPartialCovNumer P_mult 0 2 1 ∧
      0 < boolPartialCovNumer P_mult 1 2 0 ∧
      partialCovSignTuple P_add = partialCovSignTuple P_mult := by
  have h1 := partialCovSignTuple_eq .addColliderChain hv
  have h2 := partialCovSignTuple_eq .multColliderChain hv
  exact ⟨pos_of_assocSign_pos (congrArg Prod.fst h1),
    pos_of_assocSign_pos (congrArg (fun t ↦ t.2.1) h1),
    pos_of_assocSign_pos (congrArg (fun t ↦ t.2.2) h1),
    pos_of_assocSign_pos (congrArg Prod.fst h2),
    pos_of_assocSign_pos (congrArg (fun t ↦ t.2.1) h2),
    pos_of_assocSign_pos (congrArg (fun t ↦ t.2.2) h2),
    h1.trans h2.symm⟩

/-- Partial correlation sign tuples take only four distinct values across all six scenarios. -/
theorem card_image_partialCovSignTuple {v : ℝ≥0} (hv : v ≠ 0) :
    (Finset.univ.image
      (fun s : CausalScenario ↦
        partialCovSignTuple (scenarioPMF s (1 / 2) (by norm_num) (by norm_num) v))).card = 4 := by
  have himg : Finset.univ.image
      (fun s : CausalScenario ↦
        partialCovSignTuple (scenarioPMF s (1 / 2) (by norm_num) (by norm_num) v)) =
      {(.pos, .zero, .pos), (.pos, .pos, .zero), (.neg, .pos, .pos), (.pos, .pos, .pos)} := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨s, rfl⟩
      rw [partialCovSignTuple_eq s hv]
      cases s <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨.chain, partialCovSignTuple_eq .chain hv⟩
      · exact ⟨.fork, partialCovSignTuple_eq .fork hv⟩
      · exact ⟨.addCollider, partialCovSignTuple_eq .addCollider hv⟩
      · exact ⟨.addColliderChain, partialCovSignTuple_eq .addColliderChain hv⟩
  rw [himg]
  decide

private lemma pmf_map_singleton_real {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    [DecidableEq β] (P : PMF (Fin 3 → Bool)) (f : (Fin 3 → Bool) → β)
    (hf : Measurable f) (y : β) :
    (P.toMeasure.map f).real {y} =
      ∑ x : Fin 3 → Bool, if f x = y then (P x).toReal else 0 := by
  rw [Measure.real, Measure.map_apply hf (measurableSet_singleton y)]
  have hpre : f ⁻¹' {y} =
      ((Finset.univ.filter fun x : Fin 3 → Bool ↦ f x = y :
        Finset (Fin 3 → Bool)) : Set (Fin 3 → Bool)) := by
    ext x; simp
  rw [hpre, ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : f x = y <;> simp [hx]

private lemma pmf_map_pair_singleton_real (P : PMF (Fin 3 → Bool)) (i j : Fin 3) (u v : Bool) :
    (P.toMeasure.map (fun x : Fin 3 → Bool ↦ (x i, x j))).real {(u, v)} =
      ∑ x : Fin 3 → Bool, if x i = u ∧ x j = v then (P x).toReal else 0 := by
  simpa [Prod.mk.injEq] using pmf_map_singleton_real P (fun x : Fin 3 → Bool ↦ (x i, x j))
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (u, v)

private lemma pmf_map_coord_singleton_real (P : PMF (Fin 3 → Bool)) (i : Fin 3) (u : Bool) :
    (P.toMeasure.map (fun x : Fin 3 → Bool ↦ x i)).real {u} =
      ∑ x : Fin 3 → Bool, if x i = u then (P x).toReal else 0 :=
  pmf_map_singleton_real P (fun x : Fin 3 → Bool ↦ x i) (measurable_pi_apply i) u

private lemma pmf_measureReal_filter (P : PMF (Fin 3 → Bool)) (p : (Fin 3 → Bool) → Bool) :
    P.toMeasure.real {x : Fin 3 → Bool | p x = true} =
      ∑ x : Fin 3 → Bool, if p x = true then (P x).toReal else 0 := by
  have h := pmf_map_singleton_real P p Measurable.of_discrete true
  rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton true)] at h
  exact h

/-- Nonzero covariance implies strictly positive pairwise mutual information. -/
theorem higherMutualInfo_pair_pos_of_boolCov_ne_zero (P : PMF (Fin 3 → Bool))
    {i j : Fin 3} (hij : i ≠ j) (hcov : boolCov P i j ≠ 0) :
    0 < higherMutualInfo P.toMeasure {i, j} := by
  rw [higherMutualInfo_pair_eq_toReal_mutualInfoRV P.toMeasure hij]
  refine ENNReal.toReal_pos (fun h0 ↦ hcov ?_)
    (InformationTheory.mutualInfoRV_ne_top_of_fintype _ _ _)
  rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfo_eq_zero_iff] at h0
  set ρ := P.toMeasure.map (fun x : Fin 3 → Bool ↦ (x i, x j))
  have h11 := congrArg (fun m : Measure (Bool × Bool) ↦ m.real {(true, true)}) h0
  have hfst : ρ.fst = P.toMeasure.map (fun x : Fin 3 → Bool ↦ x i) :=
    Measure.fst_map_prodMk₀ (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable
  have hsnd : ρ.snd = P.toMeasure.map (fun x : Fin 3 → Bool ↦ x j) :=
    Measure.snd_map_prodMk₀ (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable
  rw [show ({(true, true)} : Set (Bool × Bool)) = {true} ×ˢ {true} from
      Set.singleton_prod_singleton.symm] at h11
  simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, hfst, hsnd] at h11
  rw [Set.singleton_prod_singleton] at h11
  change (P.toMeasure.map (fun x : Fin 3 → Bool ↦ (x i, x j))).real {(true, true)} =
    (P.toMeasure.map (fun x : Fin 3 → Bool ↦ x i)).real {true} *
    (P.toMeasure.map (fun x : Fin 3 → Bool ↦ x j)).real {true} at h11
  rw [pmf_map_pair_singleton_real, pmf_map_coord_singleton_real,
    pmf_map_coord_singleton_real] at h11
  have hpe : boolProdExpect P i j =
      ∑ x : Fin 3 → Bool, if x i = true ∧ x j = true then (P x).toReal else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    cases x i <;> cases x j <;> simp [boolInd]
  have hei : boolExpect P i =
      ∑ x : Fin 3 → Bool, if x i = true then (P x).toReal else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    cases x i <;> simp [boolInd]
  have hej : boolExpect P j =
      ∑ x : Fin 3 → Bool, if x j = true then (P x).toReal else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    cases x j <;> simp [boolInd]
  rw [boolCov, hpe, hei, hej, h11, sub_self]

/-- Product factorization of the 2-variable marginal implies vanishing pairwise mutual
information. -/
theorem higherMutualInfo_pair_eq_zero_of_factor (P : PMF (Fin 3 → Bool))
    {i j : Fin 3} (hij : i ≠ j)
    (hfac : ∀ u v : Bool,
      (∑ x : Fin 3 → Bool, if x i = u ∧ x j = v then (P x).toReal else 0) =
        (∑ x : Fin 3 → Bool, if x i = u then (P x).toReal else 0) *
        (∑ x : Fin 3 → Bool, if x j = v then (P x).toReal else 0)) :
    higherMutualInfo P.toMeasure {i, j} = 0 := by
  rw [higherMutualInfo_pair_eq_toReal_mutualInfoRV P.toMeasure hij,
    InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfo_eq_zero_iff.2 ?_,
    ENNReal.toReal_zero]
  set ρ := P.toMeasure.map (fun x : Fin 3 → Bool ↦ (x i, x j))
  have hfst : ρ.fst = P.toMeasure.map (fun x : Fin 3 → Bool ↦ x i) :=
    Measure.fst_map_prodMk₀ (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable
  have hsnd : ρ.snd = P.toMeasure.map (fun x : Fin 3 → Bool ↦ x j) :=
    Measure.snd_map_prodMk₀ (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable
  refine Measure.ext_of_singleton fun ⟨u, v⟩ ↦ ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  change ρ.real {(u, v)} = (ρ.fst.prod ρ.snd).real {(u, v)}
  rw [show ({(u, v)} : Set (Bool × Bool)) = {u} ×ˢ {v} from Set.singleton_prod_singleton.symm]
  simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, hfst, hsnd]
  rw [Set.singleton_prod_singleton]
  change (P.toMeasure.map (fun x : Fin 3 → Bool ↦ (x i, x j))).real {(u, v)} =
    (P.toMeasure.map (fun x : Fin 3 → Bool ↦ x i)).real {u} *
    (P.toMeasure.map (fun x : Fin 3 → Bool ↦ x j)).real {v}
  rw [pmf_map_pair_singleton_real, pmf_map_coord_singleton_real,
    pmf_map_coord_singleton_real, hfac u v]

private lemma higherMutualInfo_triple_neg_of_indep_pair (P : PMF (Fin 3 → Bool))
    (h01 : higherMutualInfo P.toMeasure {0, 1} = 0)
    (hnot_ci :
      (∑ x : Fin 3 → Bool, if x 0 = true ∧ x 1 = true ∧ x 2 = true then (P x).toReal else 0) *
        (∑ x : Fin 3 → Bool, if x 2 = true then (P x).toReal else 0) ≠
      (∑ x : Fin 3 → Bool, if x 0 = true ∧ x 2 = true then (P x).toReal else 0) *
        (∑ x : Fin 3 → Bool, if x 1 = true ∧ x 2 = true then (P x).toReal else 0)) :
    higherMutualInfo P.toMeasure {0, 1, 2} < 0 := by
  have hsub := higherMutualInfo_triple_eq_sub_condMutualInfoRVReal P.toMeasure
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
  rw [h01, zero_sub] at hsub
  have hnn : 0 ≤ InformationTheory.condMutualInfoRVReal (fun x : Fin 3 → Bool ↦ x 0)
      (fun x ↦ x 1) (fun x ↦ x 2) P.toMeasure :=
    InformationTheory.condMutualInfoRVReal_nonneg (measurable_pi_apply 0).aemeasurable
      (measurable_pi_apply 1).aemeasurable (measurable_pi_apply 2).aemeasurable
  have hne : InformationTheory.condMutualInfoRVReal (fun x : Fin 3 → Bool ↦ x 0)
      (fun x ↦ x 1) (fun x ↦ x 2) P.toMeasure ≠ 0 := by
    intro hcmi
    rw [InformationTheory.condMutualInfoRVReal_eq_zero_iff (P := P.toMeasure)
      (measurable_pi_apply 0).aemeasurable (measurable_pi_apply 1).aemeasurable
      (measurable_pi_apply 2).aemeasurable] at hcmi
    have htrue := hcmi true true true
    have s1 : (fun x : Fin 3 → Bool ↦ x 0) ⁻¹' {true} ∩
        ((fun x ↦ x 1) ⁻¹' {true} ∩ (fun x ↦ x 2) ⁻¹' {true}) =
        {x : Fin 3 → Bool | (x 0 && x 1 && x 2) = true} := by
      ext x; simp [and_assoc]
    have s2 : (fun x : Fin 3 → Bool ↦ x 2) ⁻¹' {true} =
        {x : Fin 3 → Bool | x 2 = true} := by ext x; simp
    have s3 : (fun x : Fin 3 → Bool ↦ x 0) ⁻¹' {true} ∩ (fun x ↦ x 2) ⁻¹' {true} =
        {x : Fin 3 → Bool | (x 0 && x 2) = true} := by ext x; simp
    have s4 : (fun x : Fin 3 → Bool ↦ x 1) ⁻¹' {true} ∩ (fun x ↦ x 2) ⁻¹' {true} =
        {x : Fin 3 → Bool | (x 1 && x 2) = true} := by ext x; simp
    rw [s1, s3, s4, s2, pmf_measureReal_filter, pmf_measureReal_filter,
      pmf_measureReal_filter, pmf_measureReal_filter] at htrue
    simp only [Bool.and_eq_true] at htrue
    exact hnot_ci htrue
  have hpos := lt_of_le_of_ne hnn (Ne.symm hne)
  linarith

private lemma collider_pair_01_mi_zero (s : CausalScenario)
    (hs : s = .addCollider ∨ s = .multCollider) {v : ℝ≥0} (hv : v ≠ 0) :
    higherMutualInfo (scenarioPMF s (1 / 2) (by norm_num) (by norm_num) v).toMeasure {0, 1} =
      0 := by
  refine higherMutualInfo_pair_eq_zero_of_factor _ (by decide) fun a b ↦ ?_
  simp_rw [sum_fin3_bool]
  rcases hs with rfl | rfl <;> cases a <;> cases b <;>
    simp [scenarioWeight, bernoulliWeight, thresholdWeight_add_eq hv, thresholdWeight_mul_eq hv] <;>
    ring

/-- **Mutual information collision on colliders**: at `p = 1 / 2` and any `v ≠ 0`, both
`.addCollider` and `.multCollider` have `higherMutualInfo P {0, 1} = 0`,
`0 < higherMutualInfo P {0, 2}`, `0 < higherMutualInfo P {1, 2}`, and strictly negative
3-way co-information `higherMutualInfo P {0, 1, 2} < 0` (matching Tables 6–7 and Figure 4). -/
theorem collider_mi_collision {v : ℝ≥0} (hv : v ≠ 0) :
    let P_add := scenarioPMF .addCollider (1 / 2) (by norm_num) (by norm_num) v
    let P_mult := scenarioPMF .multCollider (1 / 2) (by norm_num) (by norm_num) v
    higherMutualInfo P_add.toMeasure {0, 1} = 0 ∧
      0 < higherMutualInfo P_add.toMeasure {0, 2} ∧
      0 < higherMutualInfo P_add.toMeasure {1, 2} ∧
      higherMutualInfo P_add.toMeasure {0, 1, 2} < 0 ∧
      higherMutualInfo P_mult.toMeasure {0, 1} = 0 ∧
      0 < higherMutualInfo P_mult.toMeasure {0, 2} ∧
      0 < higherMutualInfo P_mult.toMeasure {1, 2} ∧
      higherMutualInfo P_mult.toMeasure {0, 1, 2} < 0 ∧
      miSignTuple P_add = miSignTuple P_mult := by
  set P_add := scenarioPMF .addCollider (1 / 2) (by norm_num) (by norm_num) v
  set P_mult := scenarioPMF .multCollider (1 / 2) (by norm_num) (by norm_num) v
  have hδ0 : 0 < gaussianUpperTail v (-1 / 2) - 1 / 2 :=
    sub_pos.mpr (gaussianUpperTail_half_lt hv)
  have hθ0 : (1 / 2 : ℝ) < gaussianUpperTail v (-1 / 2) := gaussianUpperTail_half_lt hv
  have hθ1 : gaussianUpperTail v (-1 / 2) < 1 :=
    (gaussianUpperTail_pos_and_lt_one hv (-1 / 2)).2
  have ha01 : higherMutualInfo P_add.toMeasure {0, 1} = 0 :=
    collider_pair_01_mi_zero .addCollider (Or.inl rfl) hv
  have hm01 : higherMutualInfo P_mult.toMeasure {0, 1} = 0 :=
    collider_pair_01_mi_zero .multCollider (Or.inr rfl) hv
  have ha_cov := scenario_half_cov_tuple .addCollider hv
  have hm_cov := scenario_half_cov_tuple .multCollider hv
  dsimp only at ha_cov hm_cov
  obtain ⟨_, ha_c02, ha_c12⟩ := prod3_eq ha_cov
  obtain ⟨_, hm_c02, hm_c12⟩ := prod3_eq hm_cov
  have ha02 : 0 < higherMutualInfo P_add.toMeasure {0, 2} :=
    higherMutualInfo_pair_pos_of_boolCov_ne_zero P_add (by decide) (by rw [ha_c02]; positivity)
  have ha12 : 0 < higherMutualInfo P_add.toMeasure {1, 2} :=
    higherMutualInfo_pair_pos_of_boolCov_ne_zero P_add (by decide) (by rw [ha_c12]; positivity)
  have hm02 : 0 < higherMutualInfo P_mult.toMeasure {0, 2} :=
    higherMutualInfo_pair_pos_of_boolCov_ne_zero P_mult (by decide) (by rw [hm_c02]; positivity)
  have hm12 : 0 < higherMutualInfo P_mult.toMeasure {1, 2} :=
    higherMutualInfo_pair_pos_of_boolCov_ne_zero P_mult (by decide) (by rw [hm_c12]; positivity)
  have ha012 : higherMutualInfo P_add.toMeasure {0, 1, 2} < 0 := by
    refine higherMutualInfo_triple_neg_of_indep_pair P_add ha01 ?_
    simp_rw [sum_fin3_bool]
    simp only [P_add, Fintype.sum_bool, scenarioPMF_apply_toReal, scenarioWeight, bernoulliWeight,
      thresholdWeight_add_eq hv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, and_true, and_false]
    intro heq
    have hdiff : (2 * gaussianUpperTail v (-1 / 2) - 1) ^ 2 = 0 := by linarith
    nlinarith
  have hm012 : higherMutualInfo P_mult.toMeasure {0, 1, 2} < 0 := by
    refine higherMutualInfo_triple_neg_of_indep_pair P_mult hm01 ?_
    simp_rw [sum_fin3_bool]
    simp only [P_mult, Fintype.sum_bool, scenarioPMF_apply_toReal, scenarioWeight, bernoulliWeight,
      thresholdWeight_mul_eq hv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, Bool.and_self, Bool.and_false,
      Bool.false_and, and_true, and_false]
    intro heq
    have hdiff : (1 - gaussianUpperTail v (-1 / 2)) * (2 * gaussianUpperTail v (-1 / 2) - 1) =
        0 := by linarith
    nlinarith
  refine ⟨ha01, ha02, ha12, ha012, hm01, hm02, hm12, hm012, ?_⟩
  simp only [miSignTuple, ha01, hm01, assocSign_zero, assocSign_pos ha02, assocSign_pos ha12,
    assocSign_neg ha012, assocSign_pos hm02, assocSign_pos hm12, assocSign_neg hm012]

/-- On the remaining four scenarios (`chain`, `fork`, `addColliderChain`, `multColliderChain`),
all three pairwise mutual informations are strictly positive (`> 0`) at `p = 1 / 2`. -/
theorem noncollider_pairwiseMI_pos (s : CausalScenario)
    (hs : s = .chain ∨ s = .fork ∨ s = .addColliderChain ∨ s = .multColliderChain)
    {v : ℝ≥0} (hv : v ≠ 0) :
    let P := scenarioPMF s (1 / 2) (by norm_num) (by norm_num) v
    0 < higherMutualInfo P.toMeasure {0, 1} ∧
      0 < higherMutualInfo P.toMeasure {0, 2} ∧
      0 < higherMutualInfo P.toMeasure {1, 2} := by
  have hδ0 : 0 < gaussianUpperTail v (-1 / 2) - 1 / 2 :=
    sub_pos.mpr (gaussianUpperTail_half_lt hv)
  have hcov := scenario_half_cov_tuple s hv
  dsimp only at hcov
  obtain ⟨c01, c02, c12⟩ := prod3_eq hcov
  rcases hs with rfl | rfl | rfl | rfl <;>
    refine ⟨higherMutualInfo_pair_pos_of_boolCov_ne_zero _ (by decide) (by rw [c01]; positivity),
      higherMutualInfo_pair_pos_of_boolCov_ne_zero _ (by decide) (by rw [c02]; positivity),
      higherMutualInfo_pair_pos_of_boolCov_ne_zero _ (by decide) (by rw [c12]; positivity)⟩

/-- Pairwise mutual information collapses to only two distinct sign triples at `p = 1 / 2`. -/
theorem card_image_pairwiseMISignTuple {v : ℝ≥0} (hv : v ≠ 0) :
    (Finset.univ.image
      (fun s : CausalScenario ↦
        pairwiseMISignTuple (scenarioPMF s (1 / 2) (by norm_num) (by norm_num) v))).card = 2 := by
  have hcol := collider_mi_collision hv
  dsimp only at hcol
  rcases hcol with ⟨ha01, ha02, ha12, _, hm01, hm02, hm12, _, _⟩
  have hnoncol : ∀ s, (s = .chain ∨ s = .fork ∨ s = .addColliderChain ∨ s = .multColliderChain) →
      pairwiseMISignTuple (scenarioPMF s (1 / 2) (by norm_num) (by norm_num) v) =
        (.pos, .pos, .pos) := by
    intro s hs
    rcases noncollider_pairwiseMI_pos s hs hv with ⟨h1, h2, h3⟩
    rw [pairwiseMISignTuple, assocSign_pos h1, assocSign_pos h2, assocSign_pos h3]
  have himg : Finset.univ.image
      (fun s : CausalScenario ↦
        pairwiseMISignTuple (scenarioPMF s (1 / 2) (by norm_num) (by norm_num) v)) =
      {(.pos, .pos, .pos), (.zero, .pos, .pos)} := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨s, rfl⟩
      cases s
      · exact Or.inl (hnoncol .chain (Or.inl rfl))
      · exact Or.inl (hnoncol .fork (Or.inr (Or.inl rfl)))
      · exact Or.inr (by rw [pairwiseMISignTuple, ha01, assocSign_zero,
          assocSign_pos ha02, assocSign_pos ha12])
      · exact Or.inr (by rw [pairwiseMISignTuple, hm01, assocSign_zero,
          assocSign_pos hm02, assocSign_pos hm12])
      · exact Or.inl (hnoncol .addColliderChain (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl (hnoncol .multColliderChain (Or.inr (Or.inr (Or.inr rfl))))
    · rintro (rfl | rfl)
      · exact ⟨.chain, hnoncol .chain (Or.inl rfl)⟩
      · exact ⟨.addCollider, by rw [pairwiseMISignTuple, ha01, assocSign_zero,
          assocSign_pos ha02, assocSign_pos ha12]⟩
  rw [himg]
  decide

/-- **Domain-authentic simulation witness (`p = 1 / 2`, `σ = 2 / 5`, `v = 4 / 25`)**:
witnesses non-vacuity of the Gaussian threshold-rounded causal DAG family at the paper's exact
simulation parameters (`p = 0.5, σ = 0.4`), confirming:
1. `(3 / 4 : ℝ) < gaussianUpperTail (4 / 25) (-1 / 2)` and strict positivity on all 8 states;
2. 6-way separation of all six dynamics by `mfiSignPattern`;
3. Berkson's paradox negative parental MFI `I_{01} < 0` on `.addCollider` and positive 3-point
   synergy `I_{012} > 0` on `.multCollider`;
4. Degeneracy of DAGs (`4`), covariances (`2`), partial covariances (`4`), and pairwise mutual
   informations (`2`, with negative 3-way co-information on both colliders). -/
theorem causalDAGs_simulation_witness :
    let p : ℝ := 1 / 2
    let hp0 : 0 < p := by norm_num
    let hp1 : p < 1 := by norm_num
    let v : ℝ≥0 := 4 / 25
    (3 / 4 : ℝ) < gaussianUpperTail v (-1 / 2) ∧
      (∀ s x, 0 < (scenarioPMF s p hp0 hp1 v x).toReal) ∧
      Function.Injective (fun s : CausalScenario ↦ mfiSignPattern s p hp0 hp1 v) ∧
      mfi (scenarioPMF .addCollider p hp0 hp1 v) {0, 1} < 0 ∧
      0 < mfi (scenarioPMF .multCollider p hp0 hp1 v) {0, 1, 2} ∧
      higherMutualInfo (scenarioPMF .addCollider p hp0 hp1 v).toMeasure {0, 1, 2} < 0 ∧
      higherMutualInfo (scenarioPMF .multCollider p hp0 hp1 v).toMeasure {0, 1, 2} < 0 ∧
      (Finset.univ.image dagEdges).card = 4 ∧
      (Finset.univ.image (fun s ↦ covSignTuple (scenarioPMF s p hp0 hp1 v))).card = 2 ∧
      (Finset.univ.image (fun s ↦ partialCovSignTuple (scenarioPMF s p hp0 hp1 v))).card = 4 ∧
      (Finset.univ.image (fun s ↦ pairwiseMISignTuple (scenarioPMF s p hp0 hp1 v))).card = 2 := by
  refine ⟨gaussianUpperTail_sim_gt_three_quarters,
    fun s x ↦ scenarioPMF_pos s (by norm_num) (by norm_num) (by norm_num) x,
    scenario_mfiSignPattern_injective (by norm_num) (by norm_num) (by norm_num),
    mfi_addCollider_01_neg (by norm_num) (by norm_num) (by norm_num),
    mfi_multCollider_012_pos (by norm_num) (by norm_num) (by norm_num),
    (collider_mi_collision (v := 4 / 25) (by norm_num)).2.2.2.1,
    (collider_mi_collision (v := 4 / 25) (by norm_num)).2.2.2.2.2.2.2.1,
    card_image_dagEdges,
    card_image_covSignTuple (v := 4 / 25) (by norm_num),
    card_image_partialCovSignTuple (v := 4 / 25) (by norm_num),
    card_image_pairwiseMISignTuple (v := 4 / 25) (by norm_num)⟩

end ComparisonWithOtherMetrics

end Papers.arxiv_2205_04440
