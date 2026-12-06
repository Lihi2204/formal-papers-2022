module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Allaart, Taylor Jones, "Box-counting
   dimension and differentiability of box-like statistically self-affine functions",
   arXiv:2208.00035v1, https://arxiv.org/abs/2208.00035v1, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126909. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2208_00035.BoxDimension
public import Papers.arxiv_2208_00035.Differentiability
public import Papers.arxiv_2208_00035.SampleLaws
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Worked Examples of Statistically Self-Affine Functions and Differentiability Transition

This module connects the concrete probability laws and moment evaluations in
`Papers.«arxiv-2208.00035».SampleLaws` to the differentiability dichotomy
(`Papers.«arxiv-2208.00035».Differentiability`) and the box-counting dimension theorem
(`Papers.«arxiv-2208.00035».BoxDimension`) for the two worked families in Section 2 of
`arXiv:2208.00035` under standard Lean axioms:
* **Symmetric $\mathrm{Beta}(2, 1)$ model on $0 < 2/5 < 3/5 < 1$** (`betaExamplePartition`,
  `betaSymMeasure`, `betaSymCoord`): canonical `ProbabilityTheory.betaMeasure 2 1` marginal law on
  $y_1$ (`map_betaSymCoord_zero`, `hasLaw_betaSymCoord_zero`) and almost-sure symmetry
  $y_2 = 1 - y_1$ (`ae_betaSymCoord_one_eq`, `ae_forall_betaSymCoord_one_eq`), exact extended-real
  Lyapunov exponent $\varphi = -3/5 + \log 5 - \frac{4}{5}\log 2 \in (0.454, 0.456)$, almost-sure
  non-differentiability at Lebesgue-almost every $x \in [0, 1]$ and $x \in (0, 1)$, unique
  box-dimension exponent $s \in (1.560, 1.562)$, and almost-sure planar and metric box-counting
  dimension $s$;
* **Uniform partition $b_i = i / m$ with i.i.d. $\mathrm{Uniform}([0, 1])^{m-1}$ heights**
  (`uniformPartition m hm`, `iidUniformMeasure m`, `iidUniformCoord m`): mutual independence of
  vertex coordinates (`iIndepFun_iidUniformCoord`) and canonical `Uniform(0, 1)` marginal laws via
  `TauCeti.Probability.uniformMeasure 0 1` and `MeasureTheory.pdf.IsUniform`
  (`map_iidUniformCoord`, `hasLaw_iidUniformCoord`, `isUniform_Ioc_iidUniformCoord`,
  `isUniform_Icc_iidUniformCoord`), closed-form pressure $\Phi(s) = m^{1-s} \frac{m + 1}{3}$, exact
  box-counting dimension $s = 1 + \frac{\log(m + 1) - \log 3}{\log m}$ almost surely for all
  $m \ge 2$, exact extended-real Lyapunov exponent $\varphi_m = \frac{2m \log m - 3m + 2}{2m}$,
  almost-sure a.e. zero derivative for $m \in \{2, 3\}$ (with $m = 3$ giving a concrete singular
  fractal witness with $1 < s < 2$), almost-sure a.e. non-differentiability for all $m \ge 4$, and
  an explicit disproof of the unrepaired universal differentiability claim for $m \ge 4$.

## Main declarations

* `Papers.«arxiv-2208.00035».map_betaSymCoord_zero`,
  `Papers.«arxiv-2208.00035».hasLaw_betaSymCoord_zero`,
  `Papers.«arxiv-2208.00035».ae_betaSymCoord_one_eq`,
  `Papers.«arxiv-2208.00035».ae_forall_betaSymCoord_one_eq`,
  `Papers.«arxiv-2208.00035».lyapunovExp_betaSym`,
  `Papers.«arxiv-2208.00035».lyapunovExp_betaSym_mem_Ioo`,
  `Papers.«arxiv-2208.00035».lyapunovExp_betaSym_pos`,
  `Papers.«arxiv-2208.00035».ae_not_differentiableAt_betaSym`,
  `Papers.«arxiv-2208.00035».ae_mem_Ioo_not_differentiableAt_betaSym`,
  `Papers.«arxiv-2208.00035».dimPressure_betaSym`,
  `Papers.«arxiv-2208.00035».boxDimExp_betaSym_mem_Ioo`,
  `Papers.«arxiv-2208.00035».ae_hasPlanarBoxCountingDim_betaSym`,
  `Papers.«arxiv-2208.00035».ae_boxCountingDim_bridges_betaSym`,
  `Papers.«arxiv-2208.00035».betaSym_joint_summary`: symmetric $\mathrm{Beta}(2, 1)$ model.
* `Papers.«arxiv-2208.00035».map_iidUniformCoord`,
  `Papers.«arxiv-2208.00035».hasLaw_iidUniformCoord`,
  `Papers.«arxiv-2208.00035».isUniform_Ioc_iidUniformCoord`,
  `Papers.«arxiv-2208.00035».isUniform_Icc_iidUniformCoord`,
  `Papers.«arxiv-2208.00035».iIndepFun_iidUniformCoord`,
  `Papers.«arxiv-2208.00035».dimPressure_iidUniform`,
  `Papers.«arxiv-2208.00035».boxDimExp_iidUniform`,
  `Papers.«arxiv-2208.00035».ae_hasPlanarBoxCountingDim_iidUniform`,
  `Papers.«arxiv-2208.00035».ae_hasPlanarBoxCountingDim_attractorSet_iidUniform`,
  `Papers.«arxiv-2208.00035».ae_boxCountingDim_bridges_iidUniform`,
  `Papers.«arxiv-2208.00035».lyapunovExp_iidUniform`,
  `Papers.«arxiv-2208.00035».ae_hasDerivAt_zero_iidUniform_of_le_three`,
  `Papers.«arxiv-2208.00035».ae_deriv_eq_zero_iidUniform_of_le_three`,
  `Papers.«arxiv-2208.00035».iidUniform_three_joint_summary`,
  `Papers.«arxiv-2208.00035».ae_not_differentiableAt_iidUniform_of_four_le`,
  `Papers.«arxiv-2208.00035».not_ae_differentiableAt_iidUniform_of_four_le`,
  `Papers.«arxiv-2208.00035».ae_differentiability_dichotomy_iidUniform`,
  `Papers.«arxiv-2208.00035».iidUniform_four_joint_summary`: uniform i.i.d. model ($m \ge 2$),
  repaired differentiability phase transition between $m \le 3$ and $m \ge 4$, and $m \ge 4$
  erratum disproof.

## Source correspondence

* `random-self-affine-functions.tex` (`arXiv:2208.00035`):
  - Section 2, lines 385--400 (symmetric $\mathrm{Beta}(2, 1)$ example on $b = (0, 2/5, 3/5, 1)$):
    `map_betaSymCoord_zero`, `hasLaw_betaSymCoord_zero`, `ae_betaSymCoord_one_eq`,
    `ae_forall_betaSymCoord_one_eq`, `expectedLogBaseRatio_betaSym_zero`,
    `expectedLogBaseRatio_betaSym_one`, `expectedLogBaseRatio_betaSym_two`, `lyapunovExp_betaSym`,
    `lyapunovExp_betaSym_mem_Ioo`, `lyapunovExp_betaSym_pos`,
    `ae_not_differentiableWithinAt_betaSym`, `ae_not_differentiableAt_betaSym`,
    `ae_not_differentiableAt_Ioo_betaSym`, `ae_mem_Ioo_not_differentiableAt_betaSym`,
    `dimPressure_betaSym`, `boxDimExp_betaSym_mem_Ioo`, `ae_hasPlanarBoxCountingDim_betaSym`,
    `ae_boxCountingDim_bridges_betaSym`, `betaSym_joint_summary`.
  - Section 2, lines 404--418 and `\label{eq:evenly-spaced-box-dimension}` (uniform partition
    $b_i = i / m$ with i.i.d. $\mathrm{Uniform}([0, 1])^{m-1}$ heights):
    `map_iidUniformCoord`, `hasLaw_iidUniformCoord`, `isUniform_Ioc_iidUniformCoord`,
    `isUniform_Icc_iidUniformCoord`, `iIndepFun_iidUniformCoord`, `dimPressure_iidUniform`,
    `boxDimExp_iidUniform`, `boxDimExp_iidUniform_two`, `one_lt_boxDimExp_iidUniform_of_three_le`,
    `ae_hasPlanarBoxCountingDim_iidUniform`, `ae_hasPlanarBoxCountingDim_attractorSet_iidUniform`,
    `ae_boxCountingDim_bridges_iidUniform`, `lyapunovExp_iidUniform`,
    `lyapunovExp_iidUniform_lt_zero_of_le_three`, `lyapunovExp_iidUniform_pos_of_four_le`,
    `ae_hasDerivAt_zero_iidUniform_of_le_three`, `ae_deriv_eq_zero_iidUniform_of_le_three`,
    `iidUniform_three_joint_summary`, `ae_not_differentiableAt_iidUniform_of_four_le`,
    `not_ae_differentiableAt_iidUniform_of_four_le`,
    `ae_differentiability_dichotomy_iidUniform`, `iidUniform_four_joint_summary`.

## Formalization notes

* On lines 415--416 of `random-self-affine-functions.tex`
  (`arXiv:2208.00035`), the Lyapunov exponent of the uniform i.i.d. model is written as
  $\varphi = \frac{2 \log m - 3m + 2}{2m} < 0$ for all $m \in \mathbb{N}$, concluding that $F$ is
  almost surely differentiable almost everywhere for every $m \ge 2$. Because
  $\sum_{i=0}^{m-1} \frac{1}{m}(-\log(1/m)) = \log m$, the numerator term is $2m \log m$ rather
  than $2 \log m$, giving $\varphi_m = \frac{2m \log m - 3m + 2}{2m}$ (`lyapunovExp_iidUniform`).
  Consequently $\varphi_m < 0$ and $F$ has derivative $0$ a.e. almost surely for $m \in \{2, 3\}$
  (`ae_hasDerivAt_zero_iidUniform_of_le_three`), whereas $\varphi_m > 0$ and $F$ is almost surely
  non-differentiable almost everywhere for all $m \ge 4$
  (`ae_not_differentiableAt_iidUniform_of_four_le`,
  `not_ae_differentiableAt_iidUniform_of_four_le`); see `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2208_00035

open ProbabilityTheory

/-! ### Measure-theoretic equivalence between `unitLebesgue` and `(0, 1)` -/

private lemma unitLebesgue_eq_restrict_Ioo :
    unitLebesgue = Measure.restrict volume (Ioo (0 : ℝ) 1) := by
  rw [unitLebesgue_def, ← restrict_Ioo_eq_restrict_Icc]

private lemma ae_unitLebesgue_iff_ae_restrict_Ioo {P : ℝ → Prop} :
    (∀ᵐ x ∂unitLebesgue, P x) ↔ ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), P x := by
  rw [unitLebesgue_eq_restrict_Ioo]

private lemma ae_unitLebesgue_iff_ae_mem_Ioo {P : ℝ → Prop} :
    (∀ᵐ x ∂unitLebesgue, P x) ↔ ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → P x := by
  rw [ae_unitLebesgue_iff_ae_restrict_Ioo, ae_restrict_iff' measurableSet_Ioo]

private lemma false_of_ae_and_ae_not {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {P : α → Prop} (h1 : ∀ᵐ z ∂μ, P z) (h2 : ∀ᵐ z ∂μ, ¬ P z) :
    False := by
  have hfalse : ∀ᵐ _ ∂μ, False := by filter_upwards [h1, h2] with _ hz1 hz2 using hz2 hz1
  have h0 : μ univ = 0 := measure_mono_null (fun _ _ ↦ by simp) (ae_iff.mp hfalse)
  exact one_ne_zero (measure_univ (μ := μ) ▸ h0)

/-! ### Section 1: Symmetric $\mathrm{Beta}(2, 1)$ model on $0 < 2/5 < 3/5 < 1$ -/

section BetaSymExample

/-- At every tree vertex $w \in \mathcal{I}^*$, the first vertex coordinate `betaSymCoord w · 0`
under `betaSymMeasure` has pushforward law equal to Mathlib's canonical
`ProbabilityTheory.betaMeasure 2 1`. -/
theorem map_betaSymCoord_zero (w : List (Fin 3)) :
    Measure.map (fun θ ↦ betaSymCoord w θ 0) betaSymMeasure =
      ProbabilityTheory.betaMeasure 2 1 := by
  have hmeas_w : Measurable fun θ : TreeSampleSpace 3 ↦ θ w :=
    measurable_pi_apply (X := fun _ : List (Fin 3) ↦ Fin 2 → Icc (0 : ℝ) 1) w
  have hmeas_v0 : Measurable fun v : Fin 2 → Icc (0 : ℝ) 1 ↦ (v 0 : ℝ) :=
    measurable_subtype_coe.comp (measurable_pi_apply 0)
  have hcomp : (fun θ : TreeSampleSpace 3 ↦ betaSymCoord w θ 0) =
      (fun v : Fin 2 → Icc (0 : ℝ) 1 ↦ (v 0 : ℝ)) ∘ (fun θ ↦ θ w) := rfl
  have hmap_w : betaSymMeasure.map (fun θ : TreeSampleSpace 3 ↦ θ w) = betaSymSingleLaw := by
    change Measure.map (fun θ : List (Fin 3) → Fin 2 → Icc (0 : ℝ) 1 ↦ θ w)
      (Measure.infinitePi fun _ : List (Fin 3) ↦ betaSymSingleLaw) = _
    exact Measure.infinitePi_map_eval _ w
  rw [hcomp, ← Measure.map_map hmeas_v0 hmeas_w, hmap_w, betaSymSingleLaw_def,
    Measure.map_map hmeas_v0 measurable_betaSymVec]
  have hae : ((fun v : Fin 2 → Icc (0 : ℝ) 1 ↦ (v 0 : ℝ)) ∘ betaSymVec) =ᵐ[
      ProbabilityTheory.betaMeasure 2 1] id := by
    have hmem : ∀ᵐ x ∂ProbabilityTheory.betaMeasure 2 1, x ∈ Icc (0 : ℝ) 1 := by
      rw [betaMeasure_two_one_eq_unitLebesgue_withDensity]
      exact withDensity_absolutelyContinuous unitLebesgue _ (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hmem] with x hx
    simp [Function.comp_apply, coe_clampUnit_of_mem hx]
  rw [Measure.map_congr hae, Measure.map_id]

/-- At every tree vertex $w \in \mathcal{I}^*$, `betaSymCoord w · 0` satisfies `HasLaw` for
`ProbabilityTheory.betaMeasure 2 1` under `betaSymMeasure`. -/
theorem hasLaw_betaSymCoord_zero (w : List (Fin 3)) :
    HasLaw (fun θ ↦ betaSymCoord w θ 0) (ProbabilityTheory.betaMeasure 2 1) betaSymMeasure where
  aemeasurable := ((measurable_pi_apply 0).comp (measurable_treeCoord 3 w)).aemeasurable
  map_eq := map_betaSymCoord_zero w

/-- At every tree vertex $w \in \mathcal{I}^*$, almost surely under `betaSymMeasure` the second
coordinate satisfies the defining symmetry $y_2 = 1 - y_1$. -/
theorem ae_betaSymCoord_one_eq (w : List (Fin 3)) :
    ∀ᵐ θ ∂betaSymMeasure, betaSymCoord w θ 1 = 1 - betaSymCoord w θ 0 := by
  let S : Set (Fin 2 → Icc (0 : ℝ) 1) := {v | (v 1 : ℝ) ≠ 1 - (v 0 : ℝ)}
  have hmS : MeasurableSet S :=
    (isClosed_eq (f := fun v : Fin 2 → Icc (0 : ℝ) 1 ↦ (v 1 : ℝ))
      (g := fun v : Fin 2 → Icc (0 : ℝ) 1 ↦ 1 - (v 0 : ℝ))
      (by fun_prop) (by fun_prop)).measurableSet.compl
  have hmeas_w : Measurable fun θ : TreeSampleSpace 3 ↦ θ w :=
    measurable_pi_apply (X := fun _ : List (Fin 3) ↦ Fin 2 → Icc (0 : ℝ) 1) w
  have hmap_w : betaSymMeasure.map (fun θ : TreeSampleSpace 3 ↦ θ w) = betaSymSingleLaw := by
    change Measure.map (fun θ : List (Fin 3) → Fin 2 → Icc (0 : ℝ) 1 ↦ θ w)
      (Measure.infinitePi fun _ : List (Fin 3) ↦ betaSymSingleLaw) = _
    exact Measure.infinitePi_map_eval _ w
  rw [ae_iff]
  have hpre : {θ : TreeSampleSpace 3 | ¬ betaSymCoord w θ 1 = 1 - betaSymCoord w θ 0} =
      (fun θ ↦ θ w) ⁻¹' S := rfl
  rw [hpre, ← Measure.map_apply hmeas_w hmS, hmap_w, betaSymSingleLaw_def,
    Measure.map_apply measurable_betaSymVec hmS, betaMeasure_two_one_eq_unitLebesgue_withDensity]
  refine withDensity_absolutelyContinuous unitLebesgue _ ?_
  rw [unitLebesgue_def, Measure.restrict_apply' measurableSet_Icc]
  have hempty : betaSymVec ⁻¹' S ∩ Icc (0 : ℝ) 1 = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_preimage, S, mem_ofPred_eq, betaSymVec_zero, betaSymVec_one,
      mem_empty_iff_false, iff_false]
    rintro ⟨hne, hx⟩
    have hx1 : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩
    exact hne (by rw [coe_clampUnit_of_mem hx1, coe_clampUnit_of_mem hx])
  rw [hempty, measure_empty]

/-- Almost surely under `betaSymMeasure`, $y_{w, 2} = 1 - y_{w, 1}$ holds simultaneously at every
tree vertex $w \in \mathcal{I}^*$. -/
theorem ae_forall_betaSymCoord_one_eq :
    ∀ᵐ θ ∂betaSymMeasure, ∀ w : List (Fin 3),
      betaSymCoord w θ 1 = 1 - betaSymCoord w θ 0 := by
  have hall : ∀ᵐ θ ∂betaSymMeasure, ∀ n : ℕ, ∀ w ∈ wordsOfLength 3 n,
      betaSymCoord w θ 1 = 1 - betaSymCoord w θ 0 :=
    ae_all_iff.mpr fun n ↦ (wordsOfLength 3 n).eventually_all.mpr fun w _ ↦ ae_betaSymCoord_one_eq w
  filter_upwards [hall] with θ hθ w using hθ w.length w (mem_wordsOfLength.mpr rfl)

/-- Extended-real expected log ratio $\mathbb{E}[\log a_0] = -1 / 2$ in the symmetric
$\mathrm{Beta}(2, 1)$ model. -/
theorem expectedLogBaseRatio_betaSym_zero :
    expectedLogBaseRatio betaSymMeasure betaSymCoord 0 = ((-1 / 2 : ℝ) : EReal) := by
  have := instIsStatSelfAffineBetaSym.toIsStatSelfAffineProcess
  rw [expectedLogBaseRatio_eq_integral (ae_pos_baseRatio_betaSym 0)
    (integrable_log_baseRatio_betaSym 0), integral_log_baseRatio_betaSym_zero]

/-- Extended-real expected log ratio $\mathbb{E}[\log a_1] = -1$ in the symmetric
$\mathrm{Beta}(2, 1)$ model. -/
theorem expectedLogBaseRatio_betaSym_one :
    expectedLogBaseRatio betaSymMeasure betaSymCoord 1 = (-1 : EReal) := by
  have := instIsStatSelfAffineBetaSym.toIsStatSelfAffineProcess
  rw [expectedLogBaseRatio_eq_integral (ae_pos_baseRatio_betaSym 1)
    (integrable_log_baseRatio_betaSym 1), integral_log_baseRatio_betaSym_one]
  simp

/-- Extended-real expected log ratio $\mathbb{E}[\log a_2] = -1 / 2$ in the symmetric
$\mathrm{Beta}(2, 1)$ model. -/
theorem expectedLogBaseRatio_betaSym_two :
    expectedLogBaseRatio betaSymMeasure betaSymCoord 2 = ((-1 / 2 : ℝ) : EReal) := by
  have := instIsStatSelfAffineBetaSym.toIsStatSelfAffineProcess
  rw [expectedLogBaseRatio_eq_integral (ae_pos_baseRatio_betaSym 2)
    (integrable_log_baseRatio_betaSym 2), integral_log_baseRatio_betaSym_two]

/-- Exact closed form $\varphi = -3 / 5 + \log 5 - \frac{4}{5} \log 2$ of the extended-real
Lyapunov exponent for the symmetric $\mathrm{Beta}(2, 1)$ model on $0 < 2/5 < 3/5 < 1$. -/
theorem lyapunovExp_betaSym :
    lyapunovExp betaExamplePartition betaSymMeasure betaSymCoord =
      ((-3 / 5 + Real.log 5 - (4 / 5) * Real.log 2 : ℝ) : EReal) := by
  have := instIsStatSelfAffineBetaSym.toIsStatSelfAffineProcess
  rw [lyapunovExp_eq_coe_sum betaExamplePartition
    (fun i ↦ ⟨ae_pos_baseRatio_betaSym i, integrable_log_baseRatio_betaSym i⟩),
    sum_len_mul_log_betaSym_eq]

/-- Tight numerical bracket $0.454 < \varphi < 0.456$ for the extended-real Lyapunov exponent of
the symmetric $\mathrm{Beta}(2, 1)$ model. -/
theorem lyapunovExp_betaSym_mem_Ioo :
    lyapunovExp betaExamplePartition betaSymMeasure betaSymCoord ∈
      Ioo ((0.454 : ℝ) : EReal) ((0.456 : ℝ) : EReal) := by
  rw [lyapunovExp_betaSym]
  obtain ⟨h1, h2⟩ := sum_len_mul_log_betaSym_mem_Ioo
  rw [sum_len_mul_log_betaSym_eq] at h1 h2
  exact ⟨EReal.coe_lt_coe_iff.mpr h1, EReal.coe_lt_coe_iff.mpr h2⟩

/-- Strict positivity $0 < \varphi$ of the extended-real Lyapunov exponent in the symmetric
$\mathrm{Beta}(2, 1)$ model. -/
theorem lyapunovExp_betaSym_pos :
    0 < lyapunovExp betaExamplePartition betaSymMeasure betaSymCoord :=
  lt_trans (by norm_num : (0 : EReal) < ((0.454 : ℝ) : EReal)) lyapunovExp_betaSym_mem_Ioo.1

/-- Almost surely under `betaSymMeasure`, the random self-affine function is not differentiable
within $[0, 1]$ at `unitLebesgue`-almost every $x \in [0, 1]$. -/
theorem ae_not_differentiableWithinAt_betaSym :
    ∀ᵐ θ ∂betaSymMeasure, ∀ᵐ x ∂unitLebesgue,
      ¬ DifferentiableWithinAt ℝ
        (statSelfAffineFun betaExamplePartition betaSymCoord θ) (Icc 0 1) x :=
  ae_not_differentiableWithinAt_of_lyapunovExp_nonneg betaExamplePartition
    lyapunovExp_betaSym_pos.le

/-- Almost surely under `betaSymMeasure`, the random self-affine function is non-differentiable at
`unitLebesgue`-almost every $x \in [0, 1]$. -/
theorem ae_not_differentiableAt_betaSym :
    ∀ᵐ θ ∂betaSymMeasure, ∀ᵐ x ∂unitLebesgue,
      ¬ DifferentiableAt ℝ (statSelfAffineFun betaExamplePartition betaSymCoord θ) x :=
  ae_not_differentiableAt_of_lyapunovExp_nonneg betaExamplePartition lyapunovExp_betaSym_pos.le

/-- Almost surely under `betaSymMeasure`, the random self-affine function is non-differentiable at
almost every $x$ with respect to Lebesgue measure restricted to $(0, 1)$. -/
theorem ae_not_differentiableAt_Ioo_betaSym :
    ∀ᵐ θ ∂betaSymMeasure, ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      ¬ DifferentiableAt ℝ (statSelfAffineFun betaExamplePartition betaSymCoord θ) x := by
  filter_upwards [ae_not_differentiableAt_betaSym] with θ hθ
  exact ae_unitLebesgue_iff_ae_restrict_Ioo.mp hθ

/-- Almost surely under `betaSymMeasure`, for Lebesgue-almost every $x \in (0, 1)$, the random
self-affine function is not differentiable at $x$. -/
theorem ae_mem_Ioo_not_differentiableAt_betaSym :
    ∀ᵐ θ ∂betaSymMeasure, ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 →
      ¬ DifferentiableAt ℝ (statSelfAffineFun betaExamplePartition betaSymCoord θ) x := by
  filter_upwards [ae_not_differentiableAt_betaSym] with θ hθ
  exact ae_unitLebesgue_iff_ae_mem_Ioo.mp hθ

/-- Explicit dimension pressure $\Phi(s) = \frac{4}{3}(2/5)^{s-1} + \frac{1}{2}(1/5)^{s-1}$ for the
symmetric $\mathrm{Beta}(2, 1)$ model. -/
theorem dimPressure_betaSym (s : ℝ) :
    dimPressure betaExamplePartition betaSymMeasure betaSymCoord s =
      (4 / 3 : ℝ) * (2 / 5 : ℝ) ^ (s - 1) + (1 / 2 : ℝ) * (1 / 5 : ℝ) ^ (s - 1) := by
  have := instIsStatSelfAffineBetaSym.toIsStatSelfAffineProcess
  rw [dimPressure_eq_sum, sum_integral_baseRatio_mul_len_rpow_betaSym]

/-- Tight numerical bracket $1.560 < s < 1.562$ for the box-dimension exponent of the symmetric
$\mathrm{Beta}(2, 1)$ model, confirming $s \approx 1.561$. -/
theorem boxDimExp_betaSym_mem_Ioo :
    boxDimExp betaExamplePartition betaSymMeasure betaSymCoord ∈ Ioo (1.560 : ℝ) 1.562 := by
  have := instIsStatSelfAffineBetaSym.toIsStatSelfAffineProcess
  have hspec := boxDimExp_spec (μ := betaSymMeasure) (Y := betaSymCoord) betaExamplePartition
  rw [dimPressure_eq_sum] at hspec
  exact mem_Ioo_of_sum_integral_baseRatio_betaSym_eq_one hspec

/-- Almost surely under `betaSymMeasure`, the planar graph of the random self-affine function has
box-counting dimension `boxDimExp betaExamplePartition betaSymMeasure betaSymCoord`. -/
theorem ae_hasPlanarBoxCountingDim_betaSym :
    ∀ᵐ θ ∂betaSymMeasure,
      HasPlanarBoxCountingDim
        (statAffineGraph betaExamplePartition betaSymCoord θ)
        (boxDimExp betaExamplePartition betaSymMeasure betaSymCoord) :=
  ae_hasPlanarBoxCountingDim_statAffineGraph betaExamplePartition

/-- Almost surely under `betaSymMeasure`, planar square covers, 2D cube covers, the random
attractor, and canonical metric upper and lower box dimensions on $\mathbb{R} \times \mathbb{R}$ and
`EuclideanSpace ℝ (Fin 2)` all coincide with `boxDimExp` in $(1.560, 1.562)$. -/
theorem ae_boxCountingDim_bridges_betaSym :
    ∀ᵐ θ ∂betaSymMeasure,
      HasPlanarBoxCountingDim (statAffineGraph betaExamplePartition betaSymCoord θ)
        (boxDimExp betaExamplePartition betaSymMeasure betaSymCoord) ∧
      HasBoxCountingDim 2 (planarToFin2 '' statAffineGraph betaExamplePartition betaSymCoord θ)
        (boxDimExp betaExamplePartition betaSymMeasure betaSymCoord) ∧
      HasPlanarBoxCountingDim (attractorSet betaExamplePartition betaSymCoord θ)
        (boxDimExp betaExamplePartition betaSymMeasure betaSymCoord) ∧
      Metric.upperBoxDim (statAffineGraph betaExamplePartition betaSymCoord θ) =
        ENNReal.ofReal (boxDimExp betaExamplePartition betaSymMeasure betaSymCoord) ∧
      Metric.lowerBoxDim (statAffineGraph betaExamplePartition betaSymCoord θ) =
        ENNReal.ofReal (boxDimExp betaExamplePartition betaSymMeasure betaSymCoord) ∧
      Metric.upperBoxDim (toEuclidean2 '' statAffineGraph betaExamplePartition betaSymCoord θ) =
        ENNReal.ofReal (boxDimExp betaExamplePartition betaSymMeasure betaSymCoord) ∧
      Metric.lowerBoxDim (toEuclidean2 '' statAffineGraph betaExamplePartition betaSymCoord θ) =
        ENNReal.ofReal (boxDimExp betaExamplePartition betaSymMeasure betaSymCoord) := by
  have := instIsStatSelfAffineBetaSym.toIsStatSelfAffineProcess
  exact ae_boxCountingDim_bridges_statAffineGraph betaExamplePartition

/-- Joint summary and intended-domain non-vacuity witness for the supercritical regime on the
symmetric $\mathrm{Beta}(2, 1)$ model: `betaSymMeasure` is a genuine `IsStatSelfAffine` probability
law with canonical `ProbabilityTheory.betaMeasure 2 1` first-coordinate marginal, almost-sure
symmetry $y_2 = 1 - y_1$, $\varphi \in (0.454, 0.456)$, $s \in (1.560, 1.562)$, almost-sure a.e.
non-differentiability on $(0, 1)$, and almost-sure box-counting dimension $s$. -/
theorem betaSym_joint_summary :
    IsProbabilityMeasure betaSymMeasure ∧
    IsStatSelfAffine betaExamplePartition betaSymMeasure betaSymCoord ∧
    (∀ w : List (Fin 3),
      Measure.map (fun θ ↦ betaSymCoord w θ 0) betaSymMeasure =
        ProbabilityTheory.betaMeasure 2 1) ∧
    0 < lyapunovExp betaExamplePartition betaSymMeasure betaSymCoord ∧
    lyapunovExp betaExamplePartition betaSymMeasure betaSymCoord ∈
      Ioo ((0.454 : ℝ) : EReal) ((0.456 : ℝ) : EReal) ∧
    boxDimExp betaExamplePartition betaSymMeasure betaSymCoord ∈ Ioo (1.560 : ℝ) 1.562 ∧
    ∀ᵐ θ ∂betaSymMeasure,
      (∀ w : List (Fin 3), betaSymCoord w θ 1 = 1 - betaSymCoord w θ 0) ∧
      Continuous (statSelfAffineFun betaExamplePartition betaSymCoord θ) ∧
      (∀ᵐ x ∂unitLebesgue,
        ¬ DifferentiableAt ℝ (statSelfAffineFun betaExamplePartition betaSymCoord θ) x) ∧
      HasPlanarBoxCountingDim (statAffineGraph betaExamplePartition betaSymCoord θ)
        (boxDimExp betaExamplePartition betaSymMeasure betaSymCoord) := by
  have := instIsStatSelfAffineBetaSym.toIsStatSelfAffineProcess
  refine ⟨inferInstance, inferInstance, map_betaSymCoord_zero, lyapunovExp_betaSym_pos,
    lyapunovExp_betaSym_mem_Ioo, boxDimExp_betaSym_mem_Ioo, ?_⟩
  filter_upwards [ae_forall_betaSymCoord_one_eq,
    ae_goodRealization (μ := betaSymMeasure) (Y := betaSymCoord) betaExamplePartition,
    ae_not_differentiableAt_betaSym,
    ae_hasPlanarBoxCountingDim_betaSym] with θ hsym hgood hnd hdim
  exact ⟨hsym, continuous_statSelfAffineFun_of_goodRealization betaExamplePartition hgood,
    hnd, hdim⟩

end BetaSymExample

/-! ### Section 2: Uniform partition with i.i.d. $\mathrm{Uniform}([0, 1])^{m-1}$ coordinates -/

section IidUniformExample

private lemma cond_volume_Icc_zero_one :
    ProbabilityTheory.cond volume (Icc (0 : ℝ) 1) = TauCeti.Probability.uniformMeasure 0 1 := by
  rw [ProbabilityTheory.cond, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
    ← unitLebesgue_def, unitLebesgue_eq_uniformMeasure]

/-- Under `iidUniformMeasure m`, each coordinate `iidUniformCoord m w · j` at any tree vertex
$w \in \mathcal{I}^*$ has pushforward law equal to `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem map_iidUniformCoord {m : ℕ} (w : List (Fin m)) (j : Fin (m - 1)) :
    Measure.map (fun θ ↦ iidUniformCoord m w θ j) (iidUniformMeasure m) =
      TauCeti.Probability.uniformMeasure 0 1 := by
  have hmeas_w : Measurable fun θ : TreeSampleSpace m ↦ θ w :=
    measurable_pi_apply (X := fun _ : List (Fin m) ↦ Fin (m - 1) → Icc (0 : ℝ) 1) w
  have hmeas_vj : Measurable fun v : Fin (m - 1) → Icc (0 : ℝ) 1 ↦ (v j : ℝ) :=
    measurable_subtype_coe.comp (measurable_pi_apply j)
  have hmap_w : (iidUniformMeasure m).map (fun θ : TreeSampleSpace m ↦ θ w) =
      iidUniformSingleLaw m := by
    change Measure.map (fun θ : List (Fin m) → Fin (m - 1) → Icc (0 : ℝ) 1 ↦ θ w)
      (Measure.infinitePi fun _ : List (Fin m) ↦ iidUniformSingleLaw m) = _
    exact Measure.infinitePi_map_eval _ w
  have h1 : Measure.map (fun θ ↦ iidUniformCoord m w θ j) (iidUniformMeasure m) =
      ((iidUniformMeasure m).map (fun θ : TreeSampleSpace m ↦ θ w)).map
        (fun v : Fin (m - 1) → Icc (0 : ℝ) 1 ↦ (v j : ℝ)) :=
    (Measure.map_map hmeas_vj hmeas_w).symm
  have hcomp_v : (fun v : Fin (m - 1) → Icc (0 : ℝ) 1 ↦ (v j : ℝ)) =
      (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ Function.eval j := rfl
  rw [h1, hmap_w, hcomp_v, ← Measure.map_map measurable_subtype_coe (measurable_pi_apply j),
    iidUniformSingleLaw_def, Measure.pi_map_eval]
  simp [map_coe_unitUniformLaw]

/-- Under `iidUniformMeasure m`, each coordinate `iidUniformCoord m w · j` satisfies `HasLaw` for
`TauCeti.Probability.uniformMeasure 0 1`. -/
theorem hasLaw_iidUniformCoord {m : ℕ} (w : List (Fin m)) (j : Fin (m - 1)) :
    HasLaw (fun θ ↦ iidUniformCoord m w θ j) (TauCeti.Probability.uniformMeasure 0 1)
      (iidUniformMeasure m) where
  aemeasurable := ((measurable_pi_apply j).comp (measurable_treeCoord m w)).aemeasurable
  map_eq := map_iidUniformCoord w j

/-- Under `iidUniformMeasure m`, each coordinate `iidUniformCoord m w · j` satisfies
`MeasureTheory.pdf.IsUniform` on $(0, 1]$. -/
theorem isUniform_Ioc_iidUniformCoord {m : ℕ} (w : List (Fin m)) (j : Fin (m - 1)) :
    MeasureTheory.pdf.IsUniform (fun θ ↦ iidUniformCoord m w θ j) (Ioc 0 1)
      (iidUniformMeasure m) volume :=
  TauCeti.Probability.isUniform_of_hasLaw_uniformMeasure (hasLaw_iidUniformCoord w j)

/-- Under `iidUniformMeasure m`, each coordinate `iidUniformCoord m w · j` satisfies
`MeasureTheory.pdf.IsUniform` on $[0, 1]$. -/
theorem isUniform_Icc_iidUniformCoord {m : ℕ} (w : List (Fin m)) (j : Fin (m - 1)) :
    MeasureTheory.pdf.IsUniform (fun θ ↦ iidUniformCoord m w θ j) (Icc 0 1)
      (iidUniformMeasure m) volume := by
  change HasLaw (fun θ ↦ iidUniformCoord m w θ j)
    (ProbabilityTheory.cond volume (Icc (0 : ℝ) 1)) (iidUniformMeasure m)
  rw [cond_volume_Icc_zero_one]
  exact hasLaw_iidUniformCoord w j

/-- Under `iidUniformMeasure m`, at every tree vertex $w \in \mathcal{I}^*$, the $m - 1$ vertex
coordinates `fun j θ ↦ iidUniformCoord m w θ j` are mutually independent. -/
theorem iIndepFun_iidUniformCoord {m : ℕ} (w : List (Fin m)) :
    ProbabilityTheory.iIndepFun (fun (j : Fin (m - 1)) θ ↦ iidUniformCoord m w θ j)
      (iidUniformMeasure m) := by
  have hf : ∀ j : Fin (m - 1),
      AEMeasurable (fun θ ↦ iidUniformCoord m w θ j) (iidUniformMeasure m) :=
    fun j ↦ ((measurable_pi_apply j).comp (measurable_treeCoord m w)).aemeasurable
  refine (iIndepFun_iff_map_fun_eq_pi_map hf).mpr ?_
  have hcomp : (fun (θ : TreeSampleSpace m) (j : Fin (m - 1)) ↦ iidUniformCoord m w θ j) =
      (fun (v : Fin (m - 1) → Icc (0 : ℝ) 1) (j : Fin (m - 1)) ↦ (v j : ℝ)) ∘
        (fun θ ↦ θ w) := rfl
  have hmeas_v : Measurable fun (v : Fin (m - 1) → Icc (0 : ℝ) 1) (j : Fin (m - 1)) ↦
      (v j : ℝ) := Measurable.of_eval fun j ↦ measurable_subtype_coe.comp (measurable_pi_apply j)
  have hmeas_w : Measurable fun θ : TreeSampleSpace m ↦ θ w :=
    measurable_pi_apply (X := fun _ : List (Fin m) ↦ Fin (m - 1) → Icc (0 : ℝ) 1) w
  have hmap_w : (iidUniformMeasure m).map (fun θ : TreeSampleSpace m ↦ θ w) =
      iidUniformSingleLaw m := by
    change Measure.map (fun θ : List (Fin m) → Fin (m - 1) → Icc (0 : ℝ) 1 ↦ θ w)
      (Measure.infinitePi fun _ : List (Fin m) ↦ iidUniformSingleLaw m) = _
    exact Measure.infinitePi_map_eval _ w
  rw [hcomp, ← Measure.map_map hmeas_v hmeas_w, hmap_w, iidUniformSingleLaw_def,
    Measure.pi_map_pi fun _ ↦ measurable_subtype_coe.aemeasurable]
  congr 1; ext j : 1
  rw [map_coe_unitUniformLaw, map_iidUniformCoord w j]

/-- Closed-form dimension pressure $\Phi(s) = m^{1-s} \frac{m + 1}{3}$ for the uniform partition
$b_i = i / m$ ($m \ge 2$) and i.i.d. $\mathrm{Uniform}([0, 1])^{m-1}$ vertex heights. -/
theorem dimPressure_iidUniform {m : ℕ} (hm : 2 ≤ m) (s : ℝ) :
    dimPressure (uniformPartition m hm) (iidUniformMeasure m) (iidUniformCoord m) s =
      (m : ℝ) ^ (1 - s) * (((m : ℝ) + 1) / 3) := by
  have := (isStatSelfAffine_iidUniform hm).toIsStatSelfAffineProcess
  rw [dimPressure_eq_sum, sum_integral_baseRatio_mul_len_rpow_iidUniform hm]

/-- Exact closed-form box-dimension exponent
$s = 1 + \frac{\log(m + 1) - \log 3}{\log m}$ for the uniform partition $b_i = i / m$ ($m \ge 2$)
and i.i.d. $\mathrm{Uniform}([0, 1])^{m-1}$ vertex heights. -/
theorem boxDimExp_iidUniform {m : ℕ} (hm : 2 ≤ m) :
    boxDimExp (uniformPartition m hm) (iidUniformMeasure m) (iidUniformCoord m) =
      1 + (Real.log ((m : ℝ) + 1) - Real.log 3) / Real.log (m : ℝ) := by
  have := (isStatSelfAffine_iidUniform hm).toIsStatSelfAffineProcess
  symm
  apply eq_boxDimExp_of_dimPressure_eq_one (uniformPartition m hm)
  rw [dimPressure_eq_sum]
  exact sum_integral_baseRatio_mul_len_rpow_iidUniform_eq_one hm

/-- At $m = 2$, the i.i.d. uniform model has box-dimension exponent equal to $1$. -/
theorem boxDimExp_iidUniform_two :
    boxDimExp (uniformPartition 2 (by omega)) (iidUniformMeasure 2) (iidUniformCoord 2) = 1 := by
  rw [boxDimExp_iidUniform (by omega)]
  norm_num

/-- For every $m \ge 3$, the box-dimension exponent of the i.i.d. uniform model lies strictly
between $1$ and $2$. -/
theorem one_lt_boxDimExp_iidUniform_of_three_le {m : ℕ} (hm3 : 3 ≤ m) :
    1 < boxDimExp (uniformPartition m (by omega)) (iidUniformMeasure m) (iidUniformCoord m) ∧
      boxDimExp (uniformPartition m (by omega)) (iidUniformMeasure m) (iidUniformCoord m) < 2 := by
  have hproc := (isStatSelfAffine_iidUniform (m := m) (by omega)).toIsStatSelfAffineProcess
  refine ⟨?_, boxDimExp_lt_two (uniformPartition m (by omega))⟩
  rw [boxDimExp_iidUniform (by omega)]
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hm_add : (3 : ℝ) < (m : ℝ) + 1 := by exact_mod_cast (show 3 < m + 1 by omega)
  have hpos : 0 < (Real.log ((m : ℝ) + 1) - Real.log 3) / Real.log (m : ℝ) :=
    div_pos (sub_pos.mpr (Real.log_lt_log (by norm_num) hm_add)) (Real.log_pos hm1)
  linarith

/-- For every $m \ge 2$, almost surely under `iidUniformMeasure m`, the planar graph of the random
self-affine function on the uniform partition $b_i = i / m$ has box-counting dimension
$1 + \frac{\log(m + 1) - \log 3}{\log m}$. -/
theorem ae_hasPlanarBoxCountingDim_iidUniform {m : ℕ} (hm : 2 ≤ m) :
    ∀ᵐ θ ∂iidUniformMeasure m,
      HasPlanarBoxCountingDim
        (statAffineGraph (uniformPartition m hm) (iidUniformCoord m) θ)
        (1 + (Real.log ((m : ℝ) + 1) - Real.log 3) / Real.log (m : ℝ)) := by
  have := isStatSelfAffine_iidUniform hm
  rw [← boxDimExp_iidUniform hm]
  exact ae_hasPlanarBoxCountingDim_statAffineGraph (uniformPartition m hm)

/-- For every $m \ge 2$, almost surely under `iidUniformMeasure m`, the random attractor
`attractorSet (uniformPartition m hm) (iidUniformCoord m) θ` has planar box-counting dimension
$1 + \frac{\log(m + 1) - \log 3}{\log m}$. -/
theorem ae_hasPlanarBoxCountingDim_attractorSet_iidUniform {m : ℕ} (hm : 2 ≤ m) :
    ∀ᵐ θ ∂iidUniformMeasure m,
      HasPlanarBoxCountingDim
        (attractorSet (uniformPartition m hm) (iidUniformCoord m) θ)
        (1 + (Real.log ((m : ℝ) + 1) - Real.log 3) / Real.log (m : ℝ)) := by
  have := isStatSelfAffine_iidUniform hm
  rw [← boxDimExp_iidUniform hm]
  exact ae_hasPlanarBoxCountingDim_attractorSet (uniformPartition m hm)

/-- Full almost-sure box-counting dimension bridge for the i.i.d. uniform model ($m \ge 2$) across
planar square covers, 2D axis-cube covers, the random attractor, and canonical metric upper and
lower box dimensions on $\mathbb{R} \times \mathbb{R}$ and `EuclideanSpace ℝ (Fin 2)`. -/
theorem ae_boxCountingDim_bridges_iidUniform {m : ℕ} (hm : 2 ≤ m) :
    ∀ᵐ θ ∂iidUniformMeasure m,
      HasPlanarBoxCountingDim
        (statAffineGraph (uniformPartition m hm) (iidUniformCoord m) θ)
        (1 + (Real.log ((m : ℝ) + 1) - Real.log 3) / Real.log (m : ℝ)) ∧
      HasBoxCountingDim 2
        (planarToFin2 '' statAffineGraph (uniformPartition m hm) (iidUniformCoord m) θ)
        (1 + (Real.log ((m : ℝ) + 1) - Real.log 3) / Real.log (m : ℝ)) ∧
      HasPlanarBoxCountingDim
        (attractorSet (uniformPartition m hm) (iidUniformCoord m) θ)
        (1 + (Real.log ((m : ℝ) + 1) - Real.log 3) / Real.log (m : ℝ)) ∧
      Metric.upperBoxDim
        (statAffineGraph (uniformPartition m hm) (iidUniformCoord m) θ) =
        ENNReal.ofReal (1 + (Real.log ((m : ℝ) + 1) - Real.log 3) / Real.log (m : ℝ)) ∧
      Metric.lowerBoxDim
        (statAffineGraph (uniformPartition m hm) (iidUniformCoord m) θ) =
        ENNReal.ofReal (1 + (Real.log ((m : ℝ) + 1) - Real.log 3) / Real.log (m : ℝ)) ∧
      Metric.upperBoxDim
        (toEuclidean2 '' statAffineGraph (uniformPartition m hm) (iidUniformCoord m) θ) =
        ENNReal.ofReal (1 + (Real.log ((m : ℝ) + 1) - Real.log 3) / Real.log (m : ℝ)) ∧
      Metric.lowerBoxDim
        (toEuclidean2 '' statAffineGraph (uniformPartition m hm) (iidUniformCoord m) θ) =
        ENNReal.ofReal (1 + (Real.log ((m : ℝ) + 1) - Real.log 3) / Real.log (m : ℝ)) := by
  have := (isStatSelfAffine_iidUniform hm).toIsStatSelfAffineProcess
  rw [← boxDimExp_iidUniform hm]
  exact ae_boxCountingDim_bridges_statAffineGraph (uniformPartition m hm)

/-- Exact closed-form extended-real Lyapunov exponent
$\varphi_m = \frac{2m \log m - 3m + 2}{2m}$ for the uniform partition $b_i = i / m$ ($m \ge 2$) and
i.i.d. $\mathrm{Uniform}([0, 1])^{m-1}$ vertex heights. -/
theorem lyapunovExp_iidUniform {m : ℕ} (hm : 2 ≤ m) :
    lyapunovExp (uniformPartition m hm) (iidUniformMeasure m) (iidUniformCoord m) =
      (((2 * (m : ℝ) * Real.log (m : ℝ) - 3 * (m : ℝ) + 2) / (2 * (m : ℝ)) : ℝ) : EReal) := by
  have := (isStatSelfAffine_iidUniform hm).toIsStatSelfAffineProcess
  rw [lyapunovExp_eq_coe_sum (uniformPartition m hm)
    (fun i ↦ ⟨ae_pos_baseRatio_iidUniform hm i, integrable_log_baseRatio_iidUniform hm i⟩),
    sum_len_mul_log_iidUniform hm]

/-- For $m \in \{2, 3\}$, the extended-real Lyapunov exponent of the i.i.d. uniform model is
strictly negative. -/
theorem lyapunovExp_iidUniform_lt_zero_of_le_three {m : ℕ} (hm2 : 2 ≤ m) (hm3 : m ≤ 3) :
    lyapunovExp (uniformPartition m hm2) (iidUniformMeasure m) (iidUniformCoord m) < 0 := by
  rw [lyapunovExp_iidUniform hm2, ← sum_len_mul_log_iidUniform hm2]
  exact EReal.coe_neg'.mpr (sum_len_mul_log_iidUniform_neg hm2 hm3)

/-- For every $m \ge 4$, the extended-real Lyapunov exponent of the i.i.d. uniform model is
strictly positive. -/
theorem lyapunovExp_iidUniform_pos_of_four_le {m : ℕ} (hm4 : 4 ≤ m) :
    0 < lyapunovExp (uniformPartition m (by omega)) (iidUniformMeasure m) (iidUniformCoord m) := by
  rw [lyapunovExp_iidUniform (by omega), ← sum_len_mul_log_iidUniform (by omega)]
  exact EReal.coe_pos.mpr (sum_len_mul_log_iidUniform_pos hm4)

/-- For $m \in \{2, 3\}$, almost surely under `iidUniformMeasure m`, the random self-affine
function on the uniform partition $b_i = i / m$ has derivative $0$ at `unitLebesgue`-almost every
$x \in [0, 1]$. -/
theorem ae_hasDerivAt_zero_iidUniform_of_le_three {m : ℕ} (hm2 : 2 ≤ m) (hm3 : m ≤ 3) :
    ∀ᵐ θ ∂iidUniformMeasure m, ∀ᵐ x ∂unitLebesgue,
      HasDerivAt (statSelfAffineFun (uniformPartition m hm2) (iidUniformCoord m) θ) 0 x := by
  have := isStatSelfAffine_iidUniform hm2
  exact ae_hasDerivAt_zero_of_lyapunovExp_lt_zero (uniformPartition m hm2)
    (lyapunovExp_iidUniform_lt_zero_of_le_three hm2 hm3)

/-- For $m \in \{2, 3\}$, almost surely under `iidUniformMeasure m`, the random self-affine
function on the uniform partition $b_i = i / m$ is differentiable with vanishing derivative at
`unitLebesgue`-almost every $x \in [0, 1]$. -/
theorem ae_deriv_eq_zero_iidUniform_of_le_three {m : ℕ} (hm2 : 2 ≤ m) (hm3 : m ≤ 3) :
    ∀ᵐ θ ∂iidUniformMeasure m, ∀ᵐ x ∂unitLebesgue,
      DifferentiableAt ℝ (statSelfAffineFun (uniformPartition m hm2) (iidUniformCoord m) θ) x ∧
        deriv (statSelfAffineFun (uniformPartition m hm2) (iidUniformCoord m) θ) x = 0 := by
  have := isStatSelfAffine_iidUniform hm2
  exact ae_deriv_eq_zero_of_lyapunovExp_lt_zero (uniformPartition m hm2)
    (lyapunovExp_iidUniform_lt_zero_of_le_three hm2 hm3)

/-- Concrete $m = 3$ singular-fractal non-vacuity witness: the i.i.d. uniform model on the 3-piece
uniform partition is a genuine `IsStatSelfAffine` probability law with mutually independent
`TauCeti.Probability.uniformMeasure 0 1` vertex coordinates, $\varphi_3 < 0$, almost-sure a.e. zero
derivative, and strictly fractal box-counting dimension
$s_3 = 1 + \frac{\log 4 - \log 3}{\log 3} \in (1, 2)$. -/
theorem iidUniform_three_joint_summary :
    IsProbabilityMeasure (iidUniformMeasure 3) ∧
    IsStatSelfAffine (uniformPartition 3 (by omega)) (iidUniformMeasure 3) (iidUniformCoord 3) ∧
    (∀ w : List (Fin 3),
      ProbabilityTheory.iIndepFun (fun (j : Fin 2) θ ↦ iidUniformCoord 3 w θ j)
        (iidUniformMeasure 3) ∧
      ∀ j : Fin 2,
        Measure.map (fun θ ↦ iidUniformCoord 3 w θ j) (iidUniformMeasure 3) =
          TauCeti.Probability.uniformMeasure 0 1) ∧
    lyapunovExp (uniformPartition 3 (by omega)) (iidUniformMeasure 3) (iidUniformCoord 3) < 0 ∧
    (1 < boxDimExp (uniformPartition 3 (by omega)) (iidUniformMeasure 3) (iidUniformCoord 3) ∧
      boxDimExp (uniformPartition 3 (by omega)) (iidUniformMeasure 3) (iidUniformCoord 3) < 2) ∧
    ∀ᵐ θ ∂iidUniformMeasure 3,
      Continuous (statSelfAffineFun (uniformPartition 3 (by omega)) (iidUniformCoord 3) θ) ∧
      (∀ᵐ x ∂unitLebesgue,
        HasDerivAt (statSelfAffineFun (uniformPartition 3 (by omega)) (iidUniformCoord 3) θ) 0 x ∧
          deriv (statSelfAffineFun (uniformPartition 3 (by omega)) (iidUniformCoord 3) θ) x = 0) ∧
      HasPlanarBoxCountingDim
        (statAffineGraph (uniformPartition 3 (by omega)) (iidUniformCoord 3) θ)
        (boxDimExp (uniformPartition 3 (by omega)) (iidUniformMeasure 3) (iidUniformCoord 3)) := by
  have hm23 : 2 ≤ 3 := by decide
  have hssa := isStatSelfAffine_iidUniform hm23
  have hproc := hssa.toIsStatSelfAffineProcess
  refine ⟨inferInstance, hssa,
    fun w ↦ ⟨iIndepFun_iidUniformCoord w, map_iidUniformCoord w⟩,
    lyapunovExp_iidUniform_lt_zero_of_le_three hm23 le_rfl,
    one_lt_boxDimExp_iidUniform_of_three_le le_rfl, ?_⟩
  filter_upwards [ae_goodRealization (μ := iidUniformMeasure 3) (Y := iidUniformCoord 3)
      (uniformPartition 3 hm23),
    ae_hasDerivAt_zero_iidUniform_of_le_three hm23 le_rfl,
    ae_hasPlanarBoxCountingDim_statAffineGraph
      (μ := iidUniformMeasure 3) (Y := iidUniformCoord 3)
      (uniformPartition 3 hm23)] with θ hgood hderiv hdim
  refine ⟨continuous_statSelfAffineFun_of_goodRealization _ hgood, ?_, hdim⟩
  filter_upwards [hderiv] with x hx using ⟨hx, hx.deriv⟩

/-! ### Repaired $m \ge 4$ non-differentiability and erratum disproof -/

/-- Repaired differentiability behavior for $m \ge 4$: under `iidUniformMeasure m`, almost surely
the random self-affine function on the uniform partition $b_i = i / m$ is not differentiable within
$[0, 1]$ at `unitLebesgue`-almost every $x \in [0, 1]$. -/
theorem ae_not_differentiableWithinAt_iidUniform_of_four_le {m : ℕ} (hm4 : 4 ≤ m) :
    ∀ᵐ θ ∂iidUniformMeasure m, ∀ᵐ x ∂unitLebesgue,
      ¬ DifferentiableWithinAt ℝ
        (statSelfAffineFun (uniformPartition m (by omega)) (iidUniformCoord m) θ) (Icc 0 1) x := by
  have := isStatSelfAffine_iidUniform (m := m) (by omega)
  exact ae_not_differentiableWithinAt_of_lyapunovExp_nonneg _
    (lyapunovExp_iidUniform_pos_of_four_le hm4).le

/-- Repaired differentiability behavior for $m \ge 4$: since $\varphi_m > 0$, almost surely under
`iidUniformMeasure m` the random self-affine function on the uniform partition $b_i = i / m$ is
non-differentiable at `unitLebesgue`-almost every $x \in [0, 1]$. -/
theorem ae_not_differentiableAt_iidUniform_of_four_le {m : ℕ} (hm4 : 4 ≤ m) :
    ∀ᵐ θ ∂iidUniformMeasure m, ∀ᵐ x ∂unitLebesgue,
      ¬ DifferentiableAt ℝ
        (statSelfAffineFun (uniformPartition m (by omega)) (iidUniformCoord m) θ) x := by
  have := isStatSelfAffine_iidUniform (m := m) (by omega)
  exact ae_not_differentiableAt_of_lyapunovExp_nonneg _
    (lyapunovExp_iidUniform_pos_of_four_le hm4).le

/-- Repaired differentiability behavior on $(0, 1)$ for $m \ge 4$: almost surely under
`iidUniformMeasure m`, for Lebesgue-almost every $x \in (0, 1)$, the random self-affine function on
the uniform partition $b_i = i / m$ is not differentiable at $x$. -/
theorem ae_mem_Ioo_not_differentiableAt_iidUniform_of_four_le {m : ℕ} (hm4 : 4 ≤ m) :
    ∀ᵐ θ ∂iidUniformMeasure m, ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 →
      ¬ DifferentiableAt ℝ
        (statSelfAffineFun (uniformPartition m (by omega)) (iidUniformCoord m) θ) x := by
  filter_upwards [ae_not_differentiableAt_iidUniform_of_four_le hm4] with θ hθ
  exact ae_unitLebesgue_iff_ae_mem_Ioo.mp hθ

/-- Disproof of almost-sure a.e. differentiability within $[0, 1]$ for the i.i.d. uniform model
whenever $m \ge 4$. -/
theorem not_ae_differentiableWithinAt_iidUniform_of_four_le {m : ℕ} (hm4 : 4 ≤ m) :
    ¬ (∀ᵐ θ ∂iidUniformMeasure m, ∀ᵐ x ∂unitLebesgue,
      DifferentiableWithinAt ℝ
        (statSelfAffineFun (uniformPartition m (by omega)) (iidUniformCoord m) θ) (Icc 0 1) x) := by
  intro hdiff
  have hae_false : ∀ᵐ _ ∂iidUniformMeasure m, False := by
    filter_upwards [hdiff, ae_not_differentiableWithinAt_iidUniform_of_four_le hm4] with _ h1 h2
    exact false_of_ae_and_ae_not h1 h2
  exact false_of_ae_and_ae_not hae_false (Eventually.of_forall fun _ ↦ id)

/-- Disproof of the unrepaired universal differentiability claim on the i.i.d. uniform model for
every $m \ge 4$: it is false that almost surely $F_\theta$ is differentiable at
`unitLebesgue`-almost every $x \in [0, 1]$. -/
theorem not_ae_differentiableAt_iidUniform_of_four_le {m : ℕ} (hm4 : 4 ≤ m) :
    ¬ (∀ᵐ θ ∂iidUniformMeasure m, ∀ᵐ x ∂unitLebesgue,
      DifferentiableAt ℝ
        (statSelfAffineFun (uniformPartition m (by omega)) (iidUniformCoord m) θ) x) := by
  intro hdiff
  have hae_false : ∀ᵐ _ ∂iidUniformMeasure m, False := by
    filter_upwards [hdiff, ae_not_differentiableAt_iidUniform_of_four_le hm4] with _ h1 h2
    exact false_of_ae_and_ae_not h1 h2
  exact false_of_ae_and_ae_not hae_false (Eventually.of_forall fun _ ↦ id)

/-- Disproof of universal negativity $\forall m \ge 2,\, \varphi_m < 0$ for the i.i.d. uniform
model, witnessed at $m = 4$. -/
theorem not_forall_lyapunovExp_iidUniform_lt_zero :
    ¬ (∀ (m : ℕ) (hm : 2 ≤ m),
      lyapunovExp (uniformPartition m hm) (iidUniformMeasure m) (iidUniformCoord m) < 0) := by
  intro hall
  exact (not_lt_of_gt (lyapunovExp_iidUniform_pos_of_four_le (m := 4) (by omega)))
    (hall 4 (by omega))

/-- Disproof of universal almost-sure a.e. differentiability across all $m \ge 2$ for the i.i.d.
uniform model, witnessed at $m = 4$. -/
theorem not_forall_ae_differentiableAt_iidUniform :
    ¬ (∀ (m : ℕ) (hm : 2 ≤ m),
      ∀ᵐ θ ∂iidUniformMeasure m, ∀ᵐ x ∂unitLebesgue,
        DifferentiableAt ℝ
          (statSelfAffineFun (uniformPartition m hm) (iidUniformCoord m) θ) x) := by
  intro hall
  exact not_ae_differentiableAt_iidUniform_of_four_le (m := 4) (by omega) (hall 4 (by omega))

/-- Sharp repaired differentiability phase transition for the uniform partition $b_i = i / m$
($m \ge 2$) with i.i.d. $\mathrm{Uniform}([0, 1])^{m-1}$ vertex heights:
* for $m \le 3$, $\varphi_m < 0$ and almost surely $F_\theta'(x) = 0$ at `unitLebesgue`-almost every
  $x \in [0, 1]$;
* for $m \ge 4$, $\varphi_m > 0$ and almost surely $F_\theta$ is non-differentiable at
  `unitLebesgue`-almost every $x \in [0, 1]$. -/
theorem ae_differentiability_dichotomy_iidUniform {m : ℕ} (hm : 2 ≤ m) :
    (m ≤ 3 →
      lyapunovExp (uniformPartition m hm) (iidUniformMeasure m) (iidUniformCoord m) < 0 ∧
      ∀ᵐ θ ∂iidUniformMeasure m, ∀ᵐ x ∂unitLebesgue,
        HasDerivAt (statSelfAffineFun (uniformPartition m hm) (iidUniformCoord m) θ) 0 x) ∧
    (4 ≤ m →
      0 < lyapunovExp (uniformPartition m hm) (iidUniformMeasure m) (iidUniformCoord m) ∧
      ∀ᵐ θ ∂iidUniformMeasure m, ∀ᵐ x ∂unitLebesgue,
        ¬ DifferentiableAt ℝ
          (statSelfAffineFun (uniformPartition m hm) (iidUniformCoord m) θ) x) :=
  ⟨fun hm3 ↦ ⟨lyapunovExp_iidUniform_lt_zero_of_le_three hm hm3,
      ae_hasDerivAt_zero_iidUniform_of_le_three hm hm3⟩,
    fun hm4 ↦ ⟨lyapunovExp_iidUniform_pos_of_four_le hm4,
      ae_not_differentiableAt_iidUniform_of_four_le hm4⟩⟩

/-- Concrete $m = 4$ erratum-counterexample summary on genuine carriers: `(uniformPartition 4 _,
iidUniformMeasure 4, iidUniformCoord 4)` satisfies every standing hypothesis (`IsProbabilityMeasure`
and `IsStatSelfAffine`), has mutually independent `TauCeti.Probability.uniformMeasure 0 1` vertex
coordinates, has $\varphi_4 > 0$, has exact box-counting dimension
$1 + \frac{\log 5 - \log 3}{\log 4}$ almost surely, is almost surely non-differentiable almost
everywhere, and refutes almost-sure a.e. differentiability. -/
theorem iidUniform_four_joint_summary :
    IsProbabilityMeasure (iidUniformMeasure 4) ∧
    IsStatSelfAffine (uniformPartition 4 (by omega)) (iidUniformMeasure 4) (iidUniformCoord 4) ∧
    (∀ w : List (Fin 4),
      ProbabilityTheory.iIndepFun (fun (j : Fin 3) θ ↦ iidUniformCoord 4 w θ j)
        (iidUniformMeasure 4) ∧
      ∀ j : Fin 3,
        Measure.map (fun θ ↦ iidUniformCoord 4 w θ j) (iidUniformMeasure 4) =
          TauCeti.Probability.uniformMeasure 0 1) ∧
    0 < lyapunovExp (uniformPartition 4 (by omega)) (iidUniformMeasure 4) (iidUniformCoord 4) ∧
    ¬ (∀ᵐ θ ∂iidUniformMeasure 4, ∀ᵐ x ∂unitLebesgue,
      DifferentiableAt ℝ
        (statSelfAffineFun (uniformPartition 4 (by omega)) (iidUniformCoord 4) θ) x) ∧
    ∀ᵐ θ ∂iidUniformMeasure 4,
      (∀ᵐ x ∂unitLebesgue,
        ¬ DifferentiableAt ℝ
          (statSelfAffineFun (uniformPartition 4 (by omega)) (iidUniformCoord 4) θ) x) ∧
      HasPlanarBoxCountingDim
        (statAffineGraph (uniformPartition 4 (by omega)) (iidUniformCoord 4) θ)
        (1 + (Real.log ((4 : ℝ) + 1) - Real.log 3) / Real.log (4 : ℝ)) := by
  refine ⟨inferInstance, isStatSelfAffine_iidUniform (m := 4) (by omega),
    fun w ↦ ⟨iIndepFun_iidUniformCoord w, map_iidUniformCoord w⟩,
    lyapunovExp_iidUniform_pos_of_four_le (by omega),
    not_ae_differentiableAt_iidUniform_of_four_le (by omega), ?_⟩
  filter_upwards [ae_not_differentiableAt_iidUniform_of_four_le (m := 4) (by omega),
    ae_hasPlanarBoxCountingDim_iidUniform (m := 4) (by omega)] with _ hnd hdim
  exact ⟨hnd, hdim⟩

end IidUniformExample

end Papers.arxiv_2208_00035
