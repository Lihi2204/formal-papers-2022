module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiguan Chen, Yulin Song, Zengwu Wang,
   Zengting Yuan, "The G-Martingale Approach for G-Utility Maximization", arXiv:2206.05991v1,
   https://arxiv.org/abs/2206.05991v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.StochasticExponential
public import PaperLib.Probability.SublinearExpectation.Basic
public import PaperLib.Probability.SublinearExpectation.Maximal
public import Mathlib.Data.Matrix.Basic

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.Novikov
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket

/-!
# Extended Sublinear Expectation Space, 2D G-Brownian Realization, and Symmetric G-Martingales

This module formalizes the nonlinear expectation and 2D extended `G`-Brownian motion framework of
Sections 2–3 of Chen–Song–Wang–Yuan (`arXiv:2206.05991`).

## Main declarations

* `Papers.«arxiv-2206.05991».IsVolatilityScenario`,
  `Papers.«arxiv-2206.05991».volatilityScenarioSet`,
  `Papers.«arxiv-2206.05991».conjVarianceProcess`: volatility uncertainty scenarios
  `γ_t ∈ [σMin, σMax]` and conjugate variance process `ρ_t = γ_t⁻²`.
* `Papers.«arxiv-2206.05991».gBrownian`, `Papers.«arxiv-2206.05991».conjGBrownian`,
  `Papers.«arxiv-2206.05991».gBrownianQuadVar`, `Papers.«arxiv-2206.05991».gBrownianCovar`,
  `Papers.«arxiv-2206.05991».conjGBrownian_eq_localItoIntegral_conjVariance`: canonical 2D
  `G`-Brownian realization `(B_t, \tilde{B}_t)` with `d\tilde{B}_t = ρ_t dB_t` and
  `\langle B, \tilde{B} \rangle_t = t`.
* `Papers.«arxiv-2206.05991».extendedGGenerator`: extended `\tilde{G}` generator on `2 × 2`
  matrices.
* `Papers.«arxiv-2206.05991».extendedUpperExp`, `Papers.«arxiv-2206.05991».extendedLowerExp`,
  `Papers.«arxiv-2206.05991».isSublinearExpectation_extendedUpperExp`: extended sublinear
  expectation `\mathbb{E}^{\tilde{G}}` and conjugate lower expectation `\mathcal{E}[X] =
  -\mathbb{E}^{\tilde{G}}[-X]` with its four calculus properties.
* `Papers.«arxiv-2206.05991».IsSymmetricGMartingale`,
  `Papers.«arxiv-2206.05991».IsSymmetricGMartingaleFrom`,
  `Papers.«arxiv-2206.05991».IsSymmetricGMartingaleFrom.stochasticExp_of_bdd`,
  `Papers.«arxiv-2206.05991».IsSymmetricGSupermartingale`,
  `Papers.«arxiv-2206.05991».IsSymmetricGSupermartingaleFrom`,
  `Papers.«arxiv-2206.05991».IsSymmetricGSupermartingaleFrom.stochasticExp`: symmetric
  `G`-martingales, symmetric `G`-supermartingales, and Doléans–Dade exponential realization.

## Source correspondence

* `main.tex`: Section 2 (Definition 2.1, Theorem 2.2, Remark 2.9) and Section 3 (properties (1)–(4)
  of `\mathcal{E}`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_05991

/-! ### 1. Volatility uncertainty scenarios and conjugate variance process -/

section VolatilityScenarios

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A strongly predictable volatility scenario `γ : ℝ≥0 → Ω → ℝ` bounded inside
`[σMin, σMax]`. -/
def IsVolatilityScenario (ℱ : Filtration ℝ≥0 mΩ) (σMin σMax : ℝ)
    (γ : ℝ≥0 → Ω → ℝ) : Prop :=
  IsStronglyPredictable ℱ γ ∧ ∀ t ω, σMin ≤ γ t ω ∧ γ t ω ≤ σMax

/-- Characterization of `IsVolatilityScenario`. -/
@[grind =]
theorem isVolatilityScenario_iff {ℱ : Filtration ℝ≥0 mΩ} {σMin σMax : ℝ}
    {γ : ℝ≥0 → Ω → ℝ} :
    IsVolatilityScenario ℱ σMin σMax γ ↔
      IsStronglyPredictable ℱ γ ∧ ∀ t ω, σMin ≤ γ t ω ∧ γ t ω ≤ σMax := by rfl

/-- Strong predictability of a volatility scenario. -/
theorem IsVolatilityScenario.isStronglyPredictable {ℱ : Filtration ℝ≥0 mΩ} {σMin σMax : ℝ}
    {γ : ℝ≥0 → Ω → ℝ} (hγ : IsVolatilityScenario ℱ σMin σMax γ) :
    IsStronglyPredictable ℱ γ := hγ.1

/-- Pointwise bounds `[σMin, σMax]` of a volatility scenario. -/
theorem IsVolatilityScenario.mem_Icc {ℱ : Filtration ℝ≥0 mΩ} {σMin σMax : ℝ}
    {γ : ℝ≥0 → Ω → ℝ} (hγ : IsVolatilityScenario ℱ σMin σMax γ) (t : ℝ≥0) (ω : Ω) :
    σMin ≤ γ t ω ∧ γ t ω ≤ σMax := hγ.2 t ω

/-- The credal family `Γ_{σMin, σMax}` of admissible volatility uncertainty scenarios. -/
def volatilityScenarioSet (ℱ : Filtration ℝ≥0 mΩ) (σMin σMax : ℝ) :
    Set (ℝ≥0 → Ω → ℝ) :=
  {γ | IsVolatilityScenario ℱ σMin σMax γ}

/-- Membership in `volatilityScenarioSet`. -/
@[simp, grind =]
theorem mem_volatilityScenarioSet_iff {ℱ : Filtration ℝ≥0 mΩ} {σMin σMax : ℝ}
    {γ : ℝ≥0 → Ω → ℝ} :
    γ ∈ volatilityScenarioSet ℱ σMin σMax ↔ IsVolatilityScenario ℱ σMin σMax γ := by rfl

/-- Constant volatility `γ t ω = v` is a volatility scenario whenever `v ∈ [σMin, σMax]`. -/
theorem isVolatilityScenario_const (ℱ : Filtration ℝ≥0 mΩ) {σMin σMax v : ℝ}
    (hv : v ∈ Set.Icc σMin σMax) :
    IsVolatilityScenario ℱ σMin σMax (fun _ _ ↦ v) :=
  ⟨show StronglyMeasurable[ℱ.predictable] (fun _ : ℝ≥0 × Ω ↦ v) from stronglyMeasurable_const,
    fun _ _ ↦ hv⟩

/-- The volatility scenario set `volatilityScenarioSet ℱ σMin σMax` is nonempty whenever
`σMin ≤ σMax`. -/
theorem nonempty_volatilityScenarioSet (ℱ : Filtration ℝ≥0 mΩ) {σMin σMax : ℝ}
    (hσ : σMin ≤ σMax) :
    (volatilityScenarioSet ℱ σMin σMax).Nonempty :=
  ⟨fun _ _ ↦ σMin, isVolatilityScenario_const ℱ ⟨le_rfl, hσ⟩⟩

/-- **Conjugate variance process** `ρ_t = γ_t⁻²` linking `B_t` and `\tilde{B}_t` via
`d\tilde{B}_t = ρ_t dB_t`. -/
def conjVarianceProcess (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ((γ t ω) ^ 2)⁻¹

/-- Pointwise evaluation of `conjVarianceProcess`. -/
@[grind =]
theorem conjVarianceProcess_apply (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    conjVarianceProcess γ t ω = ((γ t ω) ^ 2)⁻¹ := by rfl

/-- Strict positivity of `conjVarianceProcess γ t ω` when `0 < σMin`. -/
theorem conjVarianceProcess_pos {ℱ : Filtration ℝ≥0 mΩ} {σMin σMax : ℝ} (hσ0 : 0 < σMin)
    {γ : ℝ≥0 → Ω → ℝ} (hγ : IsVolatilityScenario ℱ σMin σMax γ) (t : ℝ≥0) (ω : Ω) :
    0 < conjVarianceProcess γ t ω := by
  have hpos : 0 < γ t ω := lt_of_lt_of_le hσ0 (hγ.2 t ω).1
  rw [conjVarianceProcess_apply]
  exact inv_pos.mpr (sq_pos_of_pos hpos)

/-- Interval bounds `(σMax²)⁻¹ ≤ ρ_t ≤ (σMin²)⁻¹` for `conjVarianceProcess`. -/
theorem conjVarianceProcess_mem_Icc {ℱ : Filtration ℝ≥0 mΩ} {σMin σMax : ℝ} (hσ0 : 0 < σMin)
    {γ : ℝ≥0 → Ω → ℝ} (hγ : IsVolatilityScenario ℱ σMin σMax γ) (t : ℝ≥0) (ω : Ω) :
    conjVarianceProcess γ t ω ∈ Set.Icc ((σMax ^ 2)⁻¹) ((σMin ^ 2)⁻¹) := by
  obtain ⟨hlo, hhi⟩ := hγ.2 t ω
  have hpos : 0 < γ t ω := lt_of_lt_of_le hσ0 hlo
  have hsq_lo : σMin ^ 2 ≤ (γ t ω) ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_pos hσ0, abs_of_pos hpos]; exact hlo)
  have hsq_hi : (γ t ω) ^ 2 ≤ σMax ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_pos hpos, abs_of_pos (lt_of_lt_of_le hpos hhi)]; exact hhi)
  refine ⟨?_, ?_⟩
  · exact inv_anti₀ (sq_pos_of_pos hpos) hsq_hi
  · exact inv_anti₀ (sq_pos_of_pos hσ0) hsq_lo

/-- Fundamental cancellation `ρ_t * γ_t² = 1` for `0 < σMin`. -/
theorem conjVarianceProcess_mul_sq {ℱ : Filtration ℝ≥0 mΩ} {σMin σMax : ℝ} (hσ0 : 0 < σMin)
    {γ : ℝ≥0 → Ω → ℝ} (hγ : IsVolatilityScenario ℱ σMin σMax γ) (t : ℝ≥0) (ω : Ω) :
    conjVarianceProcess γ t ω * (γ t ω) ^ 2 = 1 := by
  have hpos : 0 < γ t ω := lt_of_lt_of_le hσ0 (hγ.2 t ω).1
  rw [conjVarianceProcess_apply]
  exact inv_mul_cancel₀ (sq_pos_of_pos hpos).ne'

/-- `conjVarianceProcess γ` is strongly predictable whenever `γ` is. -/
theorem isStronglyPredictable_conjVarianceProcess {ℱ : Filtration ℝ≥0 mΩ} {γ : ℝ≥0 → Ω → ℝ}
    (hγ : IsStronglyPredictable ℱ γ) :
    IsStronglyPredictable ℱ (conjVarianceProcess γ) := by
  change StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ ((γ p.1 p.2) ^ 2)⁻¹)
  exact ((hγ.pow 2).measurable.inv).stronglyMeasurable

/-- Every bounded strongly predictable process belongs to `LocallyBrownianIntegrable ℱ P`
under any measure `P`. -/
theorem locallyBrownianIntegrable_of_bdd {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H)
    {K : ℝ} (hHb : ∀ t ω, |H t ω| ≤ K) :
    LocallyBrownianIntegrable ℱ P H := by
  refine ⟨hH, .of_forall fun ω T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have : Fact (nnvolume (Set.Ioc 0 T) < ∞) := ⟨measure_Ioc_lt_top⟩
  have hmeas : AEStronglyMeasurable (fun s ↦ H s ω) (nnvolume.restrict (Set.Ioc 0 T)) :=
    ((hH.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  exact MemLp.of_bound hmeas K (.of_forall fun s ↦ by
    simpa [Real.norm_eq_abs] using hHb s ω)

/-- Any volatility scenario `γ ∈ Γ_{σMin, σMax}` is locally Brownian-integrable. -/
theorem locallyBrownianIntegrable_of_isVolatilityScenario {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {σMin σMax : ℝ}
    {γ : ℝ≥0 → Ω → ℝ} (hγ : IsVolatilityScenario ℱ σMin σMax γ) :
    LocallyBrownianIntegrable ℱ P γ :=
  locallyBrownianIntegrable_of_bdd hγ.1 (K := max |σMin| |σMax|) fun t ω ↦
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hγ.2 t ω).1),
      (hγ.2 t ω).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

/-- The reciprocal volatility process `γ⁻¹` is locally Brownian-integrable when `0 < σMin`. -/
theorem locallyBrownianIntegrable_inv_of_isVolatilityScenario {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {σMin σMax : ℝ} (hσ0 : 0 < σMin)
    {γ : ℝ≥0 → Ω → ℝ} (hγ : IsVolatilityScenario ℱ σMin σMax γ) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ (γ t ω)⁻¹) := by
  have hinv_pred : IsStronglyPredictable ℱ (fun t ω ↦ (γ t ω)⁻¹) := by
    change StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (γ p.1 p.2)⁻¹)
    exact (hγ.1.measurable.inv).stronglyMeasurable
  refine locallyBrownianIntegrable_of_bdd hinv_pred (K := σMin⁻¹) fun t ω ↦ ?_
  have hpos : 0 < γ t ω := lt_of_lt_of_le hσ0 (hγ.2 t ω).1
  rw [abs_of_pos (inv_pos.mpr hpos)]
  exact inv_anti₀ hσ0 (hγ.2 t ω).1

end VolatilityScenarios

/-! ### 2. Canonical 2D G-Brownian realization and extended G-generator -/

section CanonicalGBrownian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Primary `G`-Brownian motion component `B_t^γ = ∫_0^t γ_s dW_s` under scenario `γ`. -/
noncomputable def gBrownian (hW : IsFilteredPreBrownianReal ℱ W P)
    (γ : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  hW.localItoIntegral γ

/-- Pointwise evaluation of the primary `G`-Brownian motion component. -/
theorem gBrownian_apply (hW : IsFilteredPreBrownianReal ℱ W P)
    (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    gBrownian hW γ t ω = hW.localItoIntegral γ t ω := by rfl

/-- Conjugate `G`-Brownian motion component `\tilde{B}_t^γ = ∫_0^t γ_s⁻¹ dW_s`. -/
noncomputable def conjGBrownian (hW : IsFilteredPreBrownianReal ℱ W P)
    (γ : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  hW.localItoIntegral (fun t ω ↦ (γ t ω)⁻¹)

/-- Pointwise evaluation of the conjugate `G`-Brownian motion component. -/
theorem conjGBrownian_apply (hW : IsFilteredPreBrownianReal ℱ W P)
    (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    conjGBrownian hW γ t ω = hW.localItoIntegral (fun s ω' ↦ (γ s ω')⁻¹) t ω := by rfl

/-- Quadratic variation `\langle B^γ \rangle_t = ∫_0^t γ_s² ds`. -/
noncomputable def gBrownianQuadVar (γ : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  itoQuadVar γ

/-- Pointwise integral evaluation of the quadratic variation `\langle B^γ \rangle_t`. -/
theorem gBrownianQuadVar_apply (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    gBrownianQuadVar γ t ω = ∫ s in Set.Ioc 0 t, (γ s ω) ^ 2 ∂nnvolume := by
  rw [gBrownianQuadVar, itoQuadVar_apply]

/-- Cross-variation `\langle B^γ, \tilde{B}^γ \rangle_t = ∫_0^t γ_s · γ_s⁻¹ ds`. -/
noncomputable def gBrownianCovar (γ : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  itoCovariation γ (fun t ω ↦ (γ t ω)⁻¹)

/-- Pointwise evaluation of the cross-variation `\langle B^γ, \tilde{B}^γ \rangle_t`. -/
theorem gBrownianCovar_apply (γ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    gBrownianCovar γ t ω = itoCovariation γ (fun s ω' ↦ (γ s ω')⁻¹) t ω := by rfl

/-- Quadratic variation `\langle B^γ \rangle_t` lies in `[σMin² t, σMax² t]`. -/
theorem gBrownianQuadVar_mem_Icc {σMin σMax : ℝ} (hσ0 : 0 < σMin)
    {γ : ℝ≥0 → Ω → ℝ} (hγ : IsVolatilityScenario ℱ σMin σMax γ) (t : ℝ≥0) (ω : Ω) :
    gBrownianQuadVar γ t ω ∈ Set.Icc (σMin ^ 2 * (t : ℝ)) (σMax ^ 2 * (t : ℝ)) := by
  have hmeas : IntegrableOn (fun s ↦ (γ s ω) ^ 2) (Set.Ioc 0 t) nnvolume := by
    have hstr : StronglyMeasurable (fun s ↦ (γ s ω) ^ 2) :=
      ((hγ.1.pow 2).mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const) |>.stronglyMeasurable
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := σMax ^ 2))
      hstr.aestronglyMeasurable (.of_forall fun s ↦ ?_)
    have hpos : 0 < γ s ω := lt_of_lt_of_le hσ0 (hγ.2 s ω).1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (by
      rw [abs_of_pos hpos, abs_of_pos (lt_of_lt_of_le hpos (hγ.2 s ω).2)]; exact (hγ.2 s ω).2)
  rw [gBrownianQuadVar, itoQuadVar_apply]
  have hconst_int (c : ℝ) : ∫ _ in Set.Ioc 0 t, c ∂nnvolume = c * (t : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [← hconst_int (σMin ^ 2)]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hmeas
      measurableSet_Ioc fun s _ ↦ ?_
    have hpos : 0 < γ s ω := lt_of_lt_of_le hσ0 (hγ.2 s ω).1
    exact sq_le_sq.mpr (by rw [abs_of_pos hσ0, abs_of_pos hpos]; exact (hγ.2 s ω).1)
  · rw [← hconst_int (σMax ^ 2)]
    refine setIntegral_mono_on hmeas (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc fun s _ ↦ ?_
    have hpos : 0 < γ s ω := lt_of_lt_of_le hσ0 (hγ.2 s ω).1
    exact sq_le_sq.mpr (by
      rw [abs_of_pos hpos, abs_of_pos (lt_of_lt_of_le hpos (hγ.2 s ω).2)]; exact (hγ.2 s ω).2)

/-- For a constant volatility scenario `γ ≡ v`, `\langle B^v \rangle_t = v² t`. -/
theorem gBrownianQuadVar_const_eq (v : ℝ) (t : ℝ≥0) (ω : Ω) :
    gBrownianQuadVar (fun _ _ ↦ v) t ω = v ^ 2 * (t : ℝ) := by
  rw [gBrownianQuadVar, itoQuadVar_apply, setIntegral_const, smul_eq_mul, Measure.real_def,
    nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, mul_comm]

/-- Cross-variation `\langle B^γ, \tilde{B}^γ \rangle_t = t` identically for every positive
volatility scenario. -/
theorem gBrownianCovar_eq_time {σMin σMax : ℝ} (hσ0 : 0 < σMin)
    {γ : ℝ≥0 → Ω → ℝ} (hγ : IsVolatilityScenario ℱ σMin σMax γ) (t : ℝ≥0) (ω : Ω) :
    gBrownianCovar γ t ω = (t : ℝ) := by
  rw [gBrownianCovar, itoCovariation_apply]
  have hfun : (fun s ↦ γ s ω * (γ s ω)⁻¹) = fun _ ↦ (1 : ℝ) := by
    ext s
    exact mul_inv_cancel₀ (lt_of_lt_of_le hσ0 (hγ.2 s ω).1).ne'
  rw [hfun, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
    ENNReal.coe_toReal, mul_one]

/-- Differential relation `d\tilde{B}_t = ρ_t dB_t` (Remark 2.9 of `arXiv:2206.05991v1`):
integrating `ρ_s γ_s` against `W` coincides with `\tilde{B}_t^γ`. -/
theorem conjGBrownian_eq_localItoIntegral_conjVariance (hW : IsFilteredPreBrownianReal ℱ W P)
    {σMin σMax : ℝ} (hσ0 : 0 < σMin) {γ : ℝ≥0 → Ω → ℝ}
    (hγ : IsVolatilityScenario ℱ σMin σMax γ) :
    conjGBrownian hW γ =
      hW.localItoIntegral (fun s ω ↦ conjVarianceProcess γ s ω * γ s ω) := by
  have heq : (fun s ω ↦ (γ s ω)⁻¹) = fun s ω ↦ conjVarianceProcess γ s ω * γ s ω := by
    ext s ω
    have hpos : 0 < γ s ω := lt_of_lt_of_le hσ0 (hγ.2 s ω).1
    rw [conjVarianceProcess_apply]
    field_simp [hpos.ne']
  rw [conjGBrownian, heq]

/-- Quadratic-variation integral identity `∫_0^t ρ_s d\langle B^γ \rangle_s = t`. -/
theorem integral_conjVariance_quadVar_eq_time {σMin σMax : ℝ} (hσ0 : 0 < σMin)
    {γ : ℝ≥0 → Ω → ℝ} (hγ : IsVolatilityScenario ℱ σMin σMax γ) (t : ℝ≥0) (ω : Ω) :
    ∫ s in Set.Ioc 0 t, conjVarianceProcess γ s ω * (γ s ω) ^ 2 ∂nnvolume = (t : ℝ) := by
  have hfun : (fun s ↦ conjVarianceProcess γ s ω * (γ s ω) ^ 2) = fun _ ↦ (1 : ℝ) := by
    ext s; exact conjVarianceProcess_mul_sq hσ0 hγ s ω
  rw [hfun, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
    ENNReal.coe_toReal, mul_one]

/-- **Extended `\tilde{G}` generator** on `2 × 2` matrices (`0 < σMin ≤ σMax`):
`\tilde{G}(A) = \frac{1}{2} \sup_{v ∈ [σMin², σMax²]} \mathrm{Tr}[A \begin{pmatrix} v & 1 \\
1 & v⁻¹ \end{pmatrix}]`. -/
noncomputable def extendedGGenerator (σMin σMax : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (1 / 2) * sSup ((fun v : ℝ ↦ A 0 0 * v + (A 0 1 + A 1 0) + A 1 1 * v⁻¹) ''
    Set.Icc (σMin ^ 2) (σMax ^ 2))

/-- Unfolding formula for `extendedGGenerator`. -/
theorem extendedGGenerator_apply (σMin σMax : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    extendedGGenerator σMin σMax A =
      (1 / 2) * sSup ((fun v : ℝ ↦ A 0 0 * v + (A 0 1 + A 1 0) + A 1 1 * v⁻¹) ''
        Set.Icc (σMin ^ 2) (σMax ^ 2)) := by rfl

/-- Evaluation of `extendedGGenerator` on zero matrix vanishes. -/
@[simp]
theorem extendedGGenerator_zero (σMin σMax : ℝ) :
    extendedGGenerator σMin σMax 0 = 0 := by
  rw [extendedGGenerator]
  have h0 : sSup ((fun v : ℝ ↦
      (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * v +
        ((0 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 + (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 0) +
        (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * v⁻¹) '' Set.Icc (σMin ^ 2) (σMax ^ 2)) = 0 :=
    le_antisymm (Real.sSup_nonpos (by rintro _ ⟨_, _, rfl⟩; simp))
      (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; simp))
  rw [h0, mul_zero]

end CanonicalGBrownian

/-! ### 3. Extended sublinear expectation and symmetric G-martingales -/

section ExtendedExpectationAndMartingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Extended sublinear expectation** `\mathbb{E}^{\tilde{G}}[X] := \sup_{γ ∈ Γ}
\int X^γ dP` on scenario-indexed random variables `X : (ℝ≥0 → Ω → ℝ) → Ω → ℝ`. -/
noncomputable def extendedUpperExp (P : Measure Ω) (Γ : Set (ℝ≥0 → Ω → ℝ))
    (X : (ℝ≥0 → Ω → ℝ) → Ω → ℝ) : ℝ :=
  sSup ((fun γ ↦ ∫ ω, X γ ω ∂P) '' Γ)

/-- Pointwise evaluation of `extendedUpperExp`. -/
@[grind =]
theorem extendedUpperExp_apply (P : Measure Ω) (Γ : Set (ℝ≥0 → Ω → ℝ))
    (X : (ℝ≥0 → Ω → ℝ) → Ω → ℝ) :
    extendedUpperExp P Γ X = sSup ((fun γ ↦ ∫ ω, X γ ω ∂P) '' Γ) := by rfl

/-- **Conjugate lower expectation** `\mathcal{E}[X] := -\mathbb{E}^{\tilde{G}}[-X]`. -/
noncomputable def extendedLowerExp (P : Measure Ω) (Γ : Set (ℝ≥0 → Ω → ℝ))
    (X : (ℝ≥0 → Ω → ℝ) → Ω → ℝ) : ℝ :=
  ProbabilityTheory.lowerExpectation (extendedUpperExp P Γ) X

/-- Pointwise evaluation `extendedLowerExp P Γ X = -extendedUpperExp P Γ (-X)`. -/
@[grind =]
theorem extendedLowerExp_apply (P : Measure Ω) (Γ : Set (ℝ≥0 → Ω → ℝ))
    (X : (ℝ≥0 → Ω → ℝ) → Ω → ℝ) :
    extendedLowerExp P Γ X = -extendedUpperExp P Γ (-X) := by
  rw [extendedLowerExp, lowerExpectation_apply]

/-- Constant preservation `extendedUpperExp P Γ (fun _ _ ↦ c) = c` on a nonempty scenario set
under a probability measure `P`. -/
theorem extendedUpperExp_const {P : Measure Ω} [IsProbabilityMeasure P]
    {Γ : Set (ℝ≥0 → Ω → ℝ)} (hΓ : Γ.Nonempty) (c : ℝ) :
    extendedUpperExp P Γ (fun _ _ ↦ c) = c := by
  rw [extendedUpperExp_apply]
  have himg : ((fun γ ↦ ∫ _ : Ω, c ∂P) '' Γ) = {c} := by
    ext x
    simp only [mem_image, integral_const, probReal_univ, one_smul, mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨hΓ.some, hΓ.some_mem, h.symm⟩⟩
  rw [himg, csSup_singleton]

/-- Property (1) of `\mathcal{E}` (Section 3, eq. (1)): `\mathcal{E}[c] = c` for all `c : ℝ`. -/
theorem extendedLowerExp_const {P : Measure Ω} [IsProbabilityMeasure P]
    {Γ : Set (ℝ≥0 → Ω → ℝ)} (hΓ : Γ.Nonempty) (c : ℝ) :
    extendedLowerExp P Γ (fun _ _ ↦ c) = c := by
  rw [extendedLowerExp_apply, show -(fun (_ : ℝ≥0 → Ω → ℝ) (_ : Ω) ↦ c) = fun _ _ ↦ -c by rfl,
    extendedUpperExp_const hΓ (-c), neg_neg]

/-- Predicate that a scenario observable `X` is `P`-integrable for every `γ ∈ Γ` and has bounded
above and below scenario expectations across `Γ`. -/
def IsScenarioIntegrableBdd (P : Measure Ω) (Γ : Set (ℝ≥0 → Ω → ℝ))
    (X : (ℝ≥0 → Ω → ℝ) → Ω → ℝ) : Prop :=
  (∀ γ ∈ Γ, Integrable (X γ) P) ∧
    BddAbove ((fun γ ↦ ∫ ω, X γ ω ∂P) '' Γ) ∧
    BddBelow ((fun γ ↦ ∫ ω, X γ ω ∂P) '' Γ)

/-- Characterization of `IsScenarioIntegrableBdd`. -/
@[grind =]
theorem isScenarioIntegrableBdd_iff {P : Measure Ω} {Γ : Set (ℝ≥0 → Ω → ℝ)}
    {X : (ℝ≥0 → Ω → ℝ) → Ω → ℝ} :
    IsScenarioIntegrableBdd P Γ X ↔
      (∀ γ ∈ Γ, Integrable (X γ) P) ∧
        BddAbove ((fun γ ↦ ∫ ω, X γ ω ∂P) '' Γ) ∧
        BddBelow ((fun γ ↦ ∫ ω, X γ ω ∂P) '' Γ) := by rfl

/-- Constant observables satisfy `IsScenarioIntegrableBdd` under a probability measure. -/
theorem isScenarioIntegrableBdd_const {P : Measure Ω} [IsProbabilityMeasure P]
    (Γ : Set (ℝ≥0 → Ω → ℝ)) (c : ℝ) :
    IsScenarioIntegrableBdd P Γ (fun _ _ ↦ c) := by
  refine ⟨fun _ _ ↦ integrable_const c, ?_, ?_⟩
  · refine ⟨c, ?_⟩; rintro _ ⟨_, _, rfl⟩; simp
  · refine ⟨c, ?_⟩; rintro _ ⟨_, _, rfl⟩; simp

/-- `IsScenarioIntegrableBdd` is closed under addition. -/
theorem IsScenarioIntegrableBdd.add {P : Measure Ω} {Γ : Set (ℝ≥0 → Ω → ℝ)}
    {X Y : (ℝ≥0 → Ω → ℝ) → Ω → ℝ}
    (hX : IsScenarioIntegrableBdd P Γ X) (hY : IsScenarioIntegrableBdd P Γ Y) :
    IsScenarioIntegrableBdd P Γ (X + Y) := by
  obtain ⟨M₁, hM₁⟩ := hX.2.1
  obtain ⟨M₂, hM₂⟩ := hY.2.1
  obtain ⟨m₁, hm₁⟩ := hX.2.2
  obtain ⟨m₂, hm₂⟩ := hY.2.2
  refine ⟨fun γ hγ ↦ (hX.1 γ hγ).add (hY.1 γ hγ), ⟨M₁ + M₂, ?_⟩, ⟨m₁ + m₂, ?_⟩⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    change ∫ ω, (X γ ω + Y γ ω) ∂P ≤ _
    rw [integral_add (hX.1 γ hγ) (hY.1 γ hγ)]
    exact add_le_add (hM₁ ⟨γ, hγ, rfl⟩) (hM₂ ⟨γ, hγ, rfl⟩)
  · rintro _ ⟨γ, hγ, rfl⟩
    change _ ≤ ∫ ω, (X γ ω + Y γ ω) ∂P
    rw [integral_add (hX.1 γ hγ) (hY.1 γ hγ)]
    exact add_le_add (hm₁ ⟨γ, hγ, rfl⟩) (hm₂ ⟨γ, hγ, rfl⟩)

/-- `IsScenarioIntegrableBdd` is closed under real scalar multiplication. -/
theorem IsScenarioIntegrableBdd.smul {P : Measure Ω} {Γ : Set (ℝ≥0 → Ω → ℝ)}
    (c : ℝ) {X : (ℝ≥0 → Ω → ℝ) → Ω → ℝ} (hX : IsScenarioIntegrableBdd P Γ X) :
    IsScenarioIntegrableBdd P Γ (c • X) := by
  obtain ⟨M, hM⟩ := hX.2.1
  obtain ⟨m, hm⟩ := hX.2.2
  refine ⟨fun γ hγ ↦ (hX.1 γ hγ).smul c, ?_, ?_⟩
  · rcases le_or_gt 0 c with hc | hc
    · refine ⟨c * M, ?_⟩
      rintro _ ⟨γ, hγ, rfl⟩
      change ∫ ω, c • X γ ω ∂P ≤ _
      rw [integral_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hM ⟨γ, hγ, rfl⟩) hc
    · refine ⟨c * m, ?_⟩
      rintro _ ⟨γ, hγ, rfl⟩
      change ∫ ω, c • X γ ω ∂P ≤ _
      rw [integral_smul, smul_eq_mul]
      exact mul_le_mul_of_nonpos_left (hm ⟨γ, hγ, rfl⟩) hc.le
  · rcases le_or_gt 0 c with hc | hc
    · refine ⟨c * m, ?_⟩
      rintro _ ⟨γ, hγ, rfl⟩
      change _ ≤ ∫ ω, c • X γ ω ∂P
      rw [integral_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hm ⟨γ, hγ, rfl⟩) hc
    · refine ⟨c * M, ?_⟩
      rintro _ ⟨γ, hγ, rfl⟩
      change _ ≤ ∫ ω, c • X γ ω ∂P
      rw [integral_smul, smul_eq_mul]
      exact mul_le_mul_of_nonpos_left (hM ⟨γ, hγ, rfl⟩) hc.le

/-- `IsScenarioIntegrableBdd` is closed under negation. -/
theorem IsScenarioIntegrableBdd.neg {P : Measure Ω} {Γ : Set (ℝ≥0 → Ω → ℝ)}
    {X : (ℝ≥0 → Ω → ℝ) → Ω → ℝ} (hX : IsScenarioIntegrableBdd P Γ X) :
    IsScenarioIntegrableBdd P Γ (-X) := by
  simpa using hX.smul (-1 : ℝ)

/-- The linear space `\mathcal{H}` of `P`-integrable scenario observables with bounded scenario
expectations across `Γ` (Definition 2.1 of `arXiv:2206.05991`). -/
def scenarioObservableSubmodule (P : Measure Ω) [IsProbabilityMeasure P]
    (Γ : Set (ℝ≥0 → Ω → ℝ)) : Submodule ℝ ((ℝ≥0 → Ω → ℝ) → Ω → ℝ) where
  carrier := {X | IsScenarioIntegrableBdd P Γ X}
  add_mem' hX hY := hX.add hY
  zero_mem' := isScenarioIntegrableBdd_const Γ 0
  smul_mem' c _ hX := hX.smul c

/-- Unit observable `1` inside `scenarioObservableSubmodule P Γ`. -/
def scenarioUnitObservable (P : Measure Ω) [IsProbabilityMeasure P]
    (Γ : Set (ℝ≥0 → Ω → ℝ)) : scenarioObservableSubmodule P Γ :=
  ⟨fun _ _ ↦ 1, isScenarioIntegrableBdd_const Γ 1⟩

/-- **Sublinear expectation verification** (Definition 2.1 & Theorem 2.2 of `arXiv:2206.05991`):
`extendedUpperExp P Γ` is an `IsSublinearExpectation` on `scenarioObservableSubmodule P Γ`. -/
theorem isSublinearExpectation_extendedUpperExp {P : Measure Ω} [IsProbabilityMeasure P]
    {Γ : Set (ℝ≥0 → Ω → ℝ)} (hΓ : Γ.Nonempty) :
    IsSublinearExpectation (scenarioUnitObservable P Γ)
      (fun X : scenarioObservableSubmodule P Γ ↦ extendedUpperExp P Γ X.1) := by
  have hne : ∀ X : scenarioObservableSubmodule P Γ,
      ((fun γ ↦ ∫ ω, X.1 γ ω ∂P) '' Γ).Nonempty := fun X ↦ hΓ.image _
  rw [isSublinearExpectation_iff, isNonlinearExpectation_iff]
  refine ⟨⟨fun X Y hXY ↦ ?_, fun c ↦ ?_⟩, Subadditive.isSublinear_iff.mpr ⟨fun X Y ↦ ?_,
    fun c X hc ↦ ?_⟩⟩
  · refine csSup_le (hne X) ?_
    rintro _ ⟨γ, hγ, rfl⟩
    refine le_trans ?_ (le_csSup Y.2.2.1 ⟨γ, hγ, rfl⟩)
    exact integral_mono (X.2.1 γ hγ) (Y.2.1 γ hγ) (hXY γ)
  · have hceq : (↑(c • scenarioUnitObservable P Γ) : (ℝ≥0 → Ω → ℝ) → Ω → ℝ) =
        fun _ _ ↦ c := by ext; simp [scenarioUnitObservable]
    rw [hceq]
    exact extendedUpperExp_const (P := P) hΓ c
  · refine csSup_le (hne (X + Y)) ?_
    rintro _ ⟨γ, hγ, rfl⟩
    change ∫ ω, (X.1 γ ω + Y.1 γ ω) ∂P ≤ _
    rw [integral_add (X.2.1 γ hγ) (Y.2.1 γ hγ)]
    exact add_le_add (le_csSup X.2.2.1 ⟨γ, hγ, rfl⟩) (le_csSup Y.2.2.1 ⟨γ, hγ, rfl⟩)
  · rcases eq_or_lt_of_le hc with rfl | hpos
    · simp only [zero_smul, zero_mul]
      exact extendedUpperExp_const (P := P) hΓ 0
    · refine le_antisymm ?_ ?_
      · refine csSup_le (hne (c • X)) ?_
        rintro _ ⟨γ, hγ, rfl⟩
        change ∫ ω, c • X.1 γ ω ∂P ≤ _
        rw [integral_smul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (le_csSup X.2.2.1 ⟨γ, hγ, rfl⟩) hc
      · rw [← le_div_iff₀' hpos]
        refine csSup_le (hne X) ?_
        rintro _ ⟨γ, hγ, rfl⟩
        rw [le_div_iff₀' hpos]
        have hmem : c * ∫ ω, X.1 γ ω ∂P ∈ (fun γ' ↦ ∫ ω, (c • X).1 γ' ω ∂P) '' Γ :=
          ⟨γ, hγ, by change ∫ ω, c • X.1 γ ω ∂P = _; rw [integral_smul, smul_eq_mul]⟩
        exact le_csSup (c • X).2.2.1 hmem

/-- Property (2) of `\mathcal{E}` (Section 3, eq. (2)): monotonicity `\mathcal{E}[X] ≥
\mathcal{E}[Y]` whenever `Y ≤ X` on `Γ`. -/
theorem extendedLowerExp_mono {P : Measure Ω} [IsProbabilityMeasure P]
    {Γ : Set (ℝ≥0 → Ω → ℝ)} (hΓ : Γ.Nonempty)
    {X Y : (ℝ≥0 → Ω → ℝ) → Ω → ℝ}
    (hX : IsScenarioIntegrableBdd P Γ X) (hY : IsScenarioIntegrableBdd P Γ Y)
    (hYX : ∀ γ ∈ Γ, ∀ ω, Y γ ω ≤ X γ ω) :
    extendedLowerExp P Γ Y ≤ extendedLowerExp P Γ X := by
  classical
  have hsub := isSublinearExpectation_extendedUpperExp (P := P) hΓ
  let mask (Z : (ℝ≥0 → Ω → ℝ) → Ω → ℝ) : (ℝ≥0 → Ω → ℝ) → Ω → ℝ :=
    fun γ ω ↦ if γ ∈ Γ then Z γ ω else 0
  have hmask_bdd {Z : (ℝ≥0 → Ω → ℝ) → Ω → ℝ} (hZ : IsScenarioIntegrableBdd P Γ Z) :
      IsScenarioIntegrableBdd P Γ (mask Z) := by
    refine ⟨fun γ hγ ↦ (hZ.1 γ hγ).congr (.of_forall fun ω ↦ by simp [mask, hγ]), ?_, ?_⟩
    · convert hZ.2.1 using 1
      ext x; simp only [mem_image]
      exact ⟨fun ⟨γ, hγ, h⟩ ↦ ⟨γ, hγ, by simpa [mask, hγ] using h⟩,
        fun ⟨γ, hγ, h⟩ ↦ ⟨γ, hγ, by simpa [mask, hγ] using h⟩⟩
    · convert hZ.2.2 using 1
      ext x; simp only [mem_image]
      exact ⟨fun ⟨γ, hγ, h⟩ ↦ ⟨γ, hγ, by simpa [mask, hγ] using h⟩,
        fun ⟨γ, hγ, h⟩ ↦ ⟨γ, hγ, by simpa [mask, hγ] using h⟩⟩
  have hmask_eq {Z : (ℝ≥0 → Ω → ℝ) → Ω → ℝ} :
      extendedLowerExp P Γ Z = extendedLowerExp P Γ (mask Z) := by
    simp only [extendedLowerExp_apply, extendedUpperExp_apply]
    congr 2; ext x; simp only [mem_image, Pi.neg_apply]
    exact ⟨fun ⟨γ, hγ, h⟩ ↦ ⟨γ, hγ, by simpa [mask, hγ] using h⟩,
      fun ⟨γ, hγ, h⟩ ↦ ⟨γ, hγ, by simpa [mask, hγ] using h⟩⟩
  rw [hmask_eq (Z := Y), hmask_eq (Z := X)]
  let X' : scenarioObservableSubmodule P Γ := ⟨mask X, hmask_bdd hX⟩
  let Y' : scenarioObservableSubmodule P Γ := ⟨mask Y, hmask_bdd hY⟩
  have hle : Y' ≤ X' := fun γ ω ↦ by
    by_cases hγ : γ ∈ Γ
    · simp only [Y', X', mask, ite_eq_left hγ]; exact hYX γ hγ ω
    · simp [Y', X', mask, hγ]
  have hm := hsub.lowerExpectation_mono hle
  rw [extendedLowerExp_apply, extendedLowerExp_apply]
  rwa [lowerExpectation_apply, lowerExpectation_apply] at hm

/-- Property (3) of `\mathcal{E}` (Section 3, eq. (3)): positive homogeneity
`\mathcal{E}[λ X] = λ \mathcal{E}[X]` for `λ ≥ 0`. -/
theorem extendedLowerExp_smul_of_nonneg {P : Measure Ω} [IsProbabilityMeasure P]
    {Γ : Set (ℝ≥0 → Ω → ℝ)} (hΓ : Γ.Nonempty)
    {X : (ℝ≥0 → Ω → ℝ) → Ω → ℝ} (hX : IsScenarioIntegrableBdd P Γ X)
    {c : ℝ} (hc : 0 ≤ c) :
    extendedLowerExp P Γ (c • X) = c * extendedLowerExp P Γ X := by
  have hsub := isSublinearExpectation_extendedUpperExp (P := P) hΓ
  let X' : scenarioObservableSubmodule P Γ := ⟨X, hX⟩
  have hm := hsub.lowerExpectation_smul_of_nonneg hc X'
  rw [extendedLowerExp_apply, extendedLowerExp_apply]
  rwa [lowerExpectation_apply, lowerExpectation_apply] at hm

/-- Property (4) of `\mathcal{E}` (Section 3, eq. (4)): superadditivity difference bound
`\mathcal{E}[X] - \mathcal{E}[Y] ≥ \mathcal{E}[X - Y]`. -/
theorem extendedLowerExp_sub_ge {P : Measure Ω} [IsProbabilityMeasure P]
    {Γ : Set (ℝ≥0 → Ω → ℝ)} (hΓ : Γ.Nonempty)
    {X Y : (ℝ≥0 → Ω → ℝ) → Ω → ℝ}
    (hX : IsScenarioIntegrableBdd P Γ X) (hY : IsScenarioIntegrableBdd P Γ Y) :
    extendedLowerExp P Γ (X - Y) ≤ extendedLowerExp P Γ X - extendedLowerExp P Γ Y := by
  have hsub := isSublinearExpectation_extendedUpperExp (P := P) hΓ
  let X' : scenarioObservableSubmodule P Γ := ⟨X, hX⟩
  let Y' : scenarioObservableSubmodule P Γ := ⟨Y, hY⟩
  have h := hsub.add_lowerExpectation_le (X' - Y') Y'
  rw [sub_add_cancel, lowerExpectation_apply, lowerExpectation_apply, lowerExpectation_apply] at h
  rw [extendedLowerExp_apply, extendedLowerExp_apply, extendedLowerExp_apply]
  exact le_sub_iff_add_le.mpr h

/-- **Symmetric G-martingale** (Definition in Section 2 of `arXiv:2206.05991`): a scenario-indexed
process `M` that is an `(ℱ, P)`-martingale under every volatility scenario `γ ∈ Γ`. -/
def IsSymmetricGMartingale (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (Γ : Set (ℝ≥0 → Ω → ℝ)) (M : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ γ ∈ Γ, Martingale (M γ) ℱ P

/-- Characterization of `IsSymmetricGMartingale`. -/
@[grind =]
theorem isSymmetricGMartingale_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Γ : Set (ℝ≥0 → Ω → ℝ)} {M : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ} :
    IsSymmetricGMartingale ℱ P Γ M ↔ ∀ γ ∈ Γ, Martingale (M γ) ℱ P := by rfl

/-- **Symmetric G-martingale with deterministic initial value `m₀`**: `M` is a symmetric
`G`-martingale and `M γ 0 =ᵐ[P] fun _ ↦ m₀` for every `γ ∈ Γ`. -/
def IsSymmetricGMartingaleFrom (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (Γ : Set (ℝ≥0 → Ω → ℝ)) (m₀ : ℝ) (M : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) : Prop :=
  IsSymmetricGMartingale ℱ P Γ M ∧ ∀ γ ∈ Γ, M γ 0 =ᵐ[P] fun _ ↦ m₀

/-- Characterization of `IsSymmetricGMartingaleFrom`. -/
@[grind =]
theorem isSymmetricGMartingaleFrom_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Γ : Set (ℝ≥0 → Ω → ℝ)} {m₀ : ℝ} {M : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ} :
    IsSymmetricGMartingaleFrom ℱ P Γ m₀ M ↔
      IsSymmetricGMartingale ℱ P Γ M ∧ ∀ γ ∈ Γ, M γ 0 =ᵐ[P] fun _ ↦ m₀ := by rfl

/-- Invariance of `IsSymmetricGMartingaleFrom` under scenario-wise `P`-indistinguishability
when the target process is `ℱ`-strongly adapted. -/
theorem IsSymmetricGMartingaleFrom.congr_of_indist {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Γ : Set (ℝ≥0 → Ω → ℝ)} {m₀ : ℝ} {M₁ M₂ : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hM₁ : IsSymmetricGMartingaleFrom ℱ P Γ m₀ M₁)
    (hM₂_adapt : ∀ γ ∈ Γ, StronglyAdapted ℱ (M₂ γ))
    (hind : ∀ γ ∈ Γ, M₁ γ ≡ᵐ[P] M₂ γ) :
    IsSymmetricGMartingaleFrom ℱ P Γ m₀ M₂ := by
  refine ⟨fun γ hγ ↦ (hM₁.1 γ hγ).congr (hM₂_adapt γ hγ)
      fun t ↦ (hind γ hγ).ae_eq_eval t,
    fun γ hγ ↦ ?_⟩
  filter_upwards [(hind γ hγ).ae_eq_eval 0, hM₁.2 γ hγ] with ω h1 h2
  exact h1.symm.trans h2

/-- Pathwise Lebesgue integration over `(0, t]` preserves `ℱ`-strong adaptedness for strongly
predictable processes. -/
theorem stronglyAdapted_setIntegral_Ioc {ℱ : Filtration ℝ≥0 mΩ} {f : ℝ≥0 → Ω → ℝ}
    (hf : IsStronglyPredictable ℱ f) :
    StronglyAdapted ℱ (fun t ω ↦ ∫ s in Set.Ioc 0 t, f s ω ∂nnvolume) := by
  intro t
  let _ : MeasurableSpace Ω := ℱ t
  have hφ : Measurable (fun p : ℝ≥0 × Ω ↦ ((⟨min p.1 t, min_le_right p.1 t⟩ : Set.Iic t), p.2)) :=
    (measurable_fst.min measurable_const).subtype_mk.prodMk measurable_snd
  have hsm : StronglyMeasurable (Function.uncurry fun s ω ↦ f (min s t) ω) :=
    (hf.isStronglyProgressive t).comp_measurable hφ
  have hint_sm : StronglyMeasurable[ℱ t]
      (fun ω ↦ ∫ s in Set.Ioc 0 t, f (min s t) ω ∂nnvolume) :=
    hsm.integral_prod_left
  have heq :
      (fun ω ↦ ∫ s in Set.Ioc 0 t, f (min s t) ω ∂nnvolume) =
      fun ω ↦ ∫ s in Set.Ioc 0 t, f s ω ∂nnvolume := by
    ext ω
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [min_eq_left hs.2]
  rwa [heq] at hint_sm

/-- A symmetric `G`-martingale starting at `m₀` has constant upper expectation `m₀` at every
horizon `T`. -/
theorem IsSymmetricGMartingaleFrom.extendedUpperExp_eval {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Γ : Set (ℝ≥0 → Ω → ℝ)} (hΓ : Γ.Nonempty)
    {m₀ : ℝ} {M : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hM : IsSymmetricGMartingaleFrom ℱ P Γ m₀ M) (T : ℝ≥0) :
    extendedUpperExp P Γ (fun γ ω ↦ M γ T ω) = m₀ := by
  rw [extendedUpperExp_apply]
  have himg : ((fun γ ↦ ∫ ω, M γ T ω ∂P) '' Γ) = {m₀} := by
    ext x
    simp only [mem_image, mem_singleton_iff]
    refine ⟨?_, fun h ↦ ⟨hΓ.some, hΓ.some_mem, ?_⟩⟩
    · rintro ⟨γ, hγ, rfl⟩
      rw [← setIntegral_univ,
        ((hM.1 γ hγ).setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ).symm,
        setIntegral_univ]
      change ∫ ω, M γ 0 ω ∂P = m₀
      rw [integral_congr_ae (hM.2 γ hγ), integral_const, probReal_univ, one_smul]
    · rw [← setIntegral_univ,
        ((hM.1 hΓ.some hΓ.some_mem).setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T)
          MeasurableSet.univ).symm,
        setIntegral_univ]
      change ∫ ω, M hΓ.some 0 ω ∂P = x
      rw [integral_congr_ae (hM.2 hΓ.some hΓ.some_mem), integral_const, probReal_univ, one_smul, h]
  rw [himg, csSup_singleton]

/-- A symmetric `G`-martingale starting at `m₀` satisfies `IsScenarioIntegrableBdd` at every
horizon `T`. -/
theorem IsSymmetricGMartingaleFrom.isScenarioIntegrableBdd_eval {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Γ : Set (ℝ≥0 → Ω → ℝ)}
    {m₀ : ℝ} {M : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hM : IsSymmetricGMartingaleFrom ℱ P Γ m₀ M) (T : ℝ≥0) :
    IsScenarioIntegrableBdd P Γ (fun γ ω ↦ M γ T ω) := by
  refine ⟨fun γ hγ ↦ (hM.1 γ hγ).integrable T, ⟨m₀, ?_⟩, ⟨m₀, ?_⟩⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    change ∫ ω, M γ T ω ∂P ≤ m₀
    rw [← setIntegral_univ,
      ((hM.1 γ hγ).setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ).symm,
      setIntegral_univ]
    change ∫ ω, M γ 0 ω ∂P ≤ m₀
    rw [integral_congr_ae (hM.2 γ hγ), integral_const, probReal_univ, one_smul]
  · rintro _ ⟨γ, hγ, rfl⟩
    change m₀ ≤ ∫ ω, M γ T ω ∂P
    rw [← setIntegral_univ,
      ((hM.1 γ hγ).setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ).symm,
      setIntegral_univ]
    change m₀ ≤ ∫ ω, M γ 0 ω ∂P
    rw [integral_congr_ae (hM.2 γ hγ), integral_const, probReal_univ, one_smul]

/-- A symmetric `G`-martingale starting at `m₀` has constant lower expectation `m₀` at every
horizon `T`. -/
theorem IsSymmetricGMartingaleFrom.extendedLowerExp_eval {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Γ : Set (ℝ≥0 → Ω → ℝ)} (hΓ : Γ.Nonempty)
    {m₀ : ℝ} {M : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hM : IsSymmetricGMartingaleFrom ℱ P Γ m₀ M) (T : ℝ≥0) :
    extendedLowerExp P Γ (fun γ ω ↦ M γ T ω) = m₀ := by
  have hneg : IsSymmetricGMartingaleFrom ℱ P Γ (-m₀) (fun γ t ω ↦ -M γ t ω) :=
    ⟨fun γ hγ ↦ (hM.1 γ hγ).neg, fun γ hγ ↦ (hM.2 γ hγ).mono fun ω hω ↦ by simp [hω]⟩
  rw [extendedLowerExp_apply]
  change -extendedUpperExp P Γ (fun γ ω ↦ -M γ T ω) = m₀
  rw [hneg.extendedUpperExp_eval hΓ T, neg_neg]

/-- The difference of two symmetric `G`-martingales sharing the same initial value `m₀` has
conjugate lower expectation equal to `0` at every horizon `T`. -/
theorem IsSymmetricGMartingaleFrom.sub_extendedLowerExp_eval_zero {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Γ : Set (ℝ≥0 → Ω → ℝ)} (hΓ : Γ.Nonempty)
    {m₀ : ℝ} {M₁ M₂ : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hM₁ : IsSymmetricGMartingaleFrom ℱ P Γ m₀ M₁)
    (hM₂ : IsSymmetricGMartingaleFrom ℱ P Γ m₀ M₂) (T : ℝ≥0) :
    extendedLowerExp P Γ (fun γ ω ↦ M₁ γ T ω - M₂ γ T ω) = 0 := by
  have hdiff : IsSymmetricGMartingaleFrom ℱ P Γ 0 (fun γ t ω ↦ M₁ γ t ω - M₂ γ t ω) :=
    ⟨fun γ hγ ↦ (hM₁.1 γ hγ).sub (hM₂.1 γ hγ),
      fun γ hγ ↦ by
        filter_upwards [hM₁.2 γ hγ, hM₂.2 γ hγ] with ω h1 h2
        simp [h1, h2]⟩
  exact hdiff.extendedLowerExp_eval hΓ T

/-- Any family of Brownian Doléans–Dade stochastic exponentials with uniformly bounded strongly
predictable integrands is a symmetric `G`-martingale starting at `1`. -/
theorem IsSymmetricGMartingaleFrom.stochasticExp_of_bdd {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (Γ : Set (ℝ≥0 → Ω → ℝ))
    (H : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ)
    (hH_pred : ∀ γ ∈ Γ, IsStronglyPredictable ℱ (H γ))
    (hH_bdd : ∀ γ ∈ Γ, ∃ K : ℝ, 0 ≤ K ∧ ∀ t ω, |H γ t ω| ≤ K) :
    IsSymmetricGMartingaleFrom ℱ P Γ 1 (fun γ ↦ hW.stochasticExp (H γ)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨fun γ hγ ↦ ?_, fun γ hγ ↦ ?_⟩
  · obtain ⟨K, hK0, hKb⟩ := hH_bdd γ hγ
    exact (hW.martingale_stochasticExp_of_bdd hc (hH_pred γ hγ) hK0 hKb).1
  · obtain ⟨K, hK0, hKb⟩ := hH_bdd γ hγ
    exact hW.stochasticExp_zero_time_ae_eq hc
      (locallyBrownianIntegrable_of_bdd (hH_pred γ hγ) hKb)

/-- Every scenario-wise expectation of a symmetric `G`-martingale starting at `m₀` equals `m₀`. -/
theorem IsSymmetricGMartingaleFrom.integral_eq {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Γ : Set (ℝ≥0 → Ω → ℝ)}
    {m₀ : ℝ} {M : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hM : IsSymmetricGMartingaleFrom ℱ P Γ m₀ M) {γ : ℝ≥0 → Ω → ℝ} (hγ : γ ∈ Γ) (T : ℝ≥0) :
    Integrable (M γ T) P ∧ ∫ ω, M γ T ω ∂P = m₀ := by
  refine ⟨(hM.1 γ hγ).integrable T, ?_⟩
  rw [← setIntegral_univ,
    ((hM.1 γ hγ).setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ).symm,
    setIntegral_univ]
  change ∫ ω, M γ 0 ω ∂P = m₀
  rw [integral_congr_ae (hM.2 γ hγ), integral_const, probReal_univ, one_smul]

/-- **Symmetric G-supermartingale**: a scenario-indexed process `M` that is an `(ℱ, P)`-
supermartingale under every volatility scenario `γ ∈ Γ`. -/
def IsSymmetricGSupermartingale (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (Γ : Set (ℝ≥0 → Ω → ℝ)) (M : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ γ ∈ Γ, Supermartingale (M γ) ℱ P

/-- Characterization of `IsSymmetricGSupermartingale`. -/
@[grind =]
theorem isSymmetricGSupermartingale_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Γ : Set (ℝ≥0 → Ω → ℝ)} {M : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ} :
    IsSymmetricGSupermartingale ℱ P Γ M ↔ ∀ γ ∈ Γ, Supermartingale (M γ) ℱ P := by rfl

/-- **Symmetric G-supermartingale with deterministic initial value `m₀`**: `M` is a symmetric
`G`-supermartingale and `M γ 0 =ᵐ[P] fun _ ↦ m₀` for every `γ ∈ Γ`. -/
def IsSymmetricGSupermartingaleFrom (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (Γ : Set (ℝ≥0 → Ω → ℝ)) (m₀ : ℝ) (M : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) : Prop :=
  IsSymmetricGSupermartingale ℱ P Γ M ∧ ∀ γ ∈ Γ, M γ 0 =ᵐ[P] fun _ ↦ m₀

/-- Characterization of `IsSymmetricGSupermartingaleFrom`. -/
@[grind =]
theorem isSymmetricGSupermartingaleFrom_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Γ : Set (ℝ≥0 → Ω → ℝ)} {m₀ : ℝ} {M : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ} :
    IsSymmetricGSupermartingaleFrom ℱ P Γ m₀ M ↔
      IsSymmetricGSupermartingale ℱ P Γ M ∧ ∀ γ ∈ Γ, M γ 0 =ᵐ[P] fun _ ↦ m₀ := by rfl

/-- Every symmetric `G`-martingale starting at `m₀` is a symmetric `G`-supermartingale starting at
`m₀`. -/
theorem IsSymmetricGMartingaleFrom.isSymmetricGSupermartingaleFrom {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {Γ : Set (ℝ≥0 → Ω → ℝ)} {m₀ : ℝ} {M : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hM : IsSymmetricGMartingaleFrom ℱ P Γ m₀ M) :
    IsSymmetricGSupermartingaleFrom ℱ P Γ m₀ M :=
  ⟨fun γ hγ ↦ (hM.1 γ hγ).supermartingale, hM.2⟩

/-- Invariance of `IsSymmetricGSupermartingaleFrom` under scenario-wise `P`-indistinguishability
when the target process is `ℱ`-strongly adapted. -/
theorem IsSymmetricGSupermartingaleFrom.congr_of_indist {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Γ : Set (ℝ≥0 → Ω → ℝ)} {m₀ : ℝ} {M₁ M₂ : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hM₁ : IsSymmetricGSupermartingaleFrom ℱ P Γ m₀ M₁)
    (hM₂_adapt : ∀ γ ∈ Γ, StronglyAdapted ℱ (M₂ γ))
    (hind : ∀ γ ∈ Γ, M₁ γ ≡ᵐ[P] M₂ γ) :
    IsSymmetricGSupermartingaleFrom ℱ P Γ m₀ M₂ := by
  refine ⟨fun γ hγ ↦ (hM₁.1 γ hγ).congr (hM₂_adapt γ hγ)
      fun t ↦ (hind γ hγ).ae_eq_eval t,
    fun γ hγ ↦ ?_⟩
  filter_upwards [(hind γ hγ).ae_eq_eval 0, hM₁.2 γ hγ] with ω h1 h2
  exact h1.symm.trans h2

/-- Every scenario-wise expectation of a symmetric `G`-supermartingale starting at `m₀` is at most
`m₀`. -/
theorem IsSymmetricGSupermartingaleFrom.integral_le {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Γ : Set (ℝ≥0 → Ω → ℝ)}
    {m₀ : ℝ} {M : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hM : IsSymmetricGSupermartingaleFrom ℱ P Γ m₀ M) {γ : ℝ≥0 → Ω → ℝ} (hγ : γ ∈ Γ)
    (T : ℝ≥0) :
    Integrable (M γ T) P ∧ ∫ ω, M γ T ω ∂P ≤ m₀ := by
  refine ⟨(hM.1 γ hγ).integrable T, ?_⟩
  have hle := (hM.1 γ hγ).setIntegral_le (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at hle
  have h0 : ∫ ω, M γ 0 ω ∂P = m₀ := by
    rw [integral_congr_ae (hM.2 γ hγ), integral_const, probReal_univ, one_smul]
  exact hle.trans_eq h0

/-- Any family of Brownian Doléans–Dade stochastic exponentials with locally Brownian-integrable
integrands is a symmetric `G`-supermartingale starting at `1`. -/
theorem IsSymmetricGSupermartingaleFrom.stochasticExp {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (Γ : Set (ℝ≥0 → Ω → ℝ))
    (H : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ)
    (hH_loc : ∀ γ ∈ Γ, LocallyBrownianIntegrable ℱ P (H γ)) :
    IsSymmetricGSupermartingaleFrom ℱ P Γ 1 (fun γ ↦ hW.stochasticExp (H γ)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨fun γ hγ ↦ hW.supermartingale_stochasticExp hc (hH_loc γ hγ),
    fun γ hγ ↦ hW.stochasticExp_zero_time_ae_eq hc (hH_loc γ hγ)⟩

end ExtendedExpectationAndMartingales

end Papers.arxiv_2206_05991
