module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ludwig Baringhaus and Rudolf Grübel, "Discrete mixture representations of parametric distribution
families: geometry and statistics", arXiv:2206.11094 (v1), https://arxiv.org/abs/2206.11094.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Probability.Decision.BlackwellComparison
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2206_11094.GeometricChiSquared
public import Papers.arxiv_2206_11094.NoncentralMixtures
public import TauCeti.Probability.Distributions.Poisson.Mixed.Basic

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Real.Cardinality
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.Convolution.Density
import TauCeti.MeasureTheory.Function.Lp.Convolution
import TauCeti.Probability.Distributions.NoncentralChiSquared.Moments
import TauCeti.Probability.Moments.Determinacy

/-!
# Simplex Uniqueness, Decreasing-Density Mixtures, Closed Spans, and Statistical Priors

Formalizes the geometric extensions at the end of Section 4, the enlarged-space sufficiency
converse in Section 5, and Subsection 5.1 on priors and finite-partition filtration trees from
`arXiv:2206.11094v1`.

## Main declarations

* `mixedPoissonMeasure_injective`, `noncentralChiSquared_one_bind_injective`,
  `existsUnique_mixing_measure_noncentralChiSq_one`,
  `extremeMeasures_mixtureHull_noncentralChiSq_one`,
  `existsUnique_extreme_barycenter_noncentralChiSq_one`: Dynkin simplex uniqueness for
  `Mix {χ²_1(θ) : θ ≥ 0}`.
* `decreasingPosDensityFamily`, `decreasingPosDensityFamily_eq_mixtureHull`,
  `isExtremeMeasure_uniformMeasure_zero`, `hasDiscreteMixtureRepr_decreasingPosDensityFamily`,
  `not_exists_minimal_discreteMixtureRepr_decreasingPosDensityFamily`: decreasing densities `ℱ`
  on `(0, ∞)` and `Mix {unif(0, θ) : θ > 0}`.
* `ratPosUniformFamily`, `uniformMeasure_zero_sqrt_two_notMem_discreteMixtureHull_rat`,
  `uniformZeroLp_sqrt_two_mem_closure_convexHull_rat`: rational uniform mixtures vs `L¹(ℝ)` hull.
* `charFun_cauchyMeasure_ne_zero`, `topologicalClosure_span_shifted_cauchy_eq_top`,
  `neg_cauchyLp_mem_topologicalClosure_span_not_mixtureHull`: dense shifted Cauchy span in
  `L¹(ℝ)`.
* `enlarged_compProd_marginals_and_hasCondDistrib`,
  `exists_markovKernel_of_enlarged_blackwellSufficient`,
  `exists_markovKernel_of_enlarged_hasCondDistrib`,
  `exists_markovKernel_of_enlarged_condDistrib_ae_eq`: enlarged-space sufficiency converses.
* `mixtureHullPriorPushforward`, `absolutelyContinuous_of_mem_discreteMixtureHull`,
  `absolutelyContinuous_barycenter_of_prior`, `IsNestedFinitePartitionFiltration`,
  `treeNodeWeight`, `treeDepthMeasure`, `treeDepthMeasure_trim_eq`,
  `isNestedFinitePartitionFiltration_realStepPartition`: priors and filtration trees.

## Source correspondence

From `BaringhausGruebelEJSfinal.tex` (`arXiv:2206.11094v1`):
Section 4 (lines 731–733, 760–788), Section 5 intro (lines 795–825), and Subsection 5.1
(`\label{subsec:Bayes}`, lines 877–935).

-/

public section

noncomputable section

namespace Papers.arxiv_2206_11094

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Convolution ENNReal NNReal Topology ProbabilityTheory

/-! ### Dynkin simplex uniqueness for one-degree-of-freedom noncentral chi-squared mixtures -/

section NoncentralChiSqSimplex

private def tiltPoissonMeasure (ρ : Measure ℝ≥0) : Measure ℝ :=
  (ρ.withDensity fun x : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(x : ℝ) / 2))).map NNReal.toReal

private lemma isFiniteMeasure_tiltPoissonMeasure (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ] :
    IsFiniteMeasure (tiltPoissonMeasure ρ) := by
  have hlt : ∫⁻ x : ℝ≥0, ENNReal.ofReal (Real.exp (-(x : ℝ) / 2)) ∂ρ < ⊤ :=
    (lintegral_mono fun x ↦ ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
      (Real.exp_le_one_iff.mpr (by linarith [x.coe_nonneg]))).trans_lt (by simp)
  have _ := isFiniteMeasure_withDensity hlt.ne; rw [tiltPoissonMeasure]; infer_instance

private lemma integrable_and_mgf_tiltPoissonMeasure (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    {u : ℝ} (hu : u ≤ 1 / 2) :
    Integrable (fun y : ℝ ↦ Real.exp (u * y)) (tiltPoissonMeasure ρ) ∧
      mgf id (tiltPoissonMeasure ρ) u = mgf (fun x : ℝ≥0 ↦ (x : ℝ)) ρ (u - 1 / 2) := by
  have _ := isFiniteMeasure_tiltPoissonMeasure ρ
  let g : ℝ≥0 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-(x : ℝ) / 2))
  have hlint : ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (u * y)) ∂tiltPoissonMeasure ρ =
      ∫⁻ x : ℝ≥0, ENNReal.ofReal (Real.exp ((u - 1 / 2) * (x : ℝ))) ∂ρ := by
    rw [tiltPoissonMeasure, lintegral_map (by fun_prop) NNReal.continuous_coe.measurable,
      lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop : Measurable g).aemeasurable
        (by fun_prop)]
    refine lintegral_congr fun x ↦ ?_
    simp only [g, Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have hle1 : ∀ x : ℝ≥0, Real.exp ((u - 1 / 2) * (x : ℝ)) ≤ 1 := fun x ↦
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) x.coe_nonneg)
  have hint_ρ : Integrable (fun x : ℝ≥0 ↦ Real.exp ((u - 1 / 2) * (x : ℝ))) ρ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle1 x)
  have hint_ν : Integrable (fun y : ℝ ↦ Real.exp (u * y)) (tiltPoissonMeasure ρ) := by
    refine ⟨by fun_prop, ?_⟩
    change (∫⁻ y : ℝ, ‖Real.exp (u * y)‖ₑ ∂tiltPoissonMeasure ρ) < ⊤
    rw [show (fun y : ℝ ↦ ‖Real.exp (u * y)‖ₑ) = fun y ↦ ENNReal.ofReal (Real.exp (u * y)) from
      funext fun _ ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)], hlint]
    exact (lintegral_mono fun x ↦
      ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (hle1 x)).trans_lt (by simp)
  refine ⟨hint_ν, ?_⟩; simp only [mgf, id_eq]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      hint_ν.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      hint_ρ.aestronglyMeasurable, hlint]

/-- Probability measures on `[0, ∞)` are uniquely determined by their mixed Poisson laws. -/
theorem mixedPoissonMeasure_injective {ρ₁ ρ₂ : Measure ℝ≥0}
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    (h : mixedPoissonMeasure ρ₁ = mixedPoissonMeasure ρ₂) : ρ₁ = ρ₂ := by
  have _ := isFiniteMeasure_tiltPoissonMeasure ρ₁; have _ := isFiniteMeasure_tiltPoissonMeasure ρ₂
  have h0_mem : (0 : ℝ) ∈ interior (integrableExpSet id (tiltPoissonMeasure ρ₁)) :=
    mem_interior.mpr ⟨Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      fun _ hu ↦ (integrable_and_mgf_tiltPoissonMeasure ρ₁ hu.2.le).1, isOpen_Ioo, by norm_num⟩
  have hmgf_eq : mgf id (tiltPoissonMeasure ρ₁) =ᶠ[𝓝 0] mgf id (tiltPoissonMeasure ρ₂) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)]
      with u hu
    have hz : 0 ≤ u + 1 / 2 := by linarith [hu.1]
    rw [(integrable_and_mgf_tiltPoissonMeasure ρ₁ hu.2.le).2,
      (integrable_and_mgf_tiltPoissonMeasure ρ₂ hu.2.le).2,
      show u - 1 / 2 = u + 1 / 2 - 1 by ring, ← pgf_mixedPoissonMeasure ρ₁ hz,
      ← pgf_mixedPoissonMeasure ρ₂ hz, h]
  have hν_eq := TauCeti.Measure.ext_of_mgf h0_mem hmgf_eq
  let g : ℝ≥0 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-(x : ℝ) / 2))
  let gInv : ℝ≥0 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp ((x : ℝ) / 2))
  have hwd_eq : ρ₁.withDensity g = ρ₂.withDensity g := by
    ext s hs; let s' : Set ℝ := {y : ℝ | 0 ≤ y ∧ Real.toNNReal y ∈ s}
    have hs' : MeasurableSet s' := measurableSet_Ici.inter ((by fun_prop : Measurable _) hs)
    simpa only [tiltPoissonMeasure, Measure.map_apply NNReal.continuous_coe.measurable hs',
      show NNReal.toReal ⁻¹' s' = s by ext x; simp [s']] using congrArg (· s') hν_eq
  have hrec : ∀ ρ : Measure ℝ≥0, (ρ.withDensity g).withDensity gInv = ρ := fun ρ ↦ by
    rw [← withDensity_mul₀ (by fun_prop) (by fun_prop), show g * gInv = 1 by
      ext x; simp only [g, gInv, Pi.mul_apply, Pi.one_apply,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      rw [show -(x : ℝ) / 2 + (x : ℝ) / 2 = 0 by ring, Real.exp_zero, ENNReal.ofReal_one],
      withDensity_one]
  rw [← hrec ρ₁, ← hrec ρ₂, hwd_eq]

private lemma bind_noncentralChiSq_one_eq_sum (τ : Measure ℝ≥0) [IsProbabilityMeasure τ] :
    τ.bind (noncentralChiSquaredMeasure 1) = Measure.sum fun n : ℕ ↦
      ENNReal.ofReal ((mixedPoissonMeasure (τ.map (· / 2))).real {n}) •
        chiSquaredMeasure (1 + 2 * (n : ℝ)) := by
  have hhalf : Measurable (fun θ : ℝ≥0 ↦ θ / 2) := measurable_id.div_const 2
  let μ := mixedPoissonMeasure (τ.map (· / 2))
  have hbind : τ.bind (noncentralChiSquaredMeasure 1) =
      μ.bind (fun n : ℕ ↦ chiSquaredMeasure (1 + 2 * (n : ℝ))) := by
    rw [show noncentralChiSquaredMeasure 1 = fun θ : ℝ≥0 ↦ (poissonMeasure (θ / 2)).bind
        fun n : ℕ ↦ chiSquaredMeasure (1 + 2 * (n : ℝ)) from
          funext (noncentralChiSquaredMeasure_of_nonneg zero_le_one),
      ← Measure.bind_bind (show Measurable fun θ : ℝ≥0 ↦ poissonMeasure (θ / 2) from
        measurable_poissonMeasure.comp hhalf).aemeasurable .of_discrete]
    dsimp only [μ]; rw [mixedPoissonMeasure_def,
      Measure.bind_map hhalf.aemeasurable measurable_poissonMeasure.aemeasurable]
  rw [hbind]; ext s hs
  rw [Measure.bind_apply hs .of_discrete, lintegral_countable', Measure.sum_apply _ hs]
  refine tsum_congr fun n ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top μ _), mul_comm]

private lemma hasSum_singleton_prob_nat (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    HasSum (fun n : ℕ ↦ μ.real {n}) 1 := by
  have htsum : ∑' n : ℕ, μ {n} = 1 := by
    rw [← measure_iUnion (fun _ _ hij ↦ Set.disjoint_singleton.mpr hij)
      measurableSet_singleton, show (⋃ n : ℕ, ({n} : Set ℕ)) = univ by ext; simp, measure_univ]
  have hsumm : Summable fun n : ℕ ↦ μ.real {n} := by
    simp_rw [measureReal_def]; exact ENNReal.summable_toReal (htsum ▸ ENNReal.one_ne_top)
  exact (show ∑' n : ℕ, μ.real {n} = 1 by
    simp_rw [measureReal_def]
    rw [← ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top μ _, htsum, ENNReal.toReal_one]) ▸
    hsumm.hasSum

/-- Mixing probability measures on `[0, ∞)` are uniquely determined by the resulting mixture
`τ.bind (noncentralChiSquaredMeasure 1)`. -/
theorem noncentralChiSquared_one_bind_injective {τ₁ τ₂ : Measure ℝ≥0}
    [IsProbabilityMeasure τ₁] [IsProbabilityMeasure τ₂]
    (h : τ₁.bind (noncentralChiSquaredMeasure 1) = τ₂.bind (noncentralChiSquaredMeasure 1)) :
    τ₁ = τ₂ := by
  have hhalf : Measurable (fun θ : ℝ≥0 ↦ θ / 2) := measurable_id.div_const 2
  have _ : IsProbabilityMeasure (τ₁.map (· / 2)) :=
    (Measure.isProbabilityMeasure_map_iff hhalf.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (τ₂.map (· / 2)) :=
    (Measure.isProbabilityMeasure_map_iff hhalf.aemeasurable).mpr inferInstance
  let μ₁ := mixedPoissonMeasure (τ₁.map (· / 2)); let μ₂ := mixedPoissonMeasure (τ₂.map (· / 2))
  have hw := chiSquared_odd_mixture_injective (fun _ ↦ measureReal_nonneg)
    (fun _ ↦ measureReal_nonneg) (hasSum_singleton_prob_nat μ₁) (hasSum_singleton_prob_nat μ₂)
    (by rw [← bind_noncentralChiSq_one_eq_sum τ₁, ← bind_noncentralChiSq_one_eq_sum τ₂, h])
  have hμ_eq : μ₁ = μ₂ := Measure.ext_of_singleton fun n ↦
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ _) (measure_ne_top μ₂ _)).mp (congrFun hw n)
  have hmul2 : Measurable (fun x : ℝ≥0 ↦ 2 * x) := measurable_const.mul measurable_id
  simpa only [Measure.map_map hmul2 hhalf,
    show (fun x : ℝ≥0 ↦ 2 * x) ∘ (· / 2) = id by funext x; simp [mul_div_cancel₀],
    Measure.map_id] using
      congrArg (Measure.map fun x : ℝ≥0 ↦ 2 * x) (mixedPoissonMeasure_injective hμ_eq)

/-- Every distribution in `Mix {χ²_1(θ) : θ ≥ 0}` admits a unique mixing probability measure on
`[0, ∞)`. -/
theorem existsUnique_mixing_measure_noncentralChiSq_one {P : Measure ℝ}
    (hP : P ∈ mixtureHull (fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ)) :
    ∃! τ : {τ : Measure ℝ≥0 // IsProbabilityMeasure τ},
      P = τ.1.bind (noncentralChiSquaredMeasure 1) := by
  rcases hP with ⟨τ, hτ, rfl⟩
  exact ⟨⟨τ, hτ⟩, rfl, fun ⟨τ', hτ'⟩ heq ↦
    Subtype.ext (@noncentralChiSquared_one_bind_injective τ' τ hτ' hτ heq.symm)⟩

private lemma eq_dirac_of_zero_one_prob_nnreal (τ : Measure ℝ≥0) [IsProbabilityMeasure τ]
    (h01 : ∀ s : Set ℝ≥0, MeasurableSet s → τ s = 0 ∨ τ s = 1) :
    ∃ η : ℝ≥0, τ = Measure.dirac η := by
  let g : ℝ≥0 → ℝ := fun x ↦ Real.exp (-(x : ℝ))
  have hg_meas : Measurable g := by fun_prop
  have hg_int : Integrable g τ := Integrable.of_bound hg_meas.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by linarith [x.coe_nonneg]))
  let c : ℝ := ∫ x, g x ∂τ
  have hside : ∀ φ : ℝ≥0 → ℝ, Measurable φ → Integrable φ τ → ∫ x, φ x ∂τ = 0 →
      τ {x : ℝ≥0 | 0 < φ x} = 0 := fun φ hφm hφi hφ0 ↦ by
    have hm_pos : MeasurableSet {x : ℝ≥0 | 0 < φ x} := hφm (measurableSet_Ioi (a := (0 : ℝ)))
    refine (h01 _ hm_pos).resolve_right fun h1 ↦ ?_
    have hae : ∀ᵐ x ∂τ, 0 < φ x := by
      rw [ae_iff]; have hadd := measure_add_measure_compl (μ := τ) hm_pos
      rw [h1, measure_univ, add_comm] at hadd
      have hc_eq : τ {x : ℝ≥0 | φ x ≤ 0} = τ {x : ℝ≥0 | 0 < φ x}ᶜ := by congr 1; ext x; simp
      simpa [hc_eq] using ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top hadd
    exact lt_irrefl 0 (hφ0 ▸ (integral_pos_iff_support_of_nonneg_ae
      (hae.mono fun _ h ↦ h.le) hφi).mpr ((h1 ▸ zero_lt_one).trans_le
        (measure_mono fun _ hx ↦ hx.ne')))
  have hlt0 : τ {x : ℝ≥0 | g x < c} = 0 := by
    simpa [sub_pos] using hside (c - g ·) (measurable_const.sub hg_meas)
      ((integrable_const c).sub hg_int) (by rw [integral_sub (integrable_const c) hg_int,
        integral_const, probReal_univ, one_smul, sub_self])
  have hgt0 : τ {x : ℝ≥0 | c < g x} = 0 := by
    simpa [sub_pos] using hside (g · - c) (hg_meas.sub measurable_const)
      (hg_int.sub (integrable_const c)) (by rw [integral_sub hg_int (integrable_const c),
        integral_const, probReal_univ, one_smul, sub_self])
  have hne0 : τ {x : ℝ≥0 | g x ≠ c} = 0 :=
    measure_mono_null (fun _ hx ↦ lt_or_gt_of_ne hx) (measure_union_null hlt0 hgt0)
  obtain ⟨η, hηc⟩ : ∃ η : ℝ≥0, g η = c := by
    by_contra hall; push Not at hall
    rw [show {x : ℝ≥0 | g x ≠ c} = Set.univ from Set.eq_univ_of_forall hall, measure_univ] at hne0
    exact one_ne_zero hne0
  have hinj : Function.Injective g := fun _ _ hx ↦
    NNReal.coe_injective (neg_injective (Real.exp_injective hx))
  have hcompl0 : τ ({η}ᶜ : Set ℝ≥0) = 0 := measure_mono_null
    (show ({η}ᶜ : Set ℝ≥0) ⊆ {x : ℝ≥0 | g x ≠ c} from
      fun _ hx hgc ↦ hx (hinj (hgc.trans hηc.symm))) hne0
  refine ⟨η, Measure.ext fun s hs ↦ ?_⟩; rw [Measure.dirac_apply' η hs]
  by_cases hη : η ∈ s
  · have hadd := measure_add_measure_compl (μ := τ) hs
    rw [measure_mono_null (show sᶜ ⊆ ({η}ᶜ : Set ℝ≥0) from fun _ hx hxη ↦ hx (hxη ▸ hη)) hcompl0,
      add_zero, measure_univ] at hadd
    simp [hη, hadd]
  · simp [hη, measure_mono_null (show s ⊆ ({η}ᶜ : Set ℝ≥0) from fun _ hx hxη ↦ hη (hxη ▸ hx))
      hcompl0]

/-- The extreme points of `Mix {χ²_1(θ) : θ ≥ 0}` are precisely `{χ²_1(θ) : θ ≥ 0}`. -/
theorem extremeMeasures_mixtureHull_noncentralChiSq_one :
    {P : Measure ℝ |
      IsExtremeMeasure (mixtureHull fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) P} =
      Set.range (fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) := by
  ext P; simp only [Set.mem_ofPred_eq, Set.mem_range]
  refine ⟨?_, fun ⟨θ, hθ⟩ ↦ hθ ▸ isExtremeMeasure_noncentralChiSq_one θ⟩
  rintro ⟨⟨τ, hτ, rfl⟩, hext⟩
  have hmeas : Measurable (fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ) :=
    measurable_noncentralChiSquaredMeasure.comp (measurable_const.prodMk measurable_id)
  have h01 : ∀ A : Set ℝ≥0, MeasurableSet A → τ A = 0 ∨ τ A = 1 := fun A hA ↦ by
    by_contra hnot; push Not at hnot
    have hpos : 0 < τ A := pos_iff_ne_zero.mpr hnot.1
    have hlt1 : τ A < 1 := lt_of_le_of_ne prob_le_one hnot.2
    have hne_top : τ A ≠ ⊤ := measure_ne_top τ A
    have hcompl_eq : τ Aᶜ = 1 - τ A := ENNReal.eq_sub_of_add_eq hne_top
      (by simpa [add_comm, measure_univ] using measure_add_measure_compl (μ := τ) hA)
    have hc_pos : 0 < τ Aᶜ := by rw [hcompl_eq, tsub_pos_iff_lt]; exact hlt1
    let α : ℝ := (τ A).toReal
    have hα0 : 0 < α := ENNReal.toReal_pos hpos.ne' hne_top
    have hα1 : α < 1 := by simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt1
    have hτ₁_p : IsProbabilityMeasure (τ[|A]) := cond_isProbabilityMeasure hnot.1
    have hτ₂_p : IsProbabilityMeasure (τ[|Aᶜ]) := cond_isProbabilityMeasure hc_pos.ne'
    have hτ_dec : τ = ENNReal.ofReal α • τ[|A] + ENNReal.ofReal (1 - α) • τ[|Aᶜ] := by
      ext B hB
      rw [ENNReal.ofReal_toReal hne_top, show ENNReal.ofReal (1 - α) = τ Aᶜ by
        rw [hcompl_eq, ← ENNReal.ofReal_toReal hne_top, ENNReal.ofReal_sub 1 hα0.le,
          ENNReal.ofReal_one], _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
        smul_eq_mul, smul_eq_mul, mul_comm (τ A), mul_comm (τ Aᶜ),
        cond_mul_eq_inter hA, cond_mul_eq_inter hA.compl,
        inter_comm A, inter_comm Aᶜ, ← Set.sdiff_eq, measure_inter_add_sdiff B hA]
    have hτ12 : τ[|A] = τ[|Aᶜ] := noncentralChiSquared_one_bind_injective
      (hext _ _ ⟨τ[|A], hτ₁_p, rfl⟩ ⟨τ[|Aᶜ], hτ₂_p, rfl⟩ α hα0 hα1 <| Measure.ext fun B hB ↦ by
        conv_lhs => rw [hτ_dec]
        simp [Measure.bind_apply hB hmeas.aemeasurable, lintegral_add_measure,
          lintegral_smul_measure])
    have hA1 : τ[|A] A = 1 := by simp [cond_apply hA, ENNReal.inv_mul_cancel hpos.ne' hne_top]
    exact one_ne_zero (hA1.symm.trans (by simp [hτ12, cond_apply hA.compl]))
  obtain ⟨η, rfl⟩ := eq_dirac_of_zero_one_prob_nnreal τ h01
  exact ⟨η, (Measure.dirac_bind hmeas η).symm⟩

/-- Dynkin's barycentric simplex property for `M = Mix {χ²_1(θ) : θ ≥ 0}`: every `P ∈ M` is the
barycenter `Ξ.bind Subtype.val` of a unique probability measure `Ξ` on the extreme set. -/
theorem existsUnique_extreme_barycenter_noncentralChiSq_one {P : Measure ℝ}
    (hP : P ∈ mixtureHull (fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ)) :
    let M := mixtureHull (fun θ : ℝ≥0 ↦ noncentralChiSquaredMeasure 1 θ)
    ∃! Ξ : {Ξ : Measure {Q : Measure ℝ // IsExtremeMeasure M Q} // IsProbabilityMeasure Ξ},
      P = Ξ.1.bind Subtype.val := by
  intro M
  let E_ext := {Q : Measure ℝ // IsExtremeMeasure M Q}
  let Φ₀ : ℝ≥0 → Measure ℝ := noncentralChiSquaredMeasure 1
  have hΦ₀_meas : Measurable Φ₀ :=
    measurable_noncentralChiSquaredMeasure.comp (measurable_const.prodMk measurable_id)
  let Φ : ℝ≥0 → E_ext := fun θ ↦ ⟨Φ₀ θ, isExtremeMeasure_noncentralChiSq_one θ⟩
  have hΦ_meas : Measurable Φ := hΦ₀_meas.subtype_mk
  let ψ : E_ext → ℝ≥0 := fun Q ↦ Real.toNNReal ((∫⁻ x : ℝ, ENNReal.ofReal x ∂Q.1).toReal - 1)
  have hψ_meas : Measurable ψ := (by fun_prop : Measurable Real.toNNReal).comp
    ((ENNReal.measurable_toReal.comp
      ((Measure.measurable_lintegral measurable_id.ennreal_ofReal).comp measurable_subtype_coe))
      |>.sub measurable_const)
  have hleft : Function.LeftInverse ψ Φ := fun θ ↦ by
    have _ := isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_one θ
    have hlint : ∫⁻ x : ℝ, ENNReal.ofReal x ∂Φ₀ θ = ENNReal.ofReal (1 + (θ : ℝ)) := by
      simpa only [id_eq, integral_id_noncentralChiSquaredMeasure zero_le_one θ] using
        (ofReal_integral_eq_lintegral_ofReal (integrable_id_noncentralChiSquaredMeasure 1 θ)
          (ae_nonneg_noncentralChiSquaredMeasure 1 θ)).symm
    dsimp only [ψ, Φ]
    rw [hlint, ENNReal.toReal_ofReal (by linarith [θ.coe_nonneg]), add_sub_cancel_left]
    exact NNReal.coe_injective (Real.coe_toNNReal (θ : ℝ) θ.coe_nonneg)
  have hright : ∀ Q : E_ext, Φ (ψ Q) = Q := fun Q ↦ by
    have hQmem : Q.1 ∈ {P : Measure ℝ | IsExtremeMeasure M P} := Q.2
    rw [extremeMeasures_mixtureHull_noncentralChiSq_one] at hQmem
    rcases hQmem with ⟨θ, hθ⟩; rw [show Q = Φ θ from Subtype.ext hθ.symm, hleft θ]
  rcases existsUnique_mixing_measure_noncentralChiSq_one hP with ⟨⟨τ, hτ⟩, hP_eq, hτ_uniq⟩
  refine ⟨⟨τ.map Φ, (Measure.isProbabilityMeasure_map_iff hΦ_meas.aemeasurable).mpr hτ⟩, ?_, ?_⟩
  · dsimp only; rwa [Measure.bind_map hΦ_meas.aemeasurable measurable_subtype_coe.aemeasurable]
  · rintro ⟨Ξ', hΞ'⟩ hP'; dsimp only at hP'
    have hΞ'_eq : (Ξ'.map ψ).map Φ = Ξ' := by
      rw [Measure.map_map hΦ_meas hψ_meas, show Φ ∘ ψ = id from funext hright, Measure.map_id]
    have hτ_eq := hτ_uniq ⟨Ξ'.map ψ,
      (Measure.isProbabilityMeasure_map_iff hψ_meas.aemeasurable).mpr hΞ'⟩
      ((hP'.trans (congrArg (Measure.bind · Subtype.val) hΞ'_eq.symm)).trans
        (Measure.bind_map hΦ_meas.aemeasurable measurable_subtype_coe.aemeasurable))
    exact Subtype.ext (hΞ'_eq.symm.trans (congrArg (Measure.map Φ ∘ Subtype.val) hτ_eq))

end NoncentralChiSqSimplex

/-! ### One-sided uniform mixtures and decreasing densities on `(0, ∞)` -/

section DecreasingPosDensity

/-- The family `ℱ` of probability measures on `(0, ∞)` admitting a nonnegative weakly decreasing
Lebesgue density on `(0, ∞)`. -/
def decreasingPosDensityFamily : Set (Measure ℝ) :=
  {μ : Measure ℝ | IsProbabilityMeasure μ ∧
    ∃ f : ℝ → ℝ, (∀ x > 0, 0 ≤ f x) ∧ AntitoneOn f (Set.Ioi 0) ∧
      μ = (volume.restrict (Set.Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (f x))}

/-- Unfolding lemma for `decreasingPosDensityFamily`. -/
theorem decreasingPosDensityFamily_def :
    decreasingPosDensityFamily =
      {μ : Measure ℝ | IsProbabilityMeasure μ ∧
        ∃ f : ℝ → ℝ, (∀ x > 0, 0 ≤ f x) ∧ AntitoneOn f (Set.Ioi 0) ∧
          μ = (volume.restrict (Set.Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (f x))} := by rfl

/-- Membership characterization for `decreasingPosDensityFamily`. -/
@[simp]
theorem mem_decreasingPosDensityFamily_iff (μ : Measure ℝ) :
    μ ∈ decreasingPosDensityFamily ↔
      IsProbabilityMeasure μ ∧
        ∃ f : ℝ → ℝ, (∀ x > 0, 0 ≤ f x) ∧ AntitoneOn f (Set.Ioi 0) ∧
          μ = (volume.restrict (Set.Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (f x)) := by rfl

private lemma measurable_indicator_Ioi_of_antitoneOn {f : ℝ → ℝ}
    (hf_anti : AntitoneOn f (Set.Ioi 0)) :
    Measurable ((Set.Ioi (0 : ℝ)).indicator f) := by
  let g : Set.Ioi (0 : ℝ) → ℝ := fun y ↦ f y.1
  have hg_anti : Antitone g := fun a b hab ↦ hf_anti a.2 b.2 hab
  let posMap : ℝ → Set.Ioi (0 : ℝ) :=
    fun x ↦ ⟨if 0 < x then x else 1, by split_ifs with h <;> [exact h; exact zero_lt_one]⟩
  rw [show (Set.Ioi (0 : ℝ)).indicator f = fun x ↦ if 0 < x then g (posMap x) else 0 by
    ext x; by_cases hx : 0 < x <;> simp [Set.indicator, posMap, g, hx]]
  exact Measurable.ite measurableSet_Ioi (hg_anti.measurable.comp
    ((Measurable.ite measurableSet_Ioi measurable_id measurable_const).subtype_mk))
    measurable_const

/-- The family `ℱ` of probability distributions on `(0, ∞)` with a weakly decreasing density
coincides with the mixture hull `Mix {unif(0, θ) : θ > 0}`. -/
theorem decreasingPosDensityFamily_eq_mixtureHull :
    decreasingPosDensityFamily =
      mixtureHull (fun θ : Set.Ioi (0 : ℝ) ↦ uniformMeasure 0 θ.1) := by
  ext μ; constructor
  · rintro ⟨hμ_prob, f, hf0, hf_anti, hμ_eq⟩
    let f₀ : ℝ → ℝ := (Set.Ioi 0).indicator f
    have hf₀_meas : Measurable f₀ := measurable_indicator_Ioi_of_antitoneOn hf_anti
    have hf₀_nn : ∀ x, 0 ≤ f₀ x := fun x ↦ by
      by_cases hx : x ∈ Set.Ioi (0 : ℝ)
      · simp [f₀, hx, hf0 x hx]
      · simp [f₀, hx]
    have hμ_f₀ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)) := by
      rw [hμ_eq, ← withDensity_indicator measurableSet_Ioi]
      congr 1; ext x; by_cases hx : x ∈ Set.Ioi (0 : ℝ) <;> simp [f₀, hx]
    let f_sym : ℝ → ℝ := fun x ↦ 2⁻¹ * f₀ |x|
    have hfs_nn : ∀ x, 0 ≤ f_sym x := fun x ↦ mul_nonneg (by norm_num) (hf₀_nn |x|)
    have hfs_meas : Measurable f_sym :=
      measurable_const.mul (hf₀_meas.comp continuous_abs.measurable)
    have hfs_anti : AntitoneOn f_sym (Set.Ioi 0) := fun x hx y hy hxy ↦ by
      simp only [f_sym, abs_of_pos hx, abs_of_pos hy, f₀, Set.indicator_of_mem hx,
        Set.indicator_of_mem hy]
      exact mul_le_mul_of_nonneg_left (hf_anti hx hy hxy) (by norm_num)
    let μ_sym : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f_sym x))
    have hmap_μ : μ_sym.map abs = μ := by
      rw [map_abs_withDensity hfs_meas.ennreal_ofReal, hμ_f₀]
      refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : 0 < x
      · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hx), f_sym, abs_neg, abs_of_pos hx]
        rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) (hf₀_nn x))
          (mul_nonneg (by norm_num) (hf₀_nn x))]; ring_nf
      · simp [show x ∉ Set.Ioi (0 : ℝ) from hx, f₀]
    have _ : IsProbabilityMeasure μ_sym := ⟨by
      have h1 : (μ_sym.map abs) Set.univ = 1 := hmap_μ ▸ hμ_prob.measure_univ
      rwa [Measure.map_apply continuous_abs.measurable MeasurableSet.univ, preimage_univ] at h1⟩
    have hsymm : μ_sym.map (fun x ↦ -x) = μ_sym := by
      simpa [μ_sym, f_sym, Measure.map_neg_eq_self] using MeasurableEquiv.map_withDensity
        (MeasurableEquiv.neg ℝ) volume (fun x ↦ ENNReal.ofReal (f_sym x))
    obtain ⟨ν, hν_prob, hν_nonpos, hμs_bind⟩ :=
      exists_uniform_mixture_of_symmetric_antitone_density hsymm hfs_nn hfs_meas rfl hfs_anti
    let toPos : ℝ → Set.Ioi (0 : ℝ) :=
      fun y ↦ ⟨if 0 < y then y else 1, by split_ifs with h <;> [exact h; exact zero_lt_one]⟩
    have htoPos_m : Measurable toPos :=
      (Measurable.ite measurableSet_Ioi measurable_id measurable_const).subtype_mk
    have hU_m : Measurable (fun θ : Set.Ioi (0 : ℝ) ↦ uniformMeasure 0 θ.1) :=
      measurable_uniformMeasure.comp (measurable_const.prodMk measurable_subtype_coe)
    refine ⟨ν.map toPos, (Measure.isProbabilityMeasure_map_iff htoPos_m.aemeasurable).mpr
      hν_prob, ?_⟩
    rw [← hmap_μ, hμs_bind, Measure.map_bind
        (show Measurable fun y : ℝ ↦ uniformMeasure (-y) y from
          measurable_uniformMeasure.comp (measurable_neg.prodMk measurable_id)).aemeasurable
        continuous_abs.measurable.aemeasurable,
      Measure.bind_map htoPos_m.aemeasurable hU_m.aemeasurable]
    refine Measure.bind_congr_right ?_
    have hae_pos : ∀ᵐ y ∂ν, 0 < y := by rw [ae_iff]; convert hν_nonpos using 2; ext y; simp
    filter_upwards [hae_pos] with y hy
    have hsym := uniformMeasure_symm_map_abs_add hy le_rfl
    rw [show (fun x : ℝ ↦ |x + 0|) = abs by funext x; simp, ite_eq_right (not_le.mpr hy)] at hsym
    simp [hsym, toPos, hy, div_self hy.ne']
  · rintro ⟨τ, hτ, rfl⟩
    have hU_m : Measurable (fun θ : Set.Ioi (0 : ℝ) ↦ uniformMeasure 0 θ.1) :=
      measurable_uniformMeasure.comp (measurable_const.prodMk measurable_subtype_coe)
    let F : Set.Ioi (0 : ℝ) → ℝ → ℝ≥0∞ :=
      fun θ x ↦ (Set.Ioc 0 θ.1).indicator (fun _ ↦ ENNReal.ofReal θ.1⁻¹) x
    have hF_joint : Measurable (Function.uncurry F) := by
      rw [show Function.uncurry F = fun p : Set.Ioi (0 : ℝ) × ℝ ↦
        if 0 < p.2 ∧ p.2 ≤ p.1.1 then ENNReal.ofReal p.1.1⁻¹ else 0 by
          ext ⟨θ, x⟩; simp [F, Set.indicator, Set.mem_Ioc]]
      exact Measurable.ite
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd (measurable_subtype_coe.comp measurable_fst)))
        (((measurable_subtype_coe.comp measurable_fst).inv).ennreal_ofReal) measurable_const
    let f : ℝ → ℝ := fun x ↦ if 0 < x then (∫⁻ θ, F θ x ∂τ).toReal else 0
    have hlint_lt : ∀ {x : ℝ}, 0 < x → (∫⁻ θ, F θ x ∂τ) ≤ ENNReal.ofReal x⁻¹ := fun {x} hx ↦
      (lintegral_mono fun θ ↦ by
        by_cases hmem : x ∈ Set.Ioc 0 θ.1
        · simp only [F, Set.indicator_of_mem hmem]
          exact ENNReal.ofReal_le_ofReal (inv_anti₀ hx hmem.2)
        · simp [F, hmem]).trans_eq (by simp)
    refine ⟨isProbabilityMeasure_bind hU_m.aemeasurable
      (ae_of_all _ fun θ ↦ isProbabilityMeasure_uniformMeasure θ.2),
      f, fun x hx ↦ by simp [f, hx], fun x hx y hy hxy ↦ ?_, Measure.ext fun A hA ↦ ?_⟩
    · simp only [f, ite_eq_left (Set.mem_Ioi.mp hx), ite_eq_left (Set.mem_Ioi.mp hy)]
      refine ENNReal.toReal_mono ((hlint_lt hx).trans_lt ENNReal.ofReal_lt_top).ne
        (lintegral_mono fun θ ↦ ?_)
      by_cases hyθ : y ∈ Set.Ioc 0 θ.1
      · simp [F, hyθ, show x ∈ Set.Ioc 0 θ.1 from ⟨hx, hxy.trans hyθ.2⟩]
      · simp [F, hyθ]
    · rw [Measure.bind_apply hA hU_m.aemeasurable, withDensity_apply _ hA,
        Measure.restrict_restrict hA]
      have hU_apply : ∀ θ : Set.Ioi (0 : ℝ),
          uniformMeasure 0 θ.1 A = ∫⁻ x in A ∩ Set.Ioi 0, F θ x ∂volume := fun θ ↦ by
        rw [uniformMeasure_eq_withDensity, withDensity_apply _ hA,
          ← lintegral_indicator hA, ← lintegral_indicator (hA.inter measurableSet_Ioi)]
        refine lintegral_congr fun x ↦ ?_
        by_cases hxA : x ∈ A
        · by_cases hx : x ∈ Set.Ioc 0 θ.1
          · rw [Set.indicator_of_mem hxA, Set.indicator_of_mem (⟨hxA, hx.1⟩ : x ∈ A ∩ Set.Ioi 0),
              uniformPDF_eq_ofReal_uniformPDFReal, uniformPDFReal_of_mem hx, sub_zero]
            simp [F, hx]
          · rw [Set.indicator_of_mem hxA, uniformPDF_eq_ofReal_uniformPDFReal,
              uniformPDFReal_of_notMem hx, ENNReal.ofReal_zero]
            by_cases hxpos : x ∈ Set.Ioi (0 : ℝ) <;> simp [hxA, hxpos, F, hx]
        · simp [hxA, show x ∉ A ∩ Set.Ioi 0 from fun h ↦ hxA h.1]
      simp_rw [hU_apply]
      rw [lintegral_lintegral_swap
        (hF_joint.aemeasurable.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))]
      refine setLIntegral_congr_fun (hA.inter measurableSet_Ioi) fun x ⟨_, hx⟩ ↦ ?_
      simp [f, Set.mem_Ioi.mp hx,
        ENNReal.ofReal_toReal ((hlint_lt hx).trans_lt ENNReal.ofReal_lt_top).ne]

/-- Every one-sided uniform distribution `uniformMeasure 0 θ` (`θ > 0`) belongs to `ℱ`. -/
theorem uniformMeasure_zero_mem_decreasingPosDensityFamily {θ : ℝ} (hθ : 0 < θ) :
    uniformMeasure 0 θ ∈ decreasingPosDensityFamily := by
  rw [decreasingPosDensityFamily_eq_mixtureHull]
  exact ⟨Measure.dirac ⟨θ, hθ⟩, inferInstance, (Measure.dirac_bind
    (measurable_uniformMeasure.comp (measurable_const.prodMk measurable_subtype_coe))
    ⟨θ, hθ⟩).symm⟩

/-- Every `uniformMeasure 0 θ` (`θ > 0`) is extreme in `Mix {unif(0, η) : η > 0}`. -/
theorem isExtremeMeasure_uniformMeasure_zero {θ : ℝ} (hθ : 0 < θ) :
    IsExtremeMeasure (mixtureHull fun η : Set.Ioi (0 : ℝ) ↦ uniformMeasure 0 η.1)
      (uniformMeasure 0 θ) := by
  rw [← decreasingPosDensityFamily_eq_mixtureHull]
  refine ⟨uniformMeasure_zero_mem_decreasingPosDensityFamily hθ, ?_⟩
  rintro P₁ P₂ ⟨hP₁_prob, f₁, hf₁0, hf₁_anti, hP₁_eq⟩ ⟨hP₂_prob, f₂, hf₂0, hf₂_anti, hP₂_eq⟩
    α hα0 hα1 hdecomp
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have htail : P₁ (Set.Ioi θ) = 0 ∧ P₂ (Set.Ioi θ) = 0 := by
    have hu0 : uniformMeasure 0 θ (Set.Ioi θ) = 0 := by
      rw [uniformMeasure_apply, show Set.Ioi θ ∩ Set.Ioc 0 θ = ∅ by
        ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc, mem_empty_iff_false, iff_false,
          not_and]; intro h1 _ h2; linarith]; simp
    rw [hdecomp, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
      smul_eq_mul, add_eq_zero, mul_eq_zero, mul_eq_zero] at hu0
    exact ⟨hu0.1.resolve_left (ENNReal.ofReal_pos.mpr hα0).ne',
      hu0.2.resolve_left (ENNReal.ofReal_pos.mpr h1α).ne'⟩
  have hf₁m := measurable_indicator_Ioi_of_antitoneOn hf₁_anti
  have hf₂m := measurable_indicator_Ioi_of_antitoneOn hf₂_anti
  have hP_wd : ∀ (P : Measure ℝ) (f : ℝ → ℝ),
      P = (volume.restrict (Set.Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (f x)) →
      P = volume.withDensity (fun x ↦ ENNReal.ofReal ((Set.Ioi 0).indicator f x)) := by
    intro P f hPf; rw [hPf, ← withDensity_indicator measurableSet_Ioi]
    congr 1; ext x; by_cases hx : x ∈ Set.Ioi (0 : ℝ) <;> simp [hx]
  have hcomb_wd : uniformMeasure 0 θ = volume.withDensity (fun x ↦ ENNReal.ofReal
      (α * (Set.Ioi 0).indicator f₁ x + (1 - α) * (Set.Ioi 0).indicator f₂ x)) := by
    rw [hdecomp, hP_wd P₁ f₁ hP₁_eq, hP_wd P₂ f₂ hP₂_eq,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top,
      ← withDensity_add_left (hf₁m.ennreal_ofReal.const_smul _)]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hnn1 : 0 ≤ (Set.Ioi 0).indicator f₁ x := by
      by_cases hx : x ∈ Set.Ioi (0 : ℝ) <;> [simp [hx, hf₁0 x hx]; simp [hx]]
    have hnn2 : 0 ≤ (Set.Ioi 0).indicator f₂ x := by
      by_cases hx : x ∈ Set.Ioi (0 : ℝ) <;> [simp [hx, hf₂0 x hx]; simp [hx]]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [ENNReal.ofReal_add (mul_nonneg hα0.le hnn1) (mul_nonneg h1α.le hnn2),
      ENNReal.ofReal_mul hα0.le, ENNReal.ofReal_mul h1α.le]
  let S : Set ℝ := {t : ℝ | t ∈ Set.Ioo 0 θ ∧ α * f₁ t + (1 - α) * f₂ t = θ⁻¹}
  have hS_ae : ∀ᵐ t ∂volume, t ∈ Set.Ioo 0 θ → t ∈ S := by
    rw [uniformMeasure_eq_withDensity, show (fun x ↦ pdf.uniformPDF (Set.Ioc 0 θ) x volume) =
        fun x ↦ ENNReal.ofReal (uniformPDFReal 0 θ x) from
        funext uniformPDF_eq_ofReal_uniformPDFReal] at hcomb_wd
    filter_upwards [(withDensity_eq_iff_of_sigmaFinite
      measurable_uniformPDFReal.ennreal_ofReal.aemeasurable
      (((hf₁m.const_mul α).add (hf₂m.const_mul (1 - α))).ennreal_ofReal).aemeasurable).mp
      hcomb_wd] with x hx hmem
    simp only [Pi.add_apply] at hx
    rw [uniformPDFReal_of_mem ⟨hmem.1, hmem.2.le⟩, sub_zero,
      Set.indicator_of_mem (Set.mem_Ioi.mpr hmem.1),
      Set.indicator_of_mem (Set.mem_Ioi.mpr hmem.1)] at hx
    exact ⟨hmem, ((ENNReal.ofReal_eq_ofReal_iff (inv_nonneg.mpr hθ.le)
      (add_nonneg (mul_nonneg hα0.le (hf₁0 x hmem.1))
        (mul_nonneg h1α.le (hf₂0 x hmem.1)))).mp hx).symm⟩
  have hex_S_Ioo : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ θ → (S ∩ Set.Ioo a b).Nonempty := by
    intro a b ha hab hb; by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hv0 : volume (Set.Ioo a b) = 0 := measure_mono_null
      (show Set.Ioo a b ⊆ {t : ℝ | ¬ (t ∈ Set.Ioo 0 θ → t ∈ S)} from fun t ht hall ↦
        Set.eq_empty_iff_forall_notMem.mp hemp t ⟨hall ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩, ht⟩)
      (ae_iff.mp hS_ae)
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' (Real.volume_Ioo ▸ hv0)
  have hconst_Ioo : ∀ x y : ℝ, x ∈ Set.Ioo 0 θ → y ∈ Set.Ioo 0 θ →
      f₁ x = f₁ y ∧ f₂ x = f₂ y := fun x y hx hy ↦ by
    obtain ⟨u, huS, hu_ab⟩ := hex_S_Ioo 0 (min x y) le_rfl (lt_min hx.1 hy.1)
      ((min_le_left x y).trans hx.2.le)
    obtain ⟨v, hvS, hv_ab⟩ := hex_S_Ioo (max x y) θ (hx.1.le.trans (le_max_left x y))
      (max_lt hx.2 hy.2) le_rfl
    have := hf₁_anti huS.1.1 hx.1 (hu_ab.2.le.trans (min_le_left x y))
    have := hf₁_anti hx.1 hvS.1.1 ((le_max_left x y).trans hv_ab.1.le)
    have := hf₂_anti huS.1.1 hx.1 (hu_ab.2.le.trans (min_le_left x y))
    have := hf₂_anti hx.1 hvS.1.1 ((le_max_left x y).trans hv_ab.1.le)
    have := hf₁_anti huS.1.1 hy.1 (hu_ab.2.le.trans (min_le_right x y))
    have := hf₁_anti hy.1 hvS.1.1 ((le_max_right x y).trans hv_ab.1.le)
    have := hf₂_anti huS.1.1 hy.1 (hu_ab.2.le.trans (min_le_right x y))
    have := hf₂_anti hy.1 hvS.1.1 ((le_max_right x y).trans hv_ab.1.le)
    have := huS.2; have := hvS.2; constructor <;> nlinarith
  have hx₀ : θ / 2 ∈ Set.Ioo 0 θ := ⟨by positivity, by linarith⟩
  have hP_eq_unif : ∀ (P : Measure ℝ) [IsProbabilityMeasure P] (f : ℝ → ℝ),
      (∀ x > 0, 0 ≤ f x) → Measurable ((Set.Ioi 0).indicator f) →
      P = (volume.restrict (Set.Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (f x)) →
      P (Set.Ioi θ) = 0 → (∀ x ∈ Set.Ioo 0 θ, f x = f (θ / 2)) → P = uniformMeasure 0 θ := by
    intro P hPp f hf0 hfm hP_eq hP_tail hf_const
    have h0_tail : ∀ᵐ x ∂volume, x ∈ Set.Ioi θ →
        ENNReal.ofReal ((Set.Ioi 0).indicator f x) = 0 :=
      (ae_restrict_iff' measurableSet_Ioi).mp ((lintegral_eq_zero_iff hfm.ennreal_ofReal).mp
        (by simpa only [hP_wd P f hP_eq, withDensity_apply _ measurableSet_Ioi] using hP_tail))
    have hP_ind : P = volume.withDensity
        ((Set.Ioc 0 θ).indicator fun _ ↦ ENNReal.ofReal (f (θ / 2))) := by
      rw [hP_wd P f hP_eq]; refine withDensity_congr_ae ?_
      filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ x ∂volume, x ≠ θ), h0_tail] with x hxθ hxt
      by_cases hx0 : x ∈ Set.Ioi (0 : ℝ)
      · rcases lt_trichotomy x θ with hlt | rfl | hgt
        · rw [Set.indicator_of_mem hx0, Set.indicator_of_mem (⟨hx0, hlt.le⟩ : x ∈ Set.Ioc 0 θ),
            hf_const x ⟨hx0, hlt⟩]
        · exact (hxθ rfl).elim
        · rw [hxt hgt, Set.indicator_of_notMem (fun h : x ∈ Set.Ioc 0 θ ↦ not_le_of_gt hgt h.2)]
      · rw [Set.indicator_of_notMem hx0, ENNReal.ofReal_zero,
          Set.indicator_of_notMem (fun h : x ∈ Set.Ioc 0 θ ↦ hx0 h.1)]
    have h1 : P Set.univ = 1 := hPp.measure_univ
    rw [hP_ind, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc, sub_zero,
      ← ENNReal.ofReal_mul (hf0 _ hx₀.1), ← ENNReal.ofReal_one] at h1
    have hc_eq : f (θ / 2) = θ⁻¹ := eq_inv_of_mul_eq_one_left
      ((ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (hf0 _ hx₀.1) hθ.le) zero_le_one).mp h1)
    rw [hP_ind, hc_eq, uniformMeasure_eq_withDensity]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [uniformPDF_eq_ofReal_uniformPDFReal]
    by_cases hx : x ∈ Set.Ioc 0 θ
    · rw [Set.indicator_of_mem hx, uniformPDFReal_of_mem hx, sub_zero]
    · rw [Set.indicator_of_notMem hx, uniformPDFReal_of_notMem hx, ENNReal.ofReal_zero]
  exact (hP_eq_unif P₁ f₁ hf₁0 hf₁m hP₁_eq htail.1 fun x hx ↦ (hconst_Ioo x _ hx hx₀).1).trans
    (hP_eq_unif P₂ f₂ hf₂0 hf₂m hP₂_eq htail.2 fun x hx ↦ (hconst_Ioo x _ hx hx₀).2).symm

/-- The decreasing-density family `ℱ` on `(0, ∞)` admits a discrete mixture representation over
the countable family of dyadic uniform distributions. -/
theorem hasDiscreteMixtureRepr_decreasingPosDensityFamily :
    HasDiscreteMixtureRepr (Subtype.val : decreasingPosDensityFamily → Measure ℝ) := by
  let Q : ℤ × ℤ → Measure ℝ := fun km ↦
    uniformMeasure ((km.1 : ℝ) * (2 : ℝ) ^ km.2) (((km.1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ km.2)
  have hQ : ∀ km, IsProbabilityMeasure (Q km) := fun km ↦
    isProbabilityMeasure_uniformMeasure (by
      have : (0 : ℝ) < (2 : ℝ) ^ km.2 := by positivity
      push_cast; linarith)
  have hmem : ∀ μ : decreasingPosDensityFamily,
      μ.1 ∈ mixtureHull (fun θ : Set.Ioi (0 : ℝ) ↦ uniformMeasure 0 θ.1) :=
    fun μ ↦ decreasingPosDensityFamily_eq_mixtureHull ▸ μ.2
  choose τ hτ_prob hτ_eq using hmem
  simpa only [fun μ ↦ (hτ_eq μ).symm] using HasDiscreteMixtureRepr.bind Q hQ
    (fun θ : Set.Ioi (0 : ℝ) ↦ dyadicWeight 0 θ.1) (fun θ km ↦ dyadicWeight_nonneg 0 θ.1 km)
    (fun θ ↦ hasSum_dyadicWeight θ.2)
    (fun km ↦ (measurable_dyadicWeight km).comp (measurable_const.prodMk measurable_subtype_coe))
    (fun θ ↦ uniformMeasure_eq_sum_dyadic θ.2) τ hτ_prob

/-- The decreasing-density family `ℱ` on `(0, ∞)` admits no minimal discrete mixture
representation: no countable family `Q` satisfies `ℱ = discreteMixtureHull Q`. -/
theorem not_exists_minimal_discreteMixtureRepr_decreasingPosDensityFamily
    {E : Type*} [Countable E] (Q : E → Measure ℝ) :
    decreasingPosDensityFamily ≠ discreteMixtureHull Q := by
  intro heq
  have hrange_sub : Set.range (fun θ : Set.Ioi (0 : ℝ) ↦ uniformMeasure 0 θ.1) ⊆ Set.range Q := by
    rintro P ⟨θ, rfl⟩; have hext := isExtremeMeasure_uniformMeasure_zero θ.2
    rw [← decreasingPosDensityFamily_eq_mixtureHull, heq] at hext
    exact extreme_subset_range_of_discreteMixtureHull Q hext
  have hinj : Function.Injective (fun θ : Set.Ioi (0 : ℝ) ↦ uniformMeasure 0 θ.1) :=
      fun θ₁ θ₂ h ↦ by
    have hmean := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) h
    simp only [integral_id_uniformMeasure θ₁.2, integral_id_uniformMeasure θ₂.2] at hmean
    exact Subtype.ext (by linarith)
  have _ : Countable (Set.range (fun θ : Set.Ioi (0 : ℝ) ↦ uniformMeasure 0 θ.1)) :=
    ((Set.countable_range Q).mono hrange_sub).to_subtype
  have hIoi_c : (Set.Ioi (0 : ℝ)).Countable := Set.countable_coe_iff.mp <|
    Function.Injective.countable
      (f := Set.rangeFactorization (fun θ : Set.Ioi (0 : ℝ) ↦ uniformMeasure 0 θ.1))
      (fun _ _ h ↦ hinj (congrArg Subtype.val h))
  refine not_countable_univ (α := ℝ) ?_
  rw [show (Set.univ : Set ℝ) = Set.Ioi 0 ∪ ({0} ∪ Neg.neg '' Set.Ioi (0 : ℝ)) by
    ext x; simp only [mem_univ, mem_union, mem_Ioi, mem_singleton_iff, mem_image, true_iff]
    rcases lt_trichotomy 0 x with h | rfl | h
    · exact Or.inl h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨-x, neg_pos.mpr h, neg_neg x⟩)]
  exact hIoi_c.union ((Set.countable_singleton 0).union (hIoi_c.image _))

end DecreasingPosDensity

/-! ### Rational one-sided uniform mixtures versus their `L¹(ℝ)` closed convex hull -/

section RationalUniformClosure

/-- The countable family `{unif(0, q) : q ∈ ℚ, q > 0}` of rational one-sided uniform laws. -/
def ratPosUniformFamily (q : {q : ℚ // 0 < q}) : Measure ℝ :=
  uniformMeasure 0 (q.1 : ℝ)

/-- Unfolding lemma for `ratPosUniformFamily`. -/
theorem ratPosUniformFamily_def (q : {q : ℚ // 0 < q}) :
    ratPosUniformFamily q = uniformMeasure 0 (q.1 : ℝ) := by rfl

private lemma discreteMixtureHull_ratPosUniformFamily_subset :
    discreteMixtureHull ratPosUniformFamily ⊆
      mixtureHull (fun θ : Set.Ioi (0 : ℝ) ↦ uniformMeasure 0 θ.1) := by
  rw [discreteMixtureHull_eq_mixtureHull]
  rintro P ⟨τ, hτ, rfl⟩
  let emb : {q : ℚ // 0 < q} → Set.Ioi (0 : ℝ) := fun q ↦ ⟨(q.1 : ℝ), Rat.cast_pos.mpr q.2⟩
  have hemb : Measurable emb := Measurable.of_discrete
  have hU : Measurable (fun θ : Set.Ioi (0 : ℝ) ↦ uniformMeasure 0 θ.1) :=
    measurable_uniformMeasure.comp (measurable_const.prodMk measurable_subtype_coe)
  exact ⟨τ.map emb, (Measure.isProbabilityMeasure_map_iff hemb.aemeasurable).mpr hτ,
    (Measure.bind_map hemb.aemeasurable hU.aemeasurable).symm⟩

/-- The irrational-endpoint law `unif(0, √2)` does not belong to `discreteMixtureHull` of
`ratPosUniformFamily`. -/
theorem uniformMeasure_zero_sqrt_two_notMem_discreteMixtureHull_rat :
    uniformMeasure 0 √2 ∉ discreteMixtureHull ratPosUniformFamily := by
  intro hmem
  have hsqrt_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hext := isExtremeMeasure_uniformMeasure_zero hsqrt_pos
  obtain ⟨q, hq_eq⟩ := extreme_subset_range_of_discreteMixtureHull ratPosUniformFamily
    ⟨hmem, fun P₁ P₂ h₁ h₂ α hα0 hα1 hd ↦ hext.2 P₁ P₂
      (discreteMixtureHull_ratPosUniformFamily_subset h₁)
      (discreteMixtureHull_ratPosUniformFamily_subset h₂) α hα0 hα1 hd⟩
  have hmean := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) hq_eq
  simp only [ratPosUniformFamily_def, integral_id_uniformMeasure (Rat.cast_pos.mpr q.2),
    integral_id_uniformMeasure hsqrt_pos] at hmean
  exact irrational_sqrt_two ⟨q.1, by linarith⟩

/-- Every uniform density `uniformPDFReal a b` belongs to `L¹(ℝ)`. -/
theorem memLp_one_uniformPDFReal (a b : ℝ) : MemLp (uniformPDFReal a b) 1 volume := by
  rw [memLp_one_iff_integrable]; refine ⟨measurable_uniformPDFReal.aestronglyMeasurable, ?_⟩
  have hnn : ∀ x : ℝ, 0 ≤ uniformPDFReal a b x := fun x ↦ by
    by_cases hx : x ∈ Set.Ioc a b
    · rw [uniformPDFReal_of_mem hx]; exact inv_nonneg.mpr (sub_nonneg.mpr (hx.1.trans_le hx.2).le)
    · rw [uniformPDFReal_of_notMem hx]
  change (∫⁻ x : ℝ, ‖uniformPDFReal a b x‖ₑ ∂volume) < ⊤
  rw [show (fun x : ℝ ↦ ‖uniformPDFReal a b x‖ₑ) = fun x ↦ pdf.uniformPDF (Set.Ioc a b) x volume
    from funext fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn x), uniformPDF_eq_ofReal_uniformPDFReal]]
  have huniv : uniformMeasure a b Set.univ < ⊤ := measure_lt_top _ _
  rwa [uniformMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at huniv

/-- In `L¹(ℝ)`, the density of `unif(0, √2)` belongs to the closed convex hull of the rational
one-sided uniform densities, yet no measure in `discreteMixtureHull ratPosUniformFamily` has this
`L¹` density. -/
theorem uniformZeroLp_sqrt_two_mem_closure_convexHull_rat :
    let uLp : ℝ → Lp ℝ 1 volume :=
      fun θ ↦ (memLp_one_uniformPDFReal 0 θ).toLp (uniformPDFReal 0 θ)
    uLp √2 ∈ closure (convexHull ℝ (Set.range fun q : {q : ℚ // 0 < q} ↦ uLp (q.1 : ℝ))) ∧
      ¬ ∃ P ∈ discreteMixtureHull ratPosUniformFamily,
        P = volume.withDensity (fun x ↦ ENNReal.ofReal (uLp √2 x)) := by
  intro uLp
  have hsqrt_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt_gt1 : (1 : ℝ) < √2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
  refine ⟨?_, fun ⟨P, hP_mem, hP_eq⟩ ↦ uniformMeasure_zero_sqrt_two_notMem_discreteMixtureHull_rat
    ((by
      rw [hP_eq, uniformMeasure_eq_withDensity]
      exact withDensity_congr_ae ((memLp_one_uniformPDFReal 0 √2).coeFn_toLp.mono fun x hx ↦ by
        dsimp only [uLp]; rw [hx, uniformPDF_eq_ofReal_uniformPDFReal]) :
          P = uniformMeasure 0 √2) ▸ hP_mem)⟩
  choose q hq_gt hq_lt using fun n : ℕ ↦
    exists_rat_btwn (lt_add_of_pos_right √2 (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
  have hq_pos : ∀ n, 0 < q n := fun n ↦ by exact_mod_cast hsqrt_pos.trans (hq_gt n)
  refine mem_closure_of_tendsto (b := atTop) (f := fun n : ℕ ↦ uLp (q n : ℝ)) ?_
    (Eventually.of_forall fun n ↦ subset_convexHull ℝ _ ⟨⟨q n, hq_pos n⟩, rfl⟩)
  have h01 : ∀ {b : ℝ}, 1 ≤ b → ∀ x, 0 ≤ uniformPDFReal 0 b x ∧ uniformPDFReal 0 b x ≤ 1 :=
    fun {b} hb x ↦ by
      by_cases hx : x ∈ Set.Ioc 0 b
      · rw [uniformPDFReal_of_mem hx, sub_zero]; exact ⟨by positivity, inv_le_one_of_one_le₀ hb⟩
      · rw [uniformPDFReal_of_notMem hx]; exact ⟨le_rfl, zero_le_one⟩
  have hdom : Tendsto (fun n : ℕ ↦ ∫ x : ℝ, |uniformPDFReal 0 (q n : ℝ) x -
      uniformPDFReal 0 √2 x|) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      ((Set.Ioc 0 (√2 + 1)).indicator fun _ ↦ (2 : ℝ))
      (fun _ ↦ (continuous_abs.measurable.comp
        (measurable_uniformPDFReal.sub measurable_uniformPDFReal)).aestronglyMeasurable)
      ((integrableOn_const (by simp : volume (Set.Ioc 0 (√2 + 1)) < ⊤).ne).integrable_indicator
        measurableSet_Ioc) (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (abs_nonneg _)]
      have hqn_ub : (q n : ℝ) ≤ √2 + 1 := by
        linarith [(hq_lt n).le, show (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 from
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)]
      by_cases hx : x ∈ Set.Ioc 0 (√2 + 1)
      · obtain ⟨h1a, h1b⟩ := h01 (hsqrt_gt1.trans (hq_gt n)).le x
        obtain ⟨h2a, h2b⟩ := h01 hsqrt_gt1.le x
        rw [Set.indicator_of_mem hx]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · simp [hx, uniformPDFReal_of_notMem (fun h : x ∈ Set.Ioc 0 (q n : ℝ) ↦
          hx ⟨h.1, h.2.trans hqn_ub⟩), uniformPDFReal_of_notMem (fun h : x ∈ Set.Ioc 0 √2 ↦
          hx ⟨h.1, h.2.trans (by linarith)⟩)]
    · have hrhs : Tendsto (fun n : ℕ ↦ √2 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (√2 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at hrhs
      have hqn_tend : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 √2) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
          (fun n ↦ (hq_gt n).le) (fun n ↦ (hq_lt n).le)
      by_cases hx : x ∈ Set.Ioc 0 √2
      · have ht : Tendsto (fun n : ℕ ↦ |(q n : ℝ)⁻¹ - (√2)⁻¹|) atTop (𝓝 |(√2)⁻¹ - (√2)⁻¹|) :=
          ((hqn_tend.inv₀ hsqrt_pos.ne').sub tendsto_const_nhds).abs
        rw [sub_self, abs_zero] at ht
        exact ht.congr' ((Eventually.of_forall fun n ↦
          (⟨hx.1, hx.2.trans (hq_gt n).le⟩ : x ∈ Set.Ioc 0 (q n : ℝ))).mono fun n hn ↦ by
            dsimp only
            rw [uniformPDFReal_of_mem hn, uniformPDFReal_of_mem hx, sub_zero, sub_zero])
      · have hnot_ev : ∀ᶠ n in atTop, x ∉ Set.Ioc 0 (q n : ℝ) := by
          rcases le_or_gt x 0 with hx0 | hx0
          · exact Eventually.of_forall fun _ h ↦ not_lt_of_ge hx0 h.1
          · filter_upwards [hqn_tend.eventually (gt_mem_nhds
              (lt_of_not_ge fun hle ↦ hx ⟨hx0, hle⟩))] with _ hn h
            exact not_lt_of_ge h.2 hn
        exact tendsto_const_nhds.congr' (hnot_ev.mono fun n hn ↦ by
          dsimp only; rw [uniformPDFReal_of_notMem hn, uniformPDFReal_of_notMem hx, sub_self,
            abs_zero])
  rw [integral_zero] at hdom; rw [Metric.tendsto_atTop]; intro ε hε
  rcases Metric.tendsto_atTop.mp hdom ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm, L1.norm_eq_integral_norm]
  rw [integral_congr_ae ((Lp.coeFn_sub (uLp (q n : ℝ)) (uLp √2)).and
    ((memLp_one_uniformPDFReal 0 (q n : ℝ)).coeFn_toLp.and
      (memLp_one_uniformPDFReal 0 √2).coeFn_toLp) |>.mono fun x ⟨h1, h2, h3⟩ ↦ by
        rw [h1, Pi.sub_apply, h2, h3, Real.norm_eq_abs])]
  simpa [Real.dist_eq, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] using hN n hn

end RationalUniformClosure

/-! ### Dense linear span of shifted Cauchy densities in `L¹(ℝ)` -/

section ShiftedCauchySpan

/-- Every Cauchy density `cauchyPDFReal θ γ` belongs to `L¹(ℝ)`. -/
theorem memLp_one_cauchyPDFReal (θ : ℝ) (γ : ℝ≥0) : MemLp (cauchyPDFReal θ γ) 1 volume :=
  memLp_one_iff_integrable.mpr (integrable_cauchyPDFReal θ)

/-- The characteristic function `t ↦ exp(i t θ - γ |t|)` of `cauchyMeasure θ γ` has no real
zeroes. -/
theorem charFun_cauchyMeasure_ne_zero (θ : ℝ) (γ : ℝ≥0) (t : ℝ) :
    charFun (cauchyMeasure θ γ) t ≠ 0 := by
  rw [charFun_cauchyMeasure]; exact Complex.exp_ne_zero _

private lemma cauchyPDFReal_conv_ae_eq (r : ℝ≥0) (hr : r ≠ 0) :
    (cauchyPDFReal 0 1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] cauchyPDFReal 0 r) =ᵐ[volume]
      cauchyPDFReal 0 (1 + r) := by
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  have hmem_top : MemLp (cauchyPDFReal 0 r) ⊤ volume :=
    memLp_top_of_bound (measurable_cauchyPDFReal 0 r).aestronglyMeasurable (π⁻¹ * (r : ℝ)⁻¹)
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (cauchyPDF_pos 0 hr t).le, cauchyPDFReal_def']
        exact mul_le_of_le_one_right (by positivity)
          (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ((t - 0) / (r : ℝ))])))
  have hwd := conv_withDensity_ofReal_eq_withDensity_convolution
    (measurable_cauchyPDFReal 0 1) (measurable_cauchyPDFReal 0 r)
    (fun x ↦ (cauchyPDF_pos 0 one_ne_zero x).le) (fun x ↦ (cauchyPDF_pos 0 hr x).le)
    (ae_of_all _ (ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.mul ℝ ℝ)
      (memLp_one_cauchyPDFReal 0 1) hmem_top))
  have h1r_ne : (1 + r : ℝ≥0) ≠ 0 := by positivity
  have hc1 := cauchyMeasure_conv_cauchyMeasure 0 0 1 r
  have hpdf : ∀ γ : ℝ≥0, cauchyPDF 0 γ = fun x ↦ ENNReal.ofReal (cauchyPDFReal 0 γ x) :=
    fun _ ↦ rfl
  rw [add_zero, cauchyMeasure_of_scale_ne_zero 0 one_ne_zero,
    cauchyMeasure_of_scale_ne_zero 0 hr, cauchyMeasure_of_scale_ne_zero 0 h1r_ne,
    hpdf 1, hpdf r, hpdf (1 + r)] at hc1
  rw [hc1] at hwd
  rw [show ContinuousLinearMap.lsmul ℝ ℝ = ContinuousLinearMap.mul ℝ ℝ by ext; simp]
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite
    (measurable_cauchyPDFReal 0 (1 + r)).ennreal_ofReal.aemeasurable
    (AEStronglyMeasurable.convolution _ (measurable_cauchyPDFReal 0 1).aestronglyMeasurable
      (measurable_cauchyPDFReal 0 r).aestronglyMeasurable).aemeasurable.ennreal_ofReal).mp hwd]
    with x hx
  exact ((ENNReal.ofReal_eq_ofReal_iff (cauchyPDF_pos 0 h1r_ne x).le
    (integral_nonneg fun t ↦ mul_nonneg (cauchyPDF_pos 0 one_ne_zero t).le
      (cauchyPDF_pos 0 hr (x - t)).le)).mp hx).symm

/-- The closed linear span of the shifted unit-scale Cauchy densities
`{x ↦ π⁻¹ (1 + (x - θ)²)⁻¹ : θ ∈ ℝ}` in `L¹(ℝ)` is the entire space `L¹(ℝ)`. -/
theorem topologicalClosure_span_shifted_cauchy_eq_top :
    (Submodule.span ℝ (Set.range fun θ : ℝ ↦
      (memLp_one_cauchyPDFReal θ 1).toLp (cauchyPDFReal θ 1))).topologicalClosure = ⊤ := by
  let cauchyLp : ℝ → Lp ℝ 1 volume :=
    fun θ ↦ (memLp_one_cauchyPDFReal θ 1).toLp (cauchyPDFReal θ 1)
  let W := (Submodule.span ℝ (Set.range cauchyLp)).topologicalClosure
  by_contra hne_top
  obtain ⟨f, hf_notMem⟩ : ∃ f : Lp ℝ 1 volume, f ∉ W := by
    by_contra hall; push Not at hall; exact hne_top (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨φ, u, hφf_lt, hu_lt⟩ := geometric_hahn_banach_point_closed W.convex
    (Submodule.isClosed_topologicalClosure _) hf_notMem
  have hφ_zero_W : ∀ w ∈ W, φ w = 0 := fun w hw ↦ by
    by_contra hne; have hlt := hu_lt (((u - 1) / φ w) • w) (W.smul_mem _ hw)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt; linarith
  have hφf_ne : φ f ≠ 0 := by have h0 := hu_lt 0 W.zero_mem; rw [map_zero] at h0; linarith
  have hφ_shift : ∀ y : ℝ, φ (cauchyLp y) = 0 := fun y ↦
    hφ_zero_W _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨y, rfl⟩))
  have htrans_c : ∀ y : ℝ, volume.translateLp 1 (-y) (cauchyLp 0) = cauchyLp y := fun y ↦ by
    rw [Lp.ext_iff]
    filter_upwards [MemLp.coeFn_translateLp_toLp (memLp_one_cauchyPDFReal 0 1) (-y),
      (memLp_one_cauchyPDFReal y 1).coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, cauchyPDFReal_def, cauchyPDFReal_def, sub_zero, ← sub_eq_add_neg]
  have hφ_conv1 : ∀ h : Lp ℝ 1 volume,
      φ (TauCeti.convolutionLp ENNReal.one_ne_top (cauchyPDFReal 0 1) volume h) = 0 := fun h ↦ by
    have hh_int : Integrable (⇑h) volume := L1.integrable_coeFn h
    have hh_mem : MemLp (⇑h) 1 volume := Lp.memLp h
    have hsym : TauCeti.convolutionLp ENNReal.one_ne_top (cauchyPDFReal 0 1) volume h =
        TauCeti.convolutionLp ENNReal.one_ne_top (⇑h) volume (cauchyLp 0) := by
      have hlhs : TauCeti.convolutionLp ENNReal.one_ne_top (cauchyPDFReal 0 1) volume h =
          TauCeti.convolutionLp ENNReal.one_ne_top (cauchyPDFReal 0 1) volume
            (hh_mem.toLp (⇑h)) := by rw [Lp.ext_iff.mpr hh_mem.coeFn_toLp]
      rw [hlhs, Lp.ext_iff]
      exact ((TauCeti.convolutionLp_ae_eq_convolution ENNReal.one_ne_top
        (integrable_cauchyPDFReal 0 (γ := 1)) hh_mem).trans (EventuallyEq.of_eq
          (convolution_symm (ContinuousLinearMap.lsmul ℝ ℝ) (by ext; simp)))).trans
          (TauCeti.convolutionLp_ae_eq_convolution ENNReal.one_ne_top hh_int
            (memLp_one_cauchyPDFReal 0 1)).symm
    rw [hsym, TauCeti.convolutionLp_apply ENNReal.one_ne_top hh_int (cauchyLp 0),
      ← φ.integral_comp_comm
        (TauCeti.integrable_smul_translateLp ENNReal.one_ne_top hh_int (cauchyLp 0))]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [map_smul, htrans_c y, hφ_shift y, smul_zero]; rfl
  let ψ : ℝ → ℝ := fun y ↦ φ (volume.translateLp 1 (-y) f)
  have hψ_cont : Continuous ψ :=
    φ.continuous.comp ((Measure.continuous_translateLp ENNReal.one_ne_top f).comp continuous_neg)
  let M : ℝ := ‖φ‖ * ‖f‖
  have hM_nn : 0 ≤ M := mul_nonneg (norm_nonneg φ) (norm_nonneg f)
  have hψ_bound : ∀ y : ℝ, ‖ψ y‖ ≤ M := fun y ↦
    (φ.le_opNorm _).trans_eq (by rw [(volume.translateLp 1 (-y)).norm_map])
  have hint_gt1 : ∀ {s : ℝ}, 1 < s → ∫ y : ℝ, (y ^ 2 + s ^ 2)⁻¹ * ψ y = 0 := by
    intro s hs; let r : ℝ≥0 := ⟨s - 1, (sub_pos.mpr hs).le⟩
    have hr_ne : r ≠ 0 := fun h0 ↦ by linarith [show (r : ℝ) = 0 from mod_cast h0,
      show (r : ℝ) = s - 1 from rfl]
    have hconv_eq : TauCeti.convolutionLp ENNReal.one_ne_top
        (cauchyPDFReal 0 1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] cauchyPDFReal 0 r) volume f =
        TauCeti.convolutionLp ENNReal.one_ne_top (cauchyPDFReal 0 (1 + r)) volume f := by
      rw [TauCeti.convolutionLp_apply ENNReal.one_ne_top
          ((integrable_cauchyPDFReal 0).integrable_convolution _ (integrable_cauchyPDFReal 0)) f,
        TauCeti.convolutionLp_apply ENNReal.one_ne_top (integrable_cauchyPDFReal 0) f]
      exact integral_congr_ae ((cauchyPDFReal_conv_ae_eq r hr_ne).mono fun y hy ↦ by
        dsimp only; rw [hy])
    have h0 := hφ_conv1 (TauCeti.convolutionLp ENNReal.one_ne_top (cauchyPDFReal 0 r) volume f)
    have hcomp := congrArg (fun T : Lp ℝ 1 volume →L[ℝ] Lp ℝ 1 volume ↦ φ (T f))
      (TauCeti.convolutionLp_convolution (F := ℝ) ENNReal.one_ne_top
        (integrable_cauchyPDFReal 0 (γ := 1)) (integrable_cauchyPDFReal 0 (γ := r)))
    dsimp only [ContinuousLinearMap.comp_apply] at hcomp
    rw [← hcomp, hconv_eq,
      TauCeti.convolutionLp_apply ENNReal.one_ne_top (integrable_cauchyPDFReal 0) f,
      ← φ.integral_comp_comm (TauCeti.integrable_smul_translateLp ENNReal.one_ne_top
        (integrable_cauchyPDFReal 0) f)] at h0
    have h1r_coe : ((1 + r : ℝ≥0) : ℝ) = s := by push_cast; change 1 + (s - 1) = s; ring
    have h0' : (π⁻¹ * s) * ∫ y : ℝ, (y ^ 2 + s ^ 2)⁻¹ * ψ y = 0 := by
      rw [← integral_const_mul]
      refine (integral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans h0
      simp only [map_smul, smul_eq_mul, ψ, cauchyPDFReal_def, sub_zero, h1r_coe, mul_assoc]
    exact (mul_eq_zero.mp h0').resolve_left (by positivity)
  have hinv_int : Integrable (fun y : ℝ ↦ (y ^ 2 + 1)⁻¹) volume := by
    rw [show (fun y : ℝ ↦ (y ^ 2 + 1)⁻¹) = fun y ↦ π * cauchyPDFReal 0 1 y by
      ext y; rw [cauchyPDFReal_def, sub_zero]; have := Real.pi_pos.ne'; push_cast; field_simp]
    exact (integrable_cauchyPDFReal 0 (γ := 1)).const_mul π
  let a : ℕ → ℝ := fun k ↦ ∫ y : ℝ, ψ y * (y ^ 2 + 1)⁻¹ ^ (k + 1)
  let B : ℝ := ∫ y : ℝ, M * (y ^ 2 + 1)⁻¹
  have hB_nn : 0 ≤ B := integral_nonneg fun y ↦ by positivity
  have hinv_le1 : ∀ y : ℝ, (y ^ 2 + 1)⁻¹ ≤ 1 := fun y ↦ inv_le_one_of_one_le₀ (by nlinarith)
  have hinv_pos : ∀ y : ℝ, 0 < (y ^ 2 + 1)⁻¹ := fun y ↦ inv_pos.mpr (by positivity)
  have ha_le : ∀ k : ℕ, ‖a k‖ ≤ B := fun k ↦ norm_integral_le_of_norm_le (hinv_int.const_mul M)
    (ae_of_all _ fun y ↦ by
      rw [norm_mul, norm_pow, Real.norm_of_nonneg (hinv_pos y).le, pow_succ]
      calc ‖ψ y‖ * ((y ^ 2 + 1)⁻¹ ^ k * (y ^ 2 + 1)⁻¹)
          ≤ M * (1 * (y ^ 2 + 1)⁻¹) := mul_le_mul (hψ_bound y)
            (mul_le_mul_of_nonneg_right
              (pow_le_one₀ (hinv_pos y).le (hinv_le1 y)) (hinv_pos y).le)
            (mul_nonneg (pow_nonneg (hinv_pos y).le _) (hinv_pos y).le) hM_nn
        _ = M * (y ^ 2 + 1)⁻¹ := by ring)
  have hser : ∀ {δ : ℝ}, |δ| < 1 →
      HasSum (fun k : ℕ ↦ a k * (-δ) ^ k) (∫ y : ℝ, (y ^ 2 + (1 + δ))⁻¹ * ψ y) := by
    intro δ hδ
    have hgs := hasSum_geometric_of_lt_one (abs_nonneg δ) hδ
    have hdom := hasSum_integral_of_dominated_convergence
      (F := fun k y ↦ (ψ y * (y ^ 2 + 1)⁻¹ ^ (k + 1)) * (-δ) ^ k)
      (f := fun y ↦ (y ^ 2 + (1 + δ))⁻¹ * ψ y)
      (fun k y ↦ (M * |δ| ^ k) * (y ^ 2 + 1)⁻¹)
      (fun k ↦ ((hψ_cont.mul (((continuous_id.pow 2).add continuous_const).inv₀
        (fun x : ℝ ↦ by dsimp; linarith [sq_nonneg x]) |>.pow (k + 1))).mul
        continuous_const).measurable.aestronglyMeasurable)
      (fun k ↦ ae_of_all _ fun y ↦ by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, Real.norm_eq_abs δ,
          Real.norm_of_nonneg (hinv_pos y).le, pow_succ]
        calc ‖ψ y‖ * ((y ^ 2 + 1)⁻¹ ^ k * (y ^ 2 + 1)⁻¹) * |δ| ^ k
            ≤ M * (1 * (y ^ 2 + 1)⁻¹) * |δ| ^ k := mul_le_mul_of_nonneg_right
              (mul_le_mul (hψ_bound y) (mul_le_mul_of_nonneg_right
                (pow_le_one₀ (hinv_pos y).le (hinv_le1 y)) (hinv_pos y).le)
                (mul_nonneg (pow_nonneg (hinv_pos y).le _) (hinv_pos y).le) hM_nn)
              (pow_nonneg (abs_nonneg δ) _)
          _ = (M * |δ| ^ k) * (y ^ 2 + 1)⁻¹ := by ring)
      (ae_of_all _ fun y ↦ (hgs.summable.mul_left M).mul_right _)
      ((hinv_int.const_mul (M * (1 - |δ|)⁻¹)).congr (ae_of_all _ fun y ↦ by
        simp_rw [mul_assoc, tsum_mul_left, tsum_mul_right, hgs.tsum_eq]))
      (ae_of_all _ fun y ↦ by
        let r : ℝ := -δ * (y ^ 2 + 1)⁻¹
        have hr : ‖r‖ < 1 := by
          rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (hinv_pos y)]
          exact (mul_le_of_le_one_right (abs_nonneg δ) (hinv_le1 y)).trans_lt hδ
        have h1 : (ψ y * (y ^ 2 + 1)⁻¹) * (1 - r)⁻¹ = (y ^ 2 + (1 + δ))⁻¹ * ψ y := by
          have hy1 : y ^ 2 + 1 ≠ 0 := by positivity
          have hyδ : y ^ 2 + (1 + δ) ≠ 0 := by linarith [sq_nonneg y, (abs_lt.mp hδ).1]
          have h1r : 1 - r = (y ^ 2 + (1 + δ)) * (y ^ 2 + 1)⁻¹ := by
            dsimp only [r]; field_simp [hy1]; ring
          rw [h1r, mul_inv, inv_inv, mul_assoc,
            show (y ^ 2 + 1)⁻¹ * ((y ^ 2 + (1 + δ))⁻¹ * (y ^ 2 + 1)) =
              ((y ^ 2 + 1)⁻¹ * (y ^ 2 + 1)) * (y ^ 2 + (1 + δ))⁻¹ by ring,
            inv_mul_cancel₀ hy1, one_mul, mul_comm]
        exact h1 ▸ ((hasSum_geometric_of_norm_lt_one hr).mul_left (ψ y * (y ^ 2 + 1)⁻¹)).congr_fun
          fun k ↦ by dsimp only [r]; ring)
    exact hdom.congr_fun fun k ↦ (integral_mul_const _ _).symm
  have ha0 : ∀ m : ℕ, a m = 0 := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      suffices hnorm0 : ‖a m‖ ≤ 0 from norm_le_zero_iff.mp hnorm0
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      let δ : ℝ := min (1 / 2) (ε / (2 * (B + 1)))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
      have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
      have hδ_lt1 : |δ| < 1 := by rw [abs_of_pos hδ_pos]; linarith
      have hs_gt1 : 1 < √(1 + δ) := Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
      have h0_sum : HasSum (fun k : ℕ ↦ a k * (-δ) ^ k) 0 := by
        have h := hser hδ_lt1
        rwa [← Real.sq_sqrt (by linarith : 0 ≤ 1 + δ), hint_gt1 hs_gt1] at h
      have hshift := (hasSum_nat_add_iff' (m + 1)).mpr h0_sum
      have hinit : ∑ i ∈ Finset.range (m + 1), a i * (-δ) ^ i = a m * (-δ) ^ m := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ by
          rw [ih i (Finset.mem_range.mp hi), zero_mul], zero_add]
      rw [hinit, zero_sub] at hshift
      have hmaj : Summable fun k : ℕ ↦ (B * δ ^ (m + 1)) * δ ^ k :=
        (hasSum_geometric_of_lt_one hδ_pos.le (by linarith)).summable.mul_left _
      have hterm_le : ∀ k : ℕ, ‖a (k + (m + 1)) * (-δ) ^ (k + (m + 1))‖ ≤
          (B * δ ^ (m + 1)) * δ ^ k := fun k ↦ by
        rw [norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg hδ_pos.le, pow_add δ k (m + 1)]
        calc ‖a (k + (m + 1))‖ * (δ ^ k * δ ^ (m + 1))
            ≤ B * (δ ^ k * δ ^ (m + 1)) := mul_le_mul_of_nonneg_right (ha_le _) (by positivity)
          _ = (B * δ ^ (m + 1)) * δ ^ k := by ring
      have hle_tsum : ‖-(a m * (-δ) ^ m)‖ ≤ ∑' k : ℕ, (B * δ ^ (m + 1)) * δ ^ k := by
        rw [← hshift.tsum_eq]
        exact (norm_tsum_le_tsum_norm (hmaj.of_norm_bounded fun k ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hterm_le k)).trans
          (Summable.tsum_le_tsum hterm_le (hmaj.of_norm_bounded fun k ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hterm_le k) hmaj)
      rw [norm_neg, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg hδ_pos.le, tsum_mul_left,
        (hasSum_geometric_of_lt_one hδ_pos.le (by linarith)).tsum_eq, pow_succ] at hle_tsum
      have hinv2 : (1 - δ)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) zero_lt_two]; linarith
      have hcancel : ‖a m‖ * δ ^ m ≤ (2 * (B + 1) * δ) * δ ^ m :=
        hle_tsum.trans (by
          calc B * (δ ^ m * δ) * (1 - δ)⁻¹ ≤ B * (δ ^ m * δ) * 2 :=
                mul_le_mul_of_nonneg_left hinv2 (by positivity)
            _ ≤ (B + 1) * (δ ^ m * δ) * 2 := by gcongr; linarith
            _ = (2 * (B + 1) * δ) * δ ^ m := by ring)
      exact (le_of_mul_le_mul_right hcancel (pow_pos hδ_pos m)).trans (by
        calc 2 * (B + 1) * δ ≤ 2 * (B + 1) * (ε / (2 * (B + 1))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity))
  have hint_pos : ∀ n : ℕ, ∫ t : ℝ, cauchyPDFReal 0 1 t * ψ ((n + 1 : ℝ)⁻¹ * t) = 0 := fun n ↦ by
    let sn : ℝ := (n + 1 : ℝ)⁻¹
    have hsn : 0 < sn := by positivity
    have hsn_le1 : sn ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hδn : |sn ^ 2 - 1| < 1 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hsn.le hsn_le1))]
      linarith [pow_pos hsn 2]
    have hre0 : ∫ y : ℝ, (y ^ 2 + sn ^ 2)⁻¹ * ψ y = 0 := by
      have hs := hser hδn
      simp only [ha0, zero_mul, show 1 + (sn ^ 2 - 1) = sn ^ 2 by ring] at hs
      exact hs.unique hasSum_zero
    have hcomp := Measure.integral_comp_mul_left (fun y : ℝ ↦ (y ^ 2 + sn ^ 2)⁻¹ * ψ y) sn
    rw [hre0, smul_zero] at hcomp
    have hmul0 : (π⁻¹ * sn ^ 2) * ∫ t : ℝ, (((sn * t) ^ 2 + sn ^ 2)⁻¹ * ψ (sn * t)) = 0 := by
      rw [hcomp, mul_zero]
    rw [← integral_const_mul] at hmul0
    refine (integral_congr_ae (ae_of_all _ fun t ↦ ?_)).trans hmul0
    have hsn_ne := hsn.ne'; dsimp only [sn] at hsn_ne ⊢
    rw [cauchyPDFReal_def, sub_zero]; push_cast; field_simp [hsn_ne]
  have htend : Tendsto (fun n : ℕ ↦ ∫ t : ℝ, cauchyPDFReal 0 1 t * ψ ((n + 1 : ℝ)⁻¹ * t))
      atTop (𝓝 (∫ t : ℝ, cauchyPDFReal 0 1 t * ψ 0)) :=
    tendsto_integral_of_dominated_convergence (fun t ↦ cauchyPDFReal 0 1 t * M)
      (fun _ ↦ ((measurable_cauchyPDFReal 0 1).mul
        (hψ_cont.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable)
      ((integrable_cauchyPDFReal 0 (γ := 1)).mul_const _)
      (fun _ ↦ ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cauchyPDF_pos 0 one_ne_zero t)]
        exact mul_le_mul_of_nonneg_left (hψ_bound _) (cauchyPDF_pos 0 one_ne_zero t).le)
      (ae_of_all _ fun t ↦ tendsto_const_nhds.mul (hψ_cont.continuousAt.tendsto.comp
        (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const t)))
  have hlim0 : ∫ t : ℝ, cauchyPDFReal 0 1 t * ψ 0 = 0 :=
    tendsto_nhds_unique htend (by simp_rw [hint_pos]; exact tendsto_const_nhds)
  rw [integral_mul_const, integral_cauchyPDFReal_eq_one 0 one_ne_zero, one_mul] at hlim0
  exact hφf_ne ((show ψ 0 = φ f by simp [ψ, neg_zero, Measure.translateLp_zero]) ▸ hlim0)

/-- Dropping nonnegativity of mixing weights strictly enlarges the Cauchy hull: `-cauchyLp 0`
belongs to the closed linear span of shifted Cauchy densities in `L¹(ℝ)` with integral `-1`,
whereas no probability mixture in `mixtureHull (cauchyMeasure · 1)` has `-cauchyLp 0` as its
`withDensity` integrand. -/
theorem neg_cauchyLp_mem_topologicalClosure_span_not_mixtureHull :
    let cauchyLp : ℝ → Lp ℝ 1 volume :=
      fun θ ↦ (memLp_one_cauchyPDFReal θ 1).toLp (cauchyPDFReal θ 1);
    -cauchyLp 0 ∈ (Submodule.span ℝ (Set.range cauchyLp)).topologicalClosure ∧
      ∫ x : ℝ, (-cauchyLp 0) x = -1 ∧
      ¬ ∃ P ∈ mixtureHull (fun θ : ℝ ↦ cauchyMeasure θ 1),
        P = volume.withDensity (fun x ↦ ENNReal.ofReal ((-cauchyLp 0) x)) := by
  intro cauchyLp
  have hae : ⇑(-cauchyLp 0) =ᵐ[volume] fun x ↦ -cauchyPDFReal 0 1 x :=
    ((Lp.coeFn_neg (cauchyLp 0)).and (memLp_one_cauchyPDFReal 0 1).coeFn_toLp).mono
      fun x ⟨h1, h2⟩ ↦ by rw [h1, Pi.neg_apply, h2]
  refine ⟨by rw [topologicalClosure_span_shifted_cauchy_eq_top]; trivial,
    by rw [integral_congr_ae hae, integral_neg, integral_cauchyPDFReal_eq_one 0 one_ne_zero], ?_⟩
  rintro ⟨P, ⟨τ, hτ, rfl⟩, hwd⟩
  have hc_meas : Measurable (fun θ : ℝ ↦ cauchyMeasure θ 1) :=
    Measure.measurable_of_measurable_coe _ fun A hA ↦ by
      rw [show (fun θ : ℝ ↦ cauchyMeasure θ 1 A) =
          fun θ ↦ ∫⁻ x in A, cauchyPDF θ 1 x ∂volume by
        ext θ; rw [cauchyMeasure_of_scale_ne_zero θ one_ne_zero, withDensity_apply _ hA]]
      exact (show Measurable (Function.uncurry fun θ x : ℝ ↦ cauchyPDF θ 1 x) by
        change Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (π⁻¹ * 1 * ((p.2 - p.1) ^ 2 + 1 ^ 2)⁻¹)
        fun_prop).lintegral_prod_right'
  have hprob : IsProbabilityMeasure (τ.bind fun θ : ℝ ↦ cauchyMeasure θ 1) :=
    isProbabilityMeasure_bind hc_meas.aemeasurable (ae_of_all _ fun _ ↦ inferInstance)
  have hzero : volume.withDensity (fun x ↦ ENNReal.ofReal ((-cauchyLp 0) x)) = 0 :=
    (withDensity_eq_zero_iff (Lp.aestronglyMeasurable _).aemeasurable.ennreal_ofReal).mpr
      (hae.mono fun x hx ↦ by
        dsimp only; rw [hx]
        exact ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (cauchyPDF_pos 0 one_ne_zero x).le))
  have h1 : (τ.bind fun θ : ℝ ↦ cauchyMeasure θ 1) Set.univ = 1 := hprob.measure_univ
  rw [hwd, hzero, FunLike.coe_zero, Pi.zero_apply] at h1; exact one_ne_zero h1.symm

end ShiftedCauchySpan

/-! ### Enlarged-space sufficiency and Markov mixture representations -/

section EnlargedSufficiencyConverse

/-- Forward product enlargement: for a Markov kernel `Q : Kernel E S` and probability measure `τ`,
`τ ⊗ₘ Q` has marginals `τ` and `τ.bind Q` and conditional distribution `Q` given `Prod.fst`. -/
theorem enlarged_compProd_marginals_and_hasCondDistrib {E S : Type*}
    [MeasurableSpace E] [MeasurableSpace S] (Q : Kernel E S) [IsMarkovKernel Q]
    (τ : Measure E) [IsProbabilityMeasure τ] :
    (τ ⊗ₘ Q).map Prod.fst = τ ∧ (τ ⊗ₘ Q).map Prod.snd = τ.bind Q ∧
      HasCondDistrib Prod.snd Prod.fst Q (τ ⊗ₘ Q) :=
  ⟨Measure.fst_compProd τ Q, Measure.snd_compProd τ Q,
    { aemeasurable := aemeasurable_id
      map_eq := by rw [← Measure.fst, Measure.fst_compProd τ Q]; exact Measure.map_id }⟩

/-- Converse from Blackwell sufficiency of `Prod.fst` for `R : Kernel Θ (E × S)` with marginals
`P` and `τ` to a Markov mixture representation `P θ = (τ θ).bind Q`. -/
theorem exists_markovKernel_of_enlarged_blackwellSufficient {Θ E S : Type*}
    [MeasurableSpace Θ] [MeasurableSpace E] [MeasurableSpace S]
    {τ : Θ → Measure E} {P : Θ → Measure S} {R : Kernel Θ (E × S)}
    (hX : ∀ θ, (R θ).map Prod.snd = P θ) (hT : ∀ θ, (R θ).map Prod.fst = τ θ)
    (hSuff : IsBlackwellSufficient (R.map Prod.fst) R) :
    ∃ Q : Kernel E S, IsMarkovKernel Q ∧ ∀ θ, P θ = (τ θ).bind Q := by
  rcases isBlackwellSufficient_iff.mp hSuff with ⟨M, hM, hRM⟩
  refine ⟨M.map Prod.snd, Kernel.IsMarkovKernel.map M measurable_snd, fun θ ↦ ?_⟩
  have hRθ : R θ = (τ θ).bind M := by
    have hc := congrArg (· θ) hRM
    rwa [Kernel.comp_apply, Kernel.map_apply _ measurable_fst, hT θ] at hc
  rw [← hX θ, hRθ,
    Measure.map_bind (Kernel.measurable M).aemeasurable measurable_snd.aemeasurable]
  exact Measure.bind_congr_right (ae_of_all _ fun y ↦ (Kernel.map_apply M measurable_snd y).symm)

/-- Converse from shared `HasCondDistrib` given `Prod.fst` on the enlarged space `E × S`. -/
theorem exists_markovKernel_of_enlarged_hasCondDistrib {E S : Type*}
    [MeasurableSpace E] [MeasurableSpace S] {D : Set (Measure E)}
    {P : D → Measure S} {R : D → Measure (E × S)} {Q₀ : Kernel E S} [IsMarkovKernel Q₀]
    (hD : ∀ τ ∈ D, IsProbabilityMeasure τ)
    (hX : ∀ τ : D, (R τ).map Prod.snd = P τ) (hT : ∀ τ : D, (R τ).map Prod.fst = τ.1)
    (hCond : ∀ τ : D, HasCondDistrib Prod.snd Prod.fst Q₀ (R τ)) :
    ∃ Q : Kernel E S, IsMarkovKernel Q ∧ ∀ τ : D, P τ = τ.1.bind Q := by
  refine ⟨Q₀, inferInstance, fun τ ↦ ?_⟩
  have _ : IsProbabilityMeasure τ.1 := hD τ.1 τ.2
  have hR_eq : R τ = τ.1 ⊗ₘ Q₀ := by
    simpa using
      (HasLaw.prodMk_of_hasCondDistrib ⟨measurable_fst.aemeasurable, hT τ⟩ (hCond τ)).map_eq
  rw [← hX τ, hR_eq, ← Measure.snd, Measure.snd_compProd]

/-- Borel-space regular conditional distribution converse from `condDistrib` agreement `τ`-a.e. -/
theorem exists_markovKernel_of_enlarged_condDistrib_ae_eq {E S : Type*}
    [MeasurableSpace E] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    {D : Set (Measure E)} {P : D → Measure S} {R : D → Measure (E × S)}
    {μ₀ : Measure (E × S)} [IsFiniteMeasure μ₀] (hR : ∀ τ : D, IsProbabilityMeasure (R τ))
    (hX : ∀ τ : D, (R τ).map Prod.snd = P τ) (hT : ∀ τ : D, (R τ).map Prod.fst = τ.1)
    (hSuff : ∀ τ : D, condDistrib Prod.snd Prod.fst (R τ) =ᵐ[τ.1]
      condDistrib Prod.snd Prod.fst μ₀) :
    ∃ Q : Kernel E S, IsMarkovKernel Q ∧ ∀ τ : D, P τ = τ.1.bind Q := by
  refine ⟨condDistrib Prod.snd Prod.fst μ₀, inferInstance, fun τ ↦ ?_⟩
  have _ := hR τ
  rw [← hX τ, ← condDistrib_comp_map measurable_fst.aemeasurable measurable_snd.aemeasurable,
    hT τ]
  exact Measure.bind_congr_right (hSuff τ)

end EnlargedSufficiencyConverse

/-! ### Priors on mixture families, domination, and finite-partition filtration trees -/

section BayesianPriorsAndTrees

/-- Pushforward of a prior `π₀` on mixing probability measures to `mixtureHull Q`. -/
def mixtureHullPriorPushforward {E S : Type*} [MeasurableSpace E] [MeasurableSpace S]
    (Q : E → Measure S) (π₀ : Measure {τ : Measure E // IsProbabilityMeasure τ}) :
    Measure (mixtureHull Q) :=
  π₀.map fun τ ↦ ⟨τ.1.bind Q, τ.1, τ.2, rfl⟩

/-- Unfolding lemma for `mixtureHullPriorPushforward`. -/
theorem mixtureHullPriorPushforward_def {E S : Type*} [MeasurableSpace E] [MeasurableSpace S]
    (Q : E → Measure S) (π₀ : Measure {τ : Measure E // IsProbabilityMeasure τ}) :
    mixtureHullPriorPushforward Q π₀ = π₀.map fun τ ↦ ⟨τ.1.bind Q, τ.1, τ.2, rfl⟩ := by rfl

/-- Pushing a probability prior forward along `Q` yields a probability prior on `mixtureHull Q`
whose predictive barycenter belongs to `mixtureHull Q`. -/
theorem isProbabilityMeasure_and_barycenter_mixtureHullPriorPushforward {E S : Type*}
    [MeasurableSpace E] [MeasurableSpace S] {Q : E → Measure S}
    (hQm : Measurable Q) (hQp : ∀ i, IsProbabilityMeasure (Q i))
    (π₀ : Measure {τ : Measure E // IsProbabilityMeasure τ}) [IsProbabilityMeasure π₀] :
    IsProbabilityMeasure (mixtureHullPriorPushforward Q π₀) ∧
      (mixtureHullPriorPushforward Q π₀).bind Subtype.val = (π₀.bind Subtype.val).bind Q ∧
      (mixtureHullPriorPushforward Q π₀).bind Subtype.val ∈ mixtureHull Q ∧
      IsProbabilityMeasure ((mixtureHullPriorPushforward Q π₀).bind Subtype.val) := by
  have hmix_meas : Measurable (fun τ : {τ : Measure E // IsProbabilityMeasure τ} ↦
      (⟨τ.1.bind Q, τ.1, τ.2, rfl⟩ : mixtureHull Q)) :=
    (Measure.measurable_of_measurable_coe _ fun A hA ↦ by
      simp_rw [Measure.bind_apply hA hQm.aemeasurable]
      exact (Measure.measurable_lintegral ((Measure.measurable_coe hA).comp hQm)).comp
        measurable_subtype_coe).subtype_mk
  have hbar_eq : (mixtureHullPriorPushforward Q π₀).bind Subtype.val =
      (π₀.bind Subtype.val).bind Q := by
    rw [mixtureHullPriorPushforward_def,
      Measure.bind_map hmix_meas.aemeasurable measurable_subtype_coe.aemeasurable,
      Measure.bind_bind measurable_subtype_coe.aemeasurable hQm.aemeasurable]
  have hπ_prob : IsProbabilityMeasure (π₀.bind Subtype.val) :=
    isProbabilityMeasure_bind measurable_subtype_coe.aemeasurable (ae_of_all _ fun τ ↦ τ.2)
  exact ⟨(Measure.isProbabilityMeasure_map_iff hmix_meas.aemeasurable).mpr inferInstance, hbar_eq,
    hbar_eq ▸ ⟨π₀.bind Subtype.val, hπ_prob, rfl⟩,
    hbar_eq ▸ isProbabilityMeasure_bind hQm.aemeasurable (ae_of_all _ hQp)⟩

/-- Every member of `discreteMixtureHull Q` is dominated by any measure `ν` dominating `Q`. -/
theorem absolutelyContinuous_of_mem_discreteMixtureHull {E S : Type*} [MeasurableSpace S]
    {Q : E → Measure S} {ν : Measure S} (hdom : ∀ i, Q i ≪ ν)
    {P : Measure S} (hP : P ∈ discreteMixtureHull Q) : P ≪ ν := by
  rcases hP with ⟨w, _, _, rfl⟩
  exact Measure.AbsolutelyContinuous.mk fun A hA hνA ↦ by
    rw [Measure.sum_apply _ hA]; simp [fun i ↦ hdom i hνA]

/-- The predictive barycenter `Ξ.bind Subtype.val` of any measure on `M` is dominated by `ν`
whenever every member of `M` is dominated by `ν`. -/
theorem absolutelyContinuous_barycenter_of_prior {S : Type*} [MeasurableSpace S]
    {M : Set (Measure S)} {ν : Measure S} (hdom : ∀ P ∈ M, P ≪ ν)
    (Ξ : Measure M) : Ξ.bind Subtype.val ≪ ν :=
  Measure.AbsolutelyContinuous.mk fun A hA hνA ↦ by
    rw [Measure.bind_apply hA measurable_subtype_coe.aemeasurable]
    simp [fun P : M ↦ hdom P.1 P.2 hνA]

/-- Nested sequence of finite measurable partitions `(F n)_{n ∈ ℕ}` of `S` into nonempty cells. -/
structure IsNestedFinitePartitionFiltration {S : Type*} [MeasurableSpace S]
    (k : ℕ → ℕ) (F : ∀ n, Fin (k n) → Set S) : Prop where
  nonempty_atom : ∀ n i, (F n i).Nonempty
  measurableSet_atom : ∀ n i, MeasurableSet (F n i)
  pairwise_disjoint : ∀ n, Pairwise fun i j ↦ Disjoint (F n i) (F n j)
  iUnion_eq_univ : ∀ n, (⋃ i : Fin (k n), F n i) = Set.univ
  refines : ∀ n j, ∃ i : Fin (k n), F (n + 1) j ⊆ F n i

/-- The finite-partition sigma-algebra `ℱ_n` generated by `Set.range (F n)`. -/
@[instance_reducible]
def partitionSigmaAlgebra {S : Type*} {k : ℕ → ℕ} (F : ∀ n, Fin (k n) → Set S) (n : ℕ) :
    MeasurableSpace S :=
  MeasurableSpace.generateFrom (Set.range (F n))

/-- Unfolding lemma for `partitionSigmaAlgebra`. -/
theorem partitionSigmaAlgebra_def {S : Type*} {k : ℕ → ℕ} (F : ∀ n, Fin (k n) → Set S) (n : ℕ) :
    partitionSigmaAlgebra F n = MeasurableSpace.generateFrom (Set.range (F n)) := by rfl

/-- Each `partitionSigmaAlgebra F n` is a sub-sigma-algebra and `(ℱ_n)` is a filtration. -/
theorem partitionSigmaAlgebra_le_and_monotone {S : Type*} [MeasurableSpace S]
    {k : ℕ → ℕ} {F : ∀ n, Fin (k n) → Set S} (hF : IsNestedFinitePartitionFiltration k F) :
    (∀ n, partitionSigmaAlgebra F n ≤ ‹MeasurableSpace S›) ∧
      Monotone (partitionSigmaAlgebra F) := by
  classical
  refine ⟨fun n ↦ MeasurableSpace.generateFrom_le (by rintro _ ⟨i, rfl⟩; exact hF.2 n i),
    monotone_nat_of_le_succ fun n ↦ MeasurableSpace.generateFrom_le ?_⟩
  rintro _ ⟨i, rfl⟩
  let J : Finset (Fin (k (n + 1))) := Finset.univ.filter fun j ↦ F (n + 1) j ⊆ F n i
  rw [show F n i = ⋃ j ∈ J, F (n + 1) j by
    ext x; simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, J]
    refine ⟨fun hxi ↦ ?_, fun ⟨j, hsub, hxj⟩ ↦ hsub hxj⟩
    rcases Set.mem_iUnion.mp (hF.iUnion_eq_univ (n + 1) ▸ mem_univ x) with ⟨j, hxj⟩
    obtain ⟨i', hsub⟩ := hF.refines n j
    have hii' : i' = i := by
      by_contra hne; exact Set.disjoint_left.mp (hF.pairwise_disjoint n hne) (hsub hxj) hxi
    exact ⟨j, hii' ▸ hsub, hxj⟩]
  exact Finset.measurableSet_biUnion J fun j _ ↦
    MeasurableSpace.measurableSet_generateFrom ⟨j, rfl⟩

/-- Tree node weight from root and edge conditional probabilities `P[F (n+1) j | F n i]`. -/
def treeNodeWeight {S : Type*} [MeasurableSpace S] (P : Measure S)
    {k : ℕ → ℕ} (F : ∀ n, Fin (k n) → Set S) : ∀ n, Fin (k n) → ℝ≥0∞
  | 0, i => P (F 0 i)
  | n + 1, j => ∑ i : Fin (k n), treeNodeWeight P F n i * P[F (n + 1) j | F n i]

/-- Root unfolding lemma for `treeNodeWeight`. -/
@[simp]
theorem treeNodeWeight_zero {S : Type*} [MeasurableSpace S] (P : Measure S)
    {k : ℕ → ℕ} (F : ∀ n, Fin (k n) → Set S) (i : Fin (k 0)) :
    treeNodeWeight P F 0 i = P (F 0 i) := by rfl

/-- Step unfolding lemma for `treeNodeWeight`. -/
@[simp]
theorem treeNodeWeight_succ {S : Type*} [MeasurableSpace S] (P : Measure S)
    {k : ℕ → ℕ} (F : ∀ n, Fin (k n) → Set S) (n : ℕ) (j : Fin (k (n + 1))) :
    treeNodeWeight P F (n + 1) j =
      ∑ i : Fin (k n), treeNodeWeight P F n i * P[F (n + 1) j | F n i] := by rfl

/-- Multiplying conditional probabilities along the partition tree recovers `P (F n i)` and equals
the product of edge conditional probabilities along the unique ancestor chain. -/
theorem treeNodeWeight_eq_measure_and_chain_prod {S : Type*} [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] {k : ℕ → ℕ} {F : ∀ n, Fin (k n) → Set S}
    (hF : IsNestedFinitePartitionFiltration k F) :
    (∀ n i, treeNodeWeight P F n i = P (F n i)) ∧
      ∀ (n : ℕ) (idx : ∀ m ≤ n, Fin (k m)),
        (∀ m (hm : m < n), F (m + 1) (idx (m + 1) (Nat.succ_le_of_lt hm)) ⊆
          F m (idx m hm.le)) →
        treeNodeWeight P F n (idx n le_rfl) =
          P (F 0 (idx 0 (Nat.zero_le n))) *
            ∏ m : Fin n, P[F (m.1 + 1) (idx (m.1 + 1) (Nat.succ_le_of_lt m.2)) |
              F m.1 (idx m.1 m.2.le)] := by
  have heq : ∀ n i, treeNodeWeight P F n i = P (F n i) := fun n ↦ by
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro j; simp only [treeNodeWeight, ih]
      simp_rw [show ∀ i : Fin (k n), P (F n i) * P[F (n + 1) j | F n i] = P (F n i ∩ F (n + 1) j)
        from fun i ↦ by rw [mul_comm, cond_mul_eq_inter (hF.measurableSet_atom n i)]]
      rw [← measure_biUnion_finset
        (fun _ _ _ _ hne ↦ (hF.pairwise_disjoint n hne).mono inter_subset_left inter_subset_left)
        (fun i _ ↦ (hF.measurableSet_atom n i).inter (hF.measurableSet_atom (n + 1) j))]
      congr 1; rw [show (⋃ i ∈ (Finset.univ : Finset (Fin (k n))), F n i ∩ F (n + 1) j) =
        (⋃ i : Fin (k n), F n i) ∩ F (n + 1) j by ext x; simp, hF.iUnion_eq_univ n, univ_inter]
  refine ⟨heq, fun n ↦ ?_⟩
  induction n with
  | zero => intro idx _; simp
  | succ n ih =>
    intro idx hchain
    let idx' : ∀ m ≤ n, Fin (k m) := fun m hm ↦ idx m (hm.trans (Nat.le_succ n))
    simp only [treeNodeWeight]
    rw [Finset.sum_eq_single (idx n (Nat.le_succ n))]
    · change treeNodeWeight P F n (idx' n le_rfl) *
          P[F (n + 1) (idx (n + 1) le_rfl) | F n (idx' n le_rfl)] = _
      rw [ih idx' (fun m hm ↦ hchain m (Nat.lt_succ_of_lt hm)), Fin.prod_univ_castSucc, mul_assoc]
      rfl
    · intro i _ hne
      rw [cond_apply (hF.measurableSet_atom n i), Set.disjoint_iff_inter_eq_empty.mp
        ((hF.pairwise_disjoint n hne).mono_right (hchain n (Nat.lt_succ_self n))),
        measure_empty, mul_zero, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- Depth-`n` tree measure `P_n` assigning `treeNodeWeight P F n i` to a point in each `F n i`. -/
def treeDepthMeasure {S : Type*} [MeasurableSpace S] (P : Measure S)
    {k : ℕ → ℕ} {F : ∀ n, Fin (k n) → Set S} (hF : IsNestedFinitePartitionFiltration k F)
    (n : ℕ) : Measure S :=
  Measure.sum fun i : Fin (k n) ↦
    treeNodeWeight P F n i • Measure.dirac (hF.nonempty_atom n i).some

/-- Unfolding lemma for `treeDepthMeasure`. -/
theorem treeDepthMeasure_def {S : Type*} [MeasurableSpace S] (P : Measure S)
    {k : ℕ → ℕ} {F : ∀ n, Fin (k n) → Set S} (hF : IsNestedFinitePartitionFiltration k F)
    (n : ℕ) :
    treeDepthMeasure P hF n = Measure.sum fun i : Fin (k n) ↦
      treeNodeWeight P F n i • Measure.dirac (hF.nonempty_atom n i).some := by rfl

/-- Restriction identity `P_n|_{ℱ_n} = P|_{ℱ_n}` on `partitionSigmaAlgebra F n`. -/
theorem treeDepthMeasure_trim_eq {S : Type*} [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] {k : ℕ → ℕ} {F : ∀ n, Fin (k n) → Set S}
    (hF : IsNestedFinitePartitionFiltration k F) (n : ℕ) :
    (treeDepthMeasure P hF n).trim ((partitionSigmaAlgebra_le_and_monotone hF).1 n) =
      P.trim ((partitionSigmaAlgebra_le_and_monotone hF).1 n) := by
  classical
  let hle := (partitionSigmaAlgebra_le_and_monotone hF).1 n
  have hgen_union : ∀ A : Set S, @MeasurableSet S (partitionSigmaAlgebra F n) A →
      ∃ I : Finset (Fin (k n)), A = ⋃ i ∈ I, F n i := by
    intro A hA; change MeasurableSpace.GenerateMeasurable (Set.range (F n)) A at hA
    induction hA with
    | basic B hB => rcases hB with ⟨i, rfl⟩; exact ⟨{i}, by simp⟩
    | empty => exact ⟨∅, by simp⟩
    | compl B _ ih =>
      rcases ih with ⟨I, rfl⟩; refine ⟨Iᶜ, ?_⟩
      ext x; simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_compl, not_exists]
      rcases Set.mem_iUnion.mp (hF.iUnion_eq_univ n ▸ mem_univ x) with ⟨j, hxj⟩
      refine ⟨fun hnot ↦ ⟨j, fun hjI ↦ hnot j hjI hxj, hxj⟩,
        fun ⟨j', hj'not, hxj'⟩ i hiI hxi ↦ ?_⟩
      have hjj' : j' = i := by
        by_contra hne; exact Set.disjoint_left.mp (hF.pairwise_disjoint n hne) hxj' hxi
      exact hj'not (hjj' ▸ hiI)
    | iUnion g _ ih =>
      choose I hI using ih
      exact ⟨Finset.univ.filter fun i ↦ ∃ m : ℕ, i ∈ I m, by ext x; simp [hI, exists_comm]⟩
  refine @Measure.ext S (partitionSigmaAlgebra F n) _ _ fun A hA ↦ ?_
  change (treeDepthMeasure P hF n).trim hle A = P.trim hle A
  rw [trim_measurableSet_eq hle hA, trim_measurableSet_eq hle hA]
  obtain ⟨I, rfl⟩ := hgen_union A hA
  have hAm : MeasurableSet (⋃ i ∈ I, F n i) :=
    Finset.measurableSet_biUnion I fun i _ ↦ hF.measurableSet_atom n i
  rw [treeDepthMeasure, Measure.sum_apply _ hAm, tsum_fintype]
  simp only [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hAm,
    (treeNodeWeight_eq_measure_and_chain_prod P hF).1]
  rw [measure_biUnion_finset (fun i₁ _ i₂ _ hne ↦ hF.pairwise_disjoint n hne)
    (fun i _ ↦ hF.measurableSet_atom n i)]
  have hmem_iff : ∀ j : Fin (k n), (hF.nonempty_atom n j).some ∈ (⋃ i ∈ I, F n i) ↔ j ∈ I :=
    fun j ↦ ⟨fun h ↦ by
      rcases Set.mem_iUnion₂.mp h with ⟨i, hiI, hmem⟩
      have hji : j = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hF.pairwise_disjoint n hne)
          (hF.nonempty_atom n j).some_mem hmem
      exact hji ▸ hiI, fun hjI ↦ Set.mem_iUnion₂.mpr ⟨j, hjI, (hF.nonempty_atom n j).some_mem⟩⟩
  rw [← Finset.sum_subset (Finset.subset_univ I)]
  · exact Finset.sum_congr rfl fun j hjI ↦ by
      rw [Set.indicator_of_mem ((hmem_iff j).mpr hjI), Pi.one_apply, mul_one]
  · intro j _ hjnot; rw [Set.indicator_of_notMem (mt (hmem_iff j).mp hjnot), mul_zero]

/-- Concrete nested finite partition of `ℝ` into `(-∞, 0]`, unit intervals `(m, m + 1]` for
`m < n`, and the tail `(n, ∞)`. -/
def realStepPartition (n : ℕ) (i : Fin (n + 2)) : Set ℝ :=
  if i.1 = 0 then Set.Iic 0 else if i.1 ≤ n then Set.Ioc ((i.1 - 1 : ℕ) : ℝ) (i.1 : ℝ)
  else Set.Ioi (n : ℝ)

/-- Unfolding lemma for `realStepPartition`. -/
theorem realStepPartition_def (n : ℕ) (i : Fin (n + 2)) :
    realStepPartition n i = if i.1 = 0 then Set.Iic 0
      else if i.1 ≤ n then Set.Ioc ((i.1 - 1 : ℕ) : ℝ) (i.1 : ℝ) else Set.Ioi (n : ℝ) := by rfl

/-- Non-vacuity instantiation: `realStepPartition` forms a nested finite measurable partition
filtration of `ℝ` with `n + 2` nonempty cells at depth `n`. -/
theorem isNestedFinitePartitionFiltration_realStepPartition :
    IsNestedFinitePartitionFiltration (fun n ↦ n + 2) realStepPartition where
  nonempty_atom n i := by
    dsimp [realStepPartition]; split_ifs with h0 hle
    · exact ⟨0, le_rfl⟩
    · exact ⟨(i.1 : ℝ), by exact_mod_cast Nat.sub_lt (Nat.pos_of_ne_zero h0) zero_lt_one, le_rfl⟩
    · exact ⟨(n : ℝ) + 1, Set.mem_Ioi.mpr (by linarith)⟩
  measurableSet_atom n i := by
    dsimp [realStepPartition]
    split_ifs <;> [exact measurableSet_Iic; exact measurableSet_Ioc; exact measurableSet_Ioi]
  pairwise_disjoint n := by
    have hlt_disj : ∀ {i j : Fin (n + 2)}, i.1 < j.1 →
        Disjoint (realStepPartition n i) (realStepPartition n j) := fun {i j} hlt ↦ by
      refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
      have hi_le : i.1 ≤ n := by omega
      simp only [realStepPartition, show j.1 ≠ 0 by omega, ↓reduceIte] at hxj
      by_cases hi0 : i.1 = 0
      · simp only [realStepPartition, hi0, ↓reduceIte, Set.mem_Iic] at hxi
        split_ifs at hxj
        · linarith [hxj.1, (Nat.cast_nonneg (j.1 - 1) : (0 : ℝ) ≤ ((j.1 - 1 : ℕ) : ℝ))]
        · linarith [hxj.out, (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
      · simp only [realStepPartition, hi0, hi_le, ↓reduceIte] at hxi
        split_ifs at hxj
        · linarith [hxi.2, hxj.1,
            (show (i.1 : ℝ) ≤ ((j.1 - 1 : ℕ) : ℝ) by exact_mod_cast (by omega : i.1 ≤ j.1 - 1))]
        · linarith [hxi.2, hxj.out, (show (i.1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hi_le)]
    exact fun i j hij ↦
      (lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).elim hlt_disj fun h ↦ (hlt_disj h).symm
  iUnion_eq_univ n := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases le_or_gt x 0 with hx0 | hx0
    · exact ⟨⟨0, by omega⟩, by simp [realStepPartition, hx0]⟩
    · rcases le_or_gt x (n : ℝ) with hxn | hxn
      · have hm0 : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hx0
        refine ⟨⟨⌈x⌉₊, by have := Nat.ceil_le.mpr hxn; omega⟩, ?_⟩
        simp only [realStepPartition, Nat.ne_of_gt hm0, Nat.ceil_le.mpr hxn, ↓reduceIte]
        exact ⟨Nat.lt_ceil.mp (Nat.sub_lt hm0 zero_lt_one), Nat.le_ceil x⟩
      · exact ⟨⟨n + 1, by omega⟩, by simp [realStepPartition, hxn]⟩
  refines n j := by
    by_cases hj0 : j.1 = 0
    · exact ⟨⟨0, by omega⟩, by simp [realStepPartition, hj0]⟩
    · by_cases hjn : j.1 ≤ n
      · exact ⟨⟨j.1, by omega⟩, by simp [realStepPartition, hj0, hjn, show j.1 ≤ n + 1 by omega]⟩
      · refine ⟨⟨n + 1, by omega⟩, fun x hx ↦ ?_⟩
        simp only [realStepPartition, show n + 1 ≠ 0 by omega, show ¬ (n + 1 ≤ n) by omega,
          ↓reduceIte, Set.mem_Ioi]
        simp only [realStepPartition, hj0, ↓reduceIte] at hx; split_ifs at hx
        · simpa [show j.1 - 1 = n by omega] using hx.1
        · exact lt_trans (by exact_mod_cast Nat.lt_succ_self n) hx.out

end BayesianPriorsAndTrees

end Papers.arxiv_2206_11094
