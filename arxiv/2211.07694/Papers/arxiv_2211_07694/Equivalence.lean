module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ennaji, Quentin Mérigot, Luca Nenna,
   Brendan Pass, "Robust risk management via multi-marginal optimal transport",
   arXiv:2211.07694 (v1), https://arxiv.org/abs/2211.07694. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07694.Defs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.OptimalTransport.Gluing
import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Existence

/-!
# Equivalence between Spectral Risk Maximization and Multi-Marginal Optimal Transport

This module formalizes Subsection 2.1 and Section 3 (Lemmas 12, 16, 17, Corollary 13,
Proposition 15, and Theorem 18) of Ennaji–Mérigot–Nenna–Pass, establishing the variational
optimal-transport formula for spectral risk measures, concavity under mixtures, the two-dimensional
monotone-support optimality characterization, gluing of marginal plans, and the exact equivalence
between worst-case spectral risk maximization and $(d + 1)$-marginal optimal transport in Lean with
standard axioms. Expected Shortfall / multi-marginal partial optimal transport and existence of
optimizers on Polish spaces are proved in `Papers.«arxiv-2211.07694».PartialOT`.

## Main declarations

* `Papers.«arxiv-2211.07694».quantile_spectralMeasure_ae`: the quantile function of
  `spectralMeasure α` equals `α` Lebesgue-almost everywhere on `(0, 1)`.
* `Papers.«arxiv-2211.07694».spectralRiskMeasure_eq_sSup_coupling`: variational optimal-transport
  formula for `ProbabilityTheory.spectralRiskMeasure α μ` (achieved by
  `(spectralMeasure α).quantileCoupling μ`).
* `Papers.«arxiv-2211.07694».integral_mul_eq_spectralRiskMeasure_iff_isMonotoneSupport2D`: a
  coupling of `spectralMeasure α` and `μ` attains `spectralRiskMeasure α μ` if and only if its
  topological support is monotone nondecreasing in 2D.
* `Papers.«arxiv-2211.07694».spectralRiskMeasure_convex_comb_le` and
  `Papers.«arxiv-2211.07694».spectralRiskMeasure_map_convex_comb_le`: concavity of
  `μ ↦ spectralRiskMeasure α μ` and `γ ↦ spectralRiskMeasure α (γ.map b)`.
* `Papers.«arxiv-2211.07694».integral_effectiveSurplus_le_spectralRiskMeasure` and
  `Papers.«arxiv-2211.07694».integral_effectiveSurplus_eq_spectralRiskMeasure_iff`:
  monotone-2D-support optimality characterization for augmented `(d + 1)`-marginal couplings.
* `Papers.«arxiv-2211.07694».exists_isMultiCoupling_tailMarginal_eq_isMonotoneSupport2D`: gluing
  lemma lifting any `d`-marginal coupling `γ` of `μ` to a `(d + 1)`-marginal coupling `π` with
  `tailMarginal π = γ` and monotone 2D support for `pairPushforward b π`.
* `Papers.«arxiv-2211.07694».isOptimalMultiPlan_iff_isOptimalRiskCoupling_and_monotone` and
  `Papers.«arxiv-2211.07694».multiOTSupValue_eq_maxSpectralRisk`: equivalence between worst-case
  spectral risk maximization and `(d + 1)`-marginal optimal transport.

## Source correspondence

* Subsection 2.1 (`\label{lem: ot formula for R}`, `\label{coro: concavity}`, Proposition 15):
  `quantile_spectralMeasure_ae`, `spectralRiskMeasure_eq_sSup_coupling`,
  `isGreatest_spectralRiskMeasure_coupling`, `spectralRiskMeasure_convex_comb_le`,
  `spectralRiskMeasure_map_convex_comb_le`.
* Section 3 (`\label{lem: monotone 2d solutions}`, `\label{lem: glueing}`,
  `\label{thm: equivalence with ot}`):
  `integral_mul_eq_spectralRiskMeasure_iff_isMonotoneSupport2D`,
  `integral_effectiveSurplus_le_spectralRiskMeasure`,
  `integral_effectiveSurplus_eq_spectralRiskMeasure_iff`,
  `exists_isMultiCoupling_tailMarginal_eq_isMonotoneSupport2D`,
  `isOptimalMultiPlan_iff_isOptimalRiskCoupling_and_monotone`,
  `multiOTSupValue_eq_maxSpectralRisk`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2211_07694

/-! ### 1. Quantile of `spectralMeasure α`, Lemma 12, and 2D monotone support characterization -/

/-- For any bounded spectral function `α`, the quantile function of `spectralMeasure α` agrees
with `α` Lebesgue-almost everywhere on `(0, 1)`. -/
theorem quantile_spectralMeasure_ae {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α) :
    (spectralMeasure α).quantile =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] α := by
  rw [spectralMeasure_def]
  exact Measure.quantile_map_volume_Ioo_ae
    ((isBoundedSpectralFunction_iff.mp hα).2.mono Set.Ioo_subset_Icc_self)

private lemma ae_mem_Icc_spectralMeasure {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α) :
    ∀ᵐ x ∂(spectralMeasure α), x ∈ Set.Icc (α 0) (α 1) := by
  rw [spectralMeasure_def]
  refine (ae_map_iff hα.aemeasurable_restrict_Ioo measurableSet_Icc).mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with m hm
  exact hα.mem_Icc_of_mem_Icc (Set.Ioo_subset_Icc_self hm)

private lemma ae_nonneg_le_spectralMeasure {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α) :
    ∀ᵐ x ∂(spectralMeasure α), 0 ≤ x ∧ x ≤ α 1 := by
  have h0 : 0 ≤ α 0 := (isBoundedSpectralFunction_iff.mp hα).1 0 ⟨le_rfl, zero_le_one⟩
  filter_upwards [ae_mem_Icc_spectralMeasure hα] with x hx
  exact ⟨h0.trans hx.1, hx.2⟩

/-- Under any coupling `π` of `spectralMeasure α` (for `IsBoundedSpectralFunction α`) and a
probability measure `μ` with `Integrable id μ`, the bilinear product `(x, y) ↦ x * y` is
`π`-integrable. -/
theorem integrable_mul_of_isCoupling {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    {μ : Measure ℝ} {π : Measure (ℝ × ℝ)}
    (hπ : TauCeti.IsCoupling π (spectralMeasure α) μ) (hμ : Integrable id μ) :
    Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) π := by
  have h1 : ∀ᵐ z ∂π, 0 ≤ z.1 ∧ z.1 ≤ α 1 :=
    hπ.measurePreserving_fst.quasiMeasurePreserving.ae (ae_nonneg_le_spectralMeasure hα)
  have h2 : Integrable (fun z : ℝ × ℝ ↦ α 1 * ‖z.2‖) π :=
    (hπ.integrable_comp_snd hμ).norm.const_mul (α 1)
  refine h2.mono' ((measurable_fst.mul measurable_snd).aestronglyMeasurable) ?_
  filter_upwards [h1] with z hz
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hz.1]
  exact mul_le_mul_of_nonneg_right hz.2 (norm_nonneg z.2)

/-- Integrating `z.1 * z.2` against `(spectralMeasure α).quantileCoupling μ` equals
`ProbabilityTheory.spectralRiskMeasure α μ`. -/
theorem integral_mul_quantileCoupling_eq_spectralRiskMeasure {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) (μ : Measure ℝ) :
    ∫ z : ℝ × ℝ, z.1 * z.2 ∂((spectralMeasure α).quantileCoupling μ) =
      ProbabilityTheory.spectralRiskMeasure α μ := by
  have hq : Measurable (fun t ↦ ((spectralMeasure α).quantile t, μ.quantile t)) := by fun_prop
  rw [Measure.quantileCoupling_def,
    integral_map (f := fun z : ℝ × ℝ ↦ z.1 * z.2) hq.aemeasurable
      (measurable_fst.mul measurable_snd).aestronglyMeasurable,
    ProbabilityTheory.spectralRiskMeasure_apply]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  have hae := quantile_spectralMeasure_ae hα
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae
  filter_upwards [hae] with t ht ht_mem
  exact congrArg (· * μ.quantile t) (ht ht_mem)

private lemma coupling_Ioi_prod_Ioi_le_quantileCoupling {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {π : Measure (ℝ × ℝ)}
    (hπ : TauCeti.IsCoupling π μ ν) (a b : ℝ) :
    π (Set.Ioi a ×ˢ Set.Ioi b) ≤ (μ.quantileCoupling ν) (Set.Ioi a ×ˢ Set.Ioi b) := by
  have hπ1 : π (Set.Ioi a ×ˢ Set.Ioi b) ≤ μ (Set.Ioi a) := by
    rw [← hπ.measure_prod_univ measurableSet_Ioi]
    exact measure_mono (Set.prod_mono Subset.rfl (Set.subset_univ _))
  have hπ2 : π (Set.Ioi a ×ˢ Set.Ioi b) ≤ ν (Set.Ioi b) := by
    rw [← hπ.measure_univ_prod measurableSet_Ioi]
    exact measure_mono (Set.prod_mono (Set.subset_univ _) Subset.rfl)
  have hmeas : MeasurableSet (Set.Ioi a ×ˢ Set.Ioi b) := measurableSet_Ioi.prod measurableSet_Ioi
  rw [Measure.quantileCoupling_def, Measure.map_apply (by fun_prop) hmeas,
    Measure.restrict_apply (hmeas.preimage (by fun_prop))]
  have hpre : (fun t ↦ (μ.quantile t, ν.quantile t)) ⁻¹' (Set.Ioi a ×ˢ Set.Ioi b) ∩
      Set.Ioo (0 : ℝ) 1 = Set.Ioo (max (cdf μ a) (cdf ν b)) 1 := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo,
      max_lt_iff]
    constructor
    · rintro ⟨⟨ha, hb⟩, ht0, ht1⟩
      rw [← not_le, Measure.quantile_le_iff μ ht0 ht1, not_le] at ha
      rw [← not_le, Measure.quantile_le_iff ν ht0 ht1, not_le] at hb
      exact ⟨⟨ha, hb⟩, ht1⟩
    · rintro ⟨⟨ha, hb⟩, ht1⟩
      have ht0 : 0 < t := (cdf_nonneg μ a).trans_lt ha
      refine ⟨⟨?_, ?_⟩, ht0, ht1⟩
      · rw [← not_le, Measure.quantile_le_iff μ ht0 ht1]; exact ha.not_ge
      · rw [← not_le, Measure.quantile_le_iff ν ht0 ht1]; exact hb.not_ge
  rw [hpre, Real.volume_Ioo]
  have hsub : 1 - max (cdf μ a) (cdf ν b) = min (1 - cdf μ a) (1 - cdf ν b) := by
    rcases le_total (cdf μ a) (cdf ν b) with h | h
    · rw [max_eq_right h, min_eq_right (sub_le_sub_left h 1)]
    · rw [max_eq_left h, min_eq_left (sub_le_sub_left h 1)]
  rw [hsub, ENNReal.ofReal_min]
  refine le_min ?_ ?_
  · rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact hπ1
  · rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top ν _)]
    exact hπ2

private lemma integral_mul_clamp_le_quantileCoupling {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν)
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hμ_bdd : Integrable id μ) {N : ℝ} (hN : 0 ≤ N) :
    ∫ z : ℝ × ℝ, z.1 * min (max z.2 (-N)) N ∂π ≤
      ∫ z : ℝ × ℝ, z.1 * min (max z.2 (-N)) N ∂(μ.quantileCoupling ν) := by
  let g : ℝ → ℝ := fun y ↦ min (max y (-N)) N + N
  have hg_nonneg : ∀ y : ℝ, 0 ≤ g y := fun y ↦ by
    have : -N ≤ min (max y (-N)) N := le_min (le_max_right _ _) (by linarith)
    dsimp [g]; linarith
  have hg_le : ∀ y : ℝ, g y ≤ 2 * N := fun y ↦ by
    have : min (max y (-N)) N ≤ N := min_le_right _ _
    dsimp [g]; linarith
  have hg_meas : Measurable g := ((measurable_id.max measurable_const).min measurable_const).add
    measurable_const
  have hqc : TauCeti.IsCoupling (μ.quantileCoupling ν) μ ν := μ.isCoupling_quantileCoupling ν
  have hint_fn : ∀ {ρ : Measure (ℝ × ℝ)}, TauCeti.IsCoupling ρ μ ν →
      Integrable (fun z : ℝ × ℝ ↦ z.1 * min (max z.2 (-N)) N) ρ ∧
      Integrable (fun z : ℝ × ℝ ↦ z.1 * g z.2) ρ ∧
      Integrable (fun z : ℝ × ℝ ↦ N * z.1) ρ := by
    intro ρ hρ
    have hf1 : Integrable (fun z : ℝ × ℝ ↦ z.1) ρ := hρ.integrable_comp_fst hμ_bdd
    have hfN : Integrable (fun z : ℝ × ℝ ↦ N * z.1) ρ := hf1.const_mul N
    have hf_clamp : Integrable (fun z : ℝ × ℝ ↦ z.1 * min (max z.2 (-N)) N) ρ := by
      refine (hf1.norm.const_mul N).mono' (measurable_fst.mul ((measurable_snd.max
        measurable_const).min measurable_const)).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      have habs : |min (max z.2 (-N)) N| ≤ N :=
        abs_le.mpr ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm N]
      exact mul_le_mul_of_nonneg_left habs (abs_nonneg z.1)
    have hf_g : Integrable (fun z : ℝ × ℝ ↦ z.1 * g z.2) ρ := by
      refine (hf1.norm.const_mul (2 * N)).mono'
        (measurable_fst.mul (hg_meas.comp measurable_snd)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nonneg z.2), mul_comm (2 * N)]
      exact mul_le_mul_of_nonneg_left (hg_le z.2) (abs_nonneg z.1)
    exact ⟨hf_clamp, hf_g, hfN⟩
  obtain ⟨hπ_c, hπ_g, hπ_N⟩ := hint_fn hπ
  obtain ⟨hqc_c, hqc_g, hqc_N⟩ := hint_fn hqc
  have hsplit : ∀ {ρ : Measure (ℝ × ℝ)}, TauCeti.IsCoupling ρ μ ν →
      Integrable (fun z : ℝ × ℝ ↦ z.1 * g z.2) ρ → Integrable (fun z : ℝ × ℝ ↦ N * z.1) ρ →
      ∫ z : ℝ × ℝ, z.1 * min (max z.2 (-N)) N ∂ρ =
        (∫ z : ℝ × ℝ, z.1 * g z.2 ∂ρ) - ∫ z : ℝ × ℝ, N * z.1 ∂ρ := by
    intro ρ hρ h1 h2
    have hfun : (fun z : ℝ × ℝ ↦ z.1 * min (max z.2 (-N)) N) =
        fun z ↦ z.1 * g z.2 - N * z.1 := by ext z; dsimp [g]; ring
    rw [hfun, integral_sub h1 h2]
  have hN_eq : ∫ z : ℝ × ℝ, N * z.1 ∂π = ∫ z : ℝ × ℝ, N * z.1 ∂(μ.quantileCoupling ν) := by
    rw [hπ.integral_comp_fst (f := fun x ↦ N * x)
        (measurable_const.mul measurable_id).aestronglyMeasurable,
      hqc.integral_comp_fst (f := fun x ↦ N * x)
        (measurable_const.mul measurable_id).aestronglyMeasurable]
  rw [hsplit hπ hπ_g hπ_N, hsplit hqc hqc_g hqc_N, hN_eq]
  refine sub_le_sub_right ?_ _
  have hnn : ∀ {ρ : Measure (ℝ × ℝ)}, TauCeti.IsCoupling ρ μ ν →
      0 ≤ᵐ[ρ] fun z : ℝ × ℝ ↦ z.1 * g z.2 := fun hρ ↦ by
    filter_upwards [hρ.measurePreserving_fst.quasiMeasurePreserving.ae hμ_nn] with z hz
    exact mul_nonneg hz (hg_nonneg z.2)
  have hlint : ∀ {ρ : Measure (ℝ × ℝ)}, TauCeti.IsCoupling ρ μ ν →
      ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (z.1 * g z.2) ∂ρ =
        ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ),
          ρ ({z : ℝ × ℝ | t < z.1} ∩ {z : ℝ × ℝ | s < g z.2}) := by
    intro ρ hρ
    have h1 : ∀ᵐ z ∂ρ, ENNReal.ofReal (z.1 * g z.2) =
        ENNReal.ofReal z.1 * ENNReal.ofReal (g z.2) := by
      filter_upwards [hρ.measurePreserving_fst.quasiMeasurePreserving.ae hμ_nn] with z hz
      exact ENNReal.ofReal_mul hz
    rw [lintegral_congr_ae h1,
      TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter ρ
        (f := fun z : ℝ × ℝ ↦ ENNReal.ofReal z.1)
        (g := fun z : ℝ × ℝ ↦ ENNReal.ofReal (g z.2))
        measurable_fst.ennreal_ofReal.aemeasurable
        (hg_meas.comp measurable_snd).ennreal_ofReal.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦
      setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ congrArg ρ ?_
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le]
  have hset_le : ∀ s t : ℝ, 0 < s → 0 < t →
      π ({z : ℝ × ℝ | t < z.1} ∩ {z : ℝ × ℝ | s < g z.2}) ≤
        (μ.quantileCoupling ν) ({z : ℝ × ℝ | t < z.1} ∩ {z : ℝ × ℝ | s < g z.2}) := by
    intro s t hs ht
    by_cases hsN : s < 2 * N
    · have hset : ∀ ρ : Measure (ℝ × ℝ),
          ρ ({z : ℝ × ℝ | t < z.1} ∩ {z : ℝ × ℝ | s < g z.2}) =
            ρ (Set.Ioi t ×ˢ Set.Ioi (s - N)) := fun ρ ↦ by
        congr 1; ext z
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioi, g]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          have hlt : s - N < min (max z.2 (-N)) N := by linarith
          have hlt1 : s - N < max z.2 (-N) := (lt_min_iff.mp hlt).1
          rcases lt_max_iff.mp hlt1 with hz2 | hneg
          · exact hz2
          · linarith
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          have hlt : s - N < min (max z.2 (-N)) N := lt_min (lt_max_of_lt_left h2) (by linarith)
          linarith
      rw [hset π, hset (μ.quantileCoupling ν)]
      exact coupling_Ioi_prod_Ioi_le_quantileCoupling hπ t (s - N)
    · have hempty : {z : ℝ × ℝ | t < z.1} ∩ {z : ℝ × ℝ | s < g z.2} = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro _; exact not_lt.mpr ((hg_le z.2).trans (not_lt.mp hsN))
      rw [hempty, measure_empty, measure_empty]
  have hle_lint : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (z.1 * g z.2) ∂π ≤
      ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (z.1 * g z.2) ∂(μ.quantileCoupling ν) := by
    rw [hlint hπ, hlint hqc]
    refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun s hs ↦ ?_)
    exact setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht ↦ hset_le s t hs ht)
  rw [integral_eq_lintegral_of_nonneg_ae (hnn hπ) hπ_g.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (hnn hqc) hqc_g.aestronglyMeasurable]
  exact ENNReal.toReal_mono (ofReal_integral_eq_lintegral_ofReal hqc_g (hnn hqc) ▸
    ENNReal.ofReal_ne_top) hle_lint

/-- **Upper bound of Lemma 12**: for any bounded spectral function `α`, any probability measure `μ`
with `Integrable id μ`, and any coupling `π` of `spectralMeasure α` and `μ`,
`∫ z, z.1 * z.2 ∂π ≤ ProbabilityTheory.spectralRiskMeasure α μ`. -/
theorem integral_mul_le_spectralRiskMeasure {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ) {π : Measure (ℝ × ℝ)}
    (hπ : TauCeti.IsCoupling π (spectralMeasure α) μ) :
    ∫ z : ℝ × ℝ, z.1 * z.2 ∂π ≤ ProbabilityTheory.spectralRiskMeasure α μ := by
  have hμ0 : Integrable id (spectralMeasure α) :=
    Integrable.of_mem_Icc (α 0) (α 1) measurable_id.aemeasurable
      (ae_mem_Icc_spectralMeasure hα)
  have hα_nn : ∀ᵐ x ∂(spectralMeasure α), 0 ≤ x :=
    (ae_nonneg_le_spectralMeasure hα).mono fun _ hx ↦ hx.1
  have hqc := (spectralMeasure α).isCoupling_quantileCoupling μ
  have h_tendsto : ∀ {ρ : Measure (ℝ × ℝ)}, TauCeti.IsCoupling ρ (spectralMeasure α) μ →
      Tendsto (fun n : ℕ ↦ ∫ z : ℝ × ℝ, z.1 * min (max z.2 (-(n : ℝ))) (n : ℝ) ∂ρ) atTop
        (𝓝 (∫ z : ℝ × ℝ, z.1 * z.2 ∂ρ)) := by
    intro ρ hρ
    refine tendsto_integral_of_dominated_convergence (fun z : ℝ × ℝ ↦ α 1 * ‖z.2‖)
      (fun n ↦ (measurable_fst.mul ((measurable_snd.max measurable_const).min
        measurable_const)).aestronglyMeasurable)
      ((hρ.integrable_comp_snd hμ).norm.const_mul (α 1)) (fun n ↦ ?_) ?_
    · filter_upwards [hρ.measurePreserving_fst.quasiMeasurePreserving.ae
        (ae_nonneg_le_spectralMeasure hα)] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hz.1]
      refine mul_le_mul hz.2 ?_ (abs_nonneg _) (hz.1.trans hz.2)
      rw [abs_le, Real.norm_eq_abs]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      constructor
      · exact le_min (le_max_of_le_left (neg_abs_le z.2)) (by linarith [abs_nonneg z.2])
      · rcases le_total z.2 0 with hz0 | hz0
        · refine min_le_of_left_le (max_le (hz0.trans (abs_nonneg z.2)) ?_)
          have : -|z.2| ≤ (n : ℝ) := by linarith [abs_nonneg z.2]
          exact le_trans (by linarith [abs_of_nonpos hz0]) (abs_nonneg z.2)
        · exact min_le_of_left_le (max_le (le_abs_self z.2) (by linarith [abs_nonneg z.2]))
    · refine ae_of_all _ fun z ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge |z.2|
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hbounds := abs_le.mp (hN.trans (Nat.cast_le.mpr hn))
      dsimp only
      rw [max_eq_left hbounds.1, min_eq_left hbounds.2]
  have h_le_n : ∀ n : ℕ,
      (∫ z : ℝ × ℝ, z.1 * min (max z.2 (-(n : ℝ))) (n : ℝ) ∂π) ≤
        ∫ z : ℝ × ℝ, z.1 * min (max z.2 (-(n : ℝ))) (n : ℝ)
          ∂((spectralMeasure α).quantileCoupling μ) :=
    fun n ↦ integral_mul_clamp_le_quantileCoupling hπ hα_nn hμ0 (Nat.cast_nonneg n)
  rw [← integral_mul_quantileCoupling_eq_spectralRiskMeasure hα μ]
  exact le_of_tendsto_of_tendsto (h_tendsto hπ) (h_tendsto hqc) (Eventually.of_forall h_le_n)

/-- **Variational characterization of spectral risk measures (greatest value)**: for any bounded
spectral function `α` and any probability measure `μ` with `Integrable id μ`,
`ProbabilityTheory.spectralRiskMeasure α μ` is the maximum of `∫ z, z.1 * z.2 ∂π` over all
couplings `π` of `spectralMeasure α` and `μ`, attained by `(spectralMeasure α).quantileCoupling μ`.
-/
theorem isGreatest_spectralRiskMeasure_coupling {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ) :
    IsGreatest ((fun π ↦ ∫ z : ℝ × ℝ, z.1 * z.2 ∂π) ''
        {π | TauCeti.IsCoupling π (spectralMeasure α) μ})
      (ProbabilityTheory.spectralRiskMeasure α μ) :=
  ⟨⟨(spectralMeasure α).quantileCoupling μ,
    (spectralMeasure α).isCoupling_quantileCoupling μ,
    integral_mul_quantileCoupling_eq_spectralRiskMeasure hα μ⟩,
   by rintro _ ⟨π, hπ, rfl⟩; exact integral_mul_le_spectralRiskMeasure hα hμ hπ⟩

/-- **Variational characterization of spectral risk measures (`sSup` identity)**: for any bounded
spectral function `α` and any probability measure `μ` with `Integrable id μ`,
`ProbabilityTheory.spectralRiskMeasure α μ` equals the supremum of `∫ z, z.1 * z.2 ∂π` over all
couplings `π` of `spectralMeasure α` and `μ`. -/
theorem spectralRiskMeasure_eq_sSup_coupling {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ) :
    ProbabilityTheory.spectralRiskMeasure α μ =
      sSup ((fun π ↦ ∫ z : ℝ × ℝ, z.1 * z.2 ∂π) ''
        {π | TauCeti.IsCoupling π (spectralMeasure α) μ}) :=
  (isGreatest_spectralRiskMeasure_coupling hα hμ).csSup_eq.symm

/-- For any two real measures `μ` and `ν`, the topological support of `μ.quantileCoupling ν` is
monotone nondecreasing in 2D. -/
theorem isMonotoneSupport2D_quantileCoupling (μ ν : Measure ℝ) :
    IsMonotoneSupport2D (μ.quantileCoupling ν).support := by
  rw [isMonotoneSupport2D_iff]
  intro p hp q hq hpq
  by_contra! hqp
  obtain ⟨a, hpa, haq⟩ := exists_between hpq
  obtain ⟨b, hqb, hbp⟩ := exists_between hqp
  let U : Set (ℝ × ℝ) := Set.Iio a ×ˢ Set.Ioi b
  let V : Set (ℝ × ℝ) := Set.Ioi a ×ˢ Set.Iio b
  have hU : 0 < (μ.quantileCoupling ν) U :=
    (Measure.mem_support_iff_forall p).mp hp U ((isOpen_Iio.prod isOpen_Ioi).mem_nhds ⟨hpa, hbp⟩)
  have hV : 0 < (μ.quantileCoupling ν) V :=
    (Measure.mem_support_iff_forall q).mp hq V ((isOpen_Ioi.prod isOpen_Iio).mem_nhds ⟨haq, hqb⟩)
  have hmeasQ : Measurable (fun t ↦ (μ.quantile t, ν.quantile t)) := by fun_prop
  have hex : ∀ {W : Set (ℝ × ℝ)}, MeasurableSet W → 0 < (μ.quantileCoupling ν) W →
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, (μ.quantile t, ν.quantile t) ∈ W := by
    intro W hW hpos
    rw [Measure.quantileCoupling_def, Measure.map_apply hmeasQ hW,
      Measure.restrict_apply (hW.preimage hmeasQ)] at hpos
    have hne : ((fun t ↦ (μ.quantile t, ν.quantile t)) ⁻¹' W ∩ Set.Ioo (0 : ℝ) 1).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨t, htW, htIoo⟩ := hne
    exact ⟨t, htIoo, htW⟩
  obtain ⟨t₁, ht₁, ht₁a, hbt₁⟩ := hex (measurableSet_Iio.prod measurableSet_Ioi) hU
  obtain ⟨t₂, ht₂, hat₂, ht₂b⟩ := hex (measurableSet_Ioi.prod measurableSet_Iio) hV
  rcases le_total t₁ t₂ with hle | hle
  · exact (hbt₁.trans_le (Measure.monotoneOn_quantile ν ht₁ ht₂ hle)).not_gt ht₂b
  · exact (hat₂.trans_le (Measure.monotoneOn_quantile μ ht₂ ht₁ hle)).not_gt ht₁a

private lemma ext_prod_of_Iic {π₁ π₂ : Measure (ℝ × ℝ)} [IsFiniteMeasure π₁]
    (h : ∀ a b : ℝ, π₁ (Set.Iic a ×ˢ Set.Iic b) = π₂ (Set.Iic a ×ˢ Set.Iic b)) :
    π₁ = π₂ := by
  have h1 : ∀ (s : Set ℝ), MeasurableSet s → ∀ b : ℝ,
      π₁ (s ×ˢ Set.Iic b) = π₂ (s ×ˢ Set.Iic b) := by
    intro s hs b
    have hm : (π₁.restrict (Set.univ ×ˢ Set.Iic b)).fst =
        (π₂.restrict (Set.univ ×ˢ Set.Iic b)).fst := by
      refine Measure.ext_of_Iic _ _ fun a ↦ ?_
      rw [Measure.fst_apply measurableSet_Iic, Measure.fst_apply measurableSet_Iic,
        ← Set.prod_univ, Measure.restrict_apply (measurableSet_Iic.prod MeasurableSet.univ),
        Measure.restrict_apply (measurableSet_Iic.prod MeasurableSet.univ),
        Set.prod_inter_prod, Set.inter_univ, Set.univ_inter]
      exact h a b
    have eval_s := congrArg (fun m : Measure ℝ ↦ m s) hm
    simpa only [Measure.fst_apply hs, ← Set.prod_univ,
      Measure.restrict_apply (hs.prod MeasurableSet.univ), Set.prod_inter_prod,
      Set.inter_univ, Set.univ_inter] using eval_s
  have hrect : ∀ (s t : Set ℝ), MeasurableSet s → MeasurableSet t →
      π₁ (s ×ˢ t) = π₂ (s ×ˢ t) := by
    intro s t hs ht
    have hn : (π₁.restrict (s ×ˢ Set.univ)).snd = (π₂.restrict (s ×ˢ Set.univ)).snd := by
      refine Measure.ext_of_Iic _ _ fun b ↦ ?_
      rw [Measure.snd_apply measurableSet_Iic, Measure.snd_apply measurableSet_Iic,
        ← Set.univ_prod, Measure.restrict_apply (MeasurableSet.univ.prod measurableSet_Iic),
        Measure.restrict_apply (MeasurableSet.univ.prod measurableSet_Iic),
        Set.prod_inter_prod, Set.univ_inter, Set.inter_univ]
      exact h1 s hs b
    have eval_t := congrArg (fun m : Measure ℝ ↦ m t) hn
    simpa only [Measure.snd_apply ht, ← Set.univ_prod,
      Measure.restrict_apply (MeasurableSet.univ.prod ht), Set.prod_inter_prod,
      Set.univ_inter, Set.inter_univ] using eval_t
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    exact hrect s t hs ht
  · rw [← Set.univ_prod_univ]
    exact hrect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ

/-- **Uniqueness of 2D monotone-support couplings**: any coupling `π` of probability measures `μ`
and `ν` on `ℝ` with `IsMonotoneSupport2D π.support` equals `μ.quantileCoupling ν`. -/
theorem eq_quantileCoupling_of_isMonotoneSupport2D {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν)
    (hmono : IsMonotoneSupport2D π.support) :
    π = μ.quantileCoupling ν := by
  have _ : IsProbabilityMeasure ν := hπ.isProbabilityMeasure_right
  have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hqc := μ.isCoupling_quantileCoupling ν
  have _ : IsProbabilityMeasure (μ.quantileCoupling ν) := hqc.isProbabilityMeasure
  have hbox : ∀ {ρ : Measure (ℝ × ℝ)}, TauCeti.IsCoupling ρ μ ν →
      IsMonotoneSupport2D ρ.support → ∀ a b : ℝ,
        ρ (Set.Iic a ×ˢ Set.Iic b) = min (μ (Set.Iic a)) (ν (Set.Iic b)) := by
    intro ρ hρ hρ_mono a b
    have _ : IsProbabilityMeasure ρ := hρ.isProbabilityMeasure
    refine le_antisymm (le_min ?_ ?_) ?_
    · rw [← hρ.measure_prod_univ measurableSet_Iic]
      exact measure_mono (Set.prod_mono Subset.rfl (Set.subset_univ _))
    · rw [← hρ.measure_univ_prod measurableSet_Iic]
      exact measure_mono (Set.prod_mono (Set.subset_univ _) Subset.rfl)
    · rcases eq_zero_or_pos (ρ (Set.Iic a ×ˢ Set.Ioi b)) with h0 | hpos
      · have hunion : Set.Iic a ×ˢ (Set.univ : Set ℝ) ⊆
            (Set.Iic a ×ˢ Set.Iic b) ∪ (Set.Iic a ×ˢ Set.Ioi b) := by
          rintro ⟨x, y⟩ ⟨hx, _⟩
          rcases le_or_gt y b with hy | hy
          · exact Or.inl ⟨hx, hy⟩
          · exact Or.inr ⟨hx, hy⟩
        calc min (μ (Set.Iic a)) (ν (Set.Iic b))
            ≤ μ (Set.Iic a) := min_le_left _ _
          _ = ρ (Set.Iic a ×ˢ Set.univ) := (hρ.measure_prod_univ measurableSet_Iic).symm
          _ ≤ ρ (Set.Iic a ×ˢ Set.Iic b) + ρ (Set.Iic a ×ˢ Set.Ioi b) :=
              (measure_mono hunion).trans (measure_union_le _ _)
          _ = ρ (Set.Iic a ×ˢ Set.Iic b) := by rw [h0, add_zero]
      · obtain ⟨p, ⟨hpa, hbp⟩, hp_supp⟩ := Measure.nonempty_inter_support_of_pos hpos
        have h0' : ρ (Set.Ioi a ×ˢ Set.Iic b) = 0 := by
          by_contra hne
          obtain ⟨q, ⟨haq, hqb⟩, hq_supp⟩ :=
            Measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.mpr hne)
          have hpq : p.1 < q.1 := hpa.trans_lt haq
          have hle := (isMonotoneSupport2D_iff.mp hρ_mono) p hp_supp q hq_supp hpq
          exact (hqb.trans_lt hbp).not_ge hle
        have hunion : (Set.univ : Set ℝ) ×ˢ Set.Iic b ⊆
            (Set.Iic a ×ˢ Set.Iic b) ∪ (Set.Ioi a ×ˢ Set.Iic b) := by
          rintro ⟨x, y⟩ ⟨_, hy⟩
          rcases le_or_gt x a with hx | hx
          · exact Or.inl ⟨hx, hy⟩
          · exact Or.inr ⟨hx, hy⟩
        calc min (μ (Set.Iic a)) (ν (Set.Iic b))
            ≤ ν (Set.Iic b) := min_le_right _ _
          _ = ρ (Set.univ ×ˢ Set.Iic b) := (hρ.measure_univ_prod measurableSet_Iic).symm
          _ ≤ ρ (Set.Iic a ×ˢ Set.Iic b) + ρ (Set.Ioi a ×ˢ Set.Iic b) :=
              (measure_mono hunion).trans (measure_union_le _ _)
          _ = ρ (Set.Iic a ×ˢ Set.Iic b) := by rw [h0', add_zero]
  refine ext_prod_of_Iic fun a b ↦ ?_
  rw [hbox hπ hmono a b, hbox hqc (isMonotoneSupport2D_quantileCoupling μ ν) a b]

private lemma integral_mul_lt_of_not_isMonotoneSupport2D {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {π : Measure (ℝ × ℝ)}
    (hπ : TauCeti.IsCoupling π (spectralMeasure α) μ)
    (hnot : ¬ IsMonotoneSupport2D π.support) :
    ∫ z : ℝ × ℝ, z.1 * z.2 ∂π < ProbabilityTheory.spectralRiskMeasure α μ := by
  rw [isMonotoneSupport2D_iff] at hnot
  push Not at hnot
  obtain ⟨p, hp, q, hq, hpq, hqp⟩ := hnot
  let x₁ : ℝ := (2 * p.1 + q.1) / 3
  let x₂ : ℝ := (p.1 + 2 * q.1) / 3
  let y₂ : ℝ := (2 * q.2 + p.2) / 3
  let y₁ : ℝ := (q.2 + 2 * p.2) / 3
  have hx12 : x₁ < x₂ := by dsimp [x₁, x₂]; linarith
  have hy21 : y₂ < y₁ := by dsimp [y₁, y₂]; linarith
  let U : Set (ℝ × ℝ) := Set.Iio x₁ ×ˢ Set.Ioi y₁
  let V : Set (ℝ × ℝ) := Set.Ioi x₂ ×ˢ Set.Iio y₂
  have hU_meas : MeasurableSet U := measurableSet_Iio.prod measurableSet_Ioi
  have hV_meas : MeasurableSet V := measurableSet_Ioi.prod measurableSet_Iio
  have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hpU : p ∈ U := by
    change p.1 < x₁ ∧ y₁ < p.2
    exact ⟨by dsimp [x₁]; linarith, by dsimp [y₁]; linarith⟩
  have hqV : q ∈ V := by
    change x₂ < q.1 ∧ q.2 < y₂
    exact ⟨by dsimp [x₂]; linarith, by dsimp [y₂]; linarith⟩
  have hπU_pos : 0 < π U :=
    (Measure.mem_support_iff_forall p).mp hp U ((isOpen_Iio.prod isOpen_Ioi).mem_nhds hpU)
  have hπV_pos : 0 < π V :=
    (Measure.mem_support_iff_forall q).mp hq V ((isOpen_Ioi.prod isOpen_Iio).mem_nhds hqV)
  let δ : ℝ≥0∞ := min (π U) (π V)
  have hδ_pos : 0 < δ := lt_min hπU_pos hπV_pos
  have hδ_top : δ ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top π U) (min_le_left _ _)
  let ν₁ : Measure (ℝ × ℝ) := (π U)⁻¹ • π.restrict U
  let ν₂ : Measure (ℝ × ℝ) := (π V)⁻¹ • π.restrict V
  have _ : IsProbabilityMeasure ν₁ := ⟨by
    simp [ν₁, ENNReal.inv_mul_cancel hπU_pos.ne' (measure_ne_top π U)]⟩
  have _ : IsProbabilityMeasure ν₂ := ⟨by
    simp [ν₂, ENNReal.inv_mul_cancel hπV_pos.ne' (measure_ne_top π V)]⟩
  let κ : Measure (ℝ × ℝ) := δ • ν₁ + δ • ν₂
  have hκ_le : κ ≤ π := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    have hdisj : Disjoint (s ∩ U) (s ∩ V) :=
      Set.disjoint_left.mpr fun z hzU hzV ↦ by
        have h1 : z.1 < x₁ := hzU.2.1
        have h2 : x₂ < z.1 := hzV.2.1
        linarith
    have hle1 : (δ • ν₁) s ≤ π (s ∩ U) := by
      simp only [ν₁, smul_apply, Measure.restrict_apply hs, smul_eq_mul, ← mul_assoc]
      calc (δ * (π U)⁻¹) * π (s ∩ U)
          ≤ (π U * (π U)⁻¹) * π (s ∩ U) := by gcongr; exact min_le_left _ _
        _ = π (s ∩ U) := by
            rw [ENNReal.mul_inv_cancel hπU_pos.ne' (measure_ne_top π U), one_mul]
    have hle2 : (δ • ν₂) s ≤ π (s ∩ V) := by
      simp only [ν₂, smul_apply, Measure.restrict_apply hs, smul_eq_mul, ← mul_assoc]
      calc (δ * (π V)⁻¹) * π (s ∩ V)
          ≤ (π V * (π V)⁻¹) * π (s ∩ V) := by gcongr; exact min_le_right _ _
        _ = π (s ∩ V) := by
            rw [ENNReal.mul_inv_cancel hπV_pos.ne' (measure_ne_top π V), one_mul]
    calc κ s = (δ • ν₁) s + (δ • ν₂) s := rfl
      _ ≤ π (s ∩ U) + π (s ∩ V) := add_le_add hle1 hle2
      _ = π ((s ∩ U) ∪ (s ∩ V)) := (measure_union hdisj (hs.inter hV_meas)).symm
      _ ≤ π s := measure_mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  have _ : IsFiniteMeasure κ := isFiniteMeasure_of_le π hκ_le
  let P : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := ν₁.prod ν₂
  let f_hi : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun w ↦ (w.2.1, w.1.2)
  let f_lo : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun w ↦ (w.1.1, w.2.2)
  have hf_hi : Measurable f_hi := measurable_snd.fst.prodMk measurable_fst.snd
  have hf_lo : Measurable f_lo := measurable_fst.fst.prodMk measurable_snd.snd
  let κ' : Measure (ℝ × ℝ) := δ • P.map f_hi + δ • P.map f_lo
  have hκ'_coup : TauCeti.IsCoupling κ' κ.fst κ.snd := by
    have hP1 : P.fst = ν₁ := Measure.fst_prod
    have hP2 : P.snd = ν₂ := Measure.snd_prod
    have hhi_fst : (P.map f_hi).fst = ν₂.fst := by
      rw [Measure.fst, Measure.map_map measurable_fst hf_hi, ← hP2, Measure.snd,
        Measure.fst, Measure.map_map measurable_fst measurable_snd]; rfl
    have hlo_fst : (P.map f_lo).fst = ν₁.fst := by
      rw [Measure.fst, Measure.map_map measurable_fst hf_lo, ← hP1, Measure.fst,
        Measure.fst, Measure.map_map measurable_fst measurable_fst]; rfl
    have hhi_snd : (P.map f_hi).snd = ν₁.snd := by
      rw [Measure.snd, Measure.map_map measurable_snd hf_hi, ← hP1, Measure.fst,
        Measure.snd, Measure.map_map measurable_snd measurable_fst]; rfl
    have hlo_snd : (P.map f_lo).snd = ν₂.snd := by
      rw [Measure.snd, Measure.map_map measurable_snd hf_lo, ← hP2, Measure.snd,
        Measure.snd, Measure.map_map measurable_snd measurable_snd]; rfl
    constructor
    · simp only [κ', κ, Measure.fst, Measure.map_add _ _ measurable_fst,
        Measure.map_smul _ measurable_fst.aemeasurable]
      change δ • (P.map f_hi).fst + δ • (P.map f_lo).fst = δ • ν₁.fst + δ • ν₂.fst
      rw [hhi_fst, hlo_fst, add_comm]
    · simp only [κ', κ, Measure.snd, Measure.map_add _ _ measurable_snd,
        Measure.map_smul _ measurable_snd.aemeasurable]
      change δ • (P.map f_hi).snd + δ • (P.map f_lo).snd = δ • ν₁.snd + δ • ν₂.snd
      rw [hhi_snd, hlo_snd]
  let π' : Measure (ℝ × ℝ) := π - κ + κ'
  have hπ' : TauCeti.IsCoupling π' (spectralMeasure α) μ := hπ.sub_add hκ_le hκ'_coup
  let mul2 : ℝ × ℝ → ℝ := fun z ↦ z.1 * z.2
  have hmul2_meas : Measurable mul2 := measurable_fst.mul measurable_snd
  have hint_π : Integrable mul2 π := integrable_mul_of_isCoupling hα hπ hμ
  have hint_π' : Integrable mul2 π' := integrable_mul_of_isCoupling hα hπ' hμ
  have hint_sub : Integrable mul2 (π - κ) := hint_π.mono_measure Measure.sub_le
  have hint_κ : Integrable mul2 κ := hint_π.mono_measure hκ_le
  have hint_κ' : Integrable mul2 κ' := hint_π'.mono_measure (Measure.le_add_left le_rfl)
  have hπ_decomp : ∫ z, mul2 z ∂π = ∫ z, mul2 z ∂(π - κ) + ∫ z, mul2 z ∂κ := by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le hκ_le]
    exact integral_add_measure hint_sub hint_κ
  have hπ'_decomp : ∫ z, mul2 z ∂π' = ∫ z, mul2 z ∂(π - κ) + ∫ z, mul2 z ∂κ' :=
    integral_add_measure hint_sub hint_κ'
  have hint_ν₁ : Integrable mul2 ν₁ :=
    (integrable_smul_measure hδ_pos.ne' hδ_top).mp (integrable_add_measure.mp hint_κ).1
  have hint_ν₂ : Integrable mul2 ν₂ :=
    (integrable_smul_measure hδ_pos.ne' hδ_top).mp (integrable_add_measure.mp hint_κ).2
  have hint_hi : Integrable mul2 (P.map f_hi) :=
    (integrable_smul_measure hδ_pos.ne' hδ_top).mp (integrable_add_measure.mp hint_κ').1
  have hint_lo : Integrable mul2 (P.map f_lo) :=
    (integrable_smul_measure hδ_pos.ne' hδ_top).mp (integrable_add_measure.mp hint_κ').2
  have hP_fst : MeasurePreserving Prod.fst P ν₁ := ⟨measurable_fst, Measure.fst_prod⟩
  have hP_snd : MeasurePreserving Prod.snd P ν₂ := ⟨measurable_snd, Measure.snd_prod⟩
  have hint_P1 : Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ w.1.1 * w.1.2) P :=
    hP_fst.integrable_comp_of_integrable hint_ν₁
  have hint_P2 : Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ w.2.1 * w.2.2) P :=
    hP_snd.integrable_comp_of_integrable hint_ν₂
  have hint_Phi : Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ w.2.1 * w.1.2) P :=
    (integrable_map_measure hmul2_meas.aestronglyMeasurable hf_hi.aemeasurable).mp hint_hi
  have hint_Plo : Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ w.1.1 * w.2.2) P :=
    (integrable_map_measure hmul2_meas.aestronglyMeasurable hf_lo.aemeasurable).mp hint_lo
  have hκ_val : ∫ z, mul2 z ∂κ =
      δ.toReal * ∫ w, (w.1.1 * w.1.2 + w.2.1 * w.2.2) ∂P := by
    change ∫ z, mul2 z ∂(δ • ν₁ + δ • ν₂) = _
    rw [integral_add_measure (integrable_add_measure.mp hint_κ).1
        (integrable_add_measure.mp hint_κ).2,
      integral_smul_measure mul2 δ, integral_smul_measure mul2 δ,
      smul_eq_mul, smul_eq_mul, ← mul_add,
      ← hP_fst.map_eq, ← hP_snd.map_eq,
      integral_map measurable_fst.aemeasurable hmul2_meas.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable hmul2_meas.aestronglyMeasurable,
      ← integral_add hint_P1 hint_P2]
  have hκ'_val : ∫ z, mul2 z ∂κ' =
      δ.toReal * ∫ w, (w.2.1 * w.1.2 + w.1.1 * w.2.2) ∂P := by
    change ∫ z, mul2 z ∂(δ • P.map f_hi + δ • P.map f_lo) = _
    rw [integral_add_measure (integrable_add_measure.mp hint_κ').1
        (integrable_add_measure.mp hint_κ').2,
      integral_smul_measure mul2 δ, integral_smul_measure mul2 δ,
      smul_eq_mul, smul_eq_mul, ← mul_add,
      integral_map hf_hi.aemeasurable hmul2_meas.aestronglyMeasurable,
      integral_map hf_lo.aemeasurable hmul2_meas.aestronglyMeasurable,
      ← integral_add hint_Phi hint_Plo]
  have hae_U : ∀ᵐ w ∂P, w.1 ∈ U := by
    refine hP_fst.quasiMeasurePreserving.ae ?_
    rw [ae_iff]
    change ν₁ Uᶜ = 0
    simp [ν₁, Measure.restrict_apply hU_meas.compl]
  have hae_V : ∀ᵐ w ∂P, w.2 ∈ V := by
    refine hP_snd.quasiMeasurePreserving.ae ?_
    rw [ae_iff]
    change ν₂ Vᶜ = 0
    simp [ν₂, Measure.restrict_apply hV_meas.compl]
  have hdiff_pos : 0 < ∫ z, mul2 z ∂κ' - ∫ z, mul2 z ∂κ := by
    have hsub : (∫ w, (w.2.1 * w.1.2 + w.1.1 * w.2.2) ∂P) -
        ∫ w, (w.1.1 * w.1.2 + w.2.1 * w.2.2) ∂P =
        ∫ w, ((w.2.1 * w.1.2 + w.1.1 * w.2.2) - (w.1.1 * w.1.2 + w.2.1 * w.2.2)) ∂P :=
      (integral_sub (hint_Phi.add hint_Plo) (hint_P1.add hint_P2)).symm
    rw [hκ'_val, hκ_val, ← mul_sub, hsub]
    have hgap : (x₂ - x₁) * (y₁ - y₂) ≤
        ∫ w, ((w.2.1 * w.1.2 + w.1.1 * w.2.2) - (w.1.1 * w.1.2 + w.2.1 * w.2.2)) ∂P := by
      have hconst : (x₂ - x₁) * (y₁ - y₂) = ∫ _w, (x₂ - x₁) * (y₁ - y₂) ∂P := by simp
      rw [hconst]
      refine integral_mono_ae (integrable_const _)
        ((hint_Phi.add hint_Plo).sub (hint_P1.add hint_P2)) ?_
      filter_upwards [hae_U, hae_V] with w hwU hwV
      have hwU1 : w.1.1 < x₁ := hwU.1
      have hwU2 : y₁ < w.1.2 := hwU.2
      have hwV1 : x₂ < w.2.1 := hwV.1
      have hwV2 : w.2.2 < y₂ := hwV.2
      have hfactor : (w.2.1 * w.1.2 + w.1.1 * w.2.2) - (w.1.1 * w.1.2 + w.2.1 * w.2.2) =
          (w.2.1 - w.1.1) * (w.1.2 - w.2.2) := by ring
      change (x₂ - x₁) * (y₁ - y₂) ≤
        (w.2.1 * w.1.2 + w.1.1 * w.2.2) - (w.1.1 * w.1.2 + w.2.1 * w.2.2)
      rw [hfactor]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    exact mul_pos (ENNReal.toReal_pos hδ_pos.ne' hδ_top)
      (lt_of_lt_of_le (mul_pos (sub_pos.mpr hx12) (sub_pos.mpr hy21)) hgap)
  have hlt : ∫ z, mul2 z ∂π < ∫ z, mul2 z ∂π' := by linarith [hπ_decomp, hπ'_decomp, hdiff_pos]
  exact hlt.trans_le (integral_mul_le_spectralRiskMeasure hα hμ hπ')

/-- **2D monotone-support optimality characterization**: for any bounded spectral function `α`, any
probability measure `μ` with `Integrable id μ`, and any coupling `π` of `spectralMeasure α` and `μ`,
`∫ z, z.1 * z.2 ∂π = ProbabilityTheory.spectralRiskMeasure α μ` if and only if `π.support` is
monotone nondecreasing in 2D. -/
theorem integral_mul_eq_spectralRiskMeasure_iff_isMonotoneSupport2D {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {π : Measure (ℝ × ℝ)}
    (hπ : TauCeti.IsCoupling π (spectralMeasure α) μ) :
    ∫ z : ℝ × ℝ, z.1 * z.2 ∂π = ProbabilityTheory.spectralRiskMeasure α μ ↔
      IsMonotoneSupport2D π.support := by
  constructor
  · intro heq
    by_contra hnot
    exact (integral_mul_lt_of_not_isMonotoneSupport2D hα hμ hπ hnot).ne heq
  · intro hmono
    rw [eq_quantileCoupling_of_isMonotoneSupport2D hπ hmono]
    exact integral_mul_quantileCoupling_eq_spectralRiskMeasure hα μ

/-- **Uniqueness of the optimal 2D spectral coupling**: a coupling `π` of `spectralMeasure α` and
`μ` (with `Integrable id μ`) attains `ProbabilityTheory.spectralRiskMeasure α μ` if and only if
`π = (spectralMeasure α).quantileCoupling μ`. -/
theorem integral_mul_eq_spectralRiskMeasure_iff_eq_quantileCoupling {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {π : Measure (ℝ × ℝ)}
    (hπ : TauCeti.IsCoupling π (spectralMeasure α) μ) :
    ∫ z : ℝ × ℝ, z.1 * z.2 ∂π = ProbabilityTheory.spectralRiskMeasure α μ ↔
      π = (spectralMeasure α).quantileCoupling μ := by
  rw [integral_mul_eq_spectralRiskMeasure_iff_isMonotoneSupport2D hα hμ hπ]
  exact ⟨eq_quantileCoupling_of_isMonotoneSupport2D hπ,
    fun h ↦ h ▸ isMonotoneSupport2D_quantileCoupling _ _⟩

/-! ### 2. Concavity of spectral risk under measure mixtures (Corollary 13 & Proposition 15) -/

/-- **Concavity of `μ ↦ spectralRiskMeasure α μ` with respect to mixtures**: for any bounded
spectral function `α`, integrable probability measures `μ₀` and `μ₁` on `ℝ`, and `t ∈ [0, 1]`,
`spectralRiskMeasure α` is superadditive along convex combinations `(1 - t) μ₀ + t μ₁`. -/
theorem spectralRiskMeasure_convex_comb_le {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    {μ₀ μ₁ : Measure ℝ} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hμ₀ : Integrable id μ₀) (hμ₁ : Integrable id μ₁) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * ProbabilityTheory.spectralRiskMeasure α μ₀ +
      t * ProbabilityTheory.spectralRiskMeasure α μ₁ ≤
      ProbabilityTheory.spectralRiskMeasure α
        (ENNReal.ofReal (1 - t) • μ₀ + ENNReal.ofReal t • μ₁) := by
  let w₀ : ℝ≥0∞ := ENNReal.ofReal (1 - t)
  let w₁ : ℝ≥0∞ := ENNReal.ofReal t
  have hw_sum : w₀ + w₁ = 1 := by
    dsimp [w₀, w₁]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]
  let μ_t : Measure ℝ := w₀ • μ₀ + w₁ • μ₁
  let π₀ : Measure (ℝ × ℝ) := (spectralMeasure α).quantileCoupling μ₀
  let π₁ : Measure (ℝ × ℝ) := (spectralMeasure α).quantileCoupling μ₁
  let π_t : Measure (ℝ × ℝ) := w₀ • π₀ + w₁ • π₁
  have hπ₀ : TauCeti.IsCoupling π₀ (spectralMeasure α) μ₀ :=
    (spectralMeasure α).isCoupling_quantileCoupling μ₀
  have hπ₁ : TauCeti.IsCoupling π₁ (spectralMeasure α) μ₁ :=
    (spectralMeasure α).isCoupling_quantileCoupling μ₁
  have hπ_t : TauCeti.IsCoupling π_t (spectralMeasure α) μ_t := by
    have h := (hπ₀.smul w₀).add (hπ₁.smul w₁)
    rwa [← add_smul, hw_sum, one_smul] at h
  have _ : IsProbabilityMeasure μ_t := hπ_t.isProbabilityMeasure_right
  have hμ_t : Integrable id μ_t :=
    (hμ₀.smul_measure ENNReal.ofReal_ne_top).add_measure (hμ₁.smul_measure ENNReal.ofReal_ne_top)
  have hint₀ : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) π₀ :=
    integrable_mul_of_isCoupling hα hπ₀ hμ₀
  have hint₁ : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) π₁ :=
    integrable_mul_of_isCoupling hα hπ₁ hμ₁
  have hval : ∫ z : ℝ × ℝ, z.1 * z.2 ∂π_t =
      (1 - t) * ProbabilityTheory.spectralRiskMeasure α μ₀ +
        t * ProbabilityTheory.spectralRiskMeasure α μ₁ := by
    rw [integral_add_measure (hint₀.smul_measure ENNReal.ofReal_ne_top)
        (hint₁.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), ENNReal.toReal_ofReal ht.1,
      integral_mul_quantileCoupling_eq_spectralRiskMeasure hα μ₀,
      integral_mul_quantileCoupling_eq_spectralRiskMeasure hα μ₁]
  exact hval ▸ integral_mul_le_spectralRiskMeasure hα hμ_t hπ_t

/-- **Concavity of `γ ↦ spectralRiskMeasure α (γ.map b)`**: for any bounded spectral function `α`,
measurable `b : (∀ j : Fin d, X j) → ℝ`, probability measures `γ₀, γ₁` with `Integrable b γ₀` and
`Integrable b γ₁`, and `t ∈ [0, 1]`, the map `γ ↦ spectralRiskMeasure α (γ.map b)` is concave along
the segment `(1 - t) γ₀ + t γ₁`. -/
theorem spectralRiskMeasure_map_convex_comb_le {d : ℕ} {X : Fin d → Type*}
    [∀ j, MeasurableSpace (X j)] {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    {b : (∀ j, X j) → ℝ} (hb : Measurable b) {γ₀ γ₁ : Measure (∀ j, X j)}
    [IsProbabilityMeasure γ₀] [IsProbabilityMeasure γ₁]
    (hb₀ : Integrable b γ₀) (hb₁ : Integrable b γ₁) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * ProbabilityTheory.spectralRiskMeasure α (γ₀.map b) +
      t * ProbabilityTheory.spectralRiskMeasure α (γ₁.map b) ≤
      ProbabilityTheory.spectralRiskMeasure α
        ((ENNReal.ofReal (1 - t) • γ₀ + ENNReal.ofReal t • γ₁).map b) := by
  have _ : IsProbabilityMeasure (γ₀.map b) :=
    ⟨by rw [Measure.map_apply hb MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
  have _ : IsProbabilityMeasure (γ₁.map b) :=
    ⟨by rw [Measure.map_apply hb MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
  have hid₀ : Integrable id (γ₀.map b) :=
    (integrable_map_measure aestronglyMeasurable_id hb.aemeasurable).mpr hb₀
  have hid₁ : Integrable id (γ₁.map b) :=
    (integrable_map_measure aestronglyMeasurable_id hb.aemeasurable).mpr hb₁
  have hmap : (ENNReal.ofReal (1 - t) • γ₀ + ENNReal.ofReal t • γ₁).map b =
      ENNReal.ofReal (1 - t) • γ₀.map b + ENNReal.ofReal t • γ₁.map b := by
    rw [Measure.map_add _ _ hb, Measure.map_smul _ hb.aemeasurable,
      Measure.map_smul _ hb.aemeasurable]
  rw [hmap]
  exact spectralRiskMeasure_convex_comb_le hα hid₀ hid₁ ht

/-- Specialization of `spectralRiskMeasure_map_convex_comb_le` to upper-semicontinuous functions on
second-countable Borel spaces. -/
theorem spectralRiskMeasure_map_convex_comb_le_of_upperSemicontinuous {d : ℕ} {X : Fin d → Type*}
    [∀ j, TopologicalSpace (X j)] [∀ j, SecondCountableTopology (X j)]
    [∀ j, MeasurableSpace (X j)] [∀ j, BorelSpace (X j)]
    {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    {b : (∀ j, X j) → ℝ} (hb : UpperSemicontinuous b) {γ₀ γ₁ : Measure (∀ j, X j)}
    [IsProbabilityMeasure γ₀] [IsProbabilityMeasure γ₁]
    (hb₀ : Integrable b γ₀) (hb₁ : Integrable b γ₁) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * ProbabilityTheory.spectralRiskMeasure α (γ₀.map b) +
      t * ProbabilityTheory.spectralRiskMeasure α (γ₁.map b) ≤
      ProbabilityTheory.spectralRiskMeasure α
        ((ENNReal.ofReal (1 - t) • γ₀ + ENNReal.ofReal t • γ₁).map b) :=
  spectralRiskMeasure_map_convex_comb_le hα hb.measurable hb₀ hb₁ ht

/-! ### 3. Equivalence with `(d + 1)`-marginal optimal transport (Lemmas 16–17 & Theorem 18) -/

section
universe u

open scoped FinCases

namespace FinCases

/-- Topological space structure on `Fin.cases X₀ X i` induced by topological spaces on `X₀` and
each `X j`. -/
scoped instance (priority := low) instTopologicalSpaceFinCases {d : ℕ} {X₀ : Type u}
    {X : Fin d → Type u} [t₀ : TopologicalSpace X₀] [tX : ∀ j, TopologicalSpace (X j)]
    (i : Fin (d + 1)) :
    TopologicalSpace (Fin.cases (motive := fun _ ↦ Type u) X₀ X i) :=
  Fin.cases (motive := fun i ↦ TopologicalSpace (Fin.cases (motive := fun _ ↦ Type u) X₀ X i))
    t₀ tX i

/-- Borel space structure on `Fin.cases X₀ X i`. -/
scoped instance (priority := low) instBorelSpaceFinCases {d : ℕ} {X₀ : Type u}
    {X : Fin d → Type u} [TopologicalSpace X₀] [MeasurableSpace X₀] [b₀ : BorelSpace X₀]
    [∀ j, TopologicalSpace (X j)] [∀ j, MeasurableSpace (X j)] [bX : ∀ j, BorelSpace (X j)]
    (i : Fin (d + 1)) :
    BorelSpace (Fin.cases (motive := fun _ ↦ Type u) X₀ X i) :=
  Fin.cases (motive := fun i ↦ BorelSpace (Fin.cases (motive := fun _ ↦ Type u) X₀ X i))
    b₀ bX i

/-- Polish space structure on `Fin.cases X₀ X i`. -/
scoped instance (priority := low) instPolishSpaceFinCases {d : ℕ} {X₀ : Type u}
    {X : Fin d → Type u} [TopologicalSpace X₀] [p₀ : PolishSpace X₀]
    [∀ j, TopologicalSpace (X j)] [pX : ∀ j, PolishSpace (X j)] (i : Fin (d + 1)) :
    PolishSpace (Fin.cases (motive := fun _ ↦ Type u) X₀ X i) :=
  Fin.cases (motive := fun i ↦ PolishSpace (Fin.cases (motive := fun _ ↦ Type u) X₀ X i))
    p₀ pX i

end FinCases

end

open scoped FinCases

/-- First coordinate projection on the augmented `(d + 1)`-fold product space. -/
@[expose] def headCoord {d : ℕ} {X : Fin d → Type}
    (x : ∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i) : ℝ :=
  x 0

/-- Tail projection onto the `d` underlying coordinate spaces. -/
@[expose] def tailCoords {d : ℕ} {X : Fin d → Type}
    (x : ∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i) : ∀ j : Fin d, X j :=
  fun j ↦ x j.succ

lemma headCoord_eq_eval {d : ℕ} {X : Fin d → Type} :
    (headCoord (X := X)) = Function.eval (0 : Fin (d + 1)) := by
  ext x; rfl

lemma tailCoords_apply {d : ℕ} {X : Fin d → Type}
    (x : ∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i) (j : Fin d) :
    tailCoords x j = x j.succ :=
  rfl

lemma tailCoords_eq_eval {d : ℕ} {X : Fin d → Type} (j : Fin d) :
    (fun x ↦ tailCoords (X := X) x j) = Function.eval j.succ := by
  ext x; rfl

lemma headCoord_finCons {d : ℕ} {X : Fin d → Type} (c : ℝ) (z : ∀ j : Fin d, X j) :
    headCoord (Fin.cons (α := Fin.cases (motive := fun _ ↦ Type) ℝ X) c z) = c :=
  rfl

lemma tailCoords_finCons {d : ℕ} {X : Fin d → Type} (c : ℝ) (z : ∀ j : Fin d, X j) :
    tailCoords (Fin.cons (α := Fin.cases (motive := fun _ ↦ Type) ℝ X) c z) = z :=
  rfl

lemma continuous_headCoord {d : ℕ} {X : Fin d → Type} [∀ j, TopologicalSpace (X j)] :
    Continuous (headCoord (X := X)) :=
  continuous_apply (0 : Fin (d + 1))

lemma continuous_tailCoords {d : ℕ} {X : Fin d → Type} [∀ j, TopologicalSpace (X j)] :
    Continuous (tailCoords (X := X)) :=
  continuous_pi fun j ↦ continuous_apply (j.succ : Fin (d + 1))

lemma measurable_headCoord {d : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)] :
    Measurable (headCoord (X := X)) :=
  measurable_pi_apply (0 : Fin (d + 1))

lemma measurable_tailCoords {d : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)] :
    Measurable (tailCoords (X := X)) :=
  measurable_tailProj

private lemma measurable_pairMap {d : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)]
    {b : (∀ j, X j) → ℝ} (hb : Measurable b) :
    Measurable (fun x : ∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i ↦
      (headCoord x, b (tailCoords x))) :=
  measurable_headCoord.prodMk (hb.comp measurable_tailCoords)

private lemma pairPushforward_eq_map {d : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)]
    (b : (∀ j, X j) → ℝ)
    (π : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i)) :
    pairPushforward b π = π.map (fun x ↦ (headCoord x, b (tailCoords x))) :=
  pairPushforward_def b π

lemma tailMarginal_eq_map {d : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)]
    (π : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i)) :
    (tailMarginal π : Measure (∀ j : Fin d, X j)) = π.map tailCoords :=
  tailMarginal_def π

lemma effectiveSurplus_eq_mul {d : ℕ} {X : Fin d → Type} (b : (∀ j, X j) → ℝ) :
    effectiveSurplus b = fun x ↦ headCoord x * b (tailCoords x) :=
  effectiveSurplus_def b

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → β} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩

/-- For any augmented `(d + 1)`-marginal coupling `π` of `augMarginals α μ` and measurable `b`,
`pairPushforward b π` is a 2-marginal coupling of `spectralMeasure α` and `(tailMarginal π).map b`.
-/
theorem isCoupling_pairPushforward {d : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)]
    {α : ℝ → ℝ} {b : (∀ j, X j) → ℝ} (hb : Measurable b) {μ : ∀ j, Measure (X j)}
    {π : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i)}
    (hπ : TauCeti.Measure.IsMultiCoupling π (augMarginals α μ)) :
    TauCeti.IsCoupling (pairPushforward b π) (spectralMeasure α) ((tailMarginal π).map b) := by
  have hΦ := measurable_pairMap (X := X) hb
  refine ⟨?_, ?_⟩
  · rw [pairPushforward_eq_map, Measure.fst, Measure.map_map measurable_fst hΦ]
    exact (hπ.marginal_eq 0).trans (augMarginals_zero α μ)
  · have h1 : (pairPushforward b π).snd = (π.map tailCoords).map b := by
      rw [pairPushforward_eq_map, Measure.snd, Measure.map_map measurable_snd hΦ,
        Measure.map_map hb measurable_tailCoords]
      rfl
    exact h1.trans (congrArg (fun ν : Measure (∀ j, X j) ↦ ν.map b) (tailMarginal_eq_map π).symm)

/-- **Integrability of `effectiveSurplus b`**: if `π` is an augmented `(d + 1)`-marginal coupling
of `augMarginals α μ` (`IsBoundedSpectralFunction α`), `b` is measurable, and `b` is integrable
against `tailMarginal π`, then `effectiveSurplus b` is `π`-integrable. -/
theorem integrable_effectiveSurplus {d : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)]
    {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α) {b : (∀ j, X j) → ℝ} (hb : Measurable b)
    {μ : ∀ j, Measure (X j)}
    {π : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i)}
    (hπ : TauCeti.Measure.IsMultiCoupling π (augMarginals α μ))
    (hb_int : Integrable b (tailMarginal π)) :
    Integrable (effectiveSurplus b) π := by
  have hcoup := isCoupling_pairPushforward hb hπ
  have hid_int : Integrable id ((tailMarginal π : Measure (∀ j, X j)).map b) :=
    (integrable_map_measure aestronglyMeasurable_id hb.aemeasurable).mpr hb_int
  have hmul_int := integrable_mul_of_isCoupling hα hcoup hid_int
  rw [pairPushforward_eq_map] at hmul_int
  have hpull := (integrable_map_measure (measurable_fst.mul measurable_snd).aestronglyMeasurable
    (measurable_pairMap hb).aemeasurable).mp hmul_int
  rwa [effectiveSurplus_eq_mul]

/-- For any measurable `b`, the integral of `effectiveSurplus b` against `π` equals the bilinear
integral against `pairPushforward b π`. -/
theorem integral_effectiveSurplus_eq_pairPushforward {d : ℕ} {X : Fin d → Type}
    [∀ j, MeasurableSpace (X j)] {b : (∀ j, X j) → ℝ} (hb : Measurable b)
    (π : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i)) :
    ∫ x, effectiveSurplus b x ∂π = ∫ z : ℝ × ℝ, z.1 * z.2 ∂(pairPushforward b π) := by
  rw [pairPushforward_eq_map,
    integral_map (f := fun z : ℝ × ℝ ↦ z.1 * z.2) (measurable_pairMap hb).aemeasurable
      (measurable_fst.mul measurable_snd).aestronglyMeasurable,
    effectiveSurplus_eq_mul]

/-- **Upper bound for augmented `(d + 1)`-marginal plans**: for any bounded spectral function `α`,
measurable `b`, and coupling `π` of `augMarginals α μ` with `Integrable b (tailMarginal π)`,
`∫ x, effectiveSurplus b x ∂π ≤ ProbabilityTheory.spectralRiskMeasure α ((tailMarginal π).map b)`.
-/
theorem integral_effectiveSurplus_le_spectralRiskMeasure {d : ℕ} {X : Fin d → Type}
    [∀ j, MeasurableSpace (X j)] {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    {b : (∀ j, X j) → ℝ} (hb : Measurable b) {μ : ∀ j, Measure (X j)}
    {π : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i)}
    (hπ : TauCeti.Measure.IsMultiCoupling π (augMarginals α μ))
    (hb_int : Integrable b (tailMarginal π)) :
    ∫ x, effectiveSurplus b x ∂π ≤
      ProbabilityTheory.spectralRiskMeasure α ((tailMarginal π).map b) := by
  have hcoup := isCoupling_pairPushforward hb hπ
  have _ : IsProbabilityMeasure ((tailMarginal π : Measure (∀ j, X j)).map b) :=
    hcoup.isProbabilityMeasure_right
  have hid_int : Integrable id ((tailMarginal π : Measure (∀ j, X j)).map b) :=
    (integrable_map_measure aestronglyMeasurable_id hb.aemeasurable).mpr hb_int
  rw [integral_effectiveSurplus_eq_pairPushforward hb π]
  exact integral_mul_le_spectralRiskMeasure hα hid_int hcoup

/-- **2D monotone-support characterization for augmented `(d + 1)`-marginal plans**: for any
bounded spectral function `α`, measurable `b`, and coupling `π` of `augMarginals α μ` with
`Integrable b (tailMarginal π)`, `∫ x, effectiveSurplus b x ∂π` attains
`ProbabilityTheory.spectralRiskMeasure α ((tailMarginal π).map b)` if and only if
`IsMonotoneSupport2D (pairPushforward b π).support`. -/
theorem integral_effectiveSurplus_eq_spectralRiskMeasure_iff {d : ℕ} {X : Fin d → Type}
    [∀ j, MeasurableSpace (X j)] {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    {b : (∀ j, X j) → ℝ} (hb : Measurable b) {μ : ∀ j, Measure (X j)}
    {π : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i)}
    (hπ : TauCeti.Measure.IsMultiCoupling π (augMarginals α μ))
    (hb_int : Integrable b (tailMarginal π)) :
    ∫ x, effectiveSurplus b x ∂π =
      ProbabilityTheory.spectralRiskMeasure α ((tailMarginal π).map b) ↔
      IsMonotoneSupport2D (pairPushforward b π).support := by
  have hcoup := isCoupling_pairPushforward hb hπ
  have _ : IsProbabilityMeasure ((tailMarginal π : Measure (∀ j, X j)).map b) :=
    hcoup.isProbabilityMeasure_right
  have hid_int : Integrable id ((tailMarginal π : Measure (∀ j, X j)).map b) :=
    (integrable_map_measure aestronglyMeasurable_id hb.aemeasurable).mpr hb_int
  rw [integral_effectiveSurplus_eq_pairPushforward hb π]
  exact integral_mul_eq_spectralRiskMeasure_iff_isMonotoneSupport2D hα hid_int hcoup

private lemma measurable_finCons {d : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)] :
    Measurable (fun p : ℝ × ℝ × (∀ j, X j) ↦
      Fin.cons (α := Fin.cases (motive := fun _ ↦ Type) ℝ X) p.1 p.2.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.cases ?_ ?_ i
  · exact measurable_fst
  · intro j
    exact (measurable_pi_apply j).comp measurable_snd.snd

/-- **Gluing lemma (for any probability coupling `γ`)**: on Polish Borel spaces `X j`, given any
spectral function `α : ℝ → ℝ`, measurable `b : (∀ j, X j) → ℝ`, and probability coupling `γ` of `μ`,
there exists a `(d + 1)`-marginal coupling `π` of `augMarginals α μ` with `tailMarginal π = γ`,
`pairPushforward b π = (spectralMeasure α).quantileCoupling (γ.map b)`, and
`IsMonotoneSupport2D (pairPushforward b π).support`. -/
theorem exists_isMultiCoupling_tailMarginal_eq_of_isProbabilityMeasure {d : ℕ} {X : Fin d → Type}
    [∀ j, TopologicalSpace (X j)] [∀ j, PolishSpace (X j)]
    [∀ j, MeasurableSpace (X j)] [∀ j, BorelSpace (X j)]
    (α : ℝ → ℝ) {b : (∀ j, X j) → ℝ} (hb : Measurable b) {μ : ∀ j, Measure (X j)}
    {γ : Measure (∀ j, X j)} [IsProbabilityMeasure γ]
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ) :
    ∃ π : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i),
      TauCeti.Measure.IsMultiCoupling π (augMarginals α μ) ∧
      (tailMarginal π : Measure (∀ j, X j)) = γ ∧
      pairPushforward b π = (spectralMeasure α).quantileCoupling (γ.map b) ∧
      IsMonotoneSupport2D (pairPushforward b π).support := by
  let Z := ∀ j : Fin d, X j
  have _ : IsProbabilityMeasure (γ.map b) := isProbabilityMeasure_map_of_measurable γ hb
  let τ : Measure (ℝ × ℝ) := (spectralMeasure α).quantileCoupling (γ.map b)
  let σ : Measure (ℝ × Z) := γ.map (fun z ↦ (b z, z))
  have _ : IsProbabilityMeasure σ :=
    isProbabilityMeasure_map_of_measurable γ (hb.prodMk measurable_id)
  have hτ : TauCeti.IsCoupling τ (spectralMeasure α) (γ.map b) :=
    (spectralMeasure α).isCoupling_quantileCoupling (γ.map b)
  have hσ_fst : σ.fst = γ.map b := Measure.fst_map_prodMk hb measurable_id
  have hσ_snd : σ.snd = γ := (Measure.snd_map_prodMk hb measurable_id).trans Measure.map_id
  obtain ⟨ω, hω₁, hω₂⟩ :=
    MeasureTheory.Measure.exists_glue_of_standardBorel_right τ σ (hτ.snd_eq.trans hσ_fst.symm)
  let Ψ : ℝ × ℝ × Z → ∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i :=
    fun p ↦ Fin.cons (α := Fin.cases (motive := fun _ ↦ Type) ℝ X) p.1 p.2.2
  have hΨ : Measurable Ψ := measurable_finCons
  let π := ω.map Ψ
  have htail : (tailMarginal π : Measure (∀ j, X j)) = γ := by
    rw [tailMarginal_eq_map, Measure.map_map measurable_tailCoords hΨ]
    have hcomp : tailCoords (X := X) ∘ Ψ = Prod.snd ∘ Prod.snd := by ext p j; rfl
    rw [hcomp, ← Measure.map_map measurable_snd measurable_snd, ← Measure.snd, ← Measure.snd,
      hω₂, hσ_snd]
  have hmulti : TauCeti.Measure.IsMultiCoupling π (augMarginals α μ) := by
    constructor
    intro i
    refine Fin.cases ?_ ?_ i
    · rw [augMarginals_zero]
      change π.map headCoord = spectralMeasure α
      rw [Measure.map_map measurable_headCoord hΨ]
      have hcomp : headCoord (X := X) ∘ Ψ = Prod.fst ∘ Prod.map id Prod.fst := by ext p; rfl
      rw [hcomp, ← Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst),
        ← Measure.fst, hω₁, hτ.fst_eq]
    · intro j
      rw [augMarginals_succ]
      change π.map (fun x ↦ tailCoords x j) = μ j
      rw [← hγ.marginal_eq j, ← htail, tailMarginal_eq_map,
        Measure.map_map (measurable_pi_apply j) measurable_tailCoords]
      rfl
  have hpair : pairPushforward b π = τ := by
    have hΦ := measurable_pairMap (X := X) hb
    rw [pairPushforward_eq_map, Measure.map_map hΦ hΨ]
    have hcomp : (fun x ↦ (headCoord x, b (tailCoords x))) ∘ Ψ =
        fun p : ℝ × ℝ × Z ↦ (p.1, b p.2.2) := by
      ext p <;> rfl
    rw [hcomp]
    have hae_eq : (fun p : ℝ × ℝ × Z ↦ (p.1, b p.2.2)) =ᵐ[ω] Prod.map id Prod.fst := by
      have hgraph : MeasurableSet {q : ℝ × Z | q.1 = b q.2} :=
        measurableSet_eq_fun measurable_fst (hb.comp measurable_snd)
      have hσ_ae : ∀ᵐ q ∂σ, q.1 = b q.2 := by
        rw [ae_iff]
        change (γ.map (fun z ↦ (b z, z))) {q : ℝ × Z | q.1 = b q.2}ᶜ = 0
        rw [Measure.map_apply (f := fun z ↦ (b z, z)) (hb.prodMk measurable_id) hgraph.compl]
        have hpre : (fun z ↦ (b z, z)) ⁻¹' {q : ℝ × Z | q.1 = b q.2}ᶜ = ∅ := by
          ext z; simp only [Set.mem_preimage, Set.mem_compl_iff,
            Set.mem_empty_iff_false, iff_false, not_not]; rfl
        rw [hpre, measure_empty]
      have hω_snd : MeasurePreserving Prod.snd ω σ := ⟨measurable_snd, hω₂⟩
      filter_upwards [hω_snd.quasiMeasurePreserving.ae hσ_ae] with p hp
      exact Prod.ext rfl hp.symm
    rw [Measure.map_congr hae_eq, hω₁]
  exact ⟨π, hmulti, htail, hpair, hpair ▸ isMonotoneSupport2D_quantileCoupling _ _⟩

/-- **Gluing lemma**: on Polish Borel spaces `X j` (`d ≥ 1`), given any spectral function `α`,
probability marginals `μ`, measurable `b : (∀ j, X j) → ℝ`, and coupling `γ` of `μ`, there exists a
`(d + 1)`-marginal coupling `π` of `augMarginals α μ` with `tailMarginal π = γ`,
`pairPushforward b π = (spectralMeasure α).quantileCoupling (γ.map b)`, and
`IsMonotoneSupport2D (pairPushforward b π).support`. -/
theorem exists_isMultiCoupling_tailMarginal_eq_isMonotoneSupport2D {d : ℕ} [NeZero d]
    {X : Fin d → Type} [∀ j, TopologicalSpace (X j)] [∀ j, PolishSpace (X j)]
    [∀ j, MeasurableSpace (X j)] [∀ j, BorelSpace (X j)]
    (α : ℝ → ℝ) {b : (∀ j, X j) → ℝ} (hb : Measurable b)
    {μ : ∀ j, Measure (X j)} [∀ j, IsProbabilityMeasure (μ j)]
    {γ : Measure (∀ j, X j)} (hγ : TauCeti.Measure.IsMultiCoupling γ μ) :
    ∃ π : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i),
      TauCeti.Measure.IsMultiCoupling π (augMarginals α μ) ∧
      (tailMarginal π : Measure (∀ j, X j)) = γ ∧
      pairPushforward b π = (spectralMeasure α).quantileCoupling (γ.map b) ∧
      IsMonotoneSupport2D (pairPushforward b π).support := by
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
  exact exists_isMultiCoupling_tailMarginal_eq_of_isProbabilityMeasure α hb hγ

/-- Auxiliary lemma: `tailMarginal` of a coupling of `augMarginals α μ` is a coupling of `μ`. -/
theorem isMultiCoupling_tailMarginal_aug {d : ℕ} {X : Fin d → Type}
    [∀ j, MeasurableSpace (X j)] {α : ℝ → ℝ} {μ : ∀ j, Measure (X j)}
    {π : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i)}
    (hπ : TauCeti.Measure.IsMultiCoupling π (augMarginals α μ)) :
    TauCeti.Measure.IsMultiCoupling (tailMarginal π : Measure (∀ j, X j)) μ := by
  constructor
  intro j
  have h := (isMultiCoupling_tailMarginal hπ).marginal_eq j
  exact h.trans (augMarginals_succ α μ j)

/-- **Equivalence between worst-case spectral risk maximization and `(d + 1)`-marginal optimal
transport (optimizers)**: on Polish Borel spaces `X j` (`d ≥ 1`) with bounded spectral function `α`,
probability marginals `μ`, measurable `b`, and integrability of `b` against all couplings of `μ`, a
plan `π` is optimal for the `(d + 1)`-marginal problem `(augMarginals α μ, effectiveSurplus b)` if
and only if `π` couples `augMarginals α μ`, `tailMarginal π` maximizes `spectralRiskMeasure α`
among couplings of `μ`, and `pairPushforward b π` has monotone 2D support. -/
theorem isOptimalMultiPlan_iff_isOptimalRiskCoupling_and_monotone {d : ℕ} [NeZero d]
    {X : Fin d → Type} [∀ j, TopologicalSpace (X j)] [∀ j, PolishSpace (X j)]
    [∀ j, MeasurableSpace (X j)] [∀ j, BorelSpace (X j)]
    {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    {b : (∀ j, X j) → ℝ} (hb : Measurable b)
    {μ : ∀ j, Measure (X j)} [∀ j, IsProbabilityMeasure (μ j)]
    (hb_int : ∀ γ', TauCeti.Measure.IsMultiCoupling γ' μ → Integrable b γ')
    {π : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i)} :
    IsOptimalMultiPlan (augMarginals α μ) (effectiveSurplus b) π ↔
      TauCeti.Measure.IsMultiCoupling π (augMarginals α μ) ∧
      IsOptimalRiskCoupling α b μ (tailMarginal π) ∧
      IsMonotoneSupport2D (pairPushforward b π).support := by
  let γ₀ : Measure (∀ j, X j) := tailMarginal π
  constructor
  · intro hopt
    obtain ⟨hπ, _, hmax⟩ := isOptimalMultiPlan_iff.mp hopt
    have hγ : TauCeti.Measure.IsMultiCoupling γ₀ μ := isMultiCoupling_tailMarginal_aug hπ
    have hb_γ : Integrable b γ₀ := hb_int _ hγ
    have hle_self : ∫ x, effectiveSurplus b x ∂π ≤
        ProbabilityTheory.spectralRiskMeasure α (γ₀.map b) :=
      integral_effectiveSurplus_le_spectralRiskMeasure hα hb hπ hb_γ
    have hge : ∀ γ', TauCeti.Measure.IsMultiCoupling γ' μ → Integrable b γ' →
        ProbabilityTheory.spectralRiskMeasure α (γ'.map b) ≤ ∫ x, effectiveSurplus b x ∂π := by
      intro γ' hγ' hb_γ'
      obtain ⟨π', hπ', htail', _, hmono'⟩ :=
        exists_isMultiCoupling_tailMarginal_eq_isMonotoneSupport2D α hb hγ'
      have hb_π' : Integrable b (tailMarginal π') := htail'.symm ▸ hb_γ'
      have hint_π' : Integrable (effectiveSurplus b) π' :=
        integrable_effectiveSurplus hα hb hπ' hb_π'
      have heq' : ∫ x, effectiveSurplus b x ∂π' =
          ProbabilityTheory.spectralRiskMeasure α (γ'.map b) := by
        have h := (integral_effectiveSurplus_eq_spectralRiskMeasure_iff hα hb hπ' hb_π').mpr hmono'
        change ∫ x, effectiveSurplus b x ∂π' =
          ProbabilityTheory.spectralRiskMeasure α ((tailMarginal π' : Measure (∀ j, X j)).map b)
          at h
        rwa [htail'] at h
      exact heq' ▸ hmax π' hπ' hint_π'
    have heq_self : ∫ x, effectiveSurplus b x ∂π =
        ProbabilityTheory.spectralRiskMeasure α (γ₀.map b) :=
      le_antisymm hle_self (hge _ hγ hb_γ)
    exact ⟨hπ, isOptimalRiskCoupling_iff.mpr ⟨hγ, hb_γ,
      fun γ' hγ' hb_γ' ↦ (hge γ' hγ' hb_γ').trans hle_self⟩,
      (integral_effectiveSurplus_eq_spectralRiskMeasure_iff hα hb hπ hb_γ).mp heq_self⟩
  · rintro ⟨hπ, hopt_γ, hmono⟩
    obtain ⟨_, hb_γ, hγ_max⟩ := isOptimalRiskCoupling_iff.mp hopt_γ
    have hint_π : Integrable (effectiveSurplus b) π :=
      integrable_effectiveSurplus hα hb hπ hb_γ
    have heq_self : ∫ x, effectiveSurplus b x ∂π =
        ProbabilityTheory.spectralRiskMeasure α (γ₀.map b) :=
      (integral_effectiveSurplus_eq_spectralRiskMeasure_iff hα hb hπ hb_γ).mpr hmono
    refine isOptimalMultiPlan_iff.mpr ⟨hπ, hint_π, fun π' hπ' _ ↦ ?_⟩
    have hγ' : TauCeti.Measure.IsMultiCoupling (tailMarginal π' : Measure (∀ j, X j)) μ :=
      isMultiCoupling_tailMarginal_aug hπ'
    have hb_γ' : Integrable b (tailMarginal π' : Measure (∀ j, X j)) := hb_int _ hγ'
    calc ∫ x, effectiveSurplus b x ∂π'
        ≤ ProbabilityTheory.spectralRiskMeasure α
            ((tailMarginal π' : Measure (∀ j, X j)).map b) :=
          integral_effectiveSurplus_le_spectralRiskMeasure hα hb hπ' hb_γ'
      _ ≤ ProbabilityTheory.spectralRiskMeasure α (γ₀.map b) :=
          hγ_max _ hγ' hb_γ'
      _ = ∫ x, effectiveSurplus b x ∂π := heq_self.symm

/-- Order-theoretic helper for equality of `sSup` between a set and an upper-cofinal subset. -/
theorem csSup_eq_of_subset_forall_le {S T : Set ℝ} (hT_ne : T.Nonempty)
    (hTS : T ⊆ S) (hST : ∀ x ∈ S, ∃ y ∈ T, x ≤ y) :
    sSup S = sSup T := by
  have hS_ne : S.Nonempty := hT_ne.mono hTS
  by_cases hBddT : BddAbove T
  · obtain ⟨B, hB⟩ := hBddT
    have hBddS : BddAbove S := ⟨B, fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := hST x hx
      exact hxy.trans (hB hy)⟩
    refine le_antisymm (csSup_le hS_ne fun x hx ↦ ?_) (csSup_le_csSup hBddS hT_ne hTS)
    obtain ⟨y, hy, hxy⟩ := hST x hx
    exact hxy.trans (le_csSup ⟨B, hB⟩ hy)
  · have hnotS : ¬ BddAbove S := fun hBddS ↦ hBddT (hBddS.mono hTS)
    rw [Real.sSup_of_not_bddAbove hnotS, Real.sSup_of_not_bddAbove hBddT]

/-- **Equivalence between worst-case spectral risk maximization and `(d + 1)`-marginal optimal
transport (optimal values)**: on Polish Borel spaces `X j` (`d ≥ 1`) with bounded spectral function
`α`, probability marginals `μ`, measurable `b`, and integrability of `b` against all couplings of
`μ`, `multiOTSupValue (augMarginals α μ) (effectiveSurplus b) = maxSpectralRisk α b μ`. -/
theorem multiOTSupValue_eq_maxSpectralRisk {d : ℕ} [NeZero d]
    {X : Fin d → Type} [∀ j, TopologicalSpace (X j)] [∀ j, PolishSpace (X j)]
    [∀ j, MeasurableSpace (X j)] [∀ j, BorelSpace (X j)]
    {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    {b : (∀ j, X j) → ℝ} (hb : Measurable b)
    {μ : ∀ j, Measure (X j)} [∀ j, IsProbabilityMeasure (μ j)]
    (hb_int : ∀ γ', TauCeti.Measure.IsMultiCoupling γ' μ → Integrable b γ') :
    multiOTSupValue (augMarginals α μ) (effectiveSurplus b) = maxSpectralRisk α b μ := by
  rw [multiOTSupValue_apply, maxSpectralRisk_apply]
  refine csSup_eq_of_subset_forall_le ?_ ?_ ?_
  · exact ⟨_, ⟨Measure.pi μ, ⟨TauCeti.Measure.isMultiCoupling_pi μ,
      hb_int _ (TauCeti.Measure.isMultiCoupling_pi μ)⟩, rfl⟩⟩
  · rintro _ ⟨γ, ⟨hγ, hb_γ⟩, rfl⟩
    obtain ⟨π, hπ, htail, _, hmono⟩ :=
      exists_isMultiCoupling_tailMarginal_eq_isMonotoneSupport2D α hb hγ
    have hb_π : Integrable b (tailMarginal π) := htail.symm ▸ hb_γ
    refine ⟨π, ⟨hπ, integrable_effectiveSurplus hα hb hπ hb_π⟩, ?_⟩
    have h := (integral_effectiveSurplus_eq_spectralRiskMeasure_iff hα hb hπ hb_π).mpr hmono
    change ∫ x, effectiveSurplus b x ∂π =
      ProbabilityTheory.spectralRiskMeasure α ((tailMarginal π : Measure (∀ j, X j)).map b) at h
    rwa [htail] at h
  · rintro _ ⟨π, ⟨hπ, _⟩, rfl⟩
    have hγ : TauCeti.Measure.IsMultiCoupling (tailMarginal π : Measure (∀ j, X j)) μ :=
      isMultiCoupling_tailMarginal_aug hπ
    have hb_γ : Integrable b (tailMarginal π : Measure (∀ j, X j)) := hb_int _ hγ
    exact ⟨_, ⟨(tailMarginal π : Measure (∀ j, X j)), ⟨hγ, hb_γ⟩, rfl⟩,
      integral_effectiveSurplus_le_spectralRiskMeasure hα hb hπ hb_γ⟩

end Papers.arxiv_2211_07694
