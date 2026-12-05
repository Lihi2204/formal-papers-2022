module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Malandii, Stan Uryasev, "Support
   Vector Regression: Risk Quadrangle Framework", arXiv:2212.09178 (v1),
   https://arxiv.org/abs/2212.09178v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09178.Defs

import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# SVR Formulations and Existence of Minimizers

Formalizes Section 2 (empirical vs. stochastic formulations and inner `ε`-minimization of
`ν`-SVR) together with continuity, coercivity, and existence of global minimizers for
stochastic `ε`-SVR and `ν`-SVR from Anton Malandii and Stan Uryasev,
*Support Vector Regression: Risk Quadrangle Framework* (`arXiv:2212.09178v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2212_09178.isProbabilityMeasure_empiricalSampleMeasure`,
  `Papers.arxiv_2212_09178.empiricalEpsSVRObj_eq_stochEpsSVRObj`: empirical sample measure
  formulation of `ε`-SVR.
* `Papers.arxiv_2212_09178.isLeast_vapnikErrorReal_add_mul`,
  `Papers.arxiv_2212_09178.argmin_vapnikErrorReal_add_mul_eq_rvQuantileInterval`,
  `Papers.arxiv_2212_09178.argmin_vapnikErrorReal_add_one_eq`,
  `Papers.arxiv_2212_09178.rvQuantileInterval_subset_argmin_vapnikErrorReal_add_mul`,
  `Papers.arxiv_2212_09178.nonneg_of_mem_rvQuantileInterval_abs`,
  `Papers.arxiv_2212_09178.rvQuantileInterval_abs_nonempty`: inner `ε`-minimization and
  quantile-interval characterizations for the non-scaled CVaR norm.
* `Papers.arxiv_2212_09178.isMinOn_stochNuSVRObj_of_isMinOn_stochNuSVREpsObj`,
  `Papers.arxiv_2212_09178.isMinOn_stochNuSVREpsObj_of_isMinOn_stochNuSVRObj`: equivalence of
  joint `(w, b, ε)` and reduced `(w, b)` `ν`-SVR problems.
* `Papers.arxiv_2212_09178.continuous_stochEpsSVRObj`,
  `Papers.arxiv_2212_09178.continuous_stochNuSVRObj`,
  `Papers.arxiv_2212_09178.coercive_stochEpsSVRObj`,
  `Papers.arxiv_2212_09178.coercive_stochNuSVRObj`,
  `Papers.arxiv_2212_09178.exists_isMinOn_stochEpsSVRObj`,
  `Papers.arxiv_2212_09178.exists_isMinOn_stochNuSVRObj`: continuity, coercivity, and existence
  of global minimizers for stochastic `ε`-SVR and `ν`-SVR.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.09178v1`):
* Section 2 (`\label{Sec SVR Formulations}`, Eqs. (2.2)–(2.5)).
* Appendix A.3 (`\label{proof of prop 4.2}`, coercivity and existence of optimal solutions).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_09178

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace

section Section2Reformulations
variable {Ω : Type*} [MeasurableSpace Ω] {n l : ℕ}

/-- The empirical sample measure on `EuclideanSpace ℝ (Fin n) × ℝ` is a probability measure
whenever the sample size `l` is nonzero. -/
theorem isProbabilityMeasure_empiricalSampleMeasure [NeZero l]
    (x : Fin l → EuclideanSpace ℝ (Fin n)) (y : Fin l → ℝ) :
    IsProbabilityMeasure (empiricalSampleMeasure x y) := by
  let _ : Nonempty (Fin l) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne l)⟩⟩
  rw [empiricalSampleMeasure_def]
  infer_instance

/-- Empirical `ε`-SVR (Eq. (2.2)) coincides with stochastic `ε`-SVR (Eq. (2.3)) under the
empirical sample measure `empiricalSampleMeasure x y`. -/
theorem empiricalEpsSVRObj_eq_stochEpsSVRObj
    (x : Fin l → EuclideanSpace ℝ (Fin n)) (y : Fin l → ℝ)
    (ε lam : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    empiricalEpsSVRObj x y ε lam w b =
      stochEpsSVRObj (empiricalSampleMeasure x y) Prod.fst Prod.snd ε lam w b := by
  rw [empiricalEpsSVRObj_apply, stochEpsSVRObj_apply, vapnikErrorReal_apply,
    empiricalSampleMeasure_def,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  simp only [Fintype.card_fin, smul_eq_mul, linearResidual_apply]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring_nf

private lemma integrable_vapnikLoss {P : Measure Ω} [IsFiniteMeasure P]
    {Z : Ω → ℝ} (hZ : Integrable Z P) (ε : ℝ) :
    Integrable (fun ω ↦ vapnikLoss ε (Z ω)) P := by
  have h1 : Integrable (fun ω ↦ |Z ω| - ε) P := hZ.abs.sub (integrable_const ε)
  have h2 : Integrable (fun _ : Ω ↦ (0 : ℝ)) P := integrable_zero Ω ℝ P
  have hsup : (fun ω ↦ vapnikLoss ε (Z ω)) = (fun ω ↦ |Z ω| - ε) ⊔ fun _ ↦ 0 := by
    ext ω; simp [vapnikLoss_apply]
  rw [hsup]
  exact h1.sup h2

/-- Expresses `vapnikErrorReal P ε Z` as an integral against the pushforward `P.map |Z|`. -/
theorem vapnikErrorReal_eq_integral_map {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : Integrable Z P) (ε : ℝ) :
    vapnikErrorReal P ε Z = ∫ x, max (x - ε) 0 ∂(P.map (fun ω ↦ |Z ω|)) := by
  rw [vapnikErrorReal_apply,
    integral_map hZ.abs.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  simp only [vapnikLoss_apply]

/-- Integrability of `id` under the pushforward measure `P.map |Z|` when `Z` is integrable. -/
theorem integrable_id_map_abs {P : Measure Ω} {Z : Ω → ℝ} (hZ : Integrable Z P) :
    Integrable id (P.map (fun ω ↦ |Z ω|)) :=
  (integrable_map_measure aestronglyMeasurable_id hZ.abs.aemeasurable).mpr hZ.abs

private lemma essInf_map_abs_eq {P : Measure Ω} {Z : Ω → ℝ} (hZ : Integrable Z P) :
    essInf (fun x : ℝ ↦ (x : EReal)) (P.map (fun ω ↦ |Z ω|)) =
      essInf (fun ω ↦ ((|Z ω| : ℝ) : EReal)) P := by
  refine le_antisymm ?_ ?_
  · refine le_liminf_of_le (by isBoundedDefault) ?_
    have hae := ae_essInf_le (f := fun x : ℝ ↦ (x : EReal)) (μ := P.map (fun ω ↦ |Z ω|))
    have hmeas : MeasurableSet {x : ℝ | essInf (fun y : ℝ ↦ (y : EReal))
        (P.map (fun ω ↦ |Z ω|)) ≤ (x : EReal)} :=
      isClosed_Ici.measurableSet.preimage continuous_coe_real_ereal.measurable
    exact (ae_map_iff hZ.abs.aemeasurable hmeas).mp hae
  · refine le_liminf_of_le (by isBoundedDefault) ?_
    have hmeas : MeasurableSet {x : ℝ |
        essInf (fun ω ↦ ((|Z ω| : ℝ) : EReal)) P ≤ (x : EReal)} :=
      isClosed_Ici.measurableSet.preimage continuous_coe_real_ereal.measurable
    rw [ae_map_iff hZ.abs.aemeasurable hmeas]
    exact ae_essInf_le (f := fun ω ↦ ((|Z ω| : ℝ) : EReal)) (μ := P)

/-- Inner `ε`-minimization identity for `ν`-SVR (`main.tex:505-508`): for `ν ∈ (0, 1]`,
`cvarNorm P (1 - ν) Z` is the least value of `ε ↦ vapnikErrorReal P ε Z + ε * ν` over `ℝ`. -/
theorem isLeast_vapnikErrorReal_add_mul {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : Integrable Z P) {ν : ℝ} (hν : ν ∈ Ioc (0 : ℝ) 1) :
    IsLeast (range fun ε : ℝ ↦ vapnikErrorReal P ε Z + ε * ν) (cvarNorm P (1 - ν) Z) := by
  let μ := P.map (fun ω ↦ |Z ω|)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hZ.abs.aemeasurable).mpr ‹_›
  have hμ : Integrable id μ := integrable_id_map_abs hZ
  rcases hν.2.eq_or_lt with rfl | hν_lt
  · rw [sub_self, cvarNorm_apply, sub_zero, one_mul, rvExpectedShortfall_apply,
      expectedShortfall_zero]
    have hint_eq : ∫ x, x ∂μ = ∫ ω, |Z ω| ∂P :=
      integral_map hZ.abs.aemeasurable aestronglyMeasurable_id
    rw [hint_eq]
    refine ⟨?_, ?_⟩
    · let m : ℝ := (essInf (fun ω ↦ ((|Z ω| : ℝ) : EReal)) P).toReal
      have hne_top : essInf (fun ω ↦ ((|Z ω| : ℝ) : EReal)) P ≠ ⊤ := by
        rw [← essInf_map_abs_eq hZ]; exact essInf_coe_ne_top μ
      have hne_bot : essInf (fun ω ↦ ((|Z ω| : ℝ) : EReal)) P ≠ ⊥ := by
        rw [← essInf_map_abs_eq hZ]
        refine essInf_coe_ne_bot_of_ae_le (c := 0) ?_
        have hmeas : MeasurableSet {x : ℝ | (0 : ℝ) ≤ x} := isClosed_Ici.measurableSet
        rw [ae_map_iff hZ.abs.aemeasurable hmeas]
        exact Eventually.of_forall fun ω ↦ abs_nonneg (Z ω)
      have hm_coe : (m : EReal) = essInf (fun ω ↦ ((|Z ω| : ℝ) : EReal)) P :=
        EReal.coe_toReal hne_top hne_bot
      have hae_le : ∀ᵐ ω ∂P, m ≤ |Z ω| := by
        have h := ae_essInf_le (f := fun ω ↦ ((|Z ω| : ℝ) : EReal)) (μ := P)
        refine h.mono fun ω hω ↦ EReal.coe_le_coe_iff.mp (hm_coe.le.trans hω)
      refine ⟨m, ?_⟩
      dsimp only
      have hadd : vapnikErrorReal P m Z + m * 1 =
          ∫ ω, (vapnikLoss m (Z ω) + m) ∂P := by
        rw [mul_one, vapnikErrorReal_apply,
          integral_add (integrable_vapnikLoss hZ m) (integrable_const m),
          integral_const, probReal_univ, one_smul]
      rw [hadd]
      refine integral_congr_ae (hae_le.mono fun ω hω ↦ ?_)
      simp only [vapnikLoss_apply, max_eq_left (sub_nonneg.mpr hω), sub_add_cancel]
    · rintro _ ⟨ε, rfl⟩
      dsimp only
      have hadd : vapnikErrorReal P ε Z + ε * 1 =
          ∫ ω, (vapnikLoss ε (Z ω) + ε) ∂P := by
        rw [mul_one, vapnikErrorReal_apply,
          integral_add (integrable_vapnikLoss hZ ε) (integrable_const ε),
          integral_const, probReal_univ, one_smul]
      rw [hadd]
      refine integral_mono hZ.abs ((integrable_vapnikLoss hZ ε).add (integrable_const ε))
        fun ω ↦ ?_
      simp only [vapnikLoss_apply]
      linarith [le_max_left (|Z ω| - ε) 0]
  · have hα : 1 - ν ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hν_lt, sub_lt_self 1 hν.1⟩
    have h1α : 1 - (1 - ν) = ν := sub_sub_cancel 1 ν
    have hru_eq : ∀ ε : ℝ,
        vapnikErrorReal P ε Z + ε * ν = ν * rockafellarUryasevObj μ (1 - ν) ε := by
      intro ε
      rw [rockafellarUryasevObj_apply, h1α, vapnikErrorReal_eq_integral_map hZ ε, mul_add,
        mul_inv_cancel_left₀ hν.1.ne']
      ring
    rw [cvarNorm_apply, h1α, rvExpectedShortfall_apply]
    refine ⟨⟨valueAtRisk μ (1 - ν), ?_⟩, ?_⟩
    · dsimp only
      rw [hru_eq, rockafellarUryasevObj_valueAtRisk hμ hα]
    · rintro _ ⟨ε, rfl⟩
      dsimp only
      rw [hru_eq]
      exact mul_le_mul_of_nonneg_left (expectedShortfall_le_rockafellarUryasevObj hμ hα ε) hν.1.le

/-- For `ν ∈ (0, 1)`, the set of minimizers of `ε ↦ vapnikErrorReal P ε Z + ε * ν` coincides with
the quantile interval `rvQuantileInterval P (1 - ν) (fun ω ↦ |Z ω|)`. -/
theorem argmin_vapnikErrorReal_add_mul_eq_rvQuantileInterval
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : Integrable Z P) {ν : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1) :
    {ε : ℝ | IsMinOn (fun t : ℝ ↦ vapnikErrorReal P t Z + t * ν) univ ε} =
      rvQuantileInterval P (1 - ν) (fun ω ↦ |Z ω|) := by
  let μ := P.map (fun ω ↦ |Z ω|)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hZ.abs.aemeasurable).mpr ‹_›
  have hμ : Integrable id μ := integrable_id_map_abs hZ
  have hα : 1 - ν ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hν.2, sub_lt_self 1 hν.1⟩
  have h1α : 1 - (1 - ν) = ν := sub_sub_cancel 1 ν
  have hru_eq : ∀ t : ℝ,
      vapnikErrorReal P t Z + t * ν = ν * rockafellarUryasevObj μ (1 - ν) t := by
    intro t
    rw [rockafellarUryasevObj_apply, h1α, vapnikErrorReal_eq_integral_map hZ t, mul_add,
      mul_inv_cancel_left₀ hν.1.ne']
    ring
  rw [rvQuantileInterval_def, ← argmin_rockafellarUryasevObj_eq_erealQuantileInterval hμ hα]
  ext ε
  simp only [mem_ofPred_eq, isMinOn_univ_iff, hru_eq]
  exact ⟨fun h t ↦ le_of_mul_le_mul_left (h t) hν.1,
    fun h t ↦ mul_le_mul_of_nonneg_left (h t) hν.1.le⟩

/-- At `ν = 1` (`α = 0`), `ε` minimizes `t ↦ vapnikErrorReal P t Z + t * 1` iff `(ε : EReal)`
is at most the essential infimum of `|Z|`. -/
theorem argmin_vapnikErrorReal_add_one_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : Integrable Z P) :
    {ε : ℝ | IsMinOn (fun t : ℝ ↦ vapnikErrorReal P t Z + t * 1) univ ε} =
      {ε : ℝ | (ε : EReal) ≤ essInf (fun ω ↦ ((|Z ω| : ℝ) : EReal)) P} := by
  have hleast := isLeast_vapnikErrorReal_add_mul hZ ⟨zero_lt_one, le_rfl⟩
  have hcvar : cvarNorm P (1 - 1) Z = ∫ ω, |Z ω| ∂P := by
    let μ := P.map (fun ω ↦ |Z ω|)
    let _ : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff hZ.abs.aemeasurable).mpr ‹_›
    rw [sub_self, cvarNorm_apply, sub_zero, one_mul, rvExpectedShortfall_apply,
      expectedShortfall_zero]
    exact integral_map hZ.abs.aemeasurable aestronglyMeasurable_id
  ext ε
  simp only [mem_ofPred_eq]
  have hmin_iff : IsMinOn (fun t : ℝ ↦ vapnikErrorReal P t Z + t * 1) univ ε ↔
      vapnikErrorReal P ε Z + ε * 1 = ∫ ω, |Z ω| ∂P := by
    refine ⟨fun h ↦ le_antisymm ?_ (hcvar ▸ hleast.2 ⟨ε, rfl⟩),
      fun h ↦ isMinOn_univ_iff.mpr fun t ↦ h.trans_le (hcvar ▸ hleast.2 ⟨t, rfl⟩)⟩
    have hle := hleast.1
    rw [hcvar] at hle
    rcases hle with ⟨t₀, ht₀⟩
    exact (isMinOn_univ_iff.mp h t₀).trans_eq ht₀
  rw [hmin_iff]
  have hint_diff : vapnikErrorReal P ε Z + ε * 1 - ∫ ω, |Z ω| ∂P =
      ∫ ω, (vapnikLoss ε (Z ω) + ε - |Z ω|) ∂P := by
    have hadd : vapnikErrorReal P ε Z + ε * 1 = ∫ ω, (vapnikLoss ε (Z ω) + ε) ∂P := by
      rw [mul_one, vapnikErrorReal_apply,
        integral_add (integrable_vapnikLoss hZ ε) (integrable_const ε),
        integral_const, probReal_univ, one_smul]
    rw [hadd, integral_sub (f := fun ω ↦ vapnikLoss ε (Z ω) + ε)
      ((integrable_vapnikLoss hZ ε).add (integrable_const ε)) hZ.abs]
  have hnonneg : (0 : Ω → ℝ) ≤ᶠ[ae P] fun ω ↦ vapnikLoss ε (Z ω) + ε - |Z ω| :=
    Eventually.of_forall fun ω ↦ by
      simp only [Pi.zero_apply, vapnikLoss_apply]
      linarith [le_max_left (|Z ω| - ε) 0]
  have hint_nonneg : Integrable (fun ω ↦ vapnikLoss ε (Z ω) + ε - |Z ω|) P :=
    ((integrable_vapnikLoss hZ ε).add (integrable_const ε)).sub hZ.abs
  constructor
  · intro heq
    have hz : ∫ ω, (vapnikLoss ε (Z ω) + ε - |Z ω|) ∂P = 0 := by linarith
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint_nonneg).mp hz
    refine le_liminf_of_le (by isBoundedDefault) (hae.mono fun ω hω ↦ EReal.coe_le_coe_iff.mpr ?_)
    simp only [vapnikLoss_apply, Pi.zero_apply] at hω
    linarith [le_max_right (|Z ω| - ε) 0]
  · intro hle
    have hae : ∀ᵐ ω ∂P, vapnikLoss ε (Z ω) + ε - |Z ω| = 0 := by
      refine (ae_essInf_le (f := fun ω ↦ ((|Z ω| : ℝ) : EReal)) (μ := P)).mono fun ω hω ↦ ?_
      have hε : ε ≤ |Z ω| := EReal.coe_le_coe_iff.mp (hle.trans hω)
      simp only [vapnikLoss_apply, max_eq_left (sub_nonneg.mpr hε)]
      ring
    have hz : ∫ ω, (vapnikLoss ε (Z ω) + ε - |Z ω|) ∂P = 0 := integral_eq_zero_of_ae hae
    linarith

/-- For every `ν ∈ (0, 1]`, every point in `rvQuantileInterval P (1 - ν) (fun ω ↦ |Z ω|)`
attains the minimum of `t ↦ vapnikErrorReal P t Z + t * ν`. -/
theorem rvQuantileInterval_subset_argmin_vapnikErrorReal_add_mul
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Integrable Z P)
    {ν : ℝ} (hν : ν ∈ Ioc (0 : ℝ) 1) :
    rvQuantileInterval P (1 - ν) (fun ω ↦ |Z ω|) ⊆
      {ε : ℝ | IsMinOn (fun t : ℝ ↦ vapnikErrorReal P t Z + t * ν) univ ε} := by
  rcases hν.2.eq_or_lt with rfl | hν_lt
  · rw [sub_self, argmin_vapnikErrorReal_add_one_eq hZ]
    intro ε hε
    rw [mem_rvQuantileInterval_iff, mem_erealQuantileInterval_zero_iff, essInf_map_abs_eq hZ] at hε
    exact hε.ge
  · exact (argmin_vapnikErrorReal_add_mul_eq_rvQuantileInterval hZ ⟨hν.1, hν_lt⟩).symm.subset

/-- For `α ∈ [0, 1)`, any quantile `ε ∈ rvQuantileInterval P α (fun ω ↦ |Z ω|)` is nonnegative. -/
theorem nonneg_of_mem_rvQuantileInterval_abs {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : Integrable Z P) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1)
    {ε : ℝ} (hε : ε ∈ rvQuantileInterval P α (fun ω ↦ |Z ω|)) : 0 ≤ ε := by
  let μ := P.map (fun ω ↦ |Z ω|)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hZ.abs.aemeasurable).mpr ‹_›
  rcases hα.1.eq_or_lt with rfl | hα_pos
  · rw [mem_rvQuantileInterval_iff, mem_erealQuantileInterval_zero_iff, essInf_map_abs_eq hZ] at hε
    have h0 : (0 : EReal) ≤ essInf (fun ω ↦ ((|Z ω| : ℝ) : EReal)) P :=
      le_liminf_of_le (by isBoundedDefault)
        (Eventually.of_forall fun ω ↦ EReal.coe_le_coe_iff.mpr (abs_nonneg (Z ω)))
    exact EReal.coe_le_coe_iff.mp (h0.trans hε.le)
  · rw [mem_rvQuantileInterval_iff, mem_erealQuantileInterval_iff_measureReal ⟨hα_pos, hα.2⟩] at hε
    by_contra hlt
    push Not at hlt
    have hnull : μ (Iic ε) = 0 := by
      rw [Measure.map_apply_of_aemeasurable hZ.abs.aemeasurable measurableSet_Iic]
      have hemp : (fun ω ↦ |Z ω|) ⁻¹' Iic ε = ∅ := by
        ext ω; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        exact hlt.trans_le (abs_nonneg (Z ω))
      rw [hemp, measure_empty]
    have hcdf : cdf μ ε = 0 := by rw [cdf_eq_real]; simp [Measure.real, hnull]
    have hle : α ≤ cdf μ ε := hε.2
    rw [hcdf] at hle; linarith

/-- For `α ∈ [0, 1)` and integrable `Z`, `rvQuantileInterval P α (fun ω ↦ |Z ω|)` is nonempty. -/
theorem rvQuantileInterval_abs_nonempty {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : Integrable Z P) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) :
    (rvQuantileInterval P α (fun ω ↦ |Z ω|)).Nonempty := by
  let μ := P.map (fun ω ↦ |Z ω|)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hZ.abs.aemeasurable).mpr ‹_›
  rcases hα.1.eq_or_lt with rfl | hα_pos
  · have hae : ∀ᵐ x ∂μ, (0 : ℝ) ≤ x := by
      rw [ae_map_iff hZ.abs.aemeasurable isClosed_Ici.measurableSet]
      exact Eventually.of_forall fun ω ↦ abs_nonneg (Z ω)
    obtain ⟨m, _, _, hm⟩ := exists_eq_coe_and_erealQuantileInterval_zero_eq_singleton hae
    exact ⟨m, by rw [rvQuantileInterval_def, hm]; exact mem_singleton m⟩
  · rw [rvQuantileInterval_def]; exact erealQuantileInterval_nonempty μ ⟨hα_pos, hα.2⟩

/-- Integrability of the linear regression residual `linearResidual X Y w b` under finite-measure
integrability of `X` and `Y`. -/
theorem integrable_linearResidual {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    Integrable (linearResidual X Y w b) P := by
  have hinner : Integrable (fun ω ↦ ⟪w, X ω⟫) P := by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪w, z⟫) :=
      continuous_const.inner continuous_id
    have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪w, X ω⟫) P :=
      hcont.comp_aestronglyMeasurable hX.aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    have hbound : ∀ᵐ ω ∂P, ‖⟪w, X ω⟫‖ ≤ ‖w‖ * ‖X ω‖ :=
      Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_real_inner_le_norm w (X ω)
    exact ((hX.norm.const_mul ‖w‖).mono' hmeas hbound).2
  rw [linearResidual_def]
  exact hY.sub (hinner.add (integrable_const b))

/-- Joint-to-reduced `ν`-SVR equivalence (`(2.4) → (2.5)`): if `((w*, b*), ε*)` minimizes the
joint `(w, b, ε)` objective `stochNuSVREpsObj`, then `(w*, b*)` minimizes `stochNuSVRObj` at
`α = 1 - ν` (and when `ν ∈ (0, 1)`, `ε* ∈ rvQuantileInterval P (1 - ν) |Z(w*, b*)|`). -/
theorem isMinOn_stochNuSVRObj_of_isMinOn_stochNuSVREpsObj
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P)
    {ν : ℝ} (hν : ν ∈ Ioc (0 : ℝ) 1) (lam : ℝ)
    {wStar : EuclideanSpace ℝ (Fin n)} {bStar εStar : ℝ}
    (hmin : IsMinOn (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦
        stochNuSVREpsObj P X Y ν lam q.1.1 q.1.2 q.2) univ ((wStar, bStar), εStar)) :
    IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        stochNuSVRObj P X Y (1 - ν) lam p.1 p.2) univ (wStar, bStar) ∧
      (ν ∈ Ioo (0 : ℝ) 1 →
        εStar ∈ rvQuantileInterval P (1 - ν) (fun ω ↦ |linearResidual X Y wStar bStar ω|)) := by
  have hZstar : Integrable (linearResidual X Y wStar bStar) P :=
    integrable_linearResidual hX hY wStar bStar
  have hleastStar := isLeast_vapnikErrorReal_add_mul hZstar hν
  have heps_min : IsMinOn (fun t : ℝ ↦
      vapnikErrorReal P t (linearResidual X Y wStar bStar) + t * ν) univ εStar := by
    rw [isMinOn_univ_iff]
    intro t
    have h := isMinOn_univ_iff.mp hmin ((wStar, bStar), t)
    dsimp only at h
    simp only [stochNuSVREpsObj_apply] at h
    linarith
  have heqStar : vapnikErrorReal P εStar (linearResidual X Y wStar bStar) + εStar * ν =
      cvarNorm P (1 - ν) (linearResidual X Y wStar bStar) := by
    rcases hleastStar.1 with ⟨t₀, ht₀⟩
    exact le_antisymm ((isMinOn_univ_iff.mp heps_min t₀).trans_eq ht₀)
      (hleastStar.2 ⟨εStar, rfl⟩)
  refine ⟨isMinOn_univ_iff.mpr fun p ↦ ?_, fun hν_oo ↦ ?_⟩
  · have hZp : Integrable (linearResidual X Y p.1 p.2) P :=
      integrable_linearResidual hX hY p.1 p.2
    obtain ⟨t_p, ht_p⟩ := (isLeast_vapnikErrorReal_add_mul hZp hν).1
    have hstep := isMinOn_univ_iff.mp hmin (p, t_p)
    dsimp only at ht_p hstep
    simp only [stochNuSVRObj_apply, stochNuSVREpsObj_apply] at hstep ⊢
    linarith
  · rw [← argmin_vapnikErrorReal_add_mul_eq_rvQuantileInterval hZstar hν_oo]
    exact heps_min

/-- Reduced-to-joint `ν`-SVR equivalence (`(2.5) → (2.4)`): if `(w*, b*)` minimizes `stochNuSVRObj`
at `α = 1 - ν`, then for any `ε* ∈ rvQuantileInterval P (1 - ν) |Z(w*, b*)|`, `((w*, b*), ε*)`
minimizes the joint objective `stochNuSVREpsObj`. -/
theorem isMinOn_stochNuSVREpsObj_of_isMinOn_stochNuSVRObj
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P)
    {ν : ℝ} (hν : ν ∈ Ioc (0 : ℝ) 1) (lam : ℝ)
    {wStar : EuclideanSpace ℝ (Fin n)} {bStar : ℝ}
    (hmin : IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        stochNuSVRObj P X Y (1 - ν) lam p.1 p.2) univ (wStar, bStar))
    {εStar : ℝ}
    (hε : εStar ∈ rvQuantileInterval P (1 - ν) (fun ω ↦ |linearResidual X Y wStar bStar ω|)) :
    IsMinOn (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦
        stochNuSVREpsObj P X Y ν lam q.1.1 q.1.2 q.2) univ ((wStar, bStar), εStar) := by
  have hZstar : Integrable (linearResidual X Y wStar bStar) P :=
    integrable_linearResidual hX hY wStar bStar
  have hleastStar := isLeast_vapnikErrorReal_add_mul hZstar hν
  have heps_min : IsMinOn (fun t : ℝ ↦
      vapnikErrorReal P t (linearResidual X Y wStar bStar) + t * ν) univ εStar :=
    rvQuantileInterval_subset_argmin_vapnikErrorReal_add_mul hZstar hν hε
  have heqStar : vapnikErrorReal P εStar (linearResidual X Y wStar bStar) + εStar * ν =
      cvarNorm P (1 - ν) (linearResidual X Y wStar bStar) := by
    rcases hleastStar.1 with ⟨t₀, ht₀⟩
    exact le_antisymm ((isMinOn_univ_iff.mp heps_min t₀).trans_eq ht₀)
      (hleastStar.2 ⟨εStar, rfl⟩)
  rw [isMinOn_univ_iff]
  rintro ⟨p, t⟩
  have hZp : Integrable (linearResidual X Y p.1 p.2) P :=
    integrable_linearResidual hX hY p.1 p.2
  have hle_p := (isLeast_vapnikErrorReal_add_mul hZp hν).2 ⟨t, rfl⟩
  have hmin_p := isMinOn_univ_iff.mp hmin p
  dsimp only at hle_p hmin_p
  simp only [stochNuSVRObj_apply, stochNuSVREpsObj_apply] at hmin_p ⊢
  linarith

end Section2Reformulations

section Existence
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

private lemma vapnikLoss_abs_sub_le (ε z₁ z₂ : ℝ) :
    |vapnikLoss ε z₁ - vapnikLoss ε z₂| ≤ |z₁ - z₂| := by
  simp only [vapnikLoss_apply]
  exact (abs_max_sub_max_le_abs (|z₁| - ε) (|z₂| - ε) 0).trans (by
    simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub z₁ z₂)

private lemma vapnikErrorReal_abs_sub_le {P : Measure Ω} [IsFiniteMeasure P]
    {Z₁ Z₂ : Ω → ℝ} (hZ₁ : Integrable Z₁ P) (hZ₂ : Integrable Z₂ P) (ε : ℝ) :
    |vapnikErrorReal P ε Z₁ - vapnikErrorReal P ε Z₂| ≤ ∫ ω, |Z₁ ω - Z₂ ω| ∂P := by
  rw [vapnikErrorReal_apply, vapnikErrorReal_apply,
    ← integral_sub (integrable_vapnikLoss hZ₁ ε) (integrable_vapnikLoss hZ₂ ε)]
  calc
    |∫ ω, (vapnikLoss ε (Z₁ ω) - vapnikLoss ε (Z₂ ω)) ∂P|
        ≤ ∫ ω, |vapnikLoss ε (Z₁ ω) - vapnikLoss ε (Z₂ ω)| ∂P := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun ω ↦ vapnikLoss ε (Z₁ ω) - vapnikLoss ε (Z₂ ω))
    _ ≤ ∫ ω, |Z₁ ω - Z₂ ω| ∂P := by
      refine integral_mono ((integrable_vapnikLoss hZ₁ ε).sub (integrable_vapnikLoss hZ₂ ε)).abs
        (hZ₁.sub hZ₂).abs fun ω ↦ vapnikLoss_abs_sub_le ε (Z₁ ω) (Z₂ ω)

private lemma cvarNorm_abs_sub_le {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {Z₁ Z₂ : Ω → ℝ}
    (hZ₁ : Integrable Z₁ P) (hZ₂ : Integrable Z₂ P) :
    |cvarNorm P α Z₁ - cvarNorm P α Z₂| ≤ ∫ ω, |Z₁ ω - Z₂ ω| ∂P := by
  have hν : 1 - α ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_le_self 1 hα.1⟩
  have h1α : 1 - (1 - α) = α := sub_sub_cancel 1 α
  have hside : ∀ {A B : Ω → ℝ}, Integrable A P → Integrable B P →
      cvarNorm P α A - cvarNorm P α B ≤ ∫ ω, |A ω - B ω| ∂P := by
    intro A B hA hB
    obtain ⟨t, ht⟩ := rvQuantileInterval_abs_nonempty hB hα
    have hleastA := isLeast_vapnikErrorReal_add_mul hA hν
    have hleastB := isLeast_vapnikErrorReal_add_mul hB hν
    rw [h1α] at hleastA hleastB
    have hAt : cvarNorm P α A ≤ vapnikErrorReal P t A + t * (1 - α) := hleastA.2 ⟨t, rfl⟩
    have hBt : vapnikErrorReal P t B + t * (1 - α) = cvarNorm P α B := by
      have hmin := rvQuantileInterval_subset_argmin_vapnikErrorReal_add_mul hB hν (h1α.symm ▸ ht)
      rw [mem_ofPred_eq, isMinOn_univ_iff] at hmin
      rcases hleastB.1 with ⟨t₀, ht₀⟩
      dsimp only at ht₀
      exact le_antisymm ((hmin t₀).trans_eq ht₀) (hleastB.2 ⟨t, rfl⟩)
    have hdiff := (abs_le.mp (vapnikErrorReal_abs_sub_le hA hB t)).2
    linarith
  rw [abs_sub_le_iff]
  refine ⟨hside hZ₁ hZ₂, ?_⟩
  simpa only [abs_sub_comm] using hside hZ₂ hZ₁

/-- Lipschitz bound on `tailExpectedShortfall` in the `L¹` residual distance for `α ∈ [0, 1]`. -/
theorem tailExpectedShortfall_abs_sub_le {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) {Z₁ Z₂ : Ω → ℝ}
    (hZ₁ : Integrable Z₁ P) (hZ₂ : Integrable Z₂ P) :
    |tailExpectedShortfall (P.map (fun ω ↦ |Z₁ ω|)) α -
        tailExpectedShortfall (P.map (fun ω ↦ |Z₂ ω|)) α| ≤
      ∫ ω, |Z₁ ω - Z₂ ω| ∂P := by
  rcases hα.2.eq_or_lt with rfl | hα_lt
  · simp only [tailExpectedShortfall_apply, Ioo_self, setIntegral_empty, sub_self, abs_zero]
    exact integral_nonneg fun _ ↦ abs_nonneg _
  · rw [tailExpectedShortfall_eq_one_sub_mul _ hα, tailExpectedShortfall_eq_one_sub_mul _ hα]
    simpa only [cvarNorm_apply, rvExpectedShortfall_apply] using
      cvarNorm_abs_sub_le ⟨hα.1, hα_lt⟩ hZ₁ hZ₂

/-- Lipschitz bound on the `L¹` distance between linear regression residuals. -/
theorem integral_abs_linearResidual_sub_le {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} (Y : Ω → ℝ) (hX : Integrable X P)
    (p q : EuclideanSpace ℝ (Fin n) × ℝ) :
    ∫ ω, |linearResidual X Y p.1 p.2 ω - linearResidual X Y q.1 q.2 ω| ∂P ≤
      ‖p.1 - q.1‖ * (∫ ω, ‖X ω‖ ∂P) + |p.2 - q.2| * P.real univ := by
  have hle : ∀ ω, |linearResidual X Y p.1 p.2 ω - linearResidual X Y q.1 q.2 ω| ≤
      ‖p.1 - q.1‖ * ‖X ω‖ + |p.2 - q.2| := fun ω ↦ by
    simp only [linearResidual_apply]
    have hrew : Y ω - (⟪p.1, X ω⟫ + p.2) - (Y ω - (⟪q.1, X ω⟫ + q.2)) =
        ⟪q.1 - p.1, X ω⟫ + (q.2 - p.2) := by
      rw [inner_sub_left]; ring
    rw [hrew]
    calc
      |⟪q.1 - p.1, X ω⟫ + (q.2 - p.2)| ≤ |⟪q.1 - p.1, X ω⟫| + |q.2 - p.2| := abs_add_le _ _
      _ ≤ ‖q.1 - p.1‖ * ‖X ω‖ + |q.2 - p.2| :=
        add_le_add_left (abs_real_inner_le_norm _ _) _
      _ = ‖p.1 - q.1‖ * ‖X ω‖ + |p.2 - q.2| := by rw [norm_sub_rev, abs_sub_comm]
  have hint_l : Integrable (fun ω ↦
      |linearResidual X Y p.1 p.2 ω - linearResidual X Y q.1 q.2 ω|) P := by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪q.1 - p.1, z⟫ + (q.2 - p.2)) :=
      (continuous_const.inner continuous_id).add continuous_const
    have hmeas : AEStronglyMeasurable (fun ω ↦
        |linearResidual X Y p.1 p.2 ω - linearResidual X Y q.1 q.2 ω|) P := by
      have heq : (fun ω ↦ |linearResidual X Y p.1 p.2 ω - linearResidual X Y q.1 q.2 ω|) =
          fun ω ↦ |⟪q.1 - p.1, X ω⟫ + (q.2 - p.2)| := by
        ext ω; simp only [linearResidual_apply, inner_sub_left]; congr 1; ring
      rw [heq]
      exact (continuous_abs.comp hcont).comp_aestronglyMeasurable hX.aestronglyMeasurable
    exact (hX.norm.const_mul ‖p.1 - q.1‖ |>.add (integrable_const |p.2 - q.2|)).mono' hmeas
      (Eventually.of_forall fun ω ↦ by
        simpa only [Pi.add_apply, Real.norm_eq_abs, abs_abs] using hle ω)
  have hint_r : Integrable (fun ω ↦ ‖p.1 - q.1‖ * ‖X ω‖ + |p.2 - q.2|) P :=
    (hX.norm.const_mul ‖p.1 - q.1‖).add (integrable_const |p.2 - q.2|)
  calc
    ∫ ω, |linearResidual X Y p.1 p.2 ω - linearResidual X Y q.1 q.2 ω| ∂P
        ≤ ∫ ω, (‖p.1 - q.1‖ * ‖X ω‖ + |p.2 - q.2|) ∂P := integral_mono hint_l hint_r hle
    _ = ‖p.1 - q.1‖ * (∫ ω, ‖X ω‖ ∂P) + |p.2 - q.2| * P.real univ := by
      rw [integral_add (hX.norm.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, smul_eq_mul, mul_comm (P.real univ)]

/-- Continuity criterion on `EuclideanSpace ℝ (Fin n) × ℝ` from a Lipschitz bound with respect
to `‖p.1 - q.1‖ * E[‖X‖] + |p.2 - q.2|`. -/
theorem continuous_of_lipschitz_residual (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin n)) {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hg : ∀ p q, |g p - g q| ≤ ‖p.1 - q.1‖ * (∫ ω, ‖X ω‖ ∂P) + |p.2 - q.2|) :
    Continuous g := by
  let C : ℝ := (∫ ω, ‖X ω‖ ∂P) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) zero_lt_one
  refine Metric.continuous_iff.mpr fun p δ hδ ↦ ⟨δ / C, div_pos hδ hC, fun q hq ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  rw [dist_eq_norm, Prod.norm_def] at hq
  have h1 : ‖p.1 - q.1‖ < δ / C := by
    rw [norm_sub_rev, ← Prod.fst_sub]
    exact (le_max_left _ _).trans_lt hq
  have h2 : |p.2 - q.2| < δ / C := by
    rw [abs_sub_comm, ← Real.norm_eq_abs, ← Prod.snd_sub]
    exact (le_max_right _ _).trans_lt hq
  have hMX : 0 ≤ ∫ ω, ‖X ω‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
  calc
    |g p - g q| ≤ ‖p.1 - q.1‖ * (∫ ω, ‖X ω‖ ∂P) + |p.2 - q.2| := hg p q
    _ ≤ (δ / C) * (∫ ω, ‖X ω‖ ∂P) + |p.2 - q.2| :=
      add_le_add_left (mul_le_mul_of_nonneg_right h1.le hMX) _
    _ < (δ / C) * (∫ ω, ‖X ω‖ ∂P) + δ / C := add_lt_add_right h2 _
    _ = δ := by dsimp only [C]; field_simp

/-- Continuity of the stochastic `ε`-SVR objective `(w, b) ↦ stochEpsSVRObj P X Y ε lam w b`. -/
theorem continuous_stochEpsSVRObj {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) (ε lam : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ stochEpsSVRObj P X Y ε lam p.1 p.2) := by
  have hcont_err : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      vapnikErrorReal P ε (linearResidual X Y p.1 p.2)) := by
    refine continuous_of_lipschitz_residual P X fun p q ↦ ?_
    have h1 := vapnikErrorReal_abs_sub_le (integrable_linearResidual hX hY p.1 p.2)
      (integrable_linearResidual hX hY q.1 q.2) ε
    have h2 := integral_abs_linearResidual_sub_le Y hX p q
    rw [probReal_univ, mul_one] at h2; exact h1.trans h2
  have hcont_reg : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (lam / 2) * ‖p.1‖ ^ 2) :=
    continuous_const.mul ((continuous_norm.comp continuous_fst).pow 2)
  simpa only [stochEpsSVRObj_apply, Pi.add_def] using hcont_err.add hcont_reg

/-- Continuity of the stochastic `ν`-SVR objective `(w, b) ↦ stochNuSVRObj P X Y α lam w b`
for `α ∈ [0, 1)`. -/
theorem continuous_stochNuSVRObj {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (lam : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ stochNuSVRObj P X Y α lam p.1 p.2) := by
  have hcont_cvar : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      cvarNorm P α (linearResidual X Y p.1 p.2)) := by
    refine continuous_of_lipschitz_residual P X fun p q ↦ ?_
    have h1 := cvarNorm_abs_sub_le hα (integrable_linearResidual hX hY p.1 p.2)
      (integrable_linearResidual hX hY q.1 q.2)
    have h2 := integral_abs_linearResidual_sub_le Y hX p q
    rw [probReal_univ, mul_one] at h2; exact h1.trans h2
  have hcont_reg : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (lam / 2) * ‖p.1‖ ^ 2) :=
    continuous_const.mul ((continuous_norm.comp continuous_fst).pow 2)
  simpa only [stochNuSVRObj_apply, Pi.add_def] using hcont_cvar.add hcont_reg

private lemma integral_abs_linearResidual_ge {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    |b| - (∫ ω, |Y ω| ∂P) - ‖w‖ * (∫ ω, ‖X ω‖ ∂P) ≤
      ∫ ω, |linearResidual X Y w b ω| ∂P := by
  have hpt : ∀ ω, |b| - |Y ω| - ‖w‖ * ‖X ω‖ ≤ |linearResidual X Y w b ω| := fun ω ↦ by
    simp only [linearResidual_apply]
    have h1 : |b| ≤ |Y ω - (⟪w, X ω⟫ + b)| + |Y ω - ⟪w, X ω⟫| := by
      have : b = (Y ω - ⟪w, X ω⟫) - (Y ω - (⟪w, X ω⟫ + b)) := by ring
      calc
        |b| = |(Y ω - ⟪w, X ω⟫) - (Y ω - (⟪w, X ω⟫ + b))| := by conv_lhs => rw [this]
        _ ≤ |Y ω - ⟪w, X ω⟫| + |Y ω - (⟪w, X ω⟫ + b)| := abs_sub _ _
        _ = |Y ω - (⟪w, X ω⟫ + b)| + |Y ω - ⟪w, X ω⟫| := add_comm _ _
    have h2 : |Y ω - ⟪w, X ω⟫| ≤ |Y ω| + ‖w‖ * ‖X ω‖ := by
      calc
        |Y ω - ⟪w, X ω⟫| ≤ |Y ω| + |⟪w, X ω⟫| := abs_sub _ _
        _ ≤ |Y ω| + ‖w‖ * ‖X ω‖ := add_le_add_right (abs_real_inner_le_norm w (X ω)) _
    linarith
  have hint_l : Integrable (fun ω ↦ |b| - |Y ω| - ‖w‖ * ‖X ω‖) P :=
    ((integrable_const |b|).sub hY.abs).sub (hX.norm.const_mul ‖w‖)
  have hint_r : Integrable (fun ω ↦ |linearResidual X Y w b ω|) P :=
    (integrable_linearResidual hX hY w b).abs
  have him := integral_mono hint_l hint_r hpt
  rw [integral_sub (f := fun ω ↦ |b| - |Y ω|) ((integrable_const |b|).sub hY.abs)
      (hX.norm.const_mul ‖w‖),
    integral_sub (f := fun _ ↦ |b|) (integrable_const |b|) hY.abs,
    integral_const_mul, integral_const, probReal_univ, one_smul] at him
  exact him

private lemma coercive_quadratic_bound (c₁ c₂ C₀ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (MY MX : ℝ)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hg : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      c₁ * |p.2| + c₂ * ‖p.1‖ ^ 2 - c₁ * MX * ‖p.1‖ - c₁ * MY - C₀ ≤ g p) :
    ∀ R : ℝ, ∃ M : ℝ, ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, M ≤ ‖p‖ → R ≤ g p := by
  intro R
  let C : ℝ := c₁ * MY + C₀ + (c₁ * MX) ^ 2 / (2 * c₂)
  let M : ℝ := max 1 (max ((R + C) / c₁) ((R + C) / (c₂ / 2)))
  refine ⟨M, fun p hp ↦ ?_⟩
  have hcomp : c₁ * |p.2| + (c₂ / 2) * ‖p.1‖ ^ 2 - C ≤ g p := by
    have hsq : 0 ≤ (c₂ / 2) * (‖p.1‖ - c₁ * MX / c₂) ^ 2 := by positivity
    have hid : c₂ * ‖p.1‖ ^ 2 - c₁ * MX * ‖p.1‖ =
        (c₂ / 2) * ‖p.1‖ ^ 2 + (c₂ / 2) * (‖p.1‖ - c₁ * MX / c₂) ^ 2 -
          (c₁ * MX) ^ 2 / (2 * c₂) := by
      have hc2ne : c₂ ≠ 0 := hc₂.ne'
      field_simp
      ring
    linarith [hg p]
  rw [Prod.norm_def, Real.norm_eq_abs] at hp
  have hM1 : 1 ≤ M := le_max_left _ _
  rcases le_max_iff.mp hp with h_w | h_b
  · have h1le : 1 ≤ ‖p.1‖ := hM1.trans h_w
    have hw_sq : M ≤ ‖p.1‖ ^ 2 := by
      calc
        M ≤ ‖p.1‖ := h_w
        _ = ‖p.1‖ * 1 := (mul_one _).symm
        _ ≤ ‖p.1‖ * ‖p.1‖ := mul_le_mul_of_nonneg_left h1le (norm_nonneg _)
        _ = ‖p.1‖ ^ 2 := (sq _).symm
    have hM_w : (R + C) / (c₂ / 2) ≤ ‖p.1‖ ^ 2 :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hw_sq
    have hterm2 : R + C ≤ (c₂ / 2) * ‖p.1‖ ^ 2 := (div_le_iff₀' (by positivity)).mp hM_w
    have hterm1 : 0 ≤ c₁ * |p.2| := by positivity
    linarith
  · have hM_b : (R + C) / c₁ ≤ |p.2| :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans h_b
    have hterm1 : R + C ≤ c₁ * |p.2| := (div_le_iff₀' hc₁).mp hM_b
    have hterm2 : 0 ≤ (c₂ / 2) * ‖p.1‖ ^ 2 := by positivity
    linarith

/-- Coercivity of `stochEpsSVRObj` when `lam > 0` (`main.tex:1590`). -/
theorem coercive_stochEpsSVRObj {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) (ε : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∀ R : ℝ, ∃ M : ℝ, ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      M ≤ ‖p‖ → R ≤ stochEpsSVRObj P X Y ε lam p.1 p.2 := by
  refine coercive_quadratic_bound 1 (lam / 2) ε zero_lt_one (half_pos hlam)
    (∫ ω, |Y ω| ∂P) (∫ ω, ‖X ω‖ ∂P) ?_
  intro p
  have hge : ∫ ω, (|linearResidual X Y p.1 p.2 ω| - ε) ∂P ≤
      vapnikErrorReal P ε (linearResidual X Y p.1 p.2) := by
    rw [vapnikErrorReal_apply]
    refine integral_mono ((integrable_linearResidual hX hY p.1 p.2).abs.sub (integrable_const ε))
      (integrable_vapnikLoss (integrable_linearResidual hX hY p.1 p.2) ε) fun ω ↦ ?_
    simp only [vapnikLoss_apply, le_max_left]
  rw [integral_sub (integrable_linearResidual hX hY p.1 p.2).abs (integrable_const ε),
    integral_const, probReal_univ, one_smul] at hge
  have habs := integral_abs_linearResidual_ge hX hY p.1 p.2
  rw [stochEpsSVRObj_apply]
  linarith

/-- Coercivity of `stochNuSVRObj` when `α ∈ [0, 1)` and `lam > 0`. -/
theorem coercive_stochNuSVRObj {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1)
    {lam : ℝ} (hlam : 0 < lam) :
    ∀ R : ℝ, ∃ M : ℝ, ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      M ≤ ‖p‖ → R ≤ stochNuSVRObj P X Y α lam p.1 p.2 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  refine coercive_quadratic_bound (1 - α) (lam / 2) 0 h1α (half_pos hlam)
    (∫ ω, |Y ω| ∂P) (∫ ω, ‖X ω‖ ∂P) ?_
  intro p
  have hZp := integrable_linearResidual hX hY p.1 p.2
  let μ := P.map (fun ω ↦ |linearResidual X Y p.1 p.2 ω|)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hZp.abs.aemeasurable).mpr ‹_›
  have hint_le : ∫ ω, |linearResidual X Y p.1 p.2 ω| ∂P ≤
      rvExpectedShortfall P α (fun ω ↦ |linearResidual X Y p.1 p.2 ω|) := by
    rw [← integral_map hZp.abs.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id,
      rvExpectedShortfall_apply]
    exact integral_le_expectedShortfall (integrable_id_map_abs hZp) hα
  have hcvar_ge : (1 - α) * ∫ ω, |linearResidual X Y p.1 p.2 ω| ∂P ≤
      cvarNorm P α (linearResidual X Y p.1 p.2) := by
    rw [cvarNorm_apply]
    exact mul_le_mul_of_nonneg_left hint_le h1α.le
  have habs := mul_le_mul_of_nonneg_left (integral_abs_linearResidual_ge hX hY p.1 p.2) h1α.le
  rw [stochNuSVRObj_apply]
  linarith

private lemma exists_isMinOn_of_continuous_coercive
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {f : E → ℝ}
    (hf : Continuous f) (hcoerc : ∀ R : ℝ, ∃ M : ℝ, ∀ p : E, M ≤ ‖p‖ → R ≤ f p) :
    ∃ pStar : E, IsMinOn f univ pStar := by
  obtain ⟨M, hM⟩ := hcoerc (f 0)
  let M' : ℝ := max M 1
  have hne : (Metric.closedBall (0 : E) M').Nonempty := ⟨0, by simp [M']⟩
  obtain ⟨pStar, hpStar_mem, hpStar_min⟩ :=
    (isCompact_closedBall (0 : E) M').exists_isMinOn hne hf.continuousOn
  refine ⟨pStar, fun p _ ↦ ?_⟩
  by_cases hp : p ∈ Metric.closedBall (0 : E) M'
  · exact hpStar_min hp
  · have hlt : M' < ‖p‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hp
    have h0_mem : (0 : E) ∈ Metric.closedBall (0 : E) M' := by simp [M']
    exact (hpStar_min h0_mem).trans (hM p ((le_max_left M 1).trans hlt.le))

/-- Existence of a global minimizer `(w*, b*)` for stochastic `ε`-SVR (`main.tex:1590`). -/
theorem exists_isMinOn_stochEpsSVRObj {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) (ε : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ pStar : EuclideanSpace ℝ (Fin n) × ℝ,
      IsMinOn (fun p ↦ stochEpsSVRObj P X Y ε lam p.1 p.2) univ pStar :=
  exists_isMinOn_of_continuous_coercive (continuous_stochEpsSVRObj hX hY ε lam)
    (coercive_stochEpsSVRObj hX hY ε hlam)

/-- Existence of a global minimizer `(w*, b*)` for stochastic `ν`-SVR (`α ∈ [0, 1)`, `lam > 0`). -/
theorem exists_isMinOn_stochNuSVRObj {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ pStar : EuclideanSpace ℝ (Fin n) × ℝ,
      IsMinOn (fun p ↦ stochNuSVRObj P X Y α lam p.1 p.2) univ pStar :=
  exists_isMinOn_of_continuous_coercive (continuous_stochNuSVRObj hX hY hα lam)
    (coercive_stochNuSVRObj hX hY hα hlam)

end Existence

end Papers.arxiv_2212_09178
