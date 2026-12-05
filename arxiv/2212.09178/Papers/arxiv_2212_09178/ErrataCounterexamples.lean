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

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2212_09178.DualAndKernel
public import Papers.arxiv_2212_09178.FormulationsAndExistence
public import Papers.arxiv_2212_09178.Quadrangles

import PaperLib.Data.EReal.Lattice
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Quantile

/-!
# Errata Counterexamples for Support Vector Regression in the Risk Quadrangle Framework

Formalizes four verified counterexamples to printed statements in Anton Malandii and Stan Uryasev,
*Support Vector Regression: Risk Quadrangle Framework* (`arXiv:2212.09178v1`), under standard Lean
axioms:

* `Papers.arxiv_2212_09178.errata_remark3_ac_plateau_counterexample`: refutes Remark 3
  (`\label{singleton remark}`, `main.tex:699–701`) using an absolutely continuous plateau measure on
  `[0, 1] ∪ [2, 3]` where `cdf μ` is continuous yet `q_{1/2}(id) = [1, 2]` and
  `1 ∈ cvarNormStatistic μ 0 id \ vapnikStatistic μ (1 / 4) id`.
* `Papers.arxiv_2212_09178.errata_remark5_eq4_6_counterexample`: refutes the strict residual-span
  inequality Eq. `(4.6)` in Remark 5 (`main.tex:834–835`) on a two-point uniform sample where
  `essSup Z̄ - essInf Z̄ = 2 ε` at the optimal slope `w* = e₀`.
* `Papers.arxiv_2212_09178.errata_step4_optimal_alpha_counterexample`: refutes Section 4.4 Step 4
  (`main.tex:1068`) in both the uncentered `μ ≠ 0` case and the centered `μ = 0` endpoint-atom
  case.
* `Papers.arxiv_2212_09178.errata_sec5_primal_dual_lambda_counterexample`: refutes the
  Section 5.2 regularization factor `λ = 1 / (2 C l)` (`main.tex:1213, 1225`) on a two-point
  sample, contrasting optimality at `λ = 1 / (C l)` with strict suboptimality at `λ = 1 / (2 C l)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.09178v1`):
* Section 3.2 (`\label{singleton remark}`, Remark 3).
* Section 4.2 (Remark 5, `\label{selection of eps}` / `\label{selection of eps fin}`,
  Eqs. `(4.6)`–`(4.7)`).
* Section 4.4 (Step 4, `main.tex:1068`).
* Section 5.2 (`main.tex:1213, 1225`).

See `Papers/arxiv_2212_09178/README.md` (`## Formalization Notes`) for full mathematical
discussion and sharp repairs.
-/

public section

namespace Papers.arxiv_2212_09178

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace Matrix

section InternalHelpers

private lemma coe_le_essInf_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {z : ℝ} :
    (z : EReal) ≤ essInf (fun ω ↦ (X ω : EReal)) P ↔ ∀ᵐ ω ∂P, z ≤ X ω :=
  ⟨fun hz ↦ (ae_essInf_le (f := fun ω ↦ (X ω : EReal)) (μ := P)).mono fun _ hω ↦
      EReal.coe_le_coe_iff.mp (hz.trans hω),
   fun hz ↦ by
     rw [essInf_eq_sSup]
     exact le_sSup (measure_mono_null
       (fun ω (hω : (X ω : EReal) < (z : EReal)) ↦ (EReal.coe_lt_coe_iff.mp hω).not_ge)
       (ae_iff.mp hz))⟩

private lemma essSup_le_coe_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {z : ℝ} :
    essSup (fun ω ↦ (X ω : EReal)) P ≤ (z : EReal) ↔ ∀ᵐ ω ∂P, X ω ≤ z :=
  ⟨fun hz ↦ (ae_le_essSup (f := fun ω ↦ (X ω : EReal)) (μ := P)).mono fun _ hω ↦
      EReal.coe_le_coe_iff.mp (hω.trans hz),
   fun hz ↦ by
     rw [essSup_eq_sInf]
     exact sInf_le (measure_mono_null
       (fun ω (hω : (z : EReal) < (X ω : EReal)) ↦ (EReal.coe_lt_coe_iff.mp hω).not_ge)
       (ae_iff.mp hz))⟩

private lemma rvQuantileInterval_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    rvQuantileInterval P α X = rvQuantileInterval P α Y := by
  rw [rvQuantileInterval_def, rvQuantileInterval_def, Measure.map_congr hXY]

private lemma vapnikAlphaSet_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℝ} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    vapnikAlphaSet P ε X = vapnikAlphaSet P ε Y := by
  ext α
  simp only [mem_vapnikAlphaSet_iff, rvQuantileInterval_congr_ae hXY]

private lemma hae_eval_uniformOn_fin {k : ℕ} (i : Fin k) (p : Fin k → Prop)
    (hp : ∀ᵐ j ∂uniformOn (univ : Set (Fin k)), p j) : p i := by
  by_contra hpi
  have h0 : uniformOn (univ : Set (Fin k)) {i} = 0 :=
    measure_mono_null (fun j (hj : j = i) ↦ hj ▸ hpi) (ae_iff.mp hp)
  have hcard : uniformOn (univ : Set (Fin k)) {i} = (k : ℝ≥0∞)⁻¹ := by
    rw [ProbabilityTheory.uniformOn_univ, Fintype.card_fin, Measure.count_singleton,
      one_div]
  rw [hcard] at h0
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top k) h0

private lemma essInf_uniformOn_fin_eq {k : ℕ} (f : Fin k → ℝ) (a : ℝ)
    (hle : ∀ i, a ≤ f i) (i₀ : Fin k) (heq : f i₀ = a) :
    essInf (fun i ↦ (f i : EReal)) (uniformOn (univ : Set (Fin k))) = (a : EReal) := by
  refine le_antisymm ?_ (coe_le_essInf_iff.mpr (Eventually.of_forall hle))
  simpa only [heq] using hae_eval_uniformOn_fin i₀ _
    (ae_essInf_le (f := fun i ↦ (f i : EReal)) (μ := uniformOn (univ : Set (Fin k))))

private lemma essSup_uniformOn_fin_eq {k : ℕ} (f : Fin k → ℝ) (b : ℝ)
    (hle : ∀ i, f i ≤ b) (i₀ : Fin k) (heq : f i₀ = b) :
    essSup (fun i ↦ (f i : EReal)) (uniformOn (univ : Set (Fin k))) = (b : EReal) := by
  refine le_antisymm (essSup_le_coe_iff.mpr (Eventually.of_forall hle)) ?_
  simpa only [heq] using hae_eval_uniformOn_fin i₀ _
    (ae_le_essSup (f := fun i ↦ (f i : EReal)) (μ := uniformOn (univ : Set (Fin k))))

private lemma mem_rvQuantileInterval_uniformOn_fin {k : ℕ} [NeZero k] (f : Fin k → ℝ)
    {β x : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hlo : ((Finset.univ.filter fun i : Fin k ↦ f i < x).card : ℝ) / k ≤ β)
    (hhi : β ≤ ((Finset.univ.filter fun i : Fin k ↦ f i ≤ x).card : ℝ) / k) :
    x ∈ rvQuantileInterval (uniformOn (univ : Set (Fin k))) β f := by
  have _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (NeZero.pos k)
  let P : Measure (Fin k) := uniformOn (univ : Set (Fin k))
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  have hmeas : Measurable f := measurable_of_finite f
  have _ : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr ‹_›
  have hio : (P.map f).real (Iio x) = P.real (f ⁻¹' Iio x) := by
    rw [measureReal_def, Measure.map_apply hmeas measurableSet_Iio, ← measureReal_def]
  have hic : (P.map f).real (Iic x) = P.real (f ⁻¹' Iic x) := by
    rw [measureReal_def, Measure.map_apply hmeas measurableSet_Iic, ← measureReal_def]
  rw [rvQuantileInterval_def, mem_erealQuantileInterval_iff_measureReal hβ, cdf_eq_real, hio, hic]
  have h1 : f ⁻¹' Iio x =
      ((Finset.univ.filter fun i : Fin k ↦ f i < x : Finset (Fin k)) : Set (Fin k)) := by
    ext i; simp
  have h2 : f ⁻¹' Iic x =
      ((Finset.univ.filter fun i : Fin k ↦ f i ≤ x : Finset (Fin k)) : Set (Fin k)) := by
    ext i; simp
  rw [h1, h2, Finset.uniformOn_univ_real_finset, Finset.uniformOn_univ_real_finset,
    Fintype.card_fin]
  exact ⟨hlo, hhi⟩

end InternalHelpers

/-- **Errata Counterexample for Remark 3 (`\label{singleton remark}`, `main.tex:699–701`)**:
the absolutely continuous probability measure
`μ = (1 / 2) volume|_{[0, 1]} + (1 / 2) volume|_{[2, 3]}` has a continuous CDF on `ℝ` with a
flat `1 / 2`-plateau on `[1, 2]`, so `q_{1/2}(id) = [1, 2]` is non-singleton, `0 ∈ A_{1/4}(id)`,
and `1 ∈ cvarNormStatistic μ 0 id`, yet `1 ∉ vapnikStatistic μ (1 / 4) id`. -/
theorem errata_remark3_ac_plateau_counterexample :
    let μ : Measure ℝ :=
      (1 / 2 : ENNReal) • volume.restrict (Icc (0 : ℝ) 1) +
        (1 / 2 : ENNReal) • volume.restrict (Icc (2 : ℝ) 3)
    ∃ (hProb : IsProbabilityMeasure μ) (hMem : MemLp (id : ℝ → ℝ) 2 μ),
      let _ := hProb
      μ ≪ volume ∧
      Continuous (cdf μ) ∧
      rvLowerQuantileEReal μ (1 / 2) id < rvUpperQuantileEReal μ (1 / 2) id ∧
      ((2 * (1 / 4 : ℝ) : ℝ) : EReal) <
        essSup (fun x : ℝ ↦ (x : EReal)) μ - essInf (fun x : ℝ ↦ (x : EReal)) μ ∧
      (0 : ℝ) ∈ vapnikAlphaSet μ (1 / 4) id ∧
      (1 : ℝ) ∈ cvarNormStatistic μ 0 id ∧
      (1 : ℝ) ∉ vapnikStatistic μ (1 / 4) (hMem.toLp id) := by
  let μ : Measure ℝ :=
    (1 / 2 : ENNReal) • volume.restrict (Icc (0 : ℝ) 1) +
      (1 / 2 : ENNReal) • volume.restrict (Icc (2 : ℝ) 3)
  have hμ_eval : ∀ {s : Set ℝ}, MeasurableSet s →
      μ s = (1 / 2 : ENNReal) * volume (s ∩ Icc (0 : ℝ) 1) +
        (1 / 2 : ENNReal) * volume (s ∩ Icc (2 : ℝ) 3) := fun hs ↦ by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  have huniv : μ univ = 1 := by
    rw [hμ_eval MeasurableSet.univ, univ_inter, univ_inter, Real.volume_Icc, Real.volume_Icc,
      sub_zero, show (3 : ℝ) - 2 = 1 by norm_num, ENNReal.ofReal_one, mul_one]
    exact ENNReal.add_halves 1
  have hProb : IsProbabilityMeasure μ := ⟨huniv⟩
  have hac : μ ≪ volume := Measure.AbsolutelyContinuous.mk fun s _ hvol ↦ by
    have h0 : ∀ t : Set ℝ, volume.restrict t s = 0 := fun t ↦
      le_antisymm (((Measure.restrict_le_self : volume.restrict t ≤ volume) s).trans hvol.le)
        zero_le
    simp [μ, h0]
  have hnoatom : NullSingletonClass μ := ⟨fun x ↦ hac (measure_singleton x)⟩
  have hcont : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  have hnull_compl : μ (Icc (0 : ℝ) 3)ᶜ = 0 := by
    rw [hμ_eval measurableSet_Icc.compl]
    have h1 : (Icc (0 : ℝ) 3)ᶜ ∩ Icc 0 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false,
        not_and]
      intro hx h0 h1; exact hx h0 (by linarith)
    have h2 : (Icc (0 : ℝ) 3)ᶜ ∩ Icc 2 3 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false,
        not_and]
      intro hx h2 h3; exact hx (by linarith) h3
    rw [h1, h2, measure_empty, mul_zero, add_zero]
  have hae_Icc : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 3 := ae_iff.mpr hnull_compl
  have hMem : MemLp (id : ℝ → ℝ) 2 μ := by
    refine MemLp.of_bound aestronglyMeasurable_id 3 ?_
    refine hae_Icc.mono fun x hx ↦ ?_
    rw [id_eq, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hμ_Iic1 : μ (Iic 1) = 1 / 2 := by
    rw [hμ_eval measurableSet_Iic]
    have h1 : Iic (1 : ℝ) ∩ Icc 0 1 = Icc 0 1 := by
      ext x; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2, h⟩⟩
    have h2 : Iic (1 : ℝ) ∩ Icc 2 3 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro hle h2 _; linarith
    rw [h1, h2, Real.volume_Icc, measure_empty, mul_zero, add_zero]
    norm_num
  have hμ_Iio2 : μ (Iio 2) = 1 / 2 := by
    rw [hμ_eval measurableSet_Iio]
    have h1 : Iio (2 : ℝ) ∩ Icc 0 1 = Icc 0 1 := by
      ext x; exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_lt h.2 (by norm_num), h⟩⟩
    have h2 : Iio (2 : ℝ) ∩ Icc 2 3 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro hlt h2 _; linarith
    rw [h1, h2, Real.volume_Icc, measure_empty, mul_zero, add_zero]
    norm_num
  have hμ_Ici2 : μ (Ici 2) = 1 / 2 := by
    rw [hμ_eval measurableSet_Ici]
    have h1 : Ici (2 : ℝ) ∩ Icc 0 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Ici, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro hge _ h1; linarith
    have h2 : Ici (2 : ℝ) ∩ Icc 2 3 = Icc 2 3 := by
      ext x; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
    rw [h1, h2, measure_empty, Real.volume_Icc, mul_zero, zero_add]
    norm_num
  have hμ_Iic34 : μ (Iic (3 / 4 : ℝ)) = ENNReal.ofReal (3 / 8) := by
    rw [hμ_eval measurableSet_Iic]
    have h1 : Iic (3 / 4 : ℝ) ∩ Icc 0 1 = Icc 0 (3 / 4) := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun ⟨hle, h0, _⟩ ↦ ⟨h0, hle⟩, fun ⟨h0, hle⟩ ↦ ⟨hle, h0, by linarith⟩⟩
    have h2 : Iic (3 / 4 : ℝ) ∩ Icc 2 3 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro hle h2 _; linarith
    rw [h1, h2, Real.volume_Icc, measure_empty, mul_zero, add_zero, sub_zero,
      show (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) by
        rw [one_div (2 : ℝ), ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat,
          ← one_div],
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hcdf_1 : cdf μ 1 = 1 / 2 := by
    rw [cdf_eq_real, measureReal_def, hμ_Iic1]; norm_num
  have hreal_Iio2 : μ.real (Iio 2) = 1 / 2 := by
    rw [measureReal_def, hμ_Iio2]; norm_num
  have hcdf_34 : cdf μ (3 / 4) = 3 / 8 := by
    rw [cdf_eq_real, measureReal_def, hμ_Iic34, ENNReal.toReal_ofReal (by norm_num)]
  have hq_lo_le : μ.quantile (1 / 2) ≤ 1 :=
    (Measure.quantile_le_iff μ hhalf.1 hhalf.2).mpr hcdf_1.ge
  have hq_hi_ge : 2 ≤ μ.upperQuantile (1 / 2) :=
    (Measure.le_upperQuantile_iff μ hhalf.1 hhalf.2).mpr hreal_Iio2.le
  have hq_lt : rvLowerQuantileEReal μ (1 / 2) id < rvUpperQuantileEReal μ (1 / 2) id := by
    rw [rvLowerQuantileEReal_apply, rvUpperQuantileEReal_apply, Measure.map_id,
      lowerQuantileEReal_apply, upperQuantileEReal_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hhalf.1)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hhalf.2 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hhalf.1)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hhalf.2 h), EReal.coe_lt_coe_iff]
    linarith
  have hIcc_sub : Icc (1 : ℝ) 2 ⊆ rvQuantileInterval μ (1 / 2) id := fun x hx ↦ by
    rw [rvQuantileInterval_eq_Icc μ hhalf id, rvValueAtRisk_apply, valueAtRisk_apply,
      Measure.map_id]
    exact ⟨hq_lo_le.trans hx.1, hx.2.trans hq_hi_ge⟩
  have hinf_le : essInf (fun x : ℝ ↦ (x : EReal)) μ ≤ (1 : EReal) := by
    by_contra hlt
    rw [not_le] at hlt
    have hae : ∀ᵐ (x : ℝ) ∂μ, (1 : EReal) < (x : EReal) :=
      (ae_essInf_le (f := fun x : ℝ ↦ (x : EReal)) (μ := μ)).mono fun _ hx ↦ hlt.trans_le hx
    have h0 : μ (Iic (1 : ℝ)) = 0 := measure_mono_null
      (fun (x : ℝ) (hx : x ≤ 1) ↦ not_lt_of_ge (EReal.coe_le_coe_iff.mpr hx)) (ae_iff.mp hae)
    rw [hμ_Iic1] at h0; norm_num at h0
  have hle_sup : (2 : EReal) ≤ essSup (fun x : ℝ ↦ (x : EReal)) μ := by
    by_contra hlt
    rw [not_le] at hlt
    have hae : ∀ᵐ (x : ℝ) ∂μ, (x : EReal) < (2 : EReal) :=
      (ae_le_essSup (f := fun x : ℝ ↦ (x : EReal)) (μ := μ)).mono fun _ hx ↦ hx.trans_lt hlt
    have h0 : μ (Ici (2 : ℝ)) = 0 := measure_mono_null
      (fun (x : ℝ) (hx : 2 ≤ x) ↦ not_lt_of_ge (EReal.coe_le_coe_iff.mpr hx)) (ae_iff.mp hae)
    rw [hμ_Ici2] at h0; norm_num at h0
  have h1eq : ((1 : ℝ) : EReal) = (2 : EReal) + (-(1 : EReal)) := by
    rw [show (2 : EReal) = ((2 : ℝ) : EReal) by rfl,
      show (1 : EReal) = ((1 : ℝ) : EReal) by rfl, ← EReal.coe_neg, ← EReal.coe_add]
    norm_num
  have hspan : ((2 * (1 / 4 : ℝ) : ℝ) : EReal) <
      essSup (fun x : ℝ ↦ (x : EReal)) μ - essInf (fun x : ℝ ↦ (x : EReal)) μ :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num))
      (h1eq ▸ add_le_add hle_sup (EReal.neg_le_neg_iff.mpr hinf_le))
  have hα_mem : (0 : ℝ) ∈ vapnikAlphaSet μ (1 / 4) id := by
    rw [mem_vapnikAlphaSet_iff]
    refine ⟨⟨le_rfl, zero_lt_one⟩, 3 / 2, ?_, 1, ?_, by norm_num⟩
    · rw [show (1 + 0 : ℝ) / 2 = 1 / 2 by norm_num]
      exact hIcc_sub ⟨by norm_num, by norm_num⟩
    · rw [show (1 - 0 : ℝ) / 2 = 1 / 2 by norm_num]
      exact hIcc_sub ⟨le_rfl, by norm_num⟩
  have hcvar_mem : (1 : ℝ) ∈ cvarNormStatistic μ 0 id := by
    rw [mem_cvarNormStatistic_iff]
    refine ⟨1, ?_, 1, ?_, by norm_num⟩
    · rw [show (1 - 0 : ℝ) / 2 = 1 / 2 by norm_num]
      exact hIcc_sub ⟨le_rfl, by norm_num⟩
    · rw [show (1 + 0 : ℝ) / 2 = 1 / 2 by norm_num]
      exact hIcc_sub ⟨le_rfl, by norm_num⟩
  have hα_lp : (0 : ℝ) ∈ vapnikAlphaSet μ (1 / 4) (hMem.toLp id : ℝ → ℝ) := by
    rwa [vapnikAlphaSet_congr_ae hMem.coeFn_toLp]
  have hnot_mem : (1 : ℝ) ∉ vapnikStatistic μ (1 / 4) (hMem.toLp id) := by
    have hq := vapnikQuadrangle_of_mem_alphaSet μ (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (hMem.toLp id) hα_lp
    rw [hq.2.2, mem_vapnikShiftedQuantileStatistic_iff, rvQuantileInterval_congr_ae hMem.coeFn_toLp]
    rintro ⟨h14, _⟩
    rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, show (1 - 0 : ℝ) / 2 = 1 / 2 by norm_num,
      rvQuantileInterval_def, Measure.map_id, mem_erealQuantileInterval_iff_measureReal hhalf,
      hcdf_34] at h14
    linarith [h14.2]
  exact ⟨hProb, hMem, hac, hcont, hq_lt, hspan, hα_mem, hcvar_mem, hnot_mem⟩

/-- **Errata Counterexample for Remark 5, Eq. `(4.6)` (`main.tex:834–835`)**:
on the two-point uniform sample `X = ![0, 1] e₀`, `Y = ![0, 2]` with `ε = 1 / 2` and `λ = 1 / 10`,
the condition `2 ε < essSup Y - essInf Y` holds (`1 < 2`), yet at the unique global `ε`-SVR
minimizer `(w*, b*) = (e₀, 1 / 2)` the residual span `essSup Z̄(w*) - essInf Z̄(w*)` equals
`2 ε = 1`, refuting the strict inequality `2 ε < essSup Z̄(w*) - essInf Z̄(w*)`. -/
theorem errata_remark5_eq4_6_counterexample :
    let P : Measure (Fin 2) := uniformOn (univ : Set (Fin 2))
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let X : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ (![(0 : ℝ), 1] i) • e₀
    let Y : Fin 2 → ℝ := ![(0 : ℝ), 2]
    ((2 * (1 / 2 : ℝ) : ℝ) : EReal) <
        essSup (fun i ↦ (Y i : EReal)) P - essInf (fun i ↦ (Y i : EReal)) P ∧
      IsMinOn (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        stochEpsSVRObj P X Y (1 / 2) (1 / 10) p.1 p.2) univ (e₀, 1 / 2) ∧
      essSup (fun i ↦ (linearSlopeResidual X Y e₀ i : EReal)) P -
        essInf (fun i ↦ (linearSlopeResidual X Y e₀ i : EReal)) P =
        ((2 * (1 / 2 : ℝ) : ℝ) : EReal) := by
  let P : Measure (Fin 2) := uniformOn (univ : Set (Fin 2))
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let X : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ (![(0 : ℝ), 1] i) • e₀
  let Y : Fin 2 → ℝ := ![(0 : ℝ), 2]
  have hY_inf : essInf (fun i ↦ (Y i : EReal)) P = 0 :=
    essInf_uniformOn_fin_eq Y 0 (fun i ↦ by fin_cases i <;> norm_num [Y]) 0 (by simp [Y])
  have hY_sup : essSup (fun i ↦ (Y i : EReal)) P = 2 :=
    essSup_uniformOn_fin_eq Y 2 (fun i ↦ by fin_cases i <;> norm_num [Y]) 1 (by simp [Y])
  have hY_span : ((2 * (1 / 2 : ℝ) : ℝ) : EReal) <
      essSup (fun i ↦ (Y i : EReal)) P - essInf (fun i ↦ (Y i : EReal)) P := by
    rw [hY_sup, hY_inf, sub_zero]
    norm_num
  have hinner : ∀ (w : EuclideanSpace ℝ (Fin 1)), ⟪w, e₀⟫ = w.ofLp 0 := fun w ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, e₀]
  have hres_eval : ∀ i : Fin 2, linearSlopeResidual X Y e₀ i = ![(0 : ℝ), 1] i := fun i ↦ by
    fin_cases i
    · simp [linearSlopeResidual_apply, X, Y]
    · have hX1 : X 1 = e₀ := by simp [X]
      rw [linearSlopeResidual_apply]
      change Y 1 - ⟪e₀, X 1⟫ = (![(0 : ℝ), 1] : Fin 2 → ℝ) 1
      rw [hX1, hinner, show e₀.ofLp 0 = 1 from rfl,
        show Y 1 = 2 from rfl, show (![(0 : ℝ), 1] : Fin 2 → ℝ) 1 = 1 from rfl]
      norm_num
  have hZ_inf : essInf (fun i ↦ (linearSlopeResidual X Y e₀ i : EReal)) P = 0 :=
    essInf_uniformOn_fin_eq (linearSlopeResidual X Y e₀) 0
      (fun i ↦ by rw [hres_eval i]; fin_cases i <;> norm_num) 0
      (by rw [hres_eval 0]; rfl)
  have hZ_sup : essSup (fun i ↦ (linearSlopeResidual X Y e₀ i : EReal)) P = 1 :=
    essSup_uniformOn_fin_eq (linearSlopeResidual X Y e₀) 1
      (fun i ↦ by rw [hres_eval i]; fin_cases i <;> norm_num) 1
      (by rw [hres_eval 1]; rfl)
  have hZ_span : essSup (fun i ↦ (linearSlopeResidual X Y e₀ i : EReal)) P -
      essInf (fun i ↦ (linearSlopeResidual X Y e₀ i : EReal)) P =
      ((2 * (1 / 2 : ℝ) : ℝ) : EReal) := by
    rw [hZ_sup, hZ_inf, sub_zero]; norm_num
  have hnorm_sq : ∀ (w : EuclideanSpace ℝ (Fin 1)), ‖w‖ ^ 2 = (w.ofLp 0) ^ 2 := fun w ↦ by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, sq]
  have hobj_eval : ∀ (w : EuclideanSpace ℝ (Fin 1)) (b : ℝ),
      stochEpsSVRObj P X Y (1 / 2) (1 / 10) w b =
        (1 / 2 : ℝ) * (max (|-b| - 1 / 2) 0 + max (|2 - w.ofLp 0 - b| - 1 / 2) 0) +
          (1 / 20 : ℝ) * (w.ofLp 0) ^ 2 := fun w b ↦ by
    rw [stochEpsSVRObj_apply, vapnikErrorReal_apply, TauCeti.Probability.integral_uniformOn_univ,
      Fintype.card_fin, Fin.sum_univ_two, smul_eq_mul, hnorm_sq]
    simp only [vapnikLoss_apply, linearResidual_apply, X, Y, inner_smul_right, hinner,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, zero_add, zero_sub, one_mul]
    ring_nf
  have hmin : IsMinOn (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
      stochEpsSVRObj P X Y (1 / 2) (1 / 10) p.1 p.2) univ (e₀, 1 / 2) := by
    rw [isMinOn_univ_iff]
    rintro ⟨w, b⟩
    dsimp only
    rw [hobj_eval e₀ (1 / 2), hobj_eval w b]
    have he₀ : e₀.ofLp 0 = 1 := rfl
    rw [he₀]
    have hlhs : (1 / 2 : ℝ) * (max (|-(1 / 2 : ℝ)| - 1 / 2) 0 +
        max (|2 - 1 - 1 / 2| - 1 / 2) 0) + (1 / 20 : ℝ) * 1 ^ 2 = 1 / 20 := by
      norm_num [abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)]
    rw [hlhs]
    have hnn1 : 0 ≤ max (|-b| - 1 / 2) 0 := le_max_right _ _
    have hnn2 : 0 ≤ max (|2 - w.ofLp 0 - b| - 1 / 2) 0 := le_max_right _ _
    rcases le_total 1 (w.ofLp 0) with hw | hw
    · have hsq : (1 : ℝ) ≤ (w.ofLp 0) ^ 2 := by nlinarith
      linarith
    · have h1 : |-b| - 1 / 2 ≤ max (|-b| - 1 / 2) 0 := le_max_left _ _
      have h2 : |2 - w.ofLp 0 - b| - 1 / 2 ≤ max (|2 - w.ofLp 0 - b| - 1 / 2) 0 := le_max_left _ _
      have htri : 2 - w.ofLp 0 ≤ |-b| + |2 - w.ofLp 0 - b| := by
        linarith [neg_le_abs (-b), le_abs_self (2 - w.ofLp 0 - b)]
      have hquad : 0 ≤ (1 - w.ofLp 0) * (9 - w.ofLp 0) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
  exact ⟨hY_span, hmin, hZ_span⟩

/-- **Errata Counterexample for Section 4.4 Step 4 (`main.tex:1068`)**:
(a) on `Fin 4` uniform with `ξ₄ = ![8, 10, 10, 16]` (`E[ξ₄] = 11 ≠ 0`, `α = 1 / 2`), the
interval `[9, 13]` satisfies `(9 + 13) / 2 = E[ξ₄]`, `(13 - 9) / 2 = 2`, atomless endpoints,
and centered probability `P(|ξ₄ - 11| ≤ 2) = 1 / 2`, whereas uncentered `P(|ξ₄| ≤ 2) = 0` yields
`α* = 0`, and `11 ∉ cvarNormStatistic P₄ 0 ξ₄`;
(b) on `Fin 2` uniform with `ξ₂ = ![-1, 1]` (`E[ξ₂] = 0`, `α = 1 / 2`), endpoint atoms yield
`P(|ξ₂| ≤ 1) = 1 ≠ 1 / 2`. -/
theorem errata_step4_optimal_alpha_counterexample :
    let P₄ : Measure (Fin 4) := uniformOn (univ : Set (Fin 4))
    let ξ₄ : Fin 4 → ℝ := ![8, 10, 10, 16]
    let P₂ : Measure (Fin 2) := uniformOn (univ : Set (Fin 2))
    let ξ₂ : Fin 2 → ℝ := ![-1, 1]
    (∫ i, ξ₄ i ∂P₄ = 11 ∧
      (9 : ℝ) ∈ rvQuantileInterval P₄ ((1 - 1 / 2) / 2) ξ₄ ∧
      (13 : ℝ) ∈ rvQuantileInterval P₄ ((1 + 1 / 2) / 2) ξ₄ ∧
      (9 : ℝ) + 13 = 2 * 11 ∧
      ((13 : ℝ) - 9) / 2 = 2 ∧
      (P₄.map ξ₄) {9} = 0 ∧
      (P₄.map ξ₄) {13} = 0 ∧
      P₄.real {i | |ξ₄ i - 11| ≤ 2} = 1 / 2 ∧
      P₄.real {i | |ξ₄ i| ≤ 2} = 0 ∧
      (11 : ℝ) ∉ cvarNormStatistic P₄ 0 ξ₄) ∧
    (∫ i, ξ₂ i ∂P₂ = 0 ∧
      (-1 : ℝ) ∈ rvQuantileInterval P₂ ((1 - 1 / 2) / 2) ξ₂ ∧
      (1 : ℝ) ∈ rvQuantileInterval P₂ ((1 + 1 / 2) / 2) ξ₂ ∧
      (-1 : ℝ) + 1 = 2 * 0 ∧
      ((1 : ℝ) - (-1)) / 2 = 1 ∧
      P₂.real {i | |ξ₂ i| ≤ 1} = 1) := by
  let P₄ : Measure (Fin 4) := uniformOn (univ : Set (Fin 4))
  let ξ₄ : Fin 4 → ℝ := ![8, 10, 10, 16]
  let P₂ : Measure (Fin 2) := uniformOn (univ : Set (Fin 2))
  let ξ₂ : Fin 2 → ℝ := ![-1, 1]
  have _ : IsProbabilityMeasure P₄ := isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  have _ : IsProbabilityMeasure P₂ := isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  have hint4 : ∫ i, ξ₄ i ∂P₄ = 11 := by
    rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, Fin.sum_univ_four]
    norm_num [ξ₄]
  have hq9 : (9 : ℝ) ∈ rvQuantileInterval P₄ ((1 - 1 / 2) / 2) ξ₄ := by
    rw [show ((1 - 1 / 2 : ℝ) / 2) = 1 / 4 by norm_num]
    refine mem_rvQuantileInterval_uniformOn_fin ξ₄ ⟨by norm_num, by norm_num⟩ ?_ ?_
    · have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ ξ₄ i < 9) = {0} := by
        ext i; fin_cases i <;> simp [ξ₄] <;> norm_num
      rw [hfilt, Finset.card_singleton]; norm_num
    · have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ ξ₄ i ≤ 9) = {0} := by
        ext i; fin_cases i <;> simp [ξ₄] <;> norm_num
      rw [hfilt, Finset.card_singleton]; norm_num
  have hq13 : (13 : ℝ) ∈ rvQuantileInterval P₄ ((1 + 1 / 2) / 2) ξ₄ := by
    rw [show ((1 + 1 / 2 : ℝ) / 2) = 3 / 4 by norm_num]
    refine mem_rvQuantileInterval_uniformOn_fin ξ₄ ⟨by norm_num, by norm_num⟩ ?_ ?_
    · have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ ξ₄ i < 13) = {0, 1, 2} := by
        ext i; fin_cases i <;> simp [ξ₄] <;> norm_num
      have hcard : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
      rw [hfilt, hcard]; norm_num
    · have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ ξ₄ i ≤ 13) = {0, 1, 2} := by
        ext i; fin_cases i <;> simp [ξ₄] <;> norm_num
      have hcard : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
      rw [hfilt, hcard]; norm_num
  have hmeas4 : Measurable ξ₄ := measurable_of_finite ξ₄
  have hatom9 : (P₄.map ξ₄) {9} = 0 := by
    rw [Measure.map_apply hmeas4 (measurableSet_singleton 9),
      show ξ₄ ⁻¹' {9} = ∅ from eq_empty_of_forall_notMem fun i hi ↦ by
        fin_cases i <;> norm_num [ξ₄] at hi, measure_empty]
  have hatom13 : (P₄.map ξ₄) {13} = 0 := by
    rw [Measure.map_apply hmeas4 (measurableSet_singleton 13),
      show ξ₄ ⁻¹' {13} = ∅ from eq_empty_of_forall_notMem fun i hi ↦ by
        fin_cases i <;> norm_num [ξ₄] at hi, measure_empty]
  have hcentered : P₄.real {i | |ξ₄ i - 11| ≤ 2} = 1 / 2 := by
    have hset : {i : Fin 4 | |ξ₄ i - 11| ≤ 2} = ({1, 2} : Finset (Fin 4)) := by
      ext i; fin_cases i <;> simp [ξ₄] <;> norm_num
    have hcard : ({1, 2} : Finset (Fin 4)).card = 2 := by decide
    rw [hset, Finset.uniformOn_univ_real_finset, Fintype.card_fin, hcard]
    norm_num
  have huncentered : P₄.real {i | |ξ₄ i| ≤ 2} = 0 := by
    have hset : {i : Fin 4 | |ξ₄ i| ≤ 2} = ∅ :=
      eq_empty_of_forall_notMem fun i hi ↦ by fin_cases i <;> norm_num [ξ₄] at hi
    rw [hset, measureReal_empty]
  have hnot_cvar : (11 : ℝ) ∉ cvarNormStatistic P₄ 0 ξ₄ := by
    rw [mem_cvarNormStatistic_iff]
    rintro ⟨u, hu, v, hv, huv⟩
    have _ : IsProbabilityMeasure (P₄.map ξ₄) :=
      (Measure.isProbabilityMeasure_map_iff hmeas4.aemeasurable).mpr ‹_›
    have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hlt11 : ∀ w ∈ rvQuantileInterval P₄ (1 / 2) ξ₄, w < 11 := fun w hw ↦ by
      rw [rvQuantileInterval_def, mem_erealQuantileInterval_iff_measureReal h12,
        measureReal_def, Measure.map_apply hmeas4 measurableSet_Iio, ← measureReal_def] at hw
      by_contra hge
      rw [not_lt] at hge
      have hsub : (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) ⊆ ξ₄ ⁻¹' Iio w := fun i hi ↦ by
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;>
          [exact lt_of_lt_of_le (by norm_num [ξ₄] : ξ₄ 0 < 11) hge;
           exact lt_of_lt_of_le (by norm_num [ξ₄] : ξ₄ 1 < 11) hge;
           exact lt_of_lt_of_le (by norm_num [ξ₄] : ξ₄ 2 < 11) hge]
      have hle := measureReal_mono hsub (measure_ne_top P₄ _)
      have hcard3 : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
      rw [Finset.uniformOn_univ_real_finset, Fintype.card_fin, hcard3] at hle
      linarith [hw.1]
    rw [show (1 - (0 : ℝ)) / 2 = 1 / 2 by norm_num] at hu
    rw [show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num] at hv
    linarith [hlt11 u hu, hlt11 v hv]
  have hint2 : ∫ i, ξ₂ i ∂P₂ = 0 := by
    rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, Fin.sum_univ_two]
    norm_num [ξ₂]
  have hqm1 : (-1 : ℝ) ∈ rvQuantileInterval P₂ ((1 - 1 / 2) / 2) ξ₂ := by
    rw [show ((1 - 1 / 2 : ℝ) / 2) = 1 / 4 by norm_num]
    refine mem_rvQuantileInterval_uniformOn_fin ξ₂ ⟨by norm_num, by norm_num⟩ ?_ ?_
    · have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ ξ₂ i < -1) = ∅ := by
        ext i; fin_cases i <;> simp [ξ₂]
      rw [hfilt, Finset.card_empty]; norm_num
    · have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ ξ₂ i ≤ -1) = {0} := by
        ext i; fin_cases i <;> simp [ξ₂]
      rw [hfilt, Finset.card_singleton]; norm_num
  have hq1 : (1 : ℝ) ∈ rvQuantileInterval P₂ ((1 + 1 / 2) / 2) ξ₂ := by
    rw [show ((1 + 1 / 2 : ℝ) / 2) = 3 / 4 by norm_num]
    refine mem_rvQuantileInterval_uniformOn_fin ξ₂ ⟨by norm_num, by norm_num⟩ ?_ ?_
    · have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ ξ₂ i < 1) = {0} := by
        ext i; fin_cases i <;> simp [ξ₂]
      rw [hfilt, Finset.card_singleton]; norm_num
    · have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ ξ₂ i ≤ 1) = Finset.univ := by
        ext i; fin_cases i <;> simp [ξ₂]
      have hcard : (Finset.univ : Finset (Fin 2)).card = 2 := by decide
      rw [hfilt, hcard]; norm_num
  have hfull2 : P₂.real {i | |ξ₂ i| ≤ 1} = 1 := by
    have hset : {i : Fin 2 | |ξ₂ i| ≤ 1} = univ :=
      eq_univ_of_forall fun i ↦ by fin_cases i <;> norm_num [ξ₂]
    rw [hset, probReal_univ]
  exact ⟨⟨hint4, hq9, hq13, by norm_num, by norm_num, hatom9, hatom13, hcentered, huncentered,
      hnot_cvar⟩,
    ⟨hint2, hqm1, hq1, by norm_num, by norm_num, hfull2⟩⟩

/-- **Errata Counterexample for Section 5.2 `λ = 1 / (2 C l)` (`main.tex:1213, 1225`)**:
on the two-point sample `X̂ = ![1, -1]`, `y = ![1, -1]` with `C = 1 / 10`, `α = 0`, and
`C' = C l = 1 / 5`, the dual maximizer `μ* = ![1 / 10, -1 / 10]` recovers `w* = X̂ᵀ μ* = (1 / 5) e₀`
so `(w*, 0)` minimizes `stochNuSVRObj` at the repaired `λ = 1 / (C l) = 1 / C' = 5`, whereas at
the printed `λ = 1 / (2 C l) = 1 / (2 C') = 5 / 2` the point `(w*, 0)` fails to minimize
`stochNuSVRObj`. -/
theorem errata_sec5_primal_dual_lambda_counterexample :
    let C : ℝ := 1 / 10
    let Xmat : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![-1]]
    let y : Fin 2 → ℝ := ![1, -1]
    let C' : ℝ := C * 2
    let K : Matrix (Fin 2) (Fin 2) ℝ := Xmat * Xmatᵀ
    let P_emp := empiricalSampleMeasure (fun i ↦ WithLp.toLp 2 (Xmat i)) y
    let μStar : Fin 2 → ℝ := ![1 / 10, -1 / 10]
    let wStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (Xmatᵀ.mulVec μStar)
    IsMaxOn (dualKernelSVRObj K y) (dualSVRFeasibleSet 2 C' 0) μStar ∧
      IsMinOn (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        stochNuSVRObj P_emp Prod.fst Prod.snd 0 (1 / C') p.1 p.2) univ (wStar, 0) ∧
      ¬ IsMinOn (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        stochNuSVRObj P_emp Prod.fst Prod.snd 0 (1 / (2 * C')) p.1 p.2) univ (wStar, 0) := by
  let C : ℝ := 1 / 10
  let Xmat : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![-1]]
  let y : Fin 2 → ℝ := ![1, -1]
  let C' : ℝ := C * 2
  let K : Matrix (Fin 2) (Fin 2) ℝ := Xmat * Xmatᵀ
  let P_emp := empiricalSampleMeasure (fun i ↦ WithLp.toLp 2 (Xmat i)) y
  let μStar : Fin 2 → ℝ := ![1 / 10, -1 / 10]
  let wStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (Xmatᵀ.mulVec μStar)
  have hC' : 0 < C' := by norm_num [C', C]
  have h0 : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have hμ_feas : μStar ∈ dualSVRFeasibleSet 2 C' 0 := by
    rw [mem_dualSVRFeasibleSet_iff]
    refine ⟨?_, fun i ↦ ?_, ?_⟩
    · simp only [Fin.sum_univ_two, μStar, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num [C', C]
    · fin_cases i <;> norm_num [μStar, C', C]
    · simp only [Fin.sum_univ_two, μStar, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  have hwStar_coord : wStar.ofLp 0 = 1 / 5 := by
    dsimp [wStar, Matrix.mulVec, dotProduct, Matrix.transpose]
    rw [Fin.sum_univ_two]
    have h00 : Xmat 0 0 = 1 := rfl
    have h10 : Xmat 1 0 = -1 := rfl
    have hm0 : μStar 0 = 1 / 10 := rfl
    have hm1 : μStar 1 = -1 / 10 := rfl
    rw [h00, h10, hm0, hm1]
    norm_num
  have hwStar_sq : ‖wStar‖ ^ 2 = 1 / 25 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, hwStar_coord]
    norm_num
  have hes_zero : ∀ (z : Fin 2 → ℝ), empiricalScaledCVaRNorm 0 z =
      (1 / 2 : ℝ) * (|z 0| + |z 1|) := fun z ↦ by
    let P2 : Measure (Fin 2) := uniformOn (univ : Set (Fin 2))
    have _ : IsProbabilityMeasure P2 := isProbabilityMeasure_uniformOn finite_univ univ_nonempty
    have _ : IsProbabilityMeasure (P2.map fun i : Fin 2 ↦ |z i|) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr ‹_›
    rw [empiricalScaledCVaRNorm_apply, rvExpectedShortfall_apply, expectedShortfall_zero,
      integral_map (measurable_of_finite _).aemeasurable
        (f := fun x : ℝ ↦ x) aestronglyMeasurable_id,
      TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, Fin.sum_univ_two,
      smul_eq_mul]
    norm_num
  have hdual_val : dualKernelSVRObj K y μStar = 9 / 50 := by
    have hlin : ∑ i : Fin 2, μStar i * y i = 1 / 5 := by
      simp [μStar, y, Fin.sum_univ_two]; norm_num
    have hKμ : K.mulVec μStar = Xmat.mulVec (Xmatᵀ.mulVec μStar) := by
      simp [K, Matrix.mulVec_mulVec]
    have hquad : ∑ i : Fin 2, μStar i * K.mulVec μStar i = 1 / 25 := by
      rw [hKμ, Fin.sum_univ_two]
      have h00 : Xmat.mulVec (Xmatᵀ.mulVec μStar) 0 = 1 / 5 := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
        change Xmat 0 0 * wStar.ofLp 0 = 1 / 5
        rw [show Xmat 0 0 = 1 from rfl, hwStar_coord]; norm_num
      have h10 : Xmat.mulVec (Xmatᵀ.mulVec μStar) 1 = -1 / 5 := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
        change Xmat 1 0 * wStar.ofLp 0 = -1 / 5
        rw [show Xmat 1 0 = -1 from rfl, hwStar_coord]; norm_num
      have hm0 : μStar 0 = 1 / 10 := rfl
      have hm1 : μStar 1 = -1 / 10 := rfl
      rw [h00, h10, hm0, hm1]
      norm_num
    rw [dualKernelSVRObj_apply, hlin, hquad]
    norm_num
  have hprimal_wStar : primalMatrixSVRObj Xmat y C' 0 wStar 0 = 9 / 50 := by
    have hz0 : |y 0 - Xmat.mulVec wStar.ofLp 0 - 0| = 4 / 5 := by
      simp [y, Xmat, Matrix.mulVec, dotProduct, hwStar_coord]; norm_num
    have hz1 : |y 1 - Xmat.mulVec wStar.ofLp 1 - 0| = 4 / 5 := by
      simp [y, Xmat, Matrix.mulVec, dotProduct, hwStar_coord]; norm_num
    rw [primalMatrixSVRObj_apply, hes_zero, hz0, hz1, hwStar_sq]
    norm_num [C', C]
  have hstrong : dualKernelSVRObj K y μStar = primalMatrixSVRObj Xmat y C' 0 wStar 0 :=
    hdual_val.trans hprimal_wStar.symm
  have hμ_max : IsMaxOn (dualKernelSVRObj K y) (dualSVRFeasibleSet 2 C' 0) μStar :=
    fun μ hμ ↦ (dualKernelSVRObj_le_primalMatrixSVRObj h0 Xmat y wStar 0 hμ).trans_eq hstrong.symm
  have hprimal_min : IsMinOn
      (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ primalMatrixSVRObj Xmat y C' 0 p.1 p.2)
      univ (wStar, 0) :=
    fun p _ ↦ hstrong.symm.trans_le
      (dualKernelSVRObj_le_primalMatrixSVRObj h0 Xmat y p.1 p.2 hμ_feas)
  have hsto_eq : ∀ (w : EuclideanSpace ℝ (Fin 1)) (b : ℝ),
      stochNuSVRObj P_emp Prod.fst Prod.snd 0 (1 / C') w b =
        C'⁻¹ * primalMatrixSVRObj Xmat y C' 0 w b := fun w b ↦ by
    have hmul := primalMatrixSVRObj_eq_mul_stochNuSVRObj hC' Xmat y 0 w b
    rw [one_div]
    field_simp [hC'.ne'] at hmul ⊢
    linarith
  have hsto_min : IsMinOn (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
      stochNuSVRObj P_emp Prod.fst Prod.snd 0 (1 / C') p.1 p.2) univ (wStar, 0) := by
    rw [isMinOn_univ_iff]
    intro p
    dsimp only
    rw [hsto_eq p.1 p.2, hsto_eq wStar 0]
    exact mul_le_mul_of_nonneg_left (isMinOn_univ_iff.mp hprimal_min p) (inv_nonneg.mpr hC'.le)
  have hsto_shift : ∀ (lam : ℝ) (w : EuclideanSpace ℝ (Fin 1)) (b : ℝ),
      stochNuSVRObj P_emp Prod.fst Prod.snd 0 lam w b =
        stochNuSVRObj P_emp Prod.fst Prod.snd 0 (1 / C') w b +
          ((lam - 1 / C') / 2) * ‖w‖ ^ 2 := fun lam w b ↦ by
    rw [stochNuSVRObj_apply, stochNuSVRObj_apply]
    ring
  have hnot_min : ¬ IsMinOn (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
      stochNuSVRObj P_emp Prod.fst Prod.snd 0 (1 / (2 * C')) p.1 p.2) univ (wStar, 0) := by
    intro hmin
    let wAlt : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 / 5 : ℝ))
    have hwAlt_coord : wAlt.ofLp 0 = 2 / 5 := rfl
    have hwAlt_sq : ‖wAlt‖ ^ 2 = 4 / 25 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, hwAlt_coord]
      norm_num
    have hprimal_wAlt : primalMatrixSVRObj Xmat y C' 0 wAlt 0 = 1 / 5 := by
      have hz0 : |y 0 - Xmat.mulVec wAlt.ofLp 0 - 0| = 3 / 5 := by
        simp [y, Xmat, Matrix.mulVec, dotProduct, hwAlt_coord]; norm_num
      have hz1 : |y 1 - Xmat.mulVec wAlt.ofLp 1 - 0| = 3 / 5 := by
        simp [y, Xmat, Matrix.mulVec, dotProduct, hwAlt_coord]; norm_num
      rw [primalMatrixSVRObj_apply, hes_zero, hz0, hz1, hwAlt_sq]
      norm_num [C', C]
    have hle := isMinOn_univ_iff.mp hmin (wAlt, 0)
    dsimp only at hle
    rw [hsto_shift (1 / (2 * C')) wStar 0, hsto_shift (1 / (2 * C')) wAlt 0, hsto_eq wStar 0,
      hsto_eq wAlt 0, hprimal_wStar, hprimal_wAlt, hwStar_sq, hwAlt_sq] at hle
    norm_num [C', C] at hle
  exact ⟨hμ_max, hsto_min, hnot_min⟩

end Papers.arxiv_2212_09178
