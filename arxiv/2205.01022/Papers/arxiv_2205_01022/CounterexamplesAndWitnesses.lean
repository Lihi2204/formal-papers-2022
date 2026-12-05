module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialin Zhang, Jingyi Shi, "Asymptotic
   Normality for Plug-in Estimators of Generalized Shannon's Entropy", arXiv:2205.01022 (v1),
   https://arxiv.org/abs/2205.01022, DOI: https://doi.org/10.3390/e24050683. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01022.Empirical
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import Papers.arxiv_2205_01022.AsymptoticNormality
import Papers.arxiv_2205_01022.VarianceConsistency
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Formal Counterexamples to Literal Statements and Non-Vacuity Witnesses

This module proves, under standard Lean axioms, formal counterexamples to the literal variance
formulas and support-uniformity edge case in `arXiv:2205.01022v1`, together with joint non-vacuity
witnesses on the canonical i.i.d. product space `Measure.infinitePi`:

- `thm_gse_plugin_paper_formula_false`: refutation of the literal variance formula in Theorem 1
  (`thm-GSEplug-in`);
- `cor_gse_plugin_paper_formula_false`: refutation of the literal studentizing variance estimator
  in Corollary 1 (`cor-GSEplug-in`);
- `cor_gse_plugin_finite_paper_formula_false`: refutation of the literal studentizing variance
  estimator in Corollary 2 (`cor-GSEplug-in-finite`);
- `cor_gse_plugin_finite_uniform_on_support_counterexample`: refutation of Corollary 2 when `p` is
  non-uniform on `Fin 3` yet uniform on its support (`(1/2, 1/2, 0)`);
- `nonvacuity_witness_infinite` and `nonvacuity_witness_finite`: joint non-vacuity witnesses for
  Theorem 1, Corollary 1, and Corollary 2.
-/

namespace Papers.arxiv_2205_01022

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

public section

/-- Geometric distribution on `ℕ` with `p_k = 2^{-(k+1)}`. -/
private noncomputable def geomHalfPMF : PMF ℕ :=
  ⟨fun k ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1), by
    have hsum := ENNReal.tsum_geometric (2⁻¹ : ℝ≥0∞)
    have h1 : (1 - (2⁻¹ : ℝ≥0∞))⁻¹ = 2 := by
      have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_inv_of_pos zero_lt_two, ← ENNReal.ofReal_sub _ (by norm_num)]
        norm_num
      rw [hsub, inv_inv]
    rw [h1] at hsum
    have h2 : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) = 1 := by
      simp_rw [pow_succ', ENNReal.tsum_mul_left, hsum]
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    rw [← h2]
    exact Summable.hasSum CompleteLattice.summable⟩

private lemma geomHalfPMF_infinite_support : geomHalfPMF.support.Infinite := by
  have huniv : geomHalfPMF.support = Set.univ := by
    ext k
    simp only [PMF.mem_support_iff, Set.mem_univ, iff_true]
    change ((2⁻¹ : ℝ≥0∞) ^ (k + 1)) ≠ 0
    exact pow_ne_zero (k + 1) (by simp)
  rw [huniv]
  exact Set.infinite_univ

/-- Non-uniform distribution `(2/3, 1/3)` on `Fin 2`. -/
private noncomputable def bernoulliTwoThirdsPMF : PMF (Fin 2) :=
  ⟨fun i ↦ if i = 0 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3), by
    refine hasSum_fintype _ |>.congr_fun (fun _ ↦ rfl) |>.trans_eq ?_
    rw [Fin.sum_univ_two]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    norm_num⟩

/-- Distribution `(1/2, 1/2, 0)` on `Fin 3`: non-uniform on `Fin 3`, yet uniform on its support. -/
private noncomputable def halfHalfZeroPMF : PMF (Fin 3) :=
  ⟨fun i ↦ if i.val < 2 then ENNReal.ofReal (1 / 2) else 0, by
    refine (hasSum_fintype _).trans_eq ?_
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (0 : ℕ) < 2 by omega,
      show (1 : ℕ) < 2 by omega, show ¬(2 : ℕ) < 2 by omega, ↓reduceIte, add_zero,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num⟩

/-- General refutation of studentization by the paper's literal variance estimator whenever
`0 < gseVar p m`. -/
private lemma not_tendstoInDistribution_paperStudentized {α Ω Ω' : Type*}
    [Countable α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (p : PMF α) {m : ℕ} (hm : 2 ≤ m) (hpos : 0 < gseVar p m) {Z : ℕ → Ω → α} {W : Ω' → ℝ}
    (hindep : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) p.toMeasure P)
    (hW : HasLaw W (gaussianReal 0 1) P') :
    ¬ TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * ((pluginGse Z m n ω - gse p m) / √(paperPluginGseVar Z m n ω)))
      atTop W (fun _ ↦ P) P' := by
  intro hconv
  have hlt : 4 * gseVar p m < paperGseVar p m := four_mul_gseVar_lt_paperGseVar p hm hpos
  have hpaper_pos : 0 < paperGseVar p m := by linarith
  set c : ℝ := √(paperGseVar p m)
  have hc : 0 < c := Real.sqrt_pos.mpr hpaper_pos
  let μ : Measure ℝ := gaussianReal 0 (gseVar p m).toNNReal
  have hclt := thm_gse_plugin_general p hm hindep hlaw
    (W := (id : ℝ → ℝ)) (P' := μ) ⟨aemeasurable_id, Measure.map_id⟩
  have hdiv := hclt.div_of_tendsto_measure_abs_sub_ge hc.ne'
    (fun n ↦ Real.continuous_sqrt.measurable.comp_aemeasurable
      (aemeasurable_paperPluginGseVar (fun i ↦ (hlaw i).aemeasurable) m n))
    (tendsto_inProb_sqrt (paperPluginGseVar_tendsto_inProb p hm hindep hlaw))
  have hdiv' : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * ((pluginGse Z m n ω - gse p m) / √(paperPluginGseVar Z m n ω)))
      atTop (fun x : ℝ ↦ x / c) (fun _ ↦ P) μ := by
    simpa only [Function.comp_apply, id_eq, mul_div_assoc] using hdiv
  have huniq := tendsto_nhds_unique hdiv'.tendsto hconv.tendsto
  have hmeas_eq : μ.map (fun x : ℝ ↦ x / c) = P'.map W :=
    congrArg ProbabilityMeasure.toMeasure huniq
  have hlaw_div : HasLaw (fun x : ℝ ↦ x / c)
      (gaussianReal (0 / c) ((gseVar p m).toNNReal / ⟨c ^ 2, sq_nonneg c⟩)) μ :=
    gaussianReal_div_const ⟨aemeasurable_id, Measure.map_id⟩ c
  have hgauss_eq : gaussianReal 0 ((gseVar p m).toNNReal / ⟨c ^ 2, sq_nonneg c⟩) =
      gaussianReal 0 1 := by
    have h1 := hlaw_div.map_eq.symm.trans (hmeas_eq.trans hW.map_eq)
    simpa [zero_div] using h1
  have hv_eq : (gseVar p m).toNNReal / ⟨c ^ 2, sq_nonneg c⟩ = 1 :=
    (gaussianReal_ext_iff.mp hgauss_eq).2
  have hc2_ne : (⟨c ^ 2, sq_nonneg c⟩ : ℝ≥0) ≠ 0 := by
    intro h0
    have : c ^ 2 = 0 := congrArg Subtype.val h0
    nlinarith [hc]
  have hnn_eq : (gseVar p m).toNNReal = ⟨c ^ 2, sq_nonneg c⟩ :=
    (div_eq_one_iff_eq hc2_ne).mp hv_eq
  have heq : gseVar p m = paperGseVar p m := by
    have h := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hnn_eq
    rw [Real.coe_toNNReal _ hpos.le] at h
    exact h.trans (Real.sq_sqrt hpaper_pos.le)
  linarith

/-- **Formal counterexample to the literal variance formula in Theorem 1 (`thm-GSEplug-in`)**:
on the geometric distribution `p_k = 2^{-(k+1)}` on `ℕ` (infinite support) with `m = 2`, on the
canonical i.i.d. product space `Measure.infinitePi`, `√n * (Ĥ_2 - H_2)` does NOT converge in
distribution to `N(0, paperGseVar p 2)`. -/
theorem thm_gse_plugin_paper_formula_false :
    ∃ (p : PMF ℕ) (P : Measure (ℕ → ℕ)) (_ : IsProbabilityMeasure P) (Z : ℕ → (ℕ → ℕ) → ℕ)
      (P' : Measure ℝ) (_ : IsProbabilityMeasure P') (W : ℝ → ℝ),
      p.support.Infinite ∧ iIndepFun Z P ∧ (∀ i, HasLaw (Z i) p.toMeasure P) ∧
      HasLaw W (gaussianReal 0 (paperGseVar p 2).toNNReal) P' ∧
      ¬ TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (pluginGse Z 2 n ω - gse p 2))
        atTop W (fun _ ↦ P) P' := by
  let p : PMF ℕ := geomHalfPMF
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ p.toMeasure
  let Z : ℕ → (ℕ → ℕ) → ℕ := fun i ω ↦ ω i
  let P' : Measure ℝ := gaussianReal 0 (paperGseVar p 2).toNNReal
  have hindep : iIndepFun Z P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (x : ℕ) ↦ x) (fun _ ↦ measurable_id)
  have hlaw : ∀ i, HasLaw (Z i) p.toMeasure P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  refine ⟨p, P, inferInstance, Z, P', inferInstance, id, geomHalfPMF_infinite_support,
    hindep, hlaw, ⟨aemeasurable_id, Measure.map_id⟩, ?_⟩
  intro hconv
  let μ : Measure ℝ := gaussianReal 0 (gseVar p 2).toNNReal
  have htrue := thm_gse_plugin_repaired p (by omega) hindep hlaw
    (W := id) (P' := μ) ⟨aemeasurable_id, Measure.map_id⟩
  have huniq := tendsto_nhds_unique htrue.tendsto hconv.tendsto
  have hmeq : μ = P' := by simpa [Measure.map_id] using congrArg ProbabilityMeasure.toMeasure huniq
  have hveq : (gseVar p 2).toNNReal = (paperGseVar p 2).toNNReal :=
    (gaussianReal_ext_iff.mp hmeq).2
  have hpos : 0 < gseVar p 2 :=
    gseVar_pos_of_infinite_support p (by omega) geomHalfPMF_infinite_support
  have hlt : 4 * gseVar p 2 < paperGseVar p 2 := four_mul_gseVar_lt_paperGseVar p (by omega) hpos
  have hreq : gseVar p 2 = paperGseVar p 2 := by
    have := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hveq
    simpa [Real.coe_toNNReal _ hpos.le, Real.coe_toNNReal _ (paperGseVar_nonneg p 2)] using this
  linarith

/-- **Formal counterexample to the literal variance formula in Corollary 1 (`cor-GSEplug-in`)**:
on the geometric distribution `p_k = 2^{-(k+1)}` on `ℕ` with `m = 2`, the studentized plug-in GSE
using `paperPluginGseVar` does NOT converge in distribution to `N(0, 1)`. -/
theorem cor_gse_plugin_paper_formula_false :
    ∃ (p : PMF ℕ) (P : Measure (ℕ → ℕ)) (_ : IsProbabilityMeasure P) (Z : ℕ → (ℕ → ℕ) → ℕ)
      (P' : Measure ℝ) (_ : IsProbabilityMeasure P') (W : ℝ → ℝ),
      p.support.Infinite ∧ iIndepFun Z P ∧ (∀ i, HasLaw (Z i) p.toMeasure P) ∧
      HasLaw W (gaussianReal 0 1) P' ∧
      ¬ TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) * ((pluginGse Z 2 n ω - gse p 2) / √(paperPluginGseVar Z 2 n ω)))
        atTop W (fun _ ↦ P) P' := by
  let p : PMF ℕ := geomHalfPMF
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ p.toMeasure
  let Z : ℕ → (ℕ → ℕ) → ℕ := fun i ω ↦ ω i
  have hindep : iIndepFun Z P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (x : ℕ) ↦ x) (fun _ ↦ measurable_id)
  have hlaw : ∀ i, HasLaw (Z i) p.toMeasure P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hpos : 0 < gseVar p 2 :=
    gseVar_pos_of_infinite_support p (by omega) geomHalfPMF_infinite_support
  exact ⟨p, P, inferInstance, Z, gaussianReal 0 1, inferInstance, id, geomHalfPMF_infinite_support,
    hindep, hlaw, ⟨aemeasurable_id, Measure.map_id⟩,
    not_tendstoInDistribution_paperStudentized p (by omega) hpos hindep hlaw
      ⟨aemeasurable_id, Measure.map_id⟩⟩

/-- **Formal counterexample to the literal variance formula in Corollary 2
(`cor-GSEplug-in-finite`)**: on `Fin 2` with non-uniform distribution `(2/3, 1/3)` and `m = 2`,
the studentized plug-in GSE using `paperPluginGseVar` does NOT converge in distribution to
`N(0, 1)`. -/
theorem cor_gse_plugin_finite_paper_formula_false :
    ∃ (p : PMF (Fin 2)) (P : Measure (ℕ → Fin 2)) (_ : IsProbabilityMeasure P)
      (Z : ℕ → (ℕ → Fin 2) → Fin 2) (P' : Measure ℝ) (_ : IsProbabilityMeasure P') (W : ℝ → ℝ),
      (∃ j k, 0 < prob p j ∧ 0 < prob p k ∧ prob p j ≠ prob p k) ∧
      iIndepFun Z P ∧ (∀ i, HasLaw (Z i) p.toMeasure P) ∧ HasLaw W (gaussianReal 0 1) P' ∧
      ¬ TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) * ((pluginGse Z 2 n ω - gse p 2) / √(paperPluginGseVar Z 2 n ω)))
        atTop W (fun _ ↦ P) P' := by
  let p : PMF (Fin 2) := bernoulliTwoThirdsPMF
  let P : Measure (ℕ → Fin 2) := Measure.infinitePi fun _ : ℕ ↦ p.toMeasure
  let Z : ℕ → (ℕ → Fin 2) → Fin 2 := fun i ω ↦ ω i
  have hindep : iIndepFun Z P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (x : Fin 2) ↦ x) (fun _ ↦ measurable_id)
  have hlaw : ∀ i, HasLaw (Z i) p.toMeasure P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hnonunif : ∃ j k, 0 < prob p j ∧ 0 < prob p k ∧ prob p j ≠ prob p k := by
    have h0 : prob p 0 = 2 / 3 := by
      rw [prob_def]; change (ENNReal.ofReal (2 / 3)).toReal = 2 / 3
      exact ENNReal.toReal_ofReal (by norm_num)
    have h1 : prob p 1 = 1 / 3 := by
      rw [prob_def]
      change (if (1 : Fin 2) = 0 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)).toReal =
        1 / 3
      simp
    exact ⟨0, 1, by rw [h0]; norm_num, by rw [h1]; norm_num, by rw [h0, h1]; norm_num⟩
  have hpos : 0 < gseVar p 2 := (gseVar_pos_iff p (by omega)).mpr hnonunif
  exact ⟨p, P, inferInstance, Z, gaussianReal 0 1, inferInstance, id, hnonunif,
    hindep, hlaw, ⟨aemeasurable_id, Measure.map_id⟩,
    not_tendstoInDistribution_paperStudentized p (by omega) hpos hindep hlaw
      ⟨aemeasurable_id, Measure.map_id⟩⟩

/-- Binary entropy is maximized by `log 2`. -/
private lemma binary_negMulLog_le_log_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Real.negMulLog a + Real.negMulLog b ≤ Real.log 2 := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases eq_or_lt_of_le ha with rfl | hapos
  · have hb1 : b = 1 := by linarith
    simp [hb1, hlog2]
  · rcases eq_or_lt_of_le hb with rfl | hbpos
    · have ha1 : a = 1 := by linarith
      simp [ha1, hlog2]
    · have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos zero_lt_two hapos))
      have h2 := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos zero_lt_two hbpos))
      rw [Real.log_div one_ne_zero (mul_pos zero_lt_two hapos).ne', Real.log_one, zero_sub,
        Real.log_mul two_ne_zero hapos.ne'] at h1
      rw [Real.log_div one_ne_zero (mul_pos zero_lt_two hbpos).ne', Real.log_one, zero_sub,
        Real.log_mul two_ne_zero hbpos.ne'] at h2
      have hm1 : a * (-(Real.log 2 + Real.log a)) ≤ a * (1 / (2 * a) - 1) :=
        mul_le_mul_of_nonneg_left h1 ha
      have hm2 : b * (-(Real.log 2 + Real.log b)) ≤ b * (1 / (2 * b) - 1) :=
        mul_le_mul_of_nonneg_left h2 hb
      have hr1 : a * (1 / (2 * a) - 1) = 1 / 2 - a := by field_simp [hapos.ne']
      have hr2 : b * (1 / (2 * b) - 1) = 1 / 2 - b := by field_simp [hbpos.ne']
      rw [hr1] at hm1; rw [hr2] at hm2
      rw [Real.negMulLog, Real.negMulLog]
      nlinarith [hab]

/-- **Formal counterexample to Corollary 2 (`cor-GSEplug-in-finite`) when `p` is non-uniform on
`Fin 3` yet uniform on its support**: on `p = (1/2, 1/2, 0)`, `p 0 ≠ p 2`, yet `gseVar p 2 = 0`
and `√n * ((Ĥ_2 - H_2) / √(σ̂_2²))` is a.s. non-positive for all `n ≥ 1`, hence cannot converge in
distribution to `N(0, 1)`. -/
theorem cor_gse_plugin_finite_uniform_on_support_counterexample :
    ∃ (p : PMF (Fin 3)) (P : Measure (ℕ → Fin 3)) (_ : IsProbabilityMeasure P)
      (Z : ℕ → (ℕ → Fin 3) → Fin 3) (P' : Measure ℝ) (_ : IsProbabilityMeasure P') (W : ℝ → ℝ),
      (∃ j k, prob p j ≠ prob p k) ∧ gseVar p 2 = 0 ∧
      iIndepFun Z P ∧ (∀ i, HasLaw (Z i) p.toMeasure P) ∧ HasLaw W (gaussianReal 0 1) P' ∧
      ¬ TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) * ((pluginGse Z 2 n ω - gse p 2) / √(pluginGseVar Z 2 n ω)))
        atTop W (fun _ ↦ P) P' := by
  let p : PMF (Fin 3) := halfHalfZeroPMF
  let P : Measure (ℕ → Fin 3) := Measure.infinitePi fun _ : ℕ ↦ p.toMeasure
  let Z : ℕ → (ℕ → Fin 3) → Fin 3 := fun i ω ↦ ω i
  have hindep : iIndepFun Z P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (x : Fin 3) ↦ x) (fun _ ↦ measurable_id)
  have hlaw : ∀ i, HasLaw (Z i) p.toMeasure P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hp0 : prob p 0 = 1 / 2 := by
    rw [prob_def]; change (if (0 : Fin 3).val < 2 then ENNReal.ofReal (1 / 2) else 0).toReal = 1 / 2
    simp
  have hp1 : prob p 1 = 1 / 2 := by
    rw [prob_def]; change (if (1 : Fin 3).val < 2 then ENNReal.ofReal (1 / 2) else 0).toReal = 1 / 2
    simp
  have hp2 : prob p 2 = 0 := by
    rw [prob_def]; change (if (2 : Fin 3).val < 2 then ENNReal.ofReal (1 / 2) else 0).toReal = 0
    simp
  have hne : ∃ j k, prob p j ≠ prob p k := ⟨0, 2, by rw [hp0, hp2]; norm_num⟩
  have hvar0 : gseVar p 2 = 0 := by
    have hnotpos : ¬ 0 < gseVar p 2 := by
      rw [gseVar_pos_iff p (by omega)]
      rintro ⟨j, k, hj, hk, hjk⟩
      fin_cases j <;> fin_cases k <;> simp_all
    exact le_antisymm (not_lt.mp hnotpos) (gseVar_nonneg p 2)
  have hgse_val : gse p 2 = Real.log 2 := by
    have hS : collisionSum p 2 = 1 / 2 := by
      rw [collisionSum_def, tsum_fintype, Fin.sum_univ_three, hp0, hp1, hp2]; norm_num
    have hc0 : cdotcProb p 2 0 = 1 / 2 := by rw [cdotcProb_def, hp0, hS]; norm_num
    have hc1 : cdotcProb p 2 1 = 1 / 2 := by rw [cdotcProb_def, hp1, hS]; norm_num
    have hc2 : cdotcProb p 2 2 = 0 := by rw [cdotcProb_def, hp2, hS]; norm_num
    rw [gse_def, tsum_fintype, Fin.sum_univ_three, hc0, hc1, hc2, Real.negMulLog_zero, add_zero,
      Real.negMulLog, one_div, Real.log_inv]
    ring
  refine ⟨p, P, inferInstance, Z, gaussianReal 0 1, inferInstance, id, hne, hvar0,
    hindep, hlaw, ⟨aemeasurable_id, Measure.map_id⟩, ?_⟩
  intro hconv
  let F : ℝ → ℝ := fun x ↦ max 0 (min x 1)
  have hF_nonneg : ∀ x, 0 ≤ F x := fun x ↦ le_max_left _ _
  have hF_le1 : ∀ x, F x ≤ 1 := fun x ↦ max_le zero_le_one (min_le_right _ _)
  have hF_zero : ∀ {x}, x ≤ 0 → F x = 0 := fun hx ↦ by
    dsimp [F]; rw [min_eq_left (hx.trans zero_le_one), max_eq_left hx]
  have hF_bdd : ∃ C, ∀ x y, dist (F x) (F y) ≤ C := ⟨1, fun x y ↦ by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hF_nonneg x, hF_le1 x, hF_nonneg y, hF_le1 y]⟩
  have hF_lip : ∃ L, LipschitzWith L F := ⟨1, LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    dsimp [F]
    have hmin : |min x 1 - min y 1| ≤ |x - y| := by
      rcases le_total x 1 with hx | hx <;> rcases le_total y 1 with hy | hy
      · simp [min_eq_left hx, min_eq_left hy]
      · rw [min_eq_left hx, min_eq_right hy, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right hx, min_eq_left hy, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · simp [min_eq_right hx, min_eq_right hy]
    have hmax : |max 0 (min x 1) - max 0 (min y 1)| ≤ |min x 1 - min y 1| := by
      rcases le_total 0 (min x 1) with hx | hx <;> rcases le_total 0 (min y 1) with hy | hy
      · simp [max_eq_right hx, max_eq_right hy]
      · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx,
          abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy,
          abs_of_nonpos (by linarith)]; linarith
      · simp [max_eq_left hx, max_eq_left hy]
    exact hmax.trans hmin⟩
  have hF_cont : Continuous F := hF_lip.choose_spec.continuous
  have htend := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hconv.tendsto) F hF_bdd hF_lip
  have hzero_int : ∀ n : ℕ, 1 ≤ n →
      ∫ x, F x ∂(P.map fun ω ↦ √(n : ℝ) *
        ((pluginGse Z 2 n ω - gse p 2) / √(pluginGseVar Z 2 n ω))) = 0 := fun n hn ↦ by
    rw [integral_map (hconv.forall_aemeasurable n) hF_cont.aestronglyMeasurable]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_empProb_eq_zero_of_prob_eq_zero hlaw] with ω hω
    have h2 : empProb Z n ω 2 = 0 := hω n 2 hp2
    have hS : 0 < empCollisionSum Z 2 n ω := empCollisionSum_pos Z (by omega) hn ω
    have hc2 : empCdotcProb Z 2 n ω 2 = 0 := by rw [empCdotcProb_def, h2]; simp
    have hsum1 : empCdotcProb Z 2 n ω 0 + empCdotcProb Z 2 n ω 1 = 1 := by
      have hS_eq : empCollisionSum Z 2 n ω =
          (empProb Z n ω 0) ^ 2 + (empProb Z n ω 1) ^ 2 := by
        rw [empCollisionSum_def, tsum_fintype, Fin.sum_univ_three, h2]; ring
      rw [empCdotcProb_def, empCdotcProb_def, ← add_div, ← hS_eq, div_self hS.ne']
    have hle_log2 : pluginGse Z 2 n ω ≤ Real.log 2 := by
      rw [pluginGse_def, tsum_fintype, Fin.sum_univ_three, hc2, Real.negMulLog_zero, add_zero]
      exact binary_negMulLog_le_log_two (empCdotcProb_nonneg Z (by omega) hn ω 0)
        (empCdotcProb_nonneg Z (by omega) hn ω 1) hsum1
    have hnonpos : √(n : ℝ) * ((pluginGse Z 2 n ω - gse p 2) / √(pluginGseVar Z 2 n ω)) ≤ 0 := by
      rw [hgse_val]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle_log2) (Real.sqrt_nonneg _))
    exact hF_zero hnonpos
  have hlim_zero : ∫ x, F x ∂(gaussianReal 0 1) = 0 := by
    have h0 : Tendsto (fun n : ℕ ↦ ∫ x, F x ∂(P.map fun ω ↦ √(n : ℝ) *
        ((pluginGse Z 2 n ω - gse p 2) / √(pluginGseVar Z 2 n ω)))) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact (hzero_int n hn).symm)
    have htend' : Tendsto (fun n : ℕ ↦ ∫ x, F x ∂(P.map fun ω ↦ √(n : ℝ) *
        ((pluginGse Z 2 n ω - gse p 2) / √(pluginGseVar Z 2 n ω)))) atTop
        (𝓝 (∫ x, F x ∂(gaussianReal 0 1))) := by
      simpa only [ProbabilityMeasure.coe_mk, Measure.map_id] using htend
    exact tendsto_nhds_unique htend' h0
  have hpos_int : 0 < ∫ x, F x ∂(gaussianReal 0 1) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul]
    have hF_int : Integrable (fun x ↦ gaussianPDFReal 0 1 x * F x) volume := by
      have hpdf : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
      refine hpdf.mono'
        ((measurable_gaussianPDFReal 0 1).mul hF_cont.measurable).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x),
        abs_of_nonneg (hF_nonneg x)]
      exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 x) (hF_le1 x)
    have hge_set : ∫ x in Set.Icc (1 / 2 : ℝ) 1, gaussianPDFReal 0 1 x * F x ∂volume ≤
        ∫ x, gaussianPDFReal 0 1 x * F x ∂volume :=
      setIntegral_le_integral hF_int (ae_of_all _ fun x ↦
        mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (hF_nonneg x))
    set c₀ : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-1 / 2) * (1 / 2)
    have hc₀_pos : 0 < c₀ := by positivity
    have hlb : ∫ _x in Set.Icc (1 / 2 : ℝ) 1, c₀ ∂volume ≤
        ∫ x in Set.Icc (1 / 2 : ℝ) 1, gaussianPDFReal 0 1 x * F x ∂volume := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hF_int.integrableOn measurableSet_Icc fun x hx ↦ ?_
      have hFx : 1 / 2 ≤ F x := by
        dsimp [F]
        rw [min_eq_left hx.2, max_eq_right (by linarith [hx.1])]
        exact hx.1
      have hpdf : (√(2 * Real.pi))⁻¹ * Real.exp (-1 / 2) ≤ gaussianPDFReal 0 1 x := by
        rw [gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one, sub_zero]
        gcongr
        nlinarith [hx.1, hx.2]
      exact mul_le_mul hpdf hFx (by norm_num) (gaussianPDFReal_nonneg 0 1 x)
    have hvol : ∫ _x in Set.Icc (1 / 2 : ℝ) 1, c₀ ∂volume = (1 / 2) * c₀ := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
      norm_num
    linarith [hge_set, hlb, hvol, half_pos hc₀_pos]
  linarith

/-- Concrete non-vacuity witness for `thm_gse_plugin_repaired` and `cor_gse_plugin_repaired` on
the infinite-support geometric distribution `p_k = 2^{-(k+1)}` over the canonical i.i.d. product
space `Measure.infinitePi`. -/
theorem nonvacuity_witness_infinite :
    ∃ (p : PMF ℕ) (P : Measure (ℕ → ℕ)) (_ : IsProbabilityMeasure P) (Z : ℕ → (ℕ → ℕ) → ℕ)
      (P1 : Measure ℝ) (_ : IsProbabilityMeasure P1) (W1 : ℝ → ℝ)
      (P2 : Measure ℝ) (_ : IsProbabilityMeasure P2) (W2 : ℝ → ℝ),
      p.support.Infinite ∧ 0 < gseVar p 2 ∧ iIndepFun Z P ∧ (∀ i, HasLaw (Z i) p.toMeasure P) ∧
      HasLaw W1 (gaussianReal 0 (gseVar p 2).toNNReal) P1 ∧ HasLaw W2 (gaussianReal 0 1) P2 ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (pluginGse Z 2 n ω - gse p 2))
        atTop W1 (fun _ ↦ P) P1 ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) * ((pluginGse Z 2 n ω - gse p 2) / √(pluginGseVar Z 2 n ω)))
        atTop W2 (fun _ ↦ P) P2 := by
  let p : PMF ℕ := geomHalfPMF
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ p.toMeasure
  let Z : ℕ → (ℕ → ℕ) → ℕ := fun i ω ↦ ω i
  have hindep : iIndepFun Z P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (x : ℕ) ↦ x) (fun _ ↦ measurable_id)
  have hlaw : ∀ i, HasLaw (Z i) p.toMeasure P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hinf : p.support.Infinite := geomHalfPMF_infinite_support
  have hpos : 0 < gseVar p 2 := gseVar_pos_of_infinite_support p (by omega) hinf
  exact ⟨p, P, inferInstance, Z, gaussianReal 0 (gseVar p 2).toNNReal, inferInstance, id,
    gaussianReal 0 1, inferInstance, id, hinf, hpos, hindep, hlaw,
    ⟨aemeasurable_id, Measure.map_id⟩, ⟨aemeasurable_id, Measure.map_id⟩,
    thm_gse_plugin_repaired p (by omega) hindep hlaw ⟨aemeasurable_id, Measure.map_id⟩,
    cor_gse_plugin_repaired p hinf (by omega) hindep hlaw ⟨aemeasurable_id, Measure.map_id⟩⟩

/-- Concrete non-vacuity witness for `cor_gse_plugin_finite_repaired` on the non-uniform binary
distribution `(2/3, 1/3)` over `Fin 2` and the canonical i.i.d. product space `Measure.infinitePi`.
-/
theorem nonvacuity_witness_finite :
    ∃ (p : PMF (Fin 2)) (P : Measure (ℕ → Fin 2)) (_ : IsProbabilityMeasure P)
      (Z : ℕ → (ℕ → Fin 2) → Fin 2) (P' : Measure ℝ) (_ : IsProbabilityMeasure P') (W : ℝ → ℝ),
      (∃ j k, 0 < prob p j ∧ 0 < prob p k ∧ prob p j ≠ prob p k) ∧ 0 < gseVar p 2 ∧
      iIndepFun Z P ∧ (∀ i, HasLaw (Z i) p.toMeasure P) ∧ HasLaw W (gaussianReal 0 1) P' ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) * ((pluginGse Z 2 n ω - gse p 2) / √(pluginGseVar Z 2 n ω)))
        atTop W (fun _ ↦ P) P' := by
  let p : PMF (Fin 2) := bernoulliTwoThirdsPMF
  let P : Measure (ℕ → Fin 2) := Measure.infinitePi fun _ : ℕ ↦ p.toMeasure
  let Z : ℕ → (ℕ → Fin 2) → Fin 2 := fun i ω ↦ ω i
  have hindep : iIndepFun Z P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (x : Fin 2) ↦ x) (fun _ ↦ measurable_id)
  have hlaw : ∀ i, HasLaw (Z i) p.toMeasure P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hnonunif : ∃ j k, 0 < prob p j ∧ 0 < prob p k ∧ prob p j ≠ prob p k := by
    have h0 : prob p 0 = 2 / 3 := by
      rw [prob_def]; change (ENNReal.ofReal (2 / 3)).toReal = 2 / 3
      exact ENNReal.toReal_ofReal (by norm_num)
    have h1 : prob p 1 = 1 / 3 := by
      rw [prob_def]
      change (if (1 : Fin 2) = 0 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)).toReal =
        1 / 3
      simp
    exact ⟨0, 1, by rw [h0]; norm_num, by rw [h1]; norm_num, by rw [h0, h1]; norm_num⟩
  have hpos : 0 < gseVar p 2 := (gseVar_pos_iff p (by omega)).mpr hnonunif
  exact ⟨p, P, inferInstance, Z, gaussianReal 0 1, inferInstance, id, hnonunif, hpos,
    hindep, hlaw, ⟨aemeasurable_id, Measure.map_id⟩,
    cor_gse_plugin_finite_repaired p hnonunif (by omega) hindep hlaw
      ⟨aemeasurable_id, Measure.map_id⟩⟩

end

end Papers.arxiv_2205_01022
