module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao
   Liu, Wei Shao, "Mutual Information Learned Classifiers: an Information-theoretic Viewpoint of
   Training Deep Learning Classification Systems", arXiv:2210.01000 (v1),
   https://arxiv.org/abs/2210.01000. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01000.BinaryGaussianModel
public import Papers.arxiv_2210_01000.ConcentrationAndCovering
public import Papers.arxiv_2210_01000.ErrorProbabilityBounds
public import Papers.arxiv_2210_01000.SampleComplexity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Conditional
import TauCeti.Probability.Independence.Conditional

/-!
# Errata Counterexamples and Domain Non-Vacuity Witnesses

Explicit counterexamples on genuine carriers satisfying every standing and local assumption of
Yi, Zhang, Chen, Liu, and Shao (2022), *Mutual Information Learned Classifiers: an
Information-theoretic Viewpoint of Training Deep Learning Classification Systems*
(`arXiv:2210.01000v1`), together with non-trivial multi-class and randomized-Markov witnesses.
All proofs use only standard Lean axioms.

## Main declarations

- Multi-class error-probability erratum & witness:
  - `exists_errorProb_multiclass_paper_bound_false`: explicit 17-class continuous-discrete
    product model (`P.fst ≪ volume`) and deterministic Markov classifier refuting the paper's
    multi-class error probability lower bound (`\label{Thm:ErrorProbabilityMI_Bounds}`).
  - `exists_errorProb_multiclass_nontrivial_witness`: 3-class continuous-discrete witness
    (`P.fst ≪ volume`) establishing `0 < LB < errorProb` for
    `errorProb_ge_of_classifier_multiclass` and `errorProb_ge_of_markov_multiclass`.
- Subspace covering number erratum:
  - `exists_subspace_covering_paper_bound_false`: explicit `d = 1` unit ball with radius
    `r = 4 > 2 c √d` refuting the unguarded covering bound `(2 c √d / r)^d`
    (`\label{Lem:SubspaceCoveringNumber}`).
- Sample complexity errata:
  - `counterexample_sampleComplexity_missing_margin`: compact unit-ball counterexample (`1 ≤ n`,
    `2 ≤ C`, `P_sharp < 1`, `μ.fst ≪ volume`) showing the necessity of effective margin positivity
    in `\label{Thm:SampleComplexity4EmpiricalEst}`.
  - `counterexample_sampleComplexity_log_factor`: compact unit-ball counterexample (`1 ≤ n`,
    `2 ≤ C`, `P_sharp < 1`, `μ.fst ≪ volume`) with strictly positive effective margin
    (`margin = 1 / 32`) showing the necessity of replacing `log(1 / ε)` by `log(4 / ε)` in
    `\label{Thm:SampleComplexity4EmpiricalEst}`.
- Randomized Markov-chain witness for binary Gaussian classification:
  - `exists_binaryGaussian_randomized_markov_witness`: instantiates
    `binaryGaussian_errorProb_ge_closedForm` on a genuinely randomized classifier (not a.e.-equal
    to any deterministic function of `X`) for `\label{Corola:ErrorProbabilityBound}`.

## Source correspondence

In `00_MIC.tex` (`arXiv:2210.01000v1`):
- `\label{Thm:ErrorProbabilityMI_Bounds}` (lines 945–953) & Appendix A4 (line 1671):
  `exists_errorProb_multiclass_paper_bound_false`,
  `exists_errorProb_multiclass_nontrivial_witness`.
- `\label{Lem:SubspaceCoveringNumber}` (line 1124):
  `exists_subspace_covering_paper_bound_false`.
- `\label{Thm:SampleComplexity4EmpiricalEst}` (lines 1129–1145) & Appendix A7 (lines 1941–1959):
  `counterexample_sampleComplexity_missing_margin`,
  `counterexample_sampleComplexity_log_factor`.
- `\label{Corola:ErrorProbabilityBound}` (lines 1319–1326):
  `exists_binaryGaussian_randomized_markov_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2210_01000

section SharedHelpers

private def witnessEmbed1D (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

private lemma measurable_witnessEmbed1D : Measurable witnessEmbed1D :=
  (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp (Measurable.of_eval fun _ ↦ measurable_id)

private def unitIntervalMeasure : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).map witnessEmbed1D

private lemma isProbabilityMeasure_unitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  exact ⟨by
    rw [unitIntervalMeasure, Measure.map_apply measurable_witnessEmbed1D MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

private def witnessCoinMeasure : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

private lemma isProbabilityMeasure_witnessCoinMeasure :
    IsProbabilityMeasure witnessCoinMeasure :=
  ⟨by simp [witnessCoinMeasure, ENNReal.inv_two_add_inv_two]⟩

private def witnessProdMeasure : Measure (EuclideanSpace ℝ (Fin 1) × Fin 2) :=
  unitIntervalMeasure.prod witnessCoinMeasure

private lemma isProbabilityMeasure_witnessProdMeasure :
    IsProbabilityMeasure witnessProdMeasure := by
  have := isProbabilityMeasure_unitIntervalMeasure
  have := isProbabilityMeasure_witnessCoinMeasure
  exact Measure.prod.instIsProbabilityMeasure _ _

private lemma unitIntervalMeasure_absolutelyContinuous :
    unitIntervalMeasure ≪ (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
  have hmp : MeasurePreserving witnessEmbed1D volume
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp
      ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
        (MeasurableEquiv.funUnique (Fin 1) ℝ))
  refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
  rw [unitIntervalMeasure, Measure.map_apply measurable_witnessEmbed1D hs,
    Measure.restrict_apply (measurable_witnessEmbed1D hs)]
  have hpre : (volume : Measure ℝ) (witnessEmbed1D ⁻¹' s) = 0 := by
    rw [← Measure.map_apply measurable_witnessEmbed1D hs, hmp.map_eq]; exact hvol
  exact measure_mono_null Set.inter_subset_left hpre

private lemma fst_witnessProdMeasure_absolutelyContinuous :
    witnessProdMeasure.fst ≪ (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
  have := isProbabilityMeasure_witnessCoinMeasure
  rw [witnessProdMeasure, Measure.fst_prod]
  exact unitIntervalMeasure_absolutelyContinuous

private lemma integral_witnessProdMeasure_snd (g : Fin 2 → ℝ) :
    ∫ p : EuclideanSpace ℝ (Fin 1) × Fin 2, g p.2 ∂witnessProdMeasure =
      (1 / 2 : ℝ) * g 0 + (1 / 2 : ℝ) * g 1 := by
  have := isProbabilityMeasure_unitIntervalMeasure
  have := isProbabilityMeasure_witnessCoinMeasure
  have := isProbabilityMeasure_witnessProdMeasure
  have hg_int : Integrable (fun p : EuclideanSpace ℝ (Fin 1) × Fin 2 ↦ g p.2)
      witnessProdMeasure :=
    Integrable.of_bound ((measurable_of_countable g).comp measurable_snd).aestronglyMeasurable
      (max |g 0| |g 1|) (ae_of_all _ fun ⟨_, y⟩ ↦ by rw [Real.norm_eq_abs]; fin_cases y <;> simp)
  rw [witnessProdMeasure, integral_prod_symm _ hg_int]
  simp_rw [integral_const, probReal_univ, one_smul]
  have hg_coin : Integrable g witnessCoinMeasure :=
    Integrable.of_bound (measurable_of_countable g).aestronglyMeasurable (max |g 0| |g 1|)
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; fin_cases y <;> simp)
  rw [witnessCoinMeasure, integral_add_measure (hg_coin.mono_measure (Measure.le_add_right le_rfl))
    (hg_coin.mono_measure (Measure.le_add_left le_rfl)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]

private lemma integral_witnessProdMeasure_Icc {f : EuclideanSpace ℝ (Fin 1) × Fin 2 → ℝ}
    (hf : Measurable f) {a b : ℝ} (hab : ∀ p, f p ∈ Set.Icc a b) :
    ∫ p, f p ∂witnessProdMeasure ∈ Set.Icc a b := by
  have := isProbabilityMeasure_witnessProdMeasure
  have hf_int : Integrable f witnessProdMeasure :=
    Integrable.of_bound hf.aestronglyMeasurable (|a| + |b|) (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hab p).1, neg_abs_le a, abs_nonneg b],
        by linarith [(hab p).2, le_abs_self b, abs_nonneg a]⟩)
  have h_lo := integral_mono (integrable_const a) hf_int (fun p ↦ (hab p).1)
  have h_hi := integral_mono hf_int (integrable_const b) (fun p ↦ (hab p).2)
  rw [integral_const, probReal_univ, one_smul] at h_lo h_hi
  exact ⟨h_lo, h_hi⟩

private lemma abs_coord_le_one_closedBall {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) : |x 0| ≤ 1 := by
  calc
    |x 0| = ‖x 0‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖x‖ := PiLp.norm_apply_le x 0
    _ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx

private lemma mem_closedBall_witnessEmbed1D {t : ℝ} (ht : |t| ≤ 1) :
    witnessEmbed1D t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  simpa [witnessEmbed1D, Real.sqrt_sq_eq_abs] using ht

private lemma iInf_closedBall_eq {f : EuclideanSpace ℝ (Fin 1) → ℝ} {c : ℝ}
    (h_lb : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, c ≤ f x)
    {x₀ : EuclideanSpace ℝ (Fin 1)}
    (hx₀ : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
    (h_ub : f x₀ ≤ c) :
    (⨅ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, f x.1) = c := by
  have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  have h_bdd : BddBelow (Set.range fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
      f x.1) := by
    refine ⟨c, ?_⟩; rintro _ ⟨x, rfl⟩; exact h_lb x.1 x.2
  exact le_antisymm ((ciInf_le h_bdd ⟨x₀, hx₀⟩).trans h_ub) (le_ciInf fun x ↦ h_lb x.1 x.2)

private lemma iInf_closedBall_mem_Icc {f : EuclideanSpace ℝ (Fin 1) → ℝ} {a b : ℝ}
    (ha : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, a ≤ f x)
    (hb : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, f x ≤ b) :
    (⨅ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, f x.1) ∈ Set.Icc a b := by
  have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  have h_bdd : BddBelow (Set.range fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
      f x.1) := by
    refine ⟨a, ?_⟩; rintro _ ⟨x, rfl⟩; exact ha x.1 x.2
  exact ⟨le_ciInf fun x ↦ ha x.1 x.2,
    (ciInf_le h_bdd ⟨0, Metric.mem_closedBall_self zero_le_one⟩).trans
      (hb 0 (Metric.mem_closedBall_self zero_le_one))⟩

private def witnessBinModel (c : ℝ) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (y : Fin 2) (x v : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 / 2 + (if y = 0 then (1 : ℝ) else -1) * c * f x * v 0

private lemma witnessBinModel_sum_eq_one (c : ℝ) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 1)) : ∑ y : Fin 2, witnessBinModel c f y x v = 1 := by
  simp [witnessBinModel, Fin.sum_univ_two]; ring

private lemma witnessBinModel_measurable (c : ℝ) {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : Measurable f) (y : Fin 2) (v : EuclideanSpace ℝ (Fin 1)) :
    Measurable (fun x ↦ witnessBinModel c f y x v) :=
  measurable_const.add ((hf.const_mul _).mul_const _)

private lemma witnessBinModel_mem_Icc {c P_sharp : ℝ} (hc : 0 ≤ c) (hlo : P_sharp ≤ 1 / 2 - c)
    (hhi : 1 / 2 + c ≤ 1) {f : EuclideanSpace ℝ (Fin 1) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (y : Fin 2) (x : EuclideanSpace ℝ (Fin 1))
    {v : EuclideanSpace ℝ (Fin 1)} (hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    witnessBinModel c f y x v ∈ Set.Icc P_sharp 1 := by
  have hs : |(if y = 0 then (1 : ℝ) else -1)| = 1 := by fin_cases y <;> norm_num
  have h1 : |(if y = 0 then (1 : ℝ) else -1) * c * f x * v 0| ≤ c := by
    rw [abs_mul, abs_mul, abs_mul, hs, abs_of_nonneg hc]
    calc
      1 * c * |f x| * |v 0| ≤ 1 * c * 1 * 1 := by
        gcongr; exacts [hf x, abs_coord_le_one_closedBall hv]
      _ = c := by ring
  obtain ⟨ha, hb⟩ := abs_le.1 h1
  exact ⟨by dsimp [witnessBinModel]; linarith, by dsimp [witnessBinModel]; linarith⟩

private lemma witnessBinModel_lip {c : ℝ} (hc : 0 ≤ c) {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (y : Fin 2) (x v₁ v₂ : EuclideanSpace ℝ (Fin 1)) :
    |witnessBinModel c f y x v₁ - witnessBinModel c f y x v₂| ≤ c * ‖v₁ - v₂‖ := by
  have hs : |(if y = 0 then (1 : ℝ) else -1)| = 1 := by fin_cases y <;> norm_num
  have hd : witnessBinModel c f y x v₁ - witnessBinModel c f y x v₂ =
      (if y = 0 then (1 : ℝ) else -1) * c * f x * (v₁ 0 - v₂ 0) := by
    dsimp [witnessBinModel]; ring
  rw [hd, abs_mul, abs_mul, abs_mul, hs, abs_of_nonneg hc, one_mul]
  have hcoord : |v₁ 0 - v₂ 0| ≤ ‖v₁ - v₂‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (v₁ - v₂) 0
  calc
    c * |f x| * |v₁ 0 - v₂ 0| ≤ c * 1 * |v₁ 0 - v₂ 0| := by gcongr; exact hf x
    _ ≤ c * ‖v₁ - v₂‖ := by rw [mul_one]; gcongr

private lemma iInf_witnessBinModel_pop {c : ℝ} (hc_pos : 0 < c) (hc_lt : c < 1 / 2) :
    (⨅ v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      ∫ p : EuclideanSpace ℝ (Fin 1) × Fin 2,
        -Real.log (witnessBinModel c (fun _ ↦ 1) p.2 0 v.1) ∂witnessProdMeasure) =
      -(1 / 2) * Real.log (1 / 4) := by
  refine iInf_closedBall_eq
    (f := fun v ↦ ∫ p : EuclideanSpace ℝ (Fin 1) × Fin 2,
      -Real.log (witnessBinModel c (fun _ ↦ 1) p.2 0 v) ∂witnessProdMeasure)
    (fun v hv ↦ ?_) (Metric.mem_closedBall_self zero_le_one) ?_
  · rw [integral_witnessProdMeasure_snd
      (fun y : Fin 2 ↦ -Real.log (witnessBinModel c (fun _ ↦ 1) y 0 v))]
    have hbd := abs_le.1 (abs_coord_le_one_closedBall hv)
    have hp1 : 0 < 1 / 2 + 1 * c * 1 * v 0 := by nlinarith
    have hp2 : 0 < 1 / 2 + (-1 : ℝ) * c * 1 * v 0 := by nlinarith
    have hlog : Real.log (1 / 2 + 1 * c * 1 * v 0) +
        Real.log (1 / 2 + (-1 : ℝ) * c * 1 * v 0) ≤ Real.log (1 / 4) := by
      rw [← Real.log_mul hp1.ne' hp2.ne']
      exact Real.log_le_log (mul_pos hp1 hp2) (by nlinarith [sq_nonneg (c * v 0)])
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [witnessBinModel, ↓reduceIte, h10]
    linarith
  · rw [integral_witnessProdMeasure_snd
      (fun y : Fin 2 ↦ -Real.log (witnessBinModel c (fun _ ↦ 1) y 0 0))]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [witnessBinModel, ↓reduceIte, h10, PiLp.zero_apply, mul_zero, add_zero]
    have h14 : Real.log (1 / 4 : ℝ) = 2 * Real.log (1 / 2) := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith

end SharedHelpers

/-! ### 1. Multi-Class Error Probability Erratum and Witness -/

section MulticlassErrorProbability

private def skewedPMF17 : PMF (Fin 17) :=
  PMF.ofFintype (fun y : Fin 17 ↦ if y = 0 then (1 / 2 : ℝ≥0∞) else (1 / 32 : ℝ≥0∞)) (by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 17))]
    simp only [↓reduceIte]
    rw [Finset.sum_congr (g := fun _ ↦ (1 / 32 : ℝ≥0∞)) rfl
        fun y hy ↦ by simp [(Finset.mem_erase.mp hy).1],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, Fintype.card_fin]
    norm_num [nsmul_eq_mul]
    rw [show (16 : ℝ≥0∞) * (32 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ by
      rw [show (32 : ℝ≥0∞) = 16 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
        (Or.inl (by norm_num)), ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]]
    exact ENNReal.inv_two_add_inv_two)

private lemma skewedPMF17_entropy :
    InformationTheory.pmfShannonEntropyReal skewedPMF17 = 3 * Real.log 2 := by
  rw [InformationTheory.pmfShannonEntropyReal_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  have h0 : Real.negMulLog (skewedPMF17 0).toReal = (1 / 2 : ℝ) * Real.log 2 := by
    simp only [skewedPMF17, PMF.ofFintype_apply, ↓reduceIte, one_div, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, Real.negMulLog, Real.log_inv]
    ring
  have hrest : ∀ y ∈ Finset.univ.erase (0 : Fin 17),
      Real.negMulLog (skewedPMF17 y).toReal = (5 / 32 : ℝ) * Real.log 2 := fun y hy ↦ by
    have hne : y ≠ 0 := (Finset.mem_erase.mp hy).1
    simp only [skewedPMF17, PMF.ofFintype_apply, hne, ↓reduceIte, one_div, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, Real.negMulLog]
    rw [show (32 : ℝ)⁻¹ = (2 : ℝ) ^ (-5 : ℤ) by norm_num, Real.log_zpow]
    push_cast; ring
  rw [h0, Finset.sum_congr rfl hrest, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
  norm_num [nsmul_eq_mul]; ring

/-- Explicit 17-class continuous-discrete product model (`P.fst ≪ volume`) and constant
deterministic Markov classifier for which the unguarded multi-class lower bound strictly exceeds
the true error probability `1 / 2`. -/
theorem exists_errorProb_multiclass_paper_bound_false :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 1) × Fin 17)) (_ : IsProbabilityMeasure P)
      (f : EuclideanSpace ℝ (Fin 1) → Fin 17),
      P.fst ≪ volume ∧
      Measurable f ∧
      @CondIndepFun _ (MeasurableSpace.comap Prod.fst inferInstance) _ _
        measurable_fst.comap_le _ _ _ _ Prod.snd (f ∘ Prod.fst) P _ ∧
      errorProb Prod.snd (f ∘ Prod.fst) P = 1 / 2 ∧
      errorProb Prod.snd (f ∘ Prod.fst) P <
        max 0 ((2 + InformationTheory.shannonEntropyRVReal Prod.snd P -
          (InformationTheory.mutualInfoRV Prod.fst Prod.snd P).toReal -
          Real.sqrt ((InformationTheory.shannonEntropyRVReal Prod.snd P -
            (InformationTheory.mutualInfoRV Prod.fst Prod.snd P).toReal - 2) ^ 2 + 4)) / 4) := by
  have := isProbabilityMeasure_unitIntervalMeasure
  let P : Measure (EuclideanSpace ℝ (Fin 1) × Fin 17) :=
    unitIntervalMeasure.prod skewedPMF17.toMeasure
  have hP : IsProbabilityMeasure P := Measure.prod.instIsProbabilityMeasure _ _
  have hPfst : P.fst ≪ volume := by
    rw [show P.fst = unitIntervalMeasure from Measure.fst_prod]
    exact unitIntervalMeasure_absolutelyContinuous
  let f : EuclideanSpace ℝ (Fin 1) → Fin 17 := fun _ ↦ 0
  have hmi : InformationTheory.mutualInfoRV Prod.fst Prod.snd P = 0 := by
    rw [InformationTheory.mutualInfoRV_def,
      show (fun p : EuclideanSpace ℝ (Fin 1) × Fin 17 ↦ (p.1, p.2)) = id from rfl,
      Measure.map_id, InformationTheory.mutualInfo_prod]
  have hH : InformationTheory.shannonEntropyRVReal Prod.snd P = 3 * Real.log 2 := by
    rw [InformationTheory.shannonEntropyRVReal_def,
      show P.map Prod.snd = skewedPMF17.toMeasure from Measure.snd_prod,
      InformationTheory.shannonEntropyReal_toMeasure, skewedPMF17_entropy]
  have herr : errorProb Prod.snd (f ∘ Prod.fst) P = 1 / 2 := by
    rw [errorProb_def]
    have hset : ({p : EuclideanSpace ℝ (Fin 1) × Fin 17 | p.2 ≠ (f ∘ Prod.fst) p} :
        Set (EuclideanSpace ℝ (Fin 1) × Fin 17)) = Prod.snd ⁻¹' ({0}ᶜ : Set (Fin 17)) := by
      ext ⟨x, y⟩; simp [f]
    rw [hset, Measure.real, ← Measure.map_apply measurable_snd (measurableSet_singleton 0).compl,
      show P.map Prod.snd = skewedPMF17.toMeasure from Measure.snd_prod,
      prob_compl_eq_one_sub (measurableSet_singleton (0 : Fin 17)),
      PMF.toMeasure_apply_singleton _ 0 (measurableSet_singleton 0)]
    simp only [skewedPMF17, PMF.ofFintype_apply, ↓reduceIte]
    rw [ENNReal.toReal_sub_of_le (by norm_num) ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, ENNReal.toReal_div, ENNReal.toReal_ofNat]
    norm_num
  have hmarkov : @CondIndepFun _ (MeasurableSpace.comap Prod.fst inferInstance) _ _
      measurable_fst.comap_le _ _ _ _ Prod.snd (f ∘ Prod.fst) P inferInstance := by
    change CondIndepFun (MeasurableSpace.comap Prod.fst inferInstance) measurable_fst.comap_le
      Prod.snd (fun _ ↦ (0 : Fin 17)) P
    exact ProbabilityTheory.condIndepFun_const_right Prod.snd (0 : Fin 17)
  refine ⟨P, hP, f, hPfst, measurable_const, hmarkov, herr, ?_⟩
  rw [hH, hmi, ENNReal.toReal_zero, herr]
  simp only [sub_zero]
  refine lt_max_of_lt_right ?_
  have hu : (2 : ℝ) < 3 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsqrt : Real.sqrt ((3 * Real.log 2 - 2) ^ 2 + 4) < 3 * Real.log 2 := by
    refine (Real.sqrt_lt' (by linarith)).mpr ?_
    nlinarith
  linarith

/-- Non-trivial 3-class continuous-discrete witness (`P.fst ≪ volume`) showing that the
Fano-repaired multi-class lower bound lies strictly between `0` and the true error probability
`2 / 3`. -/
theorem exists_errorProb_multiclass_nontrivial_witness :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 1) × Fin 3)) (_ : IsProbabilityMeasure P)
      (f : EuclideanSpace ℝ (Fin 1) → Fin 3),
      P.fst ≪ volume ∧
      Measurable f ∧
      @CondIndepFun _ (MeasurableSpace.comap Prod.fst inferInstance) _ _
        measurable_fst.comap_le _ _ _ _ Prod.snd (f ∘ Prod.fst) P _ ∧
      errorProb Prod.snd (f ∘ Prod.fst) P = 2 / 3 ∧
      0 < max 0 ((2 + Real.log ((Fintype.card (Fin 3) : ℝ) - 1) -
        Real.sqrt ((2 + Real.log ((Fintype.card (Fin 3) : ℝ) - 1)) ^ 2 -
          8 * (InformationTheory.shannonEntropyRVReal Prod.snd P -
            (InformationTheory.mutualInfoRV Prod.fst Prod.snd P).toReal - 2⁻¹))) / 4) ∧
      max 0 ((2 + Real.log ((Fintype.card (Fin 3) : ℝ) - 1) -
        Real.sqrt ((2 + Real.log ((Fintype.card (Fin 3) : ℝ) - 1)) ^ 2 -
          8 * (InformationTheory.shannonEntropyRVReal Prod.snd P -
            (InformationTheory.mutualInfoRV Prod.fst Prod.snd P).toReal - 2⁻¹))) / 4) <
        errorProb Prod.snd (f ∘ Prod.fst) P := by
  have := isProbabilityMeasure_unitIntervalMeasure
  let P : Measure (EuclideanSpace ℝ (Fin 1) × Fin 3) :=
    unitIntervalMeasure.prod (PMF.uniformFintype (Fin 3)).toMeasure
  have hP : IsProbabilityMeasure P := Measure.prod.instIsProbabilityMeasure _ _
  have hPfst : P.fst ≪ volume := by
    rw [show P.fst = unitIntervalMeasure from Measure.fst_prod]
    exact unitIntervalMeasure_absolutelyContinuous
  let f : EuclideanSpace ℝ (Fin 1) → Fin 3 := fun _ ↦ 0
  have hmi : InformationTheory.mutualInfoRV Prod.fst Prod.snd P = 0 := by
    rw [InformationTheory.mutualInfoRV_def,
      show (fun p : EuclideanSpace ℝ (Fin 1) × Fin 3 ↦ (p.1, p.2)) = id from rfl,
      Measure.map_id, InformationTheory.mutualInfo_prod]
  have hH : InformationTheory.shannonEntropyRVReal Prod.snd P = Real.log 3 := by
    rw [InformationTheory.shannonEntropyRVReal_def,
      show P.map Prod.snd = (PMF.uniformFintype (Fin 3)).toMeasure from Measure.snd_prod,
      InformationTheory.shannonEntropyReal_toMeasure]
    have hlog := (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff
      (PMF.uniformFintype (Fin 3))).2 rfl
    simpa [Fintype.card_fin] using hlog
  have herr : errorProb Prod.snd (f ∘ Prod.fst) P = 2 / 3 := by
    rw [errorProb_def]
    have hset : ({p : EuclideanSpace ℝ (Fin 1) × Fin 3 | p.2 ≠ (f ∘ Prod.fst) p} :
        Set (EuclideanSpace ℝ (Fin 1) × Fin 3)) = Prod.snd ⁻¹' ({0}ᶜ : Set (Fin 3)) := by
      ext ⟨x, y⟩; simp [f]
    rw [hset, Measure.real, ← Measure.map_apply measurable_snd (measurableSet_singleton 0).compl,
      show P.map Prod.snd = (PMF.uniformFintype (Fin 3)).toMeasure from Measure.snd_prod,
      prob_compl_eq_one_sub (measurableSet_singleton (0 : Fin 3)),
      PMF.toMeasure_apply_singleton _ 0 (measurableSet_singleton 0)]
    simp only [PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_ofNat]
    have hle : (3 : ℝ≥0∞)⁻¹ ≤ 1 := by
      rw [← one_div]; exact ENNReal.div_le_of_le_mul (by norm_num)
    rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hmarkov : @CondIndepFun _ (MeasurableSpace.comap Prod.fst inferInstance) _ _
      measurable_fst.comap_le _ _ _ _ Prod.snd (f ∘ Prod.fst) P inferInstance := by
    change CondIndepFun (MeasurableSpace.comap Prod.fst inferInstance) measurable_fst.comap_le
      Prod.snd (fun _ ↦ (0 : Fin 3)) P
    exact ProbabilityTheory.condIndepFun_const_right Prod.snd (0 : Fin 3)
  refine ⟨P, hP, f, hPfst, measurable_const, hmarkov, herr, ?_, ?_⟩
  · rw [hH, hmi, ENNReal.toReal_zero, sub_zero]
    simp only [Fintype.card_fin, Nat.cast_ofNat, show (3 : ℝ) - 1 = 2 by norm_num]
    refine lt_max_of_lt_right ?_
    have hlog3_gt : (1 : ℝ) < Real.log 3 :=
      (Real.lt_log_iff_exp_lt (by norm_num)).2 Real.exp_one_lt_three
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hsqrt_lt : Real.sqrt ((2 + Real.log 2) ^ 2 - 8 * (Real.log 3 - 2⁻¹)) < 2 + Real.log 2 :=
      (Real.sqrt_lt' (by linarith)).mpr (by linarith)
    linarith
  · rw [hH, hmi, ENNReal.toReal_zero, sub_zero, herr]
    simp only [Fintype.card_fin, Nat.cast_ofNat, show (3 : ℝ) - 1 = 2 by norm_num]
    refine max_lt (by norm_num) ?_
    have hlog3_lt : Real.log 3 < 4 / 3 := by
      have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hpow : (3 : ℝ) ^ 3 < Real.exp 4 := by
        rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        have h1 : (2.7182818283 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
          pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        linarith [show (3 : ℝ) ^ 3 < (2.7182818283 : ℝ) ^ 4 by norm_num]
      have hlog := (Real.log_lt_iff_lt_exp (by positivity)).2 hpow
      rw [Real.log_pow] at hlog; push_cast at hlog; linarith
    have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
    have hsqrt_gt : (1 / 2 : ℝ) < Real.sqrt ((2 + Real.log 2) ^ 2 - 8 * (Real.log 3 - 2⁻¹)) := by
      refine (Real.lt_sqrt (by norm_num)).mpr ?_
      nlinarith
    linarith

end MulticlassErrorProbability

/-! ### 2. Subspace Covering Number Erratum -/

section SubspaceCoveringErratum

/-- Explicit one-dimensional unit ball with radius `r = 4 > 2 c √d` refuting the unguarded
subspace covering bound `N(r, A) ≤ (2 c √d / r)^d` for `Metric.externalCoveringNumber`,
`Metric.coveringNumber`, and finite closed-ball covers when `r > 2 c √d`. -/
theorem exists_subspace_covering_paper_bound_false :
    ∃ (m d : ℕ) (A : Set (EuclideanSpace ℝ (Fin m)))
      (V : Submodule ℝ (EuclideanSpace ℝ (Fin m))) (c r : ℝ) (hr : 0 < r),
      1 ≤ d ∧
      Module.finrank ℝ V = d ∧
      A ⊆ (V : Set (EuclideanSpace ℝ (Fin m))) ∧
      A.Nonempty ∧
      0 < c ∧
      (∀ a ∈ A, ‖a‖ ≤ c) ∧
      (∃ a ∈ A, ‖a‖ = c) ∧
      ENNReal.ofReal ((2 * c * Real.sqrt d / r) ^ d) <
        (Metric.externalCoveringNumber ⟨r, hr.le⟩ A : ℝ≥0∞) ∧
      ENNReal.ofReal ((2 * c * Real.sqrt d / r) ^ d) <
        (Metric.coveringNumber ⟨r, hr.le⟩ A : ℝ≥0∞) ∧
      ∀ centers : Finset (EuclideanSpace ℝ (Fin m)),
        A ⊆ (⋃ z ∈ centers, Metric.closedBall z r) →
        (2 * c * Real.sqrt d / r) ^ d < (centers.card : ℝ) := by
  have hA_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  refine ⟨1, 1, Metric.closedBall 0 1, ⊤, 1, 4, by norm_num, le_rfl, ?_, Set.subset_univ _,
    hA_ne, one_pos, fun a ha ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using ha,
    ⟨witnessEmbed1D 1, mem_closedBall_witnessEmbed1D (by norm_num), by
      rw [EuclideanSpace.norm_eq]; simp [witnessEmbed1D]⟩, ?_, ?_, ?_⟩
  · rw [finrank_top, finrank_euclideanSpace_fin]
  · have hpos : (0 : ℕ∞) < Metric.externalCoveringNumber ⟨4, by norm_num⟩
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
      Metric.externalCoveringNumber_pos_iff.2 hA_ne
    have hge1 : (1 : ℝ≥0∞) ≤
        (Metric.externalCoveringNumber ⟨4, by norm_num⟩
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) : ℝ≥0∞) := by
      exact_mod_cast Order.one_le_iff_pos.2 hpos
    have hlt : ENNReal.ofReal ((2 * (1 : ℝ) * Real.sqrt ((1 : ℕ) : ℝ) / 4) ^ 1) < 1 := by
      rw [Nat.cast_one, Real.sqrt_one, pow_one,
        show (2 * (1 : ℝ) * 1 / 4) = 1 / 2 by norm_num, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
    exact hlt.trans_le hge1
  · have hpos : (0 : ℕ∞) < Metric.coveringNumber ⟨4, by norm_num⟩
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
      Metric.coveringNumber_pos_iff.2 hA_ne
    have hge1 : (1 : ℝ≥0∞) ≤
        (Metric.coveringNumber ⟨4, by norm_num⟩
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) : ℝ≥0∞) := by
      exact_mod_cast Order.one_le_iff_pos.2 hpos
    have hlt : ENNReal.ofReal ((2 * (1 : ℝ) * Real.sqrt ((1 : ℕ) : ℝ) / 4) ^ 1) < 1 := by
      rw [Nat.cast_one, Real.sqrt_one, pow_one,
        show (2 * (1 : ℝ) * 1 / 4) = 1 / 2 by norm_num, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
    exact hlt.trans_le hge1
  · intro centers hcov
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ ⋃ z ∈ centers, Metric.closedBall z 4 :=
      hcov (Metric.mem_closedBall_self zero_le_one)
    rcases Set.mem_iUnion₂.1 h0 with ⟨z, hz, _⟩
    have hcard : (1 : ℝ) ≤ (centers.card : ℝ) := by
      exact_mod_cast Finset.one_le_card.2 ⟨z, hz⟩
    norm_num; linarith

end SubspaceCoveringErratum

/-! ### 3. Sample Complexity Errata Counterexamples -/

section SampleComplexityErrata

/-- Counterexample on compact unit balls and normalized Lipschitz probability models (`1 ≤ n`,
`2 ≤ C`, `P_sharp < 1`, `μ.fst ≪ volume`) showing that the sample complexity inequality fails
without positivity of the effective margin. -/
theorem counterexample_sampleComplexity_missing_margin :
    ∃ (n C m' m N : ℕ) (_ : 1 ≤ n) (_ : 2 ≤ C) (_ : 1 ≤ m') (_ : 1 ≤ m) (_ : 1 ≤ N)
      (Γ : Set (EuclideanSpace ℝ (Fin m'))) (Θ : Set (EuclideanSpace ℝ (Fin m)))
      (_ : IsCompact Γ) (_ : IsCompact Θ) (_ : Γ.Nonempty) (_ : Θ.Nonempty)
      (M_γ M_θ : ℝ) (_ : 0 < M_γ) (_ : 0 < M_θ)
      (_ : ∀ γ ∈ Γ, ‖γ‖ ≤ M_γ) (_ : ∀ θ ∈ Θ, ‖θ‖ ≤ M_θ)
      (Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ)
      (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
      (_ : ∀ y : Fin C, ∀ θ ∈ Θ, Measurable (fun x ↦ Q_YX y x θ))
      (P_sharp : ℝ) (_ : 0 < P_sharp) (_ : P_sharp < 1)
      (_ : ∀ y : Fin C, ∀ γ ∈ Γ, Q_Y y γ ∈ Set.Icc P_sharp 1)
      (_ : ∀ x, ∀ y : Fin C, ∀ θ ∈ Θ, Q_YX y x θ ∈ Set.Icc P_sharp 1)
      (L_γ L_θ : ℝ) (_ : 0 < L_γ) (_ : 0 < L_θ)
      (_ : ∀ y : Fin C, ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, |Q_Y y γ₁ - Q_Y y γ₂| ≤ L_γ * ‖γ₁ - γ₂‖)
      (_ : ∀ x, ∀ y : Fin C, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, |Q_YX y x θ₁ - Q_YX y x θ₂| ≤ L_θ * ‖θ₁ - θ₂‖)
      (μ : Measure (EuclideanSpace ℝ (Fin n) × Fin C)) (_ : IsProbabilityMeasure μ)
      (_ : μ.fst ≪ volume)
      (ε δ : ℝ) (_ : 0 < ε) (_ : ε ≤ 1) (_ : 0 < δ),
      (∀ x θ, ∑ y' : Fin C, Q_YX y' x θ = 1) ∧
      (∀ γ, ∑ y' : Fin C, Q_Y y' γ = 1) ∧
      2 * Real.log (1 / ε) * (P_sharp * Real.log P_sharp) ^ 2 /
        (δ * P_sharp -
          (4 : ℝ) ^ ((1 + (m' : ℝ)) / m') * L_γ * M_γ * Real.sqrt m' -
          (4 : ℝ) ^ ((1 + (m : ℝ)) / m) * L_θ * M_θ * Real.sqrt m) ^ 2 ≤ (N : ℝ) ∧
      (Measure.pi fun _ : Fin N ↦ μ).real
        {S | |empiricalMI Q_Y Q_YX Γ Θ S - approxMI Q_Y Q_YX Γ Θ μ| ≤ δ} < 1 - ε := by
  have := isProbabilityMeasure_witnessProdMeasure
  let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let Q_Y : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun y γ ↦ witnessBinModel (1 / 4) (fun _ ↦ 1) y 0 γ
  let Q_YX : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    witnessBinModel (1 / 16) (fun _ ↦ 1)
  have hB_cpt : IsCompact B := isCompact_closedBall 0 1
  have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hB_bdd : ∀ v ∈ B, ‖v‖ ≤ (1 : ℝ) := fun v hv ↦ by simpa [B, dist_zero_right] using hv
  have hN_paper : 2 * Real.log (1 / (1 / 2)) * ((1 / 4) * Real.log (1 / 4)) ^ 2 /
      ((1 / 10 : ℝ) * (1 / 4) -
        (4 : ℝ) ^ ((1 + ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ)) * (1 / 4) * 1 *
          Real.sqrt ((1 : ℕ) : ℝ) -
        (4 : ℝ) ^ ((1 + ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ)) * (1 / 16) * 1 *
          Real.sqrt ((1 : ℕ) : ℝ)) ^ 2 ≤ ((1 : ℕ) : ℝ) := by
    have hm_eq : (1 / 10 : ℝ) * (1 / 4) -
        (4 : ℝ) ^ ((1 + ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ)) * (1 / 4) * 1 *
          Real.sqrt ((1 : ℕ) : ℝ) -
        (4 : ℝ) ^ ((1 + ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ)) * (1 / 16) * 1 *
          Real.sqrt ((1 : ℕ) : ℝ) = -199 / 40 := by norm_num
    rw [hm_eq, Nat.cast_one]
    have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hl2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have h1 : Real.log (1 / (1 / 2 : ℝ)) = Real.log 2 := by norm_num
    have h2 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]; ring
    rw [h1, h2, div_le_one (by norm_num)]; nlinarith
  have happ : approxMI Q_Y Q_YX B B witnessProdMeasure = 0 := by
    change (⨅ γ : B, ∫ p, -Real.log (witnessBinModel (1 / 4) (fun _ ↦ 1) p.2 0 γ.1)
        ∂witnessProdMeasure) -
      (⨅ θ : B, ∫ p, -Real.log (witnessBinModel (1 / 16) (fun _ ↦ 1) p.2 0 θ.1)
        ∂witnessProdMeasure) = 0
    rw [iInf_witnessBinModel_pop (by norm_num) (by norm_num),
      iInf_witnessBinModel_pop (by norm_num) (by norm_num), sub_self]
  have hemp_bin : ∀ (c : ℝ) (hc_pos : 0 < c) (hc_lt : c < 1 / 2)
      (y : Fin 2) (x : EuclideanSpace ℝ (Fin 1)),
      (⨅ v : B, -Real.log (witnessBinModel c (fun _ ↦ 1) y x v.1)) = -Real.log (1 / 2 + c) := by
    intro c hc_pos hc_lt y x
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rcases (by omega : y.val = 0 ∨ y.val = 1) with hy | hy
    · obtain rfl : y = 0 := Fin.ext hy
      refine iInf_closedBall_eq (f := fun v ↦ -Real.log (witnessBinModel c (fun _ ↦ 1) 0 x v))
        (fun v hv ↦ ?_) (mem_closedBall_witnessEmbed1D (t := 1) (by norm_num)) ?_
      · have hbd := abs_le.1 (abs_coord_le_one_closedBall hv)
        simp only [witnessBinModel, ↓reduceIte, one_mul, mul_one]
        exact neg_le_neg (Real.log_le_log (by nlinarith) (by nlinarith))
      · simp [witnessBinModel, witnessEmbed1D]
    · obtain rfl : y = 1 := Fin.ext hy
      refine iInf_closedBall_eq (f := fun v ↦ -Real.log (witnessBinModel c (fun _ ↦ 1) 1 x v))
        (fun v hv ↦ ?_) (mem_closedBall_witnessEmbed1D (t := -1) (by norm_num)) ?_
      · have hbd := abs_le.1 (abs_coord_le_one_closedBall hv)
        simp only [witnessBinModel, h10, ↓reduceIte, mul_one]
        exact neg_le_neg (Real.log_le_log (by nlinarith) (by nlinarith))
      · simp [witnessBinModel, witnessEmbed1D, h10]
  have hemp_eq : ∀ S : Fin 1 → EuclideanSpace ℝ (Fin 1) × Fin 2,
      empiricalMI Q_Y Q_YX B B S = -Real.log (4 / 3) := by
    intro S
    have h1 : (⨅ γ : B, empCrossEnt Q_Y S γ.1) = -Real.log (3 / 4) := by
      simpa [empCrossEnt_apply, Q_Y] using
        (hemp_bin (1 / 4) (by norm_num) (by norm_num) (S 0).2 0).trans (by norm_num)
    have h2 : (⨅ θ : B, empCondCrossEnt Q_YX S θ.1) = -Real.log (9 / 16) := by
      simpa [empCondCrossEnt_apply, Q_YX] using
        (hemp_bin (1 / 16) (by norm_num) (by norm_num) (S 0).2 (S 0).1).trans (by norm_num)
    rw [empiricalMI_apply, h1, h2]
    have h43 : Real.log (4 / 3 : ℝ) = -Real.log (3 / 4) := by rw [← Real.log_inv, inv_div]
    have h916 : Real.log (9 / 16 : ℝ) = -2 * Real.log (4 / 3) := by
      rw [show (9 / 16 : ℝ) = (4 / 3 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]; ring
    linarith
  have h_gt : (1 / 10 : ℝ) < Real.log (4 / 3) := by
    have h1 : (1 : ℝ) < 4 * Real.log (4 / 3) := by
      have hlog := (Real.lt_log_iff_exp_lt (by positivity)).2
        (Real.exp_one_lt_three.trans (by norm_num : (3 : ℝ) < (4 / 3) ^ 4))
      rwa [Real.log_pow, Nat.cast_ofNat] at hlog
    linarith
  have hE_empty : {S : Fin 1 → EuclideanSpace ℝ (Fin 1) × Fin 2 |
      |empiricalMI Q_Y Q_YX B B S - approxMI Q_Y Q_YX B B witnessProdMeasure| ≤ 1 / 10} = ∅ := by
    ext S; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    rw [hemp_eq S, happ, sub_zero, abs_neg, abs_of_pos (Real.log_pos (by norm_num))]
    exact h_gt
  refine ⟨1, 2, 1, 1, 1, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, B, B, hB_cpt, hB_cpt,
    hB_ne, hB_ne, 1, 1, one_pos, one_pos, hB_bdd, hB_bdd, Q_Y, Q_YX, fun _ _ _ ↦ measurable_const,
    1 / 4, by norm_num, by norm_num,
    fun y γ hγ ↦ witnessBinModel_mem_Icc (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ by norm_num) y 0 hγ,
    fun x y θ hθ ↦ witnessBinModel_mem_Icc (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ by norm_num) y x hθ,
    1 / 4, 1 / 16, by norm_num, by norm_num,
    fun y γ₁ _ γ₂ _ ↦ witnessBinModel_lip (by norm_num) (fun _ ↦ by norm_num) y 0 γ₁ γ₂,
    fun x y θ₁ _ θ₂ _ ↦ witnessBinModel_lip (by norm_num) (fun _ ↦ by norm_num) y x θ₁ θ₂,
    witnessProdMeasure, inferInstance, fst_witnessProdMeasure_absolutelyContinuous,
    1 / 2, 1 / 10, by norm_num, by norm_num, by norm_num,
    fun x θ ↦ witnessBinModel_sum_eq_one _ _ x θ, fun γ ↦ witnessBinModel_sum_eq_one _ _ 0 γ,
    hN_paper, ?_⟩
  rw [hE_empty, measureReal_empty]; norm_num

/-- Counterexample on compact unit balls and normalized Lipschitz probability models (`1 ≤ n`,
`2 ≤ C`, `P_sharp < 1`, `μ.fst ≪ volume`) with strictly positive effective margin
(`margin = 1 / 32`) showing that the `log(1 / ε)` sample threshold fails, demonstrating the
necessity of the repaired `log(4 / ε)` prefactor in `sampleComplexity_empirical_mi`. -/
theorem counterexample_sampleComplexity_log_factor :
    ∃ (n C m' m N : ℕ) (_ : 1 ≤ n) (_ : 2 ≤ C) (_ : 1 ≤ m') (_ : 1 ≤ m) (_ : 1 ≤ N)
      (Γ : Set (EuclideanSpace ℝ (Fin m'))) (Θ : Set (EuclideanSpace ℝ (Fin m)))
      (_ : IsCompact Γ) (_ : IsCompact Θ) (_ : Γ.Nonempty) (_ : Θ.Nonempty)
      (M_γ M_θ : ℝ) (_ : 0 < M_γ) (_ : 0 < M_θ)
      (_ : ∀ γ ∈ Γ, ‖γ‖ ≤ M_γ) (_ : ∀ θ ∈ Θ, ‖θ‖ ≤ M_θ)
      (Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ)
      (Q_YX : Fin C → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
      (_ : ∀ y : Fin C, ∀ θ ∈ Θ, Measurable (fun x ↦ Q_YX y x θ))
      (P_sharp : ℝ) (_ : 0 < P_sharp) (_ : P_sharp < 1)
      (_ : ∀ y : Fin C, ∀ γ ∈ Γ, Q_Y y γ ∈ Set.Icc P_sharp 1)
      (_ : ∀ x, ∀ y : Fin C, ∀ θ ∈ Θ, Q_YX y x θ ∈ Set.Icc P_sharp 1)
      (L_γ L_θ : ℝ) (_ : 0 < L_γ) (_ : 0 < L_θ)
      (_ : ∀ y : Fin C, ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, |Q_Y y γ₁ - Q_Y y γ₂| ≤ L_γ * ‖γ₁ - γ₂‖)
      (_ : ∀ x, ∀ y : Fin C, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, |Q_YX y x θ₁ - Q_YX y x θ₂| ≤ L_θ * ‖θ₁ - θ₂‖)
      (μ : Measure (EuclideanSpace ℝ (Fin n) × Fin C)) (_ : IsProbabilityMeasure μ)
      (_ : μ.fst ≪ volume)
      (ε δ : ℝ) (_ : 0 < ε) (_ : ε ≤ 1) (_ : 0 < δ),
      (∀ x θ, ∑ y' : Fin C, Q_YX y' x θ = 1) ∧
      (∀ γ, ∑ y' : Fin C, Q_Y y' γ = 1) ∧
      0 < δ * P_sharp -
        (4 : ℝ) ^ ((1 + (m' : ℝ)) / m') * L_γ * M_γ * Real.sqrt m' -
        (4 : ℝ) ^ ((1 + (m : ℝ)) / m) * L_θ * M_θ * Real.sqrt m ∧
      2 * Real.log (1 / ε) * (P_sharp * Real.log P_sharp) ^ 2 /
        (δ * P_sharp -
          (4 : ℝ) ^ ((1 + (m' : ℝ)) / m') * L_γ * M_γ * Real.sqrt m' -
          (4 : ℝ) ^ ((1 + (m : ℝ)) / m) * L_θ * M_θ * Real.sqrt m) ^ 2 ≤ (N : ℝ) ∧
      (Measure.pi fun _ : Fin N ↦ μ).real
        {S | |empiricalMI Q_Y Q_YX Γ Θ S - approxMI Q_Y Q_YX Γ Θ μ| ≤ δ} < 1 - ε := by
  have := isProbabilityMeasure_witnessProdMeasure
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let Q_Y : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun y γ ↦ if y = 0 then 11 / 12 + (1 / 1024) * γ 0 else 1 / 12 - (1 / 1024) * γ 0
  let Q_YX : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    witnessBinModel (1 / 1024) (fun x ↦ Real.cos (x 0))
  have hB_cpt : IsCompact B := isCompact_closedBall 0 1
  have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hB_bdd : ∀ v ∈ B, ‖v‖ ≤ (1 : ℝ) := fun v hv ↦ by simpa [B, dist_zero_right] using hv
  have hcos_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (x 0)) :=
    Real.continuous_cos.measurable.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hQ_Y_bounds : ∀ γ ∈ B,
      Q_Y 0 γ ∈ Set.Icc (2813 / 3072 : ℝ) (2819 / 3072) ∧
      Q_Y 1 γ ∈ Set.Icc (253 / 3072 : ℝ) (259 / 3072) := fun γ hγ ↦ by
    obtain ⟨ha, hb⟩ := abs_le.1 (abs_coord_le_one_closedBall hγ)
    simp only [Q_Y, ↓reduceIte, h10]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hQ_Y_mem : ∀ y, ∀ γ ∈ B, Q_Y y γ ∈ Set.Icc (1 / 16 : ℝ) 1 := fun y γ hγ ↦ by
    obtain ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ := hQ_Y_bounds γ hγ
    rcases (by omega : y.val = 0 ∨ y.val = 1) with hy | hy
    · obtain rfl : y = 0 := Fin.ext hy; exact ⟨by linarith, by linarith⟩
    · obtain rfl : y = 1 := Fin.ext hy; exact ⟨by linarith, by linarith⟩
  have hQ_Y_lip : ∀ y, ∀ γ₁ ∈ B, ∀ γ₂ ∈ B,
      |Q_Y y γ₁ - Q_Y y γ₂| ≤ (1 / 1024 : ℝ) * ‖γ₁ - γ₂‖ := fun y γ₁ _ γ₂ _ ↦ by
    have hcoord : |γ₁ 0 - γ₂ 0| ≤ ‖γ₁ - γ₂‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (γ₁ - γ₂) 0
    rcases (by omega : y.val = 0 ∨ y.val = 1) with hy | hy
    · obtain rfl : y = 0 := Fin.ext hy
      rw [show Q_Y 0 γ₁ - Q_Y 0 γ₂ = (1 / 1024 : ℝ) * (γ₁ 0 - γ₂ 0)
        from by simp [Q_Y]; ring, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hcoord (by positivity)
    · obtain rfl : y = 1 := Fin.ext hy
      rw [show Q_Y 1 γ₁ - Q_Y 1 γ₂ = -(1 / 1024 : ℝ) * (γ₁ 0 - γ₂ 0)
        from by simp [Q_Y, h10]; ring, abs_mul, abs_neg, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hcoord (by positivity)
  have hm_eq : (1 : ℝ) * (1 / 16) -
      (4 : ℝ) ^ ((1 + ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ)) * (1 / 1024) * 1 *
        Real.sqrt ((1 : ℕ) : ℝ) -
      (4 : ℝ) ^ ((1 + ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ)) * (1 / 1024) * 1 *
        Real.sqrt ((1 : ℕ) : ℝ) = 1 / 32 := by norm_num
  have hmargin : 0 < (1 : ℝ) * (1 / 16) -
      (4 : ℝ) ^ ((1 + ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ)) * (1 / 1024) * 1 *
        Real.sqrt ((1 : ℕ) : ℝ) -
      (4 : ℝ) ^ ((1 + ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ)) * (1 / 1024) * 1 *
        Real.sqrt ((1 : ℕ) : ℝ) := by
    rw [hm_eq]; norm_num
  have hN_paper : 2 * Real.log (1 / (999999 / 1000000)) * ((1 / 16) * Real.log (1 / 16)) ^ 2 /
      ((1 : ℝ) * (1 / 16) -
        (4 : ℝ) ^ ((1 + ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ)) * (1 / 1024) * 1 *
          Real.sqrt ((1 : ℕ) : ℝ) -
        (4 : ℝ) ^ ((1 + ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ)) * (1 / 1024) * 1 *
          Real.sqrt ((1 : ℕ) : ℝ)) ^ 2 ≤ ((1 : ℕ) : ℝ) := by
    rw [hm_eq, Nat.cast_one]
    have hlog_eps : Real.log (1 / (999999 / 1000000 : ℝ)) ≤ 1 / 999999 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans_eq (by norm_num)
    have hlog_eps_nn : 0 ≤ Real.log (1 / (999999 / 1000000 : ℝ)) := Real.log_nonneg (by norm_num)
    have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hl2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have h16 : Real.log (1 / 16 : ℝ) = -4 * Real.log 2 := by
      rw [show (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℤ) by norm_num, Real.log_zpow]; ring
    rw [h16]
    have hsq : ((1 / 16 : ℝ) * (-4 * Real.log 2)) ^ 2 ≤ 1 / 16 := by nlinarith
    have hnum : 2 * Real.log (1 / (999999 / 1000000 : ℝ)) *
        ((1 / 16 : ℝ) * (-4 * Real.log 2)) ^ 2 ≤ 2 * (1 / 999999) * (1 / 16) := by
      calc
        2 * Real.log (1 / (999999 / 1000000 : ℝ)) * ((1 / 16 : ℝ) * (-4 * Real.log 2)) ^ 2
          ≤ 2 * (1 / 999999) * ((1 / 16 : ℝ) * (-4 * Real.log 2)) ^ 2 := by gcongr
        _ ≤ 2 * (1 / 999999) * (1 / 16) := by gcongr
    rw [div_le_one (by norm_num)]; linarith
  have hQ_YX_bounds : ∀ x y, ∀ θ ∈ B, Q_YX y x θ ∈ Set.Icc (511 / 1024 : ℝ) (513 / 1024) :=
    fun x y θ hθ ↦ by
      have hs : |(if y = 0 then (1 : ℝ) else -1)| = 1 := by fin_cases y <;> norm_num
      have h1 : |(if y = 0 then (1 : ℝ) else -1) * (1 / 1024) * Real.cos (x 0) * θ 0| ≤
          1 / 1024 := by
        rw [abs_mul, abs_mul, abs_mul, hs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1024)]
        calc
          1 * (1 / 1024 : ℝ) * |Real.cos (x 0)| * |θ 0| ≤ 1 * (1 / 1024) * 1 * 1 := by
            gcongr; exacts [Real.abs_cos_le_one (x 0), abs_coord_le_one_closedBall hθ]
          _ = 1 / 1024 := by ring
      obtain ⟨ha, hb⟩ := abs_le.1 h1
      exact ⟨by dsimp [Q_YX, witnessBinModel]; linarith,
        by dsimp [Q_YX, witnessBinModel]; linarith⟩
  have hQ_YX_meas : ∀ y, ∀ θ ∈ B, Measurable (fun x ↦ Q_YX y x θ) :=
    fun y θ _ ↦ witnessBinModel_measurable _ hcos_meas y θ
  have hQ_YX_mem : ∀ x y, ∀ θ ∈ B, Q_YX y x θ ∈ Set.Icc (1 / 16 : ℝ) 1 := fun x y θ hθ ↦
    witnessBinModel_mem_Icc (by norm_num) (by norm_num) (by norm_num)
      (fun z ↦ Real.abs_cos_le_one (z 0)) y x hθ
  have hQ_YX_lip : ∀ x y, ∀ θ₁ ∈ B, ∀ θ₂ ∈ B,
      |Q_YX y x θ₁ - Q_YX y x θ₂| ≤ (1 / 1024 : ℝ) * ‖θ₁ - θ₂‖ := fun x y θ₁ _ θ₂ _ ↦
    witnessBinModel_lip (by norm_num) (fun z ↦ Real.abs_cos_le_one (z 0)) y x θ₁ θ₂
  have hpop_θ : (⨅ θ : B, popCondCrossEnt Q_YX witnessProdMeasure θ.1) ∈
      Set.Icc (-Real.log (513 / 1024)) (-Real.log (511 / 1024)) :=
    iInf_closedBall_mem_Icc
      (fun θ hθ ↦ (integral_witnessProdMeasure_Icc
        (measurable_uncurry_fin fun y ↦ hQ_YX_meas y θ hθ).log.neg
        (fun p ↦ ⟨neg_le_neg (Real.log_le_log (by linarith [(hQ_YX_bounds p.1 p.2 θ hθ).1])
          (hQ_YX_bounds p.1 p.2 θ hθ).2),
          neg_le_neg (Real.log_le_log (by norm_num) (hQ_YX_bounds p.1 p.2 θ hθ).1)⟩)).1)
      (fun θ hθ ↦ (integral_witnessProdMeasure_Icc
        (measurable_uncurry_fin fun y ↦ hQ_YX_meas y θ hθ).log.neg
        (fun p ↦ ⟨neg_le_neg (Real.log_le_log (by linarith [(hQ_YX_bounds p.1 p.2 θ hθ).1])
          (hQ_YX_bounds p.1 p.2 θ hθ).2),
          neg_le_neg (Real.log_le_log (by norm_num) (hQ_YX_bounds p.1 p.2 θ hθ).1)⟩)).2)
  have hpop_γ_lb : -(1 / 2 : ℝ) * (Real.log (2819 / 3072) + Real.log (259 / 3072)) ≤
      ⨅ γ : B, popCrossEnt Q_Y witnessProdMeasure γ.1 := by
    have : Nonempty B := hB_ne.to_subtype
    refine le_ciInf fun γ ↦ ?_
    rw [popCrossEnt_apply, integral_witnessProdMeasure_snd (fun y : Fin 2 ↦ -Real.log (Q_Y y γ.1))]
    obtain ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ := hQ_Y_bounds γ.1 γ.2
    linarith [Real.log_le_log (by linarith) h0b, Real.log_le_log (by linarith) h1b]
  have hpop_γ_ub : (⨅ γ : B, popCrossEnt Q_Y witnessProdMeasure γ.1) ≤
      -(1 / 2 : ℝ) * (Real.log (11 / 12) + Real.log (1 / 12)) := by
    have : Nonempty B := hB_ne.to_subtype
    have h_bdd : BddBelow (Set.range fun γ : B ↦ popCrossEnt Q_Y witnessProdMeasure γ.1) := by
      refine ⟨-(1 / 2 : ℝ) * (Real.log (2819 / 3072) + Real.log (259 / 3072)), ?_⟩
      rintro _ ⟨γ, rfl⟩
      dsimp only
      rw [popCrossEnt_apply,
        integral_witnessProdMeasure_snd (fun y : Fin 2 ↦ -Real.log (Q_Y y γ.1))]
      obtain ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ := hQ_Y_bounds γ.1 γ.2
      linarith [Real.log_le_log (by linarith) h0b, Real.log_le_log (by linarith) h1b]
    refine (ciInf_le h_bdd ⟨0, Metric.mem_closedBall_self zero_le_one⟩).trans_eq ?_
    rw [popCrossEnt_apply, integral_witnessProdMeasure_snd (fun y : Fin 2 ↦ -Real.log (Q_Y y 0))]
    simp [Q_Y, h10]; ring
  have hexp2 : (2 : ℝ) < Real.log 9 := by
    have h1 : Real.exp 2 < 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
    exact (Real.lt_log_iff_exp_lt (by positivity)).2 h1
  have hE_empty : {S : Fin 1 → EuclideanSpace ℝ (Fin 1) × Fin 2 |
      |empiricalMI Q_Y Q_YX B B S - approxMI Q_Y Q_YX B B witnessProdMeasure| ≤ 1} = ∅ := by
    ext S; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hemp_θ : (⨅ θ : B, empCondCrossEnt Q_YX S θ.1) ∈
        Set.Icc (-Real.log (513 / 1024)) (-Real.log (511 / 1024)) :=
      iInf_closedBall_mem_Icc
        (fun θ hθ ↦ by
          simp only [empCondCrossEnt_apply, Nat.cast_one, one_div, inv_one, one_mul,
            Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
          exact neg_le_neg (Real.log_le_log (by linarith [(hQ_YX_bounds (S 0).1 (S 0).2 θ hθ).1])
            (hQ_YX_bounds (S 0).1 (S 0).2 θ hθ).2))
        (fun θ hθ ↦ by
          simp only [empCondCrossEnt_apply, Nat.cast_one, one_div, inv_one, one_mul,
            Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
          exact neg_le_neg (Real.log_le_log (by norm_num) (hQ_YX_bounds (S 0).1 (S 0).2 θ hθ).1))
    rcases (by omega : (S 0).2.val = 0 ∨ (S 0).2.val = 1) with hy | hy
    · have hS0 : (S 0).2 = 0 := Fin.ext hy
      have hemp_γ : (⨅ γ : B, empCrossEnt Q_Y S γ.1) ≤ -Real.log (2813 / 3072) := by
        have : Nonempty B := hB_ne.to_subtype
        have h_bdd : BddBelow (Set.range fun γ : B ↦ empCrossEnt Q_Y S γ.1) := by
          refine ⟨0, ?_⟩
          rintro _ ⟨γ, rfl⟩
          simp only [empCrossEnt_apply, Nat.cast_one, one_div, inv_one, one_mul,
            Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, neg_nonneg]
          exact Real.log_nonpos (by linarith [(hQ_Y_mem (S 0).2 γ.1 γ.2).1])
            (hQ_Y_mem (S 0).2 γ.1 γ.2).2
        refine (ciInf_le h_bdd ⟨0, Metric.mem_closedBall_self zero_le_one⟩).trans ?_
        simp only [empCrossEnt_apply, Nat.cast_one, one_div, inv_one, one_mul, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, hS0]
        exact neg_le_neg (Real.log_le_log (by norm_num)
          (hQ_Y_bounds 0 (Metric.mem_closedBall_self zero_le_one)).1.1)
      have h_eq1 : (2813 / 3072 : ℝ) ^ 2 * (511 / 1024) ^ 2 /
          ((2819 / 3072) * (259 / 3072) * (513 / 1024) ^ 2) =
          (2813 ^ 2 * 511 ^ 2) / (2819 * 259 * 513 ^ 2) := by norm_num
      have h_comb : (1 / 2 : ℝ) * Real.log ((2813 ^ 2 * 511 ^ 2) / (2819 * 259 * 513 ^ 2)) =
          -(1 / 2 : ℝ) * (Real.log (2819 / 3072) + Real.log (259 / 3072)) +
            Real.log (2813 / 3072) - Real.log (513 / 1024) + Real.log (511 / 1024) := by
        rw [← h_eq1, Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow]
        push_cast; ring
      have h_log_gt : 2 < Real.log ((2813 ^ 2 * 511 ^ 2) / (2819 * 259 * 513 ^ 2)) :=
        hexp2.trans (Real.log_lt_log (by norm_num) (by norm_num))
      have h_diff : 1 < approxMI Q_Y Q_YX B B witnessProdMeasure - empiricalMI Q_Y Q_YX B B S := by
        rw [approxMI_apply, empiricalMI_apply]; linarith [hpop_θ.2, hemp_θ.1]
      exact lt_of_lt_of_le h_diff (by rw [abs_sub_comm]; exact le_abs_self _)
    · have hS1 : (S 0).2 = 1 := Fin.ext hy
      have hemp_γ : -Real.log (259 / 3072) ≤ ⨅ γ : B, empCrossEnt Q_Y S γ.1 := by
        have : Nonempty B := hB_ne.to_subtype
        refine le_ciInf fun γ ↦ ?_
        simp only [empCrossEnt_apply, Nat.cast_one, one_div, inv_one, one_mul, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, hS1]
        exact neg_le_neg (Real.log_le_log (by linarith [(hQ_Y_bounds γ.1 γ.2).2.1])
          (hQ_Y_bounds γ.1 γ.2).2.2)
      have h_eq2 : ((11 / 12 : ℝ) * (1 / 12)) * (511 / 1024) ^ 2 /
          ((259 / 3072) ^ 2 * (513 / 1024) ^ 2) =
          (11 * 3072 ^ 2 * 511 ^ 2) / (144 * 259 ^ 2 * 513 ^ 2) := by norm_num
      have h_comb : (1 / 2 : ℝ) *
            Real.log ((11 * 3072 ^ 2 * 511 ^ 2) / (144 * 259 ^ 2 * 513 ^ 2)) =
          -Real.log (259 / 3072) +
            (1 / 2 : ℝ) * (Real.log (11 / 12) + Real.log (1 / 12)) -
            Real.log (513 / 1024) + Real.log (511 / 1024) := by
        rw [← h_eq2, Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow]
        push_cast; ring
      have h_log_gt : 2 <
          Real.log ((11 * 3072 ^ 2 * 511 ^ 2) / (144 * 259 ^ 2 * 513 ^ 2)) :=
        hexp2.trans (Real.log_lt_log (by norm_num) (by norm_num))
      have h_diff : 1 < empiricalMI Q_Y Q_YX B B S - approxMI Q_Y Q_YX B B witnessProdMeasure := by
        rw [approxMI_apply, empiricalMI_apply]; linarith [hpop_θ.1, hemp_θ.2]
      exact lt_of_lt_of_le h_diff (le_abs_self _)
  refine ⟨1, 2, 1, 1, 1, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, B, B, hB_cpt, hB_cpt,
    hB_ne, hB_ne, 1, 1, one_pos, one_pos, hB_bdd, hB_bdd, Q_Y, Q_YX, hQ_YX_meas,
    1 / 16, by norm_num, by norm_num, hQ_Y_mem, hQ_YX_mem,
    1 / 1024, 1 / 1024, by norm_num, by norm_num, hQ_Y_lip, hQ_YX_lip,
    witnessProdMeasure, inferInstance, fst_witnessProdMeasure_absolutelyContinuous,
    999999 / 1000000, 1, by norm_num, by norm_num, one_pos,
    fun x θ ↦ witnessBinModel_sum_eq_one _ _ x θ,
    fun γ ↦ by simp [Q_Y, Fin.sum_univ_two, h10]; norm_num,
    hmargin, hN_paper, ?_⟩
  rw [hE_empty, measureReal_empty]; norm_num

end SampleComplexityErrata

/-! ### 4. Randomized Markov-Chain Witness for Binary Gaussian Classification -/

section RandomizedMarkovWitness

/-- Witness instantiating the generalized stochastic Markov-chain bound
`binaryGaussian_errorProb_ge_closedForm` on a genuinely randomized classifier (an independent fair
coin flip on `(ℝ² × Fin 2) × Fin 2`) that is not a.e.-equal to any deterministic function of `X`,
with strictly positive lower bound `0 < LB ≤ errorProb = 1 / 2`. -/
theorem exists_binaryGaussian_randomized_markov_witness :
    let q : ℝ := 2⁻¹
    let μ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (4⁻¹ : ℝ)
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let Ω := (EuclideanSpace ℝ (Fin 2) × Fin 2) × Fin 2
    ∃ (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → EuclideanSpace ℝ (Fin 2)) (Y Yhat : Ω → Fin 2)
      (hX : Measurable X) (_ : Measurable Y) (_ : Measurable Yhat),
      P.map (fun ω ↦ (X ω, Y ω)) = jointMeasure (binaryGaussianJointDensity q μ S) ∧
      CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le Y Yhat P ∧
      (¬ ∃ f : EuclideanSpace ℝ (Fin 2) → Fin 2, Yhat =ᵐ[P] f ∘ X) ∧
      errorProb Y Yhat P = 2⁻¹ ∧
      0 < max 0 ((2 + Real.binEntropy q - 4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ -
        Real.sqrt ((Real.binEntropy q -
          4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ - 2) ^ 2 + 4)) / 4) ∧
      max 0 ((2 + Real.binEntropy q - 4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ -
        Real.sqrt ((Real.binEntropy q -
          4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ - 2) ^ 2 + 4)) / 4) ≤
        errorProb Y Yhat P := by
  dsimp only
  set q : ℝ := 2⁻¹
  set μ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (4⁻¹ : ℝ)
  set S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hS : S.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  set μXY : Measure (EuclideanSpace ℝ (Fin 2) × Fin 2) :=
    jointMeasure (binaryGaussianJointDensity q μ S)
  have : IsProbabilityMeasure μXY := isProbabilityMeasure_binaryGaussianJointDensity hq μ hS
  set coin : Measure (Fin 2) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
  have : IsProbabilityMeasure coin := ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩
  set P : Measure ((EuclideanSpace ℝ (Fin 2) × Fin 2) × Fin 2) := μXY.prod coin
  have hP : IsProbabilityMeasure P := Measure.prod.instIsProbabilityMeasure _ _
  let X : (EuclideanSpace ℝ (Fin 2) × Fin 2) × Fin 2 → EuclideanSpace ℝ (Fin 2) := fun ω ↦ ω.1.1
  let Y : (EuclideanSpace ℝ (Fin 2) × Fin 2) × Fin 2 → Fin 2 := fun ω ↦ ω.1.2
  let Yhat : (EuclideanSpace ℝ (Fin 2) × Fin 2) × Fin 2 → Fin 2 := Prod.snd
  have hX : Measurable X := measurable_fst.comp measurable_fst
  have hY : Measurable Y := measurable_snd.comp measurable_fst
  have hYhat : Measurable Yhat := measurable_snd
  have hXY : P.map (fun ω ↦ (X ω, Y ω)) = μXY := by
    change P.map Prod.fst = μXY; exact Measure.fst_prod
  have hmarkov : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le Y Yhat P := by
    rw [ProbabilityTheory.condIndepFun_iff_condIndep]
    have hind_of_le : ∀ {m' : MeasurableSpace ((EuclideanSpace ℝ (Fin 2) × Fin 2) × Fin 2)},
        m' ≤ MeasurableSpace.comap Prod.fst inferInstance →
        Indep (MeasurableSpace.comap Yhat inferInstance) m' P := by
      intro m' hm'
      rw [ProbabilityTheory.Indep_iff]
      rintro _ t2 ⟨t, ht, rfl⟩ ht2
      obtain ⟨s, hs, rfl⟩ := hm' _ ht2
      have h1 : Yhat ⁻¹' t ∩ Prod.fst ⁻¹' s = s ×ˢ t := by ext ⟨p, z⟩; simp [Yhat, and_comm]
      have h2 : Yhat ⁻¹' t = Set.univ ×ˢ t := by ext ⟨p, z⟩; simp [Yhat]
      have h3 : (Prod.fst ⁻¹' s : Set ((EuclideanSpace ℝ (Fin 2) × Fin 2) × Fin 2)) =
          s ×ˢ Set.univ := by ext ⟨p, z⟩; simp
      rw [h1, h2, h3]
      simp [P, Measure.prod_prod, mul_comm]
    have hY_le_fst : MeasurableSpace.comap Y inferInstance ≤
        MeasurableSpace.comap Prod.fst inferInstance := by
      rintro _ ⟨s, hs, rfl⟩; exact ⟨Prod.snd ⁻¹' s, measurable_snd hs, rfl⟩
    have hX_le_fst : MeasurableSpace.comap X inferInstance ≤
        MeasurableSpace.comap Prod.fst inferInstance := by
      rintro _ ⟨s, hs, rfl⟩; exact ⟨Prod.fst ⁻¹' s, measurable_fst hs, rfl⟩
    refine TauCeti.Probability.condIndep_of_indicator_condExp_eq hY.comap_le hX.comap_le
      hYhat.comap_le fun H hH ↦ ?_
    have hsm : StronglyMeasurable[MeasurableSpace.comap Yhat inferInstance]
        (H.indicator (fun _ ↦ (1 : ℝ))) := stronglyMeasurable_const.indicator hH
    have h1 := MeasureTheory.condExp_indep_eq hYhat.comap_le (sup_le hY.comap_le hX.comap_le) hsm
      (hind_of_le (sup_le hY_le_fst hX_le_fst))
    have h2 := MeasureTheory.condExp_indep_eq hYhat.comap_le hX.comap_le hsm
      (hind_of_le hX_le_fst)
    exact h1.trans h2.symm
  have hcoin_singleton : ∀ z : Fin 2, coin {z} = 2⁻¹ := fun z ↦ by
    fin_cases z <;> simp [coin]
  have hnot_det : ¬ ∃ f : EuclideanSpace ℝ (Fin 2) → Fin 2, Yhat =ᵐ[P] f ∘ X := by
    rintro ⟨f, hf⟩
    have hnull : P {ω | ω.2 ≠ f ω.1.1} = 0 := by
      change ∀ᵐ ω ∂P, ω.2 = f ω.1.1 at hf
      rwa [ae_iff] at hf
    obtain ⟨N, hsub, hN_meas, hPN⟩ := exists_measurable_superset_of_null hnull
    have hlint : ∫⁻ p, coin (Prod.mk p ⁻¹' N) ∂μXY = 0 := by
      rw [← Measure.prod_apply hN_meas]; exact hPN
    have hge : ∀ p : EuclideanSpace ℝ (Fin 2) × Fin 2, (2⁻¹ : ℝ≥0∞) ≤ coin (Prod.mk p ⁻¹' N) := by
      intro p
      let z₀ : Fin 2 := if f p.1 = 0 then 1 else 0
      have hz₀_ne : z₀ ≠ f p.1 := by
        dsimp [z₀]
        rcases (by omega : (f p.1).val = 0 ∨ (f p.1).val = 1) with hf0 | hf1
        · have hfp : f p.1 = 0 := Fin.ext hf0; rw [hfp]; decide
        · have hfp : f p.1 = 1 := Fin.ext hf1; rw [hfp]; decide
      rw [← hcoin_singleton z₀]
      exact measure_mono (Set.singleton_subset_iff.2 (hsub hz₀_ne))
    have hpos : (2⁻¹ : ℝ≥0∞) ≤ ∫⁻ p, coin (Prod.mk p ⁻¹' N) ∂μXY := by
      calc (2⁻¹ : ℝ≥0∞) = ∫⁻ _ : EuclideanSpace ℝ (Fin 2) × Fin 2, (2⁻¹ : ℝ≥0∞) ∂μXY := by simp
      _ ≤ ∫⁻ p, coin (Prod.mk p ⁻¹' N) ∂μXY := lintegral_mono hge
    rw [hlint] at hpos
    exact (by norm_num : ¬ ((2⁻¹ : ℝ≥0∞) ≤ 0)) hpos
  have herr : errorProb Y Yhat P = 2⁻¹ := by
    rw [errorProb_def, Measure.real]
    have hset_meas : MeasurableSet {ω : (EuclideanSpace ℝ (Fin 2) × Fin 2) × Fin 2 |
        Y ω ≠ Yhat ω} := (measurableSet_eq_fun hY hYhat).compl
    rw [show P {ω | Y ω ≠ Yhat ω} = ∫⁻ p, coin (Prod.mk p ⁻¹' {ω | Y ω ≠ Yhat ω}) ∂μXY from
      Measure.prod_apply hset_meas]
    have hsec : ∀ p : EuclideanSpace ℝ (Fin 2) × Fin 2,
        coin (Prod.mk p ⁻¹' {ω | Y ω ≠ Yhat ω}) = 2⁻¹ := fun p ↦ by
      have heq : Prod.mk p ⁻¹' {ω | Y ω ≠ Yhat ω} = {if p.2 = 0 then (1 : Fin 2) else 0} := by
        ext z
        rcases (by omega : p.2.val = 0 ∨ p.2.val = 1) with hp0 | hp1
        · have hp' : p.2 = 0 := Fin.ext hp0
          fin_cases z <;> simp [Y, Yhat, hp']
        · have hp' : p.2 = 1 := Fin.ext hp1
          fin_cases z <;> simp [Y, Yhat, hp']
      rw [heq, hcoin_singleton]
    simp_rw [hsec]
    rw [lintegral_const, measure_univ, mul_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hS_inv : S⁻¹ = Matrix.diagonal ![(1 : ℝ), 2⁻¹] := Matrix.inv_eq_right_inv
    (by rw [show S = Matrix.diagonal ![(1 : ℝ), 2] from rfl, Matrix.diagonal_mul_diagonal]
        ext i j; fin_cases i <;> fin_cases j <;> simp)
  have hquad : ⟪μ, S⁻¹.toEuclideanLin μ⟫ = 16⁻¹ := by
    have hdiag := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) ![(1 : ℝ), 2⁻¹] μ
    change ⟪(Matrix.diagonal ![(1 : ℝ), 2⁻¹]).toEuclideanLin μ, μ⟫ = _ at hdiag
    rw [hS_inv, real_inner_comm, hdiag]
    simp [μ]; norm_num
  have hlb_pos : 0 < max 0 ((2 + Real.binEntropy q - 4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ -
      Real.sqrt ((Real.binEntropy q -
        4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ - 2) ^ 2 + 4)) / 4) := by
    rw [hquad, show Real.binEntropy q = Real.log 2 from Real.binEntropy_two_inv]
    refine lt_max_of_lt_right ?_
    have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
    have hq_val : 4 * q * (1 - q) * (16⁻¹ : ℝ) = 16⁻¹ := by dsimp [q]; norm_num
    have hsqrt_lt : Real.sqrt ((Real.log 2 - 4 * q * (1 - q) * 16⁻¹ - 2) ^ 2 + 4) < 2.43 := by
      refine (Real.sqrt_lt' (by norm_num)).mpr ?_
      rw [hq_val]; nlinarith
    linarith
  exact ⟨P, hP, X, Y, Yhat, hX, hY, hYhat, hXY, hmarkov, hnot_det, herr, hlb_pos,
    binaryGaussian_errorProb_ge_closedForm hq μ hS hX hY hYhat hXY hmarkov⟩

end RandomizedMarkovWitness

end Papers.arxiv_2210_01000

end
