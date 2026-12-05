module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Carette, "A normal approximation for
   joint frequency estimatation under Local Differential Privacy", arXiv:2205.11121 (v1),
   https://arxiv.org/abs/2205.11121. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Multinomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Categorical.Basic
import TauCeti.Probability.Distributions.Multinomial.Moments
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Synchronous Bernoulli Sequences and Perturbed Multi-Dimensional Histograms

This module formalizes the probability space, row-type decomposition, exact marginal law, and
exact first- and second-order moment formulas for Synchronous Bernoulli Sequences (SBS) and
Perturbed Multi-Dimensional Histograms (PMDH) under pure Local Differential Privacy (LDP)
protocols, under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2205_11121.sbsMeasure`: product Bernoulli probability measure on binary matrices
  `Fin N → ι → Bool`, with `IsProbabilityMeasure`, singleton masses, coordinate indicator
  independence `iIndepFun_sbsMeasure_indicator`, and expectation of indicator products
  `sbsMeasure_integral_prod`.
* `Papers.arxiv_2205_11121.cooccCount` and `Papers.arxiv_2205_11121.cooccCountNat`: row
  co-occurrence counts on binary matrices.
* `Papers.arxiv_2205_11121.sbs_coocc_covariance`: exact covariance between co-occurrence counts
  under a column-homogeneous SBS.
* `Papers.arxiv_2205_11121.rowTypeCountSBS`, `Papers.arxiv_2205_11121.hasLaw_rowTypeCountSBS`,
  and `Papers.arxiv_2205_11121.sbs_rowType_covariance`: multinomial distribution and covariance
  of SBS row-type counts.
* `Papers.arxiv_2205_11121.trueCoocc`, `Papers.arxiv_2205_11121.rowTypeCount`,
  `Papers.arxiv_2205_11121.trueCoocc_eq_sum_rowTypeCount`, and
  `Papers.arxiv_2205_11121.rowTypeCount_eq_sum_trueCoocc`: row-type decomposition and Möbius
  inversion on finite column subsets.
* `Papers.arxiv_2205_11121.pmdhMeasure`: PMDH probability measure induced by a binary dataset
  `B : Fin N → Finset ι` and retention/false-positive probabilities `q, p ∈ [0, 1]`.
* `Papers.arxiv_2205_11121.pmdhBinomialCount`,
  `Papers.arxiv_2205_11121.pmdhBinomialCount_int_eq_sum_trueCoocc`, and
  `Papers.arxiv_2205_11121.pmdh_cooccCountNat_hasLaw`: exact marginal law of PMDH co-occurrence
  counts as an independent sum of binomial random variables.
* `Papers.arxiv_2205_11121.pmdh_exp_coocc`, `Papers.arxiv_2205_11121.pmdh_var_coocc`,
  `Papers.arxiv_2205_11121.pmdh_cov_coocc`, `Papers.arxiv_2205_11121.pmdhCov_singleton_pair`,
  and `Papers.arxiv_2205_11121.pmdhCov_pair_pair_overlap`: exact PMDH expectation, variance,
  general covariance, and low-order covariance specializations.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2205_11121

/-! ### Auxiliary finite-space moment and combinatorics helpers -/

/-- Coerce a real number in `[0, 1]` to `unitInterval`. -/
def toUnit (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : unitInterval :=
  ⟨x, h0, h1⟩

@[simp]
theorem coe_toUnit (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : (toUnit x h0 h1 : ℝ) = x := by
  rfl

private theorem memLp_two_of_fintype {Ω : Type*} [MeasurableSpace Ω] [Finite Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) :
    MemLp f 2 μ := by
  let _ := Fintype.ofFinite Ω
  exact MemLp.of_bound hf.aestronglyMeasurable (∑ ω : Ω, ‖f ω‖)
    (.of_forall fun ω ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ ω))

/-! ### Synchronous Bernoulli Sequences (SBS) -/

/-- Single-row product Bernoulli probability measure on `ι → Bool` with entrywise success
probabilities `p`. -/
def sbsRowMeasure {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) : Measure (ι → Bool) :=
  Measure.pi fun i ↦ bernoulliMeasure true false (toUnit (p i) (hp0 i) (hp1 i))

/-- Defining product formula for `sbsRowMeasure`. -/
theorem sbsRowMeasure_def {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    sbsRowMeasure p hp0 hp1 =
      Measure.pi fun i ↦ bernoulliMeasure true false (toUnit (p i) (hp0 i) (hp1 i)) := (rfl)

instance isProbabilityMeasure_sbsRowMeasure {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    IsProbabilityMeasure (sbsRowMeasure p hp0 hp1) := by
  rw [sbsRowMeasure_def]
  infer_instance

/-- Synchronous Bernoulli Sequence (SBS) probability measure on `Fin N → ι → Bool` with independent
entrywise success probabilities `p n i`. -/
def sbsMeasure (N : ℕ) {ι : Type*} [Fintype ι] (p : Fin N → ι → ℝ)
    (hp0 : ∀ n i, 0 ≤ p n i) (hp1 : ∀ n i, p n i ≤ 1) : Measure (Fin N → ι → Bool) :=
  Measure.pi fun n ↦ sbsRowMeasure (p n) (hp0 n) (hp1 n)

/-- Defining row-product formula for `sbsMeasure`. -/
theorem sbsMeasure_def (N : ℕ) {ι : Type*} [Fintype ι] (p : Fin N → ι → ℝ)
    (hp0 : ∀ n i, 0 ≤ p n i) (hp1 : ∀ n i, p n i ≤ 1) :
    sbsMeasure N p hp0 hp1 = Measure.pi fun n ↦ sbsRowMeasure (p n) (hp0 n) (hp1 n) := (rfl)

instance isProbabilityMeasure_sbsMeasure (N : ℕ) {ι : Type*} [Fintype ι]
    (p : Fin N → ι → ℝ) (hp0 : ∀ n i, 0 ≤ p n i) (hp1 : ∀ n i, p n i ≤ 1) :
    IsProbabilityMeasure (sbsMeasure N p hp0 hp1) := by
  rw [sbsMeasure_def]
  infer_instance

private lemma bernoulliMeasure_bool_singleton (q : unitInterval) (b : Bool) :
    bernoulliMeasure true false q {b} = ENNReal.ofReal (if b then (q : ℝ) else 1 - q) := by
  cases b
  · rw [ite_eq_right Bool.false_ne_true,
      bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton false)
        Bool.false_ne_true.symm (Set.mem_singleton false)]
    have hsub : 0 ≤ 1 - (q : ℝ) := sub_nonneg.2 q.2.2
    rw [← ENNReal.toReal_eq_toReal_iff' ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.coe_toReal, ENNReal.toReal_ofReal hsub]
    rfl
  · rw [ite_eq_left (rfl : true = true),
      bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton true)
        (Set.mem_singleton true) Bool.false_ne_true]
    rw [← ENNReal.toReal_eq_toReal_iff' ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.coe_toReal, ENNReal.toReal_ofReal q.2.1]
    rfl

@[simp]
theorem sbsMeasure_singleton (N : ℕ) {ι : Type*} [Fintype ι]
    (p : Fin N → ι → ℝ) (hp0 : ∀ n i, 0 ≤ p n i) (hp1 : ∀ n i, p n i ≤ 1)
    (ω : Fin N → ι → Bool) :
    sbsMeasure N p hp0 hp1 {ω} =
      ∏ n : Fin N, ∏ i : ι, ENNReal.ofReal (if ω n i then p n i else 1 - p n i) := by
  classical
  rw [sbsMeasure_def, Measure.pi_singleton]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [sbsRowMeasure_def, Measure.pi_singleton]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact bernoulliMeasure_bool_singleton (toUnit (p n i) (hp0 n i) (hp1 n i)) (ω n i)

@[simp]
theorem sbsMeasure_real_singleton (N : ℕ) {ι : Type*} [Fintype ι]
    (p : Fin N → ι → ℝ) (hp0 : ∀ n i, 0 ≤ p n i) (hp1 : ∀ n i, p n i ≤ 1)
    (ω : Fin N → ι → Bool) :
    (sbsMeasure N p hp0 hp1).real {ω} =
      ∏ n : Fin N, ∏ i : ι, if ω n i then p n i else 1 - p n i := by
  rw [measureReal_def, sbsMeasure_singleton]
  simp only [ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun n _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_ofReal]
  split_ifs
  · exact hp0 n i
  · exact sub_nonneg.2 (hp1 n i)

private def sbsCurryMeasurableEquiv (N : ℕ) (ι : Type*) :
    (Fin N × ι → Bool) ≃ᵐ (Fin N → ι → Bool) where
  toFun z n i := z (n, i)
  invFun ω x := ω x.1 x.2
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    measurable_pi_iff.2 fun n ↦ measurable_pi_iff.2 fun i ↦ measurable_pi_apply (n, i)
  measurable_invFun :=
    measurable_pi_iff.2 fun x ↦ (measurable_pi_apply x.2).comp (measurable_pi_apply x.1)

private theorem sbsMeasure_eq_map_curry (N : ℕ) {ι : Type*} [Fintype ι]
    (p : Fin N → ι → ℝ) (hp0 : ∀ n i, 0 ≤ p n i) (hp1 : ∀ n i, p n i ≤ 1) :
    sbsMeasure N p hp0 hp1 =
      (Measure.pi fun x : Fin N × ι ↦
        bernoulliMeasure true false (toUnit (p x.1 x.2) (hp0 x.1 x.2) (hp1 x.1 x.2))).map
        (sbsCurryMeasurableEquiv N ι) := by
  classical
  refine Measure.ext_of_singleton fun ω ↦ ?_
  have he := (sbsCurryMeasurableEquiv N ι).measurable
  have hpre : (sbsCurryMeasurableEquiv N ι) ⁻¹' {ω} =
      {(sbsCurryMeasurableEquiv N ι).symm ω} := by
    ext z
    simp [sbsCurryMeasurableEquiv, funext_iff]
  rw [Measure.map_apply he (measurableSet_singleton ω), hpre,
    sbsMeasure_singleton, Measure.pi_singleton, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun n _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  exact (bernoulliMeasure_bool_singleton (toUnit (p n i) (hp0 n i) (hp1 n i)) (ω n i)).symm

/-- Under `sbsMeasure`, the coordinate Boolean projections `(n, i) ↦ (ω ↦ ω n i)` are mutually
independent across `Fin N × ι`. -/
theorem iIndepFun_sbsMeasure_eval (N : ℕ) {ι : Type*} [Fintype ι]
    (p : Fin N → ι → ℝ) (hp0 : ∀ n i, 0 ≤ p n i) (hp1 : ∀ n i, p n i ≤ 1) :
    iIndepFun (fun (x : Fin N × ι) (ω : Fin N → ι → Bool) ↦ ω x.1 x.2)
      (sbsMeasure N p hp0 hp1) := by
  classical
  let μProd := Measure.pi fun x : Fin N × ι ↦
    bernoulliMeasure true false (toUnit (p x.1 x.2) (hp0 x.1 x.2) (hp1 x.1 x.2))
  have hpi : iIndepFun (fun (x : Fin N × ι) (z : Fin N × ι → Bool) ↦ z x) μProd :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  rw [sbsMeasure_eq_map_curry N p hp0 hp1, iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have he : Measurable (sbsCurryMeasurableEquiv N ι) :=
    (sbsCurryMeasurableEquiv N ι).measurable
  have hmeasInter : MeasurableSet
      (⋂ x ∈ S, (fun ω : Fin N → ι → Bool ↦ ω x.1 x.2) ⁻¹' sets x) :=
    Finset.measurableSet_biInter S fun x hx ↦
      ((measurable_pi_apply x.2).comp (measurable_pi_apply x.1)) (hsets x hx)
  rw [Measure.map_apply he hmeasInter]
  have hpre : (sbsCurryMeasurableEquiv N ι) ⁻¹'
      (⋂ x ∈ S, (fun ω : Fin N → ι → Bool ↦ ω x.1 x.2) ⁻¹' sets x) =
      ⋂ x ∈ S, (fun z : Fin N × ι → Bool ↦ z x) ⁻¹' sets x := by
    ext z
    simp [sbsCurryMeasurableEquiv]
  rw [hpre, hpi.measure_inter_preimage_eq_mul S hsets]
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  have hmeasx : Measurable (fun ω : Fin N → ι → Bool ↦ ω x.1 x.2) :=
    (measurable_pi_apply x.2).comp (measurable_pi_apply x.1)
  have hmapx : (Measure.map (sbsCurryMeasurableEquiv N ι) μProd)
      ((fun ω : Fin N → ι → Bool ↦ ω x.1 x.2) ⁻¹' sets x) =
      μProd ((fun z : Fin N × ι → Bool ↦ z x) ⁻¹' sets x) := by
    rw [Measure.map_apply he (hmeasx (hsets x hx))]
    rfl
  exact hmapx.symm

/-- Under `sbsMeasure`, the coordinate Bernoulli indicator random variables
`(n, i) ↦ (ω ↦ if ω n i then (1 : ℝ) else 0)` are mutually independent across `Fin N × ι`. -/
theorem iIndepFun_sbsMeasure_indicator (N : ℕ) {ι : Type*} [Fintype ι]
    (p : Fin N → ι → ℝ) (hp0 : ∀ n i, 0 ≤ p n i) (hp1 : ∀ n i, p n i ≤ 1) :
    iIndepFun (fun (x : Fin N × ι) (ω : Fin N → ι → Bool) ↦ if ω x.1 x.2 then (1 : ℝ) else 0)
      (sbsMeasure N p hp0 hp1) :=
  (iIndepFun_sbsMeasure_eval N p hp0 hp1).comp
    (fun _ b ↦ if b then (1 : ℝ) else 0)
    (fun _ ↦ Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0))

private theorem hasLaw_sbsMeasure_eval (N : ℕ) {ι : Type*} [Fintype ι]
    (p : Fin N → ι → ℝ) (hp0 : ∀ n i, 0 ≤ p n i) (hp1 : ∀ n i, p n i ≤ 1)
    (n : Fin N) (i : ι) :
    HasLaw (fun ω : Fin N → ι → Bool ↦ ω n i)
      (bernoulliMeasure true false (toUnit (p n i) (hp0 n i) (hp1 n i)))
      (sbsMeasure N p hp0 hp1) := by
  have hrow : HasLaw (fun ω : Fin N → ι → Bool ↦ ω n)
      (sbsRowMeasure (p n) (hp0 n) (hp1 n)) (sbsMeasure N p hp0 hp1) :=
    (measurePreserving_eval (fun m ↦ sbsRowMeasure (p m) (hp0 m) (hp1 m)) n).hasLaw
  have hcol : HasLaw (fun row : ι → Bool ↦ row i)
      (bernoulliMeasure true false (toUnit (p n i) (hp0 n i) (hp1 n i)))
      (sbsRowMeasure (p n) (hp0 n) (hp1 n)) :=
    (measurePreserving_eval
      (fun j ↦ bernoulliMeasure true false (toUnit (p n j) (hp0 n j) (hp1 n j))) i).hasLaw
  exact hcol.fun_comp hrow

private theorem hasLaw_sbsMeasure_indicator (N : ℕ) {ι : Type*} [Fintype ι]
    (p : Fin N → ι → ℝ) (hp0 : ∀ n i, 0 ≤ p n i) (hp1 : ∀ n i, p n i ≤ 1)
    (n : Fin N) (i : ι) :
    HasLaw (fun ω : Fin N → ι → Bool ↦ if ω n i then (1 : ℝ) else 0)
      (bernoulliMeasure (1 : ℝ) 0 (toUnit (p n i) (hp0 n i) (hp1 n i)))
      (sbsMeasure N p hp0 hp1) := by
  have hmap : HasLaw (fun b : Bool ↦ if b then (1 : ℝ) else 0)
      (bernoulliMeasure (1 : ℝ) 0 (toUnit (p n i) (hp0 n i) (hp1 n i)))
      (bernoulliMeasure true false (toUnit (p n i) (hp0 n i) (hp1 n i))) :=
    ⟨(Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).aemeasurable,
      by simp [map_bernoulliMeasure]⟩
  exact hmap.fun_comp (hasLaw_sbsMeasure_eval N p hp0 hp1 n i)

/-- Under `sbsMeasure`, the expectation of any finite product of coordinate Bernoulli indicators
equals the product of the corresponding success probabilities. -/
theorem sbsMeasure_integral_prod (N : ℕ) {ι : Type*} [Fintype ι]
    (p : Fin N → ι → ℝ) (hp0 : ∀ n i, 0 ≤ p n i) (hp1 : ∀ n i, p n i ≤ 1)
    (K : Finset (Fin N × ι)) :
    ∫ ω, (∏ x ∈ K, if ω x.1 x.2 then (1 : ℝ) else 0) ∂sbsMeasure N p hp0 hp1 =
      ∏ x ∈ K, p x.1 x.2 := by
  classical
  let μ := sbsMeasure N p hp0 hp1
  have hind : iIndepFun
      (fun (x : ↥K) (ω : Fin N → ι → Bool) ↦ if ω x.1.1 x.1.2 then (1 : ℝ) else 0) μ :=
    (iIndepFun_sbsMeasure_indicator N p hp0 hp1).precomp Subtype.val_injective
  have hmeas : ∀ x : ↥K, AEStronglyMeasurable
      (fun ω : Fin N → ι → Bool ↦ if ω x.1.1 x.1.2 then (1 : ℝ) else 0) μ :=
    fun x ↦ ((Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      ((measurable_pi_apply x.1.2).comp (measurable_pi_apply x.1.1))).aestronglyMeasurable
  calc
    ∫ ω, (∏ x ∈ K, if ω x.1 x.2 then (1 : ℝ) else 0) ∂μ
        = ∫ ω, (∏ x : ↥K, if ω x.1.1 x.1.2 then (1 : ℝ) else 0) ∂μ := by
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          exact (Finset.prod_coe_sort K
            (fun x ↦ if ω x.1 x.2 then (1 : ℝ) else 0)).symm
    _ = ∏ x : ↥K, ∫ ω, (if ω x.1.1 x.1.2 then (1 : ℝ) else 0) ∂μ :=
          hind.integral_fun_prod_eq_prod_integral hmeas
    _ = ∏ x : ↥K, p x.1.1 x.1.2 := by
          refine Finset.prod_congr rfl fun x _ ↦ ?_
          exact TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
            (hasLaw_sbsMeasure_indicator N p hp0 hp1 x.1.1 x.1.2)
    _ = ∏ x ∈ K, p x.1 x.2 := Finset.prod_coe_sort K (fun x ↦ p x.1 x.2)

private theorem sbsMeasure_integral_row_prod (N : ℕ) {ι : Type*} [Fintype ι]
    (p : Fin N → ι → ℝ) (hp0 : ∀ n i, 0 ≤ p n i) (hp1 : ∀ n i, p n i ≤ 1)
    (n : Fin N) (J : Finset ι) :
    ∫ ω, (∏ j ∈ J, if ω n j then (1 : ℝ) else 0) ∂sbsMeasure N p hp0 hp1 =
      ∏ j ∈ J, p n j := by
  let f : ι ↪ Fin N × ι := ⟨Prod.mk n, fun j₁ j₂ h ↦ (Prod.ext_iff.1 h).2⟩
  have h := sbsMeasure_integral_prod N p hp0 hp1 (J.map f)
  have hL : (fun ω : Fin N → ι → Bool ↦ ∏ j ∈ J, if ω n j then (1 : ℝ) else 0) =
      fun ω ↦ ∏ x ∈ J.map f, if ω x.1 x.2 then (1 : ℝ) else 0 := by
    ext ω
    exact (Finset.prod_map J f (fun x ↦ if ω x.1 x.2 then (1 : ℝ) else 0)).symm
  have hR : (∏ x ∈ J.map f, p x.1 x.2) = ∏ j ∈ J, p n j :=
    Finset.prod_map J f (fun x ↦ p x.1 x.2)
  rw [hL, h, hR]

/-- Real-valued co-occurrence count of column subset `J` in binary matrix `ω`. -/
def cooccCount {N : ℕ} {ι : Type*} (J : Finset ι) (ω : Fin N → ι → Bool) : ℝ :=
  ∑ n : Fin N, ∏ j ∈ J, if ω n j then (1 : ℝ) else 0

/-- Defining row-sum formula for `cooccCount`. -/
theorem cooccCount_eq_sum {N : ℕ} {ι : Type*} (J : Finset ι) (ω : Fin N → ι → Bool) :
    cooccCount J ω = ∑ n : Fin N, ∏ j ∈ J, if ω n j then (1 : ℝ) else 0 := by
  rfl

/-- Natural-number co-occurrence count of column subset `J` in binary matrix `ω`. -/
def cooccCountNat {N : ℕ} {ι : Type*} (J : Finset ι) (ω : Fin N → ι → Bool) : ℕ :=
  ∑ n : Fin N, ∏ j ∈ J, if ω n j then 1 else 0

@[simp]
theorem coe_cooccCountNat {N : ℕ} {ι : Type*} (J : Finset ι) (ω : Fin N → ι → Bool) :
    (cooccCountNat J ω : ℝ) = cooccCount J ω := by
  simp [cooccCountNat, cooccCount]

/-- Co-occurrence count as the cardinality of rows where every column in `J` is `true`. -/
theorem cooccCountNat_eq_card_filter {N : ℕ} {ι : Type*} (J : Finset ι)
    (ω : Fin N → ι → Bool) :
    cooccCountNat J ω = (Finset.univ.filter fun n : Fin N ↦ ∀ j ∈ J, ω n j = true).card := by
  rw [cooccCountNat, Finset.card_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases h : ∀ j ∈ J, ω n j = true
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun j hj ↦ ite_eq_left (h j hj)
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨j, hj, hfalse⟩ := h
    exact Finset.prod_eq_zero hj (ite_eq_right hfalse)

@[simp]
theorem cooccCount_empty {N : ℕ} {ι : Type*} (ω : Fin N → ι → Bool) :
    cooccCount (N := N) ∅ ω = N := by
  simp [cooccCount]

private theorem measurable_row_prod {N : ℕ} {ι : Type*} (n : Fin N) (J : Finset ι) :
    Measurable fun ω : Fin N → ι → Bool ↦ ∏ j ∈ J, if ω n j then (1 : ℝ) else 0 :=
  Finset.measurable_prod J fun j _ ↦
    (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      ((measurable_pi_apply j).comp (measurable_pi_apply n))

/-- Measurability of the real-valued co-occurrence count `cooccCount J`. -/
theorem measurable_cooccCount {N : ℕ} {ι : Type*} (J : Finset ι) :
    Measurable (cooccCount (N := N) J) :=
  Finset.measurable_sum Finset.univ fun n _ ↦ measurable_row_prod n J

/-- Square-integrability of `cooccCount J` under any finite measure on `Fin N → ι → Bool`. -/
theorem memLp_two_cooccCount {N : ℕ} {ι : Type*} [Finite ι]
    (μ : Measure (Fin N → ι → Bool)) [IsFiniteMeasure μ] (J : Finset ι) :
    MemLp (cooccCount (N := N) J) 2 μ :=
  memLp_two_of_fintype (measurable_cooccCount J)

private theorem indepFun_sbs_row_prod {N : ℕ} {ι : Type*} [Fintype ι]
    (p : Fin N → ι → ℝ) (hp0 : ∀ n i, 0 ≤ p n i) (hp1 : ∀ n i, p n i ≤ 1)
    {n m : Fin N} (hnm : n ≠ m) (J J' : Finset ι) :
    IndepFun
      (fun ω : Fin N → ι → Bool ↦ ∏ j ∈ J, if ω n j then (1 : ℝ) else 0)
      (fun ω : Fin N → ι → Bool ↦ ∏ j ∈ J', if ω m j then (1 : ℝ) else 0)
      (sbsMeasure N p hp0 hp1) := by
  let μ := sbsMeasure N p hp0 hp1
  have hindRows : iIndepFun (fun (r : Fin N) (ω : Fin N → ι → Bool) ↦ ω r) μ :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hindPair := hindRows.indepFun hnm
  have hmeasJ : Measurable fun row : ι → Bool ↦ ∏ j ∈ J, if row j then (1 : ℝ) else 0 :=
    Finset.measurable_prod J fun j _ ↦
      (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
        (measurable_pi_apply j)
  have hmeasJ' : Measurable fun row : ι → Bool ↦ ∏ j ∈ J', if row j then (1 : ℝ) else 0 :=
    Finset.measurable_prod J' fun j _ ↦
      (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
        (measurable_pi_apply j)
  exact hindPair.comp hmeasJ hmeasJ'

private theorem sbs_row_prod_covariance (N : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Fin N → ι → ℝ) (hp0 : ∀ n i, 0 ≤ p n i) (hp1 : ∀ n i, p n i ≤ 1)
    (n : Fin N) (J J' : Finset ι) :
    cov[fun ω ↦ ∏ j ∈ J, if ω n j then (1 : ℝ) else 0,
      fun ω ↦ ∏ j ∈ J', if ω n j then (1 : ℝ) else 0;
      sbsMeasure N p hp0 hp1] =
      (∏ j ∈ J ∪ J', p n j) * (1 - ∏ j ∈ J ∩ J', p n j) := by
  let XJ : (Fin N → ι → Bool) → ℝ := fun ω ↦ ∏ j ∈ J, if ω n j then (1 : ℝ) else 0
  let XJ' : (Fin N → ι → Bool) → ℝ := fun ω ↦ ∏ j ∈ J', if ω n j then (1 : ℝ) else 0
  rw [covariance_eq_sub (memLp_two_of_fintype (measurable_row_prod n J))
    (memLp_two_of_fintype (measurable_row_prod n J'))]
  have hmul : XJ * XJ' = fun ω ↦ ∏ j ∈ J ∪ J', if ω n j then (1 : ℝ) else 0 := by
    ext ω
    rw [Pi.mul_apply]
    dsimp only [XJ, XJ']
    rw [← Finset.prod_union_inter]
    by_cases h : ∀ j ∈ J ∩ J', ω n j = true
    · have hinter : (∏ j ∈ J ∩ J', if ω n j then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one fun j hj ↦ ite_eq_left (h j hj)
      rw [hinter, mul_one]
    · push Not at h
      obtain ⟨j, hj, hfalse⟩ := h
      have h1 : (∏ x ∈ J ∪ J', if ω n x then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.inter_subset_union hj) (ite_eq_right hfalse)
      have h2 : (∏ x ∈ J ∩ J', if ω n x then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero hj (ite_eq_right hfalse)
      rw [h1, h2, mul_zero]
  rw [hmul, sbsMeasure_integral_row_prod N p hp0 hp1 n (J ∪ J'),
    sbsMeasure_integral_row_prod N p hp0 hp1 n J,
    sbsMeasure_integral_row_prod N p hp0 hp1 n J',
    ← Finset.prod_union_inter]
  ring

/-- For a Synchronous Bernoulli Sequence with column-constant success probabilities `p`, the
covariance between the co-occurrence counts of column subsets `J` and `J'` equals
`N * (∏ j ∈ J ∪ J', p j) * (1 - ∏ j ∈ J ∩ J', p j)`. -/
theorem sbs_coocc_covariance (N : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (J J' : Finset ι) :
    cov[cooccCount J, cooccCount J';
      sbsMeasure N (fun _ ↦ p) (fun _ ↦ hp0) (fun _ ↦ hp1)] =
      (N : ℝ) * (∏ j ∈ J ∪ J', p j) * (1 - ∏ j ∈ J ∩ J', p j) := by
  let μ := sbsMeasure N (fun _ ↦ p) (fun _ ↦ hp0) (fun _ ↦ hp1)
  change cov[fun ω ↦ ∑ n : Fin N, ∏ j ∈ J, if ω n j then (1 : ℝ) else 0,
    fun ω ↦ ∑ m : Fin N, ∏ j ∈ J', if ω m j then (1 : ℝ) else 0; μ] = _
  rw [covariance_fun_sum_fun_sum
    (fun n ↦ memLp_two_of_fintype (measurable_row_prod n J))
    (fun m ↦ memLp_two_of_fintype (measurable_row_prod m J'))]
  have hdiag : ∀ n : Fin N,
      (∑ m : Fin N, cov[fun ω ↦ ∏ j ∈ J, if ω n j then (1 : ℝ) else 0,
        fun ω ↦ ∏ j ∈ J', if ω m j then (1 : ℝ) else 0; μ]) =
        (∏ j ∈ J ∪ J', p j) * (1 - ∏ j ∈ J ∩ J', p j) := by
    intro n
    rw [Finset.sum_eq_single n]
    · exact sbs_row_prod_covariance N (fun _ ↦ p) (fun _ ↦ hp0) (fun _ ↦ hp1) n J J'
    · intro m _ hmn
      exact (indepFun_sbs_row_prod (fun _ ↦ p) (fun _ ↦ hp0) (fun _ ↦ hp1)
        hmn.symm J J').covariance_eq_zero
        (memLp_two_of_fintype (measurable_row_prod n J))
        (memLp_two_of_fintype (measurable_row_prod m J'))
    · intro hn
      exact (hn (Finset.mem_univ n)).elim
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Count of rows in `ω` whose positive entries inside `I` equal `J`. -/
def rowTypeCountSBS {N : ℕ} {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (ω : Fin N → ι → Bool) (J : I.powerset) : ℕ :=
  (Finset.univ.filter fun n : Fin N ↦ I.filter (fun i ↦ ω n i = true) = J.1).card

/-- Probability of observing row type `J ⊆ I` in a single row of a column-homogeneous SBS. -/
def sbsRowTypeWeight {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (p : ι → ℝ) (J : I.powerset) : ℝ :=
  (∏ j ∈ J.1, p j) * (∏ i ∈ I \ J.1, (1 - p i))

private noncomputable def nnMk (x : ℝ) (hx : 0 ≤ x) : ℝ≥0 := ⟨x, hx⟩

private lemma nnMk_add_one_sub (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    nnMk x h0 + nnMk (1 - x) (sub_nonneg.2 h1) = 1 := by
  apply NNReal.coe_injective
  rw [NNReal.coe_add, NNReal.coe_one]
  exact add_sub_cancel x 1

private noncomputable def sbsRowTypeWeightNN {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (J : I.powerset) : ℝ≥0 :=
  (∏ j ∈ J.1, nnMk (p j) (hp0 j)) *
    (∏ i ∈ I \ J.1, nnMk (1 - p i) (sub_nonneg.2 (hp1 i)))

private lemma coe_sbsRowTypeWeightNN {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (J : I.powerset) :
    (sbsRowTypeWeightNN I p hp0 hp1 J : ℝ) = sbsRowTypeWeight I p J := by
  dsimp only [sbsRowTypeWeightNN, sbsRowTypeWeight]
  rw [NNReal.coe_mul, NNReal.coe_prod, NNReal.coe_prod]
  rfl

/-- Probability simplex over row types `I.powerset` induced by a column-homogeneous SBS. -/
def sbsRowTypeSimplex {ι : Type*} [DecidableEq ι] (I : Finset ι) (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) : StdSimplex ℝ≥0 I.powerset where
  weights := Finsupp.equivFunOnFinite.symm (sbsRowTypeWeightNN I p hp0 hp1)
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    let f : ι → ℝ≥0 := fun i ↦ nnMk (p i) (hp0 i)
    let g : ι → ℝ≥0 := fun i ↦ nnMk (1 - p i) (sub_nonneg.2 (hp1 i))
    change ∑ J : I.powerset, (∏ j ∈ J.1, f j) * (∏ i ∈ I \ J.1, g i) = 1
    rw [Finset.univ_eq_attach, Finset.sum_attach I.powerset
      (fun J ↦ (∏ j ∈ J, f j) * (∏ i ∈ I \ J, g i)), ← Finset.prod_add]
    exact Finset.prod_eq_one fun i _ ↦ nnMk_add_one_sub (p i) (hp0 i) (hp1 i)

@[simp]
theorem coe_sbsRowTypeSimplex_weights {ι : Type*} [DecidableEq ι] (I : Finset ι) (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (J : I.powerset) :
    ((sbsRowTypeSimplex I p hp0 hp1).weights J : ℝ) = sbsRowTypeWeight I p J := by
  simp [sbsRowTypeSimplex, coe_sbsRowTypeWeightNN]

private lemma row_filter_eq_iff_mem_pi {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (J : I.powerset) (row : ι → Bool) :
    I.filter (fun i ↦ row i = true) = J.1 ↔
      row ∈ Set.univ.pi fun i ↦
        if i ∈ I then (if i ∈ J.1 then ({true} : Set Bool) else {false}) else Set.univ := by
  have hJI : J.1 ⊆ I := Finset.mem_powerset.1 J.2
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · intro h i
    split_ifs with hiI hiJ
    · have hiF : i ∈ I.filter (fun x ↦ row x = true) := h ▸ hiJ
      exact (Finset.mem_filter.1 hiF).2
    · have hnot : i ∉ I.filter (fun x ↦ row x = true) := h ▸ hiJ
      rw [Finset.mem_filter, not_and] at hnot
      exact Bool.eq_false_iff.2 (hnot hiI)
    · trivial
  · intro h
    ext i
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hiI, htrue⟩
      have hi := h i
      rw [ite_eq_left hiI] at hi
      split_ifs at hi with hiJ
      · exact hiJ
      · simp [htrue] at hi
    · intro hiJ
      have hiI : i ∈ I := hJI hiJ
      have hi := h i
      rw [ite_eq_left hiI, ite_eq_left hiJ, Set.mem_singleton_iff] at hi
      exact ⟨hiI, hi⟩

/-- Under a column-homogeneous SBS, the vector of row-type counts across `I.powerset` has the
multinomial distribution with parameters `N` and `sbsRowTypeSimplex I p hp0 hp1`. -/
theorem hasLaw_rowTypeCountSBS (N : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    HasLaw (rowTypeCountSBS I)
      (TauCeti.Probability.multinomialMeasure N (sbsRowTypeSimplex I p hp0 hp1))
      (sbsMeasure N (fun _ ↦ p) (fun _ ↦ hp0) (fun _ ↦ hp1)) := by
  let μ := sbsMeasure N (fun _ ↦ p) (fun _ ↦ hp0) (fun _ ↦ hp1)
  let _ : MeasurableSpace I.powerset := ⊤
  have _ : MeasurableSingletonClass I.powerset := ⟨fun _ ↦ trivial⟩
  let rowType : (ι → Bool) → I.powerset := fun row ↦
    ⟨I.filter (fun i ↦ row i = true), Finset.mem_powerset.2 (Finset.filter_subset _ _)⟩
  let X : Fin N → (Fin N → ι → Bool) → I.powerset := fun n ω ↦ rowType (ω n)
  have hind : iIndepFun X μ := iIndepFun_pi fun _ ↦ Measurable.of_discrete.aemeasurable
  have hmap : (sbsRowMeasure p hp0 hp1).map rowType =
      TauCeti.Probability.categoricalMeasure (sbsRowTypeSimplex I p hp0 hp1) := by
    refine Measure.ext_of_singleton fun J ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton J),
      TauCeti.Probability.categoricalMeasure_singleton]
    have hpre : rowType ⁻¹' {J} = Set.univ.pi fun i ↦
        if i ∈ I then (if i ∈ J.1 then ({true} : Set Bool) else {false}) else Set.univ := by
      ext row
      simp only [Set.mem_preimage, Set.mem_singleton_iff, rowType, Subtype.ext_iff]
      exact row_filter_eq_iff_mem_pi I J row
    rw [hpre, sbsRowMeasure_def, Measure.pi_pi]
    have hJI : J.1 ⊆ I := Finset.mem_powerset.1 J.2
    calc
      (∏ i : ι, bernoulliMeasure true false (toUnit (p i) (hp0 i) (hp1 i))
          (if i ∈ I then (if i ∈ J.1 then ({true} : Set Bool) else {false}) else Set.univ))
          = ∏ i ∈ I, bernoulliMeasure true false (toUnit (p i) (hp0 i) (hp1 i))
              (if i ∈ J.1 then ({true} : Set Bool) else {false}) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ I)]
            simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
            have hcompl : (∏ i ∈ Finset.univ.filter (· ∉ I),
                bernoulliMeasure true false (toUnit (p i) (hp0 i) (hp1 i))
                  (if i ∈ I then (if i ∈ J.1 then ({true} : Set Bool) else {false})
                    else Set.univ)) = 1 := by
              refine Finset.prod_eq_one fun i hi ↦ ?_
              rw [ite_eq_right (Finset.mem_filter.1 hi).2, measure_univ]
            rw [hcompl, mul_one]
            exact Finset.prod_congr rfl fun i hi ↦ by rw [ite_eq_left hi]
      _ = (∏ j ∈ J.1, bernoulliMeasure true false (toUnit (p j) (hp0 j) (hp1 j)) {true}) *
            (∏ i ∈ I \ J.1,
              bernoulliMeasure true false (toUnit (p i) (hp0 i) (hp1 i)) {false}) := by
          rw [← Finset.prod_sdiff hJI, mul_comm]
          congr 1
          · exact Finset.prod_congr rfl fun j hj ↦ by rw [ite_eq_left hj]
          · exact Finset.prod_congr rfl fun i hi ↦ by
              rw [ite_eq_right (Finset.mem_sdiff.1 hi).2]
      _ = ((sbsRowTypeSimplex I p hp0 hp1).weights J : ℝ≥0∞) := by
          rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top
            (ENNReal.prod_ne_top fun _ _ ↦ measure_ne_top _ _)
            (ENNReal.prod_ne_top fun _ _ ↦ measure_ne_top _ _)) ENNReal.coe_ne_top]
          simp only [ENNReal.toReal_mul, ENNReal.toReal_prod, bernoulliMeasure_bool_singleton,
            ite_eq_right Bool.false_ne_true,
            ENNReal.coe_toReal, coe_sbsRowTypeSimplex_weights, sbsRowTypeWeight]
          congr 1
          · exact Finset.prod_congr rfl fun j _ ↦ ENNReal.toReal_ofReal (hp0 j)
          · exact Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (sub_nonneg.2 (hp1 i))
  have hX : ∀ n : Fin N, HasLaw (X n)
      (TauCeti.Probability.categoricalMeasure (sbsRowTypeSimplex I p hp0 hp1)) μ := by
    intro n
    rw [← hmap]
    exact (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
      HasLaw rowType ((sbsRowMeasure p hp0 hp1).map rowType) (sbsRowMeasure p hp0 hp1)).fun_comp
      (measurePreserving_eval (fun _ : Fin N ↦ sbsRowMeasure p hp0 hp1) n).hasLaw
  have hmult := hind.hasLaw_card_filter_multinomialMeasure hX Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hmult
  convert hmult using 1
  ext ω J
  simp [rowTypeCountSBS, X, rowType, Subtype.ext_iff]

/-- Under a column-homogeneous SBS, the covariance between the row-type counts for `J` and `J'`
in `I.powerset` equals `N * (p̃_J * (1 - p̃_J))` when `J = J'` and `-N * p̃_J * p̃_{J'}` when
`J ≠ J'`. -/
theorem sbs_rowType_covariance (N : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (J J' : I.powerset) :
    cov[fun ω ↦ (rowTypeCountSBS I ω J : ℝ), fun ω ↦ (rowTypeCountSBS I ω J' : ℝ);
      sbsMeasure N (fun _ ↦ p) (fun _ ↦ hp0) (fun _ ↦ hp1)] =
      (N : ℝ) * (if J = J' then sbsRowTypeWeight I p J * (1 - sbsRowTypeWeight I p J)
        else -(sbsRowTypeWeight I p J * sbsRowTypeWeight I p J')) := by
  have hLaw := hasLaw_rowTypeCountSBS N I p hp0 hp1
  have hcov := hLaw.covariance_fun_comp
    (f := fun k : I.powerset → ℕ ↦ (k J : ℝ))
    (g := fun k : I.powerset → ℕ ↦ (k J' : ℝ))
    (measurable_from_nat.comp (measurable_pi_apply J)).aemeasurable
    (measurable_from_nat.comp (measurable_pi_apply J')).aemeasurable
  rw [hcov, TauCeti.Probability.covariance_cast_apply_multinomialMeasure]
  simp only [coe_sbsRowTypeSimplex_weights]
  split_ifs with h
  · rw [h]
    ring
  · ring

/-! ### Row-Type Decomposition and Möbius Inversion -/

/-- Ground-truth co-occurrence count of column subset `S` in binary dataset `B`. -/
def trueCoocc {N : ℕ} {ι : Type*} [DecidableEq ι]
    (B : Fin N → Finset ι) (S : Finset ι) : ℕ :=
  (Finset.univ.filter fun n : Fin N ↦ S ⊆ B n).card

@[simp]
theorem trueCoocc_empty {N : ℕ} {ι : Type*} [DecidableEq ι] (B : Fin N → Finset ι) :
    trueCoocc B ∅ = N := by
  simp [trueCoocc]

/-- Count of rows in binary dataset `B` whose intersection with `I` equals `J`. -/
def rowTypeCount {N : ℕ} {ι : Type*} [DecidableEq ι]
    (B : Fin N → Finset ι) (I J : Finset ι) : ℕ :=
  (Finset.univ.filter fun n : Fin N ↦ B n ∩ I = J).card

/-- For `J ⊆ I`, the ground-truth co-occurrence count `trueCoocc B J` is the sum of
`rowTypeCount B I S` over all subsets `S` with `J ⊆ S ⊆ I`. -/
theorem trueCoocc_eq_sum_rowTypeCount {N : ℕ} {ι : Type*} [DecidableEq ι]
    (B : Fin N → Finset ι) {I J : Finset ι} (hJI : J ⊆ I) :
    trueCoocc B J = ∑ S ∈ I.powerset.filter (J ⊆ ·), rowTypeCount B I S := by
  rw [trueCoocc]
  have hmap : ∀ n ∈ Finset.univ.filter (fun n : Fin N ↦ J ⊆ B n),
      B n ∩ I ∈ I.powerset.filter (J ⊆ ·) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right,
      Finset.subset_inter (Finset.mem_filter.1 hn).2 hJI⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  rw [rowTypeCount]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hS.2.trans (h ▸ Finset.inter_subset_left), h⟩⟩

private lemma sum_neg_one_pow_card_sdiff {ι : Type*} [DecidableEq ι]
    (I J K : Finset ι) (hJI : J ⊆ I) :
    (∑ S ∈ I.powerset.filter (fun S ↦ J ⊆ S ∧ S ⊆ K),
        (-1 : ℤ) ^ (S.card - J.card)) =
      if K ∩ I = J then 1 else 0 := by
  by_cases hJK : J ⊆ K ∩ I
  · let D := (K ∩ I) \ J
    have hbij : (∑ S ∈ I.powerset.filter (fun S ↦ J ⊆ S ∧ S ⊆ K),
        (-1 : ℤ) ^ (S.card - J.card)) =
        ∑ T ∈ D.powerset, (-1 : ℤ) ^ T.card := by
      refine Finset.sum_bij (fun S _ ↦ S \ J) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff (Finset.subset_inter hS.2.2 hS.1) Finset.Subset.rfl
      · intro S₁ hS₁ S₂ hS₂ hEq
        have h₁ : J ⊆ S₁ := (Finset.mem_filter.1 hS₁).2.1
        have h₂ : J ⊆ S₂ := (Finset.mem_filter.1 hS₂).2.1
        rw [← Finset.union_sdiff_of_subset h₁, ← Finset.union_sdiff_of_subset h₂, hEq]
      · intro T hT
        rw [Finset.mem_powerset] at hT
        refine ⟨J ∪ T, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_,
          Finset.subset_union_left, ?_⟩, ?_⟩
        · exact Finset.union_subset hJI
            (hT.trans (Finset.sdiff_subset.trans Finset.inter_subset_right))
        · exact Finset.union_subset (hJK.trans Finset.inter_subset_left)
            (hT.trans (Finset.sdiff_subset.trans Finset.inter_subset_left))
        · refine Finset.union_sdiff_cancel_left ?_
          exact Finset.disjoint_left.2 fun x hxJ hxT ↦ (Finset.mem_sdiff.1 (hT hxT)).2 hxJ
      · intro S hS
        rw [Finset.card_sdiff_of_subset (Finset.mem_filter.1 hS).2.1]
    rw [hbij]
    have hprod : (∑ T ∈ D.powerset, (-1 : ℤ) ^ T.card) = (0 : ℤ) ^ D.card := by
      have h := Finset.prod_add (fun _ : ι ↦ (-1 : ℤ)) (fun _ : ι ↦ (1 : ℤ)) D
      simp only [neg_add_cancel, Finset.prod_const, one_pow, mul_one] at h
      exact h.symm
    rw [hprod]
    by_cases hD : D = ∅
    · have hKI : K ∩ I = J :=
        Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 hD) hJK
      simp [hD, hKI]
    · have hKI : K ∩ I ≠ J := fun h ↦ hD (by simp [D, h])
      rw [zero_pow (Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hD)),
        ite_eq_right hKI]
  · have hKI : K ∩ I ≠ J := fun h ↦ hJK (h ▸ Finset.Subset.rfl)
    rw [ite_eq_right hKI]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    exact (hJK (hS.2.1.trans (Finset.subset_inter hS.2.2 hS.1))).elim

/-- Alternating inclusion-exclusion formula expressing the slice row-type count `rowTypeCount B I J`
in terms of ground-truth co-occurrence counts `trueCoocc B S` for `J ⊆ S ⊆ I`, over `ℤ`. -/
theorem rowTypeCount_int_eq_sum_trueCoocc {N : ℕ} {ι : Type*} [DecidableEq ι]
    (B : Fin N → Finset ι) {I J : Finset ι} (hJI : J ⊆ I) :
    (rowTypeCount B I J : ℤ) =
      ∑ S ∈ I.powerset.filter (J ⊆ ·), (-1 : ℤ) ^ (S.card - J.card) * (trueCoocc B S : ℤ) := by
  symm
  calc
    (∑ S ∈ I.powerset.filter (J ⊆ ·), (-1 : ℤ) ^ (S.card - J.card) * (trueCoocc B S : ℤ))
        = ∑ S ∈ I.powerset.filter (J ⊆ ·),
            ∑ n : Fin N, if S ⊆ B n then (-1 : ℤ) ^ (S.card - J.card) else 0 := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [trueCoocc, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          split_ifs <;> simp
    _ = ∑ n : Fin N, ∑ S ∈ I.powerset.filter (J ⊆ ·),
          if S ⊆ B n then (-1 : ℤ) ^ (S.card - J.card) else 0 := Finset.sum_comm
    _ = ∑ n : Fin N, if B n ∩ I = J then (1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [← Finset.sum_filter, Finset.filter_filter]
          exact sum_neg_one_pow_card_sdiff I J (B n) hJI
    _ = (rowTypeCount B I J : ℤ) := by
          rw [rowTypeCount, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          split_ifs <;> simp

/-- Alternating inclusion-exclusion formula expressing the slice row-type count `rowTypeCount B I J`
in terms of ground-truth co-occurrence counts `trueCoocc B S` for `J ⊆ S ⊆ I`, over `ℝ`. -/
theorem rowTypeCount_eq_sum_trueCoocc {N : ℕ} {ι : Type*} [DecidableEq ι]
    (B : Fin N → Finset ι) {I J : Finset ι} (hJI : J ⊆ I) :
    (rowTypeCount B I J : ℝ) =
      ∑ S ∈ I.powerset.filter (J ⊆ ·), (-1 : ℝ) ^ (S.card - J.card) * (trueCoocc B S : ℝ) := by
  exact_mod_cast rowTypeCount_int_eq_sum_trueCoocc B hJI

/-! ### Perturbed Multi-Dimensional Histogram (PMDH) -/

/-- Perturbed Multi-Dimensional Histogram (PMDH) probability measure on `Fin N → ι → Bool`
induced by ground-truth dataset `B` with retention probability `q` and false-positive probability
`p`. -/
def pmdhMeasure {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin N → Finset ι) (p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Measure (Fin N → ι → Bool) :=
  sbsMeasure N (fun n i ↦ if i ∈ B n then q else p)
    (fun _ _ ↦ by split_ifs <;> assumption)
    (fun _ _ ↦ by split_ifs <;> assumption)

/-- Defining SBS representation of `pmdhMeasure`. -/
theorem pmdhMeasure_def {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin N → Finset ι) (p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    pmdhMeasure B p q hp0 hp1 hq0 hq1 =
      sbsMeasure N (fun n i ↦ if i ∈ B n then q else p)
        (fun _ _ ↦ by split_ifs <;> assumption)
        (fun _ _ ↦ by split_ifs <;> assumption) := (rfl)

instance isProbabilityMeasure_pmdhMeasure {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin N → Finset ι) (p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (pmdhMeasure B p q hp0 hp1 hq0 hq1) := by
  rw [pmdhMeasure_def]
  infer_instance

/-- Number of ground-truth rows in `B` whose intersection with `I` has cardinality `b`. -/
def pmdhBinomialCount {N : ℕ} {ι : Type*} [DecidableEq ι]
    (B : Fin N → Finset ι) (I : Finset ι) (b : ℕ) : ℕ :=
  ∑ J ∈ I.powerset.filter (fun J ↦ J.card = b), rowTypeCount B I J

/-- Direct row-filter characterization of `pmdhBinomialCount`. -/
theorem pmdhBinomialCount_eq_card_filter {N : ℕ} {ι : Type*} [DecidableEq ι]
    (B : Fin N → Finset ι) (I : Finset ι) (b : ℕ) :
    pmdhBinomialCount B I b =
      (Finset.univ.filter fun n : Fin N ↦ (B n ∩ I).card = b).card := by
  rw [pmdhBinomialCount]
  have hmap : ∀ n ∈ Finset.univ.filter (fun n : Fin N ↦ (B n ∩ I).card = b),
      B n ∩ I ∈ I.powerset.filter (fun J ↦ J.card = b) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, (Finset.mem_filter.1 hn).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  obtain ⟨_, hJb⟩ := Finset.mem_filter.1 hJ
  rw [rowTypeCount]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨h ▸ hJb, h⟩, fun h ↦ h.2⟩

/-- Alternating inclusion-exclusion formula for `pmdhBinomialCount B I b` in terms of
ground-truth co-occurrence counts `trueCoocc B S`. -/
theorem pmdhBinomialCount_int_eq_sum_trueCoocc {N : ℕ} {ι : Type*} [DecidableEq ι]
    (B : Fin N → Finset ι) (I : Finset ι) (b : ℕ) :
    (pmdhBinomialCount B I b : ℤ) =
      ∑ S ∈ I.powerset.filter (fun S ↦ b ≤ S.card),
        (-1 : ℤ) ^ (S.card - b) * (Nat.choose S.card b : ℤ) * (trueCoocc B S : ℤ) := by
  rw [pmdhBinomialCount, Nat.cast_sum]
  have hrow : (∑ J ∈ I.powerset.filter (fun J ↦ J.card = b), (rowTypeCount B I J : ℤ)) =
      ∑ J ∈ I.powerset.filter (fun J ↦ J.card = b),
        ∑ S ∈ I.powerset.filter (J ⊆ ·), (-1 : ℤ) ^ (S.card - b) * (trueCoocc B S : ℤ) := by
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hJ
    rw [rowTypeCount_int_eq_sum_trueCoocc B hJ.1]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [hJ.2]
  rw [hrow]
  have hite : ∀ (P : Prop) [Decidable P] (s : Finset (Finset ι)) (g : Finset ι → ℤ),
      (if P then ∑ x ∈ s, g x else 0) = ∑ x ∈ s, if P then g x else 0 :=
    fun P _ s g ↦ by split_ifs <;> simp
  simp_rw [Finset.sum_filter, hite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mem_powerset] at hS
  have hinner : (∑ J ∈ I.powerset,
      if J.card = b then if J ⊆ S then (-1 : ℤ) ^ (S.card - b) * (trueCoocc B S : ℤ) else 0
      else 0) =
      ∑ J ∈ S.powersetCard b, (-1 : ℤ) ^ (S.card - b) * (trueCoocc B S : ℤ) := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext J
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨_, hJb⟩, hJS⟩ ↦ ⟨hJS, hJb⟩,
      fun ⟨hJS, hJb⟩ ↦ ⟨⟨hJS.trans hS, hJb⟩, hJS⟩⟩
  rw [hinner, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  by_cases hb : b ≤ S.card
  · rw [ite_eq_left hb]
    ring
  · rw [ite_eq_right hb, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hb)]
    simp

/-- Success probability `q ^ b * p ^ (k - b)` in `[0, 1]` for a row of `I` containing `b`
ground-truth positive bits. -/
def pmdhCellProb (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (k b : ℕ) : unitInterval :=
  ⟨q ^ b * p ^ (k - b), by positivity, by
    calc
      q ^ b * p ^ (k - b) ≤ 1 * 1 :=
        mul_le_mul (pow_le_one₀ hq0 hq1) (pow_le_one₀ hp0 hp1) (by positivity) zero_le_one
      _ = 1 := one_mul 1⟩

@[simp]
theorem coe_pmdhCellProb (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (k b : ℕ) :
    (pmdhCellProb p q hp0 hp1 hq0 hq1 k b : ℝ) = q ^ b * p ^ (k - b) := (rfl)

@[ext]
private structure ProbMeasureNat where
  toMeasure : Measure ℕ
  isProb : IsProbabilityMeasure toMeasure

private instance : CommMonoid ProbMeasureNat where
  mul μ ν :=
    have _ := μ.isProb
    have _ := ν.isProb
    ⟨μ.toMeasure ∗ ν.toMeasure, inferInstance⟩
  one := ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
  mul_assoc μ ν ρ := by
    have _ := ν.isProb
    have _ := ρ.isProb
    ext1
    exact Measure.conv_assoc μ.toMeasure ν.toMeasure ρ.toMeasure
  one_mul μ := by
    have _ := μ.isProb
    ext1
    exact Measure.dirac_zero_conv μ.toMeasure
  mul_one μ := by
    have _ := μ.isProb
    ext1
    exact Measure.conv_dirac_zero μ.toMeasure
  mul_comm μ ν := by
    have _ := μ.isProb
    have _ := ν.isProb
    ext1
    exact Measure.conv_comm μ.toMeasure ν.toMeasure

/-- Finite additive convolution of a family of probability measures on `ℕ` over a `Finset`. -/
def convFinset {κ : Type*} (s : Finset κ) (μ : κ → Measure ℕ)
    [∀ i, IsProbabilityMeasure (μ i)] : Measure ℕ :=
  (∏ i ∈ s, (⟨μ i, inferInstance⟩ : ProbMeasureNat)).toMeasure

@[simp]
theorem convFinset_empty {κ : Type*} (μ : κ → Measure ℕ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    convFinset ∅ μ = Measure.dirac 0 := by
  simp only [convFinset, Finset.prod_empty]
  rfl

@[simp]
theorem convFinset_insert {κ : Type*} [DecidableEq κ] {i : κ} {s : Finset κ} (hi : i ∉ s)
    (μ : κ → Measure ℕ) [∀ j, IsProbabilityMeasure (μ j)] :
    convFinset (insert i s) μ = μ i ∗ convFinset s μ := by
  simp only [convFinset, Finset.prod_insert hi]
  rfl

instance isProbabilityMeasure_convFinset {κ : Type*} (s : Finset κ) (μ : κ → Measure ℕ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (convFinset s μ) :=
  (∏ i ∈ s, (⟨μ i, inferInstance⟩ : ProbMeasureNat)).isProb

private theorem hasLaw_pmdh_row_indicator {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin N → Finset ι) (I : Finset ι) (p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : Fin N} {b : ℕ} (hb : (B n ∩ I).card = b) :
    HasLaw (fun ω : Fin N → ι → Bool ↦ ∏ j ∈ I, if ω n j then 1 else 0)
      (bernoulliMeasure (1 : ℕ) 0 (pmdhCellProb p q hp0 hp1 hq0 hq1 I.card b))
      (pmdhMeasure B p q hp0 hp1 hq0 hq1) := by
  let μ := pmdhMeasure B p q hp0 hp1 hq0 hq1
  let X : (Fin N → ι → Bool) → ℕ := fun ω ↦ ∏ j ∈ I, if ω n j then 1 else 0
  have hX01 : ∀ ω, X ω = 0 ∨ X ω = 1 := by
    intro ω
    by_cases h : ∀ j ∈ I, ω n j = true
    · exact Or.inr (Finset.prod_eq_one fun j hj ↦ ite_eq_left (h j hj))
    · push Not at h
      obtain ⟨j, hj, hfalse⟩ := h
      exact Or.inl (Finset.prod_eq_zero hj (ite_eq_right hfalse))
  have hX1 : ∀ ω, X ω = 1 ↔ ∀ j ∈ I, ω n j = true := by
    intro ω
    refine ⟨fun h1 j hj ↦ ?_,
      fun h ↦ Finset.prod_eq_one fun j hj ↦ ite_eq_left (h j hj)⟩
    by_contra hfalse
    have h0 : X ω = 0 := Finset.prod_eq_zero hj (ite_eq_right hfalse)
    omega
  have hprob : μ {ω | X ω = 1} =
      (unitInterval.toNNReal (pmdhCellProb p q hp0 hp1 hq0 hq1 I.card b) : ℝ≥0∞) := by
    have hset : {ω : Fin N → ι → Bool | X ω = 1} =
        (fun ω : Fin N → ι → Bool ↦ ω n) ⁻¹'
          (Set.univ.pi fun j ↦ if j ∈ I then ({true} : Set Bool) else Set.univ) := by
      ext ω
      simp only [Set.mem_ofPred_eq, hX1, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
        forall_true_left]
      exact ⟨fun h j ↦ by split_ifs with hj <;> simp [h, hj],
        fun h j hj ↦ by simpa [hj] using h j⟩
    have hmp := measurePreserving_eval
      (fun m : Fin N ↦ sbsRowMeasure (fun i ↦ if i ∈ B m then q else p)
        (fun _ ↦ by split_ifs <;> assumption) (fun _ ↦ by split_ifs <;> assumption)) n
    change μ {ω | X ω = 1} = _
    dsimp only [μ, pmdhMeasure, sbsMeasure]
    have hmeasPi : MeasurableSet
        (Set.univ.pi fun j : ι ↦ if j ∈ I then ({true} : Set Bool) else Set.univ) :=
      MeasurableSet.univ_pi fun _ ↦ by split_ifs <;> exact MeasurableSet.of_discrete
    rw [hset, hmp.measure_preimage hmeasPi.nullMeasurableSet, sbsRowMeasure_def, Measure.pi_pi]
    have hsplit : (∏ j : ι, bernoulliMeasure true false
        (toUnit (if j ∈ B n then q else p)
          (by split_ifs <;> assumption) (by split_ifs <;> assumption))
        (if j ∈ I then ({true} : Set Bool) else Set.univ)) =
        ∏ j ∈ I, ENNReal.ofReal (if j ∈ B n then q else p) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ I)]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hcompl : (∏ j ∈ Finset.univ.filter (· ∉ I), bernoulliMeasure true false
          (toUnit (if j ∈ B n then q else p)
            (by split_ifs <;> assumption) (by split_ifs <;> assumption))
          (if j ∈ I then ({true} : Set Bool) else Set.univ)) = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        rw [ite_eq_right (Finset.mem_filter.1 hj).2, measure_univ]
      rw [hcompl, mul_one]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [ite_eq_left hj, bernoulliMeasure_bool_singleton, ite_eq_left (rfl : true = true)]
      rfl
    rw [hsplit, ← Finset.prod_sdiff (s₁ := B n ∩ I) (s₂ := I) Finset.inter_subset_right]
    have hqprod : (∏ j ∈ B n ∩ I, ENNReal.ofReal (if j ∈ B n then q else p)) =
        ENNReal.ofReal (q ^ b) := by
      have hcongr : (∏ j ∈ B n ∩ I, ENNReal.ofReal (if j ∈ B n then q else p)) =
          ∏ _ ∈ B n ∩ I, ENNReal.ofReal q :=
        Finset.prod_congr rfl fun j hj ↦ by rw [ite_eq_left (Finset.mem_inter.1 hj).1]
      rw [hcongr, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ hq0), Finset.prod_const, hb]
    have hpprod : (∏ j ∈ I \ (B n ∩ I), ENNReal.ofReal (if j ∈ B n then q else p)) =
        ENNReal.ofReal (p ^ (I.card - b)) := by
      have hcard : (I \ (B n ∩ I)).card = I.card - b := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hb]
      have hcongr : (∏ j ∈ I \ (B n ∩ I), ENNReal.ofReal (if j ∈ B n then q else p)) =
          ∏ _ ∈ I \ (B n ∩ I), ENNReal.ofReal p := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hnot : j ∉ B n := fun hjn ↦
          (Finset.mem_sdiff.1 hj).2 (Finset.mem_inter.2 ⟨hjn, (Finset.mem_sdiff.1 hj).1⟩)
        rw [ite_eq_right hnot]
      rw [hcongr, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ hp0), Finset.prod_const, hcard]
    rw [hqprod, hpprod, ← ENNReal.ofReal_mul (pow_nonneg hp0 (I.card - b)),
      mul_comm (p ^ (I.card - b)) (q ^ b)]
    rw [← ENNReal.toReal_eq_toReal_iff' ENNReal.ofReal_ne_top ENNReal.coe_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hq0 b) (pow_nonneg hp0 (I.card - b))),
      ENNReal.coe_toReal]
    rfl
  have hmeasX : Measurable X :=
    Finset.measurable_prod I fun j _ ↦
      (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℕ) else 0)).comp
        ((measurable_pi_apply j).comp (measurable_pi_apply n))
  refine ⟨hmeasX.aemeasurable, ?_⟩
  refine eq_bernoulliMeasure (fun s _ h1 h0 ↦ ?_) (fun s _ h1 h0 ↦ ?_)
    (fun s _ h1 h0 ↦ ?_) (fun s _ h1 h0 ↦ ?_)
  · have huniv : X ⁻¹' s = Set.univ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      rcases hX01 ω with h | h <;> simp [h, h0, h1]
    rw [Measure.map_apply hmeasX (MeasurableSet.of_discrete), huniv, measure_univ]
  · have hset : X ⁻¹' s = {ω | X ω = 1} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rcases hX01 ω with h | h <;> simp [h, h0, h1]
    rw [Measure.map_apply hmeasX (MeasurableSet.of_discrete), hset, hprob]
  · have hset : X ⁻¹' s = {ω | X ω = 1}ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq]
      rcases hX01 ω with h | h <;> simp [h, h0, h1]
    rw [Measure.map_apply hmeasX (MeasurableSet.of_discrete), hset,
      measure_compl (MeasurableSet.of_discrete) (measure_ne_top μ _), measure_univ, hprob]
    rw [← ENNReal.toReal_eq_toReal_iff'
      (ENNReal.sub_ne_top ENNReal.one_ne_top) ENNReal.coe_ne_top,
      ENNReal.toReal_sub_of_le (hprob ▸ prob_le_one) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.coe_toReal, ENNReal.coe_toReal]
    rfl
  · have hempty : X ⁻¹' s = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      rcases hX01 ω with h | h <;> simp [h, h0, h1]
    rw [Measure.map_apply hmeasX (MeasurableSet.of_discrete), hempty, measure_empty]

/-- Under the PMDH measure, the co-occurrence count `cooccCountNat I` has the law of the
independent sum (convolution) over `b ∈ Finset.range (I.card + 1)` of binomial distributions with
trial count `pmdhBinomialCount B I b` and success probability `q ^ b * p ^ (I.card - b)`. -/
theorem pmdh_cooccCountNat_hasLaw {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin N → Finset ι) (I : Finset ι) (p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    HasLaw (cooccCountNat I)
      (convFinset (Finset.range (I.card + 1)) fun b ↦
        ProbabilityTheory.binomial (pmdhBinomialCount B I b)
          (pmdhCellProb p q hp0 hp1 hq0 hq1 I.card b))
      (pmdhMeasure B p q hp0 hp1 hq0 hq1) := by
  let μ := pmdhMeasure B p q hp0 hp1 hq0 hq1
  let rowInd : Fin N → (Fin N → ι → Bool) → ℕ :=
    fun n ω ↦ ∏ j ∈ I, if ω n j then 1 else 0
  have hmeasRowInd : ∀ n : Fin N, Measurable (rowInd n) := fun n ↦
    Finset.measurable_prod I fun j _ ↦
      (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℕ) else 0)).comp
        ((measurable_pi_apply j).comp (measurable_pi_apply n))
  let rowSlice : ℕ → Finset (Fin N) :=
    fun b ↦ Finset.univ.filter fun n : Fin N ↦ (B n ∩ I).card = b
  let binLaw : ℕ → Measure ℕ := fun b ↦
    ProbabilityTheory.binomial (pmdhBinomialCount B I b)
      (pmdhCellProb p q hp0 hp1 hq0 hq1 I.card b)
  have hindRows : iIndepFun rowInd μ := by
    let μRow : Fin N → Measure (ι → Bool) := fun m ↦
      sbsRowMeasure (fun i ↦ if i ∈ B m then q else p)
        (fun _ ↦ by split_ifs <;> assumption) (fun _ ↦ by split_ifs <;> assumption)
    exact iIndepFun_pi (μ := μRow)
      (X := fun (_ : Fin N) (row : ι → Bool) ↦ (∏ j ∈ I, if row j then 1 else 0 : ℕ))
      fun _ ↦ Measurable.of_discrete.aemeasurable
  have hsliceLaw : ∀ b : ℕ,
      HasLaw (fun ω ↦ ∑ n ∈ rowSlice b, rowInd n ω) (binLaw b) μ := by
    intro b
    have hsub : iIndepFun (fun (n : ↥(rowSlice b)) ω ↦ rowInd n.1 ω) μ :=
      hindRows.precomp Subtype.val_injective
    have hbern : ∀ n : ↥(rowSlice b), HasLaw (fun ω ↦ rowInd n.1 ω)
        (bernoulliMeasure (1 : ℕ) 0 (pmdhCellProb p q hp0 hp1 hq0 hq1 I.card b)) μ :=
      fun n ↦ hasLaw_pmdh_row_indicator B I p q hp0 hp1 hq0 hq1 (Finset.mem_filter.1 n.2).2
    have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hsub hbern
    rw [Fintype.card_coe, ← pmdhBinomialCount_eq_card_filter] at hsum
    convert hsum using 1
    ext ω
    exact (Finset.sum_coe_sort (rowSlice b) (fun n ↦ rowInd n ω)).symm
  have hdisj : Pairwise (Function.onFun Disjoint rowSlice) := by
    intro b₁ b₂ hb
    refine Finset.disjoint_left.2 fun n hn₁ hn₂ ↦ hb ?_
    exact (Finset.mem_filter.1 hn₁).2.symm.trans (Finset.mem_filter.1 hn₂).2
  have hconv : ∀ s : Finset ℕ,
      HasLaw (fun ω ↦ ∑ b ∈ s, ∑ n ∈ rowSlice b, rowInd n ω) (convFinset s binLaw) μ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty, convFinset_empty]
        exact hasLaw_dirac_of_ae_eq (.of_forall fun _ ↦ rfl)
    | @insert b s hb ih =>
        have hDisjSet : Disjoint (rowSlice b) (s.biUnion rowSlice) := by
          rw [Finset.disjoint_biUnion_right]
          intro b' hb'
          exact hdisj (fun h ↦ hb (h ▸ hb'))
        have hindPair := hindRows.indepFun_finset (rowSlice b) (s.biUnion rowSlice)
          hDisjSet hmeasRowInd
        have hindSums : IndepFun
            (fun ω ↦ ∑ n ∈ rowSlice b, rowInd n ω)
            (fun ω ↦ ∑ b' ∈ s, ∑ n ∈ rowSlice b', rowInd n ω) μ := by
          have hcomp := hindPair.comp
            (φ := fun z : ↥(rowSlice b) → ℕ ↦ ∑ n : ↥(rowSlice b), z n)
            (ψ := fun z : ↥(s.biUnion rowSlice) → ℕ ↦ ∑ n : ↥(s.biUnion rowSlice), z n)
            (Finset.measurable_sum Finset.univ fun n _ ↦ measurable_pi_apply n)
            (Finset.measurable_sum Finset.univ fun n _ ↦ measurable_pi_apply n)
          have hL : (fun z : ↥(rowSlice b) → ℕ ↦ ∑ n : ↥(rowSlice b), z n) ∘
              (fun ω (n : ↥(rowSlice b)) ↦ rowInd n.1 ω) =
              fun ω ↦ ∑ n ∈ rowSlice b, rowInd n ω := by
            ext ω
            exact Finset.sum_coe_sort (rowSlice b) (fun n ↦ rowInd n ω)
          have hR : (fun z : ↥(s.biUnion rowSlice) → ℕ ↦ ∑ n : ↥(s.biUnion rowSlice), z n) ∘
              (fun ω (n : ↥(s.biUnion rowSlice)) ↦ rowInd n.1 ω) =
              fun ω ↦ ∑ b' ∈ s, ∑ n ∈ rowSlice b', rowInd n ω := by
            ext ω
            simp only [Function.comp_apply]
            rw [Finset.sum_coe_sort (s.biUnion rowSlice) (fun n ↦ rowInd n ω),
              Finset.sum_biUnion (fun b₁ _ b₂ _ hne ↦ hdisj hne)]
          rw [hL, hR] at hcomp
          exact hcomp
        have hadd := hindSums.hasLaw_add (hsliceLaw b) ih
        rw [convFinset_insert hb]
        convert hadd using 1
        ext ω
        exact Finset.sum_insert hb
  have huniv : (Finset.range (I.card + 1)).biUnion rowSlice = Finset.univ := by
    ext n
    rw [Finset.mem_biUnion]
    refine ⟨fun _ ↦ Finset.mem_univ n, fun _ ↦ ?_⟩
    exact ⟨(B n ∩ I).card, Finset.mem_range.2
      (Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right)),
      Finset.mem_filter.2 ⟨Finset.mem_univ n, rfl⟩⟩
  have hcoocc : (fun ω ↦ ∑ b ∈ Finset.range (I.card + 1), ∑ n ∈ rowSlice b, rowInd n ω) =
      cooccCountNat I := by
    ext ω
    rw [← Finset.sum_biUnion (fun b₁ _ b₂ _ hne ↦ hdisj hne), huniv]
    rfl
  rw [← hcoocc]
  exact hconv (Finset.range (I.card + 1))

private lemma prod_add_indicator_subset {ι : Type*} [DecidableEq ι]
    (U B_n : Finset ι) (p q : ℝ) :
    (∏ j ∈ U, (if j ∈ B_n then q else p)) =
      ∑ S ∈ U.powerset,
        (if S ⊆ B_n then (1 : ℝ) else 0) * (q - p) ^ S.card * p ^ (U.card - S.card) := by
  have hrew : ∀ j, (if j ∈ B_n then q else p) = (if j ∈ B_n then q - p else 0) + p := by
    intro j
    split_ifs <;> ring
  simp_rw [hrew]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mem_powerset] at hS
  have hcard : (U \ S).card = U.card - S.card := Finset.card_sdiff_of_subset hS
  have hp : (∏ _ ∈ U \ S, p) = p ^ (U.card - S.card) := by
    rw [Finset.prod_const, hcard]
  rw [hp]
  by_cases hSB : S ⊆ B_n
  · rw [ite_eq_left hSB, one_mul]
    have hprod : (∏ j ∈ S, if j ∈ B_n then q - p else 0) = (q - p) ^ S.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun j hj ↦ ite_eq_left (hSB hj)
    rw [hprod]
  · rw [ite_eq_right hSB, zero_mul, zero_mul]
    rw [Finset.not_subset] at hSB
    obtain ⟨j, hjS, hjB⟩ := hSB
    rw [Finset.prod_eq_zero hjS (ite_eq_right hjB), zero_mul]

/-- Expected value of the co-occurrence count `cooccCount I` under the PMDH measure. -/
theorem pmdh_exp_coocc {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin N → Finset ι) (I : Finset ι) (p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∫ ω, cooccCount I ω ∂pmdhMeasure B p q hp0 hp1 hq0 hq1 =
      ∑ S ∈ I.powerset, (q - p) ^ S.card * p ^ (I.card - S.card) * (trueCoocc B S : ℝ) := by
  let μ := pmdhMeasure B p q hp0 hp1 hq0 hq1
  change ∫ ω, ∑ n : Fin N, (∏ j ∈ I, if ω n j then (1 : ℝ) else 0) ∂μ = _
  rw [integral_finsetSum Finset.univ fun n _ ↦
    (memLp_two_of_fintype (measurable_row_prod n I)).integrable one_le_two]
  have hrow : ∀ n : Fin N,
      (∫ ω, (∏ j ∈ I, if ω n j then (1 : ℝ) else 0) ∂μ) =
        ∑ S ∈ I.powerset,
          (if S ⊆ B n then (1 : ℝ) else 0) * (q - p) ^ S.card * p ^ (I.card - S.card) := by
    intro n
    dsimp only [μ, pmdhMeasure]
    rw [sbsMeasure_integral_row_prod N (fun m i ↦ if i ∈ B m then q else p)
      (fun _ _ ↦ by split_ifs <;> assumption) (fun _ _ ↦ by split_ifs <;> assumption) n I]
    exact prod_add_indicator_subset I (B n) p q
  simp_rw [hrow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [trueCoocc, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs <;> simp

private lemma pmdh_row_cov_expand {ι : Type*} [DecidableEq ι]
    (J J' B_n : Finset ι) (p q : ℝ) :
    (∏ j ∈ J ∪ J', (if j ∈ B_n then q else p)) *
        (1 - ∏ j ∈ J ∩ J', (if j ∈ B_n then q else p)) =
      ∑ S ∈ (J ∪ J').powerset,
        (if S ⊆ B_n then (1 : ℝ) else 0) * (q - p) ^ S.card * p ^ ((J ∪ J').card - S.card) *
          (1 - (q + p) ^ (S ∩ (J ∩ J')).card *
            p ^ ((J ∩ J').card - (S ∩ (J ∩ J')).card)) := by
  let U := J ∪ J'
  let V := J ∩ J'
  have hVU : V ⊆ U := Finset.inter_subset_union
  let a : ι → ℝ := fun j ↦ if j ∈ B_n then q else p
  have hprodUV : (∏ j ∈ U, a j) * (1 - ∏ j ∈ V, a j) =
      (∏ j ∈ U, a j) - (∏ j ∈ U \ V, a j) * (∏ j ∈ V, a j ^ 2) := by
    have hsplit : ∏ j ∈ U, a j = (∏ j ∈ U \ V, a j) * (∏ j ∈ V, a j) :=
      (Finset.prod_sdiff hVU).symm
    have hsq : (∏ j ∈ V, a j) * (∏ j ∈ V, a j) = ∏ j ∈ V, a j ^ 2 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ (sq (a j)).symm
    calc
      (∏ j ∈ U, a j) * (1 - ∏ j ∈ V, a j)
          = (∏ j ∈ U, a j) - (∏ j ∈ U, a j) * (∏ j ∈ V, a j) := by ring
      _ = (∏ j ∈ U, a j) - (∏ j ∈ U \ V, a j) * ((∏ j ∈ V, a j) * (∏ j ∈ V, a j)) := by
          nth_rw 2 [hsplit]
          ring
      _ = (∏ j ∈ U, a j) - (∏ j ∈ U \ V, a j) * (∏ j ∈ V, a j ^ 2) := by rw [hsq]
  have hterm1 : (∏ j ∈ U, a j) =
      ∑ S ∈ U.powerset,
        (if S ⊆ B_n then (1 : ℝ) else 0) * (q - p) ^ S.card * p ^ (U.card - S.card) :=
    prod_add_indicator_subset U B_n p q
  have ha2 : ∀ j, a j ^ 2 = if j ∈ B_n then q ^ 2 else p ^ 2 := fun j ↦ by
    dsimp only [a]
    split_ifs <;> rfl
  have hprodV2 : (∏ j ∈ V, a j ^ 2) =
      ∑ S₂ ∈ V.powerset,
        (if S₂ ⊆ B_n then (1 : ℝ) else 0) * (q ^ 2 - p ^ 2) ^ S₂.card *
          (p ^ 2) ^ (V.card - S₂.card) := by
    simp_rw [ha2]
    exact prod_add_indicator_subset V B_n (p ^ 2) (q ^ 2)
  have hterm2 : (∏ j ∈ U \ V, a j) * (∏ j ∈ V, a j ^ 2) =
      ∑ S ∈ U.powerset,
        (if S ⊆ B_n then (1 : ℝ) else 0) * (q - p) ^ S.card * p ^ (U.card - S.card) *
          ((q + p) ^ (S ∩ V).card * p ^ (V.card - (S ∩ V).card)) := by
    rw [prod_add_indicator_subset (U \ V) B_n p q, hprodV2, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun (x : Finset ι × Finset ι) _ ↦ x.1 ∪ x.2) ?_ ?_ ?_ ?_
    · rintro ⟨S₁, S₂⟩ hx
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hx
      exact Finset.mem_powerset.2 (Finset.union_subset (hx.1.trans Finset.sdiff_subset)
        (hx.2.trans hVU))
    · rintro ⟨S₁, S₂⟩ hx ⟨T₁, T₂⟩ hy hEq
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hx hy
      have hdisj₁ : Disjoint S₁ V :=
        Finset.disjoint_left.2 fun x hx₁ hxV ↦ (Finset.mem_sdiff.1 (hx.1 hx₁)).2 hxV
      have hdisj₂ : Disjoint T₁ V :=
        Finset.disjoint_left.2 fun x hx₁ hxV ↦ (Finset.mem_sdiff.1 (hy.1 hx₁)).2 hxV
      have h1 : S₁ = T₁ := by
        have h := congrArg (· \ V) hEq
        simpa [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_iff_disjoint.2 hdisj₁,
          Finset.sdiff_eq_self_iff_disjoint.2 hdisj₂, Finset.sdiff_eq_empty_iff_subset.2 hx.2,
          Finset.sdiff_eq_empty_iff_subset.2 hy.2] using h
      have h2 : S₂ = T₂ := by
        have h := congrArg (· ∩ V) hEq
        simpa [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.1 hdisj₁,
          Finset.disjoint_iff_inter_eq_empty.1 hdisj₂,
          Finset.inter_eq_left.2 hx.2, Finset.inter_eq_left.2 hy.2] using h
      exact Prod.ext h1 h2
    · intro S hS
      rw [Finset.mem_powerset] at hS
      refine ⟨(S \ V, S ∩ V), Finset.mem_product.2 ⟨Finset.mem_powerset.2
        (Finset.sdiff_subset_sdiff hS Finset.Subset.rfl),
        Finset.mem_powerset.2 Finset.inter_subset_right⟩, Finset.sdiff_union_inter S V⟩
    · rintro ⟨S₁, S₂⟩ hx
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hx
      have hdisjV : Disjoint S₁ V :=
        Finset.disjoint_left.2 fun x hx₁ hxV ↦ (Finset.mem_sdiff.1 (hx.1 hx₁)).2 hxV
      have hdisjS : Disjoint S₁ S₂ := hdisjV.mono_right hx.2
      have hinter : (S₁ ∪ S₂) ∩ V = S₂ := by
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.1 hdisjV, Finset.empty_union,
          Finset.inter_eq_left.2 hx.2]
      have hcardS : (S₁ ∪ S₂).card = S₁.card + S₂.card :=
        Finset.card_union_of_disjoint hdisjS
      have hle₁ : S₁.card ≤ (U \ V).card := Finset.card_le_card hx.1
      have hle₂ : S₂.card ≤ V.card := Finset.card_le_card hx.2
      have hcardUV : (U \ V).card = U.card - V.card := Finset.card_sdiff_of_subset hVU
      have hleV : V.card ≤ U.card := Finset.card_le_card hVU
      have hpowExp : ((U \ V).card - S₁.card) + (V.card - S₂.card) =
          U.card - (S₁ ∪ S₂).card := by
        omega
      rw [hinter, hcardS]
      have hqp : (q ^ 2 - p ^ 2) ^ S₂.card = (q - p) ^ S₂.card * (q + p) ^ S₂.card := by
        rw [← mul_pow]
        congr 1
        ring
      have hp2 : (p ^ 2) ^ (V.card - S₂.card) =
          p ^ (V.card - S₂.card) * p ^ (V.card - S₂.card) := by
        rw [← pow_mul, two_mul, pow_add]
      by_cases hB : S₁ ∪ S₂ ⊆ B_n
      · have hB₁ : S₁ ⊆ B_n := Finset.subset_union_left.trans hB
        have hB₂ : S₂ ⊆ B_n := Finset.subset_union_right.trans hB
        rw [ite_eq_left hB₁, ite_eq_left hB₂, ite_eq_left hB, one_mul, one_mul, one_mul]
        rw [hqp, hp2]
        calc
          (q - p) ^ S₁.card * p ^ ((U \ V).card - S₁.card) *
              ((q - p) ^ S₂.card * (q + p) ^ S₂.card *
                (p ^ (V.card - S₂.card) * p ^ (V.card - S₂.card)))
              = ((q - p) ^ S₁.card * (q - p) ^ S₂.card) *
                  (p ^ ((U \ V).card - S₁.card) * p ^ (V.card - S₂.card)) *
                  ((q + p) ^ S₂.card * p ^ (V.card - S₂.card)) := by ring
          _ = (q - p) ^ (S₁.card + S₂.card) *
                  p ^ (((U \ V).card - S₁.card) + (V.card - S₂.card)) *
                  ((q + p) ^ S₂.card * p ^ (V.card - S₂.card)) := by
                rw [← pow_add, ← pow_add]
          _ = (q - p) ^ (S₁.card + S₂.card) * p ^ (U.card - (S₁.card + S₂.card)) *
                  ((q + p) ^ S₂.card * p ^ (V.card - S₂.card)) := by
                rw [← hcardS, hpowExp]
      · rw [ite_eq_right hB, zero_mul, zero_mul, zero_mul]
        by_cases hB₁ : S₁ ⊆ B_n
        · have hB₂ : ¬ S₂ ⊆ B_n := fun h ↦ hB (Finset.union_subset hB₁ h)
          rw [ite_eq_right hB₂]
          simp
        · rw [ite_eq_right hB₁]
          simp
  rw [hprodUV, hterm1, hterm2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  ring

/-- Covariance between the co-occurrence counts `cooccCount J` and `cooccCount J'` under the
PMDH measure. -/
theorem pmdh_cov_coocc {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin N → Finset ι) (J J' : Finset ι) (p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    cov[cooccCount J, cooccCount J'; pmdhMeasure B p q hp0 hp1 hq0 hq1] =
      ∑ S ∈ (J ∪ J').powerset,
        (trueCoocc B S : ℝ) * (q - p) ^ S.card * p ^ ((J ∪ J').card - S.card) *
          (1 - (q + p) ^ (S ∩ (J ∩ J')).card *
            p ^ ((J ∩ J').card - (S ∩ (J ∩ J')).card)) := by
  let μ := pmdhMeasure B p q hp0 hp1 hq0 hq1
  change cov[fun ω ↦ ∑ n : Fin N, ∏ j ∈ J, if ω n j then (1 : ℝ) else 0,
    fun ω ↦ ∑ m : Fin N, ∏ j ∈ J', if ω m j then (1 : ℝ) else 0; μ] = _
  rw [covariance_fun_sum_fun_sum
    (fun n ↦ memLp_two_of_fintype (measurable_row_prod n J))
    (fun m ↦ memLp_two_of_fintype (measurable_row_prod m J'))]
  have hdiag : ∀ n : Fin N,
      (∑ m : Fin N, cov[fun ω ↦ ∏ j ∈ J, if ω n j then (1 : ℝ) else 0,
        fun ω ↦ ∏ j ∈ J', if ω m j then (1 : ℝ) else 0; μ]) =
        ∑ S ∈ (J ∪ J').powerset,
          (if S ⊆ B n then (1 : ℝ) else 0) * (q - p) ^ S.card * p ^ ((J ∪ J').card - S.card) *
            (1 - (q + p) ^ (S ∩ (J ∩ J')).card *
              p ^ ((J ∩ J').card - (S ∩ (J ∩ J')).card)) := by
    intro n
    rw [Finset.sum_eq_single n]
    · dsimp only [μ, pmdhMeasure]
      rw [sbs_row_prod_covariance N (fun m i ↦ if i ∈ B m then q else p)
        (fun _ _ ↦ by split_ifs <;> assumption) (fun _ _ ↦ by split_ifs <;> assumption) n J J']
      exact pmdh_row_cov_expand J J' (B n) p q
    · intro m _ hmn
      exact (indepFun_sbs_row_prod (fun m i ↦ if i ∈ B m then q else p)
        (fun _ _ ↦ by split_ifs <;> assumption) (fun _ _ ↦ by split_ifs <;> assumption)
        hmn.symm J J').covariance_eq_zero
        (memLp_two_of_fintype (measurable_row_prod n J))
        (memLp_two_of_fintype (measurable_row_prod m J'))
    · intro hn
      exact (hn (Finset.mem_univ n)).elim
  simp_rw [hdiag]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [trueCoocc, Finset.card_filter, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs <;> simp

/-- Variance of the co-occurrence count `cooccCount I` under the PMDH measure. -/
theorem pmdh_var_coocc {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin N → Finset ι) (I : Finset ι) (p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Var[cooccCount I; pmdhMeasure B p q hp0 hp1 hq0 hq1] =
      ∑ S ∈ I.powerset, (trueCoocc B S : ℝ) * (q - p) ^ S.card * p ^ (I.card - S.card) *
        (1 - (q + p) ^ S.card * p ^ (I.card - S.card)) := by
  rw [← covariance_self (measurable_cooccCount I).aemeasurable,
    pmdh_cov_coocc B I I p q hp0 hp1 hq0 hq1]
  simp only [Finset.union_idempotent, Finset.inter_self]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.inter_eq_left.2 (Finset.mem_powerset.1 hS)]

/-- Under the PMDH measure, the covariance between co-occurrence counts of disjoint column subsets
vanishes identically. -/
theorem pmdh_cov_coocc_of_disjoint {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin N → Finset ι) {J J' : Finset ι} (hdisj : Disjoint J J') (p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    cov[cooccCount J, cooccCount J'; pmdhMeasure B p q hp0 hp1 hq0 hq1] = 0 := by
  rw [pmdh_cov_coocc B J J' p q hp0 hp1 hq0 hq1, Finset.disjoint_iff_inter_eq_empty.1 hdisj]
  simp

private lemma sum_powerset_singleton {ι : Type*} (a : ι) (f : Finset ι → ℝ) :
    ∑ S ∈ ({a} : Finset ι).powerset, f S = f ∅ + f {a} := by
  classical
  change (∑ S ∈ (insert a (∅ : Finset ι)).powerset, f S) = f ∅ + f (insert a ∅)
  rw [Finset.sum_powerset_insert (Finset.notMem_empty a), Finset.powerset_empty]
  simp

private lemma sum_powerset_pair {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    (f : Finset ι → ℝ) :
    ∑ S ∈ ({a, b} : Finset ι).powerset, f S = f ∅ + f {b} + f {a} + f {a, b} := by
  rw [Finset.sum_powerset_insert (Finset.notMem_singleton.2 hab),
    sum_powerset_singleton b, sum_powerset_singleton b]
  have h1 : insert a (∅ : Finset ι) = {a} := rfl
  rw [h1]
  ring

private lemma sum_powerset_triple {ι : Type*} [DecidableEq ι] {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : Finset ι → ℝ) :
    ∑ S ∈ ({a, b, c} : Finset ι).powerset, f S =
      f ∅ + f {c} + f {b} + f {b, c} + f {a} + f {a, c} + f {a, b} + f {a, b, c} := by
  rw [Finset.sum_powerset_insert (by simp [hab, hac]),
    sum_powerset_pair hbc, sum_powerset_pair hbc]
  have h1 : insert a (∅ : Finset ι) = {a} := rfl
  rw [h1]
  ring

/-- Specialization of the PMDH covariance formula to a singleton `{i}` and a pair `{i, j}`
with `i ≠ j`. -/
theorem pmdhCov_singleton_pair {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin N → Finset ι) {i j : ι} (hij : i ≠ j) (p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    cov[cooccCount {i}, cooccCount {i, j}; pmdhMeasure B p q hp0 hp1 hq0 hq1] =
      (N : ℝ) * p ^ 2 * (1 - p) + (trueCoocc B {j} : ℝ) * p * (q - p) * (1 - p) +
        (trueCoocc B {i} : ℝ) * p * (q - p) * (1 - q - p) +
        (trueCoocc B {i, j} : ℝ) * (q - p) ^ 2 * (1 - q - p) := by
  rw [pmdh_cov_coocc B {i} {i, j} p q hp0 hp1 hq0 hq1]
  have hunion : ({i} : Finset ι) ∪ {i, j} = {i, j} := by ext x; simp
  have hinter : ({i} : Finset ι) ∩ {i, j} = {i} := by ext x; simp
  rw [hunion, hinter, Finset.card_pair hij, Finset.card_singleton, sum_powerset_pair hij]
  have h1 : ({j} : Finset ι) ∩ {i} = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_singleton.2 hij.symm)
  have h2 : ({i, j} : Finset ι) ∩ {i} = {i} := by ext x; simp
  simp only [Finset.empty_inter, Finset.inter_self, Finset.card_empty, trueCoocc_empty,
    Finset.card_singleton, h1, h2]
  rw [Finset.card_pair hij]
  ring

/-- Specialization of the PMDH covariance formula to two overlapping pairs `{i, j}` and
`{j, k}` with pairwise distinct `i`, `j`, `k`. -/
theorem pmdhCov_pair_pair_overlap {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin N → Finset ι) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    cov[cooccCount {i, j}, cooccCount {j, k}; pmdhMeasure B p q hp0 hp1 hq0 hq1] =
      (N : ℝ) * p ^ 3 * (1 - p) +
        ((trueCoocc B {i} : ℝ) + (trueCoocc B {k} : ℝ)) * p ^ 2 * (q - p) * (1 - p) +
        (trueCoocc B {j} : ℝ) * p ^ 2 * (q - p) * (1 - q - p) +
        ((trueCoocc B {i, j} : ℝ) + (trueCoocc B {j, k} : ℝ)) *
          p * (q - p) ^ 2 * (1 - q - p) +
        (trueCoocc B {i, k} : ℝ) * p * (q - p) ^ 2 * (1 - p) +
        (trueCoocc B {i, j, k} : ℝ) * (q - p) ^ 3 * (1 - q - p) := by
  rw [pmdh_cov_coocc B {i, j} {j, k} p q hp0 hp1 hq0 hq1]
  have hunion : ({i, j} : Finset ι) ∪ {j, k} = {i, j, k} := by ext x; simp
  have hinter : ({i, j} : Finset ι) ∩ {j, k} = {j} := by ext x; simp; grind
  have hcard3 : ({i, j, k} : Finset ι).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]
  rw [hunion, hinter, hcard3, Finset.card_singleton, sum_powerset_triple hij hik hjk]
  have hi_j : ({i} : Finset ι) ∩ {j} = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_singleton.2 hij)
  have hk_j : ({k} : Finset ι) ∩ {j} = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_singleton.2 hjk.symm)
  have hik_j : ({i, k} : Finset ι) ∩ {j} = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.1 (by simp [hij.symm, hjk])
  have hjk_j : ({j, k} : Finset ι) ∩ {j} = {j} := by ext x; simp
  have hij_j : ({i, j} : Finset ι) ∩ {j} = {j} := by ext x; simp
  have hijk_j : ({i, j, k} : Finset ι) ∩ {j} = {j} := by ext x; simp
  simp only [Finset.empty_inter, Finset.inter_self, Finset.card_empty, trueCoocc_empty,
    Finset.card_singleton, hi_j, hk_j, hik_j, hjk_j, hij_j, hijk_j]
  rw [Finset.card_pair hij, Finset.card_pair hik, Finset.card_pair hjk, hcard3]
  ring

end Papers.arxiv_2205_11121
