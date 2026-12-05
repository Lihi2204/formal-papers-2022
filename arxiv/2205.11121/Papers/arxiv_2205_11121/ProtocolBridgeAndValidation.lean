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

public import PaperLib.InformationTheory.DifferentialPrivacy.LocalDifferentialPrivacy.Defs
public import PaperLib.InformationTheory.DifferentialPrivacy.LocalDifferentialPrivacy.PureProtocols
public import Papers.arxiv_2205_11121.SBSAndPMDH
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
public import TauCeti.Probability.Distributions.Hypergeometric.Sampling

import TauCeti.Data.Finset.Powerset
import TauCeti.Probability.Distributions.Hypergeometric.Symmetry

/-!
# Pure LDP Protocol Bridge, Hypergeometric/Gaussian Validation, and Source Discrepancies

This module formalizes the end-to-end bridge from multi-feature product Unary Encoding protocols
to the Perturbed Multi-Dimensional Histogram (PMDH) model, the hypergeometric and Gaussian Schur
complement validations of conditional co-occurrence distributions, the four-variable binary
validation benchmark, and Lean counterexamples for compiled-source discrepancies in
`arXiv:2205.11121v1`,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_11121.productUnaryEncoding`,
  `Papers.arxiv_2205_11121.recordFeatureSet`,
  `Papers.arxiv_2205_11121.evidenceMatrix`,
  `Papers.arxiv_2205_11121.trueCoocc_recordFeatureSet_singleton`,
  `Papers.arxiv_2205_11121.trueCoocc_recordFeatureSet_same_feature_eq_zero`,
  `Papers.arxiv_2205_11121.map_evidenceMatrix_productUnaryEncoding_eq_pmdhMeasure`, and
  `Papers.arxiv_2205_11121.productUnaryEncoding_isPureLocalDP_and_isPureDP`: multi-feature
  product Unary Encoding protocol over disjoint-union feature bases, mutual exclusivity within
  features, exact pushforward of the $N$-user product transcript law to `pmdhMeasure`, and
  end-to-end pure local and central differential privacy guarantees.
* `Papers.arxiv_2205_11121.exact_cond_coocc_hasLaw_hypergeometric`,
  `Papers.arxiv_2205_11121.exact_cond_coocc_mean`,
  `Papers.arxiv_2205_11121.exact_cond_coocc_variance`, and
  `Papers.arxiv_2205_11121.sbs_cond_coocc_hasLaw_hypergeometric`: exact hypergeometric law and
  conditional first and second moments of pairwise co-occurrences given fixed marginal counts.
* `Papers.arxiv_2205_11121.pmdhPairApproxMean`,
  `Papers.arxiv_2205_11121.pmdhPairApproxCov`,
  `Papers.arxiv_2205_11121.posDef_pmdhPairApproxCov_obs`,
  `Papers.arxiv_2205_11121.posDef_pmdhPairApproxCov`,
  `Papers.arxiv_2205_11121.gaussian_cond_coocc_mean`, and
  `Papers.arxiv_2205_11121.gaussian_cond_coocc_variance`: 3-dimensional Synchronous Bernoulli
  Sequence (SBS) Gaussian approximation, positive definiteness of the joint and observed
  covariance blocks, and Schur-complement conditional mean and variance formulas.
* `Papers.arxiv_2205_11121.benchmarkDataset`,
  `Papers.arxiv_2205_11121.benchmarkProtocol`, and
  `Papers.arxiv_2205_11121.benchmark_four_binary_vars_valid`: non-vacuity and privacy/law
  verification on the 4-variable binary benchmark dataset with $p = 1/10$ and $q = 4/5$.
* `Papers.arxiv_2205_11121.erratum_rr_open_interior_no_identity`,
  `Papers.arxiv_2205_11121.erratum_rr_unique_right_identity`,
  `Papers.arxiv_2205_11121.erratum_rr_comm_non_symmetric_witness`,
  `Papers.arxiv_2205_11121.appendix_t_var_inner_sum_eq`,
  `Papers.arxiv_2205_11121.erratum_appendix_t_var_sign_witness`, and
  `Papers.arxiv_2205_11121.erratum_appendix_t_var_sign_ne_witness`: formal counterexamples and
  repaired identities for the compiled-source discrepancies in `arXiv:2205.11121v1`.

## Source correspondence

From `XTable_mathModel.tex` (`arXiv:2205.11121v1`):

* Sections 2.3–2.4: `productUnaryEncoding`, `recordFeatureSet`, `evidenceMatrix`,
  `map_evidenceMatrix_productUnaryEncoding_eq_pmdhMeasure`, and
  `productUnaryEncoding_isPureLocalDP_and_isPureDP`.
* Section 4.1: `exact_cond_coocc_hasLaw_hypergeometric`,
  `exact_cond_coocc_mean`, `exact_cond_coocc_variance`, `sbs_cond_coocc_hasLaw_hypergeometric`,
  `pmdhPairApproxMean`, `pmdhPairApproxCov`, `posDef_pmdhPairApproxCov_obs`,
  `posDef_pmdhPairApproxCov`, `gaussian_cond_coocc_mean`, and `gaussian_cond_coocc_variance`.
* Section 4: `benchmarkDataset`, `benchmarkProtocol`, and `benchmark_four_binary_vars_valid`.
* Section 2.2 and Appendix C.2: `erratum_rr_open_interior_no_identity`,
  `erratum_rr_comm_non_symmetric_witness`, `erratum_appendix_t_var_sign_witness`, and
  `erratum_appendix_t_var_sign_ne_witness`.

## Formalization Notes

1. Section 2.2: the open simplex $0 < p < q < 1$ of binary randomized-response kernels forms a
   semigroup under composition, not a monoid, because the unique right identity
   `randomizedResponseKernel 0 1` lies on the boundary $0 \le p < q \le 1$
   (`erratum_rr_open_interior_no_identity`, `erratum_rr_unique_right_identity`).
2. Section 2.2: symmetry $p = 1 - q$ and $p' = 1 - q'$ is sufficient for commutativity of two
   randomized-response kernels, not necessary; the exact condition is $p(1 - q') = p'(1 - q)$,
   witnessed by $(p, q) = (1/5, 3/5)$ and $(p', q') = (1/4, 1/2)$
   (`erratum_rr_comm_non_symmetric_witness`).
3. Appendix C.2: the intermediate binomial expansion of the inner sum over
   $\mathcal{S}' \subseteq \mathcal{S} \subseteq \mathcal{J}_\cup$ carries a spurious factor
   $(-1)^{|\mathcal{S}'|}$ from writing $(-1)^{|\mathcal{S}'| + s_\cap + s_\Delta}$ instead of
   $(-1)^{s_\cap + s_\Delta}$, which is subsequently dropped in the final variance formula
   (`appendix_t_var_inner_sum_eq`, `erratum_appendix_t_var_sign_witness`,
   `erratum_appendix_t_var_sign_ne_witness`).
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory PaperLib.InformationTheory
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2205_11121

/-! ### Multi-Feature Product Unary Encoding Bridge to PMDH -/

section ProtocolBridge

/-- Multi-feature product Unary Encoding protocol across `f` finite categorical features `Xk k`
with false-positive probability `p` and retention probability `q`, indexed by the disjoint-union
feature basis `Σ k : Fin f, Xk k`. -/
@[expose]
noncomputable def productUnaryEncoding {f : ℕ} (Xk : Fin f → Type*)
    [∀ k : Fin f, Fintype (Xk k)] [∀ k : Fin f, DecidableEq (Xk k)]
    (p q : ℝ) (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) :
    BasisPureLDPProtocol (∀ k : Fin f, Xk k) (∀ k : Fin f, Xk k → Bool)
      (∀ k : Fin f, Xk k → Bool) (Σ k : Fin f, Xk k) :=
  productPureLDPProtocol p q hp0 hpq hq1
    (fun k ↦ unaryEncodingProtocol (Xk k) p q hp0 hpq hq1)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Unfolding formula for `productUnaryEncoding`. -/
theorem productUnaryEncoding_def {f : ℕ} (Xk : Fin f → Type*)
    [∀ k : Fin f, Fintype (Xk k)] [∀ k : Fin f, DecidableEq (Xk k)]
    (p q : ℝ) (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) :
    productUnaryEncoding Xk p q hp0 hpq hq1 =
      productPureLDPProtocol p q hp0 hpq hq1
        (fun k ↦ unaryEncodingProtocol (Xk k) p q hp0 hpq hq1)
        (fun _ ↦ rfl) (fun _ ↦ rfl) :=
  rfl

/-- Disjoint-union feature indicator set `recordFeatureSet x n` of row `n` in an `N`-record
multi-feature dataset `x : Fin N → ∀ k : Fin f, Xk k`. -/
@[expose]
def recordFeatureSet {N f : ℕ} {Xk : Fin f → Type*} [∀ k : Fin f, DecidableEq (Xk k)]
    (x : Fin N → ∀ k : Fin f, Xk k) (n : Fin N) : Finset (Σ k : Fin f, Xk k) :=
  Finset.univ.image fun k : Fin f ↦ ⟨k, x n k⟩

/-- Unfolding formula for `recordFeatureSet`. -/
theorem recordFeatureSet_def {N f : ℕ} {Xk : Fin f → Type*} [∀ k : Fin f, DecidableEq (Xk k)]
    (x : Fin N → ∀ k : Fin f, Xk k) (n : Fin N) :
    recordFeatureSet x n = Finset.univ.image fun k : Fin f ↦ ⟨k, x n k⟩ :=
  rfl

/-- Membership characterization in `recordFeatureSet x n`: `(k, v)` belongs to
`recordFeatureSet x n` if and only if record `n` takes value `v` in feature `k`. -/
@[simp, grind =]
theorem mem_recordFeatureSet_iff {N f : ℕ} {Xk : Fin f → Type*} [∀ k : Fin f, DecidableEq (Xk k)]
    (x : Fin N → ∀ k : Fin f, Xk k) (n : Fin N) (kv : Σ k : Fin f, Xk k) :
    kv ∈ recordFeatureSet x n ↔ x n kv.1 = kv.2 := by
  rcases kv with ⟨k, v⟩
  simp only [recordFeatureSet, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, fun h ↦ ⟨k, h ▸ rfl⟩⟩
  rintro ⟨j, hj⟩
  cases hj
  rfl

/-- Evidence matrix flattening an `N`-user transcript array
`Y : Fin N → ∀ k : Fin f, Xk k → Bool` into a binary matrix on `Fin N × (Σ k : Fin f, Xk k)`. -/
@[expose]
def evidenceMatrix {N f : ℕ} {Xk : Fin f → Type*}
    (Y : Fin N → ∀ k : Fin f, Xk k → Bool) (n : Fin N) (kv : Σ k : Fin f, Xk k) : Bool :=
  Y n kv.1 kv.2

/-- Unfolding formula for `evidenceMatrix`. -/
theorem evidenceMatrix_def {N f : ℕ} {Xk : Fin f → Type*} :
    (evidenceMatrix : (Fin N → ∀ k : Fin f, Xk k → Bool) →
      Fin N → (Σ k : Fin f, Xk k) → Bool) =
      fun Y n kv ↦ Y n kv.1 kv.2 :=
  rfl

/-- Pointwise evaluation of `evidenceMatrix`. -/
@[simp, grind =]
theorem evidenceMatrix_apply {N f : ℕ} {Xk : Fin f → Type*}
    (Y : Fin N → ∀ k : Fin f, Xk k → Bool) (n : Fin N) (kv : Σ k : Fin f, Xk k) :
    evidenceMatrix Y n kv = Y n kv.1 kv.2 :=
  rfl

private lemma pmdhMeasure_zero_one_eq_dirac {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin N → Finset ι) :
    pmdhMeasure B 0 1 le_rfl zero_le_one zero_le_one le_rfl =
      Measure.dirac (fun n i ↦ decide (i ∈ B n)) := by
  let μ := pmdhMeasure B 0 1 le_rfl zero_le_one zero_le_one le_rfl
  let ω₀ : Fin N → ι → Bool := fun n i ↦ decide (i ∈ B n)
  have hreal : μ.real {ω₀} = 1 := by
    dsimp only [μ]
    rw [pmdhMeasure_def, sbsMeasure_real_singleton]
    refine Finset.prod_eq_one fun n _ ↦ Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hi : i ∈ B n <;> simp [ω₀, hi]
  have hone : μ {ω₀} = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ω₀}), ← measureReal_def, hreal,
      ENNReal.ofReal_one]
  refine Measure.ext_of_singleton fun ω ↦ ?_
  by_cases hω : ω = ω₀
  · subst hω
    rw [hone, Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem rfl,
      Pi.one_apply]
  · have hsub : ({ω} : Set (Fin N → ι → Bool)) ⊆ {ω₀}ᶜ :=
      Set.singleton_subset_iff.mpr hω
    have hle : μ {ω} ≤ μ ({ω₀}ᶜ) := measure_mono hsub
    rw [measure_compl (measurableSet_singleton ω₀) (measure_ne_top μ _), measure_univ, hone,
      tsub_self] at hle
    have hzero : μ {ω} = 0 := le_antisymm hle bot_le
    rw [hzero, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hω))]

/-- Row-filter characterization of `trueCoocc` recovered from the PMDH expectation identity at
`p = 0` and `q = 1`. -/
theorem trueCoocc_eq_card_filter {N : ℕ} {ι : Type*} [Finite ι] [DecidableEq ι]
    (B : Fin N → Finset ι) (S : Finset ι) :
    trueCoocc B S = (Finset.univ.filter fun n : Fin N ↦ S ⊆ B n).card := by
  let _ := Fintype.ofFinite ι
  have hexp := pmdh_exp_coocc B S 0 1 le_rfl zero_le_one zero_le_one le_rfl
  rw [pmdhMeasure_zero_one_eq_dirac, integral_dirac, cooccCount_eq_sum] at hexp
  have hL :
      (∑ n : Fin N, ∏ j ∈ S, if decide (j ∈ B n) then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun n : Fin N ↦ S ⊆ B n).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hsub : S ⊆ B n
    · have h1 : (∏ j ∈ S, if decide (j ∈ B n) then (1 : ℝ) else 0) = ∏ _j ∈ S, (1 : ℝ) :=
        Finset.prod_congr rfl fun j hj ↦ by rw [decide_eq_true (hsub hj)]; rfl
      rw [h1, Finset.prod_const, one_pow, ite_eq_left hsub]
      norm_num
    · rw [Finset.not_subset] at hsub
      obtain ⟨j, hjS, hjB⟩ := hsub
      have h0 : (if decide (j ∈ B n) then (1 : ℝ) else 0) = 0 := by
        rw [decide_eq_false hjB]
        rfl
      rw [Finset.prod_eq_zero hjS h0, ite_eq_right (Finset.not_subset.mpr ⟨j, hjS, hjB⟩)]
      norm_num
  have hR :
      (∑ T ∈ S.powerset, (1 - 0 : ℝ) ^ T.card * (0 : ℝ) ^ (S.card - T.card) *
        (trueCoocc B T : ℝ)) = (trueCoocc B S : ℝ) := by
    rw [Finset.sum_eq_single S]
    · simp
    · intro T hT hTS
      have hsub : T ⊆ S := Finset.mem_powerset.mp hT
      have hlt : T.card < S.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hTS⟩)
      have hne : S.card - T.card ≠ 0 := by omega
      simp [zero_pow hne]
    · intro hS
      exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) hS
  rw [hL, hR] at hexp
  exact Nat.cast_injective hexp.symm

/-- Ground-truth singleton count `trueCoocc (recordFeatureSet x) {⟨k, v⟩}` equals the number of
records `n` whose `k`-th feature equals `v`. -/
theorem trueCoocc_recordFeatureSet_singleton {N f : ℕ} {Xk : Fin f → Type*}
    [∀ k : Fin f, Finite (Xk k)] [∀ k : Fin f, DecidableEq (Xk k)]
    (x : Fin N → ∀ k : Fin f, Xk k) (k : Fin f) (v : Xk k) :
    trueCoocc (recordFeatureSet x) {⟨k, v⟩} =
      (Finset.univ.filter fun n : Fin N ↦ x n k = v).card := by
  rw [trueCoocc_eq_card_filter]
  simp

/-- Categories within the same feature `k` are mutually exclusive in `recordFeatureSet x`: for
`v₁ ≠ v₂`, the ground-truth co-occurrence count of `{⟨k, v₁⟩, ⟨k, v₂⟩}` is zero. -/
theorem trueCoocc_recordFeatureSet_same_feature_eq_zero {N f : ℕ} {Xk : Fin f → Type*}
    [∀ k : Fin f, Finite (Xk k)] [∀ k : Fin f, DecidableEq (Xk k)]
    (x : Fin N → ∀ k : Fin f, Xk k) (k : Fin f) {v₁ v₂ : Xk k} (hv : v₁ ≠ v₂) :
    trueCoocc (recordFeatureSet x) {⟨k, v₁⟩, ⟨k, v₂⟩} = 0 := by
  rw [trueCoocc_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n _ hsub
  have h1 : x n k = v₁ :=
    (mem_recordFeatureSet_iff x n ⟨k, v₁⟩).mp (hsub (Finset.mem_insert_self _ _))
  have h2 : x n k = v₂ :=
    (mem_recordFeatureSet_iff x n ⟨k, v₂⟩).mp
      (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  exact hv (h1.symm.trans h2)

/-- Exact law pushforward: under the `N`-user independent product transcript measure of
`productUnaryEncoding`, the flattened `evidenceMatrix` has exact law `pmdhMeasure` induced by
`recordFeatureSet x`. -/
theorem map_evidenceMatrix_productUnaryEncoding_eq_pmdhMeasure
    {N f : ℕ} (Xk : Fin f → Type*)
    [∀ k : Fin f, Fintype (Xk k)] [∀ k : Fin f, DecidableEq (Xk k)]
    (x : Fin N → ∀ k : Fin f, Xk k)
    (p q : ℝ) (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) :
    (Measure.pi fun n : Fin N ↦
        (productUnaryEncoding Xk p q hp0 hpq hq1).toMeasure (x n)).map
        (evidenceMatrix (N := N) (f := f) (Xk := Xk)) =
      pmdhMeasure (recordFeatureSet x) p q hp0 (hpq.le.trans hq1) (hp0.trans hpq.le) hq1 := by
  classical
  let hRR := isDiscreteMarkovKernel_randomizedResponseKernel
    hp0 (hpq.le.trans hq1) (hp0.trans hpq.le) hq1
  let e : (Fin N → ∀ k : Fin f, Xk k → Bool) ≃ (Fin N → (Σ k : Fin f, Xk k) → Bool) :=
    { toFun := evidenceMatrix
      invFun := fun ω n k v ↦ ω n ⟨k, v⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine Measure.ext_of_singleton fun ω ↦ ?_
  have he : Measurable (evidenceMatrix (N := N) (f := f) (Xk := Xk)) :=
    Measurable.of_discrete
  have hpre : (evidenceMatrix (N := N) (f := f) (Xk := Xk)) ⁻¹' {ω} = {e.symm ω} := by
    ext Y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact e.eq_symm_apply.symm
  rw [Measure.map_apply he (measurableSet_singleton ω), hpre, Measure.pi_singleton,
    pmdhMeasure_def, sbsMeasure_singleton]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [productUnaryEncoding_def,
    toMeasure_productPureLDPProtocol_eq_pi p q hp0 hpq hq1
      (fun k ↦ unaryEncodingProtocol (Xk k) p q hp0 hpq hq1) (fun _ ↦ rfl) (fun _ ↦ rfl) (x n),
    Measure.pi_singleton, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [toMeasure_unaryEncoding_eq_pi (Xk k) p q hp0 hpq hq1 (x n k), Measure.pi_singleton]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hsing : (hRR.toMeasure (decide (v = x n k))) {ω n ⟨k, v⟩} =
      ENNReal.ofReal (randomizedResponseKernel p q (decide (v = x n k)) (ω n ⟨k, v⟩)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
      hRR.measureReal_toMeasure_singleton]
  change (hRR.toMeasure (decide (v = x n k))) {ω n ⟨k, v⟩} = _
  rw [hsing]
  congr 1
  by_cases hmem : (⟨k, v⟩ : Σ j : Fin f, Xk j) ∈ recordFeatureSet x n
  · have hxv : v = x n k := ((mem_recordFeatureSet_iff x n ⟨k, v⟩).mp hmem).symm
    rw [ite_eq_left hmem, hxv, decide_eq_true rfl]
    cases ω n ⟨k, x n k⟩ <;>
      simp [randomizedResponseKernel_true_true, randomizedResponseKernel_true_false]
  · have hxv : v ≠ x n k := fun h ↦
      hmem ((mem_recordFeatureSet_iff x n ⟨k, v⟩).mpr h.symm)
    rw [ite_eq_right hmem, decide_eq_false_iff_not.mpr hxv]
    cases ω n ⟨k, v⟩ <;>
      simp [randomizedResponseKernel_false_true, randomizedResponseKernel_false_false]

/-- Pure local differential privacy of the `f`-feature product Unary Encoding protocol: for
`0 < p < q < 1`, `productUnaryEncoding` satisfies `f * log (q * (1 - p) / (p * (1 - q)))`-pure
local differential privacy. -/
theorem isPureLocalDP_productUnaryEncoding {f : ℕ} (Xk : Fin f → Type*)
    [∀ k : Fin f, Fintype (Xk k)] [∀ k : Fin f, DecidableEq (Xk k)]
    {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    IsPureLocalDP
      (productUnaryEncoding Xk p q hp0.le hpq hq1.le).combinedKernel
      ((f : ℝ) * Real.log (q * (1 - p) / (p * (1 - q)))) := by
  have hsum :
      (∑ _k : Fin f, Real.log (q * (1 - p) / (p * (1 - q)))) =
        (f : ℝ) * Real.log (q * (1 - p) / (p * (1 - q))) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [← hsum, productUnaryEncoding_def]
  exact isPureLocalDP_productPureLDPProtocol p q hp0.le hpq hq1.le
    (fun k ↦ unaryEncodingProtocol (Xk k) p q hp0.le hpq hq1.le)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    fun k ↦ isPureLocalDP_unaryEncoding (Xk k) hp0 hpq hq1

/-- End-to-end privacy theorem for `productUnaryEncoding`: for `0 < p < q < 1`, the combined
product randomizer satisfies `f * log (q * (1 - p) / (p * (1 - q)))`-pure local differential
privacy, and the `N`-user independent transcript kernel `piKernel (n := N) ...` satisfies
`f * log (q * (1 - p) / (p * (1 - q)))`-pure central differential privacy with respect to
`AdjacentDatasets`. -/
theorem productUnaryEncoding_isPureLocalDP_and_isPureDP (N : ℕ) {f : ℕ} (Xk : Fin f → Type*)
    [∀ k : Fin f, Fintype (Xk k)] [∀ k : Fin f, DecidableEq (Xk k)]
    {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    IsPureLocalDP
        (productUnaryEncoding Xk p q hp0.le hpq hq1.le).combinedKernel
        ((f : ℝ) * Real.log (q * (1 - p) / (p * (1 - q)))) ∧
      IsPureDP AdjacentDatasets
        (piKernel (n := N) (productUnaryEncoding Xk p q hp0.le hpq hq1.le).combinedKernel)
        ((f : ℝ) * Real.log (q * (1 - p) / (p * (1 - q)))) := by
  have hLDP := isPureLocalDP_productUnaryEncoding Xk hp0 hpq hq1
  have hK := isDiscreteMarkovKernel_combinedKernel
    (productUnaryEncoding Xk p q hp0.le hpq hq1.le)
  exact ⟨hLDP, hLDP.isPureDP_piKernel hK⟩

end ProtocolBridge

/-! ### Exact Hypergeometric Conditional Law and Moments -/

section HypergeometricValidation

/-- For `y ≤ N`, the uniform measure on `y`-element subsets of `Fin N` is a probability
measure. -/
theorem isProbabilityMeasure_uniformOn_powersetCard {N y : ℕ}
    [MeasurableSpace (Finset (Fin N))] [MeasurableSingletonClass (Finset (Fin N))]
    (hy : y ≤ N) :
    IsProbabilityMeasure
      (uniformOn ((Finset.univ : Finset (Fin N)).powersetCard y : Set (Finset (Fin N)))) := by
  rw [Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]
  have h0 : (N.choose y : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hy)
  have htop : (N.choose y : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  exact ENNReal.div_self h0 htop

/-- Exact hypergeometric conditional co-occurrence law: given a fixed `x`-element subset `A` of
`Fin N` and sample size `y ≤ N`, drawing `B` uniformly from all `y`-element subsets of `Fin N`
gives `(B ∩ A).card` the hypergeometric distribution `hypergeometricMeasure N x y`. -/
theorem exact_cond_coocc_hasLaw_hypergeometric {N x y : ℕ}
    [MeasurableSpace (Finset (Fin N))] [MeasurableSingletonClass (Finset (Fin N))]
    (A : Finset (Fin N)) (hA : A.card = x) (hy : y ≤ N) :
    HasLaw (fun B : Finset (Fin N) ↦ (B ∩ A).card)
      (TauCeti.Probability.hypergeometricMeasure N x y)
      (uniformOn ((Finset.univ : Finset (Fin N)).powersetCard y : Set (Finset (Fin N)))) := by
  have _ := isProbabilityMeasure_uniformOn_powersetCard hy
  refine ⟨Finset.aemeasurable_uniformOn_finset _ _, ?_⟩
  rw [Finset.map_card_inter_uniformOn_powersetCard (Finset.univ : Finset (Fin N)) A y]
  simp [hA]

/-- Symmetric hypergeometric conditional co-occurrence law obtained by exchanging `x` and `y`. -/
theorem exact_cond_coocc_hasLaw_hypergeometric_symm {N x y : ℕ}
    [MeasurableSpace (Finset (Fin N))] [MeasurableSingletonClass (Finset (Fin N))]
    (A : Finset (Fin N)) (hA : A.card = x) (hy : y ≤ N) :
    HasLaw (fun B : Finset (Fin N) ↦ (B ∩ A).card)
      (TauCeti.Probability.hypergeometricMeasure N y x)
      (uniformOn ((Finset.univ : Finset (Fin N)).powersetCard y : Set (Finset (Fin N)))) := by
  rw [TauCeti.Probability.hypergeometricMeasure_comm]
  exact exact_cond_coocc_hasLaw_hypergeometric A hA hy

/-- Exact hypergeometric conditional expectation of pairwise co-occurrence given marginal counts
`x ≤ N` and `y ≤ N`: `E[c_{ij} | c_i = x, c_j = y] = x * y / N`. -/
theorem exact_cond_coocc_mean {N x y : ℕ} (hx : x ≤ N) (hy : y ≤ N) :
    ∫ z, z ∂((TauCeti.Probability.hypergeometricMeasure N x y).map (Nat.cast : ℕ → ℝ)) =
      (x : ℝ) * (y : ℝ) / (N : ℝ) := by
  rw [TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure hx hy, mul_comm]

/-- Exact hypergeometric conditional variance of pairwise co-occurrence given marginal counts
`x ≤ N` and `y ≤ N` for population size `1 < N`:
`Var(c_{ij} | c_i = x, c_j = y) = x * y * (N - x) * (N - y) / (N ^ 2 * (N - 1))`. -/
theorem exact_cond_coocc_variance {N x y : ℕ} (hN : 1 < N) (hx : x ≤ N) (hy : y ≤ N) :
    Var[id; (TauCeti.Probability.hypergeometricMeasure N x y).map (Nat.cast : ℕ → ℝ)] =
      (x : ℝ) * (y : ℝ) * ((N : ℝ) - (x : ℝ)) * ((N : ℝ) - (y : ℝ)) /
        ((N : ℝ) ^ 2 * ((N : ℝ) - 1)) := by
  rw [TauCeti.Probability.variance_id_map_cast_hypergeometricMeasure hx hy]
  have hNreal : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hN0, hNm1]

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

private lemma sbsMeasure_fiber_eq_const {N : ℕ} {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    {i j : ι} (hij : i ≠ j) (A B : Finset (Fin N)) :
    sbsMeasure N (fun _ ↦ p) (fun _ ↦ hp0) (fun _ ↦ hp1)
        {ω : Fin N → ι → Bool |
          (Finset.univ.filter fun n ↦ ω n i = true) = A ∧
          (Finset.univ.filter fun n ↦ ω n j = true) = B} =
      (ENNReal.ofReal (p i)) ^ A.card * (ENNReal.ofReal (1 - p i)) ^ (N - A.card) *
        ((ENNReal.ofReal (p j)) ^ B.card * (ENNReal.ofReal (1 - p j)) ^ (N - B.card)) := by
  classical
  let R : Fin N → Set (ι → Bool) := fun n ↦
    Set.univ.pi fun k : ι ↦
      if k = i then {decide (n ∈ A)}
      else if k = j then {decide (n ∈ B)}
      else Set.univ
  have hset :
      {ω : Fin N → ι → Bool |
        (Finset.univ.filter fun n ↦ ω n i = true) = A ∧
        (Finset.univ.filter fun n ↦ ω n j = true) = B} =
        Set.univ.pi R := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, R, Finset.ext_iff,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hA, hB⟩ n k ↦ ?_, fun h ↦ ⟨fun n ↦ ?_, fun n ↦ ?_⟩⟩
    · split_ifs with hki hkj
      · subst hki
        simp only [Set.mem_singleton_iff]
        cases hω : ω n k <;> simp [← hA n, hω]
      · subst hkj
        simp only [Set.mem_singleton_iff]
        cases hω : ω n k <;> simp [← hB n, hω]
      · exact Set.mem_univ _
    · have hi := h n i
      simp only [↓reduceIte, Set.mem_singleton_iff] at hi
      rw [hi]
      simp
    · have hj := h n j
      simp only [ite_eq_right hij.symm, ↓reduceIte, Set.mem_singleton_iff] at hj
      rw [hj]
      simp
  have hRmeas : ∀ n : Fin N, MeasurableSet (R n) := fun _ ↦ MeasurableSet.of_discrete
  rw [hset, sbsMeasure_def, Measure.pi_pi (fun (_ : Fin N) ↦ sbsRowMeasure p hp0 hp1) R]
  have hrow : ∀ n : Fin N,
      sbsRowMeasure p hp0 hp1 (R n) =
        (if n ∈ A then ENNReal.ofReal (p i) else ENNReal.ofReal (1 - p i)) *
          (if n ∈ B then ENNReal.ofReal (p j) else ENNReal.ofReal (1 - p j)) := by
    intro n
    rw [sbsRowMeasure_def,
      Measure.pi_pi (fun k : ι ↦ bernoulliMeasure true false (toUnit (p k) (hp0 k) (hp1 k)))
        (fun k : ι ↦
          if k = i then {decide (n ∈ A)}
          else if k = j then {decide (n ∈ B)}
          else Set.univ)]
    have hpi :
        (∏ k : ι, bernoulliMeasure true false (toUnit (p k) (hp0 k) (hp1 k))
          (if k = i then {decide (n ∈ A)} else if k = j then {decide (n ∈ B)} else Set.univ)) =
          (bernoulliMeasure true false (toUnit (p i) (hp0 i) (hp1 i)) {decide (n ∈ A)}) *
            (bernoulliMeasure true false (toUnit (p j) (hp0 j) (hp1 j)) {decide (n ∈ B)}) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl]
      congr 1
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hjmem, ite_eq_right hij.symm,
        ite_eq_left rfl]
      have hrest :
          (∏ k ∈ (Finset.univ.erase i).erase j,
            bernoulliMeasure true false (toUnit (p k) (hp0 k) (hp1 k))
              (if k = i then {decide (n ∈ A)} else if k = j then {decide (n ∈ B)}
                else Set.univ)) = 1 := by
        refine Finset.prod_eq_one fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        rw [ite_eq_right hki, ite_eq_right hkj, measure_univ]
      rw [hrest, mul_one]
    rw [hpi, bernoulliMeasure_bool_singleton, bernoulliMeasure_bool_singleton]
    congr 1
    · by_cases hnA : n ∈ A <;> simp [hnA]
    · by_cases hnB : n ∈ B <;> simp [hnB]
  simp_rw [hrow, Finset.prod_mul_distrib]
  congr 1
  · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ A)]
    have hpA :
        (∏ x ∈ Finset.univ.filter (· ∈ A),
          if x ∈ A then ENNReal.ofReal (p i) else ENNReal.ofReal (1 - p i)) =
          ENNReal.ofReal (p i) ^ A.card := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun x hx ↦ ite_eq_left hx
    have hpAc :
        (∏ x ∈ Finset.univ.filter (· ∉ A),
          if x ∈ A then ENNReal.ofReal (p i) else ENNReal.ofReal (1 - p i)) =
          ENNReal.ofReal (1 - p i) ^ (N - A.card) := by
      have hcompl : (Finset.univ.filter (· ∉ A)).card = N - A.card := by
        rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
      rw [← hcompl, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun x hx ↦ ite_eq_right (Finset.mem_filter.mp hx).2
    rw [hpA, hpAc]
  · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ B)]
    have hpB :
        (∏ x ∈ Finset.univ.filter (· ∈ B),
          if x ∈ B then ENNReal.ofReal (p j) else ENNReal.ofReal (1 - p j)) =
          ENNReal.ofReal (p j) ^ B.card := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun x hx ↦ ite_eq_left hx
    have hpBc :
        (∏ x ∈ Finset.univ.filter (· ∉ B),
          if x ∈ B then ENNReal.ofReal (p j) else ENNReal.ofReal (1 - p j)) =
          ENNReal.ofReal (1 - p j) ^ (N - B.card) := by
      have hcompl : (Finset.univ.filter (· ∉ B)).card = N - B.card := by
        rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin]
      rw [← hcompl, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun x hx ↦ ite_eq_right (Finset.mem_filter.mp hx).2
    rw [hpB, hpBc]

/-- Conditional hypergeometric law on the SBS sample space: under `sbsMeasure` with distinct
columns `i ≠ j` having `0 < p i < 1` and `0 < p j < 1`, conditioning on the marginal column counts
`cooccCountNat {i} = x` and `cooccCountNat {j} = y` (with `x ≤ N`, `y ≤ N`) induces the
hypergeometric law `hypergeometricMeasure N x y` on `cooccCountNat {i, j}`. -/
theorem sbs_cond_coocc_hasLaw_hypergeometric {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    {i j : ι} (hij : i ≠ j) (hpi0 : 0 < p i) (hpi1 : p i < 1)
    (hpj0 : 0 < p j) (hpj1 : p j < 1) {x y : ℕ} (hx : x ≤ N) (hy : y ≤ N) :
    HasLaw (cooccCountNat (N := N) {i, j})
      (TauCeti.Probability.hypergeometricMeasure N x y)
      ((sbsMeasure N (fun _ ↦ p) (fun _ ↦ hp0) (fun _ ↦ hp1))[|
        {ω : Fin N → ι → Bool | cooccCountNat {i} ω = x ∧ cooccCountNat {j} ω = y}]) := by
  classical
  let μ := sbsMeasure N (fun _ ↦ p) (fun _ ↦ hp0) (fun _ ↦ hp1)
  let E : Set (Fin N → ι → Bool) :=
    {ω : Fin N → ι → Bool | cooccCountNat {i} ω = x ∧ cooccCountNat {j} ω = y}
  let φ : (Fin N → ι → Bool) → Finset (Fin N) × Finset (Fin N) := fun ω ↦
    (Finset.univ.filter fun n ↦ ω n i = true, Finset.univ.filter fun n ↦ ω n j = true)
  let Pxy : Finset (Finset (Fin N) × Finset (Fin N)) :=
    (Finset.univ : Finset (Fin N)).powersetCard x ×ˢ (Finset.univ : Finset (Fin N)).powersetCard y
  let w : ℝ≥0∞ :=
    (ENNReal.ofReal (p i)) ^ x * (ENNReal.ofReal (1 - p i)) ^ (N - x) *
      ((ENNReal.ofReal (p j)) ^ y * (ENNReal.ofReal (1 - p j)) ^ (N - y))
  have hw_pos : w ≠ 0 := by
    have h1 : ENNReal.ofReal (p i) ≠ 0 := (ENNReal.ofReal_pos.mpr hpi0).ne'
    have h2 : ENNReal.ofReal (1 - p i) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hpi1)).ne'
    have h3 : ENNReal.ofReal (p j) ≠ 0 := (ENNReal.ofReal_pos.mpr hpj0).ne'
    have h4 : ENNReal.ofReal (1 - p j) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hpj1)).ne'
    simp [w, h1, h2, h3, h4]
  have hw_top : w ≠ ⊤ := by finiteness
  have hfiber_eq : ∀ q ∈ Pxy,
      μ (φ ⁻¹' {q}) = w := by
    rintro ⟨A, B⟩ hq
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hq
    have hpre : φ ⁻¹' {(A, B)} =
        {ω : Fin N → ι → Bool |
          (Finset.univ.filter fun n ↦ ω n i = true) = A ∧
          (Finset.univ.filter fun n ↦ ω n j = true) = B} := by
      ext ω
      simp [φ, Prod.ext_iff]
    rw [hpre, sbsMeasure_fiber_eq_const p hp0 hp1 hij A B, hq.1.2, hq.2.2]
  have hE_eq : E = ⋃ q ∈ Pxy, φ ⁻¹' {q} := by
    ext ω
    simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
      exists_prop]
    rw [cooccCountNat_eq_card_filter {i} ω, cooccCountNat_eq_card_filter {j} ω]
    simp only [Finset.mem_singleton, forall_eq]
    refine ⟨fun ⟨hx', hy'⟩ ↦ ⟨φ ω, Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hx'⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hy'⟩⟩, rfl⟩, ?_⟩
    rintro ⟨⟨A, B⟩, hq, hφ⟩
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hq
    have h1 : (Finset.univ.filter fun n : Fin N ↦ ω n i = true) = A := (Prod.ext_iff.mp hφ).1
    have h2 : (Finset.univ.filter fun n : Fin N ↦ ω n j = true) = B := (Prod.ext_iff.mp hφ).2
    exact ⟨h1 ▸ hq.1.2, h2 ▸ hq.2.2⟩
  have hdisj : Set.PairwiseDisjoint (Pxy : Set (Finset (Fin N) × Finset (Fin N)))
      (fun q ↦ φ ⁻¹' {q}) := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.symm.trans h2)
  have hμE : μ E = (Pxy.card : ℝ≥0∞) * w := by
    rw [hE_eq, measure_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
    rw [Finset.sum_congr rfl hfiber_eq, Finset.sum_const, nsmul_eq_mul]
  have hPxy_card : Pxy.card = N.choose x * N.choose y := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  have hPxy_pos : (Pxy.card : ℝ≥0∞) ≠ 0 := by
    rw [hPxy_card, Nat.cast_ne_zero]
    exact Nat.mul_ne_zero (Nat.choose_ne_zero hx) (Nat.choose_ne_zero hy)
  have hcoocc_eq : ∀ ω, cooccCountNat {i, j} ω = ((φ ω).1 ∩ (φ ω).2).card := by
    intro ω
    rw [cooccCountNat_eq_card_filter {i, j} ω]
    congr 1
    ext n
    simp [φ]
  refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
    cond_apply (MeasurableSet.of_discrete : MeasurableSet E),
    TauCeti.Probability.hypergeometricMeasure_singleton hx]
  have hEk_eq : E ∩ (cooccCountNat {i, j}) ⁻¹' {k} =
      ⋃ q ∈ Pxy.filter (fun q ↦ (q.1 ∩ q.2).card = k), φ ⁻¹' {q} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
      Finset.mem_filter, exists_prop]
    constructor
    · rintro ⟨hEω, hkω⟩
      have hEω' : ω ∈ ⋃ q ∈ Pxy, φ ⁻¹' {q} := hE_eq ▸ hEω
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop] at hEω'
      rcases hEω' with ⟨q, hq, hφ⟩
      refine ⟨q, ⟨hq, ?_⟩, hφ⟩
      rw [← hφ, ← hcoocc_eq ω, hkω]
    · rintro ⟨q, ⟨hq, hqk⟩, hφ⟩
      refine ⟨hE_eq ▸ Set.mem_biUnion hq hφ, ?_⟩
      rw [hcoocc_eq ω, hφ, hqk]
  have hdisj_k :
      Set.PairwiseDisjoint
        ((Pxy.filter (fun q ↦ (q.1 ∩ q.2).card = k) : Finset (Finset (Fin N) × Finset (Fin N))) :
          Set (Finset (Fin N) × Finset (Fin N)))
        (fun q ↦ φ ⁻¹' {q}) :=
    hdisj.subset (Finset.filter_subset _ _)
  have hμEk : μ (E ∩ (cooccCountNat {i, j}) ⁻¹' {k}) =
      (((Pxy.filter (fun q ↦ (q.1 ∩ q.2).card = k)).card : ℕ) : ℝ≥0∞) * w := by
    rw [hEk_eq, measure_biUnion_finset hdisj_k (fun _ _ ↦ MeasurableSet.of_discrete)]
    have hcongr :
        (∑ q ∈ Pxy.filter (fun q ↦ (q.1 ∩ q.2).card = k), μ (φ ⁻¹' {q})) =
          ∑ _q ∈ Pxy.filter (fun q ↦ (q.1 ∩ q.2).card = k), w :=
      Finset.sum_congr rfl fun q hq ↦ hfiber_eq q (Finset.mem_filter.mp hq).1
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  by_cases hk : k ≤ y
  · have hcount :
        (Pxy.filter (fun q ↦ (q.1 ∩ q.2).card = k)).card =
          N.choose x * (x.choose k * (N - x).choose (y - k)) := by
      have hmap :
          ∀ q ∈ Pxy.filter (fun q ↦ (q.1 ∩ q.2).card = k),
            q.1 ∈ (Finset.univ : Finset (Fin N)).powersetCard x := fun q hq ↦
        (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
      rw [Finset.card_eq_sum_card_fiberwise hmap]
      have hfiberA : ∀ A ∈ (Finset.univ : Finset (Fin N)).powersetCard x,
          ((Pxy.filter (fun q ↦ (q.1 ∩ q.2).card = k)).filter (fun q ↦ q.1 = A)).card =
            x.choose k * (N - x).choose (y - k) := by
        intro A hA
        rw [Finset.mem_powersetCard] at hA
        have hbij :
            ((Pxy.filter (fun q ↦ (q.1 ∩ q.2).card = k)).filter (fun q ↦ q.1 = A)).card =
              (((Finset.univ : Finset (Fin N)).powersetCard y).filter
                fun B ↦ (B ∩ A).card = k).card := by
          refine Finset.card_bij (fun q _ ↦ q.2) ?_ ?_ ?_
          · intro q hq
            simp only [Finset.mem_filter, Finset.mem_product, Pxy] at hq
            have hq1 : q.1 = A := hq.2
            have hq12 : (q.1 ∩ q.2).card = k := hq.1.2
            rw [hq1, Finset.inter_comm] at hq12
            exact Finset.mem_filter.mpr ⟨hq.1.1.2, hq12⟩
          · intro q₁ hq₁ q₂ hq₂ hEq
            simp only [Finset.mem_filter] at hq₁ hq₂
            exact Prod.ext (hq₁.2.trans hq₂.2.symm) hEq
          · intro B hB
            rw [Finset.mem_filter] at hB
            refine ⟨(A, B), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr hA, hB.1⟩, ?_⟩, rfl⟩, rfl⟩
            rw [Finset.inter_comm]
            exact hB.2
        rw [hbij,
          Finset.card_filter_powersetCard_card_inter (Finset.univ : Finset (Fin N)) A hk,
          Finset.univ_inter, Finset.card_sdiff_of_subset (Finset.subset_univ A),
          Finset.card_univ, Fintype.card_fin, hA.2]
      rw [Finset.sum_congr rfl hfiberA, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hPxy_top : (Pxy.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [hμE, hμEk, hcount, ENNReal.mul_inv (Or.inl hPxy_pos) (Or.inl hPxy_top), hPxy_card,
      TauCeti.Probability.hypergeometricWeight_of_le hk]
    push_cast
    have hcx : (N.choose x : ℝ≥0∞) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact Nat.choose_ne_zero hx
    have hcx_top : (N.choose x : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    calc
      ((N.choose x : ℝ≥0∞) * (N.choose y : ℝ≥0∞))⁻¹ * w⁻¹ *
          ((N.choose x : ℝ≥0∞) * ((x.choose k : ℝ≥0∞) * ((N - x).choose (y - k) : ℝ≥0∞)) * w)
          = (w⁻¹ * w) * ((N.choose x : ℝ≥0∞)⁻¹ * (N.choose x : ℝ≥0∞)) *
              (((x.choose k : ℝ≥0∞) * ((N - x).choose (y - k) : ℝ≥0∞)) /
                (N.choose y : ℝ≥0∞)) := by
            rw [ENNReal.mul_inv (Or.inl hcx) (Or.inl hcx_top), ENNReal.div_eq_inv_mul]
            ring
      _ = 1 * 1 *
            (((x.choose k : ℝ≥0∞) * ((N - x).choose (y - k) : ℝ≥0∞)) /
              (N.choose y : ℝ≥0∞)) := by
            rw [ENNReal.inv_mul_cancel hw_pos hw_top, ENNReal.inv_mul_cancel hcx hcx_top]
      _ = ((x.choose k : ℝ≥0∞) * ((N - x).choose (y - k) : ℝ≥0∞)) /
            (N.choose y : ℝ≥0∞) := by
            rw [one_mul, one_mul]
  · have hempty : Pxy.filter (fun q ↦ (q.1 ∩ q.2).card = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q hq hcard
      have hq2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hq).2).2
      have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := q.1) (s₂ := q.2))
      rw [hq2, hcard] at hle
      exact hk hle
    rw [hμEk, hempty, Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero,
      TauCeti.Probability.hypergeometricWeight_of_not_le hk]

end HypergeometricValidation

/-! ### Gaussian Normal Approximation Conditional Mean and Variance via Schur Complement -/

section GaussianValidation

/-- Mean vector of the 3-dimensional Synchronous Bernoulli Sequence (SBS) normal approximation for
`(c_{ij}, c_i, c_j)` on `Unit ⊕ Fin 2` with sample size `N` and column success probabilities
`pᵢ` and `pⱼ`. -/
@[expose]
def pmdhPairApproxMean (N : ℕ) (pᵢ pⱼ : ℝ) : EuclideanSpace ℝ (Unit ⊕ Fin 2) :=
  WithLp.toLp 2 fun k : Unit ⊕ Fin 2 ↦
    match k with
    | Sum.inl () => (N : ℝ) * pᵢ * pⱼ
    | Sum.inr 0 => (N : ℝ) * pᵢ
    | Sum.inr 1 => (N : ℝ) * pⱼ

/-- Unfolding formula for `pmdhPairApproxMean`. -/
theorem pmdhPairApproxMean_def (N : ℕ) (pᵢ pⱼ : ℝ) :
    pmdhPairApproxMean N pᵢ pⱼ =
      WithLp.toLp 2 fun k : Unit ⊕ Fin 2 ↦
        match k with
        | Sum.inl () => (N : ℝ) * pᵢ * pⱼ
        | Sum.inr 0 => (N : ℝ) * pᵢ
        | Sum.inr 1 => (N : ℝ) * pⱼ :=
  rfl

@[simp]
theorem pmdhPairApproxMean_inl (N : ℕ) (pᵢ pⱼ : ℝ) :
    pmdhPairApproxMean N pᵢ pⱼ (Sum.inl ()) = (N : ℝ) * pᵢ * pⱼ :=
  rfl

@[simp]
theorem pmdhPairApproxMean_inr_zero (N : ℕ) (pᵢ pⱼ : ℝ) :
    pmdhPairApproxMean N pᵢ pⱼ (Sum.inr 0) = (N : ℝ) * pᵢ :=
  rfl

@[simp]
theorem pmdhPairApproxMean_inr_one (N : ℕ) (pᵢ pⱼ : ℝ) :
    pmdhPairApproxMean N pᵢ pⱼ (Sum.inr 1) = (N : ℝ) * pⱼ :=
  rfl

/-- Covariance matrix of the 3-dimensional Synchronous Bernoulli Sequence (SBS) normal
approximation for `(c_{ij}, c_i, c_j)` on `Unit ⊕ Fin 2` with sample size `N` and column
success probabilities `pᵢ` and `pⱼ`. -/
@[expose]
def pmdhPairApproxCov (N : ℕ) (pᵢ pⱼ : ℝ) : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ :=
  Matrix.of fun a b : Unit ⊕ Fin 2 ↦
    match a, b with
    | Sum.inl (), Sum.inl () => (N : ℝ) * pᵢ * pⱼ * (1 - pᵢ * pⱼ)
    | Sum.inl (), Sum.inr 0 => (N : ℝ) * pᵢ * pⱼ * (1 - pᵢ)
    | Sum.inl (), Sum.inr 1 => (N : ℝ) * pᵢ * pⱼ * (1 - pⱼ)
    | Sum.inr 0, Sum.inl () => (N : ℝ) * pᵢ * pⱼ * (1 - pᵢ)
    | Sum.inr 1, Sum.inl () => (N : ℝ) * pᵢ * pⱼ * (1 - pⱼ)
    | Sum.inr 0, Sum.inr 0 => (N : ℝ) * pᵢ * (1 - pᵢ)
    | Sum.inr 1, Sum.inr 1 => (N : ℝ) * pⱼ * (1 - pⱼ)
    | Sum.inr 0, Sum.inr 1 => 0
    | Sum.inr 1, Sum.inr 0 => 0

/-- Unfolding formula for `pmdhPairApproxCov`. -/
theorem pmdhPairApproxCov_def (N : ℕ) (pᵢ pⱼ : ℝ) :
    pmdhPairApproxCov N pᵢ pⱼ =
      Matrix.of fun a b : Unit ⊕ Fin 2 ↦
        match a, b with
        | Sum.inl (), Sum.inl () => (N : ℝ) * pᵢ * pⱼ * (1 - pᵢ * pⱼ)
        | Sum.inl (), Sum.inr 0 => (N : ℝ) * pᵢ * pⱼ * (1 - pᵢ)
        | Sum.inl (), Sum.inr 1 => (N : ℝ) * pᵢ * pⱼ * (1 - pⱼ)
        | Sum.inr 0, Sum.inl () => (N : ℝ) * pᵢ * pⱼ * (1 - pᵢ)
        | Sum.inr 1, Sum.inl () => (N : ℝ) * pᵢ * pⱼ * (1 - pⱼ)
        | Sum.inr 0, Sum.inr 0 => (N : ℝ) * pᵢ * (1 - pᵢ)
        | Sum.inr 1, Sum.inr 1 => (N : ℝ) * pⱼ * (1 - pⱼ)
        | Sum.inr 0, Sum.inr 1 => 0
        | Sum.inr 1, Sum.inr 0 => 0 :=
  rfl

/-- Exact match between `pmdhPairApproxCov` and the SBS co-occurrence covariances
`sbs_coocc_covariance` for distinct columns `i ≠ j`. -/
theorem pmdhPairApproxCov_eq_sbs_cov (N : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) {i j : ι} (hij : i ≠ j)
    (a b : Unit ⊕ Fin 2) :
    pmdhPairApproxCov N (p i) (p j) a b =
      cov[cooccCount (match a with | Sum.inl () => {i, j} | Sum.inr 0 => {i} | Sum.inr 1 => {j}),
        cooccCount (match b with | Sum.inl () => {i, j} | Sum.inr 0 => {i} | Sum.inr 1 => {j});
        sbsMeasure N (fun _ ↦ p) (fun _ ↦ hp0) (fun _ ↦ hp1)] := by
  rw [sbs_coocc_covariance]
  rcases a with ⟨⟩ | a <;> rcases b with ⟨⟩ | b
  · simp only [pmdhPairApproxCov, Matrix.of_apply, Finset.union_idempotent, Finset.inter_self,
      Finset.prod_pair hij]
    ring
  · fin_cases b
    · have hu : ({i, j} : Finset ι) ∪ {i} = {i, j} := by ext x; simp
      have hi : ({i, j} : Finset ι) ∩ {i} = {i} := by ext x; simp
      simp only [pmdhPairApproxCov, Matrix.of_apply, hu, hi, Finset.prod_pair hij,
        Finset.prod_singleton]
      ring
    · have hu : ({i, j} : Finset ι) ∪ {j} = {i, j} := by ext x; simp
      have hi : ({i, j} : Finset ι) ∩ {j} = {j} := by ext x; simp
      simp only [pmdhPairApproxCov, Matrix.of_apply, hu, hi, Finset.prod_pair hij,
        Finset.prod_singleton]
      ring
  · fin_cases a
    · have hu : ({i} : Finset ι) ∪ {i, j} = {i, j} := by ext x; simp
      have hi : ({i} : Finset ι) ∩ {i, j} = {i} := by ext x; simp
      simp only [pmdhPairApproxCov, Matrix.of_apply, hu, hi, Finset.prod_pair hij,
        Finset.prod_singleton]
      ring
    · have hu : ({j} : Finset ι) ∪ {i, j} = {i, j} := by ext x; simp
      have hi : ({j} : Finset ι) ∩ {i, j} = {j} := by ext x; simp
      simp only [pmdhPairApproxCov, Matrix.of_apply, hu, hi, Finset.prod_pair hij,
        Finset.prod_singleton]
      ring
  · fin_cases a <;> fin_cases b
    · simp only [pmdhPairApproxCov, Matrix.of_apply, Finset.union_idempotent, Finset.inter_self,
        Finset.prod_singleton]
    · have hi : ({i} : Finset ι) ∩ {j} = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_singleton.2 hij)
      simp [pmdhPairApproxCov, hi]
    · have hi : ({j} : Finset ι) ∩ {i} = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_singleton.2 hij.symm)
      simp [pmdhPairApproxCov, hi]
    · simp only [pmdhPairApproxCov, Matrix.of_apply, Finset.union_idempotent, Finset.inter_self,
        Finset.prod_singleton]

/-- Positive definiteness of the `2 × 2` observed covariance block
`(pmdhPairApproxCov N pᵢ pⱼ).submatrix Sum.inr Sum.inr` whenever `0 < N`, `0 < pᵢ < 1`, and
`0 < pⱼ < 1`. -/
theorem posDef_pmdhPairApproxCov_obs {N : ℕ} (hN : 0 < N) {pᵢ pⱼ : ℝ}
    (hpᵢ0 : 0 < pᵢ) (hpᵢ1 : pᵢ < 1) (hpⱼ0 : 0 < pⱼ) (hpⱼ1 : pⱼ < 1) :
    ((pmdhPairApproxCov N pᵢ pⱼ).submatrix Sum.inr Sum.inr).PosDef := by
  have hHerm : ((pmdhPairApproxCov N pᵢ pⱼ).submatrix Sum.inr Sum.inr).IsHermitian := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pmdhPairApproxCov]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have ha : 0 < (N : ℝ) * pᵢ * (1 - pᵢ) := by
    have h1 : 0 < 1 - pᵢ := sub_pos.mpr hpᵢ1
    positivity
  have hb : 0 < (N : ℝ) * pⱼ * (1 - pⱼ) := by
    have h1 : 0 < 1 - pⱼ := sub_pos.mpr hpⱼ1
    positivity
  have hquad :
      star x ⬝ᵥ ((pmdhPairApproxCov N pᵢ pⱼ).submatrix Sum.inr Sum.inr).mulVec x =
        ((N : ℝ) * pᵢ * (1 - pᵢ)) * x 0 ^ 2 + ((N : ℝ) * pⱼ * (1 - pⱼ)) * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.submatrix_apply,
      Matrix.of_apply, pmdhPairApproxCov, star_trivial]
    ring
  rw [hquad]
  have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext k
    fin_cases k
    · exact h.1
    · exact h.2
  rcases hx01 with hx0 | hx1
  · have h1 : 0 < ((N : ℝ) * pᵢ * (1 - pᵢ)) * x 0 ^ 2 := mul_pos ha (sq_pos_of_ne_zero hx0)
    have h2 : 0 ≤ ((N : ℝ) * pⱼ * (1 - pⱼ)) * x 1 ^ 2 := mul_nonneg hb.le (sq_nonneg _)
    linarith
  · have h1 : 0 ≤ ((N : ℝ) * pᵢ * (1 - pᵢ)) * x 0 ^ 2 := mul_nonneg ha.le (sq_nonneg _)
    have h2 : 0 < ((N : ℝ) * pⱼ * (1 - pⱼ)) * x 1 ^ 2 := mul_pos hb (sq_pos_of_ne_zero hx1)
    linarith

/-- Positive definiteness of the full `3 × 3` SBS normal approximation covariance matrix
`pmdhPairApproxCov N pᵢ pⱼ` whenever `0 < N`, `0 < pᵢ < 1`, and `0 < pⱼ < 1`. -/
theorem posDef_pmdhPairApproxCov {N : ℕ} (hN : 0 < N) {pᵢ pⱼ : ℝ}
    (hpᵢ0 : 0 < pᵢ) (hpᵢ1 : pᵢ < 1) (hpⱼ0 : 0 < pⱼ) (hpⱼ1 : pⱼ < 1) :
    (pmdhPairApproxCov N pᵢ pⱼ).PosDef := by
  have hHerm : (pmdhPairApproxCov N pᵢ pⱼ).IsHermitian := by
    ext a b
    rcases a with ⟨⟩ | a <;> rcases b with ⟨⟩ | b
    · simp [pmdhPairApproxCov]
    · fin_cases b <;> simp [pmdhPairApproxCov]
    · fin_cases a <;> simp [pmdhPairApproxCov]
    · fin_cases a <;> fin_cases b <;> simp [pmdhPairApproxCov]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1i : 0 < 1 - pᵢ := sub_pos.mpr hpᵢ1
  have h1j : 0 < 1 - pⱼ := sub_pos.mpr hpⱼ1
  have hc0 : 0 < (N : ℝ) * pᵢ * pⱼ * (1 - pᵢ) * (1 - pⱼ) := by positivity
  have hc1 : 0 < (N : ℝ) * pᵢ * (1 - pᵢ) := by positivity
  have hc2 : 0 < (N : ℝ) * pⱼ * (1 - pⱼ) := by positivity
  let v₀ := x (Sum.inl ())
  let v₁ := x (Sum.inr 0)
  let v₂ := x (Sum.inr 1)
  have hquad :
      star x ⬝ᵥ (pmdhPairApproxCov N pᵢ pⱼ).mulVec x =
        ((N : ℝ) * pᵢ * pⱼ * (1 - pᵢ) * (1 - pⱼ)) * v₀ ^ 2 +
          ((N : ℝ) * pᵢ * (1 - pᵢ)) * (v₁ + pⱼ * v₀) ^ 2 +
          ((N : ℝ) * pⱼ * (1 - pⱼ)) * (v₂ + pᵢ * v₀) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
      Fin.sum_univ_two, Matrix.of_apply, pmdhPairApproxCov, star_trivial, PUnit.default_eq_unit,
      v₀, v₁, v₂]
    ring
  rw [hquad]
  have hnonneg0 : 0 ≤ ((N : ℝ) * pᵢ * pⱼ * (1 - pᵢ) * (1 - pⱼ)) * v₀ ^ 2 :=
    mul_nonneg hc0.le (sq_nonneg _)
  have hnonneg1 : 0 ≤ ((N : ℝ) * pᵢ * (1 - pᵢ)) * (v₁ + pⱼ * v₀) ^ 2 :=
    mul_nonneg hc1.le (sq_nonneg _)
  have hnonneg2 : 0 ≤ ((N : ℝ) * pⱼ * (1 - pⱼ)) * (v₂ + pᵢ * v₀) ^ 2 :=
    mul_nonneg hc2.le (sq_nonneg _)
  by_cases hv₀ : v₀ ≠ 0
  · have hpos0 : 0 < ((N : ℝ) * pᵢ * pⱼ * (1 - pᵢ) * (1 - pⱼ)) * v₀ ^ 2 :=
      mul_pos hc0 (sq_pos_of_ne_zero hv₀)
    linarith
  · push Not at hv₀
    have hv₁₂ : v₁ ≠ 0 ∨ v₂ ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext k
      rcases k with ⟨⟩ | k
      · exact hv₀
      · fin_cases k
        · exact h.1
        · exact h.2
    rcases hv₁₂ with hv₁ | hv₂
    · have hsq1 : (v₁ + pⱼ * v₀) ^ 2 = v₁ ^ 2 := by rw [hv₀, mul_zero, add_zero]
      have hpos1 : 0 < ((N : ℝ) * pᵢ * (1 - pᵢ)) * (v₁ + pⱼ * v₀) ^ 2 := by
        rw [hsq1]
        exact mul_pos hc1 (sq_pos_of_ne_zero hv₁)
      linarith
    · have hsq2 : (v₂ + pᵢ * v₀) ^ 2 = v₂ ^ 2 := by rw [hv₀, mul_zero, add_zero]
      have hpos2 : 0 < ((N : ℝ) * pⱼ * (1 - pⱼ)) * (v₂ + pᵢ * v₀) ^ 2 := by
        rw [hsq2]
        exact mul_pos hc2 (sq_pos_of_ne_zero hv₂)
      linarith

private lemma inv_submatrix_inr_pmdhPairApproxCov {N : ℕ} (hN : 0 < N) {pᵢ pⱼ : ℝ}
    (hpᵢ0 : 0 < pᵢ) (hpᵢ1 : pᵢ < 1) (hpⱼ0 : 0 < pⱼ) (hpⱼ1 : pⱼ < 1) :
    ((pmdhPairApproxCov N pᵢ pⱼ).submatrix Sum.inr Sum.inr)⁻¹ =
      Matrix.diagonal fun k : Fin 2 ↦
        if k = 0 then ((N : ℝ) * pᵢ * (1 - pᵢ))⁻¹ else ((N : ℝ) * pⱼ * (1 - pⱼ))⁻¹ := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1i : 1 - pᵢ ≠ 0 := sub_ne_zero.mpr hpᵢ1.ne'
  have h1j : 1 - pⱼ ≠ 0 := sub_ne_zero.mpr hpⱼ1.ne'
  refine Matrix.inv_eq_right_inv ?_
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, pmdhPairApproxCov]
  · field_simp [hNne, hpᵢ0.ne', h1i]
  · field_simp [hNne, hpⱼ0.ne', h1j]

/-- Gaussian normal approximation conditional mean of `c_{ij}` given `c_i = x` and `c_j = y`:
`E[c_{ij} | c_i = x, c_j = y] = x * pⱼ + y * pᵢ - N * pⱼ * pᵢ`. -/
theorem gaussian_cond_coocc_mean {N : ℕ} (hN : 0 < N) {pᵢ pⱼ : ℝ}
    (hpᵢ0 : 0 < pᵢ) (hpᵢ1 : pᵢ < 1) (hpⱼ0 : 0 < pⱼ) (hpⱼ1 : pⱼ < 1)
    (obs : EuclideanSpace ℝ (Fin 2)) {x y : ℝ} (hx : obs 0 = x) (hy : obs 1 = y) :
    (pmdhPairApproxMean N pᵢ pⱼ).gaussianCondMean (pmdhPairApproxCov N pᵢ pⱼ) obs () =
      x * pⱼ + y * pᵢ - (N : ℝ) * pⱼ * pᵢ := by
  have hS₂₂ := posDef_pmdhPairApproxCov_obs hN hpᵢ0 hpᵢ1 hpⱼ0 hpⱼ1
  rw [EuclideanSpace.gaussianCondMean_of_posDef _ hS₂₂ obs,
    inv_submatrix_inr_pmdhPairApproxCov hN hpᵢ0 hpᵢ1 hpⱼ0 hpⱼ1]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1i : 1 - pᵢ ≠ 0 := sub_ne_zero.mpr hpᵢ1.ne'
  have h1j : 1 - pⱼ ≠ 0 := sub_ne_zero.mpr hpⱼ1.ne'
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
    EuclideanSpace.sumEquivProd, pmdhPairApproxMean, pmdhPairApproxCov, hx, hy]
  field_simp [hNne, hpᵢ0.ne', h1i, hpⱼ0.ne', h1j]
  ring

/-- Gaussian normal approximation conditional variance of `c_{ij}` given `(c_i, c_j)` via the
Schur complement: `Var(c_{ij} | c_i, c_j) = N * pᵢ * pⱼ * (1 - pᵢ) * (1 - pⱼ)`. -/
theorem gaussian_cond_coocc_variance {N : ℕ} (hN : 0 < N) {pᵢ pⱼ : ℝ}
    (hpᵢ0 : 0 < pᵢ) (hpᵢ1 : pᵢ < 1) (hpⱼ0 : 0 < pⱼ) (hpⱼ1 : pⱼ < 1) :
    (pmdhPairApproxCov N pᵢ pⱼ).gaussianCondCov () () =
      (N : ℝ) * pᵢ * pⱼ * (1 - pᵢ) * (1 - pⱼ) := by
  have hS₂₂ := posDef_pmdhPairApproxCov_obs hN hpᵢ0 hpᵢ1 hpⱼ0 hpⱼ1
  rw [Matrix.gaussianCondCov_of_posDef hS₂₂,
    inv_submatrix_inr_pmdhPairApproxCov hN hpᵢ0 hpᵢ1 hpⱼ0 hpⱼ1]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1i : 1 - pᵢ ≠ 0 := sub_ne_zero.mpr hpᵢ1.ne'
  have h1j : 1 - pⱼ ≠ 0 := sub_ne_zero.mpr hpⱼ1.ne'
  simp [Matrix.mul_apply, Fin.sum_univ_two, pmdhPairApproxCov]
  field_simp [hNne, hpᵢ0.ne', h1i, hpⱼ0.ne', h1j]
  ring

end GaussianValidation

/-! ### Four-Variable Binary Benchmark and Compiled-Source Discrepancy Witnesses -/

section BenchmarkAndErrata

/-- Non-degenerate 4-row dataset of 4 binary variables (`Fin 4 → ∀ _ : Fin 4, Bool`) for
validating the multi-feature pure LDP protocol, PMDH pushforward law, and Gaussian Schur
complement approximation with `q = 4 / 5` and `p = 1 / 10`. -/
@[expose]
def benchmarkDataset : Fin 4 → ∀ _ : Fin 4, Bool
  | 0, 0 => true
  | 0, 1 => true
  | 0, 2 => false
  | 0, 3 => false
  | 1, 0 => true
  | 1, 1 => false
  | 1, 2 => true
  | 1, 3 => false
  | 2, 0 => false
  | 2, 1 => true
  | 2, 2 => true
  | 2, 3 => true
  | 3, 0 => false
  | 3, 1 => false
  | 3, 2 => false
  | 3, 3 => true

/-- 4-feature product Unary Encoding protocol with `p = 1 / 10` and `q = 4 / 5`. -/
noncomputable def benchmarkProtocol :
    BasisPureLDPProtocol (∀ _ : Fin 4, Bool) (∀ _ : Fin 4, Bool → Bool)
      (∀ _ : Fin 4, Bool → Bool) (Σ _ : Fin 4, Bool) :=
  productUnaryEncoding (fun _ : Fin 4 ↦ Bool) (1 / 10) (4 / 5)
    (by norm_num) (by norm_num) (by norm_num)

/-- Non-vacuity and end-to-end validation on the 4-variable binary benchmark dataset with
`p = 1 / 10` and `q = 4 / 5`: distinct rows, non-trivial marginal and pair co-occurrence counts,
within-feature category mutual exclusivity, pure local and central privacy budget `4 * log 36`,
exact pushforward to `pmdhMeasure`, and positive definiteness of `pmdhPairApproxCov`. -/
theorem benchmark_four_binary_vars_valid :
    Function.Injective benchmarkDataset ∧
      trueCoocc (recordFeatureSet benchmarkDataset) {⟨0, true⟩} = 2 ∧
      trueCoocc (recordFeatureSet benchmarkDataset) {⟨0, true⟩, ⟨1, true⟩} = 1 ∧
      trueCoocc (recordFeatureSet benchmarkDataset) {⟨0, true⟩, ⟨0, false⟩} = 0 ∧
      IsPureLocalDP benchmarkProtocol.combinedKernel (4 * Real.log 36) ∧
      IsPureDP AdjacentDatasets (piKernel (n := 4) benchmarkProtocol.combinedKernel)
        (4 * Real.log 36) ∧
      (Measure.pi fun n : Fin 4 ↦ benchmarkProtocol.toMeasure (benchmarkDataset n)).map
          evidenceMatrix =
        pmdhMeasure (recordFeatureSet benchmarkDataset) (1 / 10) (4 / 5)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) ∧
      (pmdhPairApproxCov 4 (1 / 10) (4 / 5)).PosDef := by
  have hp0 : (0 : ℝ) < 1 / 10 := by norm_num
  have hpq : (1 / 10 : ℝ) < 4 / 5 := by norm_num
  have hq1 : (4 / 5 : ℝ) < 1 := by norm_num
  have hpriv := productUnaryEncoding_isPureLocalDP_and_isPureDP
    4 (fun _ : Fin 4 ↦ Bool) hp0 hpq hq1
  have hratio : ((4 / 5 : ℝ) * (1 - 1 / 10)) / ((1 / 10 : ℝ) * (1 - 4 / 5)) = 36 := by
    norm_num
  rw [hratio] at hpriv
  refine ⟨by decide, ?_, ?_, ?_, hpriv.1, hpriv.2, ?_, ?_⟩
  · rw [trueCoocc_recordFeatureSet_singleton]
    decide
  · rw [trueCoocc_eq_card_filter]
    decide
  · exact trueCoocc_recordFeatureSet_same_feature_eq_zero
      benchmarkDataset 0 (by decide : true ≠ false)
  · exact map_evidenceMatrix_productUnaryEncoding_eq_pmdhMeasure
      (fun _ : Fin 4 ↦ Bool) benchmarkDataset (1 / 10) (4 / 5) hp0.le hpq hq1.le
  · exact posDef_pmdhPairApproxCov (by norm_num) hp0 (hpq.trans hq1) (hp0.trans hpq) hq1

/-- Compiled-source erratum witness (Section 2.2): on the open simplex `0 < p < q < 1`, no
binary randomized-response kernel `randomizedResponseKernel p' q'` with `0 < p' < q' < 1` acts
as a right identity for `randomizedResponseKernel p q` under `compKernel`. -/
theorem erratum_rr_open_interior_no_identity {p q : ℝ} :
    0 < p → p < q → q < 1 →
      ¬ ∃ p' q' : ℝ, 0 < p' ∧ p' < q' ∧ q' < 1 ∧
        compKernel (randomizedResponseKernel p q) (randomizedResponseKernel p' q') =
          randomizedResponseKernel p q := by
  intro _ hpq _
  rintro ⟨p', q', hp'0, _, hq'1, hEq⟩
  have hft := congr_fun (congr_fun hEq false) true
  have htt := congr_fun (congr_fun hEq true) true
  rw [compKernel_randomizedResponseKernel] at hft htt
  simp only [randomizedResponseKernel_false_true, randomizedResponseKernel_true_true] at hft htt
  have hqp : 0 < q - p := sub_pos.mpr hpq
  have h1qp : 0 < 1 - (q' - p') := by linarith
  have hmul : (q - p) * (1 - (q' - p')) = 0 := by linear_combination -(htt - hft)
  exact (mul_pos hqp h1qp).ne' hmul

/-- Uniqueness of the boundary right identity on `[0, 1]^2`: for `0 < p < q < 1` and
`p', q' ∈ [0, 1]`, `randomizedResponseKernel p' q'` is a right identity for
`randomizedResponseKernel p q` if and only if `p' = 0` and `q' = 1`. -/
theorem erratum_rr_unique_right_identity {p q p' q' : ℝ}
    (hpq : p < q) (hp'0 : 0 ≤ p') (hq'1 : q' ≤ 1) :
    compKernel (randomizedResponseKernel p q) (randomizedResponseKernel p' q') =
        randomizedResponseKernel p q ↔
      p' = 0 ∧ q' = 1 := by
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · have hft := congr_fun (congr_fun hEq false) true
    have htt := congr_fun (congr_fun hEq true) true
    rw [compKernel_randomizedResponseKernel] at hft htt
    simp only [randomizedResponseKernel_false_true, randomizedResponseKernel_true_true] at hft htt
    have hqp : 0 < q - p := sub_pos.mpr hpq
    have h1qp : 0 ≤ 1 - (q' - p') := by linarith
    have hmul : (q - p) * (1 - (q' - p')) = 0 := by linear_combination -(htt - hft)
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd h hqp.ne'
    · exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    exact compKernel_randomizedResponseKernel_id_right p q

/-- Compiled-source erratum witness (Section 2.2): symmetry `p = 1 - q` and `p' = 1 - q'` is not
necessary for commutativity of binary randomized-response kernels. The asymmetric pairs
`(p, q) = (1 / 5, 3 / 5)` and `(p', q') = (1 / 4, 1 / 2)` satisfy `0 < p < q < 1`,
`0 < p' < q' < 1`, `p ≠ 1 - q`, `p' ≠ 1 - q'`, `(p, q) ≠ (p', q')`, yet commute under
`compKernel`. -/
theorem erratum_rr_comm_non_symmetric_witness :
    (0 < (1 / 5 : ℝ) ∧ (1 / 5 : ℝ) < 3 / 5 ∧ (3 / 5 : ℝ) < 1) ∧
      (0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1) ∧
      (1 / 5 : ℝ) ≠ 1 - 3 / 5 ∧ (1 / 4 : ℝ) ≠ 1 - 1 / 2 ∧
      ((1 / 5 : ℝ), (3 / 5 : ℝ)) ≠ (1 / 4, 1 / 2) ∧
      compKernel (randomizedResponseKernel (1 / 5) (3 / 5))
          (randomizedResponseKernel (1 / 4) (1 / 2)) =
        compKernel (randomizedResponseKernel (1 / 4) (1 / 2))
          (randomizedResponseKernel (1 / 5) (3 / 5)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [compKernel_randomizedResponseKernel_comm_iff]
  norm_num

/-- True alternating inner sum over `S' ⊆ S ⊆ J ∪ J'` in the TMDH covariance expansion:
`∑_{S' ⊆ S ⊆ J ∪ J'} (-1)^{|S| - |S'|} (1 - (q + p)^{|S ∩ V|} p^{|V| - |S ∩ V|})` where
`V = J ∩ J'`. -/
@[expose]
def appendixTVarTrueInnerSum {ι : Type*} [DecidableEq ι]
    (J J' S' : Finset ι) (p q : ℝ) : ℝ :=
  ∑ S ∈ (J ∪ J').powerset.filter (S' ⊆ ·),
    (-1 : ℝ) ^ (S.card - S'.card) *
      (1 - (q + p) ^ (S ∩ (J ∩ J')).card *
        p ^ ((J ∩ J').card - (S ∩ (J ∩ J')).card))

/-- Intermediate binomial sum expression carrying the spurious factor `(-1 : ℝ) ^ S'.card`. -/
@[expose]
def appendixTVarLine1120Expr {ι : Type*} [DecidableEq ι]
    (J J' S' : Finset ι) (p q : ℝ) : ℝ :=
  (-1 : ℝ) ^ S'.card *
    (if (((J ∪ J') \ (J ∩ J')) \ S') = ∅ then 1 else 0) *
    ∑ s_cap ∈ Finset.range (((J ∩ J') \ S').card + 1),
      (-1 : ℝ) ^ s_cap * (Nat.choose ((J ∩ J') \ S').card s_cap : ℝ) *
        (1 - (q + p) ^ ((S' ∩ (J ∩ J')).card + s_cap) *
          p ^ (((J ∩ J') \ S').card - s_cap))

/-- Closed-form expression without the spurious factor `(-1 : ℝ) ^ S'.card`. -/
@[expose]
def appendixTVarLine1136Factor {ι : Type*} [DecidableEq ι]
    (J J' S' : Finset ι) (p q : ℝ) : ℝ :=
  (if (((J ∪ J') \ (J ∩ J')) \ S') = ∅ then 1 else 0) *
    ((if ((J ∩ J') \ S') = ∅ then (1 : ℝ) else 0) -
      (q + p) ^ (S' ∩ (J ∩ J')).card * (-q) ^ ((J ∩ J') \ S').card)

private lemma sum_powerset_neg_one_pow_card {ι : Type*} [DecidableEq ι] (D : Finset ι) :
    (∑ T ∈ D.powerset, (-1 : ℝ) ^ T.card) = if D = ∅ then 1 else 0 := by
  have hprod : (∑ T ∈ D.powerset, (-1 : ℝ) ^ T.card) = (0 : ℝ) ^ D.card := by
    have h := Finset.prod_add (fun _ : ι ↦ (-1 : ℝ)) (fun _ : ι ↦ (1 : ℝ)) D
    simp only [neg_add_cancel, Finset.prod_const, one_pow, mul_one] at h
    exact h.symm
  rw [hprod]
  by_cases hD : D = ∅
  · subst hD
    simp
  · rw [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hD)), ite_eq_right hD]

private lemma sum_powerset_binomial_real {ι : Type*} (D : Finset ι) (a b : ℝ) :
    (∑ T ∈ D.powerset, a ^ T.card * b ^ (D.card - T.card)) = (a + b) ^ D.card := by
  classical
  have hprod :
      (∑ T ∈ D.powerset, a ^ T.card * b ^ (D.card - T.card)) =
        ∏ _ ∈ D, (a + b) := by
    rw [Finset.prod_add (fun _ : ι ↦ a) (fun _ : ι ↦ b) D]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hT)]
  rw [hprod, Finset.prod_const]

/-- Exact algebraic reduction of `appendixTVarTrueInnerSum`: for any `S' ⊆ J ∪ J'`,
`appendixTVarTrueInnerSum J J' S' p q = appendixTVarLine1136Factor J J' S' p q`, whereas
`appendixTVarLine1120Expr J J' S' p q = (-1 : ℝ) ^ S'.card * appendixTVarTrueInnerSum J J' S' p q`.
-/
theorem appendix_t_var_inner_sum_eq {ι : Type*} [DecidableEq ι]
    {J J' S' : Finset ι} (hS' : S' ⊆ J ∪ J') (p q : ℝ) :
    appendixTVarTrueInnerSum J J' S' p q = appendixTVarLine1136Factor J J' S' p q ∧
      appendixTVarLine1120Expr J J' S' p q =
        (-1 : ℝ) ^ S'.card * appendixTVarTrueInnerSum J J' S' p q := by
  let U := J ∪ J'
  let V := J ∩ J'
  let Δ := U \ V
  let V' := V \ S'
  let Δ' := Δ \ S'
  have hVU : V ⊆ U := Finset.inter_subset_union
  have hdisj_VΔ : Disjoint V Δ := disjoint_sdiff_self_right
  have hunion_VΔ : V ∪ Δ = U := Finset.union_sdiff_of_subset hVU
  have hbij :
      appendixTVarTrueInnerSum J J' S' p q =
        ∑ T ∈ V'.powerset ×ˢ Δ'.powerset,
          (-1 : ℝ) ^ T.2.card *
            ((-1 : ℝ) ^ T.1.card *
              (1 - (q + p) ^ ((S' ∩ V).card + T.1.card) *
                p ^ (V'.card - T.1.card))) := by
    rw [appendixTVarTrueInnerSum]
    refine Finset.sum_bij (fun S _ ↦ ((S \ S') ∩ V, (S \ S') ∩ Δ)) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_powerset.mpr ?_⟩
      · intro x hx
        rw [Finset.mem_inter, Finset.mem_sdiff] at hx
        exact Finset.mem_sdiff.mpr ⟨hx.2, hx.1.2⟩
      · intro x hx
        rw [Finset.mem_inter, Finset.mem_sdiff] at hx
        exact Finset.mem_sdiff.mpr ⟨hx.2, hx.1.2⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      rw [Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
      have h1 : (S₁ \ S') ∩ V = (S₂ \ S') ∩ V := (Prod.ext_iff.mp hEq).1
      have h2 : (S₁ \ S') ∩ Δ = (S₂ \ S') ∩ Δ := (Prod.ext_iff.mp hEq).2
      have hsdiff : S₁ \ S' = S₂ \ S' := by
        calc
          S₁ \ S' = (S₁ \ S') ∩ U :=
            (Finset.inter_eq_left.mpr (Finset.sdiff_subset.trans hS₁.1)).symm
          _ = ((S₁ \ S') ∩ V) ∪ ((S₁ \ S') ∩ Δ) := by
            rw [← hunion_VΔ, Finset.inter_union_distrib_left]
          _ = ((S₂ \ S') ∩ V) ∪ ((S₂ \ S') ∩ Δ) := by rw [h1, h2]
          _ = (S₂ \ S') ∩ U := by
            rw [← hunion_VΔ, Finset.inter_union_distrib_left]
          _ = S₂ \ S' :=
            Finset.inter_eq_left.mpr (Finset.sdiff_subset.trans hS₂.1)
      calc
        S₁ = S' ∪ (S₁ \ S') := (Finset.union_sdiff_of_subset hS₁.2).symm
        _ = S' ∪ (S₂ \ S') := by rw [hsdiff]
        _ = S₂ := Finset.union_sdiff_of_subset hS₂.2
    · rintro ⟨T₁, T₂⟩ hT
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hT
      have hT₁U : T₁ ⊆ U := hT.1.trans (Finset.sdiff_subset.trans hVU)
      have hT₂U : T₂ ⊆ U := hT.2.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
      have hdisjS' : Disjoint S' (T₁ ∪ T₂) := by
        rw [Finset.disjoint_union_right]
        exact ⟨Finset.disjoint_left.mpr fun x hxS' hx1 ↦ (Finset.mem_sdiff.mp (hT.1 hx1)).2 hxS',
          Finset.disjoint_left.mpr fun x hxS' hx2 ↦ (Finset.mem_sdiff.mp (hT.2 hx2)).2 hxS'⟩
      have hdisj1Δ : Disjoint T₁ Δ := hdisj_VΔ.mono_left (hT.1.trans Finset.sdiff_subset)
      have hdisj2V : Disjoint T₂ V := hdisj_VΔ.symm.mono_left (hT.2.trans Finset.sdiff_subset)
      refine ⟨S' ∪ (T₁ ∪ T₂), Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset hS' (Finset.union_subset hT₁U hT₂U)), Finset.subset_union_left⟩, ?_⟩
      have hsdiff : (S' ∪ (T₁ ∪ T₂)) \ S' = T₁ ∪ T₂ :=
        Finset.union_sdiff_cancel_left hdisjS'
      rw [hsdiff]
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp hdisj2V, Finset.union_empty,
          Finset.inter_eq_left.mpr (hT.1.trans Finset.sdiff_subset)]
      · dsimp only
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp hdisj1Δ, Finset.empty_union,
          Finset.inter_eq_left.mpr (hT.2.trans Finset.sdiff_subset)]
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      have hdisj12 : Disjoint ((S \ S') ∩ V) ((S \ S') ∩ Δ) :=
        hdisj_VΔ.mono Finset.inter_subset_right Finset.inter_subset_right
      have hunion_part : ((S \ S') ∩ V) ∪ ((S \ S') ∩ Δ) = S \ S' := by
        rw [← Finset.inter_union_distrib_left, hunion_VΔ,
          Finset.inter_eq_left.mpr (Finset.sdiff_subset.trans hS.1)]
      have hcard_sdiff : S.card - S'.card =
          ((S \ S') ∩ V).card + ((S \ S') ∩ Δ).card := by
        calc
          S.card - S'.card = (S \ S').card := (Finset.card_sdiff_of_subset hS.2).symm
          _ = (((S \ S') ∩ V) ∪ ((S \ S') ∩ Δ)).card := by rw [hunion_part]
          _ = ((S \ S') ∩ V).card + ((S \ S') ∩ Δ).card :=
            Finset.card_union_of_disjoint hdisj12
      have hinterV : S ∩ V = (S' ∩ V) ∪ ((S \ S') ∩ V) := by
        calc
          S ∩ V = (S' ∪ (S \ S')) ∩ V := by rw [Finset.union_sdiff_of_subset hS.2]
          _ = (S' ∩ V) ∪ ((S \ S') ∩ V) := Finset.union_inter_distrib_right _ _ _
      have hdisjSV : Disjoint (S' ∩ V) ((S \ S') ∩ V) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).1).2 (Finset.mem_inter.mp hx1).1
      have hcard_interV : (S ∩ V).card = (S' ∩ V).card + ((S \ S') ∩ V).card := by
        rw [hinterV, Finset.card_union_of_disjoint hdisjSV]
      have hV_split : (S' ∩ V) ∪ V' = V := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, V']
        tauto
      have hdisj_Vsplit : Disjoint (S' ∩ V) V' :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦
          (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
      have hV_card : V.card = (S' ∩ V).card + V'.card := by
        calc
          V.card = ((S' ∩ V) ∪ V').card := by rw [hV_split]
          _ = (S' ∩ V).card + V'.card := Finset.card_union_of_disjoint hdisj_Vsplit
      have hrem : (J ∩ J').card - (S ∩ (J ∩ J')).card = V'.card - ((S \ S') ∩ V).card := by
        change V.card - (S ∩ V).card = V'.card - ((S \ S') ∩ V).card
        omega
      rw [hcard_sdiff, pow_add, hrem, hcard_interV]
      ring
  have hprod_sum :
      appendixTVarTrueInnerSum J J' S' p q =
        (∑ T₂ ∈ Δ'.powerset, (-1 : ℝ) ^ T₂.card) *
          ∑ T₁ ∈ V'.powerset,
            (-1 : ℝ) ^ T₁.card *
              (1 - (q + p) ^ ((S' ∩ V).card + T₁.card) * p ^ (V'.card - T₁.card)) := by
    rw [hbij, Finset.sum_product_right, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T₂ _ ↦ ?_
    dsimp only
    rw [← Finset.mul_sum]
  have hinner_V' :
      (∑ T₁ ∈ V'.powerset,
        (-1 : ℝ) ^ T₁.card *
          (1 - (q + p) ^ ((S' ∩ V).card + T₁.card) * p ^ (V'.card - T₁.card))) =
        (if V' = ∅ then (1 : ℝ) else 0) -
          (q + p) ^ (S' ∩ V).card * (-q) ^ V'.card := by
    have hrew : ∀ T₁ : Finset ι,
        (-1 : ℝ) ^ T₁.card *
          (1 - (q + p) ^ ((S' ∩ V).card + T₁.card) * p ^ (V'.card - T₁.card)) =
          (-1 : ℝ) ^ T₁.card -
            (q + p) ^ (S' ∩ V).card * ((-(q + p)) ^ T₁.card * p ^ (V'.card - T₁.card)) := by
      intro T₁
      rw [pow_add, neg_eq_neg_one_mul (q + p), mul_pow]
      ring
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_powerset_neg_one_pow_card V', sum_powerset_binomial_real V' (-(q + p)) p]
    have hqp : -(q + p) + p = -q := by ring
    rw [hqp]
  have hmain : appendixTVarTrueInnerSum J J' S' p q = appendixTVarLine1136Factor J J' S' p q := by
    rw [hprod_sum, sum_powerset_neg_one_pow_card Δ', hinner_V', appendixTVarLine1136Factor]
  refine ⟨hmain, ?_⟩
  rw [appendixTVarLine1120Expr]
  have hbinom :
      (∑ s_cap ∈ Finset.range (V'.card + 1),
        (-1 : ℝ) ^ s_cap * (Nat.choose V'.card s_cap : ℝ) *
          (1 - (q + p) ^ ((S' ∩ V).card + s_cap) * p ^ (V'.card - s_cap))) =
        ∑ T₁ ∈ V'.powerset,
          (-1 : ℝ) ^ T₁.card *
            (1 - (q + p) ^ ((S' ∩ V).card + T₁.card) * p ^ (V'.card - T₁.card)) := by
    let g : ℕ → ℝ := fun s_cap ↦
      (-1 : ℝ) ^ s_cap *
        (1 - (q + p) ^ ((S' ∩ V).card + s_cap) * p ^ (V'.card - s_cap))
    have hpow_eq : V'.powerset = (Finset.range (V'.card + 1)).biUnion V'.powersetCard := by
      ext T₁
      simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      refine ⟨fun hT₁ ↦ ⟨T₁.card, Nat.lt_succ_of_le (Finset.card_le_card hT₁), hT₁, rfl⟩, ?_⟩
      rintro ⟨_, _, hT₁, _⟩
      exact hT₁
    have hdisj_card :
        (Finset.range (V'.card + 1) : Set ℕ).PairwiseDisjoint V'.powersetCard := by
      intro s₁ _ s₂ _ hs
      rw [Function.onFun, Finset.disjoint_left]
      intro T₁ h1 h2
      exact hs ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
    symm
    calc
      (∑ T₁ ∈ V'.powerset, g T₁.card)
          = ∑ T₁ ∈ (Finset.range (V'.card + 1)).biUnion V'.powersetCard, g T₁.card := by
            rw [hpow_eq]
      _ = ∑ s_cap ∈ Finset.range (V'.card + 1), ∑ T₁ ∈ V'.powersetCard s_cap, g T₁.card :=
            Finset.sum_biUnion hdisj_card
      _ = ∑ s_cap ∈ Finset.range (V'.card + 1),
            (Nat.choose V'.card s_cap : ℝ) * g s_cap := by
          refine Finset.sum_congr rfl fun s_cap _ ↦ ?_
          have hcongr : (∑ T₁ ∈ V'.powersetCard s_cap, g T₁.card) =
              ∑ _T₁ ∈ V'.powersetCard s_cap, g s_cap :=
            Finset.sum_congr rfl fun T₁ hT₁ ↦ by rw [(Finset.mem_powersetCard.mp hT₁).2]
          rw [hcongr, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      _ = _ := by
          refine Finset.sum_congr rfl fun s_cap _ ↦ ?_
          dsimp [g]
          ring
  rw [hbinom, hinner_V', mul_assoc]
  change (-1 : ℝ) ^ S'.card * appendixTVarLine1136Factor J J' S' p q =
    (-1 : ℝ) ^ S'.card * appendixTVarTrueInnerSum J J' S' p q
  rw [hmain]

/-- Compiled-source erratum witness (Appendix C.2): for `J = J' = S' = ({0} : Finset (Fin 1))`
and `p = 1 / 4`, `q = 3 / 4`, the intermediate binomial expression `appendixTVarLine1120Expr`
carrying the spurious factor `(-1 : ℝ) ^ S'.card` equals `- appendixTVarTrueInnerSum`, whereas
`appendixTVarLine1136Factor` (omitting `(-1 : ℝ) ^ S'.card`) equals
`appendixTVarTrueInnerSum`. -/
theorem erratum_appendix_t_var_sign_witness :
    let J : Finset (Fin 1) := {0}
    appendixTVarLine1120Expr J J J (1 / 4) (3 / 4) =
        - appendixTVarTrueInnerSum J J J (1 / 4) (3 / 4) ∧
      appendixTVarLine1136Factor J J J (1 / 4) (3 / 4) =
        appendixTVarTrueInnerSum J J J (1 / 4) (3 / 4) := by
  intro J
  have hsub : J ⊆ J ∪ J := Finset.subset_union_left
  obtain ⟨h1, h2⟩ := appendix_t_var_inner_sum_eq hsub (1 / 4) (3 / 4)
  have hcard : J.card = 1 := Finset.card_singleton 0
  rw [hcard, pow_one, neg_one_mul] at h2
  exact ⟨h2, h1.symm⟩

/-- Strict non-vanishing counterexample witness for the Appendix C.2 sign discrepancy: for
`J = J' = S' = ({0} : Finset (Fin 1))` and `p = 1 / 10`, `q = 4 / 5` (with `0 < p < q < 1`),
`appendixTVarLine1120Expr = - appendixTVarTrueInnerSum` and
`appendixTVarLine1120Expr ≠ appendixTVarTrueInnerSum` (`-1 / 10 ≠ 1 / 10`), while
`appendixTVarLine1136Factor = appendixTVarTrueInnerSum`. -/
theorem erratum_appendix_t_var_sign_ne_witness :
    let J : Finset (Fin 1) := {0}
    appendixTVarLine1120Expr J J J (1 / 10) (4 / 5) =
        - appendixTVarTrueInnerSum J J J (1 / 10) (4 / 5) ∧
      appendixTVarLine1120Expr J J J (1 / 10) (4 / 5) ≠
        appendixTVarTrueInnerSum J J J (1 / 10) (4 / 5) ∧
      appendixTVarLine1136Factor J J J (1 / 10) (4 / 5) =
        appendixTVarTrueInnerSum J J J (1 / 10) (4 / 5) := by
  intro J
  have hsub : J ⊆ J ∪ J := Finset.subset_union_left
  obtain ⟨h1, h2⟩ := appendix_t_var_inner_sum_eq hsub (1 / 10) (4 / 5)
  have hcard : J.card = 1 := Finset.card_singleton 0
  rw [hcard, pow_one, neg_one_mul] at h2
  have hval : appendixTVarLine1136Factor J J J (1 / 10) (4 / 5) = 1 / 10 := by
    have hdiff1 : (((J ∪ J) \ (J ∩ J)) \ J) = ∅ := by simp [J]
    have hdiff2 : ((J ∩ J) \ J) = ∅ := by simp [J]
    have hinter : (J ∩ (J ∩ J)).card = 1 := by simp [J]
    rw [appendixTVarLine1136Factor, hdiff1, ite_eq_left rfl, one_mul, hdiff2, ite_eq_left rfl,
      Finset.card_empty, pow_zero, mul_one, hinter, pow_one]
    norm_num
  have htrue : appendixTVarTrueInnerSum J J J (1 / 10) (4 / 5) = 1 / 10 := h1.trans hval
  refine ⟨h2, ?_, h1.symm⟩
  rw [h2, htrue]
  norm_num

end BenchmarkAndErrata

end Papers.arxiv_2205_11121

end
