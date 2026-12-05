module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narayanaswamy Balakrishnan, Elena Castilla,
   María Jaenada, Leandro Pardo, "Robust inference for non-destructive one-shot device testing
   under step-stress model with exponential lifetimes", arXiv:2204.11560 (v1),
   https://arxiv.org/abs/2204.11560v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Multinomial.Moments
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Multinomial Central Limit Theorems, Weak Law, and Gaussian Tail Probabilities

Asymptotic probability bridges from canonical multinomial laws
(`TauCeti.Probability.multinomialMeasure`) and multivariate central limit theorems to fixed- and
triangular-array multinomial asymptotic normality, the multinomial weak law of large numbers,
and exact/asymptotic two-sided tail and power probabilities for unit-variance real Gaussian laws.

## Main declarations

- `Papers.arxiv_2204_11560.multinomialCovMatrix`, `multinomialCovMatrix_posSemidef`:
  Multinomial covariance matrix
  $\mathrm{diag}(\boldsymbol{p}) - \boldsymbol{p}\boldsymbol{p}^T$ and its positive
  semidefiniteness on the standard simplex.
- `Papers.arxiv_2204_11560.simplexVec`, `Papers.arxiv_2204_11560.empFreqVec`:
  Euclidean embeddings of standard-simplex probability vectors and empirical cell frequencies.
- `Papers.arxiv_2204_11560.tendstoInDistribution_multinomial_triangular`,
  `Papers.arxiv_2204_11560.tendstoInDistribution_multinomial`:
  Triangular-array ($p_N \to p_0$) and fixed-parameter multinomial central limit theorems.
- `Papers.arxiv_2204_11560.tendsto_measureReal_norm_empFreqVec_sub_ge`,
  `Papers.arxiv_2204_11560.tendsto_measureReal_norm_empFreqVec_sub_const_ge`:
  Multinomial weak laws of large numbers in Euclidean norm.
- `Papers.arxiv_2204_11560.stdNormCdf`, `Papers.arxiv_2204_11560.stdNormQuantile`:
  Standard normal cumulative distribution function $\Phi$ and quantile function $z_u$.
- `Papers.arxiv_2204_11560.measureReal_abs_le_gaussianReal_one`,
  `Papers.arxiv_2204_11560.measureReal_abs_gt_gaussianReal_one`,
  `Papers.arxiv_2204_11560.tendsto_measureReal_abs_gt_of_tendstoInDistribution_gaussianReal`,
  `Papers.arxiv_2204_11560.tendsto_measureReal_abs_le_of_tendstoInDistribution_gaussianReal`:
  Exact and limiting two-sided Gaussian rejection and coverage probabilities.
- `Papers.arxiv_2204_11560.twoSidedNormalPower_lt_one`,
  `Papers.arxiv_2204_11560.twoSidedNormalPower_ge`,
  `Papers.arxiv_2204_11560.counterexample_asymmetric_two_mul_tail`:
  Strict bounds on the two-sided unit-variance Gaussian power function and refutation of the
  asymmetric one-sided factor-of-two tail identity $2(1 - \Phi(c - \mu))$.

## Source correspondence

Provides multinomial CLT/WLLN and two-sided Gaussian probability infrastructure supporting
`arXiv:2204.11560v1`, Sections 3–6 (`thm:asymptoticestimator`, `remark:4`, `sec:interval`, and
`sec:robusttest`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2204_11560

/-! ### 1. Multinomial Covariance Matrix and Euclidean Embeddings -/

public section

/-- Multinomial covariance matrix $\mathrm{diag}(p) - p p^T$ associated with a real vector `p`. -/
def multinomialCovMatrix {ι : Type*} [DecidableEq ι] (p : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal p - Matrix.vecMulVec p p

/-- Defining identity for `multinomialCovMatrix`. -/
lemma multinomialCovMatrix_def {ι : Type*} [DecidableEq ι] (p : ι → ℝ) :
    multinomialCovMatrix p = Matrix.diagonal p - Matrix.vecMulVec p p := by rfl

/-- Coordinate entry of `multinomialCovMatrix p`. -/
@[simp]
lemma multinomialCovMatrix_apply {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (i j : ι) :
    multinomialCovMatrix p i j = (if i = j then p i else 0) - p i * p j := by
  simp [multinomialCovMatrix, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

/-- For every probability vector `p` in the standard simplex, `multinomialCovMatrix p` is
symmetric positive semidefinite. -/
theorem multinomialCovMatrix_posSemidef {ι : Type*} [Finite ι] [DecidableEq ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    (multinomialCovMatrix (fun j ↦ (p.weights j : ℝ))).PosSemidef := by
  cases nonempty_fintype ι
  have hprob : IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure 1 p) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 p
  have hmem : MemLp id 2
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) :=
    TauCeti.Probability.memLp_id_map_multinomialToEuclidean_multinomialMeasure 1 p
  have hcov :
      TauCeti.covMatrix
          ((TauCeti.Probability.multinomialMeasure 1 p).map
            TauCeti.Probability.multinomialToEuclidean) =
        multinomialCovMatrix (fun j ↦ (p.weights j : ℝ)) := by
    rw [TauCeti.Probability.covMatrix_map_multinomialToEuclidean_multinomialMeasure 1 p]
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.vecMulVec_apply]
  rw [← hcov]
  exact TauCeti.posSemidef_covMatrix _ hmem

/-- Euclidean probability vector associated with a point of the standard simplex. -/
noncomputable def simplexVec {ι : Type*} (p : Convexity.StdSimplex ℝ≥0 ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j ↦ (p.weights j : ℝ))

/-- Defining identity for `simplexVec`. -/
lemma simplexVec_def {ι : Type*} (p : Convexity.StdSimplex ℝ≥0 ι) :
    simplexVec p = WithLp.toLp 2 (fun j ↦ (p.weights j : ℝ)) := by rfl

/-- Coordinate evaluation of `simplexVec`. -/
@[simp]
lemma simplexVec_apply {ι : Type*} (p : Convexity.StdSimplex ℝ≥0 ι) (j : ι) :
    simplexVec p j = (p.weights j : ℝ) := by rfl

/-- Empirical frequency vector $N^{-1} k$ in `EuclideanSpace ℝ ι` for a count vector `k`. -/
noncomputable def empFreqVec {ι : Type*} (N : ℕ) (k : ι → ℕ) : EuclideanSpace ℝ ι :=
  ((N : ℝ)⁻¹) • TauCeti.Probability.multinomialToEuclidean k

/-- Defining identity for `empFreqVec`. -/
lemma empFreqVec_def {ι : Type*} (N : ℕ) (k : ι → ℕ) :
    empFreqVec N k = ((N : ℝ)⁻¹) • TauCeti.Probability.multinomialToEuclidean k := by rfl

/-- Coordinate evaluation of `empFreqVec`. -/
@[simp]
lemma empFreqVec_apply {ι : Type*} (N : ℕ) (k : ι → ℕ) (j : ι) :
    empFreqVec N k j = (k j : ℝ) / (N : ℝ) := by
  simp [empFreqVec, div_eq_inv_mul]

/-- The empirical frequency map `empFreqVec N` is Borel measurable. -/
lemma measurable_empFreqVec {ι : Type*} (N : ℕ) : Measurable (empFreqVec (ι := ι) N) :=
  (WithLp.measurable_toLp 2 (ι → ℝ)).comp <|
    ((WithLp.measurable_ofLp 2 (ι → ℝ)).comp
      (TauCeti.Probability.measurable_multinomialToEuclidean (ι := ι))).const_smul ((N : ℝ)⁻¹)

end

/-! ### 2. Triangular-Array and Fixed-Parameter Multinomial Central Limit Theorems -/

section MultinomialCLTHelpers

private noncomputable def singleCentered {ι : Type*} [DecidableEq ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) (x : ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (Pi.single x (1 : ℝ) : ι → ℝ) - simplexVec p

private lemma singleCentered_apply {ι : Type*} [DecidableEq ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) (x a : ι) :
    singleCentered p x a = (if a = x then 1 else 0) - (p.weights a : ℝ) := by
  simp [singleCentered]

private lemma sum_simplex_weights_real {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    ∑ a : ι, (p.weights a : ℝ) = 1 := by
  exact_mod_cast p.total_of_fintype

private lemma norm_singleCentered_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) (x : ι) :
    ‖singleCentered p x‖ ≤ 2 := by
  have h1 : ‖WithLp.toLp 2 (Pi.single x (1 : ℝ) : ι → ℝ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ a : ι, ‖(Pi.single x (1 : ℝ) : ι → ℝ) a‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro a _ hax
        simp [Pi.single_eq_of_ne hax]
      · intro hx
        exact absurd (Finset.mem_univ x) hx
    rw [hsum, Real.sqrt_one]
  have h2 : ‖simplexVec p‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_one.mpr ?_
    have hle : ∀ a : ι, (p.weights a : ℝ) ≤ 1 := fun a ↦ by
      rw [← sum_simplex_weights_real p]
      exact Finset.single_le_sum (fun b _ ↦ (p.weights b).coe_nonneg) (Finset.mem_univ a)
    calc
      ∑ a : ι, ‖simplexVec p a‖ ^ 2
          = ∑ a : ι, (p.weights a : ℝ) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp [Real.norm_of_nonneg (p.weights a).coe_nonneg]
      _ ≤ ∑ a : ι, (p.weights a : ℝ) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            have h0 : 0 ≤ (p.weights a : ℝ) := (p.weights a).coe_nonneg
            nlinarith [hle a]
      _ = 1 := sum_simplex_weights_real p
  calc
    ‖singleCentered p x‖
        ≤ ‖WithLp.toLp 2 (Pi.single x (1 : ℝ) : ι → ℝ)‖ + ‖simplexVec p‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add h1.le h2
    _ = 2 := by norm_num

private lemma integral_singleCentered_categorical {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (p : Convexity.StdSimplex ℝ≥0 ι) :
    ∫ x, singleCentered p x ∂(TauCeti.Probability.categoricalMeasure p) = 0 := by
  rw [TauCeti.Probability.integral_categoricalMeasure]
  ext a
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_zero, Pi.zero_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hpt (x : ι) :
      (p.weights x : ℝ) * (singleCentered p x).ofLp a =
        (if a = x then (p.weights x : ℝ) else 0) -
          (p.weights x : ℝ) * (p.weights a : ℝ) := by
    rw [show (singleCentered p x).ofLp a = singleCentered p x a from rfl,
      singleCentered_apply]
    split_ifs <;> ring
  simp_rw [hpt, Finset.sum_sub_distrib]
  have h1 : ∑ x : ι, (if a = x then (p.weights x : ℝ) else 0) = (p.weights a : ℝ) := by
    simp
  have h2 : ∑ x : ι, (p.weights x : ℝ) * (p.weights a : ℝ) = (p.weights a : ℝ) := by
    rw [← Finset.sum_mul, sum_simplex_weights_real, one_mul]
  rw [h1, h2, sub_self]

private lemma integral_mul_singleCentered_categorical {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (p : Convexity.StdSimplex ℝ≥0 ι)
    (a b : ι) :
    ∫ x, singleCentered p x a * singleCentered p x b
        ∂(TauCeti.Probability.categoricalMeasure p) =
      multinomialCovMatrix (fun j ↦ (p.weights j : ℝ)) a b := by
  rw [TauCeti.Probability.integral_categoricalMeasure]
  simp only [smul_eq_mul, singleCentered_apply]
  have hexp (x : ι) :
      (p.weights x : ℝ) *
          (((if a = x then 1 else 0) - (p.weights a : ℝ)) *
            ((if b = x then 1 else 0) - (p.weights b : ℝ))) =
        (if a = x then (if b = x then (p.weights x : ℝ) else 0) else 0) -
          (if b = x then (p.weights x : ℝ) else 0) * (p.weights a : ℝ) -
          (if a = x then (p.weights x : ℝ) else 0) * (p.weights b : ℝ) +
          (p.weights x : ℝ) * ((p.weights a : ℝ) * (p.weights b : ℝ)) := by
    split_ifs <;> ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hdiag :
      ∑ x : ι, (if a = x then (if b = x then (p.weights x : ℝ) else 0) else 0) =
        if a = b then (p.weights a : ℝ) else 0 := by
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab; simp
      · have hba : b ≠ a := Ne.symm hab
        simp [hab, hba]
    · intro x _ hxa
      simp [Ne.symm hxa]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  rw [hdiag, sum_simplex_weights_real]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, one_mul, multinomialCovMatrix_apply]
  ring

private lemma sum_singleCentered_eq_empFreqVec {ι : Type*} [DecidableEq ι]
    {N : ℕ} (hN : 1 ≤ N) (p : Convexity.StdSimplex ℝ≥0 ι) (ω : Fin N → ι) :
    ∑ j ∈ Finset.range N,
        (if h : j < N then (√(N : ℝ))⁻¹ • singleCentered p (ω ⟨j, h⟩) else 0) =
      √(N : ℝ) •
        (empFreqVec N (fun a ↦ (Finset.univ.filter fun k : Fin N ↦ ω k = a).card) -
          simplexVec p) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsqrt_ne : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
  ext a
  have hrange :
      (∑ j ∈ Finset.range N,
          if h : j < N then ((√(N : ℝ))⁻¹ • singleCentered p (ω ⟨j, h⟩)).ofLp a else 0) =
        ∑ k : Fin N, (√(N : ℝ))⁻¹ * singleCentered p (ω k) a := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦
      if h : j < N then ((√(N : ℝ))⁻¹ • singleCentered p (ω ⟨j, h⟩)).ofLp a else 0) N]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [k.isLt]
  have hlhs :
      (∑ j ∈ Finset.range N,
          if h : j < N then (√(N : ℝ))⁻¹ • singleCentered p (ω ⟨j, h⟩) else 0).ofLp a =
        ∑ k : Fin N, (√(N : ℝ))⁻¹ * singleCentered p (ω k) a := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hrange
    split_ifs <;> rfl
  rw [hlhs]
  simp only [singleCentered_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, empFreqVec_apply, simplexVec_apply]
  have hcard :
      ∑ k : Fin N, (if a = ω k then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun k : Fin N ↦ ω k = a).card : ℝ) := by
    rw [Finset.sum_boole]
    congr 2
    ext k
    simp [eq_comm]
  rw [hcard]
  field_simp [hsqrt_ne]
  rw [Real.sq_sqrt hNpos.le]

private lemma integral_eval_pi_categoricalMeasure {ι E : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Convexity.StdSimplex ℝ≥0 ι) {N : ℕ} (k : Fin N) (g : ι → E) :
    ∫ ω : Fin N → ι, g (ω k)
        ∂(Measure.pi fun _ : Fin N ↦ TauCeti.Probability.categoricalMeasure p) =
      ∫ x, g x ∂(TauCeti.Probability.categoricalMeasure p) := by
  have hmp := measurePreserving_eval
    (fun _ : Fin N ↦ TauCeti.Probability.categoricalMeasure p) k
  exact (integral_map hmp.measurable.aemeasurable
    StronglyMeasurable.of_discrete.aestronglyMeasurable).symm.trans (by rw [hmp.map_eq])

end MultinomialCLTHelpers

public section

/-- **Triangular-array multinomial central limit theorem**: if cell probability vectors
`pSeq N` in the standard simplex converge coordinatewise to `p₀` and count vectors `n N`
eventually follow `multinomialMeasure N (pSeq N)`, then the normalized empirical frequencies
`√N • (empFreqVec N (n N) - simplexVec (pSeq N))` converge in distribution to the centered
multivariate Gaussian law with covariance `multinomialCovMatrix p₀`. -/
theorem tendstoInDistribution_multinomial_triangular
    {ι Ω' : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {pSeq : ℕ → Convexity.StdSimplex ℝ≥0 ι} {p₀ : Convexity.StdSimplex ℝ≥0 ι}
    (hp : ∀ j, Tendsto (fun N ↦ ((pSeq N).weights j : ℝ)) atTop (𝓝 ((p₀.weights j : ℝ))))
    {n : (N : ℕ) → Ω N → (ι → ℕ)}
    (hn_meas : ∀ N, AEMeasurable (n N) (P N))
    (hn : ∀ᶠ N in atTop,
      HasLaw (n N) (TauCeti.Probability.multinomialMeasure N (pSeq N)) (P N))
    {Z : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z
      (multivariateGaussian 0 (multinomialCovMatrix (fun j ↦ (p₀.weights j : ℝ)))) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) • (empFreqVec N (n N ω) - simplexVec (pSeq N)))
      atTop Z P P' := by
  let mι : MeasurableSpace ι := ⊤
  have hmsc : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let μ : (N : ℕ) → Measure (Fin N → ι) := fun N ↦
    Measure.pi (fun _ : Fin N ↦ TauCeti.Probability.categoricalMeasure (pSeq N))
  let Y : (N : ℕ) → ℕ → (Fin N → ι) → EuclideanSpace ℝ ι := fun N j ω ↦
    if h : j < N then (√(N : ℝ))⁻¹ • singleCentered (pSeq N) (ω ⟨j, h⟩) else 0
  have hY_meas (N j : ℕ) : Measurable (Y N j) := by
    by_cases hj : j < N
    · have heq : Y N j = fun ω ↦ (√(N : ℝ))⁻¹ • singleCentered (pSeq N) (ω ⟨j, hj⟩) := by
        ext ω; simp [Y, hj]
      rw [heq]
      exact (show Measurable fun x ↦ (√(N : ℝ))⁻¹ • singleCentered (pSeq N) x from
        fun _ _ ↦ trivial).comp (measurable_pi_apply (⟨j, hj⟩ : Fin N))
    · have heq : Y N j = 0 := by ext ω; simp [Y, hj]
      rw [heq]
      exact measurable_const
  have hY_norm (N j : ℕ) (hj : j < N) (ω : Fin N → ι) :
      ‖Y N j ω‖ ≤ 2 / √(N : ℝ) := by
    simp only [Y, hj, ↓reduceDIte, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_singleCentered_le (pSeq N) _)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hLp (N : ℕ) (j : ℕ) (hj : j < N) : MemLp (Y N j) 2 (μ N) :=
    MemLp.of_bound (hY_meas N j).aestronglyMeasurable (2 / √(N : ℝ))
      (ae_of_all _ (hY_norm N j hj))
  have hindep (N : ℕ) : iIndepFun ((Finset.range N).restrict (Y N)) (μ N) := by
    have hpi : iIndepFun (fun (k : Fin N) (ω : Fin N → ι) ↦ ω k) (μ N) :=
      iIndepFun_pi (fun _ ↦ aemeasurable_id)
    let e : Finset.range N → Fin N := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have he_inj : Function.Injective e := fun j₁ j₂ h ↦
      Subtype.ext (congrArg Fin.val h)
    have hcomp := (hpi.precomp he_inj).comp
      (fun _ x ↦ (√(N : ℝ))⁻¹ • singleCentered (pSeq N) x)
      (fun _ ↦ show Measurable fun x ↦ (√(N : ℝ))⁻¹ • singleCentered (pSeq N) x from
        fun _ _ ↦ trivial)
    refine hcomp.congr fun j ↦ ae_of_all _ fun ω ↦ ?_
    simp [Y, e, Finset.mem_range.mp j.2]
  have hmean (N : ℕ) (j : ℕ) (hj : j < N) : ∫ ω, Y N j ω ∂(μ N) = 0 := by
    have heq : (fun ω ↦ Y N j ω) =
        fun ω ↦ (√(N : ℝ))⁻¹ • singleCentered (pSeq N) (ω ⟨j, hj⟩) := by
      ext ω; simp [Y, hj]
    rw [heq, integral_smul,
      integral_eval_pi_categoricalMeasure (pSeq N) ⟨j, hj⟩ (singleCentered (pSeq N)),
      integral_singleCentered_categorical, smul_zero]
  have hlind (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun N ↦ ∑ j ∈ Finset.range N,
        ∫ ω in {ω | ε < ‖Y N j ω‖}, ‖Y N j ω‖ ^ 2 ∂(μ N)) atTop (𝓝 0) := by
    have htend_zero : Tendsto (fun N : ℕ ↦ 2 / √(N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [htend_zero.eventually (gt_mem_nhds hε)] with N hN
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hempty : {ω : Fin N → ι | ε < ‖Y N j ω‖} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω ↦
        not_lt_of_ge ((hY_norm N j (Finset.mem_range.mp hj) ω).trans hN.le) hω
    rw [hempty, setIntegral_empty]
  have hcov (a b : ι) :
      Tendsto (fun N ↦ ∑ j ∈ Finset.range N,
        ∫ ω, Y N j ω a * Y N j ω b ∂(μ N)) atTop
        (𝓝 (multinomialCovMatrix (fun j ↦ (p₀.weights j : ℝ)) a b)) := by
    have hlim :
        Tendsto (fun N ↦ multinomialCovMatrix (fun j ↦ ((pSeq N).weights j : ℝ)) a b)
          atTop (𝓝 (multinomialCovMatrix (fun j ↦ (p₀.weights j : ℝ)) a b)) := by
      simp only [multinomialCovMatrix_apply]
      by_cases hab : a = b
      · subst hab
        simpa using (hp a).sub ((hp a).mul (hp a))
      · simpa [hab] using (tendsto_const_nhds (x := (0 : ℝ))).sub ((hp a).mul (hp b))
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hterm (j : ℕ) (hj : j ∈ Finset.range N) :
        ∫ ω, Y N j ω a * Y N j ω b ∂(μ N) =
          (N : ℝ)⁻¹ * multinomialCovMatrix (fun i ↦ ((pSeq N).weights i : ℝ)) a b := by
      have hj' : j < N := Finset.mem_range.mp hj
      have hpt : (fun ω ↦ Y N j ω a * Y N j ω b) =
          fun ω ↦ (N : ℝ)⁻¹ *
            (singleCentered (pSeq N) (ω ⟨j, hj'⟩) a * singleCentered (pSeq N) (ω ⟨j, hj'⟩) b) := by
        ext ω
        simp only [Y, hj', ↓reduceDIte, PiLp.smul_apply, smul_eq_mul]
        rw [show (√(N : ℝ))⁻¹ * singleCentered (pSeq N) (ω ⟨j, hj'⟩) a *
              ((√(N : ℝ))⁻¹ * singleCentered (pSeq N) (ω ⟨j, hj'⟩) b) =
            ((√(N : ℝ))⁻¹ * (√(N : ℝ))⁻¹) *
              (singleCentered (pSeq N) (ω ⟨j, hj'⟩) a *
                singleCentered (pSeq N) (ω ⟨j, hj'⟩) b) by ring,
          ← mul_inv, Real.mul_self_sqrt hNpos.le]
      rw [hpt, integral_const_mul,
        integral_eval_pi_categoricalMeasure (pSeq N) ⟨j, hj'⟩
          (fun x ↦ singleCentered (pSeq N) x a * singleCentered (pSeq N) x b),
        integral_mul_singleCentered_categorical]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
  have hprod :
      TendstoInDistribution (fun N ω ↦ ∑ j ∈ Finset.range N, Y N j ω) atTop Z μ P' :=
    tendstoInDistribution_sum_multivariateGaussian_of_lindeberg
      (multinomialCovMatrix_posSemidef p₀) hLp hindep hmean hlind hcov hZ
  have hf_meas (N : ℕ) :
      Measurable (fun k : ι → ℕ ↦ √(N : ℝ) • (empFreqVec N k - simplexVec (pSeq N))) :=
    (WithLp.measurable_toLp 2 (ι → ℝ)).comp <|
      (((WithLp.measurable_ofLp 2 (ι → ℝ)).comp (measurable_empFreqVec N)).sub_const
        (simplexVec (pSeq N)).ofLp).const_smul (√(N : ℝ))
  refine ⟨fun N ↦ (hf_meas N).comp_aemeasurable (hn_meas N), hZ.aemeasurable, ?_⟩
  refine hprod.tendsto.congr' ?_
  filter_upwards [hn, eventually_ge_atTop 1] with N hLaw hN
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.coe_mk]
  let count : (Fin N → ι) → (ι → ℕ) :=
    fun ω a ↦ (Finset.univ.filter fun k : Fin N ↦ ω k = a).card
  have hcount_meas : Measurable count := .of_discrete
  have hsum_eq : (fun ω ↦ ∑ j ∈ Finset.range N, Y N j ω) =
      (fun k ↦ √(N : ℝ) • (empFreqVec N k - simplexVec (pSeq N))) ∘ count := by
    funext ω
    exact sum_singleCentered_eq_empFreqVec hN (pSeq N) ω
  rw [hsum_eq, ← Measure.map_map (hf_meas N) hcount_meas]
  have hmap_count : (μ N).map count = TauCeti.Probability.multinomialMeasure N (pSeq N) := by
    simp [μ, count]
  rw [hmap_count, ← hLaw.map_eq,
    AEMeasurable.map_map_of_aemeasurable (hf_meas N).aemeasurable hLaw.aemeasurable]
  rfl

/-- **Fixed-parameter multinomial central limit theorem**: if `n N` follows
`multinomialMeasure N p₀`, then `√N • (empFreqVec N (n N) - simplexVec p₀)` converges in
distribution to `multivariateGaussian 0 (multinomialCovMatrix p₀)`. -/
theorem tendstoInDistribution_multinomial
    {ι Ω' : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {p₀ : Convexity.StdSimplex ℝ≥0 ι} {n : (N : ℕ) → Ω N → (ι → ℕ)}
    (hn : ∀ N, HasLaw (n N) (TauCeti.Probability.multinomialMeasure N p₀) (P N))
    {Z : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z
      (multivariateGaussian 0 (multinomialCovMatrix (fun j ↦ (p₀.weights j : ℝ)))) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) • (empFreqVec N (n N ω) - simplexVec p₀))
      atTop Z P P' :=
  tendstoInDistribution_multinomial_triangular (pSeq := fun _ ↦ p₀)
    (fun _ ↦ tendsto_const_nhds) (fun N ↦ (hn N).aemeasurable) (Eventually.of_forall hn) hZ

/-- **Triangular-array multinomial weak law of large numbers**: if `pSeq N → p₀` coordinatewise
and `n N` eventually follows `multinomialMeasure N (pSeq N)`, then
`‖empFreqVec N (n N) - simplexVec (pSeq N)‖ → 0` in probability. -/
theorem tendsto_measureReal_norm_empFreqVec_sub_ge
    {ι : Type*} [Fintype ι]
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {pSeq : ℕ → Convexity.StdSimplex ℝ≥0 ι} {p₀ : Convexity.StdSimplex ℝ≥0 ι}
    (hp : ∀ j, Tendsto (fun N ↦ ((pSeq N).weights j : ℝ)) atTop (𝓝 ((p₀.weights j : ℝ))))
    {n : (N : ℕ) → Ω N → (ι → ℕ)}
    (hn_meas : ∀ N, AEMeasurable (n N) (P N))
    (hn : ∀ᶠ N in atTop,
      HasLaw (n N) (TauCeti.Probability.multinomialMeasure N (pSeq N)) (P N))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real {ω | ε ≤ ‖empFreqVec N (n N ω) - simplexVec (pSeq N)‖})
      atTop (𝓝 0) := by
  classical
  have hclt := tendstoInDistribution_multinomial_triangular hp hn_meas hn
    (HasLaw.id (μ := multivariateGaussian 0 (multinomialCovMatrix (fun j ↦ (p₀.weights j : ℝ)))))
  have hr : Tendsto (fun N : ℕ ↦ √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hclt' :
      TendstoInDistribution
        (fun (N : ℕ) ω ↦ √(N : ℝ) • ((empFreqVec N (n N ω) - simplexVec (pSeq N)) - 0))
        atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) P
        (multivariateGaussian 0 (multinomialCovMatrix (fun j ↦ (p₀.weights j : ℝ)))) := by
    simpa only [sub_zero] using hclt
  simpa only [sub_zero] using
    tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr hclt' hε

/-- **Triangular-array multinomial WLLN to the limiting simplex point**: if `pSeq N → p₀`
coordinatewise and `n N` eventually follows `multinomialMeasure N (pSeq N)`, then
`‖empFreqVec N (n N) - simplexVec p₀‖ → 0` in probability. -/
theorem tendsto_measureReal_norm_empFreqVec_sub_limit_ge
    {ι : Type*} [Fintype ι]
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {pSeq : ℕ → Convexity.StdSimplex ℝ≥0 ι} {p₀ : Convexity.StdSimplex ℝ≥0 ι}
    (hp : ∀ j, Tendsto (fun N ↦ ((pSeq N).weights j : ℝ)) atTop (𝓝 ((p₀.weights j : ℝ))))
    {n : (N : ℕ) → Ω N → (ι → ℕ)}
    (hn_meas : ∀ N, AEMeasurable (n N) (P N))
    (hn : ∀ᶠ N in atTop,
      HasLaw (n N) (TauCeti.Probability.multinomialMeasure N (pSeq N)) (P N))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real {ω | ε ≤ ‖empFreqVec N (n N ω) - simplexVec p₀‖})
      atTop (𝓝 0) := by
  have hvec : Tendsto (fun N ↦ simplexVec (pSeq N)) atTop (𝓝 (simplexVec p₀)) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.continuous.tendsto _).comp
      (tendsto_pi_nhds.mpr hp)
  have hnorm : Tendsto (fun N ↦ ‖simplexVec (pSeq N) - simplexVec p₀‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hvec
  have hbase := tendsto_measureReal_norm_empFreqVec_sub_ge hp hn_meas hn (half_pos hε)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbase
  filter_upwards [hnorm.eventually (gt_mem_nhds (half_pos hε))] with N hN
  refine measureReal_mono fun ω hω ↦ ?_
  change ε ≤ ‖empFreqVec N (n N ω) - simplexVec p₀‖ at hω
  change ε / 2 ≤ ‖empFreqVec N (n N ω) - simplexVec (pSeq N)‖
  have htri :
      ‖empFreqVec N (n N ω) - simplexVec p₀‖ ≤
        ‖empFreqVec N (n N ω) - simplexVec (pSeq N)‖ +
          ‖simplexVec (pSeq N) - simplexVec p₀‖ := by
    simpa only [sub_add_sub_cancel] using
      norm_add_le (empFreqVec N (n N ω) - simplexVec (pSeq N))
        (simplexVec (pSeq N) - simplexVec p₀)
  linarith

/-- **Fixed-parameter multinomial weak law of large numbers**: if `n N` follows
`multinomialMeasure N p₀`, then `‖empFreqVec N (n N) - simplexVec p₀‖ → 0` in probability. -/
theorem tendsto_measureReal_norm_empFreqVec_sub_const_ge
    {ι : Type*} [Fintype ι]
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {p₀ : Convexity.StdSimplex ℝ≥0 ι} {n : (N : ℕ) → Ω N → (ι → ℕ)}
    (hn : ∀ N, HasLaw (n N) (TauCeti.Probability.multinomialMeasure N p₀) (P N))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real {ω | ε ≤ ‖empFreqVec N (n N ω) - simplexVec p₀‖})
      atTop (𝓝 0) :=
  tendsto_measureReal_norm_empFreqVec_sub_ge (pSeq := fun _ ↦ p₀)
    (fun _ ↦ tendsto_const_nhds) (fun N ↦ (hn N).aemeasurable) (Eventually.of_forall hn) hε

/-! ### 3. Standard Normal CDF, Quantiles, and Exact Two-Sided Tail Probabilities -/

/-- Standard normal cumulative distribution function $\Phi(x) = \mathbb{P}(Z \le x)$ for
$Z \sim \mathcal{N}(0, 1)$. -/
noncomputable def stdNormCdf (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

/-- Defining identity for `stdNormCdf`. -/
lemma stdNormCdf_def (x : ℝ) :
    stdNormCdf x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by rfl

/-- Standard normal quantile function $z_u = \Phi^{-1}(u)$. -/
noncomputable def stdNormQuantile (u : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianReal 0 1).quantile u

/-- Defining identity for `stdNormQuantile`. -/
lemma stdNormQuantile_def (u : ℝ) :
    stdNormQuantile u = (ProbabilityTheory.gaussianReal 0 1).quantile u := by rfl

/-- Symmetry of the standard normal CDF: $\Phi(-x) = 1 - \Phi(x)$. -/
lemma stdNormCdf_neg (x : ℝ) : stdNormCdf (-x) = 1 - stdNormCdf x :=
  TauCeti.Probability.cdf_gaussianReal_zero_one_neg x

/-- Value of the standard normal CDF at the origin: $\Phi(0) = 1/2$. -/
@[simp]
lemma stdNormCdf_zero : stdNormCdf 0 = 1 / 2 :=
  TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

/-- The standard normal CDF is strictly positive everywhere. -/
lemma stdNormCdf_pos (x : ℝ) : 0 < stdNormCdf x :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x

/-- The standard normal CDF is strictly less than $1$ everywhere. -/
lemma stdNormCdf_lt_one (x : ℝ) : stdNormCdf x < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x

/-- The standard normal CDF is strictly increasing on $\mathbb{R}$. -/
lemma strictMono_stdNormCdf : StrictMono stdNormCdf :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- Inversion identity $\Phi(z_u) = u$ for $u \in (0, 1)$. -/
lemma stdNormCdf_stdNormQuantile {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    stdNormCdf (stdNormQuantile u) = u := by
  rw [stdNormCdf_def, stdNormQuantile_def,
    TauCeti.Probability.cdf_gaussianReal_zero_one,
    TauCeti.Probability.quantile_gaussianReal_zero_one hu]
  have hsqrt : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [mul_div_cancel_left₀ _ hsqrt,
    Real.erf_erfInv ⟨by linarith [hu.1], by linarith [hu.2]⟩]
  ring

/-- Upper-half standard normal quantiles are strictly positive: $z_u > 0$ for $1/2 < u < 1$. -/
lemma stdNormQuantile_pos {u : ℝ} (hu₁ : 1 / 2 < u) (hu₂ : u < 1) :
    0 < stdNormQuantile u := by
  have hu : u ∈ Set.Ioo 0 1 := ⟨by linarith, hu₂⟩
  refine strictMono_stdNormCdf.lt_iff_lt.mp ?_
  rw [stdNormCdf_zero, stdNormCdf_stdNormQuantile hu]
  exact hu₁

/-- Exact central interval probability for $\mathcal{N}(\mu, 1)$: for $c \ge 0$,
$\mathbb{P}(|X| \le c) = \Phi(c - \mu) + \Phi(c + \mu) - 1$. -/
theorem measureReal_abs_le_gaussianReal_one (μ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (ProbabilityTheory.gaussianReal μ 1).real {x : ℝ | |x| ≤ c} =
      stdNormCdf (c - μ) + stdNormCdf (c + μ) - 1 := by
  have hset : {x : ℝ | |x| ≤ c} = Set.Icc (-c) c := by
    ext x; simp [abs_le]
  rw [hset, TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one μ one_ne_zero
    (by linarith : -c ≤ c) Set.Ioo_subset_Icc_self Subset.rfl]
  simp only [NNReal.coe_one, Real.sqrt_one, div_one, ← stdNormCdf_def]
  have hneg : -c - μ = -(c + μ) := by ring
  rw [hneg, stdNormCdf_neg]
  ring

/-- Exact two-sided tail probability for $\mathcal{N}(\mu, 1)$: for $c \ge 0$,
$\mathbb{P}(|X| > c) = 2 - \Phi(c - \mu) - \Phi(c + \mu)$. -/
theorem measureReal_abs_gt_gaussianReal_one (μ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (ProbabilityTheory.gaussianReal μ 1).real {x : ℝ | c < |x|} =
      2 - stdNormCdf (c - μ) - stdNormCdf (c + μ) := by
  have hcompl : {x : ℝ | c < |x|} = ({x : ℝ | |x| ≤ c})ᶜ := by
    ext x; simp [not_le]
  have hmeas : MeasurableSet {x : ℝ | |x| ≤ c} :=
    measurableSet_le continuous_abs.measurable measurable_const
  rw [hcompl, probReal_compl_eq_one_sub hmeas, measureReal_abs_le_gaussianReal_one μ hc]
  ring

/-- Exact two-sided rejection probability of a standard normal variable at the critical value
$z_{1 - \alpha/2}$ equals $\alpha$ for $\alpha \in (0, 1)$. -/
theorem measureReal_abs_gt_gaussianReal_zero_one_quantile {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (ProbabilityTheory.gaussianReal 0 1).real
        {x : ℝ | stdNormQuantile (1 - α / 2) < |x|} = α := by
  have hq_pos : 0 < stdNormQuantile (1 - α / 2) :=
    stdNormQuantile_pos (by linarith [hα.2]) (by linarith [hα.1])
  rw [measureReal_abs_gt_gaussianReal_one 0 hq_pos.le, sub_zero, add_zero,
    stdNormCdf_stdNormQuantile ⟨by linarith [hα.2], by linarith [hα.1]⟩]
  ring

/-- Exact two-sided coverage probability of a standard normal variable at the critical value
$z_{1 - \alpha/2}$ equals $1 - \alpha$ for $\alpha \in (0, 1)$. -/
theorem measureReal_abs_le_gaussianReal_zero_one_quantile {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (ProbabilityTheory.gaussianReal 0 1).real
        {x : ℝ | |x| ≤ stdNormQuantile (1 - α / 2)} = 1 - α := by
  have hq_pos : 0 < stdNormQuantile (1 - α / 2) :=
    stdNormQuantile_pos (by linarith [hα.2]) (by linarith [hα.1])
  rw [measureReal_abs_le_gaussianReal_one 0 hq_pos.le, sub_zero, add_zero,
    stdNormCdf_stdNormQuantile ⟨by linarith [hα.2], by linarith [hα.1]⟩]
  ring

/-! ### 4. Distributional Convergence of Two-Sided Rejection and Coverage Probabilities -/

/-- Limiting two-sided coverage probability: if $X_i \xrightarrow{d} Z \sim \mathcal{N}(\mu, 1)$,
then $\mathbb{P}_i(|X_i| \le c) \to \Phi(c - \mu) + \Phi(c + \mu) - 1$ for every $c \ge 0$. -/
theorem tendsto_measureReal_abs_le_of_tendstoInDistribution_gaussianReal
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι} {μ c : ℝ} (hc : 0 ≤ c)
    (hXZ : TendstoInDistribution X l Z P P')
    (hZ : HasLaw Z (ProbabilityTheory.gaussianReal μ 1) P') :
    Tendsto (fun i ↦ (P i).real {ω | |X i ω| ≤ c}) l
      (𝓝 (stdNormCdf (c - μ) + stdNormCdf (c + μ) - 1)) := by
  have habs := hXZ.continuous_comp continuous_abs
  have hmapZ : P'.map (fun ω' ↦ |Z ω'|) = (ProbabilityTheory.gaussianReal μ 1).map abs := by
    change P'.map (abs ∘ Z) = _
    rw [← AEMeasurable.map_map_of_aemeasurable continuous_abs.measurable.aemeasurable
      hZ.aemeasurable, hZ.map_eq]
  have hnoAtom : NullSingletonClass (P'.map (abs ∘ Z)) := by
    have hgauss_na : NullSingletonClass (ProbabilityTheory.gaussianReal μ 1) :=
      nullSingletonClass_gaussianReal one_ne_zero
    refine ⟨fun y ↦ ?_⟩
    rw [show P'.map (abs ∘ Z) = (ProbabilityTheory.gaussianReal μ 1).map abs from hmapZ,
      Measure.map_apply continuous_abs.measurable (measurableSet_singleton y)]
    have hsub : abs ⁻¹' {y} ⊆ ({y} : Set ℝ) ∪ {-y} := fun x hx ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
      rcases abs_eq_abs.mp (hx.trans (abs_of_nonneg (hx ▸ abs_nonneg x)).symm) with h | h
      · exact Or.inl h
      · exact Or.inr h
    refine le_antisymm ?_ zero_le
    calc
      ProbabilityTheory.gaussianReal μ 1 (abs ⁻¹' {y})
          ≤ ProbabilityTheory.gaussianReal μ 1 ({y} ∪ {-y}) := measure_mono hsub
      _ ≤ ProbabilityTheory.gaussianReal μ 1 {y} + ProbabilityTheory.gaussianReal μ 1 {-y} :=
          measure_union_le _ _
      _ = 0 := by simp
  have htend := habs.tendsto_cdf c
  have hlhs (i : ι) :
      cdf ((P i).map (abs ∘ X i)) c = (P i).real {ω | |X i ω| ≤ c} :=
    Measure.cdf_map (P i) (abs ∘ X i) (habs.forall_aemeasurable i) c
  have hrhs :
      cdf (P'.map (abs ∘ Z)) c = stdNormCdf (c - μ) + stdNormCdf (c + μ) - 1 := by
    rw [show P'.map (abs ∘ Z) = (ProbabilityTheory.gaussianReal μ 1).map abs from hmapZ,
      Measure.cdf_map (ProbabilityTheory.gaussianReal μ 1) abs
        continuous_abs.measurable.aemeasurable c]
    exact measureReal_abs_le_gaussianReal_one μ hc
  simpa only [hlhs, hrhs] using htend

/-- Limiting two-sided rejection probability: if $X_i \xrightarrow{d} Z \sim \mathcal{N}(\mu, 1)$,
then $\mathbb{P}_i(|X_i| > c) \to 2 - \Phi(c - \mu) - \Phi(c + \mu)$ for every $c \ge 0$. -/
theorem tendsto_measureReal_abs_gt_of_tendstoInDistribution_gaussianReal
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι} {μ c : ℝ} (hc : 0 ≤ c)
    (hXZ : TendstoInDistribution X l Z P P')
    (hZ : HasLaw Z (ProbabilityTheory.gaussianReal μ 1) P') :
    Tendsto (fun i ↦ (P i).real {ω | c < |X i ω|}) l
      (𝓝 (2 - stdNormCdf (c - μ) - stdNormCdf (c + μ))) := by
  have hle := tendsto_measureReal_abs_le_of_tendstoInDistribution_gaussianReal hc hXZ hZ
  have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hle
  have hpt (i : ι) :
      1 - (P i).real {ω | |X i ω| ≤ c} = (P i).real {ω | c < |X i ω|} := by
    have hae : AEMeasurable (fun ω ↦ |X i ω|) (P i) :=
      continuous_abs.measurable.comp_aemeasurable (hXZ.forall_aemeasurable i)
    have h1 := Measure.measureReal_Ioi_eq_one_sub_cdf ((P i).map (fun ω ↦ |X i ω|)) c
    rw [Measure.cdf_map (P i) (fun ω ↦ |X i ω|) hae c,
      map_measureReal_apply_of_aemeasurable hae measurableSet_Ioi] at h1
    exact h1.symm
  have hval : 1 - (stdNormCdf (c - μ) + stdNormCdf (c + μ) - 1) =
      2 - stdNormCdf (c - μ) - stdNormCdf (c + μ) := by ring
  simpa only [hpt, hval] using hsub

/-! ### 5. Bounds on Two-Sided Gaussian Power and Asymmetric Tail Counterexample -/

/-- For every positive threshold $c > 0$ and finite mean $\mu \in \mathbb{R}$, the two-sided
unit-variance Gaussian tail probability is strictly less than $1$. -/
theorem twoSidedNormalPower_lt_one_of_pos {c : ℝ} (hc : 0 < c) (μ : ℝ) :
    2 - stdNormCdf (c - μ) - stdNormCdf (c + μ) < 1 := by
  have hlt : stdNormCdf (-(c + μ)) < stdNormCdf (c - μ) :=
    strictMono_stdNormCdf (by linarith)
  rw [stdNormCdf_neg] at hlt
  linarith

/-- For every significance level $\alpha \in (0, 1)$ and finite non-centrality $\mu \in \mathbb{R}$,
the two-sided Gaussian power $2 - \Phi(z_{1-\alpha/2} - \mu) - \Phi(z_{1-\alpha/2} + \mu)$ is
strictly less than $1$. -/
theorem twoSidedNormalPower_lt_one {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (μ : ℝ) :
    2 - stdNormCdf (stdNormQuantile (1 - α / 2) - μ) -
      stdNormCdf (stdNormQuantile (1 - α / 2) + μ) < 1 :=
  twoSidedNormalPower_lt_one_of_pos
    (stdNormQuantile_pos (by linarith) (by linarith)) μ

/-- For every $c > 0$, the two-sided Gaussian power function
$\mu \mapsto 2 - \Phi(c - \mu) - \Phi(c + \mu)$ is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_twoSidedNormalPower {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (fun μ : ℝ ↦ 2 - stdNormCdf (c - μ) - stdNormCdf (c + μ)) (Set.Ici 0) := by
  let g : ℝ → ℝ := fun μ ↦ 2 - stdNormCdf (c - μ) - stdNormCdf (c + μ)
  have hderiv (μ : ℝ) :
      HasDerivAt g (gaussianPDFReal 0 1 (c - μ) - gaussianPDFReal 0 1 (c + μ)) μ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ stdNormCdf (c - t)) (-(gaussianPDFReal 0 1 (c - μ))) μ := by
      have h := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (c - μ)).comp μ
        ((hasDerivAt_id μ).const_sub c)
      simpa only [Function.comp_def, stdNormCdf_def, mul_neg, mul_one] using h
    have h2 : HasDerivAt (fun t : ℝ ↦ stdNormCdf (c + t)) (gaussianPDFReal 0 1 (c + μ)) μ := by
      have h := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (c + μ)).comp μ
        ((hasDerivAt_id μ).const_add c)
      simpa only [Function.comp_def, stdNormCdf_def, mul_one] using h
    convert ((hasDerivAt_const μ (2 : ℝ)).sub h1).sub h2 using 1
    ring
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun μ _ ↦ (hderiv μ).continuousAt.continuousWithinAt) ?_
  intro μ hμ
  rw [interior_Ici, Set.mem_Ioi] at hμ
  rw [(hderiv μ).deriv, sub_pos,
    TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one]
  refine mul_lt_mul_of_pos_left (Real.exp_strictMono ?_) ?_
  · have hsq : (c - μ) ^ 2 < (c + μ) ^ 2 := by nlinarith
    linarith
  · exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

/-- For every significance level $\alpha \in (0, 1)$ and every finite $\mu \in \mathbb{R}$,
the two-sided Gaussian power is at least $\alpha$ (and hence strictly positive). -/
theorem twoSidedNormalPower_ge {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (μ : ℝ) :
    α ≤ 2 - stdNormCdf (stdNormQuantile (1 - α / 2) - μ) -
      stdNormCdf (stdNormQuantile (1 - α / 2) + μ) := by
  set c := stdNormQuantile (1 - α / 2)
  have hc : 0 < c := stdNormQuantile_pos (by linarith) (by linarith)
  have hval0 : 2 - stdNormCdf (c - 0) - stdNormCdf (c + 0) = α := by
    rw [sub_zero, add_zero, stdNormCdf_stdNormQuantile ⟨by linarith, by linarith⟩]
    ring
  have heven : 2 - stdNormCdf (c - μ) - stdNormCdf (c + μ) =
      2 - stdNormCdf (c - |μ|) - stdNormCdf (c + |μ|) := by
    rcases le_total 0 μ with hμ | hμ
    · rw [abs_of_nonneg hμ]
    · rw [abs_of_nonpos hμ]
      have h1 : c - -μ = c + μ := by ring
      have h2 : c + -μ = c - μ := by ring
      rw [h1, h2]
      ring
  rw [heven, ← hval0]
  exact (strictMonoOn_twoSidedNormalPower hc).monotoneOn
    (Set.mem_Ici.mpr le_rfl) (abs_nonneg μ) (abs_nonneg μ)

/-- For every significance level $\alpha \in (0, 1)$ and $\mu \ne 0$, the two-sided Gaussian power
is strictly greater than $\alpha$. -/
theorem twoSidedNormalPower_gt_of_ne_zero {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {μ : ℝ} (hμ : μ ≠ 0) :
    α < 2 - stdNormCdf (stdNormQuantile (1 - α / 2) - μ) -
      stdNormCdf (stdNormQuantile (1 - α / 2) + μ) := by
  set c := stdNormQuantile (1 - α / 2)
  have hc : 0 < c := stdNormQuantile_pos (by linarith) (by linarith)
  have hval0 : 2 - stdNormCdf (c - 0) - stdNormCdf (c + 0) = α := by
    rw [sub_zero, add_zero, stdNormCdf_stdNormQuantile ⟨by linarith, by linarith⟩]
    ring
  have heven : 2 - stdNormCdf (c - μ) - stdNormCdf (c + μ) =
      2 - stdNormCdf (c - |μ|) - stdNormCdf (c + |μ|) := by
    rcases le_total 0 μ with hμ' | hμ'
    · rw [abs_of_nonneg hμ']
    · rw [abs_of_nonpos hμ']
      have h1 : c - -μ = c + μ := by ring
      have h2 : c + -μ = c - μ := by ring
      rw [h1, h2]
      ring
  rw [heven, ← hval0]
  exact strictMonoOn_twoSidedNormalPower hc (Set.mem_Ici.mpr le_rfl) (abs_nonneg μ)
    (abs_pos.mpr hμ)

/-- For every significance level $\alpha \in (0, 1)$ and every finite $\mu \in \mathbb{R}$,
the two-sided Gaussian power is strictly positive. -/
theorem twoSidedNormalPower_pos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (μ : ℝ) :
    0 < 2 - stdNormCdf (stdNormQuantile (1 - α / 2) - μ) -
      stdNormCdf (stdNormQuantile (1 - α / 2) + μ) :=
  hα₀.trans_le (twoSidedNormalPower_ge hα₀ hα₁ μ)

/-- Exact upper-tail probability for $\mathcal{N}(\mu, 1)$:
$\mathbb{P}(X > c) = 1 - \Phi(c - \mu)$. -/
theorem measureReal_gt_gaussianReal_one (μ c : ℝ) :
    (ProbabilityTheory.gaussianReal μ 1).real {x : ℝ | c < x} =
      1 - stdNormCdf (c - μ) := by
  change (ProbabilityTheory.gaussianReal μ 1).real (Set.Ioi c) = _
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf μ one_ne_zero c]
  simp only [NNReal.coe_one, Real.sqrt_one, div_one, ← stdNormCdf_def]
  have hneg : μ - c = -(c - μ) := by ring
  rw [hneg, stdNormCdf_neg]

/-- For every non-zero mean $\mu \ne 0$ and threshold $c \ge 0$, the two-sided tail probability
of $\mathcal{N}(\mu, 1)$ differs from twice the upper-tail probability. -/
theorem measureReal_abs_gt_ne_two_mul_gt_gaussianReal_one {μ c : ℝ} (hc : 0 ≤ c) (hμ : μ ≠ 0) :
    (ProbabilityTheory.gaussianReal μ 1).real {x : ℝ | c < |x|} ≠
      2 * (ProbabilityTheory.gaussianReal μ 1).real {x : ℝ | c < x} := by
  rw [measureReal_abs_gt_gaussianReal_one μ hc, measureReal_gt_gaussianReal_one μ c]
  intro heq
  have hcdf : stdNormCdf (c - μ) = stdNormCdf (c + μ) := by linarith
  have harg : c - μ = c + μ := strictMono_stdNormCdf.injective hcdf
  exact hμ (by linarith)

/-- Whenever $\mu > c$, the asymmetric expression $2(1 - \Phi(c - \mu))$ strictly exceeds $1$
and therefore cannot be a probability. -/
theorem one_lt_two_mul_one_sub_stdNormCdf {c μ : ℝ} (hμ : c < μ) :
    1 < 2 * (1 - stdNormCdf (c - μ)) := by
  have hlt : stdNormCdf (c - μ) < 1 / 2 := by
    rw [← stdNormCdf_zero]
    exact strictMono_stdNormCdf (by linarith)
  linarith

/-- As $\mu \to +\infty$, the asymmetric expression $2(1 - \Phi(c - \mu))$ tends to $2$. -/
theorem tendsto_two_mul_one_sub_stdNormCdf_atTop (c : ℝ) :
    Tendsto (fun μ : ℝ ↦ 2 * (1 - stdNormCdf (c - μ))) atTop (𝓝 2) := by
  have hsub : Tendsto (fun μ : ℝ ↦ c - μ) atTop atBot := by
    simpa only [sub_eq_add_neg] using
      tendsto_atBot_add_const_left atTop c tendsto_neg_atTop_atBot
  have hcdf : Tendsto (fun μ : ℝ ↦ stdNormCdf (c - μ)) atTop (𝓝 0) :=
    (tendsto_cdf_atBot (ProbabilityTheory.gaussianReal 0 1)).comp hsub
  simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hcdf).const_mul 2

/-- As $\mu \to -\infty$, the asymmetric expression $2(1 - \Phi(c - \mu))$ tends to $0$. -/
theorem tendsto_two_mul_one_sub_stdNormCdf_atBot (c : ℝ) :
    Tendsto (fun μ : ℝ ↦ 2 * (1 - stdNormCdf (c - μ))) atBot (𝓝 0) := by
  have hsub : Tendsto (fun μ : ℝ ↦ c - μ) atBot atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_left atBot c tendsto_neg_atBot_atTop
  have hcdf : Tendsto (fun μ : ℝ ↦ stdNormCdf (c - μ)) atBot (𝓝 1) :=
    (tendsto_cdf_atTop (ProbabilityTheory.gaussianReal 0 1)).comp hsub
  simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hcdf).const_mul 2

/-- As $\mu \to +\infty$, the exact two-sided Gaussian power
$2 - \Phi(c - \mu) - \Phi(c + \mu)$ tends to $1$. -/
theorem tendsto_twoSidedNormalPower_atTop (c : ℝ) :
    Tendsto (fun μ : ℝ ↦ 2 - stdNormCdf (c - μ) - stdNormCdf (c + μ)) atTop (𝓝 1) := by
  have hsub : Tendsto (fun μ : ℝ ↦ c - μ) atTop atBot := by
    simpa only [sub_eq_add_neg] using
      tendsto_atBot_add_const_left atTop c tendsto_neg_atTop_atBot
  have hadd : Tendsto (fun μ : ℝ ↦ c + μ) atTop atTop :=
    tendsto_atTop_add_const_left atTop c tendsto_id
  have h1 : Tendsto (fun μ : ℝ ↦ stdNormCdf (c - μ)) atTop (𝓝 0) :=
    (tendsto_cdf_atBot (ProbabilityTheory.gaussianReal 0 1)).comp hsub
  have h2 : Tendsto (fun μ : ℝ ↦ stdNormCdf (c + μ)) atTop (𝓝 1) :=
    (tendsto_cdf_atTop (ProbabilityTheory.gaussianReal 0 1)).comp hadd
  convert ((tendsto_const_nhds (x := (2 : ℝ)).sub h1).sub h2) using 2
  norm_num

/-- As $\mu \to -\infty$, the exact two-sided Gaussian power
$2 - \Phi(c - \mu) - \Phi(c + \mu)$ tends to $1$. -/
theorem tendsto_twoSidedNormalPower_atBot (c : ℝ) :
    Tendsto (fun μ : ℝ ↦ 2 - stdNormCdf (c - μ) - stdNormCdf (c + μ)) atBot (𝓝 1) := by
  have hsub : Tendsto (fun μ : ℝ ↦ c - μ) atBot atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_left atBot c tendsto_neg_atBot_atTop
  have hadd : Tendsto (fun μ : ℝ ↦ c + μ) atBot atBot :=
    tendsto_atBot_add_const_left atBot c tendsto_id
  have h1 : Tendsto (fun μ : ℝ ↦ stdNormCdf (c - μ)) atBot (𝓝 1) :=
    (tendsto_cdf_atTop (ProbabilityTheory.gaussianReal 0 1)).comp hsub
  have h2 : Tendsto (fun μ : ℝ ↦ stdNormCdf (c + μ)) atBot (𝓝 0) :=
    (tendsto_cdf_atBot (ProbabilityTheory.gaussianReal 0 1)).comp hadd
  convert ((tendsto_const_nhds (x := (2 : ℝ)).sub h1).sub h2) using 2
  norm_num

/-- Concrete counterexample at $c = 1$ and $\mu = 2$ showing that for a non-centered unit-variance
Gaussian law $\mathcal{N}(\mu, 1)$, $\mathbb{P}(|X| > 1) \ne 2\,\mathbb{P}(X > 1)$, the
asymmetric formula $2(1 - \Phi(1 - 2))$ strictly exceeds $1$, and $2(1 - \Phi(1 - \mu))$ tends to
$2$ as $\mu \to +\infty$ and to $0$ as $\mu \to -\infty$. -/
theorem counterexample_asymmetric_two_mul_tail :
    (ProbabilityTheory.gaussianReal 2 1).real {x : ℝ | 1 < |x|} ≠
        2 * (ProbabilityTheory.gaussianReal 2 1).real {x : ℝ | 1 < x} ∧
      1 < 2 * (1 - stdNormCdf (1 - 2)) ∧
      Tendsto (fun μ : ℝ ↦ 2 * (1 - stdNormCdf (1 - μ))) atTop (𝓝 2) ∧
      Tendsto (fun μ : ℝ ↦ 2 * (1 - stdNormCdf (1 - μ))) atBot (𝓝 0) :=
  ⟨measureReal_abs_gt_ne_two_mul_gt_gaussianReal_one zero_le_one two_ne_zero,
    one_lt_two_mul_one_sub_stdNormCdf one_lt_two,
    tendsto_two_mul_one_sub_stdNormCdf_atTop 1,
    tendsto_two_mul_one_sub_stdNormCdf_atBot 1⟩

end

end Papers.arxiv_2204_11560
