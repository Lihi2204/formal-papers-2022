module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yubo Zhuang, Xiaohui Chen, Yun Yang,
   "Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data",
   arXiv:2209.15097 (v1), https://arxiv.org/abs/2209.15097. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15097.CovarianceSeparation
public import Papers.arxiv_2209_15097.DualCertificate

import Mathlib.Probability.HasLaw
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Cluster Noise Operator-Norm Concentration, Sample-Mean Bounds, and Triple Cancellation

Uniform operator-norm and sample-mean norm bounds on latent standard Gaussian cluster noise,
together with the exact `Σ_l⁻¹` triple cancellation identities for `blockTargetVec`, in
*Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data* (Yubo Zhuang,
Xiaohui Chen, Yun Yang, `arXiv:2209.15097v1`), formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Cluster noise operator-norm and sample-mean norm events**: `clusterNoiseGoodEvent`,
   `measureReal_clusterNoiseGoodEvent_compl_le`, `measureReal_clusterNoiseGoodEvent_ge`,
   `sum_smul_eq_clusterNoiseMatrix_toEuclideanLin`, `norm_sum_smul_stdGaussian_le`,
   `norm_sq_sum_smul_stdGaussian_le`, `norm_sq_sum_smul_stdGaussian_le_of_le`,
   `meanNormGoodEvent`, `measureReal_meanNormGoodEvent_compl_le`,
   `measureReal_meanNormGoodEvent_ge`, `norm_sq_clusterSampleMean_le`, and
   `norm_sq_clusterSampleMean_le_of_le`.
2. **Exact `Σ_l⁻¹` triple cancellation**: `sum_v_mul_blockTargetVec_gmmSample_eq` (`l' ≠ l`) and
   `sum_v_mul_blockTargetVec_diag_gmmSample_eq` (`l' = l`).

## Source correspondence

- `MAIN.tex`, Appendix A.5.3 (`\label{thm:main_thm}`, lines
  1244–1309).

## Formalization notes

None in this module (see `Papers/arxiv-2209.15097/README.md`, `## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory Real TauCeti TauCeti.Probability WithLp
open scoped BigOperators MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2209_15097

/-! ### 1. Cluster Noise Operator-Norm and Sample-Mean Norm Events -/

section ClusterNoiseAndMeanNorm

open scoped Matrix.Norms.L2Operator

/-- Uniform Euclidean operator-norm concentration event for the standard Gaussian cluster noise
matrices `clusterNoiseMatrix (clusterFiber z l) 1 Z (fun _ ↦ 1) ω` across all `l : Fin K`. -/
def clusterNoiseGoodEvent {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (delta : ℝ) : Set Ω :=
  {ω | ∀ l : Fin K,
    ‖clusterNoiseMatrix (clusterFiber z l) (1 : Matrix (Fin p) (Fin p) ℝ) Z (fun _ ↦ 1) ω‖ ≤
      √((clusterFiber z l).card : ℝ) + √(p : ℝ) + √(2 * (1 + delta) * Real.log n)}

/-- Definitional unfolding of `clusterNoiseGoodEvent`. -/
lemma clusterNoiseGoodEvent_def {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (delta : ℝ) :
    clusterNoiseGoodEvent z Z delta = {ω | ∀ l : Fin K,
      ‖clusterNoiseMatrix (clusterFiber z l) (1 : Matrix (Fin p) (Fin p) ℝ) Z (fun _ ↦ 1) ω‖ ≤
        √((clusterFiber z l).card : ℝ) + √(p : ℝ) + √(2 * (1 + delta) * Real.log n)} := by rfl

/-- Membership characterization for `clusterNoiseGoodEvent`. -/
@[grind =] lemma mem_clusterNoiseGoodEvent_iff {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (delta : ℝ) (ω : Ω) :
    ω ∈ clusterNoiseGoodEvent z Z delta ↔ ∀ l : Fin K,
      ‖clusterNoiseMatrix (clusterFiber z l) (1 : Matrix (Fin p) (Fin p) ℝ) Z (fun _ ↦ 1) ω‖ ≤
        √((clusterFiber z l).card : ℝ) + √(p : ℝ) + √(2 * (1 + delta) * Real.log n) := Iff.rfl

/-- Complement failure probability bound for `clusterNoiseGoodEvent`: for `1 ≤ n` and
`0 ≤ 1 + delta`, `P.real (clusterNoiseGoodEvent z Z delta)ᶜ ≤ K * exp (-(1 + delta) * log n)`. -/
theorem measureReal_clusterNoiseGoodEvent_compl_le {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K) {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    (hn : 1 ≤ n) {delta : ℝ} (hdelta : 0 ≤ 1 + delta) :
    P.real (clusterNoiseGoodEvent z Z delta)ᶜ ≤
      (K : ℝ) * Real.exp (-(1 + delta) * Real.log n) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  set u : ℝ := √(2 * (1 + delta) * Real.log n)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : -u ^ 2 / 2 = -(1 + delta) * Real.log n := by rw [Real.sq_sqrt (by positivity)]; ring
  let bad : Fin K → Set Ω := fun l ↦
    {ω | √((clusterFiber z l).card : ℝ) + √(p : ℝ) + u <
      ‖clusterNoiseMatrix (clusterFiber z l) (1 : Matrix (Fin p) (Fin p) ℝ) Z (fun _ ↦ 1) ω‖}
  have hbad_le : ∀ l : Fin K, P.real (bad l) ≤ Real.exp (-(1 + delta) * Real.log n) := fun l ↦ by
    set s := clusterFiber z l
    have htail := measureReal_opNorm_clusterNoise_gt_le hindep hZ
      (Matrix.PosSemidef.one : (1 : Matrix (Fin p) (Fin p) ℝ).PosSemidef)
      (1 : Matrix (Fin p) (Fin p) ℝ) s (fun _ ↦ 1) hu_nn
    simp only [CFC.sqrt_one, Matrix.transpose_one, Matrix.trace_one, Fintype.card_fin,
      Matrix.toLpLin_one, LinearMap.id_apply, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      hu_sq] at htail
    have hw_le : ‖fun i : Fin n ↦ if i ∈ s then (1 : ℝ) else 0‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      rw [Real.norm_eq_abs]; split_ifs <;> norm_num
    have h1_le : ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    have hthresh : ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ * √(s.card : ℝ) +
        √(p : ℝ) * ‖fun i : Fin n ↦ if i ∈ s then (1 : ℝ) else 0‖ +
        u * ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ *
          ‖fun i : Fin n ↦ if i ∈ s then (1 : ℝ) else 0‖ ≤
        √(s.card : ℝ) + √(p : ℝ) + u := by
      have hmul1 : ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ *
          ‖fun i : Fin n ↦ if i ∈ s then (1 : ℝ) else 0‖ ≤ 1 :=
        (mul_le_mul h1_le hw_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      nlinarith [Real.sqrt_nonneg (s.card : ℝ), Real.sqrt_nonneg (p : ℝ)]
    exact (measureReal_mono fun _ hω ↦ hthresh.trans_lt hω).trans htail
  have hcompl_sub : (clusterNoiseGoodEvent z Z delta)ᶜ ⊆ ⋃ l ∈ Finset.univ, bad l := by
    intro ω hω
    simp only [Set.mem_compl_iff, mem_clusterNoiseGoodEvent_iff, not_forall, not_le,
      Set.mem_iUnion, Finset.mem_univ, exists_true_left, bad, u] at hω ⊢
    exact hω
  calc P.real (clusterNoiseGoodEvent z Z delta)ᶜ
      ≤ P.real (⋃ l ∈ (Finset.univ : Finset (Fin K)), bad l) :=
        measureReal_mono hcompl_sub (measure_ne_top P _)
    _ ≤ ∑ l : Fin K, P.real (bad l) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _l : Fin K, Real.exp (-(1 + delta) * Real.log n) :=
        Finset.sum_le_sum fun l _ ↦ hbad_le l
    _ = (K : ℝ) * Real.exp (-(1 + delta) * Real.log n) := by simp [Finset.sum_const, nsmul_eq_mul]

/-- **High-probability operator-norm bound on standard Gaussian cluster noise**: for `1 ≤ n` and
`0 ≤ 1 + delta`,
`1 - K * exp (-(1 + delta) * log n) ≤ P.real (clusterNoiseGoodEvent z Z delta)`. -/
theorem measureReal_clusterNoiseGoodEvent_ge {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K) {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    (hn : 1 ≤ n) {delta : ℝ} (hdelta : 0 ≤ 1 + delta) :
    1 - (K : ℝ) * Real.exp (-(1 + delta) * Real.log n) ≤
      P.real (clusterNoiseGoodEvent z Z delta) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have huniv : (1 : ℝ) ≤ P.real (clusterNoiseGoodEvent z Z delta) +
      P.real (clusterNoiseGoodEvent z Z delta)ᶜ :=
    probReal_univ (μ := P) ▸ (measureReal_mono (Set.union_compl_self _).ge).trans
      (measureReal_union_le _ _)
  linarith [measureReal_clusterNoiseGoodEvent_compl_le z hindep hZ hn hdelta]

/-- Exact representation of any weighted cluster sum `∑ j ∈ s, v j • Z j ω` as a matrix-vector
product of `clusterNoiseMatrix s 1 Z (fun _ ↦ 1) ω` with `WithLp.toLp 2 v`. -/
theorem sum_smul_eq_clusterNoiseMatrix_toEuclideanLin {Ω : Type*} {p n : ℕ}
    (s : Finset (Fin n)) (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (v : Fin n → ℝ) (ω : Ω) :
    ∑ j ∈ s, v j • Z j ω =
      (clusterNoiseMatrix s (1 : Matrix (Fin p) (Fin p) ℝ) Z (fun _ ↦ 1) ω).toEuclideanLin
        (WithLp.toLp 2 v) := by
  ext a
  have hsum : (∑ j ∈ s, v j • Z j ω).ofLp a = ∑ j ∈ s, v j * (Z j ω).ofLp a := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert x t hx _ => simp [Finset.sum_insert hx]
  rw [hsum, clusterNoiseMatrix_eq_sum]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, mul_ite, mul_zero, Matrix.toLpLin_one, LinearMap.id_apply,
    one_mul, PiLp.toLp_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]
  simp only [↓reduceIte]; ring

/-- **Simultaneous uniform Euclidean norm bound on `∑ j ∈ clusterFiber z l, v j • Z j ω`**:
for every `ω ∈ clusterNoiseGoodEvent z Z delta`, cluster `l : Fin K`, and weight vector
`v : Fin n → ℝ`, `‖∑ j ∈ clusterFiber z l, v j • Z j ω‖ ≤
  (√|G_l| + √p + √(2 * (1 + delta) * log n)) * √(∑ j ∈ clusterFiber z l, v j ^ 2)`. -/
theorem norm_sum_smul_stdGaussian_le {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) {delta : ℝ} {ω : Ω}
    (hω : ω ∈ clusterNoiseGoodEvent z Z delta) (l : Fin K) (v : Fin n → ℝ) :
    ‖∑ j ∈ clusterFiber z l, v j • Z j ω‖ ≤
      (√((clusterFiber z l).card : ℝ) + √(p : ℝ) + √(2 * (1 + delta) * Real.log n)) *
        √(∑ j ∈ clusterFiber z l, v j ^ 2) := by
  set s := clusterFiber z l
  let vs : Fin n → ℝ := fun i ↦ if i ∈ s then v i else 0
  have heq : ∑ j ∈ s, v j • Z j ω = ∑ j ∈ s, vs j • Z j ω :=
    Finset.sum_congr rfl fun j hj ↦ by simp [vs, hj]
  rw [heq, sum_smul_eq_clusterNoiseMatrix_toEuclideanLin s Z vs ω]
  have hop := Matrix.l2_opNorm_mulVec
    (clusterNoiseMatrix s (1 : Matrix (Fin p) (Fin p) ℝ) Z (fun _ ↦ 1) ω) (WithLp.toLp 2 vs)
  have hvs_norm : ‖WithLp.toLp 2 vs‖ = √(∑ j ∈ s, v j ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 vs)), EuclideanSpace.real_norm_sq_eq]
    congr 1
    have hpt : ∀ i : Fin n, (WithLp.toLp 2 vs).ofLp i ^ 2 =
        if i ∈ s then v i ^ 2 else 0 := fun i ↦ by
      rw [PiLp.toLp_apply]; dsimp [vs]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_ite_mem, Finset.univ_inter]
  exact (hop.trans_eq (by rw [hvs_norm])).trans
    (mul_le_mul_of_nonneg_right ((mem_clusterNoiseGoodEvent_iff z Z delta ω).mp hω l)
      (Real.sqrt_nonneg _))

/-- Squared uniform Euclidean norm bound
`‖∑ j ∈ clusterFiber z l, v j • Z j ω‖ ^ 2 ≤ (2 * |G_l| + 5 * p) * ∑ j ∈ clusterFiber z l, v j ^ 2`
when `-1 ≤ delta ≤ 1`, `2 ≤ n`, and `99 * log n ≤ p`. -/
theorem norm_sq_sum_smul_stdGaussian_le {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) {delta : ℝ} {ω : Ω}
    (hdelta0 : 0 ≤ 1 + delta) (hdelta1 : delta ≤ 1) (hn : 2 ≤ n)
    (hp_log : 99 * Real.log n ≤ (p : ℝ))
    (hω : ω ∈ clusterNoiseGoodEvent z Z delta) (l : Fin K) (v : Fin n → ℝ) :
    ‖∑ j ∈ clusterFiber z l, v j • Z j ω‖ ^ 2 ≤
      (2 * ((clusterFiber z l).card : ℝ) + 5 * (p : ℝ)) * (∑ j ∈ clusterFiber z l, v j ^ 2) := by
  set s := clusterFiber z l
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_smul_stdGaussian_le z Z hω l v) 2
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (v j))] at hsq
  set x := √(s.card : ℝ); set y := √(p : ℝ); set w := √(2 * (1 + delta) * Real.log n)
  have hx2 : x ^ 2 = (s.card : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hy2 : y ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hw2 : w ^ 2 = 2 * (1 + delta) * Real.log n := Real.sq_sqrt (by positivity)
  have hcs : (x + y + w) ^ 2 ≤ 2 * (s.card : ℝ) + 5 * (p : ℝ) := by
    nlinarith [sq_nonneg (x - y - w), sq_nonneg (y - w)]
  exact hsq.trans (mul_le_mul_of_nonneg_right hcs (Finset.sum_nonneg fun j _ ↦ sq_nonneg (v j)))

/-- Squared uniform Euclidean norm bound
`‖∑ j ∈ clusterFiber z l, v j • Z j ω‖ ^ 2 ≤ (2 * |G_l| + 5 * p) * ∑ j ∈ clusterFiber z l, v j ^ 2`
for arbitrary `0 ≤ 1 + delta`, `2 ≤ n`, and `8 * ((1 + delta) * log n) ≤ p`. -/
theorem norm_sq_sum_smul_stdGaussian_le_of_le {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) {delta : ℝ} {ω : Ω}
    (hdelta0 : 0 ≤ 1 + delta) (hn : 2 ≤ n)
    (ht_p : 8 * ((1 + delta) * Real.log n) ≤ (p : ℝ))
    (hω : ω ∈ clusterNoiseGoodEvent z Z delta) (l : Fin K) (v : Fin n → ℝ) :
    ‖∑ j ∈ clusterFiber z l, v j • Z j ω‖ ^ 2 ≤
      (2 * ((clusterFiber z l).card : ℝ) + 5 * (p : ℝ)) * (∑ j ∈ clusterFiber z l, v j ^ 2) := by
  set s := clusterFiber z l
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_smul_stdGaussian_le z Z hω l v) 2
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (v j))] at hsq
  set x := √(s.card : ℝ); set y := √(p : ℝ); set w := √(2 * (1 + delta) * Real.log n)
  have hx2 : x ^ 2 = (s.card : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hy2 : y ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hw2 : w ^ 2 = 2 * (1 + delta) * Real.log n := Real.sq_sqrt (by positivity)
  have hw_le : 4 * w ^ 2 ≤ (p : ℝ) := by linarith
  have hcs : (x + y + w) ^ 2 ≤ 2 * (s.card : ℝ) + 5 * (p : ℝ) := by
    have h1 : (x + y + w) ^ 2 ≤ 2 * x ^ 2 + 2 * (y + w) ^ 2 := by
      nlinarith [sq_nonneg (x - (y + w))]
    have h2 : (y + w) ^ 2 ≤ 2 * y ^ 2 + 2 * w ^ 2 := by nlinarith [sq_nonneg (y - w)]
    linarith
  exact hsq.trans (mul_le_mul_of_nonneg_right hcs (Finset.sum_nonneg fun j _ ↦ sq_nonneg (v j)))

/-- High-probability Euclidean-norm event for the standard Gaussian cluster sample means
`clusterSampleMean (clusterFiber z l) Z ω` across all `l : Fin K`. -/
def meanNormGoodEvent {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (delta : ℝ) : Set Ω :=
  {ω | ∀ l : Fin K,
    ‖clusterSampleMean (clusterFiber z l) Z ω‖ ≤
      (1 + √(2 * (1 + delta) * Real.log n / (p : ℝ))) *
        √(((clusterFiber z l).card : ℝ)⁻¹ * (p : ℝ))}

/-- Definitional unfolding of `meanNormGoodEvent`. -/
lemma meanNormGoodEvent_def {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (delta : ℝ) :
    meanNormGoodEvent z Z delta = {ω | ∀ l : Fin K,
      ‖clusterSampleMean (clusterFiber z l) Z ω‖ ≤
        (1 + √(2 * (1 + delta) * Real.log n / (p : ℝ))) *
          √(((clusterFiber z l).card : ℝ)⁻¹ * (p : ℝ))} := by rfl

/-- Membership characterization for `meanNormGoodEvent`. -/
@[grind =] lemma mem_meanNormGoodEvent_iff {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (delta : ℝ) (ω : Ω) :
    ω ∈ meanNormGoodEvent z Z delta ↔ ∀ l : Fin K,
      ‖clusterSampleMean (clusterFiber z l) Z ω‖ ≤
        (1 + √(2 * (1 + delta) * Real.log n / (p : ℝ))) *
          √(((clusterFiber z l).card : ℝ)⁻¹ * (p : ℝ)) := Iff.rfl

private lemma measureReal_badMeanNorm_le {Ω : Type*} [MeasurableSpace Ω] {p n : ℕ}
    {P : Measure Ω} {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    (s : Finset (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (1 + √(2 * t / (p : ℝ))) * √((s.card : ℝ)⁻¹ * (p : ℝ)) <
        ‖clusterSampleMean s Z ω‖} ≤ Real.exp (-t) := by
  classical
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hempty : {ω | (1 + √(2 * t / (0 : ℕ))) * √((s.card : ℝ)⁻¹ * (0 : ℕ)) <
        ‖clusterSampleMean s Z ω‖} = ∅ := by
      ext ω; simp [Subsingleton.elim (clusterSampleMean s Z ω) 0]
    rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
  · rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp [(Real.exp_pos _).le]
    · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
      set c : ℝ := (s.card : ℝ)
      have hc_pos : 0 < c := Nat.cast_pos.mpr hs_ne.card_pos
      have hg := hasLaw_flattenStdGaussian_finset p hindep hZ s
      let M : Matrix (Fin p) (s × Fin p) ℝ :=
        Matrix.of fun a qb ↦ if a = qb.2 then c⁻¹ else 0
      have hlin : ∀ ω, M.toEuclideanLin
          (WithLp.toLp 2 fun qb : s × Fin p ↦ (Z qb.1.1 ω).ofLp qb.2) =
          clusterSampleMean s Z ω := fun ω ↦ by
        ext a
        have hsum : (∑ i ∈ s, Z i ω).ofLp a = ∑ i ∈ s, (Z i ω).ofLp a := by
          induction s using Finset.induction_on with
          | empty => rfl
          | insert x r hx _ => simp [Finset.sum_insert hx]
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          clusterSampleMean_def, PiLp.smul_apply, hsum, PiLp.toLp_apply, smul_eq_mul, M,
          Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [← Finset.mul_sum, ← Finset.sum_coe_sort s]
      have hMMT : M * Mᵀ = c⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply,
          Fintype.sum_prod_type, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
          mul_one, mul_zero]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const,
            Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          change c * (c⁻¹ * c⁻¹) = c⁻¹; field_simp [hc_pos.ne']
        · rw [ite_eq_right hab]
          refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
          by_cases hbd : b = d
          · subst hbd; simp [hab]
          · simp [hbd]
      have htr1 : (Mᵀ * M).trace = c⁻¹ * (p : ℝ) := by
        rw [Matrix.trace_mul_comm, hMMT, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
          smul_eq_mul]
      have htr2 : (Mᵀ * M * (Mᵀ * M)).trace = c⁻¹ ^ 2 * (p : ℝ) := by
        calc (Mᵀ * M * (Mᵀ * M)).trace
            = (Mᵀ * (M * Mᵀ * M)).trace := by simp only [Matrix.mul_assoc]
          _ = ((M * Mᵀ) * (M * Mᵀ)).trace := by
              rw [Matrix.trace_mul_comm Mᵀ (M * Mᵀ * M)]; simp only [Matrix.mul_assoc]
          _ = c⁻¹ ^ 2 * (p : ℝ) := by
              rw [hMMT, smul_mul_smul_comm, mul_one, Matrix.trace_smul, Matrix.trace_one,
                Fintype.card_fin, smul_eq_mul, sq]
      have hop_le : ‖M‖ ^ 2 ≤ c⁻¹ := by
        have heq : ‖M‖ ^ 2 = ‖M * Mᵀ‖ := by
          rw [sq, ← Matrix.l2_opNorm_conjTranspose M, ← Matrix.l2_opNorm_conjTranspose_mul_self Mᴴ,
            Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        rw [heq, hMMT, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
        exact (mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le
          (inv_nonneg.mpr hc_pos.le)).trans_eq (mul_one _)
      have htail := hg.measureReal_norm_sq_toEuclideanLin_gt_stdGaussian_le M ht
      simp_rw [hlin, htr1, htr2] at htail
      have hthresh : c⁻¹ * (p : ℝ) + 2 * √(c⁻¹ ^ 2 * (p : ℝ) * t) + 2 * ‖M‖ ^ 2 * t ≤
          ((1 + √(2 * t / (p : ℝ))) * √(c⁻¹ * (p : ℝ))) ^ 2 := by
        have hrad1 : ((1 + √(2 * t / (p : ℝ))) * √(c⁻¹ * (p : ℝ))) ^ 2 =
            c⁻¹ * ((p : ℝ) + 2 * √(2 * (p : ℝ) * t) + 2 * t) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hdiv : √(2 * t / (p : ℝ)) * √(p : ℝ) = √(2 * t) := by
            rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hp_pos.ne']
          have hexp : (1 + √(2 * t / (p : ℝ))) ^ 2 * (p : ℝ) =
              (√(p : ℝ) + √(2 * t / (p : ℝ)) * √(p : ℝ)) ^ 2 := by
            calc (1 + √(2 * t / (p : ℝ))) ^ 2 * (p : ℝ)
                = (1 + √(2 * t / (p : ℝ))) ^ 2 * (√(p : ℝ)) ^ 2 := by rw [Real.sq_sqrt hp_pos.le]
              _ = ((1 + √(2 * t / (p : ℝ))) * √(p : ℝ)) ^ 2 := (mul_pow _ _ 2).symm
              _ = (√(p : ℝ) + √(2 * t / (p : ℝ)) * √(p : ℝ)) ^ 2 := by ring
          have hsq2 : (√(p : ℝ) + √(2 * t)) ^ 2 =
              (p : ℝ) + 2 * √(2 * (p : ℝ) * t) + 2 * t := by
            calc (√(p : ℝ) + √(2 * t)) ^ 2
                = (√(p : ℝ)) ^ 2 + 2 * (√(p : ℝ) * √(2 * t)) + (√(2 * t)) ^ 2 := by ring
              _ = (p : ℝ) + 2 * √(2 * (p : ℝ) * t) + 2 * t := by
                  rw [Real.sq_sqrt hp_pos.le, Real.sq_sqrt (by positivity),
                    ← Real.sqrt_mul hp_pos.le, show (p : ℝ) * (2 * t) = 2 * (p : ℝ) * t by ring]
          rw [show c⁻¹ * (p : ℝ) = (p : ℝ) * c⁻¹ by ring, ← mul_assoc, hexp, hdiv, hsq2]; ring
        have hrad2 : √(c⁻¹ ^ 2 * (p : ℝ) * t) ≤ c⁻¹ * √(2 * (p : ℝ) * t) := by
          rw [mul_assoc (c⁻¹ ^ 2), Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (inv_nonneg.mpr hc_pos.le)]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith [hp_pos, ht]))
            (inv_nonneg.mpr hc_pos.le)
        rw [hrad1]; nlinarith
      refine (measureReal_mono fun ω hω ↦ ?_).trans htail
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have h0 : 0 ≤ (1 + √(2 * t / (p : ℝ))) * √(c⁻¹ * (p : ℝ)) := by positivity
      exact hthresh.trans_lt
        (sq_lt_sq.mpr (by rwa [abs_of_nonneg h0, abs_of_nonneg (norm_nonneg _)]))

/-- Complement failure probability bound for `meanNormGoodEvent`: for `1 ≤ n` and `0 ≤ 1 + delta`,
`P.real (meanNormGoodEvent z Z delta)ᶜ ≤ K * exp (-(1 + delta) * log n)`. -/
theorem measureReal_meanNormGoodEvent_compl_le {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K) {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    (hn : 1 ≤ n) {delta : ℝ} (hdelta : 0 ≤ 1 + delta) :
    P.real (meanNormGoodEvent z Z delta)ᶜ ≤
      (K : ℝ) * Real.exp (-(1 + delta) * Real.log n) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  set t : ℝ := (1 + delta) * Real.log n
  have ht : 0 ≤ t := mul_nonneg hdelta hlog_nn
  let bad : Fin K → Set Ω := fun l ↦
    {ω | (1 + √(2 * (1 + delta) * Real.log n / (p : ℝ))) *
      √(((clusterFiber z l).card : ℝ)⁻¹ * (p : ℝ)) < ‖clusterSampleMean (clusterFiber z l) Z ω‖}
  have hcompl_sub : (meanNormGoodEvent z Z delta)ᶜ ⊆ ⋃ l ∈ Finset.univ, bad l := by
    intro ω hω
    simp only [Set.mem_compl_iff, mem_meanNormGoodEvent_iff, not_forall, not_le,
      Set.mem_iUnion, Finset.mem_univ, exists_true_left, bad] at hω ⊢
    exact hω
  calc P.real (meanNormGoodEvent z Z delta)ᶜ
      ≤ P.real (⋃ l ∈ (Finset.univ : Finset (Fin K)), bad l) :=
        measureReal_mono hcompl_sub (measure_ne_top P _)
    _ ≤ ∑ l : Fin K, P.real (bad l) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _l : Fin K, Real.exp (-t) := Finset.sum_le_sum fun l _ ↦ by
        simpa only [bad, show 2 * (1 + delta) * Real.log n = 2 * t by dsimp [t]; ring] using
          measureReal_badMeanNorm_le hindep hZ (clusterFiber z l) ht
    _ = (K : ℝ) * Real.exp (-(1 + delta) * Real.log n) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          show -t = -(1 + delta) * Real.log n by dsimp [t]; ring]

/-- **High-probability Euclidean-norm bound on standard Gaussian cluster sample means**:
for `1 ≤ n` and `0 ≤ 1 + delta`,
`1 - K * exp (-(1 + delta) * log n) ≤ P.real (meanNormGoodEvent z Z delta)`. -/
theorem measureReal_meanNormGoodEvent_ge {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K) {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    (hn : 1 ≤ n) {delta : ℝ} (hdelta : 0 ≤ 1 + delta) :
    1 - (K : ℝ) * Real.exp (-(1 + delta) * Real.log n) ≤
      P.real (meanNormGoodEvent z Z delta) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have huniv : (1 : ℝ) ≤ P.real (meanNormGoodEvent z Z delta) +
      P.real (meanNormGoodEvent z Z delta)ᶜ :=
    probReal_univ (μ := P) ▸ (measureReal_mono (Set.union_compl_self _).ge).trans
      (measureReal_union_le _ _)
  linarith [measureReal_meanNormGoodEvent_compl_le z hindep hZ hn hdelta]

/-- Squared cluster sample-mean norm bound
`‖clusterSampleMean (clusterFiber z l) Z ω‖ ^ 2 ≤ 2 * |G_l|⁻¹ * p` when `-1 ≤ delta ≤ 1`,
`2 ≤ n`, and `99 * log n ≤ p`. -/
theorem norm_sq_clusterSampleMean_le {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) {delta : ℝ} {ω : Ω}
    (hdelta0 : 0 ≤ 1 + delta) (hdelta1 : delta ≤ 1) (hn : 2 ≤ n)
    (hp_log : 99 * Real.log n ≤ (p : ℝ))
    (hω : ω ∈ meanNormGoodEvent z Z delta) (l : Fin K) :
    ‖clusterSampleMean (clusterFiber z l) Z ω‖ ^ 2 ≤
      2 * ((clusterFiber z l).card : ℝ)⁻¹ * (p : ℝ) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [Subsingleton.elim (clusterSampleMean (clusterFiber z l) Z ω) 0]
  · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      ((mem_meanNormGoodEvent_iff z Z delta ω).mp hω l) 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hrad : √(2 * (1 + delta) * Real.log n / (p : ℝ)) ≤ 1 / 4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, (div_le_iff₀ hp_pos).mpr (by nlinarith)⟩
    have hfac : (1 + √(2 * (1 + delta) * Real.log n / (p : ℝ))) ^ 2 ≤ 2 := by
      nlinarith [Real.sqrt_nonneg (2 * (1 + delta) * Real.log n / (p : ℝ))]
    exact (hsq.trans (mul_le_mul_of_nonneg_right hfac (by positivity))).trans_eq (by ring)

/-- Squared cluster sample-mean norm bound
`‖clusterSampleMean (clusterFiber z l) Z ω‖ ^ 2 ≤ 2 * |G_l|⁻¹ * p` whenever
`32 * ((1 + delta) * log n) ≤ p` (without requiring `delta ≤ 1`). -/
theorem norm_sq_clusterSampleMean_le_of_le {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) {delta : ℝ} {ω : Ω}
    (ht_p : 32 * ((1 + delta) * Real.log n) ≤ (p : ℝ))
    (hω : ω ∈ meanNormGoodEvent z Z delta) (l : Fin K) :
    ‖clusterSampleMean (clusterFiber z l) Z ω‖ ^ 2 ≤
      2 * ((clusterFiber z l).card : ℝ)⁻¹ * (p : ℝ) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [Subsingleton.elim (clusterSampleMean (clusterFiber z l) Z ω) 0]
  · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      ((mem_meanNormGoodEvent_iff z Z delta ω).mp hω l) 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hrad : √(2 * (1 + delta) * Real.log n / (p : ℝ)) ≤ 1 / 4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, (div_le_iff₀ hp_pos).mpr (by linarith)⟩
    have hfac : (1 + √(2 * (1 + delta) * Real.log n / (p : ℝ))) ^ 2 ≤ 2 := by
      nlinarith [Real.sqrt_nonneg (2 * (1 + delta) * Real.log n / (p : ℝ))]
    exact (hsq.trans (mul_le_mul_of_nonneg_right hfac (by positivity))).trans_eq (by ring)

end ClusterNoiseAndMeanNorm

/-! ### 2. Exact `Σ_l⁻¹` Triple Cancellation for `blockTargetVec` -/

section TripleCancellation

private lemma sum_v_mul_sum_laSimMatrix_gmm_eq {p n K : ℕ} {G : Fin K → Finset (Fin n)}
    {l' l : Fin K} (hl : (G l).Nonempty)
    (S : Matrix (Fin p) (Fin p) ℝ) (hS : S.IsHermitian)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    (ε : Fin n → EuclideanSpace ℝ (Fin p))
    (hX : ∀ m : Fin K, ∀ j ∈ G m, X j = μ m + ε j)
    {v : Fin n → ℝ} (hv : ∑ j ∈ G l', v j = 0) :
    ∑ j ∈ G l', v j * (∑ b ∈ G l, laSimMatrix S X j b) =
      ((G l).card : ℝ) * (
        -mahalanobisInner S⁻¹ (μ l' - μ l) (∑ j ∈ G l', v j • ε j) +
        mahalanobisInner S⁻¹ (((G l).card : ℝ)⁻¹ • ∑ i ∈ G l, ε i) (∑ j ∈ G l', v j • ε j) -
        (1 / 2 : ℝ) * ∑ j ∈ G l', v j * mahalanobisInner S⁻¹ (ε j) (ε j)) := by
  have hinv : S⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hS.eq]
  have hcard : ((G l).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.card_ne_zero
  let epsBar_l : EuclideanSpace ℝ (Fin p) := ((G l).card : ℝ)⁻¹ • ∑ i ∈ G l, ε i
  have hsumX_l : ∑ b ∈ G l, X b = ((G l).card : ℝ) • (μ l + epsBar_l) := by
    rw [Finset.sum_congr rfl fun b hb ↦ hX l b hb, Finset.sum_add_distrib, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_add, ← mul_smul, mul_inv_cancel₀ hcard, one_smul]
  let c₀ : ℝ := -((G l).card : ℝ) * Real.log S.det -
    (1 / 2 : ℝ) * (∑ b ∈ G l, mahalanobisInner S⁻¹ (X b) (X b)) -
    (1 / 2 : ℝ) * ((G l).card : ℝ) * mahalanobisInner S⁻¹ (μ l') (μ l') +
    ((G l).card : ℝ) * mahalanobisInner S⁻¹ (μ l + epsBar_l) (μ l')
  have hpt : ∀ j ∈ G l', v j * (∑ b ∈ G l, laSimMatrix S X j b) =
      v j * c₀ - ((G l).card : ℝ) * (v j * mahalanobisInner S⁻¹ (μ l' - μ l) (ε j)) +
        ((G l).card : ℝ) * (v j * mahalanobisInner S⁻¹ epsBar_l (ε j)) -
        ((G l).card : ℝ) * ((1 / 2 : ℝ) * (v j * mahalanobisInner S⁻¹ (ε j) (ε j))) := by
    intro j hj
    have hcross : ∑ b ∈ G l, mahalanobisInner S⁻¹ (X j) (X b) =
        ((G l).card : ℝ) * mahalanobisInner S⁻¹ (μ l + epsBar_l) (X j) := by
      rw [← mahalanobisInner_sum_right, hsumX_l, mahalanobisInner_smul_right,
        mahalanobisInner_comm hinv]
    have hquad_j : mahalanobisInner S⁻¹ (X j) (X j) =
        mahalanobisInner S⁻¹ (μ l') (μ l') + 2 * mahalanobisInner S⁻¹ (μ l') (ε j) +
          mahalanobisInner S⁻¹ (ε j) (ε j) := by
      rw [hX l' j hj, mahalanobisInner_add_left, mahalanobisInner_add_right,
        mahalanobisInner_add_right, mahalanobisInner_comm hinv (ε j) (μ l')]; ring
    have hcross_j : mahalanobisInner S⁻¹ (μ l + epsBar_l) (X j) =
        mahalanobisInner S⁻¹ (μ l + epsBar_l) (μ l') +
          mahalanobisInner S⁻¹ (μ l) (ε j) + mahalanobisInner S⁻¹ epsBar_l (ε j) := by
      rw [hX l' j hj, mahalanobisInner_add_right,
        mahalanobisInner_add_left S⁻¹ (μ l) epsBar_l (ε j)]; ring
    simp only [laSimMatrix_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, ← Finset.mul_sum, hcross]
    rw [hquad_j, hcross_j, mahalanobisInner_sub_left S⁻¹ (μ l') (μ l) (ε j)]
    dsimp only [c₀]; ring
  have hlin_sum : ∀ u : EuclideanSpace ℝ (Fin p),
      (∑ j ∈ G l', v j * mahalanobisInner S⁻¹ u (ε j)) =
        mahalanobisInner S⁻¹ u (∑ j ∈ G l', v j • ε j) := fun u ↦ by
    rw [mahalanobisInner_sum_right]
    exact Finset.sum_congr rfl fun j _ ↦ (mahalanobisInner_smul_right S⁻¹ (v j) u (ε j)).symm
  rw [Finset.sum_congr rfl hpt]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, hv, zero_mul, zero_sub, hlin_sum]
  dsimp only [epsBar_l]; ring

private lemma mahalanobis_sub_mahalanobis_eq_inner_relCovDiff {p : ℕ}
    {Sigma_k Sigma_l : Matrix (Fin p) (Fin p) ℝ} (hSl : Sigma_l.PosDef)
    (zvec : EuclideanSpace ℝ (Fin p)) :
    mahalanobisInner Sigma_k⁻¹ ((CFC.sqrt Sigma_l).toEuclideanLin zvec)
        ((CFC.sqrt Sigma_l).toEuclideanLin zvec) -
      mahalanobisInner Sigma_l⁻¹ ((CFC.sqrt Sigma_l).toEuclideanLin zvec)
        ((CFC.sqrt Sigma_l).toEuclideanLin zvec) =
      ⟪zvec, (relCovDiff Sigma_k Sigma_l).toEuclideanLin zvec⟫ := by
  have hmk : mahalanobisInner Sigma_k⁻¹ ((CFC.sqrt Sigma_l).toEuclideanLin zvec)
      ((CFC.sqrt Sigma_l).toEuclideanLin zvec) =
      ⟪zvec, (CFC.sqrt Sigma_l * Sigma_k⁻¹ * CFC.sqrt Sigma_l).toEuclideanLin zvec⟫ := by
    rw [mahalanobisInner_apply]
    simpa only [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
      Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin Sigma_l Sigma_k⁻¹ zvec
  have hml : mahalanobisInner Sigma_l⁻¹ ((CFC.sqrt Sigma_l).toEuclideanLin zvec)
      ((CFC.sqrt Sigma_l).toEuclideanLin zvec) =
      ⟪zvec, (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin zvec⟫ := by
    rw [mahalanobisInner_apply]
    have h1 := Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin Sigma_l Sigma_l⁻¹ zvec
    simp only [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      sqrt_mul_inv_mul_sqrt_self hSl] at h1
    exact h1
  rw [hmk, hml, ← inner_sub_right]; congr 1
  rw [relCovDiff_def, map_sub Matrix.toEuclideanLin, LinearMap.sub_apply]

/-- **Exact `Σ_l⁻¹` triple cancellation for `blockTargetVec`**:
for `∑ j ∈ clusterFiber z l', v j = 0`, all three `(Sigma l)⁻¹` noise/signal inner-product terms in
`sum_v_mul_blockTargetVec_eq` cancel identically against the likelihood-adjustment difference
`A_l - A_k`, replacing `(Sigma l)⁻¹` by `(Sigma k)⁻¹` and centering the quadratic noise sum around
`(relCovDiff (Sigma k) (Sigma l')).trace`. -/
theorem sum_v_mul_blockTargetVec_gmmSample_eq {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) (hne : ∀ m : Fin K, (clusterFiber z m).Nonempty)
    (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ m : Fin K, (Sigma m).PosDef)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) (lam : ℝ) (k l' l : Fin K)
    {v : Fin n → ℝ} (hv : ∑ j ∈ clusterFiber z l', v j = 0) :
    ∑ j ∈ clusterFiber z l',
        v j * blockTargetVec (clusterFiber z)
          (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) lam k l' l j =
      ((clusterFiber z l).card : ℝ) * (
        mahalanobisInner (Sigma k)⁻¹ (μ l' - μ l)
          (∑ j ∈ clusterFiber z l',
            v j • (CFC.sqrt (Sigma (z j))).toEuclideanLin (Z j ω)) +
        (mahalanobisInner (Sigma l')⁻¹
            (clusterSampleMean (clusterFiber z l')
              (fun i ω' ↦ (CFC.sqrt (Sigma l')).toEuclideanLin (Z i ω')) ω)
            (∑ j ∈ clusterFiber z l',
              v j • (CFC.sqrt (Sigma (z j))).toEuclideanLin (Z j ω)) -
          mahalanobisInner (Sigma k)⁻¹
            (clusterSampleMean (clusterFiber z l)
              (fun i ω' ↦ (CFC.sqrt (Sigma l)).toEuclideanLin (Z i ω')) ω)
            (∑ j ∈ clusterFiber z l',
              v j • (CFC.sqrt (Sigma (z j))).toEuclideanLin (Z j ω))) +
        (1 / 2 : ℝ) * ∑ j ∈ clusterFiber z l',
          v j * (⟪Z j ω, (relCovDiff (Sigma k) (Sigma l')).toEuclideanLin (Z j ω)⟫ -
            (relCovDiff (Sigma k) (Sigma l')).trace)) := by
  set G := clusterFiber z
  set X := gmmSample z μ Sigma Z ω
  let ε : Fin n → EuclideanSpace ℝ (Fin p) :=
    fun j ↦ (CFC.sqrt (Sigma (z j))).toEuclideanLin (Z j ω)
  have hX : ∀ m : Fin K, ∀ j ∈ G m, X j = μ m + ε j := fun m j hj ↦ by
    simp [X, gmmSample_apply, ε, (mem_clusterFiber_iff z m j).mp hj]
  have hHerm : ∀ m : Fin K, (Sigma m).IsHermitian := fun m ↦ (hSigma m).isHermitian
  have hexp := sum_v_mul_blockTargetVec_eq (isLabelPartition_fiber z) hne Sigma hHerm X μ ε
    hX lam k l' l hv
  have hdiff_split : (∑ j ∈ G l', v j * ∑ b ∈ G l,
      (laSimMatrix (Sigma l) X j b - laSimMatrix (Sigma k) X j b)) =
      (∑ j ∈ G l', v j * ∑ b ∈ G l, laSimMatrix (Sigma l) X j b) -
        (∑ j ∈ G l', v j * ∑ b ∈ G l, laSimMatrix (Sigma k) X j b) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_sub_distrib, mul_sub]
  have hsl := sum_v_mul_sum_laSimMatrix_gmm_eq (hne l) (Sigma l) (hHerm l) X μ ε hX hv
  have hsk := sum_v_mul_sum_laSimMatrix_gmm_eq (hne l) (Sigma k) (hHerm k) X μ ε hX hv
  have hepsBar : ∀ m : Fin K, ((G m).card : ℝ)⁻¹ • ∑ i ∈ G m, ε i =
      clusterSampleMean (G m)
        (fun i ω' ↦ (CFC.sqrt (Sigma m)).toEuclideanLin (Z i ω')) ω := fun m ↦ by
    rw [clusterSampleMean_def]; congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by simp [ε, (mem_clusterFiber_iff z m i).mp hi]
  have hquad_split : ∀ S : Matrix (Fin p) (Fin p) ℝ,
      ∑ j ∈ G l', v j * (mahalanobisInner S⁻¹ (ε j) (ε j) -
          mahalanobisInner (Sigma l')⁻¹ (ε j) (ε j)) =
        (∑ j ∈ G l', v j * mahalanobisInner S⁻¹ (ε j) (ε j)) -
          (∑ j ∈ G l', v j * mahalanobisInner (Sigma l')⁻¹ (ε j) (ε j)) := fun S ↦ by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _
  have hsum_k_eq : ∑ j ∈ G l', v j * mahalanobisInner (Sigma k)⁻¹ (ε j) (ε j) =
      (∑ j ∈ G l', v j * mahalanobisInner (Sigma l')⁻¹ (ε j) (ε j)) +
        ∑ j ∈ G l', v j * (⟪Z j ω, (relCovDiff (Sigma k) (Sigma l')).toEuclideanLin (Z j ω)⟫ -
          (relCovDiff (Sigma k) (Sigma l')).trace) := by
    have hpt : ∀ j ∈ G l', mahalanobisInner (Sigma k)⁻¹ (ε j) (ε j) -
        mahalanobisInner (Sigma l')⁻¹ (ε j) (ε j) =
        ⟪Z j ω, (relCovDiff (Sigma k) (Sigma l')).toEuclideanLin (Z j ω)⟫ := fun j hj ↦ by
      simpa only [ε, (mem_clusterFiber_iff z l' j).mp hj] using
        mahalanobis_sub_mahalanobis_eq_inner_relCovDiff (hSigma l') (Z j ω)
    have hdiff_eq : (∑ j ∈ G l', v j * mahalanobisInner (Sigma k)⁻¹ (ε j) (ε j)) -
          (∑ j ∈ G l', v j * mahalanobisInner (Sigma l')⁻¹ (ε j) (ε j)) =
        ∑ j ∈ G l', v j * (⟪Z j ω, (relCovDiff (Sigma k) (Sigma l')).toEuclideanLin (Z j ω)⟫ -
          (relCovDiff (Sigma k) (Sigma l')).trace) := by
      rw [← hquad_split (Sigma k), Finset.sum_congr rfl fun j hj ↦ by rw [hpt j hj]]
      calc ∑ j ∈ G l', v j * ⟪Z j ω, (relCovDiff (Sigma k) (Sigma l')).toEuclideanLin (Z j ω)⟫
          = (∑ j ∈ G l', v j * ⟪Z j ω, (relCovDiff (Sigma k) (Sigma l')).toEuclideanLin (Z j ω)⟫) -
              (∑ j ∈ G l', v j) * (relCovDiff (Sigma k) (Sigma l')).trace := by
            rw [hv, zero_mul, sub_zero]
        _ = ∑ j ∈ G l', v j * (⟪Z j ω, (relCovDiff (Sigma k) (Sigma l')).toEuclideanLin (Z j ω)⟫ -
              (relCovDiff (Sigma k) (Sigma l')).trace) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  rw [hexp, hdiff_split, hsl, hsk, hquad_split (Sigma l), hsum_k_eq, hepsBar l', hepsBar l]
  dsimp only [G, ε]; ring

/-- **Exact diagonal cancellation for `l' = l`**:
when `∑ j ∈ clusterFiber z l, v j = 0`, both `j`-independent terms in
`withinBlockSimDiff_gmmSample_eq` vanish against `v`, leaving only the sample-mean bilinear pairing
and the centered quadratic fluctuation sum. -/
theorem sum_v_mul_blockTargetVec_diag_gmmSample_eq {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) (hne : ∀ m : Fin K, (clusterFiber z m).Nonempty)
    (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ m : Fin K, (Sigma m).PosDef)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) (lam : ℝ) (k l : Fin K)
    {v : Fin n → ℝ} (hv : ∑ j ∈ clusterFiber z l, v j = 0) :
    ∑ j ∈ clusterFiber z l,
        v j * blockTargetVec (clusterFiber z)
          (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) lam k l l j =
      ((clusterFiber z l).card : ℝ) * (
        -⟪clusterSampleMean (clusterFiber z l) Z ω,
            (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin
              (∑ j ∈ clusterFiber z l, v j • Z j ω)⟫ +
        (1 / 2 : ℝ) * ∑ j ∈ clusterFiber z l,
          v j * (⟪Z j ω, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z j ω)⟫ -
            (relCovDiff (Sigma k) (Sigma l)).trace)) := by
  set G := clusterFiber z
  set X := gmmSample z μ Sigma Z ω
  set B := relCovDiff (Sigma k) (Sigma l)
  have hB : B.IsHermitian := isHermitian_relCovDiff (hSigma k)
  let c₁ : ℝ := ((G l).card : ℝ) *
      (∑ i : Fin p, (hB.eigenvalues i - Real.log (1 + hB.eigenvalues i))) +
    (((G l).card : ℝ) / 2) *
      (((G l).card : ℝ)⁻¹ * (∑ t ∈ G l, ⟪Z t ω, B.toEuclideanLin (Z t ω)⟫) - B.trace)
  have hpt : ∀ j ∈ G l,
      v j * blockTargetVec G (fun m ↦ laSimMatrix (Sigma m) X) lam k l l j =
        v j * c₁ - ((G l).card : ℝ) *
          (v j * ⟪clusterSampleMean (G l) Z ω, B.toEuclideanLin (Z j ω)⟫) +
        ((G l).card : ℝ) * ((1 / 2 : ℝ) *
          (v j * (⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace))) := fun j hj ↦ by
    rw [blockTargetVec_diag_eq (isLabelPartition_fiber z) hne _ lam k l hj,
      ← withinBlockSimDiff_def, withinBlockSimDiff_gmmSample_eq z μ (hSigma k) (hSigma l) hB Z ω hj]
    dsimp only [G, B, c₁]; ring
  have hlin : ∑ j ∈ G l, v j * ⟪clusterSampleMean (G l) Z ω, B.toEuclideanLin (Z j ω)⟫ =
      ⟪clusterSampleMean (G l) Z ω, B.toEuclideanLin (∑ j ∈ G l, v j • Z j ω)⟫ := by
    rw [map_sum, inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, real_inner_smul_right]
  rw [Finset.sum_congr rfl hpt]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, hv, zero_mul, zero_sub, hlin]
  ring

end TripleCancellation

end Papers.arxiv_2209_15097

end
