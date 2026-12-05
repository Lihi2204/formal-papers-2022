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

public import Papers.arxiv_2209_15097.SeparationParams

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Center Separation Bounds (`lem:sepa1`) and Dual-Target Lower Bounds for LA-SDP

High-probability concentration event, repaired center-separation bound (`lem:sepa1`), and
quantitative lower bounds on `blockTargetVec` for *Likelihood Adjusted Semidefinite Programs for
Clustering Heterogeneous Data* (Yubo Zhuang, Xiaohui Chen, Yun Yang, `arXiv:2209.15097v1`),
formalized in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **High-probability concentration event**: `centerSepGoodEvent` and
   `measureReal_centerSepGoodEvent_ge` (`1 - 10 * K ^ 2 * n ^ (-delta)`).
2. **Repaired center-separation bound (`lem:sepa1`) and dual-target positivity**:
   `lem_sepa1_repaired`, `blockTargetVec_offDiag_ge_of_mem_centerSepGoodEvent`, and
   `blockTargetVec_pos_and_sum_ge_on_goodEvent`.

## Source correspondence

- `MAIN.tex`, Appendix A.5.3 (`\label{lem:sepa1}`, lines
  1216–1241, and line 1291): `centerSepGoodEvent`, `measureReal_centerSepGoodEvent_ge`,
  `lem_sepa1_repaired`, `blockTargetVec_offDiag_ge_of_mem_centerSepGoodEvent`, and
  `blockTargetVec_pos_and_sum_ge_on_goodEvent`.

## Formalization notes

- In `arXiv:2209.15097v1` (`MAIN.tex` lines 1216–1241, `\label{lem:sepa1}`), the statement (i)
  writes `≤ C K^3 / n^δ` instead of `≥ 1 - C K^3 / n^δ` for the favorable separation event,
  (ii) quantifies over `(k, l, l') ≠ (k, k, k)` rather than `l ≠ l'` (when `l' = l` and `k ≠ l`,
  the likelihood-ratio difference vanishes while the RHS `(2 / n_l) p - r_{k,l,l}` is positive
  for large `p`), (iii) subtracts `(2 / n_l) |[A_{l, G_{l'} G_l} 1_{G_l}]_j -
  [A_{k, G_{l'} G_l} 1_{G_l}]_j|` with an absolute value, which degrades the leading signal from
  `‖Σ_l^{-1/2}(μ_l - μ_{l'})‖^2` to `(2 - M) ‖Σ_l^{-1/2}(μ_l - μ_{l'})‖^2 < 0` when `M > 2`
  (whereas the signed identity `blockTargetVec_offDiag_eq` cancels `‖Σ_l^{-1/2}(μ_l - μ_{l'})‖^2`
  into `+‖Σ_k^{-1/2}(μ_l - μ_{l'})‖^2 ≥ M⁻¹ ‖Σ_l^{-1/2}(μ_l - μ_{l'})‖^2` for all `M ≥ 1`), and
  (iv) omits a covariance-separation lower bound `min_{k ≠ l} D_{(k,l)} ≥ C₃` (such as
  `C₃ = 49 / 50`, forcing `M ≥ 4`): as `M → 1⁺`, the literal `- (2 / n_l) |...|` form fails for
  `M = 1 + t⁻⁴`, `p = m₀ = t¹²`, and even the repaired signed `blockTargetVec` form fails for
  `M = 1 + n⁻¹`, `p = 1`, `n₀ = 3`, `δ = 500`, `η = 999 / 1000` (see
  `ErrataSmallMCounterexample.lean` and `ErrataSignedCounterexample.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2209_15097

/-! ### 1. High-Probability Concentration Event -/

section CenterSeparation

private lemma inv_card_sq_mul_card_cs (c : ℕ) : (c : ℝ)⁻¹ ^ 2 * (c : ℝ) = (c : ℝ)⁻¹ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc; field_simp

private lemma measureReal_abs_inner_stdGaussian_gt_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {g : Ω → EuclideanSpace ℝ ι} (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ ι)) P)
    (θ : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | √(2 * ‖θ‖ ^ 2 * s) < |⟪θ, g ω⟫|} ≤ 2 * Real.exp (-s) := by
  classical
  have hsub : HasSubgaussianMGF (fun x : EuclideanSpace ℝ ι ↦ ⟪θ, x⟫) (‖θ‖₊ ^ 2)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [← multivariateGaussian_zero_one]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · change t ∈ integrableExpSet (fun x ↦ ⟪θ, x⟫) (multivariateGaussian 0 1)
      rw [integrableExpSet_inner_multivariateGaussian]; trivial
    · rw [mgf_inner_multivariateGaussian 0 θ (Matrix.PosDef.one).posSemidef t,
        inner_zero_right, mul_zero, zero_add, Matrix.toLpLin_one, LinearMap.id_apply,
        real_inner_self_eq_norm_sq]
      push_cast; ring_nf; exact le_rfl
  have hsg : HasTwoSidedSubGammaMGF (fun x : EuclideanSpace ℝ ι ↦ ⟪θ, x⟫) (‖θ‖₊ ^ 2) 0
      (P.map g) := hg.map_eq.symm ▸ hsub.hasTwoSidedSubGammaMGF
  have hq := (hsg.of_map hg.aemeasurable).measureReal_abs_gt_quantile_le hs
  simpa only [Function.comp_def, NNReal.coe_pow, coe_nnNorm, NNReal.coe_zero, zero_mul,
    add_zero] using hq

/-- Linear Gaussian fluctuation control for `(k, l, j)` at scale `t`. -/
def centerSepLinGood {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (μ : Fin K → EuclideanSpace ℝ (Fin p)) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (t : ℝ) (k l : Fin K) (j : Fin n) (ω : Ω) : Prop :=
  l ≠ z j →
    |2 * ⟪(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ (z j)),
        (CFC.sqrt (Sigma k))⁻¹.toEuclideanLin
          (clusterSampleMean (clusterFiber z l)
            (fun i ω' ↦ (CFC.sqrt (Sigma l)).toEuclideanLin (Z i ω')) ω -
          (CFC.sqrt (Sigma (z j))).toEuclideanLin (Z j ω))⟫| ≤
      √(8 * covRatioOpNorm Sigma * (1 + ((clusterFiber z l).card : ℝ)⁻¹) * t) *
        ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ (z j))‖

/-- Cross-cluster bilinear Gaussian fluctuation control for `(k, l, j)` at scale `t`. -/
def centerSepCrossGood {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    (t : ℝ) (k l : Fin K) (j : Fin n) (ω : Ω) : Prop :=
  l ≠ z j →
    |2 * ⟪(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin
          (clusterSampleMean (clusterFiber z l)
            (fun i ω' ↦ (CFC.sqrt (Sigma l)).toEuclideanLin (Z i ω')) ω),
        (CFC.sqrt (Sigma k))⁻¹.toEuclideanLin
          ((CFC.sqrt (Sigma (z j))).toEuclideanLin (Z j ω))⟫| ≤
      2 * (√(2 * (((clusterFiber z l).card : ℝ)⁻¹ *
          ((p : ℝ) * covRatioOpNorm Sigma ^ 2)) * t) +
        √(((clusterFiber z l).card : ℝ)⁻¹) * covRatioOpNorm Sigma * t)

/-- Same-cluster inner-product fluctuation control for `j` at scale `t`. -/
def centerSepSameGood {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (t : ℝ) (j : Fin n) (ω : Ω) : Prop :=
  |⟪clusterSampleMean (clusterFiber z (z j)) Z ω, Z j ω⟫ -
      ((clusterFiber z (z j)).card : ℝ)⁻¹ * (p : ℝ)| ≤
    ((clusterFiber z (z j)).card : ℝ)⁻¹ * (2 * √((p : ℝ) * t) + 2 * t) +
      (√(2 * (((clusterFiber z (z j)).card : ℝ)⁻¹ * (p : ℝ)) * t) +
        √(((clusterFiber z (z j)).card : ℝ)⁻¹) * t)

/-- Cluster sample-mean squared-norm fluctuation control for `l` at scale `t`. -/
def centerSepMeanGood {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (t : ℝ) (l : Fin K) (ω : Ω) : Prop :=
  (clusterFiber z l).Nonempty →
    |‖clusterSampleMean (clusterFiber z l) Z ω‖ ^ 2 -
        ((clusterFiber z l).card : ℝ)⁻¹ * (p : ℝ)| ≤
      ((clusterFiber z l).card : ℝ)⁻¹ * (2 * √((p : ℝ) * t) + 2 * t)

/-- Single-point relative-covariance quadratic-form fluctuation control for `(k, j)` at
scale `t`. -/
def centerSepQuadGood {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    (t : ℝ) (k : Fin K) (j : Fin n) (ω : Ω) : Prop :=
  |⟪Z j ω, (relCovDiff (Sigma k) (Sigma (z j))).toEuclideanLin (Z j ω)⟫ -
      (relCovDiff (Sigma k) (Sigma (z j))).trace| ≤
    2 * √((p : ℝ) * t) * ‖relCovDiff (Sigma k) (Sigma (z j))‖ +
      2 * ‖relCovDiff (Sigma k) (Sigma (z j))‖ * t

/-- Within-cluster average Wishart quadratic-form fluctuation control for `(k, l)` at scale `t`. -/
def centerSepWishGood {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    (t : ℝ) (k l : Fin K) (ω : Ω) : Prop :=
  (clusterFiber z l).Nonempty →
    |((clusterFiber z l).card : ℝ)⁻¹ *
        (∑ b ∈ clusterFiber z l,
          ⟪Z b ω, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z b ω)⟫) -
        (relCovDiff (Sigma k) (Sigma l)).trace| ≤
      2 * √(((clusterFiber z l).card : ℝ)⁻¹ * (p : ℝ) * t) *
          ‖relCovDiff (Sigma k) (Sigma l)‖ +
        2 * ((clusterFiber z l).card : ℝ)⁻¹ * ‖relCovDiff (Sigma k) (Sigma l)‖ * t

/-- High-probability concentration event at scale `t = (1 + delta) * Real.log n` controlling the
linear, cross-cluster bilinear, same-cluster inner-product, sample-mean norm, single-point
quadratic, and within-cluster Wishart fluctuations in `blockTargetVec_gmmSample_eq`. -/
def centerSepGoodEvent {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (μ : Fin K → EuclideanSpace ℝ (Fin p)) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (delta : ℝ) : Set Ω :=
  let t := (1 + delta) * Real.log n
  {ω | (∀ k l j, centerSepLinGood z μ Sigma Z t k l j ω) ∧
    (∀ k l j, centerSepCrossGood z Sigma Z t k l j ω) ∧
    (∀ j, centerSepSameGood z Z t j ω) ∧ (∀ l, centerSepMeanGood z Z t l ω) ∧
    (∀ k j, centerSepQuadGood z Sigma Z t k j ω) ∧ (∀ k l, centerSepWishGood z Sigma Z t k l ω)}

private lemma measureReal_badLin_le {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    (hK : 2 ≤ K) {t : ℝ} (ht : 0 ≤ t) (k l : Fin K) (j : Fin n) :
    P.real {ω | ¬ centerSepLinGood z μ Sigma Z t k l j ω} ≤ 2 * Real.exp (-t) := by
  classical
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  by_cases hlj : l = z j
  · subst hlj; simp [centerSepLinGood, mul_nonneg zero_le_two (Real.exp_pos _).le]
  · have hj_not : j ∉ clusterFiber z l := by simp [Ne.symm hlj]
    let s : Finset (Fin n) := insert j (clusterFiber z l)
    let g : Ω → EuclideanSpace ℝ (s × Fin p) :=
      fun ω ↦ WithLp.toLp 2 fun q : s × Fin p ↦ (Z q.1.1 ω).ofLp q.2
    have hg := hasLaw_flattenStdGaussian_finset p hindep hZ s
    set u := (CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ (z j))
    let v : Fin K → EuclideanSpace ℝ (Fin p) :=
      fun a ↦ (CFC.sqrt (Sigma a) * (CFC.sqrt (Sigma k))⁻¹).toEuclideanLin u
    have hv_in : ∀ (a : Fin K) (x : EuclideanSpace ℝ (Fin p)),
        ⟪v a, x⟫ = ⟪u, (CFC.sqrt (Sigma k))⁻¹.toEuclideanLin
          ((CFC.sqrt (Sigma a)).toEuclideanLin x)⟫ := fun a x ↦ by
      have hadj : (CFC.sqrt (Sigma a) * (CFC.sqrt (Sigma k))⁻¹)ᴴ =
          (CFC.sqrt (Sigma k))⁻¹ * CFC.sqrt (Sigma a) := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
          (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (Sigma a))).isHermitian.eq,
          (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (Sigma k))).isHermitian.eq]
      dsimp only [v]
      have h1 : ⟪(CFC.sqrt (Sigma a) * (CFC.sqrt (Sigma k))⁻¹).toEuclideanLin u, x⟫ =
          ⟪u, (CFC.sqrt (Sigma a) * (CFC.sqrt (Sigma k))⁻¹)ᴴ.toEuclideanLin x⟫ := by
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      rw [h1, hadj]; simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have hv_sq : ∀ a : Fin K, ‖v a‖ ^ 2 ≤ covRatioOpNorm Sigma * ‖u‖ ^ 2 := fun a ↦ by
      have h1 : ‖v a‖ ≤ √(covRatioOpNorm Sigma) * ‖u‖ :=
        (Matrix.l2_opNorm_mulVec _ u).trans
          (mul_le_mul_of_nonneg_right (opNorm_sqrt_mul_inv_sqrt_le hK hSigma k a) (norm_nonneg u))
      calc ‖v a‖ ^ 2 ≤ (√(covRatioOpNorm Sigma) * ‖u‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = covRatioOpNorm Sigma * ‖u‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (covRatioOpNorm_nonneg Sigma)]
    let c : ℝ := ((clusterFiber z l).card : ℝ)
    let θ : EuclideanSpace ℝ (s × Fin p) := WithLp.toLp 2 fun q : s × Fin p ↦
      if q.1.1 = j then -2 * (v (z j)).ofLp q.2 else 2 * c⁻¹ * (v l).ofLp q.2
    have hθ_in : ∀ ω, ⟪θ, g ω⟫ = 2 * ⟪u, (CFC.sqrt (Sigma k))⁻¹.toEuclideanLin
        (clusterSampleMean (clusterFiber z l)
          (fun i ω' ↦ (CFC.sqrt (Sigma l)).toEuclideanLin (Z i ω')) ω -
        (CFC.sqrt (Sigma (z j))).toEuclideanLin (Z j ω))⟫ := fun ω ↦ by
      have hrow : ∀ x : s, (∑ b : Fin p, (Z x.1 ω).ofLp b * θ.ofLp (x, b)) =
          if x.1 = j then -2 * ⟪v (z j), Z x.1 ω⟫ else 2 * c⁻¹ * ⟪v l, Z x.1 ω⟫ := fun x ↦ by
        by_cases hxj : x.1 = j <;>
          simp [θ, hxj, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            ← Finset.mul_sum, mul_assoc, mul_left_comm]
      have h1 : ⟪θ, g ω⟫ = ∑ x ∈ s,
          (if x = j then -2 * ⟪v (z j), Z x ω⟫ else 2 * c⁻¹ * ⟪v l, Z x ω⟫) := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          Fintype.sum_prod_type, g]
        simp_rw [hrow]
        exact Finset.sum_coe_sort s fun x ↦
          if x = j then -2 * ⟪v (z j), Z x ω⟫ else 2 * c⁻¹ * ⟪v l, Z x ω⟫
      rw [h1, Finset.sum_insert hj_not, ite_eq_left rfl,
        Finset.sum_congr rfl fun i hi ↦ ite_eq_right (ne_of_mem_of_not_mem hi hj_not)]
      simp_rw [hv_in]
      rw [← Finset.mul_sum, clusterSampleMean_def, map_sub, inner_sub_right, map_smul,
        map_sum, real_inner_smul_right, inner_sum]
      dsimp [c]; ring
    have hθ_sq : ‖θ‖ ^ 2 ≤ 4 * covRatioOpNorm Sigma * (1 + c⁻¹) * ‖u‖ ^ 2 := by
      have hrow : ∀ x : s, (∑ b : Fin p, (θ.ofLp (x, b)) ^ 2) =
          if x.1 = j then 4 * ‖v (z j)‖ ^ 2 else 4 * c⁻¹ ^ 2 * ‖v l‖ ^ 2 := fun x ↦ by
        by_cases hxj : x.1 = j
        · simp only [θ, hxj, ↓reduceIte, EuclideanSpace.real_norm_sq_eq, mul_pow, ← Finset.mul_sum]
          ring
        · simp only [θ, hxj, ↓reduceIte, EuclideanSpace.real_norm_sq_eq, mul_pow, ← Finset.mul_sum]
          ring
      have h1 : ‖θ‖ ^ 2 = 4 * ‖v (z j)‖ ^ 2 + 4 * c⁻¹ * ‖v l‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
        simp_rw [hrow]
        rw [Finset.sum_coe_sort s fun x ↦
            if x = j then 4 * ‖v (z j)‖ ^ 2 else 4 * c⁻¹ ^ 2 * ‖v l‖ ^ 2,
          Finset.sum_insert hj_not, ite_eq_left rfl,
          Finset.sum_congr rfl fun i hi ↦ ite_eq_right (ne_of_mem_of_not_mem hi hj_not),
          Finset.sum_const, nsmul_eq_mul]
        dsimp [c]
        have hterm : ((clusterFiber z l).card : ℝ) *
            (4 * (((clusterFiber z l).card : ℝ)⁻¹ ^ 2) * ‖v l‖ ^ 2) =
            4 * (((clusterFiber z l).card : ℝ)⁻¹ ^ 2 * (clusterFiber z l).card) * ‖v l‖ ^ 2 := by
          ring
        rw [hterm, inv_card_sq_mul_card_cs]
      nlinarith [hv_sq (z j), hv_sq l, show 0 ≤ c⁻¹ by positivity]
    have hrad : √(2 * ‖θ‖ ^ 2 * t) ≤
        √(8 * covRatioOpNorm Sigma * (1 + c⁻¹) * t) * ‖u‖ := by
      have hnn : 0 ≤ 8 * covRatioOpNorm Sigma * (1 + c⁻¹) * t :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (covRatioOpNorm_nonneg Sigma))
          (by positivity)) ht
      calc √(2 * ‖θ‖ ^ 2 * t)
          ≤ √((8 * covRatioOpNorm Sigma * (1 + c⁻¹) * t) * ‖u‖ ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = √(8 * covRatioOpNorm Sigma * (1 + c⁻¹) * t) * ‖u‖ := by
            rw [Real.sqrt_mul hnn, Real.sqrt_sq (norm_nonneg u)]
    refine (measureReal_mono fun ω hω ↦ ?_).trans
      (measureReal_abs_inner_stdGaussian_gt_le hg θ ht)
    simp only [centerSepLinGood, Set.mem_ofPred_eq, not_imp, not_le] at hω ⊢
    rw [hθ_in ω]
    exact hrad.trans_lt hω.2

private lemma measureReal_badCross_le {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K)
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    (hK : 2 ≤ K) {t : ℝ} (ht : 0 ≤ t) (k l : Fin K) (j : Fin n) :
    P.real {ω | ¬ centerSepCrossGood z Sigma Z t k l j ω} ≤ 2 * Real.exp (-t) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  by_cases hlj : l = z j
  · subst hlj; simp [centerSepCrossGood, mul_nonneg zero_le_two (Real.exp_pos _).le]
  · have hj_not : j ∉ clusterFiber z l := by simp [Ne.symm hlj]
    let s := clusterFiber z l
    let g₁ : Ω → EuclideanSpace ℝ (s × Fin p) :=
      fun ω ↦ WithLp.toLp 2 fun q : s × Fin p ↦ (Z q.1.1 ω).ofLp q.2
    have hg₁ := hasLaw_flattenStdGaussian_finset p hindep hZ s
    have hind_g : g₁ ⟂ᵢ[P] Z j := by
      let φ₁ : (s → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (s × Fin p) :=
        fun x ↦ WithLp.toLp 2 fun q : s × Fin p ↦ (x q.1).ofLp q.2
      have hφ₁ : Measurable φ₁ :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : s × Fin p ↦ ℝ)).symm.continuous.measurable.comp
          (measurable_pi_iff.mpr fun q ↦
            (EuclideanSpace.proj (𝕜 := ℝ) q.2).continuous.measurable.comp
              (measurable_pi_apply q.1))
      exact (hindep.indepFun_finset₀ s {j} (Finset.disjoint_singleton_right.mpr hj_not)
        (fun i ↦ (hZ i).aemeasurable)).comp hφ₁
        (measurable_pi_apply (⟨j, Finset.mem_singleton_self j⟩ : ({j} : Finset (Fin n))))
    set M := covRatioOpNorm Sigma
    have hM_nn : 0 ≤ M := covRatioOpNorm_nonneg Sigma
    let S₀ : Matrix (Fin p) (Fin p) ℝ :=
      CFC.sqrt (Sigma l) * (Sigma k)⁻¹ * CFC.sqrt (Sigma (z j))
    have hSk_inv : (Sigma k)⁻¹ = (CFC.sqrt (Sigma k))⁻¹ * (CFC.sqrt (Sigma k))⁻¹ := by
      conv_lhs => rw [← CFC.sqrt_mul_sqrt_self (Sigma k) (hSigma k).posSemidef.nonneg]
      exact Matrix.mul_inv_rev _ _
    have hS₀_norm : ‖S₀‖ ≤ M := by
      have hfac : S₀ = (CFC.sqrt (Sigma l) * (CFC.sqrt (Sigma k))⁻¹) *
          star (CFC.sqrt (Sigma (z j)) * (CFC.sqrt (Sigma k))⁻¹) := by
        simp only [S₀, hSk_inv, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_nonsing_inv,
          (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (Sigma (z j)))).isHermitian.eq,
          (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (Sigma k))).isHermitian.eq, Matrix.mul_assoc]
      calc ‖S₀‖ ≤ ‖CFC.sqrt (Sigma l) * (CFC.sqrt (Sigma k))⁻¹‖ *
              ‖star (CFC.sqrt (Sigma (z j)) * (CFC.sqrt (Sigma k))⁻¹)‖ := by
            rw [hfac]; exact norm_mul_le _ _
        _ ≤ √M * √M := by
            rw [norm_star]
            exact mul_le_mul (opNorm_sqrt_mul_inv_sqrt_le hK hSigma k l)
              (opNorm_sqrt_mul_inv_sqrt_le hK hSigma k (z j)) (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = M := Real.mul_self_sqrt hM_nn
    have hS₀_tr : (S₀ᵀ * S₀).trace ≤ (p : ℝ) * M ^ 2 := by
      have h2 : (S₀ᵀ * S₀).trace ≤ (p : ℝ) * ‖S₀ᵀ * S₀‖ :=
        (le_abs_self _).trans (by simpa using Matrix.norm_trace_le_card_mul_l2_opNorm (S₀ᵀ * S₀))
      have h3 : ‖S₀ᵀ * S₀‖ = ‖S₀‖ ^ 2 := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
          CStarRing.norm_star_mul_self, sq]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hS₀_norm 2]
    let B : Matrix (s × Fin p) (Fin p) ℝ := Matrix.of fun ia b ↦ (s.card : ℝ)⁻¹ * S₀ ia.2 b
    have hinner : ∀ ω, ⟪g₁ ω, B.toEuclideanLin (Z j ω)⟫ =
        ⟪(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin
          (clusterSampleMean s (fun i ω' ↦ (CFC.sqrt (Sigma l)).toEuclideanLin (Z i ω')) ω),
        (CFC.sqrt (Sigma k))⁻¹.toEuclideanLin
          ((CFC.sqrt (Sigma (z j))).toEuclideanLin (Z j ω))⟫ := fun ω ↦ by
      have hSk_H : ((CFC.sqrt (Sigma k))⁻¹)ᴴ = (CFC.sqrt (Sigma k))⁻¹ := by
        rw [Matrix.conjTranspose_nonsing_inv,
          (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (Sigma k))).isHermitian.eq]
      have hSl_H : (CFC.sqrt (Sigma l))ᴴ = CFC.sqrt (Sigma l) :=
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (Sigma l))).isHermitian.eq
      have hstep : ∀ i : s, ⟪Z i.1 ω, S₀.toEuclideanLin (Z j ω)⟫ =
          ⟪(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin ((CFC.sqrt (Sigma l)).toEuclideanLin (Z i.1 ω)),
            (CFC.sqrt (Sigma k))⁻¹.toEuclideanLin
              ((CFC.sqrt (Sigma (z j))).toEuclideanLin (Z j ω))⟫ := fun i ↦ by
        symm
        nth_rewrite 1 [← hSk_H]
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
          ← hSl_H, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
        simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hSk_inv, S₀]
      calc ⟪g₁ ω, B.toEuclideanLin (Z j ω)⟫
          = ∑ i : s, (s.card : ℝ)⁻¹ * ⟪Z i.1 ω, S₀.toEuclideanLin (Z j ω)⟫ := by
            simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
              dotProduct, Matrix.mulVec, B, Matrix.of_apply, Fintype.sum_prod_type, g₁]
            exact Finset.sum_congr rfl fun i _ ↦ by simp only [mul_assoc, ← Finset.mul_sum]
        _ = _ := by
            simp_rw [hstep]
            rw [← Finset.mul_sum,
              Finset.sum_coe_sort s fun i ↦
                ⟪(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin
                    ((CFC.sqrt (Sigma l)).toEuclideanLin (Z i ω)),
                  (CFC.sqrt (Sigma k))⁻¹.toEuclideanLin
                    ((CFC.sqrt (Sigma (z j))).toEuclideanLin (Z j ω))⟫,
              clusterSampleMean_def, map_smul, map_sum, real_inner_smul_left, sum_inner]
    have htr : (Bᵀ * B).trace ≤ (s.card : ℝ)⁻¹ * ((p : ℝ) * M ^ 2) := by
      have heq : (Bᵀ * B).trace = (s.card : ℝ)⁻¹ * (S₀ᵀ * S₀).trace := by
        rw [Matrix.trace_transpose_mul_self_eq_sum_sq, Matrix.trace_transpose_mul_self_eq_sum_sq]
        simp only [B, Matrix.of_apply, Fintype.sum_prod_type, mul_pow, Finset.sum_const,
          Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← Finset.mul_sum]
        rw [← mul_assoc, inv_card_sq_mul_card_cs]
      rw [heq]; exact mul_le_mul_of_nonneg_left hS₀_tr (by positivity)
    have hop : ‖B‖ ≤ √((s.card : ℝ)⁻¹) * M := by
      have hsq : ∀ v : EuclideanSpace ℝ (Fin p),
          ‖B.toEuclideanLin v‖ ^ 2 ≤ (√((s.card : ℝ)⁻¹) * M * ‖v‖) ^ 2 := fun v ↦ by
        have h1 : ‖B.toEuclideanLin v‖ ^ 2 = (s.card : ℝ)⁻¹ * ‖S₀.toEuclideanLin v‖ ^ 2 := by
          calc ‖B.toEuclideanLin v‖ ^ 2
              = ∑ i : s, ∑ a : Fin p, ((s.card : ℝ)⁻¹ * (S₀.toEuclideanLin v).ofLp a) ^ 2 := by
                simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type,
                  Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, B, Matrix.of_apply,
                  mul_assoc, ← Finset.mul_sum]
            _ = (s.card : ℝ)⁻¹ * ‖S₀.toEuclideanLin v‖ ^ 2 := by
                simp only [mul_pow, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                  Fintype.card_coe, nsmul_eq_mul, ← EuclideanSpace.real_norm_sq_eq]
                rw [← mul_assoc, inv_card_sq_mul_card_cs]
        have h2 : ‖S₀.toEuclideanLin v‖ ≤ M * ‖v‖ :=
          (Matrix.l2_opNorm_mulVec S₀ v).trans
            (mul_le_mul_of_nonneg_right hS₀_norm (norm_nonneg v))
        calc ‖B.toEuclideanLin v‖ ^ 2
            ≤ (s.card : ℝ)⁻¹ * (M * ‖v‖) ^ 2 :=
              h1 ▸ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2)
                (by positivity)
          _ = (√((s.card : ℝ)⁻¹) * M * ‖v‖) ^ 2 := by
              simp only [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg s.card))]; ring
      change ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ √((s.card : ℝ)⁻¹) * M
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hsq v)
    refine (measureReal_mono fun ω hω ↦ ?_).trans
      (measureReal_abs_inner_bilin_gt_stdGaussian_le hg₁ (hZ j) hind_g B ht)
    simp only [centerSepCrossGood, Set.mem_ofPred_eq, not_imp, not_le, abs_mul,
      abs_of_pos (zero_lt_two (α := ℝ))] at hω ⊢
    rw [hinner ω]
    have hq_le : √(2 * (Bᵀ * B).trace * t) + ‖B‖ * t ≤
        √(2 * ((s.card : ℝ)⁻¹ * ((p : ℝ) * M ^ 2)) * t) + √((s.card : ℝ)⁻¹) * M * t :=
      add_le_add (Real.sqrt_le_sqrt (by nlinarith)) (mul_le_mul_of_nonneg_right hop ht)
    linarith [hω.2]

private lemma measureReal_badMean_le {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    {t : ℝ} (ht : 0 ≤ t) (l : Fin K) :
    P.real {ω | ¬ centerSepMeanGood z Z t l ω} ≤ 2 * Real.exp (-t) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  by_cases hne : (clusterFiber z l).Nonempty
  · let s := clusterFiber z l
    set c : ℝ := (s.card : ℝ)
    have hc_pos : 0 < c := Nat.cast_pos.mpr hne.card_pos
    have hg := hasLaw_flattenStdGaussian_finset p hindep hZ s
    let P_l : Matrix (s × Fin p) (s × Fin p) ℝ :=
      Matrix.of fun ia jb ↦ if ia.2 = jb.2 then c⁻¹ else 0
    have hP_herm : P_l.IsHermitian := by ext ⟨i, a⟩ ⟨i', b⟩; simp [P_l, eq_comm]
    have hP_idem : P_l * P_l = P_l := by
      ext ⟨i, a⟩ ⟨i', b⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, P_l, Matrix.of_apply]
      by_cases hab : a = b
      · subst hab
        have h1 : (∑ d : Fin p, (if a = d then c⁻¹ else 0) *
            (if d = a then c⁻¹ else 0)) = c⁻¹ * c⁻¹ := by
          rw [Finset.sum_eq_single a (fun d _ hda ↦ by simp [hda]) (by simp)]; simp
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        simp only [↓reduceIte]
        dsimp [c]; exact mul_inv_cancel_left₀ hc_pos.ne' _
      · rw [ite_eq_right hab]
        refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
        by_cases had : a = d
        · subst had; simp [hab]
        · simp [had]
    have hP_tr : P_l.trace = (p : ℝ) := by
      change (∑ ia : s × Fin p, P_l ia ia) = (p : ℝ)
      simp only [P_l, Matrix.of_apply, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      dsimp [c]; field_simp [hc_pos.ne']
    have hP_norm : ‖P_l‖₊ ≤ 1 := by
      change ‖P_l.toEuclideanLin.toContinuousLinearMap‖ ≤ 1
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
      have hsq : ‖P_l.toEuclideanLin w‖ ^ 2 = ⟪w, P_l.toEuclideanLin w⟫ := by
        rw [← real_inner_self_eq_norm_sq]
        have h1 : ⟪P_l.toEuclideanLin w, P_l.toEuclideanLin w⟫ =
            ⟪w, P_lᴴ.toEuclideanLin (P_l.toEuclideanLin w)⟫ := by
          rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
        rw [h1, hP_herm.eq, show P_l.toEuclideanLin (P_l.toEuclideanLin w) =
            (P_l * P_l).toEuclideanLin w by simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec],
          hP_idem]
      have hcs := real_inner_le_norm w (P_l.toEuclideanLin w)
      change ‖P_l.toEuclideanLin w‖ ≤ 1 * ‖w‖
      rw [one_mul]
      by_cases h0 : ‖P_l.toEuclideanLin w‖ = 0
      · rw [h0]; exact norm_nonneg w
      · have hpos : 0 < ‖P_l.toEuclideanLin w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        nlinarith
    have hP_quad : ∀ ω, ⟪WithLp.toLp 2 fun q : s × Fin p ↦ (Z q.1.1 ω).ofLp q.2,
        P_l.toEuclideanLin (WithLp.toLp 2 fun q : s × Fin p ↦ (Z q.1.1 ω).ofLp q.2)⟫ =
        c * ‖clusterSampleMean s Z ω‖ ^ 2 := fun ω ↦ by
      have hofLp_sum : ∀ a : Fin p, (∑ i ∈ s, Z i ω).ofLp a = ∑ i ∈ s, (Z i ω).ofLp a := by
        intro a; simp [WithLp.ofLp_sum]
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [clusterSampleMean_def, PiLp.smul_apply, smul_eq_mul, hofLp_sum, mul_pow,
        ← Finset.mul_sum]
      have h1 : c * (c⁻¹ ^ 2 * ∑ a : Fin p, (∑ i ∈ s, (Z i ω).ofLp a) ^ 2) =
          ∑ a : Fin p, c⁻¹ * (∑ i : s, (Z i ω).ofLp a) ^ 2 := by
        rw [← mul_assoc, mul_comm c, inv_card_sq_mul_card_cs s.card, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_coe_sort s fun i ↦ (Z i ω).ofLp a]
      rw [h1]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
        dotProduct, Matrix.mulVec, P_l, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hinner_sum : (∑ j : s, ∑ b : Fin p, (if a = b then c⁻¹ else 0) *
          (Z j.1 ω).ofLp b) = c⁻¹ * ∑ j : s, (Z j.1 ω).ofLp a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba.symm]) (by simp)]; simp
      simp_rw [hinner_sum]
      have hpull : (∑ i : s, c⁻¹ * (∑ j : s, (Z j.1 ω).ofLp a) * (Z i.1 ω).ofLp a) =
          c⁻¹ * (∑ j : s, (Z j.1 ω).ofLp a) * ∑ i : s, (Z i.1 ω).ofLp a := by
        rw [← Finset.mul_sum]
      rw [hpull, mul_assoc, sq]
    have hsg := (hg.hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian hP_herm).mono
      le_rfl (mul_le_mul_of_nonneg_left hP_norm zero_le_two)
    have hq := hsg.measureReal_abs_gt_quantile_le ht
    rw [hP_idem, hP_tr] at hq
    have hsqrt : √(2 * (((2 : ℝ≥0) * Real.toNNReal (p : ℝ) : ℝ≥0) : ℝ) * t) =
        2 * √((p : ℝ) * t) := by
      push_cast
      rw [Real.coe_toNNReal _ (Nat.cast_nonneg p),
        show 2 * (2 * (p : ℝ)) * t = 2 ^ 2 * ((p : ℝ) * t) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    rw [hsqrt] at hq; push_cast at hq; simp only [mul_one] at hq
    refine (measureReal_mono fun ω hω ↦ ?_).trans hq
    simp only [centerSepMeanGood, Set.mem_ofPred_eq, not_imp, not_le] at hω ⊢
    rw [hP_quad ω]
    have habs : |c * ‖clusterSampleMean s Z ω‖ ^ 2 - (p : ℝ)| =
        c * |‖clusterSampleMean s Z ω‖ ^ 2 - c⁻¹ * (p : ℝ)| := by
      rw [← abs_of_pos hc_pos, ← abs_mul, abs_of_pos hc_pos]
      congr 1; field_simp [hc_pos.ne']
    rw [habs]
    have hlt := (mul_lt_mul_iff_right₀ hc_pos).mpr hω.2
    rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hlt
    exact hlt
  · simp [centerSepMeanGood, hne, mul_nonneg zero_le_two (Real.exp_pos _).le]

private lemma measureReal_badQuad_le {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K)
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    {t : ℝ} (ht : 0 ≤ t) (k : Fin K) (j : Fin n) :
    P.real {ω | ¬ centerSepQuadGood z Sigma Z t k j ω} ≤ 2 * Real.exp (-t) := by
  have : IsProbabilityMeasure P := (hZ j).isProbabilityMeasure
  set B := relCovDiff (Sigma k) (Sigma (z j))
  have hB : B.IsHermitian := isHermitian_relCovDiff (hSigma k)
  have hq := ((hZ j).hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian
    hB).measureReal_abs_gt_quantile_le ht
  have hsqrt : √(2 * (((2 : ℝ≥0) * Real.toNNReal (B * B).trace : ℝ≥0) : ℝ) * t) =
      2 * √((B * B).trace * t) := by
    push_cast
    rw [Real.coe_toNNReal _ hB.trace_mul_self_nonneg,
      show 2 * (2 * (B * B).trace) * t = 2 ^ 2 * ((B * B).trace * t) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  rw [hsqrt] at hq; push_cast at hq
  have hrt : √((B * B).trace * t) ≤ √((p : ℝ) * t) * ‖B‖ := by
    calc √((B * B).trace * t) ≤ √(((p : ℝ) * t) * ‖B‖ ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [trace_mul_self_le_mul_l2_opNorm_sq hB])
      _ = √((p : ℝ) * t) * ‖B‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg B)]
  refine (measureReal_mono fun ω hω ↦ ?_).trans hq
  simp only [centerSepQuadGood, Set.mem_ofPred_eq, not_le] at hω ⊢
  linarith

private lemma measureReal_badWish_le {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K)
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    {t : ℝ} (ht : 0 ≤ t) (k l : Fin K) :
    P.real {ω | ¬ centerSepWishGood z Sigma Z t k l ω} ≤ 2 * Real.exp (-t) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  by_cases hne : (clusterFiber z l).Nonempty
  · set s := clusterFiber z l
    set c : ℝ := (s.card : ℝ)
    have hc_pos : 0 < c := Nat.cast_pos.mpr hne.card_pos
    set B := relCovDiff (Sigma k) (Sigma l)
    have hB : B.IsHermitian := isHermitian_relCovDiff (hSigma k)
    have hq := measureReal_abs_sum_inner_sub_trace_gt_le hindep hZ
      (Matrix.PosDef.one : (1 : Matrix (Fin p) (Fin p) ℝ).PosDef).posSemidef hB s ht
    simp only [CFC.sqrt_one, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      Matrix.one_mul] at hq
    have hrt : √(c * (B * B).trace * t) ≤ c * (√(c⁻¹ * (p : ℝ) * t) * ‖B‖) := by
      have h1 : √(c * ((p : ℝ) * ‖B‖ ^ 2) * t) = c * (√(c⁻¹ * (p : ℝ) * t) * ‖B‖) := by
        rw [show c * ((p : ℝ) * ‖B‖ ^ 2) * t = c ^ 2 * ((c⁻¹ * (p : ℝ) * t) * ‖B‖ ^ 2) by
            field_simp [hc_pos.ne'],
          Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_pos.le,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg B)]
      rw [← h1]
      exact Real.sqrt_le_sqrt (by
        have htr := trace_mul_self_le_mul_l2_opNorm_sq hB
        have hct : 0 ≤ c * t := mul_nonneg hc_pos.le ht
        nlinarith)
    refine (measureReal_mono fun ω hω ↦ ?_).trans hq
    simp only [centerSepWishGood, Set.mem_ofPred_eq, not_imp, not_le] at hω ⊢
    have habs : |(∑ b ∈ s, ⟪Z b ω, B.toEuclideanLin (Z b ω)⟫) - c * B.trace| =
        c * |c⁻¹ * (∑ b ∈ s, ⟪Z b ω, B.toEuclideanLin (Z b ω)⟫) - B.trace| := by
      rw [← abs_of_pos hc_pos, ← abs_mul, abs_of_pos hc_pos]
      congr 1; field_simp [hc_pos.ne']
    rw [habs]
    have hlt := (mul_lt_mul_iff_right₀ hc_pos).mpr hω.2
    have hrhs : c * (2 * √(c⁻¹ * (p : ℝ) * t) * ‖B‖ + 2 * c⁻¹ * ‖B‖ * t) =
        2 * (c * (√(c⁻¹ * (p : ℝ) * t) * ‖B‖)) + 2 * ‖B‖ * t := by
      field_simp [hc_pos.ne']
    linarith
  · simp [centerSepWishGood, hne, mul_nonneg zero_le_two (Real.exp_pos _).le]

private lemma measureReal_forall_compl_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] (Q : ι → Ω → Prop) {b : ℝ}
    (hb : ∀ i : ι, P.real {ω | ¬ Q i ω} ≤ b) :
    P.real {ω | ∀ i : ι, Q i ω}ᶜ ≤ (Fintype.card ι : ℝ) * b := by
  have hsub : {ω | ∀ i : ι, Q i ω}ᶜ ⊆ ⋃ i ∈ (Finset.univ : Finset ι), {ω | ¬ Q i ω} := by
    intro ω hω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall,
      Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hω ⊢; exact hω
  calc P.real {ω | ∀ i : ι, Q i ω}ᶜ
      ≤ P.real (⋃ i ∈ (Finset.univ : Finset ι), {ω | ¬ Q i ω}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ i ∈ (Finset.univ : Finset ι), P.real {ω | ¬ Q i ω} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ (Finset.univ : Finset ι), b := Finset.sum_le_sum fun i _ ↦ hb i
    _ = (Fintype.card ι : ℝ) * b := by simp [Finset.sum_const, nsmul_eq_mul]

/-- **High-probability measure bound for `centerSepGoodEvent`**: for `2 ≤ n`, `2 ≤ K`, `0 < delta`,
and positive-definite `Sigma`,
`1 - 10 * K ^ 2 * n ^ (-delta) ≤ P.real (centerSepGoodEvent z μ Sigma Z delta)`. -/
theorem measureReal_centerSepGoodEvent_ge {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    (hn : 2 ≤ n) (hK : 2 ≤ K) {delta : ℝ} (hdelta : 0 < delta) :
    1 - 10 * (K : ℝ) ^ 2 * (n : ℝ) ^ (-delta) ≤
      P.real (centerSepGoodEvent z μ Sigma Z delta) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set t := (1 + delta) * Real.log n
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have ht : 0 ≤ t := mul_nonneg (by linarith) hlog_nn
  let E₁ : Set Ω := {ω | ∀ q : Fin K × Fin K × Fin n,
    centerSepLinGood z μ Sigma Z t q.1 q.2.1 q.2.2 ω}
  let E₂ : Set Ω := {ω | ∀ q : Fin K × Fin K × Fin n,
    centerSepCrossGood z Sigma Z t q.1 q.2.1 q.2.2 ω}
  let E₃ : Set Ω := {ω | ∀ j : Fin n, centerSepSameGood z Z t j ω}
  let E₄ : Set Ω := {ω | ∀ l : Fin K, centerSepMeanGood z Z t l ω}
  let E₅ : Set Ω := {ω | ∀ q : Fin K × Fin n, centerSepQuadGood z Sigma Z t q.1 q.2 ω}
  let E₆ : Set Ω := {ω | ∀ q : Fin K × Fin K, centerSepWishGood z Sigma Z t q.1 q.2 ω}
  have hE₁ : P.real E₁ᶜ ≤ 2 * (K : ℝ) ^ 2 * (n : ℝ) * Real.exp (-t) := by
    have h := measureReal_forall_compl_le (P := P)
      (fun q : Fin K × Fin K × Fin n ↦ centerSepLinGood z μ Sigma Z t q.1 q.2.1 q.2.2)
      fun q ↦ measureReal_badLin_le z μ hSigma hindep hZ hK ht q.1 q.2.1 q.2.2
    exact h.trans_eq (by simp [Fintype.card_prod]; ring)
  have hE₂ : P.real E₂ᶜ ≤ 2 * (K : ℝ) ^ 2 * (n : ℝ) * Real.exp (-t) := by
    have h := measureReal_forall_compl_le (P := P)
      (fun q : Fin K × Fin K × Fin n ↦ centerSepCrossGood z Sigma Z t q.1 q.2.1 q.2.2)
      fun q ↦ measureReal_badCross_le z hSigma hindep hZ hK ht q.1 q.2.1 q.2.2
    exact h.trans_eq (by simp [Fintype.card_prod]; ring)
  have hE₃ : P.real E₃ᶜ ≤ 4 * (n : ℝ) * Real.exp (-t) := by
    have h := measureReal_forall_compl_le (P := P)
        (fun j : Fin n ↦ centerSepSameGood z Z t j) fun j ↦ by
      have hq := measureReal_abs_inner_clusterSampleMean_sub_trace_gt_le_of_mem hindep hZ
        (Matrix.PosDef.one : (1 : Matrix (Fin p) (Fin p) ℝ).PosDef).posSemidef
        Matrix.isHermitian_one ((mem_clusterFiber_iff z (z j) j).mpr rfl) ht
      simp only [CFC.sqrt_one, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
        Matrix.trace_one, Fintype.card_fin] at hq
      refine (measureReal_mono fun ω hω ↦ ?_).trans hq
      simp only [centerSepSameGood, Set.mem_ofPred_eq, not_le] at hω ⊢
      have hop1 : ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
      have hle1 : ((clusterFiber z (z j)).card : ℝ)⁻¹ *
          (2 * √((p : ℝ) * t) + 2 * ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ * t) ≤
          ((clusterFiber z (z j)).card : ℝ)⁻¹ * (2 * √((p : ℝ) * t) + 2 * t) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      have hle2 : √(((clusterFiber z (z j)).card : ℝ)⁻¹) *
          ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ * t ≤ √(((clusterFiber z (z j)).card : ℝ)⁻¹) * t :=
        mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (Real.sqrt_nonneg _) hop1) ht
      linarith
    exact h.trans_eq (by simp; ring)
  have hE₄ : P.real E₄ᶜ ≤ 2 * (K : ℝ) * Real.exp (-t) := by
    have h := measureReal_forall_compl_le (P := P) (fun l : Fin K ↦ centerSepMeanGood z Z t l)
      fun l ↦ measureReal_badMean_le z hindep hZ ht l
    exact h.trans_eq (by simp; ring)
  have hE₅ : P.real E₅ᶜ ≤ 2 * (K : ℝ) * (n : ℝ) * Real.exp (-t) := by
    have h := measureReal_forall_compl_le (P := P)
      (fun q : Fin K × Fin n ↦ centerSepQuadGood z Sigma Z t q.1 q.2)
      fun q ↦ measureReal_badQuad_le z hSigma hZ ht q.1 q.2
    exact h.trans_eq (by simp [Fintype.card_prod]; ring)
  have hE₆ : P.real E₆ᶜ ≤ 2 * (K : ℝ) ^ 2 * Real.exp (-t) := by
    have h := measureReal_forall_compl_le (P := P)
      (fun q : Fin K × Fin K ↦ centerSepWishGood z Sigma Z t q.1 q.2)
      fun q ↦ measureReal_badWish_le z hSigma hindep hZ ht q.1 q.2
    exact h.trans_eq (by simp [Fintype.card_prod]; ring)
  have hcompl_sub : (centerSepGoodEvent z μ Sigma Z delta)ᶜ ⊆
      E₁ᶜ ∪ (E₂ᶜ ∪ (E₃ᶜ ∪ (E₄ᶜ ∪ (E₅ᶜ ∪ E₆ᶜ)))) := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_compl_iff]
    by_contra hnot
    push Not at hnot
    refine hω ?_
    change (∀ k l j, centerSepLinGood z μ Sigma Z t k l j ω) ∧
      (∀ k l j, centerSepCrossGood z Sigma Z t k l j ω) ∧
      (∀ j, centerSepSameGood z Z t j ω) ∧ (∀ l, centerSepMeanGood z Z t l ω) ∧
      (∀ k j, centerSepQuadGood z Sigma Z t k j ω) ∧ (∀ k l, centerSepWishGood z Sigma Z t k l ω)
    exact ⟨fun k l j ↦ hnot.1 (k, l, j), fun k l j ↦ hnot.2.1 (k, l, j),
      hnot.2.2.1, hnot.2.2.2.1, fun k j ↦ hnot.2.2.2.2.1 (k, j),
      fun k l ↦ hnot.2.2.2.2.2 (k, l)⟩
  have hunion : P.real (centerSepGoodEvent z μ Sigma Z delta)ᶜ ≤
      P.real E₁ᶜ + P.real E₂ᶜ + P.real E₃ᶜ + P.real E₄ᶜ + P.real E₅ᶜ + P.real E₆ᶜ := by
    calc P.real (centerSepGoodEvent z μ Sigma Z delta)ᶜ
        ≤ P.real (E₁ᶜ ∪ (E₂ᶜ ∪ (E₃ᶜ ∪ (E₄ᶜ ∪ (E₅ᶜ ∪ E₆ᶜ))))) := measureReal_mono hcompl_sub
      _ ≤ P.real E₁ᶜ + P.real (E₂ᶜ ∪ (E₃ᶜ ∪ (E₄ᶜ ∪ (E₅ᶜ ∪ E₆ᶜ)))) := measureReal_union_le _ _
      _ ≤ P.real E₁ᶜ + (P.real E₂ᶜ + (P.real E₃ᶜ + (P.real E₄ᶜ + (P.real E₅ᶜ + P.real E₆ᶜ)))) :=
          add_le_add le_rfl ((measureReal_union_le _ _).trans (add_le_add le_rfl
            ((measureReal_union_le _ _).trans (add_le_add le_rfl
              ((measureReal_union_le _ _).trans (add_le_add le_rfl
                (measureReal_union_le _ _)))))))
      _ = _ := by ring
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hK_ge2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hn_pos : (0 : ℝ) < n := by linarith
  have hexp_n : (n : ℝ) * Real.exp (-t) = (n : ℝ) ^ (-delta) := by
    have hexp : Real.exp (-t) = (n : ℝ) ^ (-(1 + delta)) := by
      rw [Real.rpow_def_of_pos hn_pos]; dsimp [t]; congr 1; ring
    rw [hexp, show (n : ℝ) * (n : ℝ) ^ (-(1 + delta)) =
        (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 + delta)) by simp,
      ← Real.rpow_add hn_pos, show (1 : ℝ) + -(1 + delta) = -delta by ring]
  have hK2 : (4 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have hcoef : 2 * (K : ℝ) ^ 2 * (n : ℝ) + 2 * (K : ℝ) ^ 2 * (n : ℝ) + 4 * (n : ℝ) +
      2 * (K : ℝ) + 2 * (K : ℝ) * (n : ℝ) + 2 * (K : ℝ) ^ 2 ≤
      10 * (K : ℝ) ^ 2 * (n : ℝ) := by
    have h1 : 4 * (n : ℝ) ≤ (K : ℝ) ^ 2 * (n : ℝ) := by nlinarith
    have h2 : 2 * (K : ℝ) * (n : ℝ) ≤ (K : ℝ) ^ 2 * (n : ℝ) := by nlinarith
    have h3 : 2 * (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 * (n : ℝ) := by nlinarith
    have h4 : 2 * (K : ℝ) ≤ (K : ℝ) ^ 2 * (n : ℝ) := by nlinarith
    linarith
  have hbad_le : P.real (centerSepGoodEvent z μ Sigma Z delta)ᶜ ≤
      10 * (K : ℝ) ^ 2 * (n : ℝ) ^ (-delta) := by
    calc P.real (centerSepGoodEvent z μ Sigma Z delta)ᶜ
        ≤ (2 * (K : ℝ) ^ 2 * (n : ℝ) + 2 * (K : ℝ) ^ 2 * (n : ℝ) + 4 * (n : ℝ) +
            2 * (K : ℝ) + 2 * (K : ℝ) * (n : ℝ) + 2 * (K : ℝ) ^ 2) * Real.exp (-t) := by
          linarith [hE₁, hE₂, hE₃, hE₄, hE₅, hE₆, hunion]
      _ ≤ (10 * (K : ℝ) ^ 2 * (n : ℝ)) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
      _ = 10 * (K : ℝ) ^ 2 * ((n : ℝ) * Real.exp (-t)) := by ring
      _ = 10 * (K : ℝ) ^ 2 * (n : ℝ) ^ (-delta) := by rw [hexp_n]
  have huniv : (1 : ℝ) ≤ P.real (centerSepGoodEvent z μ Sigma Z delta) +
      P.real (centerSepGoodEvent z μ Sigma Z delta)ᶜ :=
    probReal_univ (μ := P) ▸ (measureReal_mono (Set.union_compl_self _).ge).trans
      (measureReal_union_le _ _)
  linarith

end CenterSeparation

/-! ### 2. Repaired Center Separation (`lem:sepa1`) and Dual-Target Lower Bounds -/

section RepairedCenterSeparation

private lemma rpow_nat_add_half_eq {M : ℝ} (hM : 0 ≤ M) (k : ℕ) :
    M ^ ((k : ℝ) + 1 / 2) = M ^ k * √M := by
  rcases hM.eq_or_lt with rfl | hM_pos
  · rw [Real.zero_rpow (by positivity), Real.sqrt_zero, mul_zero]
  · rw [Real.rpow_add hM_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]

private lemma quad_dominance_of_covRatio_ge {M X Y : ℝ} (hM : (4 : ℝ) ≤ M) :
    (7 * M + 7) * (X * Y) + (6 * M + 6) * Y ^ 2 ≤
      8 * M * (M - 1) ^ 3 * X ^ 2 + (32 / 5 : ℝ) * M ^ 2 * Y ^ 2 := by
  have hM_pos : 0 < M := by linarith
  set A := 8 * M * (M - 1) ^ 3
  set B := -(7 * M + 7)
  set C := (32 / 5 : ℝ) * M ^ 2 - (6 * M + 6)
  have hM1_ge : (3 / 4 : ℝ) * M ≤ M - 1 := by linarith
  have hA_ge : (27 / 8 : ℝ) * M ^ 4 ≤ A := by
    have hpow : ((3 / 4 : ℝ) * M) ^ 3 ≤ (M - 1) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hM1_ge 3
    dsimp only [A]
    nlinarith
  have hA_pos : 0 < A := by
    have : 0 < (27 / 8 : ℝ) * M ^ 4 := by positivity
    linarith
  have hC_ge : 4 * M ^ 2 ≤ C := by
    dsimp only [C]
    nlinarith [sq_nonneg (M - 4)]
  have hB_sq : B ^ 2 ≤ (1225 / 16 : ℝ) * M ^ 2 := by
    have h1 : 0 ≤ 7 * M + 7 := by linarith
    have h2 : 7 * M + 7 ≤ (35 / 4 : ℝ) * M := by linarith
    calc B ^ 2 = (7 * M + 7) ^ 2 := by dsimp only [B]; ring
      _ ≤ ((35 / 4 : ℝ) * M) ^ 2 := pow_le_pow_left₀ h1 h2 2
      _ = (1225 / 16 : ℝ) * M ^ 2 := by ring
  have hM2_ge : (16 : ℝ) ≤ M ^ 2 := by nlinarith
  have hM4_ge : (256 : ℝ) ≤ M ^ 4 := by nlinarith
  have hAC : (1225 / 16 : ℝ) * M ^ 2 ≤ 4 * A * C := by
    have h1 : 54 * M ^ 6 ≤ 4 * A * C := by
      have hA_nn : 0 ≤ A := hA_pos.le
      have hC_nn : 0 ≤ 4 * M ^ 2 := by positivity
      calc 54 * M ^ 6 = 4 * ((27 / 8 : ℝ) * M ^ 4) * (4 * M ^ 2) := by ring
        _ ≤ 4 * A * (4 * M ^ 2) := by nlinarith
        _ ≤ 4 * A * C := mul_le_mul_of_nonneg_left hC_ge (by positivity)
    have h2 : (1225 / 16 : ℝ) * M ^ 2 ≤ 54 * M ^ 6 := by
      have hM6 : 256 * M ^ 2 ≤ M ^ 6 := by nlinarith [sq_nonneg M]
      nlinarith
    exact h2.trans h1
  have hdisc : 0 ≤ 4 * A * C - B ^ 2 := by linarith
  have hquad : 0 ≤ A * X ^ 2 + B * (X * Y) + C * Y ^ 2 := by
    have h4 : 0 ≤ (2 * A * X + B * Y) ^ 2 + (4 * A * C - B ^ 2) * Y ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg hdisc (sq_nonneg Y))
    have hid : 4 * A * (A * X ^ 2 + B * (X * Y) + C * Y ^ 2) =
        (2 * A * X + B * Y) ^ 2 + (4 * A * C - B ^ 2) * Y ^ 2 := by ring
    nlinarith
  dsimp only [A, B, C] at hquad
  linarith

private lemma signal_dominance_of_snr {M beta eta cl t pR D : ℝ}
    (hM_ge : (4 : ℝ) ≤ M) (hbeta_pos : 0 < beta) (hbeta_lt : beta < 1)
    (heta_pos : 0 < eta) (heta_lt : eta < 1) (hcl_inv : cl⁻¹ ≤ 1)
    (ht_nn : 0 ≤ t) (hp_nn : 0 ≤ pR) (hD_nn : 0 ≤ D)
    (hD1 : 8 * M ^ 2 * √M / ((1 - beta) ^ 2 * eta ^ 2) * t ≤ D ^ 2)
    (hD2 : M * (M - 1) ^ 3 / ((1 - beta) * (1 - eta)) * (8 * pR) ≤ D ^ 2) :
    (√(8 * M * (1 + cl⁻¹) * t) * D ≤ (3 / 5 : ℝ) * (1 - beta) * eta * D ^ 2) ∧
    ((7 * M + 7) * (√pR * √t) + (6 * M + 6) * (√t) ^ 2 ≤
      (2 / 5 : ℝ) * (1 - beta) * eta * D ^ 2 + (1 - beta) * (1 - eta) * D ^ 2) := by
  have hM_pos : 0 < M := by linarith
  have h1b_pos : 0 < 1 - beta := sub_pos.mpr hbeta_lt
  have h1e_pos : 0 < 1 - eta := sub_pos.mpr heta_lt
  have hD1_mul : 8 * M ^ 2 * √M * t ≤ ((1 - beta) * eta * D) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hD1 (by positivity : 0 ≤ (1 - beta) ^ 2 * eta ^ 2)
    have hlhs : (1 - beta) ^ 2 * eta ^ 2 * (8 * M ^ 2 * √M / ((1 - beta) ^ 2 * eta ^ 2) * t) =
        8 * M ^ 2 * √M * t := by field_simp [h1b_pos.ne', heta_pos.ne']
    have hrhs : (1 - beta) ^ 2 * eta ^ 2 * D ^ 2 = ((1 - beta) * eta * D) ^ 2 := by ring
    linarith
  have hrtM_ge : (2 : ℝ) ≤ √M := Real.le_sqrt_of_sq_le (by linarith)
  have hlin_sq : 8 * M * (1 + cl⁻¹) * t ≤ ((3 / 5 : ℝ) * (1 - beta) * eta * D) ^ 2 := by
    have h1 : 8 * M * (1 + cl⁻¹) * t ≤ 16 * M * t := by
      calc 8 * M * (1 + cl⁻¹) * t = (8 * (1 + cl⁻¹)) * (M * t) := by ring
        _ ≤ 16 * (M * t) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hM_pos.le ht_nn)
        _ = 16 * M * t := by ring
    have hcoef : (16 : ℝ) ≤ (72 / 25 : ℝ) * M * √M := by nlinarith
    have h2 : 16 * M * t ≤ (72 / 25 : ℝ) * M ^ 2 * √M * t := by
      calc 16 * M * t = 16 * (M * t) := by ring
        _ ≤ ((72 / 25 : ℝ) * M * √M) * (M * t) :=
            mul_le_mul_of_nonneg_right hcoef (mul_nonneg hM_pos.le ht_nn)
        _ = (72 / 25 : ℝ) * M ^ 2 * √M * t := by ring
    have h3 : (72 / 25 : ℝ) * M ^ 2 * √M * t ≤ ((3 / 5 : ℝ) * (1 - beta) * eta * D) ^ 2 := by
      calc (72 / 25 : ℝ) * M ^ 2 * √M * t = (9 / 25 : ℝ) * (8 * M ^ 2 * √M * t) := by ring
        _ ≤ (9 / 25 : ℝ) * ((1 - beta) * eta * D) ^ 2 :=
            mul_le_mul_of_nonneg_left hD1_mul (by norm_num)
        _ = ((3 / 5 : ℝ) * (1 - beta) * eta * D) ^ 2 := by ring
    exact h1.trans (h2.trans h3)
  have hlin_dom : √(8 * M * (1 + cl⁻¹) * t) * D ≤ (3 / 5 : ℝ) * (1 - beta) * eta * D ^ 2 := by
    have hsqrt : √(8 * M * (1 + cl⁻¹) * t) ≤ (3 / 5 : ℝ) * (1 - beta) * eta * D :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hlin_sq⟩
    exact (mul_le_mul_of_nonneg_right hsqrt hD_nn).trans_eq (by ring)
  have hleftover : (32 / 5 : ℝ) * M ^ 2 * t ≤ (2 / 5 : ℝ) * (1 - beta) * eta * D ^ 2 := by
    have h1 : (1 - beta) * eta ≤ 1 := by
      calc (1 - beta) * eta ≤ 1 * 1 :=
          mul_le_mul (by linarith) heta_lt.le heta_pos.le zero_le_one
        _ = 1 := one_mul 1
    have hsq_le : ((1 - beta) * eta) ^ 2 ≤ (1 - beta) * eta := by
      calc ((1 - beta) * eta) ^ 2 = ((1 - beta) * eta) * ((1 - beta) * eta) := sq _
        _ ≤ ((1 - beta) * eta) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 - beta) * eta := mul_one _
    have h2 : ((1 - beta) * eta * D) ^ 2 ≤ (1 - beta) * eta * D ^ 2 := by
      calc ((1 - beta) * eta * D) ^ 2 = ((1 - beta) * eta) ^ 2 * D ^ 2 := by ring
        _ ≤ (1 - beta) * eta * D ^ 2 := mul_le_mul_of_nonneg_right hsq_le (sq_nonneg D)
    have h3 : (32 / 5 : ℝ) * M ^ 2 * t ≤ (16 / 5 : ℝ) * M ^ 2 * √M * t := by
      calc (32 / 5 : ℝ) * M ^ 2 * t = (16 / 5 : ℝ) * M ^ 2 * 2 * t := by ring
        _ ≤ (16 / 5 : ℝ) * M ^ 2 * √M * t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrtM_ge (by positivity)) ht_nn
    linarith [hD1_mul]
  have hsig2 : M * (M - 1) ^ 3 * (8 * pR) ≤ (1 - beta) * (1 - eta) * D ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hD2 (by positivity : 0 ≤ (1 - beta) * (1 - eta))
    have hlhs : (1 - beta) * (1 - eta) *
        (M * (M - 1) ^ 3 / ((1 - beta) * (1 - eta)) * (8 * pR)) =
        M * (M - 1) ^ 3 * (8 * pR) := by
      field_simp [h1b_pos.ne', h1e_pos.ne']
    linarith
  have hquad := quad_dominance_of_covRatio_ge (X := √pR) (Y := √t) hM_ge
  rw [Real.sq_sqrt hp_nn, Real.sq_sqrt ht_nn] at hquad
  exact ⟨hlin_dom, by rw [Real.sq_sqrt ht_nn]; linarith⟩

private lemma two_div_card_mul_blockTargetVec_ge_of_mem {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ m : Fin K, (Sigma m).PosDef)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) {ω : Ω}
    (hp : 0 < p) (hK : 2 ≤ K) (hne : ∀ m : Fin K, (clusterFiber z m).Nonempty)
    {delta beta eta : ℝ}
    (hbeta_pos : 0 < beta) (hbeta_lt : beta < 1) (heta_pos : 0 < eta) (heta_lt : eta < 1)
    (hM_ge : (4 : ℝ) ≤ covRatioOpNorm Sigma)
    (hS1 : 8 * (covRatioOpNorm Sigma) ^ ((7 : ℝ) / 2) / ((1 - beta) ^ 2 * eta ^ 2) *
        ((1 + delta) * Real.log n) ≤ centroidSepSq μ Sigma)
    (hS2 : (covRatioOpNorm Sigma) ^ 2 * (covRatioOpNorm Sigma - 1) ^ 3 /
        ((1 - beta) * (1 - eta)) * (8 * (p : ℝ)) ≤ centroidSepSq μ Sigma)
    (hn : 2 ≤ n) (hdelta_pos : 0 < delta)
    (hω : ω ∈ centerSepGoodEvent z μ Sigma Z delta)
    (lam : ℝ) (k : Fin K) {l' l : Fin K} (hll : l' ≠ l) {j : Fin n} (hj : j ∈ clusterFiber z l') :
    -((((clusterFiber z l').card : ℝ)⁻¹ + ((clusterFiber z l).card : ℝ)⁻¹) * (lam - (p : ℝ))) +
        beta * ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 ≤
      (2 / ((clusterFiber z l).card : ℝ)) *
        blockTargetVec (clusterFiber z)
          (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) lam k l' l j := by
  set M := covRatioOpNorm Sigma
  set t := (1 + delta) * Real.log n
  set D := ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l')‖
  set cl : ℝ := ((clusterFiber z l).card : ℝ)
  set cl' : ℝ := ((clusterFiber z l').card : ℝ)
  have hzj : z j = l' := (mem_clusterFiber_iff z l' j).mp hj
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have ht_nn : 0 ≤ t := mul_nonneg (by linarith) hlog_nn
  have hM_pos : 0 < M := by linarith
  have hcl1 : (1 : ℝ) ≤ cl := Nat.one_le_cast.mpr (hne l).card_pos
  have hcl'1 : (1 : ℝ) ≤ cl' := Nat.one_le_cast.mpr (hne l').card_pos
  have hcl_inv : cl⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcl1
  have hcl'_inv : cl'⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcl'1
  have hrt_cl : √(cl⁻¹) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hrt_cl' : √(cl'⁻¹) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hrt2_cl : √(2 * cl⁻¹) ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hrt2_cl' : √(2 * cl'⁻¹) ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hD_sq_ge : centroidSepSq μ Sigma / M ≤ D ^ 2 :=
    centroidSepSq_div_covRatioOpNorm_le hp hK hSigma μ k hll
  have hD1 : 8 * M ^ 2 * √M / ((1 - beta) ^ 2 * eta ^ 2) * t ≤ D ^ 2 := by
    refine le_trans ?_ hD_sq_ge
    rw [le_div_iff₀ hM_pos]
    calc 8 * M ^ 2 * √M / ((1 - beta) ^ 2 * eta ^ 2) * t * M
        = 8 * (M ^ 3 * √M) / ((1 - beta) ^ 2 * eta ^ 2) * t := by ring
      _ = 8 * M ^ ((7 : ℝ) / 2) / ((1 - beta) ^ 2 * eta ^ 2) * t := by
          rw [show (7 : ℝ) / 2 = (3 : ℕ) + 1 / 2 by norm_num, rpow_nat_add_half_eq hM_pos.le 3]
      _ ≤ centroidSepSq μ Sigma := hS1
  have hD2 : M * (M - 1) ^ 3 / ((1 - beta) * (1 - eta)) * (8 * (p : ℝ)) ≤ D ^ 2 := by
    refine le_trans ?_ hD_sq_ge
    rw [le_div_iff₀ hM_pos]
    calc M * (M - 1) ^ 3 / ((1 - beta) * (1 - eta)) * (8 * (p : ℝ)) * M
        = M ^ 2 * (M - 1) ^ 3 / ((1 - beta) * (1 - eta)) * (8 * (p : ℝ)) := by ring
      _ ≤ centroidSepSq μ Sigma := hS2
  obtain ⟨hlin_dom, hquad_dom⟩ := signal_dominance_of_snr hM_ge hbeta_pos hbeta_lt heta_pos
    heta_lt hcl_inv ht_nn (Nat.cast_nonneg p) (norm_nonneg _) hD1 hD2
  rcases hω with ⟨hLin, hCross, hSame, hMean, hQuad, hWish⟩
  have hE1 : |2 * ⟪(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l'),
      (CFC.sqrt (Sigma k))⁻¹.toEuclideanLin
        (clusterSampleMean (clusterFiber z l)
          (fun i ω' ↦ (CFC.sqrt (Sigma l)).toEuclideanLin (Z i ω')) ω -
        (CFC.sqrt (Sigma l')).toEuclideanLin (Z j ω))⟫| ≤
      √(8 * M * (1 + cl⁻¹) * t) * D := by
    have hL : |2 * ⟪(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ (z j)),
        (CFC.sqrt (Sigma k))⁻¹.toEuclideanLin
          (clusterSampleMean (clusterFiber z l)
            (fun i ω' ↦ (CFC.sqrt (Sigma l)).toEuclideanLin (Z i ω')) ω -
          (CFC.sqrt (Sigma (z j))).toEuclideanLin (Z j ω))⟫| ≤
        √(8 * M * (1 + cl⁻¹) * t) *
          ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ (z j))‖ :=
      hLin k l j (hzj ▸ hll.symm)
    rwa [hzj] at hL
  set X := √(p : ℝ)
  set Y := √t
  have hX_nn : 0 ≤ X := Real.sqrt_nonneg _
  have hY_nn : 0 ≤ Y := Real.sqrt_nonneg _
  have hXY : √((p : ℝ) * t) = X * Y := Real.sqrt_mul (Nat.cast_nonneg p) t
  have hY2 : Y ^ 2 = t := Real.sq_sqrt ht_nn
  have hE2 : |2 * ⟪(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin
        (clusterSampleMean (clusterFiber z l)
          (fun i ω' ↦ (CFC.sqrt (Sigma l)).toEuclideanLin (Z i ω')) ω),
      (CFC.sqrt (Sigma k))⁻¹.toEuclideanLin
        ((CFC.sqrt (Sigma l')).toEuclideanLin (Z j ω))⟫| ≤
      3 * M * (X * Y) + 2 * M * Y ^ 2 := by
    have hraw : |2 * ⟪(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin
          (clusterSampleMean (clusterFiber z l)
            (fun i ω' ↦ (CFC.sqrt (Sigma l)).toEuclideanLin (Z i ω')) ω),
        (CFC.sqrt (Sigma k))⁻¹.toEuclideanLin
          ((CFC.sqrt (Sigma (z j))).toEuclideanLin (Z j ω))⟫| ≤
        2 * (√(2 * (cl⁻¹ * ((p : ℝ) * M ^ 2)) * t) + √(cl⁻¹) * M * t) :=
      hCross k l j (hzj ▸ hll.symm)
    rw [hzj] at hraw
    have hrt : √(2 * (cl⁻¹ * ((p : ℝ) * M ^ 2)) * t) ≤ (3 / 2 : ℝ) * M * (X * Y) := by
      rw [show 2 * (cl⁻¹ * ((p : ℝ) * M ^ 2)) * t = (2 * cl⁻¹) * (((p : ℝ) * t) * M ^ 2) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity : 0 ≤ (p : ℝ) * t),
        Real.sqrt_sq hM_pos.le, hXY]
      have := mul_le_mul_of_nonneg_right hrt2_cl (by positivity : 0 ≤ X * Y * M)
      linarith
    have h2 : √(cl⁻¹) * M * t ≤ M * Y ^ 2 := by
      rw [hY2]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hM_pos.le hrt_cl) ht_nn
    linarith
  have hE3 : |2 * (⟪clusterSampleMean (clusterFiber z l') Z ω, Z j ω⟫ - cl'⁻¹ * (p : ℝ)) -
      (‖clusterSampleMean (clusterFiber z l') Z ω‖ ^ 2 - cl'⁻¹ * (p : ℝ)) +
      (‖clusterSampleMean (clusterFiber z l) Z ω‖ ^ 2 - cl⁻¹ * (p : ℝ))| ≤
      11 * (X * Y) + 10 * Y ^ 2 := by
    have hs : |⟪clusterSampleMean (clusterFiber z l') Z ω, Z j ω⟫ - cl'⁻¹ * (p : ℝ)| ≤
        cl'⁻¹ * (2 * √((p : ℝ) * t) + 2 * t) +
          (√(2 * (cl'⁻¹ * (p : ℝ)) * t) + √(cl'⁻¹) * t) := by
      have hs0 := hSame j
      dsimp only [centerSepSameGood] at hs0
      rwa [hzj] at hs0
    have hm1 : |‖clusterSampleMean (clusterFiber z l') Z ω‖ ^ 2 - cl'⁻¹ * (p : ℝ)| ≤
        cl'⁻¹ * (2 * √((p : ℝ) * t) + 2 * t) := hMean l' (hne l')
    have hm2 : |‖clusterSampleMean (clusterFiber z l) Z ω‖ ^ 2 - cl⁻¹ * (p : ℝ)| ≤
        cl⁻¹ * (2 * √((p : ℝ) * t) + 2 * t) := hMean l (hne l)
    have htri : |2 * (⟪clusterSampleMean (clusterFiber z l') Z ω, Z j ω⟫ - cl'⁻¹ * (p : ℝ)) -
        (‖clusterSampleMean (clusterFiber z l') Z ω‖ ^ 2 - cl'⁻¹ * (p : ℝ)) +
        (‖clusterSampleMean (clusterFiber z l) Z ω‖ ^ 2 - cl⁻¹ * (p : ℝ))| ≤
        2 * |⟪clusterSampleMean (clusterFiber z l') Z ω, Z j ω⟫ - cl'⁻¹ * (p : ℝ)| +
          |‖clusterSampleMean (clusterFiber z l') Z ω‖ ^ 2 - cl'⁻¹ * (p : ℝ)| +
          |‖clusterSampleMean (clusterFiber z l) Z ω‖ ^ 2 - cl⁻¹ * (p : ℝ)| :=
      (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
        (by rw [abs_mul, abs_of_pos (zero_lt_two (α := ℝ))])) le_rfl)
    have hrt : √(2 * (cl'⁻¹ * (p : ℝ)) * t) ≤ (3 / 2 : ℝ) * (X * Y) := by
      rw [show 2 * (cl'⁻¹ * (p : ℝ)) * t = (2 * cl'⁻¹) * ((p : ℝ) * t) by ring,
        Real.sqrt_mul (by positivity), hXY]
      exact mul_le_mul_of_nonneg_right hrt2_cl' (mul_nonneg hX_nn hY_nn)
    have hxy_t : 0 ≤ 2 * (X * Y) + 2 * Y ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_right hcl'_inv hxy_t
    have h2 := mul_le_mul_of_nonneg_right hcl_inv hxy_t
    have h3 : √(cl'⁻¹) * t ≤ Y ^ 2 := by
      rw [← hY2]; exact (mul_le_mul_of_nonneg_right hrt_cl' (sq_nonneg Y)).trans_eq (one_mul _)
    rw [← hXY, hY2] at h1 h2; linarith
  have hE4 : |⟪Z j ω, (relCovDiff (Sigma k) (Sigma l')).toEuclideanLin (Z j ω)⟫ -
      (relCovDiff (Sigma k) (Sigma l')).trace| ≤
      2 * (M - 1) * (X * Y) + 2 * (M - 1) * Y ^ 2 := by
    have hq : |⟪Z j ω, (relCovDiff (Sigma k) (Sigma (z j))).toEuclideanLin (Z j ω)⟫ -
        (relCovDiff (Sigma k) (Sigma (z j))).trace| ≤
        2 * √((p : ℝ) * t) * ‖relCovDiff (Sigma k) (Sigma (z j))‖ +
          2 * ‖relCovDiff (Sigma k) (Sigma (z j))‖ * t := hQuad k j
    rw [hzj, hXY, ← hY2] at hq
    have hop : ‖relCovDiff (Sigma k) (Sigma l')‖ ≤ M - 1 := opNorm_relCovDiff_le hp hK hSigma k l'
    have h1 := mul_le_mul_of_nonneg_left hop (by positivity : 0 ≤ 2 * (X * Y))
    have h2 := mul_le_mul_of_nonneg_right hop (sq_nonneg Y)
    linarith
  have hE5 : |cl⁻¹ * (∑ b ∈ clusterFiber z l,
        ⟪Z b ω, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z b ω)⟫) -
      (relCovDiff (Sigma k) (Sigma l)).trace| ≤
      2 * (M - 1) * (X * Y) + 2 * (M - 1) * Y ^ 2 := by
    have hw : |cl⁻¹ * (∑ b ∈ clusterFiber z l,
          ⟪Z b ω, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z b ω)⟫) -
        (relCovDiff (Sigma k) (Sigma l)).trace| ≤
        2 * √(cl⁻¹ * (p : ℝ) * t) * ‖relCovDiff (Sigma k) (Sigma l)‖ +
          2 * cl⁻¹ * ‖relCovDiff (Sigma k) (Sigma l)‖ * t := hWish k l (hne l)
    have hop : ‖relCovDiff (Sigma k) (Sigma l)‖ ≤ M - 1 := opNorm_relCovDiff_le hp hK hSigma k l
    have hrt : √(cl⁻¹ * (p : ℝ) * t) ≤ X * Y := by
      rw [mul_assoc, Real.sqrt_mul (by positivity), hXY]
      exact (mul_le_mul_of_nonneg_right hrt_cl (mul_nonneg hX_nn hY_nn)).trans_eq (one_mul _)
    have ha := mul_le_mul hrt hop (norm_nonneg _) (by positivity)
    have hb : (cl⁻¹ * ‖relCovDiff (Sigma k) (Sigma l)‖) * t ≤ (M - 1) * Y ^ 2 := by
      rw [← hY2]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul hcl_inv hop (norm_nonneg _) (by positivity)).trans_eq (one_mul _))
        (sq_nonneg Y)
    linarith
  have hkl_l' := mul_nonneg (mul_nonneg (Nat.cast_nonneg p)
    (norm_nonneg (relCovDiff (Sigma k) (Sigma l'))))
    (klDivEigRatio_nonneg (hSigma k) (hSigma l'))
  have hkl_l := mul_nonneg (mul_nonneg (Nat.cast_nonneg p)
    (norm_nonneg (relCovDiff (Sigma k) (Sigma l))))
    (klDivEigRatio_nonneg (hSigma k) (hSigma l))
  have hexp := blockTargetVec_gmmSample_eq z hne μ hSigma Z lam ω k hll hj
  dsimp only at hexp
  rw [hzj, ← show cl = (clusterFiber z l).card from rfl,
    ← show cl' = (clusterFiber z l').card from rfl,
    ← show D = ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l')‖ from rfl] at hexp
  have hd_id : D ^ 2 - (3 / 5 : ℝ) * (1 - beta) * eta * D ^ 2 -
      ((2 / 5 : ℝ) * (1 - beta) * eta * D ^ 2 + (1 - beta) * (1 - eta) * D ^ 2) =
      beta * D ^ 2 := by ring
  rw [hexp]
  linarith [hlin_dom, hquad_dom, hkl_l', hkl_l, (abs_le.mp hE1).1, (abs_le.mp hE2).2,
    (abs_le.mp hE3).1, (abs_le.mp hE4).1, (abs_le.mp hE5).1, hd_id]

/-- **Repaired center-separation bound (`lem:sepa1`)**: under both SNR separation conditions,
cluster nonemptiness, and the covariance-separation lower bound
`∀ k l, k ≠ l → 49 / 50 ≤ klDivEigRatio (Sigma k) (Sigma l)`, for every `0 < delta`, the signed
likelihood-ratio target satisfies the center-separation lower bound simultaneously for all
`k, l', l : Fin K` with `l' ≠ l` and `j ∈ clusterFiber z l'`, with probability at least
`1 - 10 * K ^ 2 * n ^ (-delta)` (in particular `≥ 1 - 10 * K ^ 3 * n ^ (-delta)`). -/
theorem lem_sepa1_repaired {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ} {P : Measure Ω}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ m : Fin K, (Sigma m).PosDef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (hne : ∀ m : Fin K, (clusterFiber z m).Nonempty) {delta beta eta : ℝ}
    (hdelta_pos : 0 < delta)
    (hbeta_pos : 0 < beta) (hbeta_lt : beta < 1) (heta_pos : 0 < eta) (heta_lt : eta < 1)
    (hsep : ∀ k l : Fin K, k ≠ l → (49 / 50 : ℝ) ≤ klDivEigRatio (Sigma k) (Sigma l))
    (hSNR1 : 4 * (1 + delta) * (covRatioOpNorm Sigma) ^ 2 / ((1 - beta) ^ 2 * eta ^ 2) *
        ((covRatioOpNorm Sigma) ^ ((3 : ℝ) / 2) +
          √((covRatioOpNorm Sigma) ^ 3 +
            ((1 - beta) ^ 2 * covRatioOpNorm Sigma / (1 + delta)) *
              (((p : ℝ) + 2 * √((p : ℝ) * Real.log ((n : ℝ) * K)) +
                4 * Real.log ((n : ℝ) * K)) /
                (minHarmonicClusterSize z * Real.log n)))) * Real.log n ≤
        centroidSepSq μ Sigma)
    (hSNR2 : (covRatioOpNorm Sigma) ^ 2 * (covRatioOpNorm Sigma - 1) ^ 2 /
        ((1 - beta) ^ 2 * (1 - eta) ^ 2) *
        (1 + 2 * (1 - beta) * (1 - eta) / covRatioOpNorm Sigma *
          (3 * Real.log (covRatioOpNorm Sigma) +
            4 * covRatioOpNorm Sigma * (covRatioOpNorm Sigma - 1) *
              ((p : ℝ) + 2 * √((p : ℝ) * Real.log ((n : ℝ) * K)) +
                4 * Real.log ((n : ℝ) * K)))) ≤ centroidSepSq μ Sigma) :
    1 - 10 * (K : ℝ) ^ 2 * (n : ℝ) ^ (-delta) ≤
      P.real {ω | ∀ k l' l : Fin K, l' ≠ l → ∀ j ∈ clusterFiber z l',
        (beta / covRatioOpNorm Sigma) *
            ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 +
          (((clusterFiber z l).card : ℝ)⁻¹ + ((clusterFiber z l').card : ℝ)⁻¹) * (p : ℝ) -
          centerSepResidual z μ Sigma l' l ≤
          (2 / ((clusterFiber z l).card : ℝ)) *
            blockTargetVec (clusterFiber z)
              (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) 0 k l' l j} := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set M := covRatioOpNorm Sigma
  have hM_ge : (4 : ℝ) ≤ M := four_le_covRatioOpNorm_of_klDivEigRatio_ge hp hK hSigma hsep
  have hM_pos : 0 < M := by linarith
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_le : Real.log n ≤ Real.log ((n : ℝ) * K) := by
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
    have hn1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    nlinarith
  have hlog_nK_nn : 0 ≤ Real.log ((n : ℝ) * K) := hlog_nn.trans hlog_le
  have h1b_pos : 0 < 1 - beta := sub_pos.mpr hbeta_lt
  have h1e_pos : 0 < 1 - eta := sub_pos.mpr heta_lt
  have hS1 : 8 * M ^ ((7 : ℝ) / 2) / ((1 - beta) ^ 2 * eta ^ 2) *
      ((1 + delta) * Real.log n) ≤ centroidSepSq μ Sigma := by
    have hrt_ge : M ^ ((3 : ℝ) / 2) ≤ √(M ^ 3 + ((1 - beta) ^ 2 * M / (1 + delta)) *
        (((p : ℝ) + 2 * √((p : ℝ) * Real.log ((n : ℝ) * K)) +
          4 * Real.log ((n : ℝ) * K)) / (minHarmonicClusterSize z * Real.log n))) := by
      have hmin_pos : 0 < minHarmonicClusterSize z := minHarmonicClusterSize_pos_of_nonempty hK hne
      have hsq : (M ^ ((3 : ℝ) / 2)) ^ 2 = M ^ 3 := by
        rw [show (3 : ℝ) / 2 = (1 : ℕ) + 1 / 2 by norm_num, rpow_nat_add_half_eq hM_pos.le 1,
          pow_one, mul_pow, Real.sq_sqrt hM_pos.le]; ring
      exact Real.le_sqrt_of_sq_le (by rw [hsq]; linarith [show 0 ≤ ((1 - beta) ^ 2 * M /
        (1 + delta)) * (((p : ℝ) + 2 * √((p : ℝ) * Real.log ((n : ℝ) * K)) +
          4 * Real.log ((n : ℝ) * K)) / (minHarmonicClusterSize z * Real.log n)) by positivity])
    have hlhs : 8 * M ^ ((7 : ℝ) / 2) / ((1 - beta) ^ 2 * eta ^ 2) *
        ((1 + delta) * Real.log n) =
        4 * (1 + delta) * M ^ 2 / ((1 - beta) ^ 2 * eta ^ 2) *
          (M ^ ((3 : ℝ) / 2) + M ^ ((3 : ℝ) / 2)) * Real.log n := by
      rw [show (7 : ℝ) / 2 = (3 : ℕ) + 1 / 2 by norm_num,
        show (3 : ℝ) / 2 = (1 : ℕ) + 1 / 2 by norm_num,
        rpow_nat_add_half_eq hM_pos.le 3, rpow_nat_add_half_eq hM_pos.le 1]; ring
    rw [hlhs]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl hrt_ge)
      (by positivity)) hlog_nn).trans hSNR1
  have hS2 : M ^ 2 * (M - 1) ^ 3 / ((1 - beta) * (1 - eta)) *
      (8 * (p : ℝ)) ≤ centroidSepSq μ Sigma := by
    have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
    have hinner : (p : ℝ) ≤ (p : ℝ) + 2 * √((p : ℝ) * Real.log ((n : ℝ) * K)) +
        4 * Real.log ((n : ℝ) * K) := by
      have hsq : 0 ≤ 2 * √((p : ℝ) * Real.log ((n : ℝ) * K)) := by positivity
      linarith
    have hdrop : M ^ 2 * (M - 1) ^ 3 / ((1 - beta) * (1 - eta)) *
        (8 * ((p : ℝ) + 2 * √((p : ℝ) * Real.log ((n : ℝ) * K)) +
          4 * Real.log ((n : ℝ) * K))) ≤
        M ^ 2 * (M - 1) ^ 2 / ((1 - beta) ^ 2 * (1 - eta) ^ 2) *
          (1 + 2 * (1 - beta) * (1 - eta) / M *
            (3 * Real.log M + 4 * M * (M - 1) *
              ((p : ℝ) + 2 * √((p : ℝ) * Real.log ((n : ℝ) * K)) +
                4 * Real.log ((n : ℝ) * K)))) := by
      have hid : M ^ 2 * (M - 1) ^ 3 / ((1 - beta) * (1 - eta)) *
          (8 * ((p : ℝ) + 2 * √((p : ℝ) * Real.log ((n : ℝ) * K)) +
            4 * Real.log ((n : ℝ) * K))) =
          M ^ 2 * (M - 1) ^ 2 / ((1 - beta) ^ 2 * (1 - eta) ^ 2) *
            (2 * (1 - beta) * (1 - eta) / M *
              (4 * M * (M - 1) * ((p : ℝ) + 2 * √((p : ℝ) * Real.log ((n : ℝ) * K)) +
                4 * Real.log ((n : ℝ) * K)))) := by
        field_simp [hM_pos.ne', h1b_pos.ne', h1e_pos.ne']; ring
      rw [hid]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : 0 ≤ 2 * (1 - beta) * (1 - eta) / M * (3 * Real.log M) := by positivity
      linarith
    have hcoef_nn : 0 ≤ M ^ 2 * (M - 1) ^ 3 / ((1 - beta) * (1 - eta)) :=
      div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) 3))
        (mul_nonneg h1b_pos.le h1e_pos.le)
    have h8 : M ^ 2 * (M - 1) ^ 3 / ((1 - beta) * (1 - eta)) * (8 * (p : ℝ)) ≤
        M ^ 2 * (M - 1) ^ 3 / ((1 - beta) * (1 - eta)) *
          (8 * ((p : ℝ) + 2 * √((p : ℝ) * Real.log ((n : ℝ) * K)) +
            4 * Real.log ((n : ℝ) * K))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner (by norm_num)) hcoef_nn
    exact h8.trans (hdrop.trans hSNR2)
  refine (measureReal_centerSepGoodEvent_ge z μ hSigma hindep hZ hn hK hdelta_pos).trans
    (measureReal_mono fun ω hω k l' l hll j hj ↦ ?_)
  have hmain := two_div_card_mul_blockTargetVec_ge_of_mem z μ hSigma Z hp hK hne
    hbeta_pos hbeta_lt heta_pos heta_lt hM_ge hS1 hS2 hn hdelta_pos hω 0 k hll hj
  have htrans : ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 / M ≤
      ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 :=
    (div_le_div_of_nonneg_right (le_max_left _ _) hM_pos.le).trans
      (max_centroid_norm_sq_div_covRatioOpNorm_le hp hK hSigma μ k l' l)
  have hres_nn : 0 ≤ centerSepResidual z μ Sigma l' l :=
    centerSepResidual_nonneg hn (by omega) z μ Sigma l' l
  have hbeta_tr : (beta / M) * ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 ≤
      beta * ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 := by
    calc (beta / M) * ‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2
        = beta * (‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 / M) := by ring
      _ ≤ beta * ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 :=
          mul_le_mul_of_nonneg_left htrans hbeta_pos.le
  linarith

private lemma snr_bounds_of_thresholds {p n K : ℕ} {delta beta eta M m nMin C4 C5 C6 ΔSq : ℝ}
    (hp : 0 < p) (hn : 2 ≤ n)
    (hdelta_pos : 0 < delta)
    (hbeta_pos : 0 < beta) (hbeta_lt : beta < 1) (heta_pos : 0 < eta) (heta_lt : eta < 1)
    (hM_ge : (4 : ℝ) ≤ M) (hm_pos : 0 < m) (hnMin_pos : 0 < nMin)
    (hC4 : 0 ≤ C4) (hC5 : 8 ≤ C5) (hC6 : 0 ≤ C6)
    (hSNR : (snrThresholdE1 p n delta beta eta M m nMin C4 +
        snrThresholdE2 p n K beta eta M m C5 C6) * Real.log n ≤ ΔSq) :
    (8 * M ^ ((7 : ℝ) / 2) / ((1 - beta) ^ 2 * eta ^ 2) * ((1 + delta) * Real.log n) ≤ ΔSq) ∧
    (M ^ 2 * (M - 1) ^ 3 / ((1 - beta) * (1 - eta)) * (8 * (p : ℝ)) ≤ ΔSq) := by
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hM_pos : 0 < M := by linarith
  have hM1_pos : 0 < M - 1 := by linarith
  have h1b_pos : 0 < 1 - beta := sub_pos.mpr hbeta_lt
  have h1e_pos : 0 < 1 - eta := sub_pos.mpr heta_lt
  have hE1_ge : 8 * M ^ ((7 : ℝ) / 2) / ((1 - beta) ^ 2 * eta ^ 2) *
      ((1 + delta) * Real.log n) ≤ snrThresholdE1 p n delta beta eta M m nMin C4 * Real.log n := by
    rw [snrThresholdE1_def]; dsimp only
    have hRn_nn : 0 ≤ ((1 - beta) ^ 2 / ((1 + delta) * Real.log n)) *
        (√((p : ℝ) * Real.log n) / nMin + Real.log n / nMin) := by positivity
    have hsqrt_ge : M ≤ √(M ^ 2 + ((1 - beta) ^ 2 / (1 + delta)) * ((p : ℝ) / (m * Real.log n)) +
        C4 * (((1 - beta) ^ 2 / ((1 + delta) * Real.log n)) *
          (√((p : ℝ) * Real.log n) / nMin + Real.log n / nMin))) :=
      Real.le_sqrt_of_sq_le (by linarith [show 0 ≤ ((1 - beta) ^ 2 / (1 + delta)) *
        ((p : ℝ) / (m * Real.log n)) + C4 * (((1 - beta) ^ 2 / ((1 + delta) * Real.log n)) *
          (√((p : ℝ) * Real.log n) / nMin + Real.log n / nMin)) by positivity])
    have h2M : 2 * M ≤ M + √(M ^ 2 + ((1 - beta) ^ 2 / (1 + delta)) *
        ((p : ℝ) / (m * Real.log n)) + C4 * (((1 - beta) ^ 2 / ((1 + delta) * Real.log n)) *
          (√((p : ℝ) * Real.log n) / nMin + Real.log n / nMin))) := by linarith
    have hcoef : 4 * (1 + delta) * M ^ ((5 : ℝ) / 2) / ((1 - beta) ^ 2 * eta ^ 2) ≤
        4 * (1 + 2 * delta) * M ^ ((5 : ℝ) / 2) / ((1 - beta) ^ 2 * eta ^ 2) := by
      gcongr; linarith
    have hM5 : M ^ ((5 : ℝ) / 2) * (2 * M) = 2 * M ^ ((7 : ℝ) / 2) := by
      rw [show (5 : ℝ) / 2 = (2 : ℕ) + 1 / 2 by norm_num,
        show (7 : ℝ) / 2 = (3 : ℕ) + 1 / 2 by norm_num,
        rpow_nat_add_half_eq hM_pos.le 2, rpow_nat_add_half_eq hM_pos.le 3]; ring
    calc 8 * M ^ ((7 : ℝ) / 2) / ((1 - beta) ^ 2 * eta ^ 2) * ((1 + delta) * Real.log n)
        = (4 * (1 + delta) * M ^ ((5 : ℝ) / 2) / ((1 - beta) ^ 2 * eta ^ 2) * (2 * M)) *
            Real.log n := by
          rw [show 4 * (1 + delta) * M ^ ((5 : ℝ) / 2) / ((1 - beta) ^ 2 * eta ^ 2) * (2 * M) =
            4 * (1 + delta) * (M ^ ((5 : ℝ) / 2) * (2 * M)) / ((1 - beta) ^ 2 * eta ^ 2) by ring,
            hM5]; ring
      _ ≤ (4 * (1 + 2 * delta) * M ^ ((5 : ℝ) / 2) / ((1 - beta) ^ 2 * eta ^ 2) *
            (M + √(M ^ 2 + ((1 - beta) ^ 2 / (1 + delta)) * ((p : ℝ) / (m * Real.log n)) +
              C4 * (((1 - beta) ^ 2 / ((1 + delta) * Real.log n)) *
                (√((p : ℝ) * Real.log n) / nMin + Real.log n / nMin))))) * Real.log n := by
          gcongr
  have hE2_second_nn : 0 ≤ (C6 * (K : ℝ) ^ 2 * (1 - beta) / beta) *
      min ((1 / (beta * (M - 1) ^ 2)) * ((n : ℝ) / m) *
          (1 + Real.log p / Real.log n) * ((p : ℝ) / Real.log n))
        (((M - 1) * M ^ 2 / beta) *
          (√((p : ℝ) ^ 3 / Real.log n) + √((p : ℝ) * Real.log n)) * ((n : ℝ) / √m)) := by
    have hlogp_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
    refine mul_nonneg (by positivity) (le_min (by positivity) (by positivity))
  have hE2_first_nn : 0 ≤ (C5 * (M - 1) ^ 3 * M ^ 2 / ((1 - beta) * (1 - eta))) *
      ((p : ℝ) / Real.log n + 1) := by positivity
  have hE2_ge : M ^ 2 * (M - 1) ^ 3 / ((1 - beta) * (1 - eta)) * (8 * (p : ℝ)) ≤
      snrThresholdE2 p n K beta eta M m C5 C6 * Real.log n := by
    have hlin : (8 : ℝ) * (p : ℝ) ≤ 8 * ((p : ℝ) + Real.log n) := by linarith
    have hE2_le : (C5 * (M - 1) ^ 3 * M ^ 2 / ((1 - beta) * (1 - eta))) *
        ((p : ℝ) + Real.log n) ≤ snrThresholdE2 p n K beta eta M m C5 C6 * Real.log n := by
      rw [snrThresholdE2_def]
      have h1 : (C5 * (M - 1) ^ 3 * M ^ 2 / ((1 - beta) * (1 - eta))) *
          ((p : ℝ) / Real.log n + 1) * Real.log n =
          (C5 * (M - 1) ^ 3 * M ^ 2 / ((1 - beta) * (1 - eta))) * ((p : ℝ) + Real.log n) := by
        rw [mul_assoc, show ((p : ℝ) / Real.log n + 1) * Real.log n = (p : ℝ) + Real.log n by
          field_simp [hlog_pos.ne']]
      rw [add_mul, h1]
      linarith [mul_nonneg hE2_second_nn hlog_pos.le]
    calc M ^ 2 * (M - 1) ^ 3 / ((1 - beta) * (1 - eta)) * (8 * (p : ℝ))
        ≤ M ^ 2 * (M - 1) ^ 3 / ((1 - beta) * (1 - eta)) * (8 * ((p : ℝ) + Real.log n)) :=
          mul_le_mul_of_nonneg_left hlin (by positivity)
      _ = (8 * (M - 1) ^ 3 * M ^ 2 / ((1 - beta) * (1 - eta))) * ((p : ℝ) + Real.log n) := by ring
      _ ≤ (C5 * (M - 1) ^ 3 * M ^ 2 / ((1 - beta) * (1 - eta))) * ((p : ℝ) + Real.log n) := by
          gcongr
      _ ≤ snrThresholdE2 p n K beta eta M m C5 C6 * Real.log n := hE2_le
  have hE1_nn : 0 ≤ snrThresholdE1 p n delta beta eta M m nMin C4 * Real.log n :=
    (by positivity : 0 ≤ 8 * M ^ ((7 : ℝ) / 2) / ((1 - beta) ^ 2 * eta ^ 2) *
      ((1 + delta) * Real.log n)).trans hE1_ge
  have hE2_nn : 0 ≤ snrThresholdE2 p n K beta eta M m C5 C6 * Real.log n := by
    rw [snrThresholdE2_def]; exact mul_nonneg (add_nonneg hE2_first_nn hE2_second_nn) hlog_pos.le
  exact ⟨by linarith, by linarith⟩

/-- **Deterministic off-diagonal target lower bound on `centerSepGoodEvent`**: under the SNR
threshold `(E₁ + E₂) log n ≤ centroidSepSq μ Sigma` (with `0 ≤ C4`, `8 ≤ C5`, `0 ≤ C6`),
nonempty clusters, `0 < delta`, and `4 ≤ covRatioOpNorm Sigma`, setting
`lam = chosenDualLambda p beta M m Δ^2` yields
`((clusterFiber z l).card / 4) * beta * ‖Σ_k^{-1/2} (μ l - μ l')‖ ^ 2 ≤ blockTargetVec ...`
for every `k`, `l' ≠ l`, and `j ∈ clusterFiber z l'`. -/
theorem blockTargetVec_offDiag_ge_of_mem_centerSepGoodEvent {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ m : Fin K, (Sigma m).PosDef)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) {ω : Ω}
    (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (hne : ∀ m : Fin K, (clusterFiber z m).Nonempty) {delta beta eta C4 C5 C6 : ℝ}
    (hdelta_pos : 0 < delta)
    (hbeta_pos : 0 < beta) (hbeta_lt : beta < 1) (heta_pos : 0 < eta) (heta_lt : eta < 1)
    (hC4 : 0 ≤ C4) (hC5 : 8 ≤ C5) (hC6 : 0 ≤ C6)
    (hM_ge : (4 : ℝ) ≤ covRatioOpNorm Sigma)
    (hSNR : (snrThresholdE1 p n delta beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) (minClusterSize z) C4 +
        snrThresholdE2 p n K beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) C5 C6) * Real.log n ≤ centroidSepSq μ Sigma)
    (hω : ω ∈ centerSepGoodEvent z μ Sigma Z delta)
    (k : Fin K) {l' l : Fin K} (hll : l' ≠ l) {j : Fin n} (hj : j ∈ clusterFiber z l') :
    let lam := chosenDualLambda p beta (covRatioOpNorm Sigma) (minHarmonicClusterSize z)
      (centroidSepSq μ Sigma)
    (((clusterFiber z l).card : ℝ) / 4) * beta *
        ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 ≤
      blockTargetVec (clusterFiber z)
        (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) lam k l' l j := by
  intro lam
  set M := covRatioOpNorm Sigma
  set m := minHarmonicClusterSize z
  have hm_pos : 0 < m := minHarmonicClusterSize_pos_of_nonempty hK hne
  have hnMin_pos : 0 < minClusterSize z := minClusterSize_pos_of_nonempty hK hne
  obtain ⟨hS1, hS2⟩ := snr_bounds_of_thresholds hp hn hdelta_pos hbeta_pos hbeta_lt
    heta_pos heta_lt hM_ge hm_pos hnMin_pos hC4 hC5 hC6 hSNR
  have hmain := two_div_card_mul_blockTargetVec_ge_of_mem z μ hSigma Z hp hK hne
    hbeta_pos hbeta_lt heta_pos heta_lt hM_ge hS1 hS2 hn hdelta_pos hω lam k hll hj
  have hcl_pos : (0 : ℝ) < (clusterFiber z l).card := Nat.cast_pos.mpr (hne l).card_pos
  have hcl'_pos : (0 : ℝ) < (clusterFiber z l').card := Nat.cast_pos.mpr (hne l').card_pos
  have hharm : ((clusterFiber z l').card : ℝ)⁻¹ + ((clusterFiber z l).card : ℝ)⁻¹ ≤ 2 / m := by
    have h := add_div_mul_le_two_div_minHarmonic z hm_pos hll
    have hid : (((clusterFiber z l').card : ℝ) + ((clusterFiber z l).card : ℝ)) /
        (((clusterFiber z l').card : ℝ) * ((clusterFiber z l).card : ℝ)) =
        ((clusterFiber z l').card : ℝ)⁻¹ + ((clusterFiber z l).card : ℝ)⁻¹ := by
      field_simp [hcl_pos.ne', hcl'_pos.ne']; ring
    rwa [← hid]
  have hlam_sub : lam - (p : ℝ) = (beta / (4 * M)) * m * centroidSepSq μ Sigma := by
    simp [lam, chosenDualLambda_def, M, m]
  have hDelta_nn : 0 ≤ centroidSepSq μ Sigma := by
    have hM_pos : 0 < M := by linarith
    exact (by positivity : 0 ≤ 8 * M ^ ((7 : ℝ) / 2) / ((1 - beta) ^ 2 * eta ^ 2) *
      ((1 + delta) * Real.log n)).trans hS1
  have hM_pos : 0 < M := by linarith
  have hlam_nn : 0 ≤ lam - (p : ℝ) := by rw [hlam_sub]; positivity
  have hpen : (((clusterFiber z l').card : ℝ)⁻¹ + ((clusterFiber z l).card : ℝ)⁻¹) *
      (lam - (p : ℝ)) ≤ (beta / 2) * ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 := by
    calc (((clusterFiber z l').card : ℝ)⁻¹ + ((clusterFiber z l).card : ℝ)⁻¹) * (lam - (p : ℝ))
        ≤ (2 / m) * ((beta / (4 * M)) * m * centroidSepSq μ Sigma) := by
          rw [← hlam_sub]; exact mul_le_mul_of_nonneg_right hharm hlam_nn
      _ = (beta / 2) * (centroidSepSq μ Sigma / M) := by field_simp [hm_pos.ne', hM_pos.ne']; ring
      _ ≤ (beta / 2) * ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (centroidSepSq_div_covRatioOpNorm_le hp hK hSigma μ k hll)
            (by positivity)
  have h2div : (beta / 2) * ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 ≤
      (2 / ((clusterFiber z l).card : ℝ)) *
        blockTargetVec (clusterFiber z)
          (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) lam k l' l j := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left h2div
    (by positivity : 0 ≤ ((clusterFiber z l).card : ℝ) / 2)
  have hrhs : (((clusterFiber z l).card : ℝ) / 2) * ((2 / ((clusterFiber z l).card : ℝ)) *
      blockTargetVec (clusterFiber z)
        (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) lam k l' l j) =
      blockTargetVec (clusterFiber z)
        (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) lam k l' l j := by
    field_simp [hcl_pos.ne']
  linarith

/-- **Pointwise positivity and summed off-diagonal target lower bound on `centerSepGoodEvent`**:
for `lam = chosenDualLambda p beta M m Δ^2`, on `centerSepGoodEvent z μ Sigma Z delta`, every
off-diagonal entry `blockTargetVec ... lam k l' l j` (`l' ≠ l`, `j ∈ G_{l'}`) is strictly positive
and satisfies the Appendix A.5.3 (line 1291) block-sum lower bound
`(n_l * n_{l'} / 4) * (beta / M) * max (‖Σ_l^{-1/2}(μ_l - μ_{l'})‖^2)
(‖Σ_{l'}^{-1/2}(μ_l - μ_{l'})‖^2) ≤ ∑ j ∈ G_{l'}, blockTargetVec ... lam k l' l j`. -/
theorem blockTargetVec_pos_and_sum_ge_on_goodEvent {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ m : Fin K, (Sigma m).PosDef)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) {ω : Ω}
    (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (hne : ∀ m : Fin K, (clusterFiber z m).Nonempty) {delta beta eta C4 C5 C6 : ℝ}
    (hdelta_pos : 0 < delta)
    (hbeta_pos : 0 < beta) (hbeta_lt : beta < 1) (heta_pos : 0 < eta) (heta_lt : eta < 1)
    (hC4 : 0 ≤ C4) (hC5 : 8 ≤ C5) (hC6 : 0 ≤ C6)
    (hM_ge : (4 : ℝ) ≤ covRatioOpNorm Sigma)
    (hSNR : (snrThresholdE1 p n delta beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) (minClusterSize z) C4 +
        snrThresholdE2 p n K beta eta (covRatioOpNorm Sigma)
          (minHarmonicClusterSize z) C5 C6) * Real.log n ≤ centroidSepSq μ Sigma)
    (hω : ω ∈ centerSepGoodEvent z μ Sigma Z delta)
    (k : Fin K) {l' l : Fin K} (hll : l' ≠ l) :
    let lam := chosenDualLambda p beta (covRatioOpNorm Sigma) (minHarmonicClusterSize z)
      (centroidSepSq μ Sigma)
    (∀ j ∈ clusterFiber z l',
      0 < blockTargetVec (clusterFiber z)
        (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) lam k l' l j) ∧
    ((((clusterFiber z l).card : ℝ) * ((clusterFiber z l').card : ℝ) / 4) *
        (beta / covRatioOpNorm Sigma) *
        max (‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2)
          (‖(CFC.sqrt (Sigma l'))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2) ≤
      ∑ j ∈ clusterFiber z l',
        blockTargetVec (clusterFiber z)
          (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) lam k l' l j) := by
  intro lam
  set M := covRatioOpNorm Sigma
  set m := minHarmonicClusterSize z
  have hm_pos : 0 < m := minHarmonicClusterSize_pos_of_nonempty hK hne
  have hnMin_pos : 0 < minClusterSize z := minClusterSize_pos_of_nonempty hK hne
  obtain ⟨hS1, _⟩ := snr_bounds_of_thresholds hp hn hdelta_pos hbeta_pos hbeta_lt
    heta_pos heta_lt hM_ge hm_pos hnMin_pos hC4 hC5 hC6 hSNR
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hM_pos : 0 < M := by linarith
  have hDelta_pos : 0 < centroidSepSq μ Sigma :=
    lt_of_lt_of_le (by positivity) hS1
  have hcl_pos : (0 : ℝ) < (clusterFiber z l).card := Nat.cast_pos.mpr (hne l).card_pos
  have hDk_pos : 0 < ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 :=
    lt_of_lt_of_le (div_pos hDelta_pos hM_pos)
      (centroidSepSq_div_covRatioOpNorm_le hp hK hSigma μ k hll)
  have hpt : ∀ j ∈ clusterFiber z l',
      (((clusterFiber z l).card : ℝ) / 4) * beta *
          ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 ≤
        blockTargetVec (clusterFiber z)
          (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) lam k l' l j :=
    fun j hj ↦ blockTargetVec_offDiag_ge_of_mem_centerSepGoodEvent z μ hSigma Z hp hn hK hne
      hdelta_pos hbeta_pos hbeta_lt heta_pos heta_lt hC4 hC5 hC6 hM_ge hSNR hω k hll hj
  refine ⟨fun j hj ↦ lt_of_lt_of_le (by positivity) (hpt j hj), ?_⟩
  have hsum : (((clusterFiber z l).card : ℝ) * ((clusterFiber z l').card : ℝ) / 4) * beta *
      ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 ≤
      ∑ j ∈ clusterFiber z l',
        blockTargetVec (clusterFiber z)
          (fun m ↦ laSimMatrix (Sigma m) (gmmSample z μ Sigma Z ω)) lam k l' l j := by
    calc (((clusterFiber z l).card : ℝ) * ((clusterFiber z l').card : ℝ) / 4) * beta *
            ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2
        = ∑ _j ∈ clusterFiber z l', (((clusterFiber z l).card : ℝ) / 4) * beta *
            ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun j hj ↦ hpt j hj
  have htrans := max_centroid_norm_sq_div_covRatioOpNorm_le hp hK hSigma μ k l' l
  calc (((clusterFiber z l).card : ℝ) * ((clusterFiber z l').card : ℝ) / 4) * (beta / M) *
          max (‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2)
            (‖(CFC.sqrt (Sigma l'))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2)
      = (((clusterFiber z l).card : ℝ) * ((clusterFiber z l').card : ℝ) / 4) * beta *
          (max (‖(CFC.sqrt (Sigma l))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2)
            (‖(CFC.sqrt (Sigma l'))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2) / M) := by ring
    _ ≤ (((clusterFiber z l).card : ℝ) * ((clusterFiber z l').card : ℝ) / 4) * beta *
          ‖(CFC.sqrt (Sigma k))⁻¹.toEuclideanLin (μ l - μ l')‖ ^ 2 :=
        mul_le_mul_of_nonneg_left htrans (by positivity)
    _ ≤ _ := hsum

end RepairedCenterSeparation

end Papers.arxiv_2209_15097

end

