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

public import Papers.arxiv_2209_15097.GaussianBilinear
public import Papers.arxiv_2209_15097.Model

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Heterogeneous GMM Sample Setup and Covariance Matrix Separation Bound

Heterogeneous Gaussian mixture model (GMM) generative setup, exact within-block likelihood
difference expansion, and repaired high-probability covariance separation bound (`lem:sepa2`) for
*Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data* (Yubo Zhuang,
Xiaohui Chen, Yun Yang, `arXiv:2209.15097v1`), formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Heterogeneous GMM sample setup**: `gmmSample` and `measurable_gmmSample` on canonical
   `ProbabilityTheory.clusterFiber`.
2. **Exact within-block likelihood difference expansion**: `withinBlockSimDiff`, `relCovDiff`,
   `isHermitian_relCovDiff`, `one_add_relCovDiff_posDef`, `one_add_eigenvalue_relCovDiff_pos`,
   `withinBlockSimDiff_gmmSample_eq`, and `sum_eigenvalues_sub_log_one_add_eq`.
3. **Repaired covariance separation bound (`lem:sepa2`)**:
   `covSepGoodEvent`, `withinBlockSimDiff_ge_of_mem_covSepGoodEvent`,
   `measureReal_covSepGoodEvent_ge`, `withinBlockSimDiff_ge_on_goodEvent`, and
   `lem_sepa2_repaired`.

## Source correspondence

- `MAIN.tex`, Section 2 (`\label{eqn:gmm}`):
  `ProbabilityTheory.clusterFiber`, `gmmSample`.
- `MAIN.tex`, Appendix A.5.3 (`\label{lem:sepa2}`, lines
  1203–1214 and 1312–1331): `withinBlockSimDiff`, `relCovDiff`, `withinBlockSimDiff_gmmSample_eq`,
  `withinBlockSimDiff_ge_on_goodEvent`, `lem_sepa2_repaired`.

## Formalization notes

- In `arXiv:2209.15097v1` (`MAIN.tex` lines 1203–1214 and 1312–1331, `\label{lem:sepa2}`), the
  statement omits the cluster-size balance assumption (such as `n / (2 * K) ≤ |G_l|`), positivity
  bounds `0 < p`, `0 < K`, `2 ≤ n`, and the upper bound `C < 1` on the separation constant
  (required because `min (D_{(k,l)}, D_{(l,k)}) ≤ 1` for `K ≥ 2`), and the proof sketch (lines
  1326–1330) drops the cluster-size factor `n_l = |G_l|` from the right-hand side of the
  within-block likelihood difference expansion. `withinBlockSimDiff_gmmSample_eq` and
  `lem_sepa2_repaired` formalize the exact identity and the repaired high-probability separation
  bound.
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped BigOperators MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2209_15097

/-! ### 1. Heterogeneous GMM Sample Setup -/

section GMMSampleSetup

/-- Heterogeneous Gaussian mixture sample `X_i = μ_{z(i)} + Σ_{z(i)}^{1/2} Z_i` in
`EuclideanSpace ℝ (Fin p)` for label map `z : Fin n → Fin K`, cluster means `μ`, cluster
covariances `Sigma`, and standard Gaussian latent vectors `Z`. -/
def gmmSample {Ω : Type*} {n p K : ℕ} (z : Fin n → Fin K)
    (μ : Fin K → EuclideanSpace ℝ (Fin p)) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) (i : Fin n) :
    EuclideanSpace ℝ (Fin p) :=
  μ (z i) + (CFC.sqrt (Sigma (z i))).toEuclideanLin (Z i ω)

/-- Definitional unfolding of `gmmSample`. -/
lemma gmmSample_def {Ω : Type*} {n p K : ℕ} (z : Fin n → Fin K)
    (μ : Fin K → EuclideanSpace ℝ (Fin p)) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) :
    gmmSample z μ Sigma Z =
      fun ω i ↦ μ (z i) + (CFC.sqrt (Sigma (z i))).toEuclideanLin (Z i ω) := by rfl

/-- Pointwise evaluation of `gmmSample`. -/
@[grind =]
lemma gmmSample_apply {Ω : Type*} {n p K : ℕ} (z : Fin n → Fin K)
    (μ : Fin K → EuclideanSpace ℝ (Fin p)) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) (i : Fin n) :
    gmmSample z μ Sigma Z ω i =
      μ (z i) + (CFC.sqrt (Sigma (z i))).toEuclideanLin (Z i ω) := by rfl

/-- Coordinatewise measurability of `gmmSample z μ Sigma Z · i` whenever `Z i` is measurable. -/
theorem measurable_gmmSample_coord {Ω : Type*} [MeasurableSpace Ω] {n p K : ℕ}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} {i : Fin n} (hZi : Measurable (Z i)) :
    Measurable fun ω ↦ gmmSample z μ Sigma Z ω i := by
  simp only [gmmSample_apply]
  exact measurable_const.add
    ((CFC.sqrt (Sigma (z i))).toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp hZi)

/-- Measurability of the full sample map `gmmSample z μ Sigma Z` whenever every latent vector
`Z i` is measurable. -/
theorem measurable_gmmSample {Ω : Type*} [MeasurableSpace Ω] {n p K : ℕ}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hZ : ∀ i, Measurable (Z i)) :
    Measurable (gmmSample z μ Sigma Z) :=
  measurable_pi_iff.mpr fun i ↦ measurable_gmmSample_coord z μ Sigma (hZ i)

end GMMSampleSetup

/-! ### 2. Exact Within-Block Likelihood Difference Expansion -/

section WithinBlockExpansion

/-- Within-block likelihood similarity difference `[A_{l, G_l G_l} 1_{G_l}]_j -
[A_{k, G_l G_l} 1_{G_l}]_j` for label map `z`, covariances `Sigma`, sample `X`, clusters `k, l`,
and index `j`. -/
def withinBlockSimDiff {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (k l : Fin K) (j : Fin n) : ℝ :=
  (∑ t ∈ clusterFiber z l, laSimMatrix (Sigma l) X j t) -
    (∑ t ∈ clusterFiber z l, laSimMatrix (Sigma k) X j t)

/-- Definitional unfolding of `withinBlockSimDiff`. -/
lemma withinBlockSimDiff_def {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (k l : Fin K) (j : Fin n) :
    withinBlockSimDiff z Sigma X k l j =
      (∑ t ∈ clusterFiber z l, laSimMatrix (Sigma l) X j t) -
        (∑ t ∈ clusterFiber z l, laSimMatrix (Sigma k) X j t) := by rfl

/-- Pointwise evaluation of `withinBlockSimDiff`. -/
@[grind =]
lemma withinBlockSimDiff_apply {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (k l : Fin K) (j : Fin n) :
    withinBlockSimDiff z Sigma X k l j =
      (∑ t ∈ clusterFiber z l, laSimMatrix (Sigma l) X j t) -
        (∑ t ∈ clusterFiber z l, laSimMatrix (Sigma k) X j t) := by rfl

/-- Relative covariance difference matrix `Σ_l^{1/2} Σ_k^{-1} Σ_l^{1/2} - I_p`. -/
@[expose] def relCovDiff {p : ℕ} (Sigma_k Sigma_l : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  CFC.sqrt Sigma_l * Sigma_k⁻¹ * CFC.sqrt Sigma_l - 1

/-- Definitional unfolding of `relCovDiff`. -/
lemma relCovDiff_def {p : ℕ} (Sigma_k Sigma_l : Matrix (Fin p) (Fin p) ℝ) :
    relCovDiff Sigma_k Sigma_l =
      CFC.sqrt Sigma_l * Sigma_k⁻¹ * CFC.sqrt Sigma_l - 1 := by rfl

/-- Entrywise evaluation of `relCovDiff`. -/
@[grind =]
lemma relCovDiff_apply {p : ℕ} (Sigma_k Sigma_l : Matrix (Fin p) (Fin p) ℝ) (a b : Fin p) :
    relCovDiff Sigma_k Sigma_l a b =
      (CFC.sqrt Sigma_l * Sigma_k⁻¹ * CFC.sqrt Sigma_l - 1) a b := by rfl

/-- `relCovDiff Sigma_k Sigma_l` is Hermitian whenever `Sigma_k` is positive definite. -/
theorem isHermitian_relCovDiff {p : ℕ} {Sigma_k Sigma_l : Matrix (Fin p) (Fin p) ℝ}
    (hSk : Sigma_k.PosDef) : (relCovDiff Sigma_k Sigma_l).IsHermitian :=
  (isHermitian_sqrt_mul_mul_sqrt Sigma_l hSk.inv.isHermitian).sub isHermitian_one

/-- `1 + relCovDiff Sigma_k Sigma_l` is positive definite for positive-definite `Sigma_k` and
`Sigma_l`. -/
theorem one_add_relCovDiff_posDef {p : ℕ} {Sigma_k Sigma_l : Matrix (Fin p) (Fin p) ℝ}
    (hSk : Sigma_k.PosDef) (hSl : Sigma_l.PosDef) :
    (1 + relCovDiff Sigma_k Sigma_l).PosDef := by
  have h1 : 1 + relCovDiff Sigma_k Sigma_l = CFC.sqrt Sigma_l * Sigma_k⁻¹ * CFC.sqrt Sigma_l := by
    rw [relCovDiff_def]; abel
  rw [h1]
  have hR_unit : IsUnit (CFC.sqrt Sigma_l) := hSl.isStrictlyPositive.isUnit_cfcSqrt Sigma_l
  have hR_star : star (CFC.sqrt Sigma_l) = CFC.sqrt Sigma_l := (CFC.sqrt_nonneg Sigma_l).star_eq
  nth_rewrite 1 [← hR_star]
  exact hR_unit.posDef_star_left_conjugate_iff.mpr hSk.inv

/-- Every eigenvalue `λ_i` of `relCovDiff Sigma_k Sigma_l` satisfies `0 < 1 + λ_i` when
`Sigma_k` and `Sigma_l` are positive definite. -/
theorem one_add_eigenvalue_relCovDiff_pos {p : ℕ} {Sigma_k Sigma_l : Matrix (Fin p) (Fin p) ℝ}
    (hSk : Sigma_k.PosDef) (hSl : Sigma_l.PosDef)
    (hB : (relCovDiff Sigma_k Sigma_l).IsHermitian) (i : Fin p) :
    0 < 1 + hB.eigenvalues i := by
  have hpos := (hB.posDef_one_sub_smul_iff (-1)).mp
    (by simpa [sub_eq_add_neg] using one_add_relCovDiff_posDef hSk hSl)
  linarith [hpos i]

private lemma log_det_sub_log_det_eq_neg_sum_log {p : ℕ}
    {Sigma_k Sigma_l : Matrix (Fin p) (Fin p) ℝ} (hSk : Sigma_k.PosDef) (hSl : Sigma_l.PosDef)
    (hB : (relCovDiff Sigma_k Sigma_l).IsHermitian) :
    Real.log Sigma_k.det - Real.log Sigma_l.det =
      -∑ i : Fin p, Real.log (1 + hB.eigenvalues i) := by
  have h1 : 1 + relCovDiff Sigma_k Sigma_l = 1 - (-1 : ℝ) • relCovDiff Sigma_k Sigma_l := by
    simp [sub_eq_add_neg]
  have h2 : 1 + relCovDiff Sigma_k Sigma_l = CFC.sqrt Sigma_l * Sigma_k⁻¹ * CFC.sqrt Sigma_l := by
    rw [relCovDiff_def]; abel
  have hdet_eig : (1 + relCovDiff Sigma_k Sigma_l).det = ∏ i : Fin p, (1 + hB.eigenvalues i) := by
    rw [h1, hB.det_one_sub_smul (-1)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; simp [neg_mul]
  have hdet_cov : (1 + relCovDiff Sigma_k Sigma_l).det = Sigma_l.det * Sigma_k.det⁻¹ := by
    rw [h2, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    calc (CFC.sqrt Sigma_l).det * Sigma_k.det⁻¹ * (CFC.sqrt Sigma_l).det
        = ((CFC.sqrt Sigma_l).det * (CFC.sqrt Sigma_l).det) * Sigma_k.det⁻¹ := by ring
      _ = (CFC.sqrt Sigma_l * CFC.sqrt Sigma_l).det * Sigma_k.det⁻¹ := by rw [Matrix.det_mul]
      _ = Sigma_l.det * Sigma_k.det⁻¹ := by
          rw [CFC.sqrt_mul_sqrt_self Sigma_l hSl.posSemidef.nonneg]
  have hlog_cov : Real.log (Sigma_l.det * Sigma_k.det⁻¹) =
      Real.log Sigma_l.det - Real.log Sigma_k.det := by
    rw [Real.log_mul hSl.det_pos.ne' (inv_ne_zero hSk.det_pos.ne'), Real.log_inv]; ring
  have hlog_eig : Real.log (∏ i : Fin p, (1 + hB.eigenvalues i)) =
      ∑ i : Fin p, Real.log (1 + hB.eigenvalues i) :=
    Real.log_prod fun i _ ↦ (one_add_eigenvalue_relCovDiff_pos hSk hSl hB i).ne'
  have hlog_eq : ∑ i : Fin p, Real.log (1 + hB.eigenvalues i) =
      Real.log Sigma_l.det - Real.log Sigma_k.det := by
    rw [← hlog_eig, ← hdet_eig, hdet_cov, hlog_cov]
  linarith

lemma sqrt_mul_inv_mul_sqrt_self {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) : CFC.sqrt S * S⁻¹ * CFC.sqrt S = 1 := by
  have hmul : (CFC.sqrt S).det * (CFC.sqrt S).det = S.det := by
    rw [← Matrix.det_mul, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
  have hdet : IsUnit (CFC.sqrt S).det :=
    isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (hmul ▸ hS.det_pos.ne'))
  have hinv : S⁻¹ = (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
    exact Matrix.mul_inv_rev (CFC.sqrt S) (CFC.sqrt S)
  calc CFC.sqrt S * S⁻¹ * CFC.sqrt S
      = (CFC.sqrt S * (CFC.sqrt S)⁻¹) * ((CFC.sqrt S)⁻¹ * CFC.sqrt S) := by
        rw [hinv]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

private lemma laSimMatrix_sub_laSimMatrix_gmm {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (μ : Fin K → EuclideanSpace ℝ (Fin p)) {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
    {k l : Fin K} (hSk : (Sigma k).PosDef) (hSl : (Sigma l).PosDef)
    (hB : (relCovDiff (Sigma k) (Sigma l)).IsHermitian)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) {j t : Fin n}
    (hj : j ∈ clusterFiber z l) (ht : t ∈ clusterFiber z l) :
    laSimMatrix (Sigma l) (gmmSample z μ Sigma Z ω) j t -
        laSimMatrix (Sigma k) (gmmSample z μ Sigma Z ω) j t =
      (-∑ i : Fin p, Real.log (1 + hB.eigenvalues i)) +
        (1 / 2 : ℝ) * ⟪Z j ω - Z t ω,
          (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z j ω - Z t ω)⟫ := by
  set X := gmmSample z μ Sigma Z ω
  have hsim (S : Matrix (Fin p) (Fin p) ℝ) (hS : S.PosDef) :
      laSimMatrix S X j t =
        -Real.log S.det - (1 / 2 : ℝ) * mahalanobisInner S⁻¹ (X j - X t) (X j - X t) := by
    rw [laSimMatrix_apply, mahalanobisInner_sub_self hS.inv.isHermitian (X j) (X t)]; ring
  have hdiff : X j - X t = (CFC.sqrt (Sigma l)).toEuclideanLin (Z j ω - Z t ω) := by
    simp only [X, gmmSample_apply, (mem_clusterFiber_iff z l j).mp hj,
      (mem_clusterFiber_iff z l t).mp ht, map_sub]
    abel
  set u := Z j ω - Z t ω
  have hmk : mahalanobisInner (Sigma k)⁻¹ (X j - X t) (X j - X t) =
      ⟪u, (CFC.sqrt (Sigma l) * (Sigma k)⁻¹ * CFC.sqrt (Sigma l)).toEuclideanLin u⟫ := by
    rw [hdiff, mahalanobisInner_apply]
    simpa only [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
      Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin (Sigma l) (Sigma k)⁻¹ u
  have hml : mahalanobisInner (Sigma l)⁻¹ (X j - X t) (X j - X t) =
      ⟪u, (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin u⟫ := by
    rw [hdiff, mahalanobisInner_apply]
    have h1 := Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin (Sigma l) (Sigma l)⁻¹ u
    simp only [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      sqrt_mul_inv_mul_sqrt_self hSl] at h1
    exact h1
  have hquad : mahalanobisInner (Sigma k)⁻¹ (X j - X t) (X j - X t) -
      mahalanobisInner (Sigma l)⁻¹ (X j - X t) (X j - X t) =
      ⟪u, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin u⟫ := by
    have hsub : (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin u =
        (CFC.sqrt (Sigma l) * (Sigma k)⁻¹ * CFC.sqrt (Sigma l)).toEuclideanLin u -
          (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin u := by
      rw [relCovDiff_def, map_sub Matrix.toEuclideanLin, LinearMap.sub_apply]
    rw [hmk, hml, hsub, inner_sub_right]
  rw [hsim (Sigma l) hSl, hsim (Sigma k) hSk]
  have hlog := log_det_sub_log_det_eq_neg_sum_log hSk hSl hB
  linarith

private lemma inner_toEuclideanLin_sub_self {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsHermitian) (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪u - v, B.toEuclideanLin (u - v)⟫ =
      ⟪u, B.toEuclideanLin u⟫ - 2 * ⟪v, B.toEuclideanLin u⟫ + ⟪v, B.toEuclideanLin v⟫ := by
  have hcomm : ⟪u, B.toEuclideanLin v⟫ = ⟪v, B.toEuclideanLin u⟫ :=
    mahalanobisInner_comm hB u v
  simp only [map_sub, inner_sub_left, inner_sub_right]
  linarith

/-- Exact algebraic expansion of `withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j`
for positive-definite covariances `Sigma k` and `Sigma l` and `j ∈ clusterFiber z l`. -/
theorem withinBlockSimDiff_gmmSample_eq {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (μ : Fin K → EuclideanSpace ℝ (Fin p)) {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
    {k l : Fin K} (hSk : (Sigma k).PosDef) (hSl : (Sigma l).PosDef)
    (hB : (relCovDiff (Sigma k) (Sigma l)).IsHermitian)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) {j : Fin n}
    (hj : j ∈ clusterFiber z l) :
    withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j =
      ((clusterFiber z l).card : ℝ) *
          (∑ i : Fin p, (hB.eigenvalues i - Real.log (1 + hB.eigenvalues i))) +
        (((clusterFiber z l).card : ℝ) / 2) *
          (⟪Z j ω, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z j ω)⟫ -
            (relCovDiff (Sigma k) (Sigma l)).trace) -
        ((clusterFiber z l).card : ℝ) *
          ⟪clusterSampleMean (clusterFiber z l) Z ω,
            (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z j ω)⟫ +
        (((clusterFiber z l).card : ℝ) / 2) *
          (((clusterFiber z l).card : ℝ)⁻¹ *
              (∑ t ∈ clusterFiber z l,
                ⟪Z t ω, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z t ω)⟫) -
            (relCovDiff (Sigma k) (Sigma l)).trace) := by
  set G := clusterFiber z l
  set B := relCovDiff (Sigma k) (Sigma l)
  have hcard_ne : (G.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨j, hj⟩).ne'
  rw [withinBlockSimDiff_apply, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun t ht ↦ by
    rw [laSimMatrix_sub_laSimMatrix_gmm z μ hSk hSl hB Z ω hj ht,
      inner_toEuclideanLin_sub_self hB (Z j ω) (Z t ω)]]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, ← Finset.mul_sum]
  have hsumZ : ∑ t ∈ G, Z t ω = (G.card : ℝ) • clusterSampleMean G Z ω := by
    rw [clusterSampleMean_def, ← mul_smul, mul_inv_cancel₀ hcard_ne, one_smul]
  have htr : B.trace = ∑ i : Fin p, hB.eigenvalues i := hB.trace_eq_sum_eigenvalues
  rw [← sum_inner, hsumZ, real_inner_smul_left, htr]
  field_simp [hcard_ne]
  ring

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_eq_sup'_abs_eigenvalues {p : ℕ} (hp : 0 < p)
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsHermitian) :
    ‖B‖ = Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ |hB.eigenvalues i| := by
  rw [hB.l2_opNorm_eq_norm_eigenvalues]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _)
    (Finset.le_sup' (fun i ↦ |hB.eigenvalues i|) (Finset.mem_univ ⟨0, hp⟩)))).mpr fun i ↦ ?_)
    (Finset.sup'_le _ _ fun i _ ↦ ?_)
  · rw [Real.norm_eq_abs]
    exact Finset.le_sup' (fun j ↦ |hB.eigenvalues j|) (Finset.mem_univ i)
  · rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm hB.eigenvalues i

open scoped Matrix.Norms.L2Operator in
/-- Spectral KL-divergence sum identity:
`∑ i, (λ_i - log (1 + λ_i)) = p * ‖relCovDiff Sigma_k Sigma_l‖ * klDivEigRatio Sigma_k Sigma_l`. -/
theorem sum_eigenvalues_sub_log_one_add_eq {p : ℕ}
    {Sigma_k Sigma_l : Matrix (Fin p) (Fin p) ℝ}
    (hB : (relCovDiff Sigma_k Sigma_l).IsHermitian) :
    ∑ i : Fin p, (hB.eigenvalues i - Real.log (1 + hB.eigenvalues i)) =
      (p : ℝ) * ‖relCovDiff Sigma_k Sigma_l‖ * klDivEigRatio Sigma_k Sigma_l := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · set m := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ |hB.eigenvalues i|
    have hm_eq : ‖relCovDiff Sigma_k Sigma_l‖ = m := l2_opNorm_eq_sup'_abs_eigenvalues hp hB
    have hkl : klDivEigRatio Sigma_k Sigma_l = if m = 0 then 0 else
        (∑ i : Fin p, (hB.eigenvalues i - Real.log (1 + hB.eigenvalues i))) / ((p : ℝ) * m) := by
      rw [klDivEigRatio_def]
      change (if h : (relCovDiff Sigma_k Sigma_l).IsHermitian then _ else 0) = _
      rw [dite_eq_left hB, dite_eq_left hp]
      rfl
    rw [hm_eq, hkl]
    by_cases hm0 : m = 0
    · simp only [hm0, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi0 : |hB.eigenvalues i| = 0 := le_antisymm
        ((Finset.le_sup' (fun j ↦ |hB.eigenvalues j|) (Finset.mem_univ i)).trans_eq hm0)
        (abs_nonneg _)
      rw [abs_eq_zero.mp hi0, add_zero, Real.log_one, sub_zero]
    · rw [ite_eq_right hm0]
      have hden : (p : ℝ) * m ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') hm0
      exact (mul_div_cancel₀ _ hden).symm

end WithinBlockExpansion

/-! ### 3. Repaired Covariance-Separation Bound (`lem:sepa2`) -/

section CovarianceSeparationBound

open scoped Matrix.Norms.L2Operator

lemma abs_trace_le_mul_l2_opNorm {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsHermitian) : |B.trace| ≤ (p : ℝ) * ‖B‖ := by
  rw [hB.trace_eq_sum_eigenvalues]
  calc |∑ i : Fin p, hB.eigenvalues i|
      ≤ ∑ i : Fin p, |hB.eigenvalues i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin p, ‖B‖ :=
        Finset.sum_le_sum fun i _ ↦ hB.abs_eigenvalues_le_l2_opNorm i
    _ = (p : ℝ) * ‖B‖ := by simp [Finset.sum_const, nsmul_eq_mul]

lemma trace_mul_self_le_mul_l2_opNorm_sq {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsHermitian) : (B * B).trace ≤ (p : ℝ) * ‖B‖ ^ 2 := by
  rw [hB.trace_mul_self_eq_sum_eigenvalues_sq]
  calc ∑ i : Fin p, hB.eigenvalues i ^ 2
      = ∑ i : Fin p, |hB.eigenvalues i| ^ 2 := by simp [sq_abs]
    _ ≤ ∑ _i : Fin p, ‖B‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (abs_nonneg _) (hB.abs_eigenvalues_le_l2_opNorm i) 2
    _ = (p : ℝ) * ‖B‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Pairwise concentration predicate for `(k, j)` with `k ≠ z j`, bounding the quadratic,
sample-mean bilinear, and within-cluster Wishart fluctuations of the latent Gaussian vectors. -/
@[expose] def covSepPairGood {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (k : Fin K) (j : Fin n) (ω : Ω) : Prop :=
  let B := relCovDiff (Sigma k) (Sigma (z j))
  let c := ((clusterFiber z (z j)).card : ℝ)
  let t := 2 * Real.log n
  |⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace| ≤
    2 * √((B * B).trace * t) + 2 * ‖B‖ * t ∧
  |⟪clusterSampleMean (clusterFiber z (z j)) Z ω, B.toEuclideanLin (Z j ω)⟫| ≤
    c⁻¹ * |B.trace| + c⁻¹ * (2 * √((B * B).trace * t) + 2 * ‖B‖ * t) +
      (√(2 * (c⁻¹ * (B * B).trace) * t) + √(c⁻¹) * ‖B‖ * t) ∧
  |(∑ s ∈ clusterFiber z (z j), ⟪Z s ω, B.toEuclideanLin (Z s ω)⟫) - c * B.trace| ≤
    2 * √(c * (B * B).trace * t) + 2 * ‖B‖ * t

/-- Definitional unfolding of `covSepPairGood`. -/
lemma covSepPairGood_def {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (k : Fin K) (j : Fin n) (ω : Ω) :
    covSepPairGood z Sigma Z k j ω =
      (let B := relCovDiff (Sigma k) (Sigma (z j))
      let c := ((clusterFiber z (z j)).card : ℝ)
      let t := 2 * Real.log n
      |⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace| ≤
        2 * √((B * B).trace * t) + 2 * ‖B‖ * t ∧
      |⟪clusterSampleMean (clusterFiber z (z j)) Z ω, B.toEuclideanLin (Z j ω)⟫| ≤
        c⁻¹ * |B.trace| + c⁻¹ * (2 * √((B * B).trace * t) + 2 * ‖B‖ * t) +
          (√(2 * (c⁻¹ * (B * B).trace) * t) + √(c⁻¹) * ‖B‖ * t) ∧
      |(∑ s ∈ clusterFiber z (z j), ⟪Z s ω, B.toEuclideanLin (Z s ω)⟫) - c * B.trace| ≤
        2 * √(c * (B * B).trace * t) + 2 * ‖B‖ * t) := by rfl

/-- High-probability event controlling the quadratic, sample-mean bilinear, and within-cluster
Wishart fluctuations of the latent standard Gaussian vectors across all pairs `(k, j)` with
`k ≠ z j`. -/
@[expose] def covSepGoodEvent {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) : Set Ω :=
  {ω | ∀ k : Fin K, ∀ j : Fin n, k ≠ z j → covSepPairGood z Sigma Z k j ω}

/-- Definitional unfolding of `covSepGoodEvent`. -/
lemma covSepGoodEvent_def {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) :
    covSepGoodEvent z Sigma Z =
      {ω | ∀ k : Fin K, ∀ j : Fin n, k ≠ z j → covSepPairGood z Sigma Z k j ω} := by rfl

/-- Membership characterization for `covSepGoodEvent`. -/
@[grind =]
lemma mem_covSepGoodEvent_iff {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    ω ∈ covSepGoodEvent z Sigma Z ↔
      ∀ k : Fin K, ∀ j : Fin n, k ≠ z j → covSepPairGood z Sigma Z k j ω := Iff.rfl

private lemma measureReal_badPair_le {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ} {P : Measure Ω}
    (z : Fin n → Fin K) {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
    (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    (hn : 2 ≤ n) (k : Fin K) (j : Fin n) :
    P.real {ω | ¬ (k ≠ z j → covSepPairGood z Sigma Z k j ω)} ≤
      8 * Real.exp (-(2 * Real.log n)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  by_cases hne : k = z j
  · subst hne
    simp [mul_nonneg (by positivity : (0 : ℝ) ≤ 8) (Real.exp_pos _).le]
  · set B := relCovDiff (Sigma k) (Sigma (z j))
    have hB : B.IsHermitian := isHermitian_relCovDiff (hSigma k)
    set c := ((clusterFiber z (z j)).card : ℝ)
    set t := 2 * Real.log n
    have ht : 0 ≤ t := mul_nonneg zero_le_two
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
    have h1 : P.real {ω | 2 * √((B * B).trace * t) + 2 * ‖B‖ * t <
        |⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace|} ≤ 2 * Real.exp (-t) := by
      have hq := ((hZ j).hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian
        hB).measureReal_abs_gt_quantile_le ht
      have htr_nn : 0 ≤ Matrix.trace (B * B) := by
        rw [hB.trace_mul_self_eq_sum_eigenvalues_sq]
        exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hsqrt : √(2 * (((2 : ℝ≥0) * Real.toNNReal (B * B).trace : ℝ≥0) : ℝ) * t) =
          2 * √((B * B).trace * t) := by
        push_cast
        rw [Real.coe_toNNReal _ htr_nn,
          show 2 * (2 * (B * B).trace) * t = 2 ^ 2 * ((B * B).trace * t) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
      rw [hsqrt] at hq; push_cast at hq; exact hq
    have h2 : P.real {ω | c⁻¹ * |B.trace| + c⁻¹ * (2 * √((B * B).trace * t) + 2 * ‖B‖ * t) +
        (√(2 * (c⁻¹ * (B * B).trace) * t) + √(c⁻¹) * ‖B‖ * t) <
        |⟪clusterSampleMean (clusterFiber z (z j)) Z ω, B.toEuclideanLin (Z j ω)⟫|} ≤
        4 * Real.exp (-t) := by
      have hq := measureReal_abs_inner_clusterSampleMean_gt_le hindep hZ
        (Matrix.PosDef.one : (1 : Matrix (Fin p) (Fin p) ℝ).PosDef).posSemidef hB
        (clusterFiber z (z j)) j ht
      simpa only [CFC.sqrt_one, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
        Matrix.one_mul] using hq
    have h3 : P.real {ω | 2 * √(c * (B * B).trace * t) + 2 * ‖B‖ * t <
        |(∑ s ∈ clusterFiber z (z j), ⟪Z s ω, B.toEuclideanLin (Z s ω)⟫) - c * B.trace|} ≤
        2 * Real.exp (-t) := by
      have hq := measureReal_abs_sum_inner_sub_trace_gt_le hindep hZ
        (Matrix.PosDef.one : (1 : Matrix (Fin p) (Fin p) ℝ).PosDef).posSemidef hB
        (clusterFiber z (z j)) ht
      simpa only [CFC.sqrt_one, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
        Matrix.one_mul] using hq
    have hsub : {ω | ¬ (k ≠ z j → covSepPairGood z Sigma Z k j ω)} ⊆
        {ω | 2 * √((B * B).trace * t) + 2 * ‖B‖ * t <
          |⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace|} ∪
        ({ω | c⁻¹ * |B.trace| + c⁻¹ * (2 * √((B * B).trace * t) + 2 * ‖B‖ * t) +
          (√(2 * (c⁻¹ * (B * B).trace) * t) + √(c⁻¹) * ‖B‖ * t) <
          |⟪clusterSampleMean (clusterFiber z (z j)) Z ω, B.toEuclideanLin (Z j ω)⟫|} ∪
        {ω | 2 * √(c * (B * B).trace * t) + 2 * ‖B‖ * t <
          |(∑ s ∈ clusterFiber z (z j), ⟪Z s ω, B.toEuclideanLin (Z s ω)⟫) - c * B.trace|}) := by
      intro ω hω
      simp only [covSepPairGood, Set.mem_ofPred_eq, Set.mem_union, not_imp, not_and,
        not_le] at hω ⊢
      obtain ⟨_, hc⟩ := hω
      by_cases h1lt : 2 * √((B * B).trace * t) + 2 * ‖B‖ * t <
          |⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace|
      · exact Or.inl h1lt
      · by_cases h2lt : c⁻¹ * |B.trace| + c⁻¹ * (2 * √((B * B).trace * t) + 2 * ‖B‖ * t) +
            (√(2 * (c⁻¹ * (B * B).trace) * t) + √(c⁻¹) * ‖B‖ * t) <
            |⟪clusterSampleMean (clusterFiber z (z j)) Z ω, B.toEuclideanLin (Z j ω)⟫|
        · exact Or.inr (Or.inl h2lt)
        · exact Or.inr (Or.inr (hc (not_lt.mp h1lt) (not_lt.mp h2lt)))
    calc P.real _
        ≤ P.real ({ω | 2 * √((B * B).trace * t) + 2 * ‖B‖ * t <
              |⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace|} ∪
            ({ω | c⁻¹ * |B.trace| + c⁻¹ * (2 * √((B * B).trace * t) + 2 * ‖B‖ * t) +
              (√(2 * (c⁻¹ * (B * B).trace) * t) + √(c⁻¹) * ‖B‖ * t) <
              |⟪clusterSampleMean (clusterFiber z (z j)) Z ω, B.toEuclideanLin (Z j ω)⟫|} ∪
            {ω | 2 * √(c * (B * B).trace * t) + 2 * ‖B‖ * t <
              |(∑ s ∈ clusterFiber z (z j), ⟪Z s ω, B.toEuclideanLin (Z s ω)⟫) - c * B.trace|})) :=
          measureReal_mono hsub
      _ ≤ P.real {ω | 2 * √((B * B).trace * t) + 2 * ‖B‖ * t <
              |⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace|} +
            (P.real {ω | c⁻¹ * |B.trace| + c⁻¹ * (2 * √((B * B).trace * t) + 2 * ‖B‖ * t) +
              (√(2 * (c⁻¹ * (B * B).trace) * t) + √(c⁻¹) * ‖B‖ * t) <
              |⟪clusterSampleMean (clusterFiber z (z j)) Z ω, B.toEuclideanLin (Z j ω)⟫|} +
            P.real {ω | 2 * √(c * (B * B).trace * t) + 2 * ‖B‖ * t <
              |(∑ s ∈ clusterFiber z (z j), ⟪Z s ω, B.toEuclideanLin (Z s ω)⟫) - c * B.trace|}) :=
          (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
      _ ≤ 2 * Real.exp (-t) + (4 * Real.exp (-t) + 2 * Real.exp (-t)) :=
          add_le_add h1 (add_le_add h2 h3)
      _ = 8 * Real.exp (-(2 * Real.log n)) := by ring

/-- High-probability measure lower bound for `covSepGoodEvent`: for `2 ≤ n`,
`1 - 8 * K / n ≤ P.real (covSepGoodEvent z Sigma Z)`. -/
theorem measureReal_covSepGoodEvent_ge {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K) {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
    (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P) (hn : 2 ≤ n) :
    1 - 8 * (K : ℝ) / n ≤ P.real (covSepGoodEvent z Sigma Z) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hexp_eq : Real.exp (-(2 * Real.log n)) = (n : ℝ) ^ (-2 : ℝ) := by
    rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
  have hcompl_sub : (covSepGoodEvent z Sigma Z)ᶜ ⊆
      ⋃ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin n)),
        {ω | ¬ (q.1 ≠ z q.2 → covSepPairGood z Sigma Z q.1 q.2 ω)} := by
    intro ω hω
    simp only [Set.mem_compl_iff, mem_covSepGoodEvent_iff, not_forall, Set.mem_iUnion,
      Finset.mem_product, Finset.mem_univ, and_self, exists_true_left, Prod.exists] at hω ⊢
    exact hω
  have hunion : P.real (covSepGoodEvent z Sigma Z)ᶜ ≤ 8 * (K : ℝ) / n := by
    calc P.real (covSepGoodEvent z Sigma Z)ᶜ
        ≤ P.real (⋃ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin n)),
            {ω | ¬ (q.1 ≠ z q.2 → covSepPairGood z Sigma Z q.1 q.2 ω)}) :=
          measureReal_mono hcompl_sub (measure_ne_top P _)
      _ ≤ ∑ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin n)),
            P.real {ω | ¬ (q.1 ≠ z q.2 → covSepPairGood z Sigma Z q.1 q.2 ω)} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin n)),
            (8 * (n : ℝ) ^ (-2 : ℝ)) :=
          Finset.sum_le_sum fun q _ ↦
            hexp_eq ▸ measureReal_badPair_le z hSigma hindep hZ hn q.1 q.2
      _ = 8 * (K : ℝ) / n := by
          simp only [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]
          rw [show (K : ℝ) * (n : ℝ) * (8 * (n : ℝ) ^ (-2 : ℝ)) =
              8 * (K : ℝ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-2 : ℝ)) by simp; ring,
            ← Real.rpow_add hn_pos, show (1 : ℝ) + -2 = -1 by norm_num, Real.rpow_neg_one,
            div_eq_mul_inv]
  have huniv : (1 : ℝ) ≤ P.real (covSepGoodEvent z Sigma Z) + P.real (covSepGoodEvent z Sigma Z)ᶜ :=
    probReal_univ (μ := P) ▸ (measureReal_mono (Set.union_compl_self _).ge).trans
      (measureReal_union_le _ _)
  linarith

/-- Threshold-parameterized pairwise concentration predicate for `(k, j)` with `k ≠ z j` at scale
`t : ℝ`, bounding the quadratic, sample-mean bilinear, and within-cluster Wishart fluctuations of
the latent Gaussian vectors. -/
def covSepPairGoodAt {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (t : ℝ) (k : Fin K) (j : Fin n) (ω : Ω) : Prop :=
  let B := relCovDiff (Sigma k) (Sigma (z j))
  let c := ((clusterFiber z (z j)).card : ℝ)
  |⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace| ≤
    2 * √((B * B).trace * t) + 2 * ‖B‖ * t ∧
  |⟪clusterSampleMean (clusterFiber z (z j)) Z ω, B.toEuclideanLin (Z j ω)⟫| ≤
    c⁻¹ * |B.trace| + c⁻¹ * (2 * √((B * B).trace * t) + 2 * ‖B‖ * t) +
      (√(2 * (c⁻¹ * (B * B).trace) * t) + √(c⁻¹) * ‖B‖ * t) ∧
  |(∑ s ∈ clusterFiber z (z j), ⟪Z s ω, B.toEuclideanLin (Z s ω)⟫) - c * B.trace| ≤
    2 * √(c * (B * B).trace * t) + 2 * ‖B‖ * t

/-- Definitional unfolding of `covSepPairGoodAt`. -/
lemma covSepPairGoodAt_def {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (t : ℝ) (k : Fin K) (j : Fin n) (ω : Ω) :
    covSepPairGoodAt z Sigma Z t k j ω =
      (let B := relCovDiff (Sigma k) (Sigma (z j))
      let c := ((clusterFiber z (z j)).card : ℝ)
      |⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace| ≤
        2 * √((B * B).trace * t) + 2 * ‖B‖ * t ∧
      |⟪clusterSampleMean (clusterFiber z (z j)) Z ω, B.toEuclideanLin (Z j ω)⟫| ≤
        c⁻¹ * |B.trace| + c⁻¹ * (2 * √((B * B).trace * t) + 2 * ‖B‖ * t) +
          (√(2 * (c⁻¹ * (B * B).trace) * t) + √(c⁻¹) * ‖B‖ * t) ∧
      |(∑ s ∈ clusterFiber z (z j), ⟪Z s ω, B.toEuclideanLin (Z s ω)⟫) - c * B.trace| ≤
        2 * √(c * (B * B).trace * t) + 2 * ‖B‖ * t) := by rfl

/-- Threshold-parameterized high-probability event controlling the quadratic, sample-mean bilinear,
and within-cluster Wishart fluctuations of the latent standard Gaussian vectors at scale `t`. -/
def covSepGoodEventAt {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (t : ℝ) : Set Ω :=
  {ω | ∀ k : Fin K, ∀ j : Fin n, k ≠ z j → covSepPairGoodAt z Sigma Z t k j ω}

/-- Definitional unfolding of `covSepGoodEventAt`. -/
lemma covSepGoodEventAt_def {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    covSepGoodEventAt z Sigma Z t =
      {ω | ∀ k : Fin K, ∀ j : Fin n, k ≠ z j → covSepPairGoodAt z Sigma Z t k j ω} := by rfl

/-- Membership characterization for `covSepGoodEventAt`. -/
@[grind =]
lemma mem_covSepGoodEventAt_iff {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (t : ℝ) (ω : Ω) :
    ω ∈ covSepGoodEventAt z Sigma Z t ↔
      ∀ k : Fin K, ∀ j : Fin n, k ≠ z j → covSepPairGoodAt z Sigma Z t k j ω := Iff.rfl

private lemma measureReal_badPairAt_le {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K) {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
    (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    {t : ℝ} (ht : 0 ≤ t) (k : Fin K) (j : Fin n) :
    P.real {ω | ¬ (k ≠ z j → covSepPairGoodAt z Sigma Z t k j ω)} ≤ 8 * Real.exp (-t) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  by_cases hne : k = z j
  · subst hne
    simp [mul_nonneg (by positivity : (0 : ℝ) ≤ 8) (Real.exp_pos _).le]
  · set B := relCovDiff (Sigma k) (Sigma (z j))
    have hB : B.IsHermitian := isHermitian_relCovDiff (hSigma k)
    set c := ((clusterFiber z (z j)).card : ℝ)
    have h1 : P.real {ω | 2 * √((B * B).trace * t) + 2 * ‖B‖ * t <
        |⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace|} ≤ 2 * Real.exp (-t) := by
      have hq := ((hZ j).hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian
        hB).measureReal_abs_gt_quantile_le ht
      have htr_nn : 0 ≤ Matrix.trace (B * B) := by
        rw [hB.trace_mul_self_eq_sum_eigenvalues_sq]
        exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hsqrt : √(2 * (((2 : ℝ≥0) * Real.toNNReal (B * B).trace : ℝ≥0) : ℝ) * t) =
          2 * √((B * B).trace * t) := by
        push_cast
        rw [Real.coe_toNNReal _ htr_nn,
          show 2 * (2 * (B * B).trace) * t = 2 ^ 2 * ((B * B).trace * t) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
      rw [hsqrt] at hq; push_cast at hq; exact hq
    have h2 : P.real {ω | c⁻¹ * |B.trace| + c⁻¹ * (2 * √((B * B).trace * t) + 2 * ‖B‖ * t) +
        (√(2 * (c⁻¹ * (B * B).trace) * t) + √(c⁻¹) * ‖B‖ * t) <
        |⟪clusterSampleMean (clusterFiber z (z j)) Z ω, B.toEuclideanLin (Z j ω)⟫|} ≤
        4 * Real.exp (-t) := by
      have hq := measureReal_abs_inner_clusterSampleMean_gt_le hindep hZ
        (Matrix.PosDef.one : (1 : Matrix (Fin p) (Fin p) ℝ).PosDef).posSemidef hB
        (clusterFiber z (z j)) j ht
      simpa only [CFC.sqrt_one, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
        Matrix.one_mul] using hq
    have h3 : P.real {ω | 2 * √(c * (B * B).trace * t) + 2 * ‖B‖ * t <
        |(∑ s ∈ clusterFiber z (z j), ⟪Z s ω, B.toEuclideanLin (Z s ω)⟫) - c * B.trace|} ≤
        2 * Real.exp (-t) := by
      have hq := measureReal_abs_sum_inner_sub_trace_gt_le hindep hZ
        (Matrix.PosDef.one : (1 : Matrix (Fin p) (Fin p) ℝ).PosDef).posSemidef hB
        (clusterFiber z (z j)) ht
      simpa only [CFC.sqrt_one, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
        Matrix.one_mul] using hq
    have hsub : {ω | ¬ (k ≠ z j → covSepPairGoodAt z Sigma Z t k j ω)} ⊆
        {ω | 2 * √((B * B).trace * t) + 2 * ‖B‖ * t <
          |⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace|} ∪
        ({ω | c⁻¹ * |B.trace| + c⁻¹ * (2 * √((B * B).trace * t) + 2 * ‖B‖ * t) +
          (√(2 * (c⁻¹ * (B * B).trace) * t) + √(c⁻¹) * ‖B‖ * t) <
          |⟪clusterSampleMean (clusterFiber z (z j)) Z ω, B.toEuclideanLin (Z j ω)⟫|} ∪
        {ω | 2 * √(c * (B * B).trace * t) + 2 * ‖B‖ * t <
          |(∑ s ∈ clusterFiber z (z j), ⟪Z s ω, B.toEuclideanLin (Z s ω)⟫) - c * B.trace|}) := by
      intro ω hω
      simp only [covSepPairGoodAt, Set.mem_ofPred_eq, Set.mem_union, not_imp, not_and,
        not_le] at hω ⊢
      obtain ⟨_, hc⟩ := hω
      by_cases h1lt : 2 * √((B * B).trace * t) + 2 * ‖B‖ * t <
          |⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace|
      · exact Or.inl h1lt
      · by_cases h2lt : c⁻¹ * |B.trace| + c⁻¹ * (2 * √((B * B).trace * t) + 2 * ‖B‖ * t) +
            (√(2 * (c⁻¹ * (B * B).trace) * t) + √(c⁻¹) * ‖B‖ * t) <
            |⟪clusterSampleMean (clusterFiber z (z j)) Z ω, B.toEuclideanLin (Z j ω)⟫|
        · exact Or.inr (Or.inl h2lt)
        · exact Or.inr (Or.inr (hc (not_lt.mp h1lt) (not_lt.mp h2lt)))
    calc P.real _
        ≤ P.real ({ω | 2 * √((B * B).trace * t) + 2 * ‖B‖ * t <
              |⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace|} ∪
            ({ω | c⁻¹ * |B.trace| + c⁻¹ * (2 * √((B * B).trace * t) + 2 * ‖B‖ * t) +
              (√(2 * (c⁻¹ * (B * B).trace) * t) + √(c⁻¹) * ‖B‖ * t) <
              |⟪clusterSampleMean (clusterFiber z (z j)) Z ω, B.toEuclideanLin (Z j ω)⟫|} ∪
            {ω | 2 * √(c * (B * B).trace * t) + 2 * ‖B‖ * t <
              |(∑ s ∈ clusterFiber z (z j), ⟪Z s ω, B.toEuclideanLin (Z s ω)⟫) - c * B.trace|})) :=
          measureReal_mono hsub
      _ ≤ P.real {ω | 2 * √((B * B).trace * t) + 2 * ‖B‖ * t <
              |⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace|} +
            (P.real {ω | c⁻¹ * |B.trace| + c⁻¹ * (2 * √((B * B).trace * t) + 2 * ‖B‖ * t) +
              (√(2 * (c⁻¹ * (B * B).trace) * t) + √(c⁻¹) * ‖B‖ * t) <
              |⟪clusterSampleMean (clusterFiber z (z j)) Z ω, B.toEuclideanLin (Z j ω)⟫|} +
            P.real {ω | 2 * √(c * (B * B).trace * t) + 2 * ‖B‖ * t <
              |(∑ s ∈ clusterFiber z (z j), ⟪Z s ω, B.toEuclideanLin (Z s ω)⟫) - c * B.trace|}) :=
          (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
      _ ≤ 2 * Real.exp (-t) + (4 * Real.exp (-t) + 2 * Real.exp (-t)) :=
          add_le_add h1 (add_le_add h2 h3)
      _ = 8 * Real.exp (-t) := by ring

/-- Null-measurability of `covSepGoodEventAt z Sigma Z t` whenever each `Z i` has law
`stdGaussian`. -/
lemma nullMeasurableSet_covSepGoodEventAt {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P) (t : ℝ) :
    NullMeasurableSet (covSepGoodEventAt z Sigma Z t) P := by
  let S₀ : Set (Fin n → EuclideanSpace ℝ (Fin p)) :=
    {x | ∀ k : Fin K, ∀ j : Fin n, k ≠ z j →
      covSepPairGoodAt z Sigma (fun i (y : Fin n → EuclideanSpace ℝ (Fin p)) ↦ y i) t k j x}
  have hS₀ : MeasurableSet S₀ := by
    have heq : S₀ = ⋂ k : Fin K, ⋂ j : Fin n,
        {x | k ≠ z j → covSepPairGoodAt z Sigma
          (fun i (y : Fin n → EuclideanSpace ℝ (Fin p)) ↦ y i) t k j x} := by
      ext x; simp [S₀]
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun j ↦ ?_
    by_cases hkj : k = z j
    · subst hkj; simp
    · simp only [hkj, Ne, not_false_eq_true, true_implies, covSepPairGoodAt_def,
        clusterSampleMean_def]
      set B := relCovDiff (Sigma k) (Sigma (z j))
      set c := ((clusterFiber z (z j)).card : ℝ)
      have hc1 : Continuous fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
          |⟪x j, B.toEuclideanLin (x j)⟫ - B.trace| := by fun_prop
      have hc2 : Continuous fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
          |⟪c⁻¹ • ∑ i ∈ clusterFiber z (z j), x i, B.toEuclideanLin (x j)⟫| := by fun_prop
      have hc3 : Continuous fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
          |(∑ s ∈ clusterFiber z (z j), ⟪x s, B.toEuclideanLin (x s)⟫) - c * B.trace| := by
        fun_prop
      exact (isClosed_le hc1 continuous_const).measurableSet.inter
        ((isClosed_le hc2 continuous_const).measurableSet.inter
          (isClosed_le hc3 continuous_const).measurableSet)
  exact (aemeasurable_pi_iff.mpr fun i ↦ (hZ i).aemeasurable).nullMeasurableSet_preimage hS₀

/-- Complement failure probability bound for `covSepGoodEventAt`: for `0 ≤ t`,
`P.real (covSepGoodEventAt z Sigma Z t)ᶜ ≤ 8 * K * n * Real.exp (-t)`. -/
theorem measureReal_covSepGoodEventAt_compl_le {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K) {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
    (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real (covSepGoodEventAt z Sigma Z t)ᶜ ≤ 8 * (K : ℝ) * (n : ℝ) * Real.exp (-t) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hcompl_sub : (covSepGoodEventAt z Sigma Z t)ᶜ ⊆
      ⋃ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin n)),
        {ω | ¬ (q.1 ≠ z q.2 → covSepPairGoodAt z Sigma Z t q.1 q.2 ω)} := by
    intro ω hω
    simp only [Set.mem_compl_iff, mem_covSepGoodEventAt_iff, not_forall, Set.mem_iUnion,
      Finset.mem_product, Finset.mem_univ, and_self, exists_true_left, Prod.exists] at hω ⊢
    exact hω
  calc P.real (covSepGoodEventAt z Sigma Z t)ᶜ
      ≤ P.real (⋃ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin n)),
          {ω | ¬ (q.1 ≠ z q.2 → covSepPairGoodAt z Sigma Z t q.1 q.2 ω)}) :=
        measureReal_mono hcompl_sub (measure_ne_top P _)
    _ ≤ ∑ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin n)),
          P.real {ω | ¬ (q.1 ≠ z q.2 → covSepPairGoodAt z Sigma Z t q.1 q.2 ω)} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin n)), 8 * Real.exp (-t) :=
        Finset.sum_le_sum fun q _ ↦ measureReal_badPairAt_le z hSigma hindep hZ ht q.1 q.2
    _ = 8 * (K : ℝ) * (n : ℝ) * Real.exp (-t) := by
        simp only [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]; ring

private lemma sqrt_trace_mul_sq_le {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsHermitian) {a : ℝ} (ha : 0 ≤ a) :
    √((B * B).trace * a) ≤ √((p : ℝ) * a) * ‖B‖ := by
  calc √((B * B).trace * a)
      ≤ √((p : ℝ) * a * ‖B‖ ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [trace_mul_self_le_mul_l2_opNorm_sq hB])
    _ = √((p : ℝ) * a) * ‖B‖ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg B)]

/-- Deterministic quantitative lower bound on `withinBlockSimDiff` for
`ω ∈ covSepGoodEvent z Sigma Z` when `16 * K ^ 2 < n`. -/
theorem withinBlockSimDiff_ge_of_mem_covSepGoodEvent {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) {ω : Ω}
    (hp : 0 < p) (hn : 2 ≤ n) (hK : 0 < K)
    (hbal : ∀ l : Fin K, (n : ℝ) / (2 * K) ≤ ((clusterFiber z l).card : ℝ))
    (hsep : ∀ k l : Fin K, k ≠ l →
      (49 / 50 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤
        klDivEigRatio (Sigma k) (Sigma l))
    (hnK : 16 * (K : ℝ) ^ 2 < n) (hω : ω ∈ covSepGoodEvent z Sigma Z)
    {k l : Fin K} (hkl : k ≠ l) {j : Fin n} (hj : j ∈ clusterFiber z l) :
    (1 / 2 : ℝ) * ((clusterFiber z l).card : ℝ) * (p : ℝ) *
        ‖relCovDiff (Sigma k) (Sigma l)‖ * klDivEigRatio (Sigma k) (Sigma l) ≤
      withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j := by
  have hj_mem := hj
  obtain rfl : z j = l := (mem_clusterFiber_iff z l j).mp hj
  have hK2 : 2 ≤ K := by
    by_contra!; have hK1 : K = 1 := by omega
    subst hK1; exact hkl (Subsingleton.elim k (z j))
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_le : Real.log n ≤ (1 / 49 : ℝ) * p := by
    let k₀ : Fin K := ⟨0, hK⟩
    let l₀ : Fin K := ⟨1, hK2⟩
    have hkl0 : k₀ ≠ l₀ := by simp [Fin.ext_iff, k₀, l₀]
    have hle1 : (49 / 50 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ 1 :=
      (le_min (hsep k₀ l₀ hkl0) (hsep l₀ k₀ hkl0.symm)).trans
        (min_klDivEigRatio_le_one (hSigma k₀) (hSigma l₀))
    have hpn_nn : (0 : ℝ) ≤ (p : ℝ) / n := by positivity
    have hdiv_le : Real.log n / p ≤ 1 / 49 := by linarith
    rw [div_le_iff₀ hp_pos] at hdiv_le; linarith
  set G := clusterFiber z (z j)
  set c : ℝ := (G.card : ℝ)
  have hc16 : (16 : ℝ) ≤ c := by
    have h2K_le : 2 * (K : ℝ) ≤ (K : ℝ) ^ 2 := by
      nlinarith [show (2 : ℝ) ≤ K by exact_mod_cast hK2]
    have hbal_l := hbal (z j)
    rw [div_le_iff₀ (by positivity)] at hbal_l; nlinarith
  have hc_pos : 0 < c := by linarith
  have hcinv_le : c⁻¹ ≤ 1 / 16 := inv_le_of_inv_le₀ (by positivity) (by linarith)
  have hsqrt_cinv : √(c⁻¹) ≤ 1 / 4 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  set B := relCovDiff (Sigma k) (Sigma (z j))
  have hB : B.IsHermitian := isHermitian_relCovDiff (hSigma k)
  set m := ‖B‖
  have hm_nn : 0 ≤ m := norm_nonneg B
  have hsqrt1 : √((p : ℝ) * (2 * Real.log n)) ≤ (3 / 14 : ℝ) * p :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (p : ℝ)]⟩
  have hsqrt2 : √((p : ℝ) * Real.log n) ≤ (1 / 7 : ℝ) * p :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (p : ℝ)]⟩
  have hpair := (mem_covSepGoodEvent_iff z Sigma Z ω).mp hω k j hkl
  rw [covSepPairGood_def] at hpair
  obtain ⟨hb1, hb2, hb3⟩ := hpair
  have hrt1 : √((B * B).trace * (2 * Real.log n)) ≤ (3 / 14 : ℝ) * p * m :=
    (sqrt_trace_mul_sq_le hB (by positivity)).trans (by nlinarith)
  have hrt2 : √(2 * (c⁻¹ * (B * B).trace) * (2 * Real.log n)) ≤
      (1 / 4 : ℝ) * (2 * ((1 / 7 : ℝ) * p * m)) := by
    rw [show 2 * (c⁻¹ * (B * B).trace) * (2 * Real.log n) =
        c⁻¹ * (2 ^ 2 * ((B * B).trace * Real.log n)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    have hs := (sqrt_trace_mul_sq_le hB hlog_nn).trans
      (by nlinarith : √((p : ℝ) * Real.log n) * m ≤ (1 / 7 : ℝ) * p * m)
    exact mul_le_mul hsqrt_cinv (by linarith) (by positivity) (by positivity)
  have hrt3 : √(c * (B * B).trace * (2 * Real.log n)) ≤ √c * ((3 / 14 : ℝ) * p * m) := by
    rw [mul_assoc, Real.sqrt_mul hc_pos.le]; gcongr
  set E₁ := ⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace
  set E₂ := ⟪clusterSampleMean G Z ω, B.toEuclideanLin (Z j ω)⟫
  set E₃ := c⁻¹ * (∑ s ∈ G, ⟪Z s ω, B.toEuclideanLin (Z s ω)⟫) - B.trace
  have hE1 : |E₁| ≤ (25 / 49 : ℝ) * (p * m) := by nlinarith
  have hE2 : |E₂| ≤ (69 / 392 : ℝ) * (p * m) := by
    have ha := mul_le_mul hcinv_le (abs_trace_le_mul_l2_opNorm hB) (abs_nonneg _) (by positivity)
    have hb := mul_le_mul hcinv_le (by nlinarith : 2 * √((B * B).trace * (2 * Real.log n)) +
      2 * m * (2 * Real.log n) ≤ (25 / 49 : ℝ) * (p * m)) (by positivity) (by positivity)
    have hc_t := mul_le_mul (by nlinarith : √(c⁻¹) * m ≤ (1 / 4 : ℝ) * m)
      (by linarith : 2 * Real.log n ≤ 2 * ((1 / 49 : ℝ) * p)) (by positivity) (by positivity)
    linarith
  have hE3 : (c / 2) * |E₃| ≤ (22 / 392 : ℝ) * (c * p * m) := by
    have hcE3 : |(∑ s ∈ G, ⟪Z s ω, B.toEuclideanLin (Z s ω)⟫) - c * B.trace| = c * |E₃| := by
      rw [show (∑ s ∈ G, ⟪Z s ω, B.toEuclideanLin (Z s ω)⟫) - c * B.trace = c * E₃ by
        simp only [E₃]; field_simp [hc_pos.ne']]
      rw [abs_mul, abs_of_pos hc_pos]
    have hsqrt_c : √c ≤ c * (1 / 4 : ℝ) := by
      nlinarith [Real.mul_self_sqrt hc_pos.le, Real.sqrt_nonneg c]
    have h1_c : (1 : ℝ) ≤ c / 16 := by linarith
    have hlog2 : 2 * Real.log n ≤ 2 * ((1 / 49 : ℝ) * p) := by linarith
    have hm2 : 2 * m * (2 * Real.log n) ≤ 2 * m * (2 * ((1 / 49 : ℝ) * p)) :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    calc (c / 2) * |E₃|
        = (1 / 2 : ℝ) * (c * |E₃|) := by ring
      _ ≤ (1 / 2 : ℝ) * (2 * √(c * (B * B).trace * (2 * Real.log n)) +
            2 * m * (2 * Real.log n)) := by
          rw [← hcE3]; linarith
      _ ≤ (1 / 2 : ℝ) * (2 * (√c * ((3 / 14 : ℝ) * p * m)) +
            2 * m * (2 * ((1 / 49 : ℝ) * p))) := by
          linarith [mul_le_mul_of_nonneg_left hrt3 zero_le_two, hm2]
      _ = √c * ((3 / 14 : ℝ) * p * m) + 1 * (2 * m * ((1 / 49 : ℝ) * p)) := by
          ring
      _ ≤ (c * (1 / 4 : ℝ)) * ((3 / 14 : ℝ) * p * m) +
            (c / 16) * (2 * m * ((1 / 49 : ℝ) * p)) := by gcongr
      _ = (22 / 392 : ℝ) * (c * p * m) := by ring
  have hexp := withinBlockSimDiff_gmmSample_eq z μ (hSigma k) (hSigma (z j)) hB Z ω hj_mem
  rw [sum_eigenvalues_sub_log_one_add_eq hB] at hexp
  have hexp' : withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k (z j) j =
      c * p * m * klDivEigRatio (Sigma k) (Sigma (z j)) +
        (c / 2) * E₁ - c * E₂ + (c / 2) * E₃ := by
    rw [hexp]; dsimp only [G, c, B, m, E₁, E₂, E₃]; ring
  have h1le : (1 : ℝ) ≤ 1 + Real.log n / p + (p : ℝ) / n :=
    by linarith only [div_nonneg hlog_nn hp_pos.le, div_nonneg hp_pos.le hn_pos.le]
  have hkl_ge : (49 / 50 : ℝ) ≤ klDivEigRatio (Sigma k) (Sigma (z j)) := by
    have hsep_kj := hsep k (z j) hkl
    have hmul1 : (49 / 50 : ℝ) * 1 ≤ (49 / 50 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) :=
      mul_le_mul_of_nonneg_left h1le (by norm_num)
    linarith only [hsep_kj, hmul1]
  have hc2_nn : 0 ≤ c / 2 := div_nonneg hc_pos.le zero_le_two
  have hcpm_nn : 0 ≤ c * p * m := mul_nonneg (mul_nonneg hc_pos.le hp_pos.le) hm_nn
  have hmain : (49 / 100 : ℝ) * (c * p * m) ≤
      (1 / 2 : ℝ) * (c * p * m * klDivEigRatio (Sigma k) (Sigma (z j))) := by
    have hmul : (49 / 50 : ℝ) * (c * p * m) ≤
        c * p * m * klDivEigRatio (Sigma k) (Sigma (z j)) := by
      rw [mul_comm (49 / 50 : ℝ)]
      exact mul_le_mul_of_nonneg_left hkl_ge hcpm_nn
    linarith only [hmul]
  obtain ⟨hE1_l, _⟩ := abs_le.mp hE1
  obtain ⟨_, hE2_u⟩ := abs_le.mp hE2
  have hcE1 : -(c / 2) * ((25 / 49 : ℝ) * (p * m)) ≤ (c / 2) * E₁ := by
    have hle := mul_le_mul_of_nonneg_left hE1_l hc2_nn
    linarith only [hle]
  have hcE2 : -c * ((69 / 392 : ℝ) * (p * m)) ≤ -c * E₂ := by
    have hle := mul_le_mul_of_nonneg_left hE2_u hc_pos.le
    linarith only [hle]
  have hcE3 : -(22 / 392 : ℝ) * (c * p * m) ≤ (c / 2) * E₃ := by
    have hle := mul_le_mul_of_nonneg_left (neg_abs_le E₃) hc2_nn
    linarith only [hle, hE3]
  have herr : (191 / 392 : ℝ) * (c * p * m) ≤ (49 / 100 : ℝ) * (c * p * m) :=
    mul_le_mul_of_nonneg_right (by norm_num) hcpm_nn
  have herr_eq : (c / 2) * ((25 / 49 : ℝ) * (p * m)) + c * ((69 / 392 : ℝ) * (p * m)) +
      (22 / 392 : ℝ) * (c * p * m) = (191 / 392 : ℝ) * (c * p * m) :=
    (fun (x y z : ℝ) ↦ by ring) c p m
  rw [hexp']
  linarith only [hmain, hcE1, hcE2, hcE3, herr, herr_eq]

/-- Quantitative high-probability separation bound on a good event `E` with
`1 - 16 * K ^ 2 / n ≤ P.real E`, yielding
`(1 / 2) * |G_l| * p * ‖relCovDiff (Sigma k) (Sigma l)‖ * klDivEigRatio (Sigma k) (Sigma l) ≤
withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j` simultaneously for all `k ≠ l`
and `j ∈ G_l`. -/
theorem withinBlockSimDiff_ge_on_goodEvent {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    (hp : 0 < p) (hn : 2 ≤ n) (hK : 0 < K)
    (hbal : ∀ l : Fin K, (n : ℝ) / (2 * K) ≤ ((clusterFiber z l).card : ℝ))
    (hsep : ∀ k l : Fin K, k ≠ l →
      (49 / 50 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤
        klDivEigRatio (Sigma k) (Sigma l)) :
    ∃ E : Set Ω, 1 - 16 * (K : ℝ) ^ 2 / n ≤ P.real E ∧
      ∀ ω ∈ E, ∀ k l : Fin K, k ≠ l → ∀ j ∈ clusterFiber z l,
        (1 / 2 : ℝ) * ((clusterFiber z l).card : ℝ) * (p : ℝ) *
            ‖relCovDiff (Sigma k) (Sigma l)‖ * klDivEigRatio (Sigma k) (Sigma l) ≤
          withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j := by
  by_cases hnK : 16 * (K : ℝ) ^ 2 < n
  · refine ⟨covSepGoodEvent z Sigma Z, ?_, fun ω hω k l hkl j hj ↦
      withinBlockSimDiff_ge_of_mem_covSepGoodEvent z μ hSigma Z hp hn hK hbal hsep hnK hω hkl hj⟩
    have hge := measureReal_covSepGoodEvent_ge z hSigma hindep hZ hn
    have hK_le : (K : ℝ) ≤ (K : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast hK
      nlinarith
    have hn_pos : (0 : ℝ) < n := by positivity
    have hdiv : 8 * (K : ℝ) / n ≤ 16 * (K : ℝ) ^ 2 / n := by gcongr; linarith
    linarith
  · refine ⟨∅, ?_, fun ω hω ↦ False.elim hω⟩
    have hn_pos : (0 : ℝ) < n := by positivity
    have h1le : (1 : ℝ) ≤ 16 * (K : ℝ) ^ 2 / n := (one_le_div hn_pos).mpr (not_lt.mp hnK)
    simp only [measureReal_empty]; linarith

/-- **Repaired covariance-separation bound (`lem:sepa2`)**: for `0 < p`,
`2 ≤ n`, `0 < K`, balanced clusters `n / (2 * K) ≤ |G_l|`, and covariance KL-eigenvalue
separation `(49 / 50) * (1 + log n / p + p / n) ≤ klDivEigRatio (Sigma k) (Sigma l)` for all
`k ≠ l`, with probability at least `1 - 16 * K ^ 2 / n` every sample `j ∈ G_l` has strictly
positive within-block likelihood difference `0 < withinBlockSimDiff z Sigma X k l j` across
all `k ≠ l`. -/
theorem lem_sepa2_repaired {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ} {P : Measure Ω}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    (hp : 0 < p) (hn : 2 ≤ n) (hK : 0 < K)
    (hbal : ∀ l : Fin K, (n : ℝ) / (2 * K) ≤ ((clusterFiber z l).card : ℝ))
    (hsep : ∀ k l : Fin K, k ≠ l →
      (49 / 50 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤
        klDivEigRatio (Sigma k) (Sigma l)) :
    1 - 16 * (K : ℝ) ^ 2 / n ≤
      P.real {ω | ∀ k l : Fin K, k ≠ l → ∀ j ∈ clusterFiber z l,
        0 < withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j} := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  obtain ⟨E, hPE, hE⟩ := withinBlockSimDiff_ge_on_goodEvent z μ hSigma hindep hZ hp hn hK hbal hsep
  refine hPE.trans (measureReal_mono fun ω hω k l hkl j hj ↦ ?_)
  have hge := hE ω hω k l hkl j hj
  have hc_pos : (0 : ℝ) < (clusterFiber z l).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, hj⟩)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hkl_pos : 0 < klDivEigRatio (Sigma k) (Sigma l) := by
    have h1 : (0 : ℝ) < (49 / 50 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) := by positivity
    linarith [hsep k l hkl]
  have hm_pos : 0 < ‖relCovDiff (Sigma k) (Sigma l)‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) (fun hm0 ↦ ?_)
    have hB := isHermitian_relCovDiff (Sigma_l := Sigma l) (hSigma k)
    have hm_sup := l2_opNorm_eq_sup'_abs_eigenvalues hp hB
    rw [← hm0] at hm_sup
    have hkl0 : klDivEigRatio (Sigma k) (Sigma l) = 0 := by
      have hB' : (CFC.sqrt (Sigma l) * (Sigma k)⁻¹ * CFC.sqrt (Sigma l) - 1).IsHermitian := hB
      rw [klDivEigRatio_def, dite_eq_left hB', dite_eq_left hp]
      dsimp only
      split_ifs with h
      · rfl
      · exact absurd hm_sup.symm h
    linarith
  have hprod_pos : 0 < (1 / 2 : ℝ) * ((clusterFiber z l).card : ℝ) * (p : ℝ) *
      ‖relCovDiff (Sigma k) (Sigma l)‖ * klDivEigRatio (Sigma k) (Sigma l) := by
    positivity
  linarith

end CovarianceSeparationBound

end Papers.arxiv_2209_15097

end
