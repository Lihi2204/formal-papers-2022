module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojun Dong, Fengyu Le, Meng Zhang,
   Si-Jing Tao, Chao Wang, Yong-Jian Han, Guo-Ping Guo, "Generalization to the Natural Gradient
   Descent", arXiv:2210.02764, https://arxiv.org/abs/2210.02764. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.PullbackNaturalGradient.RankDeficient
public import Papers.arxiv_2210_02764.EigenvalueFisher
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef

/-!
# Regularized Hessian Pullback Metric and Rank-Deficient Pushforward for Rayleigh Quotients

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of Section 4.3 Part 2 (Eq. (27), `NG.tex:409`) of Shaojun Dong,
Fengyu Le, Meng Zhang, Si-Jing Tao, Chao Wang, Yong-Jian Han, and Guo-Ping Guo, *Generalization to
the Natural Gradient Descent* (`arXiv:2210.02764`):

- **Regularized Hessian Pullback Metric**: `eigPullbackMetric`, symmetry
  `isSymm_eigPullbackMetric`, positive semidefiniteness `posSemidef_eigPullbackMetric`, radial
  null-space invariance `eigPullbackMetric_mulVec_self`, and strict positivity on nonzero vectors
  orthogonal to `x` (`dotProduct_eigPullbackMetric_mulVec_pos`).
- **Pushforward Projections & Rank-Deficient Pseudoinverse Bridge**: chain-rule gradient identity
  `coordJacobianMatrix_rayleighRefMap_transpose_mulVec`, explicit projection matrix
  `rayleighOrthProjMatrix`, identifications `metricOrthProjMatrix_eq_rayleighOrthProjMatrix` and
  `rangeOrthProjMatrix_eq_rayleighOrthProjMatrix`, pushforward theorem
  `eigPullbackMetric_pushforward_proj`, and the rank-deficient pseudoinverse pushforward theorem
  `eigPullbackMetric_pinv_pushforward` via `Optimization.NaturalGradient.pinvPullbackNgdDir` and
  `Optimization.NaturalGradient.rangeOrthProjMatrix`.
- **Indefinite `Fin 2` Witness**: `eigPullbackMetric_indefinite_witness_fin_two` for
  `H = diag(1, -2)` and `ε = 3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_02764

open Filter Function Optimization.NaturalGradient Set
open scoped InnerProductSpace Matrix MatrixOrder RealInnerProductSpace Topology


/-! ### Shared Inner-Product and Matrix Helpers -/

private lemma inner_euclideanSpace_eq_sum {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x y = ∑ i : Fin n, x i * y i := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

private lemma norm_sq_euclideanSpace_eq_sum {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i : Fin n, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclideanSpace_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (x i)).symm

private lemma dotProduct_self_ofLp {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
  change (∑ i : Fin n, x i * x i) = ‖x‖ ^ 2
  rw [norm_sq_euclideanSpace_eq_sum]; exact Finset.sum_congr rfl fun i _ ↦ (sq (x i)).symm

private lemma vecMulVec_mulVec {n : ℕ} (w v u : Fin n → ℝ) :
    Matrix.vecMulVec w v *ᵥ u = (v ⬝ᵥ u) • w := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

private lemma mulVec_mulVec_apply {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : A *ᵥ (B *ᵥ x) = (A * B) *ᵥ x :=
  Matrix.mulVec_mulVec x A B

private lemma mulVec_dotProduct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin n → ℝ) (v : Fin m → ℝ) : (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-! ### Section 4.3 (Part 2): Regularized Hessian Pullback Metric for Rayleigh Quotients -/

section RayleighPullbackMetric

/-- Regularized Hessian pullback metric `G^{eig}(x) = J(x)^T (H + ε I) J(x)`. -/
@[nolint defsWithUnderscore]
def eigPullbackMetric {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  pullbackMetricMatrix (coordJacobianMatrix rayleighRefMap x) (regHessianMatrix H ε)

/-- Definitional unfolding of `eigPullbackMetric`. -/
theorem eigPullbackMetric_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : eigPullbackMetric H ε x = pullbackMetricMatrix
      (coordJacobianMatrix rayleighRefMap x) (regHessianMatrix H ε) := by
  rw [eigPullbackMetric]

/-- Symmetry of `eigPullbackMetric H ε x` when `H` is symmetric. -/
theorem isSymm_eigPullbackMetric {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : (eigPullbackMetric H ε x).IsSymm :=
  isSymm_pullbackMetricMatrix _ (isSymm_regHessianMatrix hH ε)

/-- Positive semidefiniteness of `eigPullbackMetric H ε x` for `PosDef` `regHessianMatrix H ε`. -/
theorem posSemidef_eigPullbackMetric {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) {ε : ℝ}
    (hpos : (regHessianMatrix H ε).PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    (eigPullbackMetric H ε x).PosSemidef :=
  posSemidef_pullbackMetricMatrix _ hpos.posSemidef

private lemma coordJacobianMatrix_rayleighRefMap_mulVec {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (v : Fin n → ℝ) :
    coordJacobianMatrix rayleighRefMap x *ᵥ v =
      (‖x‖⁻¹) • (v - ((x.ofLp ⬝ᵥ v) / ‖x‖ ^ 2) • x.ofLp) := by
  ext i; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hsum : (∑ j : Fin n, coordJacobianMatrix rayleighRefMap x i j * v j) =
      ∑ j : Fin n, ((if i = j then ‖x‖⁻¹ * v j else 0) - x i * (x j * v j) / ‖x‖ ^ 3) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coordJacobianMatrix_rayleighRefMap_apply hx i j]; split_ifs <;> ring
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte, ← Finset.sum_div, ← Finset.mul_sum]; field_simp

/-- Null-space invariance of `eigPullbackMetric H ε x`: `eigPullbackMetric H ε x *ᵥ x.ofLp = 0`. -/
theorem eigPullbackMetric_mulVec_self {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : eigPullbackMetric H ε x *ᵥ x.ofLp = 0 := by
  by_cases hx : x = 0
  · subst hx; simp
  rw [eigPullbackMetric_def, pullbackMetricMatrix_def, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, coordJacobianMatrix_rayleighRefMap_mulVec hx x.ofLp,
    dotProduct_self_ofLp, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)), one_smul, sub_self,
    smul_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- Strict positivity of `eigPullbackMetric H ε x` on nonzero tangent vectors orthogonal to `x`:
if `regHessianMatrix H ε` is positive definite, `x ≠ 0`, `v ≠ 0`, and `inner ℝ x v = 0`, then
`0 < v.ofLp ⬝ᵥ (eigPullbackMetric H ε x *ᵥ v.ofLp)`. -/
theorem dotProduct_eigPullbackMetric_mulVec_pos {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    {ε : ℝ} (hpos : (regHessianMatrix H ε).PosDef)
    {x v : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hv : v ≠ 0) (horth : inner ℝ x v = 0) :
    0 < v.ofLp ⬝ᵥ (eigPullbackMetric H ε x *ᵥ v.ofLp) := by
  let J := coordJacobianMatrix rayleighRefMap x
  let G_Y := regHessianMatrix H ε
  have hJv : J *ᵥ v.ofLp = (‖x‖⁻¹) • v.ofLp := by
    rw [coordJacobianMatrix_rayleighRefMap_mulVec hx v.ofLp]
    have hdot : x.ofLp ⬝ᵥ v.ofLp = 0 := by
      simpa [dotProduct, inner_euclideanSpace_eq_sum] using horth
    rw [hdot, zero_div, zero_smul, sub_zero]
  have hJv_ne : J *ᵥ v.ofLp ≠ 0 := by
    rw [hJv]; intro h0
    exact hv ((WithLp.equiv 2 (Fin n → ℝ)).injective
      ((smul_eq_zero_iff_right (inv_ne_zero (norm_ne_zero_iff.mpr hx))).mp h0))
  have hquad : v.ofLp ⬝ᵥ (eigPullbackMetric H ε x *ᵥ v.ofLp) =
      (J *ᵥ v.ofLp) ⬝ᵥ (G_Y *ᵥ (J *ᵥ v.ofLp)) := by
    rw [eigPullbackMetric_def, pullbackMetricMatrix_def, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, mulVec_dotProduct]
  rw [hquad]; exact hpos.dotProduct_mulVec_pos hJv_ne

/-- Chain-rule identity relating the transpose Jacobian of `rayleighRefMap` and `rayleighGrad`:
when `H` is symmetric and `x ≠ 0`,
`Jᵀ *ᵥ (2 • (Matrix.toEuclideanLin H (rayleighRefMap x)).ofLp) = (rayleighGrad H x).ofLp`. -/
theorem coordJacobianMatrix_rayleighRefMap_transpose_mulVec {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    (coordJacobianMatrix rayleighRefMap x)ᵀ *ᵥ
        (2 • (Matrix.toEuclideanLin H (rayleighRefMap x)).ofLp) =
      (rayleighGrad H x).ofLp := by
  have hJsym : (coordJacobianMatrix rayleighRefMap x)ᵀ = coordJacobianMatrix rayleighRefMap x := by
    ext i j; rw [Matrix.transpose_apply, coordJacobianMatrix_rayleighRefMap_apply hx,
      coordJacobianMatrix_rayleighRefMap_apply hx, mul_comm (x j) (x i)]
    simp only [@eq_comm _ j i]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hHY : (2 • (Matrix.toEuclideanLin H (rayleighRefMap x)).ofLp) =
      (‖x‖⁻¹) • ((H + Hᵀ) *ᵥ x.ofLp) := by
    ext i; rw [hH]
    simp only [Matrix.add_mulVec, two_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.ofLp_toLpLin, Matrix.toLin'_apply, rayleighRefMap_apply, Matrix.mulVec, dotProduct]
    rw [← Finset.sum_add_distrib, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hdot : (∑ i : Fin n, x i * (‖x‖⁻¹ * ∑ j : Fin n, (H + Hᵀ) i j * x j)) =
      (2 * ‖x‖⁻¹) * (∑ i : Fin n, ∑ j : Fin n, x i * H i j * x j) := by
    rw [hH]; simp_rw [Finset.mul_sum, Matrix.add_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hJsym, hHY, coordJacobianMatrix_rayleighRefMap_mulVec hx]; ext i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
    rayleighGrad_apply, rayleighCost_def, ← norm_sq_euclideanSpace_eq_sum]
  rw [hdot, hH]; simp_rw [Matrix.add_apply, add_mul, Finset.sum_add_distrib]; field_simp; ring

/-- Explicit `G_Y`-orthogonal projection matrix onto `x^⊥ = im(d(rayleighRefMap)_x)`:
$P_{x^\perp, G_Y} = I - \frac{1}{x^{\mathsf{T}} G_Y^{-1} x} (G_Y^{-1} x) x^{\mathsf{T}}$. -/
@[nolint defsWithUnderscore]
def rayleighOrthProjMatrix {n : ℕ} (G_Y : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  1 - ((x.ofLp ⬝ᵥ (G_Y⁻¹ *ᵥ x.ofLp))⁻¹) • Matrix.vecMulVec (G_Y⁻¹ *ᵥ x.ofLp) x.ofLp

/-- Definitional unfolding of `rayleighOrthProjMatrix`. -/
theorem rayleighOrthProjMatrix_def {n : ℕ} (G_Y : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : rayleighOrthProjMatrix G_Y x = 1 -
      ((x.ofLp ⬝ᵥ (G_Y⁻¹ *ᵥ x.ofLp))⁻¹) • Matrix.vecMulVec (G_Y⁻¹ *ᵥ x.ofLp) x.ofLp := by
  rw [rayleighOrthProjMatrix]

private lemma dotProduct_rayleighOrthProjMatrix_mulVec {n : ℕ}
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (w : Fin n → ℝ) :
    x.ofLp ⬝ᵥ (rayleighOrthProjMatrix G_Y x *ᵥ w) = 0 := by
  have hx_ne : x.ofLp ≠ 0 := fun h0 ↦ hx ((WithLp.equiv 2 (Fin n → ℝ)).injective h0)
  have hden_pos : 0 < x.ofLp ⬝ᵥ (G_Y⁻¹ *ᵥ x.ofLp) := hG.inv.dotProduct_mulVec_pos hx_ne
  rw [rayleighOrthProjMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    vecMulVec_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    mul_left_comm, inv_mul_cancel₀ hden_pos.ne', mul_one, sub_self]

private lemma rayleighOrthProjMatrix_mulVec_eq_self {n : ℕ}
    (G_Y : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    {u : Fin n → ℝ} (hu : x.ofLp ⬝ᵥ u = 0) :
    rayleighOrthProjMatrix G_Y x *ᵥ u = u := by
  rw [rayleighOrthProjMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    vecMulVec_mulVec, hu, zero_smul, smul_zero, sub_zero]

private lemma rayleighOrthProjMatrix_selfAdjoint {n : ℕ}
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    G_Y * rayleighOrthProjMatrix G_Y x = (rayleighOrthProjMatrix G_Y x)ᵀ * G_Y := by
  have hG_sym : G_Yᵀ = G_Y := hG.isHermitian
  have hdet : IsUnit G_Y.det := (Matrix.isUnit_iff_isUnit_det G_Y).1 hG.isUnit
  have hmul_x : G_Y *ᵥ (G_Y⁻¹ *ᵥ x.ofLp) = x.ofLp := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [rayleighOrthProjMatrix_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
    Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.sub_mul,
    Matrix.one_mul, Matrix.smul_mul, Matrix.transpose_vecMulVec]
  congr 2; ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hleft : (∑ k : Fin n, G_Y i k * ((G_Y⁻¹ *ᵥ x.ofLp) k * x j)) = x i * x j := by
    rw [show (∑ k : Fin n, G_Y i k * ((G_Y⁻¹ *ᵥ x.ofLp) k * x j)) =
      (∑ k : Fin n, G_Y i k * (G_Y⁻¹ *ᵥ x.ofLp) k) * x j by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring]
    exact congrArg (· * x j) (congrFun hmul_x i)
  have hright : (∑ k : Fin n, (x i * (G_Y⁻¹ *ᵥ x.ofLp) k) * G_Y k j) = x i * x j := by
    rw [show (∑ k : Fin n, (x i * (G_Y⁻¹ *ᵥ x.ofLp) k) * G_Y k j) =
      x i * ∑ k : Fin n, G_Y j k * (G_Y⁻¹ *ᵥ x.ofLp) k by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Matrix.transpose_apply G_Y j k, hG_sym]; ring]
    exact congrArg (x i * ·) (congrFun hmul_x j)
  rw [hleft, hright]

/-- Identification of `rayleighOrthProjMatrix G_Y x` with `metricOrthProjMatrix J_sub G_Y`. -/
theorem metricOrthProjMatrix_eq_rayleighOrthProjMatrix {n m : ℕ}
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    {J_sub : Matrix (Fin n) (Fin m) ℝ} (hJ : Function.Injective J_sub.mulVecLin)
    (hrange : ∀ w : Fin n → ℝ, (∃ u : Fin m → ℝ, J_sub *ᵥ u = w) ↔ x.ofLp ⬝ᵥ w = 0) :
    metricOrthProjMatrix J_sub G_Y = rayleighOrthProjMatrix G_Y x := by
  ext i j
  let e : Fin n → ℝ := fun k ↦ if k = j then 1 else 0
  suffices hvec : metricOrthProjMatrix J_sub G_Y *ᵥ e = rayleighOrthProjMatrix G_Y x *ᵥ e by
    simpa [Matrix.mulVec, dotProduct, e] using congrFun hvec i
  let p1 : Fin n → ℝ := metricOrthProjMatrix J_sub G_Y *ᵥ e
  let p2 : Fin n → ℝ := rayleighOrthProjMatrix G_Y x *ᵥ e
  obtain ⟨u1, hu1⟩ : ∃ u : Fin m → ℝ, J_sub *ᵥ u = p1 :=
    ⟨(pullbackMetricMatrix J_sub G_Y)⁻¹ *ᵥ (J_subᵀ *ᵥ (G_Y *ᵥ e)), by
      simp only [p1, metricOrthProjMatrix_def, ← Matrix.mulVec_mulVec]⟩
  obtain ⟨u2, hu2⟩ : ∃ u : Fin m → ℝ, J_sub *ᵥ u = p2 :=
    (hrange p2).2 (dotProduct_rayleighOrthProjMatrix_mulVec hG hx e)
  have hdiff_mem : ∃ u : Fin m → ℝ, J_sub *ᵥ u = p1 - p2 :=
    ⟨u1 - u2, by rw [Matrix.mulVec_sub, hu1, hu2]⟩
  have horth1 : ∀ w : Fin n → ℝ, (∃ u : Fin m → ℝ, J_sub *ᵥ u = w) →
      w ⬝ᵥ (G_Y *ᵥ (p1 - e)) = 0 := by
    rintro w ⟨u, rfl⟩
    have hdet : IsUnit (pullbackMetricMatrix J_sub G_Y).det :=
      (Matrix.isUnit_iff_isUnit_det _).1 (posDef_pullbackMetricMatrix hG hJ).isUnit
    have hJGP : J_subᵀ * G_Y * metricOrthProjMatrix J_sub G_Y = J_subᵀ * G_Y := by
      simp only [metricOrthProjMatrix_def, ← Matrix.mul_assoc]
      rw [← pullbackMetricMatrix_def, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    dsimp only [p1]
    rw [mulVec_dotProduct, Matrix.mulVec_sub, Matrix.mulVec_sub,
      mulVec_mulVec_apply G_Y (metricOrthProjMatrix J_sub G_Y) e,
      mulVec_mulVec_apply J_subᵀ (G_Y * metricOrthProjMatrix J_sub G_Y) e,
      mulVec_mulVec_apply J_subᵀ G_Y e, ← Matrix.mul_assoc, hJGP, sub_self, dotProduct_zero]
  have horth2 : ∀ w : Fin n → ℝ, (∃ u : Fin m → ℝ, J_sub *ᵥ u = w) →
      w ⬝ᵥ (G_Y *ᵥ (p2 - e)) = 0 := by
    intro w hw; have hP_sym := rayleighOrthProjMatrix_mulVec_eq_self G_Y x ((hrange w).1 hw)
    dsimp only [p2]
    rw [Matrix.mulVec_sub, mulVec_mulVec_apply G_Y (rayleighOrthProjMatrix G_Y x) e,
      rayleighOrthProjMatrix_selfAdjoint hG x, ← mulVec_mulVec_apply, dotProduct_sub,
      ← mulVec_dotProduct, hP_sym, sub_self]
  have hzero : (p1 - p2) ⬝ᵥ (G_Y *ᵥ (p1 - p2)) = 0 := by
    rw [show G_Y *ᵥ (p1 - p2) = G_Y *ᵥ (p1 - e) - G_Y *ᵥ (p2 - e) by
        rw [← Matrix.mulVec_sub]; congr 1; abel,
      dotProduct_sub, horth1 (p1 - p2) hdiff_mem, horth2 (p1 - p2) hdiff_mem, sub_zero]
  by_contra hne
  have hpos_quad : 0 < (p1 - p2) ⬝ᵥ (G_Y *ᵥ (p1 - p2)) :=
    hG.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

/-- Identification of `rangeOrthProjMatrix (coordJacobianMatrix rayleighRefMap x) G_Y` with
`rayleighOrthProjMatrix G_Y x` for any positive-definite `G_Y` and `x ≠ 0`. -/
theorem rangeOrthProjMatrix_eq_rayleighOrthProjMatrix {n : ℕ}
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    rangeOrthProjMatrix (coordJacobianMatrix rayleighRefMap x) G_Y =
      rayleighOrthProjMatrix G_Y x := by
  let J := coordJacobianMatrix rayleighRefMap x
  let P := rayleighOrthProjMatrix G_Y x
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hJ_orth : ∀ v : Fin n → ℝ, x.ofLp ⬝ᵥ (J *ᵥ v) = 0 := fun v ↦ by
    rw [coordJacobianMatrix_rayleighRefMap_mulVec hx v, dotProduct_smul, dotProduct_sub,
      dotProduct_smul, dotProduct_self_ofLp, smul_eq_mul, smul_eq_mul,
      div_mul_cancel₀ _ (pow_ne_zero 2 hn), sub_self, mul_zero]
  have hJ_inv : ∀ u : Fin n → ℝ, x.ofLp ⬝ᵥ u = 0 → J *ᵥ (‖x‖ • u) = u := fun u hu ↦ by
    rw [coordJacobianMatrix_rayleighRefMap_mulVec hx (‖x‖ • u), dotProduct_smul, hu, smul_zero,
      zero_div, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hG_sub : G_Y * (1 - P) = (1 - P)ᵀ * G_Y := by
    rw [Matrix.mul_sub, Matrix.mul_one, rayleighOrthProjMatrix_selfAdjoint hG x,
      Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul]
  symm
  refine eq_rangeOrthProjMatrix_of_mem_range_of_orth hG (fun w ↦ ?_) (fun u hu w ↦ ?_)
  · exact ⟨‖x‖ • (P *ᵥ w), hJ_inv _ (dotProduct_rayleighOrthProjMatrix_mulVec hG hx w)⟩
  · rcases hu with ⟨v, rfl⟩
    have hPu : (1 - P) *ᵥ (J *ᵥ v) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec,
        rayleighOrthProjMatrix_mulVec_eq_self G_Y x (hJ_orth v), sub_self]
    rw [Matrix.mulVecLin_apply, mulVec_mulVec_apply G_Y (1 - P) w, hG_sub,
      ← mulVec_mulVec_apply (1 - P)ᵀ G_Y w, ← mulVec_dotProduct (1 - P), hPu, zero_dotProduct]

/-- **Pushforward projection theorem for `eigPullbackMetric`**: for symmetric `H`, `PosDef`
`G_Y := regHessianMatrix H ε`, and `x ≠ 0`, `‖x‖ • dy` solves `eigPullbackMetric H ε x *ᵥ dx =
-(rayleighGrad H x).ofLp`, every solution pushes forward under `J` to `dy`, and for any injective
chart `J_sub` spanning `x^⊥`, `dy = - metricOrthProjMatrix J_sub G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)`. -/
theorem eigPullbackMetric_pushforward_proj {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {ε : ℝ} (hpos : (regHessianMatrix H ε).PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    let J := coordJacobianMatrix rayleighRefMap x
    let G_Y := regHessianMatrix H ε
    let g_Lbar := (2 • Matrix.toEuclideanLin H (rayleighRefMap x)).ofLp
    let dy := - rayleighOrthProjMatrix G_Y x *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)
    eigPullbackMetric H ε x *ᵥ (‖x‖ • dy) = -(rayleighGrad H x).ofLp ∧
      (∀ dx : Fin n → ℝ,
        eigPullbackMetric H ε x *ᵥ dx = -(rayleighGrad H x).ofLp → J *ᵥ dx = dy) ∧
      (∀ {m : ℕ} (J_sub : Matrix (Fin n) (Fin m) ℝ),
        Function.Injective J_sub.mulVecLin →
        (∀ w : Fin n → ℝ, (∃ u : Fin m → ℝ, J_sub *ᵥ u = w) ↔ x.ofLp ⬝ᵥ w = 0) →
        dy = - metricOrthProjMatrix J_sub G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)) := by
  intro J G_Y g_Lbar dy
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hdet : IsUnit G_Y.det := (Matrix.isUnit_iff_isUnit_det G_Y).1 hpos.isUnit
  have hJ_orth : ∀ v : Fin n → ℝ, x.ofLp ⬝ᵥ (J *ᵥ v) = 0 := fun v ↦ by
    rw [coordJacobianMatrix_rayleighRefMap_mulVec hx v, dotProduct_smul, dotProduct_sub,
      dotProduct_smul, dotProduct_self_ofLp, smul_eq_mul, smul_eq_mul,
      div_mul_cancel₀ _ (pow_ne_zero 2 hn), sub_self, mul_zero]
  have hJ_inv : ∀ u : Fin n → ℝ, x.ofLp ⬝ᵥ u = 0 → J *ᵥ (‖x‖ • u) = u := fun u hu ↦ by
    rw [coordJacobianMatrix_rayleighRefMap_mulVec hx (‖x‖ • u), dotProduct_smul, hu, smul_zero,
      zero_div, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hdy_orth : x.ofLp ⬝ᵥ dy = 0 := by
    dsimp only [dy]
    rw [Matrix.neg_mulVec, dotProduct_neg, dotProduct_rayleighOrthProjMatrix_mulVec hpos hx,
      neg_zero]
  have hJdy : J *ᵥ (‖x‖ • dy) = dy := hJ_inv dy hdy_orth
  have hJGP : Jᵀ * G_Y * rayleighOrthProjMatrix G_Y x = Jᵀ * G_Y := by
    rw [Matrix.mul_assoc, rayleighOrthProjMatrix_selfAdjoint hpos x, ← Matrix.mul_assoc]
    have hPJ : rayleighOrthProjMatrix G_Y x * J = J := by
      ext i j; let e : Fin n → ℝ := fun k ↦ if k = j then 1 else 0
      have he := rayleighOrthProjMatrix_mulVec_eq_self G_Y x (hJ_orth e)
      rw [Matrix.mulVec_mulVec] at he; simpa [Matrix.mulVec, dotProduct, e] using congrFun he i
    rw [← Matrix.transpose_mul, hPJ]
  have hJGP_vec : ∀ u : Fin n → ℝ,
      Jᵀ *ᵥ (G_Y *ᵥ (rayleighOrthProjMatrix G_Y x *ᵥ u)) = Jᵀ *ᵥ (G_Y *ᵥ u) := fun u ↦ by
    rw [mulVec_mulVec_apply G_Y (rayleighOrthProjMatrix G_Y x) u,
      mulVec_mulVec_apply Jᵀ (G_Y * rayleighOrthProjMatrix G_Y x) u,
      ← Matrix.mul_assoc, hJGP, ← mulVec_mulVec_apply]
  have hsol : eigPullbackMetric H ε x *ᵥ (‖x‖ • dy) = -(rayleighGrad H x).ofLp := by
    rw [eigPullbackMetric_def, pullbackMetricMatrix_def, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hJdy]
    dsimp only [dy]
    rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_neg, hJGP_vec,
      mulVec_mulVec_apply G_Y G_Y⁻¹ g_Lbar, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec,
      show Jᵀ *ᵥ g_Lbar = (coordJacobianMatrix rayleighRefMap x)ᵀ *ᵥ
        (2 • (Matrix.toEuclideanLin H (rayleighRefMap x)).ofLp) from rfl,
      coordJacobianMatrix_rayleighRefMap_transpose_mulVec hH hx]
  refine ⟨hsol, ?_, ?_⟩
  · intro dx hdx
    have heq1 : Jᵀ *ᵥ (G_Y *ᵥ (J *ᵥ dx)) = -(rayleighGrad H x).ofLp := by
      rw [eigPullbackMetric_def, pullbackMetricMatrix_def, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec] at hdx
      exact hdx
    have heq2 : Jᵀ *ᵥ (G_Y *ᵥ dy) = -(rayleighGrad H x).ofLp := by
      rw [eigPullbackMetric_def, pullbackMetricMatrix_def, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hJdy] at hsol
      exact hsol
    have hdiff : Jᵀ *ᵥ (G_Y *ᵥ (J *ᵥ dx - dy)) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, heq1, heq2, sub_self]
    have hu_orth : x.ofLp ⬝ᵥ (J *ᵥ dx - dy) = 0 := by
      rw [dotProduct_sub, hJ_orth dx, hdy_orth, sub_zero]
    have hzero : (J *ᵥ dx - dy) ⬝ᵥ (G_Y *ᵥ (J *ᵥ dx - dy)) = 0 := by
      conv_lhs => arg 1; rw [← hJ_inv (J *ᵥ dx - dy) hu_orth]
      rw [mulVec_dotProduct, hdiff, dotProduct_zero]
    by_contra hne
    have hpos_quad : 0 < (J *ᵥ dx - dy) ⬝ᵥ (G_Y *ᵥ (J *ᵥ dx - dy)) :=
      hpos.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    linarith
  · intro m J_sub hJ_sub hrange
    dsimp only [dy]; rw [metricOrthProjMatrix_eq_rayleighOrthProjMatrix hpos hx hJ_sub hrange]

/-- **Rank-deficient pseudoinverse pushforward theorem for `eigPullbackMetric`**: for symmetric
`H`, `PosDef` `G_Y := regHessianMatrix H ε`, and `x ≠ 0`, let
`dx_pinv := pinvPullbackNgdDir J G_Y g_Lbar` where `J := coordJacobianMatrix rayleighRefMap x`
and `g_Lbar := (2 • Matrix.toEuclideanLin H (rayleighRefMap x)).ofLp`. Then `dx_pinv` solves the
singular normal equation `eigPullbackMetric H ε x *ᵥ dx_pinv = -(rayleighGrad H x).ofLp`, is
orthogonal to the radial kernel `ℝ x`, pushes forward to `-rangeOrthProjMatrix J G_Y *ᵥ
(G_Y⁻¹ *ᵥ g_Lbar)`, coincides with `‖x‖ • (-rayleighOrthProjMatrix G_Y x *ᵥ (G_Y⁻¹ *ᵥ g_Lbar))`,
and achieves strict descent whenever `rayleighGrad H x ≠ 0`. -/
theorem eigPullbackMetric_pinv_pushforward {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {ε : ℝ} (hpos : (regHessianMatrix H ε).PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    let J := coordJacobianMatrix rayleighRefMap x
    let G_Y := regHessianMatrix H ε
    let g_Lbar := (2 • Matrix.toEuclideanLin H (rayleighRefMap x)).ofLp
    let dx_pinv := pinvPullbackNgdDir J G_Y g_Lbar
    eigPullbackMetric H ε x *ᵥ dx_pinv = -(rayleighGrad H x).ofLp ∧
      x.ofLp ⬝ᵥ dx_pinv = 0 ∧
      J *ᵥ dx_pinv = -rangeOrthProjMatrix J G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar) ∧
      rangeOrthProjMatrix J G_Y = rayleighOrthProjMatrix G_Y x ∧
      dx_pinv = ‖x‖ • (-rayleighOrthProjMatrix G_Y x *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)) ∧
      (rayleighGrad H x ≠ 0 → (rayleighGrad H x).ofLp ⬝ᵥ dx_pinv < 0) := by
  intro J G_Y g_Lbar dx_pinv
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnormal_raw : pullbackMetricMatrix J G_Y *ᵥ dx_pinv = -(Jᵀ *ᵥ g_Lbar) :=
    pullbackMetricMatrix_mulVec_pinvPullbackNgdDir J hpos g_Lbar
  have hgrad_eq : Jᵀ *ᵥ g_Lbar = (rayleighGrad H x).ofLp :=
    coordJacobianMatrix_rayleighRefMap_transpose_mulVec hH hx
  have hnormal : eigPullbackMetric H ε x *ᵥ dx_pinv = -(rayleighGrad H x).ofLp := by
    rw [eigPullbackMetric_def, hnormal_raw, hgrad_eq]
  have hx_ker : x.ofLp ∈ LinearMap.ker (CFC.sqrt G_Y * J).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
    have hJx : J *ᵥ x.ofLp = 0 := by
      rw [coordJacobianMatrix_rayleighRefMap_mulVec hx x.ofLp, dotProduct_self_ofLp,
        div_self (pow_ne_zero 2 hn), one_smul, sub_self, smul_zero]
    rw [hJx, Matrix.mulVec_zero]
  have horth_ker : x.ofLp ⬝ᵥ dx_pinv = 0 := pinvPullbackNgdDir_orth_ker J G_Y g_Lbar hx_ker
  have hpush_range : J *ᵥ dx_pinv = -rangeOrthProjMatrix J G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar) :=
    mulVec_eq_neg_rangeOrthProjMatrix_of_pullbackMetricMatrix hpos g_Lbar dx_pinv hnormal_raw
  have hproj_eq : rangeOrthProjMatrix J G_Y = rayleighOrthProjMatrix G_Y x :=
    rangeOrthProjMatrix_eq_rayleighOrthProjMatrix hpos hx
  have hdx_eq : dx_pinv = ‖x‖ • (-rayleighOrthProjMatrix G_Y x *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)) := by
    have hJdx : J *ᵥ dx_pinv = -rayleighOrthProjMatrix G_Y x *ᵥ (G_Y⁻¹ *ᵥ g_Lbar) := by
      rw [hpush_range, Matrix.neg_mulVec, hproj_eq, ← Matrix.neg_mulVec]
    have hJdx_mul : J *ᵥ dx_pinv = (‖x‖⁻¹) • dx_pinv := by
      rw [coordJacobianMatrix_rayleighRefMap_mulVec hx dx_pinv, horth_ker, zero_div, zero_smul,
        sub_zero]
    have hscaled := congrArg (‖x‖ • ·) (hJdx_mul.symm.trans hJdx)
    rwa [smul_smul, mul_inv_cancel₀ hn, one_smul] at hscaled
  refine ⟨hnormal, horth_ker, hpush_range, hproj_eq, hdx_eq, fun hgrad ↦ ?_⟩
  have hgrad_ne : Jᵀ *ᵥ g_Lbar ≠ 0 := by
    rw [hgrad_eq]; exact fun h0 ↦ hgrad ((WithLp.equiv 2 (Fin n → ℝ)).injective h0)
  have hlt := dotProduct_neg_pullbackNgd_lt_zero hpos hgrad_ne dx_pinv hnormal_raw
  rwa [hgrad_eq] at hlt

/-- Concrete `Fin 2` indefinite symmetric matrix witness (`H = diag(1, -2)`, `ε = 3`,
`x = (1, 1)`): `H` is symmetric indefinite, `G_Y` is `PosDef`, `eigPullbackMetric H 3 x` is
`PosSemidef` with kernel `ℝ x` and tangent value `5 / 2`, and along `ι : t ↦ (1, t)` at `t₀ = 1`
the pullback metric is `PosDef` with nonzero pushforward `(-6 / (5 * √2), 6 / (5 * √2))`. -/
theorem eigPullbackMetric_indefinite_witness_fin_two :
    let H : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then (1 : ℝ) else -2) else 0
    let x : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
    let v : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, -1]
    let G_Y := regHessianMatrix H 3
    let ι : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ EuclideanSpace.single 0 (1 : ℝ) + t 0 • EuclideanSpace.single 1 (1 : ℝ)
    let t₀ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1]
    let J_sub := coordJacobianMatrix (rayleighRefMap ∘ ι) t₀
    let g_Lbar := (2 • Matrix.toEuclideanLin H (rayleighRefMap x)).ofLp
    H.IsSymm ∧ ¬ H.PosDef ∧ G_Y.PosDef ∧
      eigPullbackMetric H 3 x =
        (5 / 8 : ℝ) • Matrix.of (fun i j : Fin 2 ↦ if i = j then 1 else -1) ∧
      (eigPullbackMetric H 3 x).IsSymm ∧ (eigPullbackMetric H 3 x).PosSemidef ∧
      eigPullbackMetric H 3 x *ᵥ x.ofLp = 0 ∧
      v.ofLp ⬝ᵥ (eigPullbackMetric H 3 x *ᵥ v.ofLp) = 5 / 2 ∧
      Function.Injective J_sub.mulVecLin ∧ (pullbackMetricMatrix J_sub G_Y).PosDef ∧
      J_sub *ᵥ (- (pullbackMetricMatrix J_sub G_Y)⁻¹ *ᵥ (J_subᵀ *ᵥ g_Lbar)) =
        - metricOrthProjMatrix J_sub G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar) ∧
      (- metricOrthProjMatrix J_sub G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)) 0 = -6 / (5 * ‖x‖) := by
  intro H x v G_Y ι t₀ J_sub g_Lbar
  have hH_symm : H.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hH_not_pd : ¬ H.PosDef := by
    intro hpd; let e1 : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    have he1 : e1 ≠ 0 := fun h0 ↦ by have := congrFun h0 1; simp [e1] at this
    have hpos := hpd.dotProduct_mulVec_pos he1; change 0 < e1 ⬝ᵥ (H *ᵥ e1) at hpos
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, H, Matrix.of_apply, e1] at hpos
    norm_num at hpos
  have hGY_pd : G_Y.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isSymm_regHessianMatrix hH_symm 3, fun u hu ↦ ?_⟩; change 0 < u ⬝ᵥ (G_Y *ᵥ u)
    rw [show u ⬝ᵥ (G_Y *ᵥ u) = 4 * u 0 ^ 2 + u 1 ^ 2 by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, G_Y, regHessianMatrix_apply, H,
        Matrix.of_apply]; norm_num; ring]
    have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra! h0; exact hu (funext fun i ↦ by fin_cases i <;> simp [h0])
    rcases hne with h0 | h1 <;> positivity
  have hx0 : x 0 = 1 := rfl; have hx1 : x 1 = 1 := rfl
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have := congrFun (congrArg WithLp.ofLp h0) 0; simp [hx0] at this
  have hnorm_sq : ‖x‖ ^ 2 = 2 := by rw [norm_sq_euclideanSpace_eq_sum]; simp [hx0, hx1]; norm_num
  have hnorm_pos : 0 < ‖x‖ :=
    lt_of_le_of_ne (norm_nonneg x) fun h ↦ by rw [← h] at hnorm_sq; norm_num at hnorm_sq
  have hnorm_cube : ‖x‖ ^ 3 = 2 * ‖x‖ := by rw [pow_succ, hnorm_sq, mul_comm]
  have hJ_eq : ∀ α i : Fin 2, coordJacobianMatrix rayleighRefMap x α i =
      (if α = i then 1 else -1) / (2 * ‖x‖) := fun α i ↦ by
    rw [coordJacobianMatrix_rayleighRefMap_apply hx_ne α i, hnorm_cube]
    fin_cases α <;> fin_cases i <;> simp [hx0, hx1] <;> field_simp <;> ring
  have hmetric_eq : eigPullbackMetric H 3 x =
      (5 / 8 : ℝ) • Matrix.of (fun i j : Fin 2 ↦ if i = j then 1 else -1) := by
    ext i j; rw [eigPullbackMetric_def, pullbackMetricMatrix_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    simp only [Fin.sum_univ_two, hJ_eq, regHessianMatrix_apply, H, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> norm_num <;> field_simp <;> rw [hnorm_sq] <;> norm_num
  have hv_quad : v.ofLp ⬝ᵥ (eigPullbackMetric H 3 x *ᵥ v.ofLp) = 5 / 2 := by
    rw [hmetric_eq]; have hv0 : v 0 = 1 := rfl; have hv1 : v 1 = -1 := rfl
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    change v 0 * ((5 / 8 : ℝ) * 1 * v 0 + (5 / 8 : ℝ) * -1 * v 1) +
      v 1 * ((5 / 8 : ℝ) * -1 * v 0 + (5 / 8 : ℝ) * 1 * v 1) = 5 / 2
    rw [hv0, hv1]; norm_num
  have hι_fderiv := (hasFDerivAt_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t₀).add
    ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  have hι_t0 : ι t₀ = x := by
    ext i; fin_cases i <;> simp [ι, t₀, EuclideanSpace.single, hx0, hx1]
  have href_diff : DifferentiableAt ℝ (rayleighRefMap (n := 2)) (ι t₀) := by
    rw [hι_t0]; exact (hasFDerivAt_rayleighRefMap hx_ne).differentiableAt
  have hJ_sub_eq : J_sub =
      coordJacobianMatrix rayleighRefMap x * coordJacobianMatrix ι t₀ := by
    dsimp only [J_sub]; rw [coordJacobianMatrix_comp href_diff hι_fderiv.differentiableAt, hι_t0]
  have hJι_eq : ∀ α : Fin 2, coordJacobianMatrix ι t₀ α 0 = if α = 0 then 0 else 1 := fun α ↦ by
    have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ ι z α) _ t₀ :=
      (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp
        (x := t₀) hι_fderiv
    rw [coordJacobianMatrix_apply, hproj.fderiv]; fin_cases α <;> simp [EuclideanSpace.single]
  have hJ_sub_entry : ∀ α : Fin 2, J_sub α 0 = (if α = 0 then -1 else 1) / (2 * ‖x‖) := fun α ↦ by
    rw [hJ_sub_eq, Matrix.mul_apply, Fin.sum_univ_two, hJ_eq α 0, hJ_eq α 1, hJι_eq 0, hJι_eq 1]
    fin_cases α <;> simp
  have hJ_sub_inj : Function.Injective J_sub.mulVecLin := by
    refine (injective_iff_map_eq_zero J_sub.mulVecLin).2 fun u hu ↦ ?_
    ext i; fin_cases i; have h0 := congrFun hu 0
    simp only [Pi.zero_apply] at h0; change (∑ j : Fin 1, J_sub 0 j * u j) = 0 at h0
    rw [Fin.sum_univ_one, hJ_sub_entry 0] at h0
    exact (mul_eq_zero.mp h0).resolve_left (div_ne_zero (by norm_num) (by positivity))
  have hpull_pd := posDef_pullbackMetricMatrix hGY_pd hJ_sub_inj
  have hpush := mulVec_neg_inv_pullbackMetricMatrix hGY_pd hJ_sub_inj g_Lbar
  have hrange : ∀ w : Fin 2 → ℝ, (∃ u : Fin 1 → ℝ, J_sub *ᵥ u = w) ↔ x.ofLp ⬝ᵥ w = 0 := by
    intro w; constructor
    · rintro ⟨u, rfl⟩
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_one, hJ_sub_entry,
        hx0, hx1]; norm_num; ring
    · intro hw; refine ⟨fun _ ↦ (2 * ‖x‖) * w 1, ?_⟩
      ext i; have hw01 : w 0 + w 1 = 0 := by simpa [dotProduct, Fin.sum_univ_two, hx0, hx1] using hw
      fin_cases i
      · dsimp; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hJ_sub_entry 0, ↓reduceIte]
        field_simp; linarith
      · dsimp; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hJ_sub_entry 1,
          Fin.reduceEq, ↓reduceIte]; field_simp
  have hproj_eq := metricOrthProjMatrix_eq_rayleighOrthProjMatrix hGY_pd hx_ne hJ_sub_inj hrange
  let G_Y_inv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then (1 / 4 : ℝ) else 1) else 0
  have hGY_inv_eq : G_Y⁻¹ = G_Y_inv := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, G_Y, G_Y_inv, regHessianMatrix_apply, H] <;> norm_num)
  have hpush_val : (- metricOrthProjMatrix J_sub G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)) 0 =
      -6 / (5 * ‖x‖) := by
    rw [hproj_eq, rayleighOrthProjMatrix_def, hGY_inv_eq]
    have hg0 : g_Lbar 0 = 2 / ‖x‖ := by
      dsimp only [g_Lbar]; simp [Matrix.mulVec, dotProduct, H, hx0]; ring
    have hg1 : g_Lbar 1 = -4 / ‖x‖ := by
      dsimp only [g_Lbar]; simp [Matrix.mulVec, dotProduct, H, hx1]; ring
    rw [Matrix.neg_mulVec, Pi.neg_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      vecMulVec_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two, G_Y_inv, Matrix.of_apply, hx0, hx1, hg0, hg1, ↓reduceIte]
    norm_num; field_simp; ring
  exact ⟨hH_symm, hH_not_pd, hGY_pd, hmetric_eq, isSymm_eigPullbackMetric hH_symm 3 x,
    posSemidef_eigPullbackMetric H hGY_pd x, eigPullbackMetric_mulVec_self H 3 x,
    hv_quad, hJ_sub_inj, hpull_pd, hpush, hpush_val⟩

end RayleighPullbackMetric

end Papers.arxiv_2210_02764

end

end
