module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ibrahim Ekren, Xin Zhang,
   "A PDE approach for regret bounds under partial monitoring", arXiv:2209.01256,
   https://arxiv.org/abs/2209.01256. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2209_01256.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Spatial Derivatives, Derivative Blowup Growth, and Step Taylor Remainder Bounds

Formalization of the Euclidean gradient and Hessian representations, the space-time derivative
blowup growth condition, the one-step Taylor remainder bound, and the asymptotic vanishing of
cumulative Taylor error terms from Section 4 of Bayraktar, Ekren, and Zhang, *A PDE approach for
regret bounds under partial monitoring* (`arXiv:2209.01256v1`, `arXiv:2209.01256`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_01256.spatialGrad`, `Papers.arxiv_2209_01256.hessianMatrix`: Euclidean
  spatial gradient vector $\partial_x \phi(t, x)$ and spatial Hessian matrix
  $D^2_{xx} \phi(t, x)$, together with Riesz/bilinear representations, shift-equivariance
  identities, $1$-Lipschitz regularity under coordinate nonnegativity, symmetry, and Laplacian
  trace identity.
- `Papers.arxiv_2209_01256.HasDerivativeGrowth`: space-time regularity and blowup growth
  condition near $t = 1$.
- `Papers.arxiv_2209_01256.taylorErrorTerm`,
  `Papers.arxiv_2209_01256.phi_step_taylor_decomp`,
  `Papers.arxiv_2209_01256.abs_phi_step_taylor_sub_le`: step Taylor integral identity and
  quantitative remainder estimate uniform up to the terminal step $n = T - 1$.
- `Papers.arxiv_2209_01256.sum_taylorErrorTerm_le`,
  `Papers.arxiv_2209_01256.tendsto_sum_taylorErrorTerm_zero`: logarithmic bound and vanishing
  limit $\lim_{T \to \infty} \sum_{n=0}^{T-1} O(T, n) = 0$.

## Source correspondence

- `BEZ_verification_sep1.tex` (`arXiv:2209.01256v1`):
  - Eq. `\label{eq:upperderivative}` (L656–658): `HasDerivativeGrowth`.
  - Eq. `\label{eq:f1}` (L679–685): `phi_step_taylor_decomp`.
  - Eqs. (L689–693) & Eq. `\label{eq:errorterm}` (L696): `taylorErrorTerm`,
    `abs_phi_step_taylor_sub_le`.
  - Cumulative vanishing limit (L713): `sum_taylorErrorTerm_le`,
    `tendsto_sum_taylorErrorTerm_zero`.

## Formalization notes

None for the Taylor remainder and cumulative error estimates themselves; see
`Papers/arxiv_2209_01256/README.md` (`## Formalization Notes`) for statement notes elsewhere in
the paper.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set intervalIntegral
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2209_01256

/-! ### Spatial Gradient Vector and Hessian Matrix on $\mathbb{R}^K$ -/

section SpatialDerivatives

private lemma euclidean_eq_sum_basisVec {K : ℕ} (v : EuclideanSpace ℝ (Fin K)) :
    v = ∑ i : Fin K, v i • basisVec K i := by
  ext k
  simp [WithLp.ofLp_sum]

/-- Spatial gradient vector $\partial_x \phi(t, x) \in \mathbb{R}^K$ with coordinates
$D_x \phi(t, x)(e_i)$. -/
def spatialGrad {K : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun i ↦ fderiv ℝ (φ t) x (basisVec K i))

/-- Unfolding formula for `spatialGrad`. -/
lemma spatialGrad_def {K : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    spatialGrad φ t x = WithLp.toLp 2 (fun i ↦ fderiv ℝ (φ t) x (basisVec K i)) := rfl

@[simp, grind =] lemma spatialGrad_apply {K : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin K)) (i : Fin K) :
    spatialGrad φ t x i = fderiv ℝ (φ t) x (basisVec K i) := rfl

/-- Euclidean inner product with `spatialGrad φ t x` represents `fderiv ℝ (φ t) x`. -/
theorem inner_spatialGrad_eq_fderiv {K : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ) (t : ℝ)
    (x v : EuclideanSpace ℝ (Fin K)) :
    ⟪spatialGrad φ t x, v⟫_ℝ = fderiv ℝ (φ t) x v := by
  conv_rhs => rw [euclidean_eq_sum_basisVec v]
  rw [map_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, spatialGrad_apply, real_inner_eq_re_inner ℝ, RCLike.inner_apply,
    conj_trivial, RCLike.re_to_real]

/-- Under translation equivariance along `onesVec K`, the coordinates of `spatialGrad φ t x`
sum to `1`. -/
theorem sum_spatialGrad_eq_one_of_shift {K : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin K)} (hφ : DifferentiableAt ℝ (φ t) x)
    (hshift : ∀ c : ℝ, φ t (x + c • onesVec K) = φ t x + c) :
    ∑ i : Fin K, spatialGrad φ t x i = 1 := by
  have hd : HasDerivAt (fun c : ℝ ↦ φ t (x + c • onesVec K))
      (fderiv ℝ (φ t) x (onesVec K)) 0 := by
    have hfd : HasFDerivAt (φ t) (fderiv ℝ (φ t) x) (x + (0 : ℝ) • onesVec K) := by
      simpa using hφ.hasFDerivAt
    have hl : HasDerivAt (fun c : ℝ ↦ x + c • onesVec K) (onesVec K) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (onesVec K)).const_add x
    exact hfd.comp_hasDerivAt (0 : ℝ) hl
  have hd' : HasDerivAt (fun c : ℝ ↦ φ t (x + c • onesVec K)) 1 0 := by
    simp_rw [hshift]
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (φ t x)
  have heq : fderiv ℝ (φ t) x (onesVec K) = 1 := hd.unique hd'
  rw [← heq, onesVec_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [spatialGrad_apply, basisVec_def]

/-- If `φ t` is differentiable at `x`, has nonnegative gradient coordinates at `x`, and satisfies
unit shift equivariance along `onesVec K`, then `‖spatialGrad φ t x‖ ≤ 1`. -/
theorem norm_spatialGrad_le_one_of_nonneg_of_shift {K : ℕ}
    {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin K)}
    (hφ : DifferentiableAt ℝ (φ t) x) (hnonneg : ∀ i : Fin K, 0 ≤ spatialGrad φ t x i)
    (hshift : ∀ c : ℝ, φ t (x + c • onesVec K) = φ t x + c) :
    ‖spatialGrad φ t x‖ ≤ 1 := by
  have hsum := sum_spatialGrad_eq_one_of_shift hφ hshift
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
  calc ∑ i : Fin K, ‖spatialGrad φ t x i‖ ^ 2
      ≤ ∑ i : Fin K, spatialGrad φ t x i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi0 : 0 ≤ spatialGrad φ t x i := hnonneg i
        have hi1 : spatialGrad φ t x i ≤ 1 := by
          rw [← hsum]
          exact Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
        rw [Real.norm_of_nonneg hi0, sq]
        exact mul_le_of_le_one_right hi0 hi1
    _ = 1 := hsum

/-- If `φ t` is differentiable on $\mathbb{R}^K$ with nonnegative spatial gradient coordinates
and unit shift equivariance along `onesVec K`, then `φ t` is $1$-Lipschitz in the Euclidean
norm. -/
theorem lipschitzWith_one_of_spatialGrad_nonneg_of_shift {K : ℕ}
    {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} {t : ℝ} (hφ : Differentiable ℝ (φ t))
    (hnonneg : ∀ x : EuclideanSpace ℝ (Fin K), ∀ i : Fin K, 0 ≤ spatialGrad φ t x i)
    (hshift : ∀ (x : EuclideanSpace ℝ (Fin K)) (c : ℝ), φ t (x + c • onesVec K) = φ t x + c)
    (x y : EuclideanSpace ℝ (Fin K)) :
    |φ t x - φ t y| ≤ ‖x - y‖ := by
  have hnorm : ∀ z : EuclideanSpace ℝ (Fin K), ‖fderiv ℝ (φ t) z‖ ≤ 1 := fun z ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [Real.norm_eq_abs, ← inner_spatialGrad_eq_fderiv, one_mul]
    exact (abs_real_inner_le_norm (spatialGrad φ t z) v).trans
      (mul_le_of_le_one_left (norm_nonneg v)
        (norm_spatialGrad_le_one_of_nonneg_of_shift (hφ z) (hnonneg z) (hshift z)))
  simpa only [Real.norm_eq_abs, one_mul] using
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hφ z) (fun z _ ↦ hnorm z)
      (mem_univ y) (mem_univ x)

/-- Spatial Hessian matrix $D^2_{xx} \phi(t, x) \in \mathbb{R}^{K \times K}$ with entries
$D^2_x \phi(t, x)(e_i, e_j)$. -/
def hessianMatrix {K : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin K)) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ (φ t)) x (basisVec K i) (basisVec K j)

/-- Unfolding formula for `hessianMatrix`. -/
lemma hessianMatrix_def {K : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    hessianMatrix φ t x =
      Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ (φ t)) x (basisVec K i) (basisVec K j) := rfl

@[simp, grind =] lemma hessianMatrix_apply {K : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin K)) (i j : Fin K) :
    hessianMatrix φ t x i j = fderiv ℝ (fderiv ℝ (φ t)) x (basisVec K i) (basisVec K j) := rfl

/-- Symmetry of `hessianMatrix φ t x` when `φ t` is $C^2$ at `x`. -/
theorem isSymm_hessianMatrix {K : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin K)} (hφ : ContDiffAt ℝ 2 (φ t) x) :
    (hessianMatrix φ t x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, hessianMatrix_apply]
  exact (hφ.isSymmSndFDerivAt (by simp)).eq (basisVec K j) (basisVec K i)

/-- Bilinear form identity $\langle u, D^2_{xx} \phi(t, x) v \rangle = D^2_x \phi(t, x)(u, v)$. -/
theorem inner_toEuclideanLin_hessianMatrix_eq_fderiv2 {K : ℕ}
    (φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ) (t : ℝ) (x u v : EuclideanSpace ℝ (Fin K)) :
    ⟪u, Matrix.toEuclideanLin (hessianMatrix φ t x) v⟫_ℝ =
      fderiv ℝ (fderiv ℝ (φ t)) x u v := by
  rw [PiLp.inner_apply]
  conv_rhs => rw [euclidean_eq_sum_basisVec u, euclidean_eq_sum_basisVec v]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hessianMatrix_apply,
    map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The trace of `hessianMatrix φ t x` equals the Euclidean Laplacian
$\Delta (\phi(t, \cdot))(x)$. -/
theorem trace_hessianMatrix_eq_laplacian {K : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    (hessianMatrix φ t x).trace = Laplacian.laplacian (φ t) x := by
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (φ t)
    (EuclideanSpace.basisFun (Fin K) ℝ)) x
  rw [hlap, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, hessianMatrix_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, EuclideanSpace.basisFun_apply, basisVec_def]

/-- Under unit shift equivariance along `onesVec K`, the Hessian matrix annihilates `onesVec K`. -/
theorem hessianMatrix_mulVec_onesVec_eq_zero {K : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ}
    {t : ℝ} (hφ : ContDiff ℝ 2 (φ t))
    (hshift : ∀ (x : EuclideanSpace ℝ (Fin K)) (c : ℝ), φ t (x + c • onesVec K) = φ t x + c)
    (x : EuclideanSpace ℝ (Fin K)) :
    Matrix.toEuclideanLin (hessianMatrix φ t x) (onesVec K) = 0 := by
  have h1 : ContDiff ℝ 1 (φ t) := hφ.of_le one_le_two
  have hdf : DifferentiableAt ℝ (fderiv ℝ (φ t)) x :=
    ((contDiff_succ_iff_fderiv.mp hφ).2.2.differentiable one_ne_zero) x
  have hconst : ∀ y : EuclideanSpace ℝ (Fin K), fderiv ℝ (φ t) y (onesVec K) = 1 := fun y ↦ by
    have hsum := sum_spatialGrad_eq_one_of_shift (h1.differentiable one_ne_zero y) (hshift y)
    rw [onesVec_def, map_sum]
    simpa [spatialGrad_apply, basisVec_def] using hsum
  ext i
  rw [PiLp.zero_apply]
  have hinner : ⟪basisVec K i, Matrix.toEuclideanLin (hessianMatrix φ t x) (onesVec K)⟫_ℝ =
      Matrix.toEuclideanLin (hessianMatrix φ t x) (onesVec K) i := by
    rw [PiLp.inner_apply]
    simp [basisVec_apply]
  rw [← hinner, inner_toEuclideanLin_hessianMatrix_eq_fderiv2]
  let ev : (EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (onesVec K)
  have hf1 : HasFDerivAt (fun y ↦ ev (fderiv ℝ (φ t) y))
      (ev.comp (fderiv ℝ (fderiv ℝ (φ t)) x)) x :=
    ev.hasFDerivAt.comp x hdf.hasFDerivAt
  have hf2 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin K) ↦ (1 : ℝ))
      (0 : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ) x := hasFDerivAt_const 1 x
  have heq : (fun y ↦ ev (fderiv ℝ (φ t) y)) = fun _ ↦ (1 : ℝ) := funext hconst
  rw [heq] at hf1
  have hzero := ContinuousLinearMap.ext_iff.mp (hf1.unique hf2) (basisVec K i)
  simpa [ev] using hzero

/-- Under unit shift equivariance along `onesVec K`, the Hessian quadratic form takes equal
values on complementary indicator vectors `subsetVec K jᶜ` and `subsetVec K j`. -/
theorem inner_hessianMatrix_subsetVec_compl {K : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ}
    {t : ℝ} (hφ : ContDiff ℝ 2 (φ t))
    (hshift : ∀ (x : EuclideanSpace ℝ (Fin K)) (c : ℝ), φ t (x + c • onesVec K) = φ t x + c)
    (x : EuclideanSpace ℝ (Fin K)) (j : Finset (Fin K)) :
    ⟪subsetVec K jᶜ, Matrix.toEuclideanLin (hessianMatrix φ t x) (subsetVec K jᶜ)⟫_ℝ =
      ⟪subsetVec K j, Matrix.toEuclideanLin (hessianMatrix φ t x) (subsetVec K j)⟫_ℝ := by
  let L := Matrix.toEuclideanLin (hessianMatrix φ t x)
  have hsub : subsetVec K jᶜ = onesVec K - subsetVec K j :=
    eq_sub_of_add_eq' (subsetVec_add_compl K j)
  have hzero : L (onesVec K) = 0 := hessianMatrix_mulVec_onesVec_eq_zero hφ hshift x
  have hsymm : ⟪onesVec K, L (subsetVec K j)⟫_ℝ = 0 := by
    rw [inner_toEuclideanLin_hessianMatrix_eq_fderiv2,
      (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq,
      ← inner_toEuclideanLin_hessianMatrix_eq_fderiv2, hzero, inner_zero_right]
  change ⟪subsetVec K jᶜ, L (subsetVec K jᶜ)⟫_ℝ = ⟪subsetVec K j, L (subsetVec K j)⟫_ℝ
  rw [hsub, map_sub, hzero, zero_sub, inner_neg_right, inner_sub_left, hsymm, zero_sub, neg_neg]

end SpatialDerivatives

/-! ### Space-Time Derivative Blowup Growth Condition -/

section DerivativeGrowth

/-- Space-time regularity and derivative blowup condition on $[0, 1) \times \mathbb{R}^K$:
joint continuity up to $t = 1$, joint $C^3$ smoothness on $(-\varepsilon, 1) \times \mathbb{R}^K$,
and blowup bounds $|\partial^2_{tt} \phi(t, x)| \le C (1 - t)^{-3/2}$ and
$\lVert D^3_x \phi(t, x) \rVert + \lVert \partial_t D_x \phi(t, x) \rVert \le C (1 - t)^{-1}$. -/
def HasDerivativeGrowth {K : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ) (C : ℝ) : Prop :=
  0 < C ∧
  ContinuousOn (Function.uncurry φ) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
  (∃ ε > 0, ContDiffOn ℝ 3 (Function.uncurry φ) (Set.Ioo (-ε) 1 ×ˢ Set.univ)) ∧
  ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin K),
    |iteratedDeriv 2 (fun τ ↦ φ τ x) t| ≤ C * (1 - t) ^ (-(3 : ℝ) / 2) ∧
    ‖iteratedFDeriv ℝ 3 (φ t) x‖ + ‖fderiv ℝ (fun τ ↦ fderiv ℝ (φ τ) x) t‖ ≤ C * (1 - t)⁻¹

/-- Unfolding formula for `HasDerivativeGrowth`. -/
lemma hasDerivativeGrowth_def {K : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ) (C : ℝ) :
    HasDerivativeGrowth φ C =
      (0 < C ∧
        ContinuousOn (Function.uncurry φ) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
        (∃ ε > 0, ContDiffOn ℝ 3 (Function.uncurry φ) (Set.Ioo (-ε) 1 ×ˢ Set.univ)) ∧
        ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin K),
          |iteratedDeriv 2 (fun τ ↦ φ τ x) t| ≤ C * (1 - t) ^ (-(3 : ℝ) / 2) ∧
          ‖iteratedFDeriv ℝ 3 (φ t) x‖ + ‖fderiv ℝ (fun τ ↦ fderiv ℝ (φ τ) x) t‖ ≤
            C * (1 - t)⁻¹) := rfl

@[simp, grind =] lemma hasDerivativeGrowth_iff {K : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ)
    (C : ℝ) :
    HasDerivativeGrowth φ C ↔
      0 < C ∧
      ContinuousOn (Function.uncurry φ) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
      (∃ ε > 0, ContDiffOn ℝ 3 (Function.uncurry φ) (Set.Ioo (-ε) 1 ×ˢ Set.univ)) ∧
      ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin K),
        |iteratedDeriv 2 (fun τ ↦ φ τ x) t| ≤ C * (1 - t) ^ (-(3 : ℝ) / 2) ∧
        ‖iteratedFDeriv ℝ 3 (φ t) x‖ + ‖fderiv ℝ (fun τ ↦ fderiv ℝ (φ τ) x) t‖ ≤
          C * (1 - t)⁻¹ := Iff.rfl

end DerivativeGrowth

/-! ### Step Taylor Expansion and Remainder Estimate -/

section StepTaylorRemainder

/-- Step Taylor error bound $O(T, n)$ at horizon $T$ and step $n$. -/
def taylorErrorTerm (C : ℝ) (T n : ℕ) : ℝ :=
  C * ((∫ s in (0 : ℝ)..(1 / (T : ℝ)),
          (1 / (T : ℝ) - s) / (1 - (n : ℝ) / (T : ℝ) - s) ^ ((3 : ℝ) / 2)) +
        Real.sqrt T * (∫ s in (0 : ℝ)..(1 / (T : ℝ)),
          (1 / (T : ℝ) - s) / (1 - (n : ℝ) / (T : ℝ) - s)) +
        1 / ((T : ℝ) ^ ((3 : ℝ) / 2) * (1 - (n : ℝ) / (T : ℝ))))

/-- Unfolding formula for `taylorErrorTerm`. -/
lemma taylorErrorTerm_def (C : ℝ) (T n : ℕ) :
    taylorErrorTerm C T n =
      C * ((∫ s in (0 : ℝ)..(1 / (T : ℝ)),
              (1 / (T : ℝ) - s) / (1 - (n : ℝ) / (T : ℝ) - s) ^ ((3 : ℝ) / 2)) +
            Real.sqrt T * (∫ s in (0 : ℝ)..(1 / (T : ℝ)),
              (1 / (T : ℝ) - s) / (1 - (n : ℝ) / (T : ℝ) - s)) +
            1 / ((T : ℝ) ^ ((3 : ℝ) / 2) * (1 - (n : ℝ) / (T : ℝ)))) := rfl

private lemma taylorErrorTerm_mul_one (C : ℝ) (T n : ℕ) :
    taylorErrorTerm C T n = C * taylorErrorTerm 1 T n := by simp [taylorErrorTerm_def]

/-- Nonnegativity of `taylorErrorTerm C T n` for `0 ≤ C`, `0 < T`, and `n < T`. -/
theorem taylorErrorTerm_nonneg {C : ℝ} (hC : 0 ≤ C) {T n : ℕ} (hT : 0 < T) (hn : n < T) :
    0 ≤ taylorErrorTerm C T n := by
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hn_le : (n : ℝ) / (T : ℝ) + 1 / (T : ℝ) ≤ 1 := by
    rw [← add_div, div_le_one hTR]; exact_mod_cast Nat.succ_le_of_lt hn
  have hsub_pos : 0 < 1 - (n : ℝ) / (T : ℝ) :=
    sub_pos.mpr ((div_lt_one hTR).mpr (by exact_mod_cast hn))
  have hI1 : 0 ≤ ∫ s in (0 : ℝ)..(1 / (T : ℝ)),
      (1 / (T : ℝ) - s) / (1 - (n : ℝ) / (T : ℝ) - s) ^ ((3 : ℝ) / 2) :=
    intervalIntegral.integral_nonneg (by positivity) fun s hs ↦
      div_nonneg (sub_nonneg.mpr hs.2) (Real.rpow_nonneg (by linarith [hs.2]) _)
  have hI2 : 0 ≤ ∫ s in (0 : ℝ)..(1 / (T : ℝ)),
      (1 / (T : ℝ) - s) / (1 - (n : ℝ) / (T : ℝ) - s) :=
    intervalIntegral.integral_nonneg (by positivity) fun s hs ↦
      div_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.2])
  rw [taylorErrorTerm_def]
  exact mul_nonneg hC (add_nonneg (add_nonneg hI1 (mul_nonneg (Real.sqrt_nonneg _) hI2))
    (by positivity))

private lemma one_dim_taylor_two {f f' f'' : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ s ∈ Set.Icc 0 r, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Set.Icc 0 r, HasDerivAt f' (f'' s) s)
    (hf'' : ContinuousOn f'' (Set.Icc 0 r)) :
    f r - f 0 - r * f' 0 = ∫ s in (0 : ℝ)..r, (r - s) * f'' s := by
  have hu : uIcc (0 : ℝ) r = Set.Icc 0 r := uIcc_of_le hr
  have hf'_int : IntervalIntegrable f' volume 0 r :=
    ContinuousOn.intervalIntegrable (hu ▸ fun s hs ↦ (hf' s hs).continuousAt.continuousWithinAt)
  have hf''_int : IntervalIntegrable f'' volume 0 r := ContinuousOn.intervalIntegrable (hu ▸ hf'')
  have hftc : ∫ s in (0 : ℝ)..r, f' s = f r - f 0 :=
    integral_eq_sub_of_hasDerivAt (fun s hs ↦ hf s (hu ▸ hs)) hf'_int
  have hibp : ∫ s in (0 : ℝ)..r, f' s * 1 =
      f' r * (r - r) - f' 0 * (0 - r) - ∫ s in (0 : ℝ)..r, f'' s * (s - r) :=
    integral_mul_deriv_eq_deriv_mul (fun s hs ↦ hf' s (hu ▸ hs))
      (fun s _ ↦ (hasDerivAt_id s).sub_const r) hf''_int intervalIntegrable_const
  have heq : (∫ s in (0 : ℝ)..r, f'' s * (s - r)) = -∫ s in (0 : ℝ)..r, (r - s) * f'' s := by
    rw [← intervalIntegral.integral_neg]
    exact integral_congr fun s _ ↦ by ring
  linarith [show (∫ s in (0 : ℝ)..r, f' s * 1) = ∫ s in (0 : ℝ)..r, f' s by simp]

private lemma contDiff_spatial_of_growth {K : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ}
    {C : ℝ} (hφ : HasDerivativeGrowth φ C) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ContDiff ℝ 3 (φ t) := by
  obtain ⟨_, _, ⟨ε, hε, hC3⟩, _⟩ := hφ
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (hC3.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
    ⟨⟨by linarith [ht.1], ht.2⟩, mem_univ x⟩)).comp x (contDiff_const.prodMk contDiff_id).contDiffAt

private lemma deriv_time_eq_fderiv_uncurry {K : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ}
    {τ : ℝ} {z : EuclideanSpace ℝ (Fin K)}
    (hd : DifferentiableAt ℝ (Function.uncurry φ) (τ, z)) :
    deriv (fun u ↦ φ u z) τ = fderiv ℝ (Function.uncurry φ) (τ, z) (1, 0) := by
  have hp : HasDerivAt (fun u : ℝ ↦ (u, z)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin K))) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ z)
  exact (hd.hasFDerivAt.comp_hasDerivAt τ hp).deriv

private lemma fderiv_space_eq_fderiv_uncurry {K : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ}
    {τ : ℝ} {z : EuclideanSpace ℝ (Fin K)}
    (hd : DifferentiableAt ℝ (Function.uncurry φ) (τ, z)) :
    fderiv ℝ (φ τ) z =
      (fderiv ℝ (Function.uncurry φ) (τ, z)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin K))) := by
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin K) ↦ (τ, y))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin K))) z :=
    (hasFDerivAt_const τ z).prodMk (hasFDerivAt_id z)
  exact (hd.hasFDerivAt.comp z hp).fderiv

private lemma spatial_taylor_decomp {K : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} {C : ℝ}
    (hφ : HasDerivativeGrowth φ C) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (x w : EuclideanSpace ℝ (Fin K)) :
    φ t (x + w) - φ t x - ⟪spatialGrad φ t x, w⟫_ℝ -
        (1 / 2 : ℝ) * ⟪w, Matrix.toEuclideanLin (hessianMatrix φ t x) w⟫_ℝ =
      ∫ s in (0 : ℝ)..1, (1 - s) *
        (⟪w, Matrix.toEuclideanLin (hessianMatrix φ t (x + s • w)) w⟫_ℝ -
          ⟪w, Matrix.toEuclideanLin (hessianMatrix φ t x) w⟫_ℝ) := by
  have hg3 : ContDiff ℝ 3 (φ t) := contDiff_spatial_of_growth hφ ht
  have hg1 : Differentiable ℝ (φ t) := (hg3.of_le (by norm_num)).differentiable one_ne_zero
  have hg2 : ContDiff ℝ 2 (fderiv ℝ (φ t)) := hg3.fderiv_right (m := 2) (by norm_num)
  have hg2_diff : Differentiable ℝ (fderiv ℝ (φ t)) := hg2.differentiable two_ne_zero
  have hg3_cont : Continuous (fderiv ℝ (fderiv ℝ (φ t))) := hg2.continuous_fderiv two_ne_zero
  let f₀ : ℝ → ℝ := fun s ↦ φ t (x + s • w)
  let f₁ : ℝ → ℝ := fun s ↦ fderiv ℝ (φ t) (x + s • w) w
  let f₂ : ℝ → ℝ := fun s ↦ fderiv ℝ (fderiv ℝ (φ t)) (x + s • w) w w
  have hγ : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ x + u • w) w s := fun s ↦ by
    simpa using ((hasDerivAt_id s).smul_const w).const_add x
  have hf₀ : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f₀ (f₁ s) s := fun s _ ↦
    (hg1 (x + s • w)).hasFDerivAt.comp_hasDerivAt s (hγ s)
  have hf₁ : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ s) s := fun s _ ↦ by
    change HasDerivAt (fun u : ℝ ↦ (ContinuousLinearMap.apply ℝ ℝ w) (fderiv ℝ (φ t) (x + u • w)))
      (((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ (φ t)) (x + s • w))) w) s
    exact ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (x + s • w)
      (hg2_diff (x + s • w)).hasFDerivAt).comp_hasDerivAt s (hγ s)
  have hf₂_cont : Continuous f₂ :=
    (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
      ((ContinuousLinearMap.apply ℝ _ w).continuous.comp
        (hg3_cont.comp (continuous_const.add (continuous_id.smul continuous_const))))
  have htay := one_dim_taylor_two zero_le_one hf₀ hf₁ hf₂_cont.continuousOn
  have hconst_int : ∫ s in (0 : ℝ)..1, (1 - s) * f₂ 0 = (1 / 2 : ℝ) * f₂ 0 := by
    have : (fun s : ℝ ↦ (1 - s) * f₂ 0) = fun s ↦ f₂ 0 - f₂ 0 * id s := funext fun s ↦ by
      simp only [id_eq]; ring
    rw [this, intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_id.const_mul _).intervalIntegrable 0 1), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul]
    change (1 - 0) • f₂ 0 - f₂ 0 * ∫ x in (0 : ℝ)..1, x = 1 / 2 * f₂ 0
    rw [integral_id]
    simp; ring
  have hsub_int : (∫ s in (0 : ℝ)..1, (1 - s) * f₂ s) - (1 / 2 : ℝ) * f₂ 0 =
      ∫ s in (0 : ℝ)..1, (1 - s) * (f₂ s - f₂ 0) := by
    rw [← hconst_int, ← intervalIntegral.integral_sub
      (f := fun s ↦ (1 - s) * f₂ s) (g := fun s ↦ (1 - s) * f₂ 0)
      (((continuous_const.sub continuous_id).mul hf₂_cont).intervalIntegrable 0 1)
      (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)]
    exact integral_congr fun s _ ↦ by ring
  simp only [f₀, f₁, f₂, zero_smul, add_zero, one_smul, one_mul,
    ← inner_spatialGrad_eq_fderiv, ← inner_toEuclideanLin_hessianMatrix_eq_fderiv2] at htay hsub_int
  linarith

private lemma abs_spatial_taylor_le {K : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} {C : ℝ}
    (hφ : HasDerivativeGrowth φ C) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (x w : EuclideanSpace ℝ (Fin K)) :
    |φ t (x + w) - φ t x - ⟪spatialGrad φ t x, w⟫_ℝ -
        (1 / 2 : ℝ) * ⟪w, Matrix.toEuclideanLin (hessianMatrix φ t x) w⟫_ℝ| ≤
      C * (1 - t)⁻¹ * ‖w‖ ^ 3 := by
  rw [spatial_taylor_decomp hφ ht x w]
  have hg3 : ContDiff ℝ 3 (φ t) := contDiff_spatial_of_growth hφ ht
  have hd2 : Differentiable ℝ (iteratedFDeriv ℝ 2 (φ t)) :=
    hg3.differentiable_iteratedFDeriv (by norm_num)
  have hbound3 : ∀ z : EuclideanSpace ℝ (Fin K),
      ‖fderiv ℝ (iteratedFDeriv ℝ 2 (φ t)) z‖ ≤ C * (1 - t)⁻¹ := fun z ↦ by
    rw [norm_fderiv_iteratedFDeriv]
    linarith [(hφ.2.2.2 t ht z).2, norm_nonneg (fderiv ℝ (fun τ ↦ fderiv ℝ (φ τ) z) t)]
  have hC_nn : 0 ≤ C * (1 - t)⁻¹ :=
    mul_nonneg hφ.1.le (inv_nonneg.mpr (sub_nonneg.mpr ht.2.le))
  have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |(1 - s) * (⟪w, Matrix.toEuclideanLin (hessianMatrix φ t (x + s • w)) w⟫_ℝ -
          ⟪w, Matrix.toEuclideanLin (hessianMatrix φ t x) w⟫_ℝ)| ≤
        C * (1 - t)⁻¹ * ‖w‖ ^ 3 := fun s hs ↦ by
    have hs1 : |1 - s| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]; linarith [hs.1]
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hd2 z)
      (fun z _ ↦ hbound3 z) (mem_univ x) (mem_univ (x + s • w))
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1,
      ← TauCeti.norm_fderiv_fderiv_sub] at hmv
    have hbilin : |⟪w, Matrix.toEuclideanLin (hessianMatrix φ t (x + s • w)) w⟫_ℝ -
          ⟪w, Matrix.toEuclideanLin (hessianMatrix φ t x) w⟫_ℝ| ≤
        (C * (1 - t)⁻¹ * (s * ‖w‖)) * ‖w‖ * ‖w‖ := by
      rw [inner_toEuclideanLin_hessianMatrix_eq_fderiv2,
        inner_toEuclideanLin_hessianMatrix_eq_fderiv2, ← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm₂
        (fderiv ℝ (fderiv ℝ (φ t)) (x + s • w) - fderiv ℝ (fderiv ℝ (φ t)) x) w w).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hmv (norm_nonneg w)) (norm_nonneg w))
    rw [abs_mul]
    calc |1 - s| * |⟪w, Matrix.toEuclideanLin (hessianMatrix φ t (x + s • w)) w⟫_ℝ -
            ⟪w, Matrix.toEuclideanLin (hessianMatrix φ t x) w⟫_ℝ|
        ≤ 1 * ((C * (1 - t)⁻¹ * (s * ‖w‖)) * ‖w‖ * ‖w‖) :=
          mul_le_mul hs1 hbilin (abs_nonneg _) zero_le_one
      _ = s * (C * (1 - t)⁻¹ * ‖w‖ ^ 3) := by ring
      _ ≤ 1 * (C * (1 - t)⁻¹ * ‖w‖ ^ 3) :=
          mul_le_mul_of_nonneg_right hs.2 (mul_nonneg hC_nn (pow_nonneg (norm_nonneg w) 3))
      _ = C * (1 - t)⁻¹ * ‖w‖ ^ 3 := one_mul _
  have hc : Continuous fun s : ℝ ↦
      ⟪w, Matrix.toEuclideanLin (hessianMatrix φ t (x + s • w)) w⟫_ℝ := by
    simp_rw [inner_toEuclideanLin_hessianMatrix_eq_fderiv2]
    exact (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
      ((ContinuousLinearMap.apply ℝ _ w).continuous.comp
        (((hg3.fderiv_right (m := 2) (by norm_num)).continuous_fderiv two_ne_zero).comp
          (continuous_const.add (continuous_id.smul continuous_const))))
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ (1 - s) * (⟪w, Matrix.toEuclideanLin (hessianMatrix φ t (x + s • w)) w⟫_ℝ -
        ⟪w, Matrix.toEuclideanLin (hessianMatrix φ t x) w⟫_ℝ)) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul (hc.sub continuous_const)).intervalIntegrable 0 1
  exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one hint.abs intervalIntegrable_const hpoint).trans
      (by simp))

private lemma abs_deriv_time_sub_le {K : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} {C : ℝ}
    (hφ : HasDerivativeGrowth φ C) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (x w : EuclideanSpace ℝ (Fin K)) :
    |deriv (fun τ ↦ φ τ (x + w)) t - deriv (fun τ ↦ φ τ x) t| ≤ C * (1 - t)⁻¹ * ‖w‖ := by
  let E := EuclideanSpace ℝ (Fin K)
  let F : ℝ × E → ℝ := Function.uncurry φ
  obtain ⟨hC0, _, ⟨ε, hε, hC3⟩, hbounds⟩ := hφ
  have ht_mem : t ∈ Set.Ioo (-ε) 1 := ⟨by linarith [ht.1], ht.2⟩
  have hF_at : ∀ τ ∈ Set.Ioo (-ε) 1, ∀ z : E, ContDiffAt ℝ 3 F (τ, z) := fun τ hτ z ↦
    hC3.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hτ, mem_univ z⟩)
  let inrL : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  let ev10 : ((ℝ × E) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))
  have hg_fderiv : ∀ z : E, HasFDerivAt (fun y : E ↦ deriv (fun τ ↦ φ τ y) t)
      (ev10.comp ((fderiv ℝ (fderiv ℝ F) (t, z)).comp inrL)) z := fun z ↦ by
    have hdt_eq : ∀ y : E, deriv (fun τ ↦ φ τ y) t = ev10 (fderiv ℝ F (t, y)) := fun y ↦
      deriv_time_eq_fderiv_uncurry (((hF_at t ht_mem y).of_le (by norm_num)).differentiableAt
        one_ne_zero)
    simp_rw [hdt_eq]
    have hdfF : DifferentiableAt ℝ (fderiv ℝ F) (t, z) :=
      ((hF_at t ht_mem z).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact (ev10.hasFDerivAt.comp (t, z) hdfF.hasFDerivAt).comp z
      ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
  have hg_norm : ∀ z : E,
      ‖ev10.comp ((fderiv ℝ (fderiv ℝ F) (t, z)).comp inrL)‖ ≤ C * (1 - t)⁻¹ := fun z ↦ by
    have hsymm : IsSymmSndFDerivAt ℝ F (t, z) :=
      ((hF_at t ht_mem z).of_le (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp)
    have hdfF : DifferentiableAt ℝ (fderiv ℝ F) (t, z) :=
      ((hF_at t ht_mem z).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    let compInr : ((ℝ × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip inrL
    have hdx_eq : (fun τ : ℝ ↦ fderiv ℝ (φ τ) z) =ᶠ[𝓝 t]
        fun τ : ℝ ↦ compInr (fderiv ℝ F (τ, z)) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_mem) fun τ hτ ↦
        fderiv_space_eq_fderiv_uncurry
          (((hF_at τ hτ z).of_le (by norm_num)).differentiableAt one_ne_zero)
    have hinl : HasFDerivAt (fun τ : ℝ ↦ (τ, z)) (ContinuousLinearMap.inl ℝ ℝ E) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const (z : E) t)
    have hmixed : HasFDerivAt (fun τ : ℝ ↦ fderiv ℝ (φ τ) z)
        (compInr.comp ((fderiv ℝ (fderiv ℝ F) (t, z)).comp (ContinuousLinearMap.inl ℝ ℝ E))) t :=
      ((compInr.hasFDerivAt.comp (t, z) hdfF.hasFDerivAt).comp t hinl).congr_of_eventuallyEq hdx_eq
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hC0.le (inv_nonneg.mpr (sub_nonneg.mpr ht.2.le))) fun u ↦ ?_
    have heval : (ev10.comp ((fderiv ℝ (fderiv ℝ F) (t, z)).comp inrL)) u =
        (fderiv ℝ (fun τ : ℝ ↦ fderiv ℝ (φ τ) z) t 1) u := by
      rw [hmixed.fderiv]
      exact hsymm.eq (0, u) (1, 0)
    rw [heval]
    have h2 : ‖fderiv ℝ (fun τ : ℝ ↦ fderiv ℝ (φ τ) z) t‖ ≤ C * (1 - t)⁻¹ := by
      linarith [(hbounds t ht z).2, norm_nonneg (iteratedFDeriv ℝ 3 (φ t) z)]
    calc ‖(fderiv ℝ (fun τ : ℝ ↦ fderiv ℝ (φ τ) z) t 1) u‖
        ≤ ‖fderiv ℝ (fun τ : ℝ ↦ fderiv ℝ (φ τ) z) t 1‖ * ‖u‖ :=
          ContinuousLinearMap.le_opNorm _ u
      _ ≤ (‖fderiv ℝ (fun τ : ℝ ↦ fderiv ℝ (φ τ) z) t‖ * ‖(1 : ℝ)‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ 1) (norm_nonneg u)
      _ ≤ C * (1 - t)⁻¹ * ‖u‖ := by
          rw [norm_one, mul_one]; exact mul_le_mul_of_nonneg_right h2 (norm_nonneg u)
  simpa only [Real.norm_eq_abs, add_sub_cancel_left] using
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ (hg_fderiv z).differentiableAt)
      (fun z _ ↦ by rw [(hg_fderiv z).fderiv]; exact hg_norm z) (mem_univ x) (mem_univ (x + w))

private lemma intervalIntegrable_first_kernel {T n : ℕ} (hT : 0 < T) (hn : n < T) :
    IntervalIntegrable
      (fun s : ℝ ↦ (1 / (T : ℝ) - s) / (1 - (n : ℝ) / (T : ℝ) - s) ^ ((3 : ℝ) / 2))
      volume 0 (1 / (T : ℝ)) := by
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  by_cases hn1 : n + 1 < T
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by positivity)]
    refine (continuousOn_const.sub continuousOn_id).div
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by norm_num))
      fun s hs ↦ ?_
    have hlt : (n : ℝ) / (T : ℝ) + 1 / (T : ℝ) < 1 := by
      rw [← add_div, div_lt_one hTR]; exact_mod_cast hn1
    exact (Real.rpow_pos_of_pos (by linarith [hs.2]) _).ne'
  · have hneq : n + 1 = T := Nat.le_antisymm (Nat.succ_le_of_lt hn) (not_lt.mp hn1)
    have hbase : 1 - (n : ℝ) / (T : ℝ) = 1 / (T : ℝ) := by
      have : (n : ℝ) + 1 = T := by exact_mod_cast hneq
      field_simp; linarith
    have hint_sub : IntervalIntegrable (fun s : ℝ ↦ (1 / (T : ℝ) - s) ^ (-(1 : ℝ) / 2))
        volume 0 (1 / (T : ℝ)) := by
      have hc := ((intervalIntegrable_rpow' (a := 0) (b := 1 / (T : ℝ))
        (r := -(1 : ℝ) / 2) (by norm_num)).comp_sub_left (1 / (T : ℝ))).symm
      simpa using hc
    refine hint_sub.congr fun s hs ↦ ?_
    rw [uIoc_of_le (by positivity)] at hs
    rw [hbase]
    rcases lt_or_eq_of_le hs.2 with hslt | rfl
    · have hu : 0 < 1 / (T : ℝ) - s := sub_pos.mpr hslt
      conv_rhs => arg 1; rw [← Real.rpow_one (1 / (T : ℝ) - s)]
      rw [← Real.rpow_sub hu]
      norm_num
    · simp [Real.zero_rpow (by norm_num : (-(1 : ℝ) / 2) ≠ 0)]

private lemma abs_temporal_taylor_le {K : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} {C : ℝ}
    (hφ : HasDerivativeGrowth φ C) {T n : ℕ} (hT : 0 < T) (hn : n < T)
    (y : EuclideanSpace ℝ (Fin K)) :
    |φ (((n + 1 : ℕ) : ℝ) / (T : ℝ)) y - φ ((n : ℝ) / (T : ℝ)) y -
        (T : ℝ)⁻¹ * deriv (fun τ ↦ φ τ y) ((n : ℝ) / (T : ℝ))| ≤
      C * ∫ s in (0 : ℝ)..(1 / (T : ℝ)),
        (1 / (T : ℝ) - s) / (1 - (n : ℝ) / (T : ℝ) - s) ^ ((3 : ℝ) / 2) := by
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  set tn : ℝ := (n : ℝ) / (T : ℝ)
  set h : ℝ := 1 / (T : ℝ)
  have hh : 0 < h := by positivity
  have htn_mem : tn ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one hTR).mpr (by exact_mod_cast hn)⟩
  have htn_add : tn + h ≤ 1 := by
    dsimp [tn, h]; rw [← add_div, div_le_one hTR]; exact_mod_cast Nat.succ_le_of_lt hn
  obtain ⟨hC0, hcont, ⟨ε, hε, hC3⟩, hbounds⟩ := hφ
  let M : ℝ → ℝ := fun s ↦ (h - s) / (1 - tn - s) ^ ((3 : ℝ) / 2)
  have hM_int : IntervalIntegrable M volume 0 h := intervalIntegrable_first_kernel hT hn
  let g : ℝ → ℝ := fun τ ↦ φ τ y
  have hg_c3 : ContDiffOn ℝ 3 g (Set.Ioo (-ε) 1) :=
    hC3.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun τ hτ ↦ ⟨hτ, mem_univ y⟩
  have hr_bound : ∀ r ∈ Set.Ioo (0 : ℝ) h,
      |g (tn + r) - g tn - r * deriv g tn| ≤ C * ∫ s in (0 : ℝ)..h, M s := by
    intro r hr
    have hsub : ∀ s ∈ Set.Icc (0 : ℝ) r, tn + s ∈ Set.Ioo (-ε) 1 := fun s hs ↦
      ⟨by linarith [htn_mem.1, hs.1], by linarith [hs.2, hr.2, htn_add]⟩
    have hg_at : ∀ s ∈ Set.Icc (0 : ℝ) r, ContDiffAt ℝ 3 g (tn + s) := fun s hs ↦
      hg_c3.contDiffAt (isOpen_Ioo.mem_nhds (hsub s hs))
    have hf₀ : ∀ s ∈ Set.Icc (0 : ℝ) r,
        HasDerivAt (fun s ↦ g (tn + s)) (deriv g (tn + s)) s := fun s hs ↦ by
      have hd : DifferentiableAt ℝ g (tn + s) :=
        ((hg_at s hs).of_le (by norm_num)).differentiableAt one_ne_zero
      exact (hd.hasDerivAt.comp s ((hasDerivAt_id s).const_add tn)).congr_deriv (mul_one _)
    have hf₁ : ∀ s ∈ Set.Icc (0 : ℝ) r,
        HasDerivAt (fun s ↦ deriv g (tn + s)) (iteratedDeriv 2 g (tn + s)) s := fun s hs ↦ by
      have hd' : DifferentiableAt ℝ (deriv g) (tn + s) :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp (tn + s)
          (((hg_at s hs).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hd'.hasDerivAt.comp s ((hasDerivAt_id s).const_add tn)).congr_deriv (mul_one _)
    have hf₂_cont : ContinuousOn (fun s ↦ iteratedDeriv 2 g (tn + s)) (Set.Icc 0 r) := by
      have hc_on : ContinuousOn (iteratedDeriv 2 g) (Set.Ioo (-ε) 1) :=
        (hg_c3.continuousOn_iteratedDerivWithin (by norm_num) isOpen_Ioo.uniqueDiffOn).congr
          (iteratedDerivWithin_of_isOpen isOpen_Ioo).symm
      exact hc_on.comp (continuous_const.add continuous_id).continuousOn hsub
    have htay := one_dim_taylor_two hr.1.le hf₀ hf₁ hf₂_cont
    simp only [add_zero] at htay
    rw [htay]
    have hM_r : IntervalIntegrable M volume 0 r :=
      hM_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hh.le]; exact ⟨hr.1.le, hr.2.le⟩))
    have hM_rh : IntervalIntegrable M volume r h :=
      hM_int.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hh.le]; exact ⟨hr.1.le, hr.2.le⟩))
    have hint_lhs : IntervalIntegrable
        (fun s ↦ (r - s) * iteratedDeriv 2 g (tn + s)) volume 0 r := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hr.1.le]
      exact (continuousOn_const.sub continuousOn_id).mul hf₂_cont
    calc |∫ s in (0 : ℝ)..r, (r - s) * iteratedDeriv 2 g (tn + s)|
        ≤ ∫ s in (0 : ℝ)..r, |(r - s) * iteratedDeriv 2 g (tn + s)| :=
          intervalIntegral.abs_integral_le_integral_abs hr.1.le
      _ ≤ ∫ s in (0 : ℝ)..r, C * M s := by
          refine intervalIntegral.integral_mono_on hr.1.le hint_lhs.abs (hM_r.const_mul C)
            fun s hs ↦ ?_
          have hts : tn + s ∈ Set.Ico (0 : ℝ) 1 :=
            ⟨by linarith [htn_mem.1, hs.1], by linarith [hs.2, hr.2, htn_add]⟩
          have hb := (hbounds (tn + s) hts y).1
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
          calc (r - s) * |iteratedDeriv 2 g (tn + s)|
              ≤ (r - s) * (C * (1 - (tn + s)) ^ (-(3 : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hs.2)
            _ = C * ((r - s) / (1 - tn - s) ^ ((3 : ℝ) / 2)) := by
                rw [show 1 - (tn + s) = 1 - tn - s by ring,
                  show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring,
                  Real.rpow_neg (by linarith [hts.2]), div_eq_mul_inv]
                ring
            _ ≤ C * M s :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right (by linarith [hr.2])
                    (Real.rpow_nonneg (by linarith [hts.2]) _)) hC0.le
      _ = C * ∫ s in (0 : ℝ)..r, M s := intervalIntegral.integral_const_mul C _
      _ ≤ C * ∫ s in (0 : ℝ)..h, M s := by
          refine mul_le_mul_of_nonneg_left ?_ hC0.le
          rw [← integral_add_adjacent_intervals hM_r hM_rh]
          have hnn : 0 ≤ ∫ s in r..h, M s :=
            intervalIntegral.integral_nonneg hr.2.le fun s hs ↦
              div_nonneg (sub_nonneg.mpr hs.2) (Real.rpow_nonneg (by linarith [hs.2, htn_add]) _)
          linarith
  have htend_g : Tendsto (fun r : ℝ ↦ g (tn + r)) (𝓝[<] h) (𝓝 (g (tn + h))) := by
    have hc : ContinuousWithinAt (Function.uncurry φ) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (tn + h, y) :=
      hcont _ ⟨⟨by linarith [htn_mem.1, hh.le], htn_add⟩, mem_univ y⟩
    change Tendsto (Function.uncurry φ ∘ fun r : ℝ ↦ (tn + r, y)) (𝓝[<] h)
      (𝓝 (Function.uncurry φ (tn + h, y)))
    refine hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · exact ((continuous_const.add continuous_id).prodMk
        continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hh] with r hr
      exact ⟨⟨by linarith [htn_mem.1, hr.1.le], by linarith [hr.2.le, htn_add]⟩, mem_univ y⟩
  have htend_lhs : Tendsto (fun r : ℝ ↦ |g (tn + r) - g tn - r * deriv g tn|) (𝓝[<] h)
      (𝓝 |g (tn + h) - g tn - h * deriv g tn|) :=
    (continuous_abs.tendsto _).comp ((htend_g.sub tendsto_const_nhds).sub
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul tendsto_const_nhds))
  have htn1 : ((n + 1 : ℕ) : ℝ) / (T : ℝ) = tn + h := by dsimp [tn, h]; push_cast; ring
  rw [htn1, show (T : ℝ)⁻¹ = h by simp [h]]
  exact le_of_tendsto htend_lhs
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT hh) fun r hr ↦ hr_bound r hr)

/-- Exact one-step Taylor integral decomposition for interior steps `n + 1 < T`. -/
theorem phi_step_taylor_decomp {K : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} {C : ℝ}
    (hφ : HasDerivativeGrowth φ C) {T n : ℕ} (hT : 0 < T) (hn : n + 1 < T)
    (x v : EuclideanSpace ℝ (Fin K)) :
    φ (((n + 1 : ℕ) : ℝ) / (T : ℝ)) (x + (Real.sqrt T)⁻¹ • v) - φ ((n : ℝ) / (T : ℝ)) x =
      (Real.sqrt T)⁻¹ * ⟪spatialGrad φ ((n : ℝ) / (T : ℝ)) x, v⟫_ℝ +
      (T : ℝ)⁻¹ * (deriv (fun τ ↦ φ τ x) ((n : ℝ) / (T : ℝ)) +
        (1 / 2 : ℝ) * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ ((n : ℝ) / (T : ℝ)) x) v⟫_ℝ) +
      (T : ℝ)⁻¹ * (∫ s in (0 : ℝ)..1,
        (deriv (fun τ ↦ φ τ (x + (s / Real.sqrt T) • v)) (((n : ℝ) / (T : ℝ)) + s / (T : ℝ)) -
          deriv (fun τ ↦ φ τ x) ((n : ℝ) / (T : ℝ)))) +
      (Real.sqrt T)⁻¹ * (∫ s in (0 : ℝ)..1,
        (⟪spatialGrad φ (((n : ℝ) / (T : ℝ)) + s / (T : ℝ)) (x + (s / Real.sqrt T) • v), v⟫_ℝ -
          ⟪spatialGrad φ ((n : ℝ) / (T : ℝ)) (x + (s / Real.sqrt T) • v), v⟫_ℝ)) +
      (T : ℝ)⁻¹ * (∫ s in (0 : ℝ)..1,
        (1 - s) * (⟪v, Matrix.toEuclideanLin
            (hessianMatrix φ ((n : ℝ) / (T : ℝ)) (x + (s / Real.sqrt T) • v)) v⟫_ℝ -
          ⟪v, Matrix.toEuclideanLin (hessianMatrix φ ((n : ℝ) / (T : ℝ)) x) v⟫_ℝ)) := by
  let E := EuclideanSpace ℝ (Fin K)
  let F : ℝ × E → ℝ := Function.uncurry φ
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  set tn : ℝ := (n : ℝ) / (T : ℝ)
  set w : E := (Real.sqrt T)⁻¹ • v
  have htn_mem : tn ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one hTR).mpr (by exact_mod_cast Nat.lt_of_succ_lt hn)⟩
  obtain ⟨ε, _, hC3⟩ := hφ.2.2.1
  have hseg_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (tn + s / (T : ℝ), x + s • w) ∈ Set.Ioo (-ε) 1 ×ˢ (Set.univ : Set E) := fun s hs ↦ by
    refine ⟨⟨by linarith [htn_mem.1, div_nonneg hs.1 hTR.le], ?_⟩, mem_univ _⟩
    have h1 : tn + s / (T : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / (T : ℝ) := by
      dsimp [tn]; rw [← add_div]
      exact div_le_div_of_nonneg_right (by push_cast; linarith [hs.2]) hTR.le
    exact h1.trans_lt ((div_lt_one hTR).mpr (by exact_mod_cast hn))
  have hsw : ∀ s : ℝ, (s / Real.sqrt T) • v = s • w := fun s ↦ by
    dsimp [w]; rw [smul_smul, div_eq_mul_inv]
  simp_rw [hsw]
  have hF_diff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ F (tn + s / (T : ℝ), x + s • w) :=
    fun s hs ↦ ((hC3.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (hseg_mem s hs))).of_le (by norm_num)).differentiableAt one_ne_zero
  have hγ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ φ (tn + s / (T : ℝ)) (x + s • w))
        ((T : ℝ)⁻¹ * deriv (fun τ ↦ φ τ (x + s • w)) (tn + s / (T : ℝ)) +
          ⟪spatialGrad φ (tn + s / (T : ℝ)) (x + s • w), w⟫_ℝ) s := fun s hs ↦ by
    have hpath1 : HasDerivAt (fun u : ℝ ↦ tn + u / (T : ℝ)) (T : ℝ)⁻¹ s := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id s).mul_const (T : ℝ)⁻¹).const_add tn
    have hpath2 : HasDerivAt (fun u : ℝ ↦ x + u • w) w s := by
      simpa using ((hasDerivAt_id s).smul_const w).const_add x
    have hpath : HasDerivAt (fun u : ℝ ↦ (tn + u / (T : ℝ), x + u • w))
        ((T : ℝ)⁻¹, w) s := hpath1.prodMk hpath2
    refine ((hF_diff s hs).hasFDerivAt.comp_hasDerivAt s hpath).congr_deriv ?_
    have h1 : (T : ℝ)⁻¹ = (T : ℝ)⁻¹ * 1 + 0 := by ring
    have h2 : w = (T : ℝ)⁻¹ • (0 : E) + w := by simp
    have hsplit : ((T : ℝ)⁻¹, w) = (T : ℝ)⁻¹ • ((1 : ℝ), (0 : E)) + ((0 : ℝ), w) :=
      Prod.ext h1 h2
    rw [hsplit, map_add, map_smul, smul_eq_mul, deriv_time_eq_fderiv_uncurry (hF_diff s hs),
      inner_spatialGrad_eq_fderiv, fderiv_space_eq_fderiv_uncurry (hF_diff s hs)]
    rfl
  have hcF : ContinuousOn (fun s : ℝ ↦ fderiv ℝ F (tn + s / (T : ℝ), x + s • w)) (Set.Icc 0 1) :=
    (hC3.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_univ) (by norm_num)).comp
      ((continuous_const.add (continuous_id.div_const _)).prodMk
        (continuous_const.add (continuous_id.smul continuous_const))).continuousOn hseg_mem
  have hdt_cont : ContinuousOn
      (fun s : ℝ ↦ deriv (fun τ ↦ φ τ (x + s • w)) (tn + s / (T : ℝ))) (Set.Icc 0 1) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))).continuous.comp_continuousOn hcF).congr
      fun s hs ↦ deriv_time_eq_fderiv_uncurry (hF_diff s hs)
  have hdx1_cont : ContinuousOn
      (fun s : ℝ ↦ ⟪spatialGrad φ (tn + s / (T : ℝ)) (x + s • w), v⟫_ℝ) (Set.Icc 0 1) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), v)).continuous.comp_continuousOn hcF).congr
      fun s hs ↦ by
        rw [inner_spatialGrad_eq_fderiv, fderiv_space_eq_fderiv_uncurry (hF_diff s hs)]; rfl
  have hdx_w_cont : ContinuousOn
      (fun s : ℝ ↦ ⟪spatialGrad φ (tn + s / (T : ℝ)) (x + s • w), w⟫_ℝ) (Set.Icc 0 1) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), w)).continuous.comp_continuousOn hcF).congr
      fun s hs ↦ by
        rw [inner_spatialGrad_eq_fderiv, fderiv_space_eq_fderiv_uncurry (hF_diff s hs)]; rfl
  have hg_c3_tn : ContDiff ℝ 3 (φ tn) := contDiff_spatial_of_growth hφ htn_mem
  have hdx0_cont : Continuous fun s : ℝ ↦ ⟪spatialGrad φ tn (x + s • w), v⟫_ℝ := by
    simp_rw [inner_spatialGrad_eq_fderiv]
    exact (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      ((hg_c3_tn.continuous_fderiv (by norm_num)).comp
        (continuous_const.add (continuous_id.smul continuous_const)))
  have hgrad_smul : ∀ τ : ℝ, ∀ y : E,
      ⟪spatialGrad φ τ y, w⟫_ℝ = (Real.sqrt T)⁻¹ * ⟪spatialGrad φ τ y, v⟫_ℝ := fun τ y ↦ by
    dsimp [w]; rw [inner_smul_right]
  have hhess_smul : ∀ y : E, ⟪w, Matrix.toEuclideanLin (hessianMatrix φ tn y) w⟫_ℝ =
      (T : ℝ)⁻¹ * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ tn y) v⟫_ℝ := fun y ↦ by
    dsimp [w]
    rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc, ← mul_inv,
      ← sq, Real.sq_sqrt hTR.le]
  have hftc_joint : ∫ s in (0 : ℝ)..1,
      ((T : ℝ)⁻¹ * deriv (fun τ ↦ φ τ (x + s • w)) (tn + s / (T : ℝ)) +
        (Real.sqrt T)⁻¹ * ⟪spatialGrad φ (tn + s / (T : ℝ)) (x + s • w), v⟫_ℝ) =
      φ (((n + 1 : ℕ) : ℝ) / (T : ℝ)) (x + w) - φ tn x := by
    have h1 := integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hγ_deriv s (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs))
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
        exact (continuousOn_const.mul hdt_cont).add hdx_w_cont))
    have htn1 : tn + 1 / (T : ℝ) = ((n + 1 : ℕ) : ℝ) / (T : ℝ) := by dsimp [tn]; push_cast; ring
    rw [htn1] at h1
    simpa [hgrad_smul] using h1
  have hftc_space : (Real.sqrt T)⁻¹ * ∫ s in (0 : ℝ)..1, ⟪spatialGrad φ tn (x + s • w), v⟫_ℝ =
      φ tn (x + w) - φ tn x := by
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [← hgrad_smul]
    have hg1 : Differentiable ℝ (φ tn) :=
      (hg_c3_tn.of_le (by norm_num)).differentiable one_ne_zero
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ φ tn (x + s • w)) ⟪spatialGrad φ tn (x + s • w), w⟫_ℝ s := by
      intro s _
      rw [inner_spatialGrad_eq_fderiv]
      exact (hg1 (x + s • w)).hasFDerivAt.comp_hasDerivAt s
        (by simpa using ((hasDerivAt_id s).smul_const w).const_add x)
    simpa using integral_eq_sub_of_hasDerivAt hd
      (((continuous_const.mul hdx0_cont).congr fun s ↦ (hgrad_smul _ _).symm).intervalIntegrable
        0 1)
  have hsp_tay := spatial_taylor_decomp hφ htn_mem x w
  simp_rw [hgrad_smul, hhess_smul] at hsp_tay
  have hsp_int : ∫ s in (0 : ℝ)..1,
      (1 - s) * ((T : ℝ)⁻¹ * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ tn (x + s • w)) v⟫_ℝ -
        (T : ℝ)⁻¹ * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ tn x) v⟫_ℝ) =
      (T : ℝ)⁻¹ * ∫ s in (0 : ℝ)..1,
        (1 - s) * (⟪v, Matrix.toEuclideanLin (hessianMatrix φ tn (x + s • w)) v⟫_ℝ -
          ⟪v, Matrix.toEuclideanLin (hessianMatrix φ tn x) v⟫_ℝ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_congr fun s _ ↦ by ring
  rw [hsp_int] at hsp_tay
  have hint_dt : IntervalIntegrable
      (fun s : ℝ ↦ deriv (fun τ ↦ φ τ (x + s • w)) (tn + s / (T : ℝ))) volume 0 1 :=
    ContinuousOn.intervalIntegrable (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hdt_cont)
  have hint_dx1 : IntervalIntegrable
      (fun s : ℝ ↦ ⟪spatialGrad φ (tn + s / (T : ℝ)) (x + s • w), v⟫_ℝ) volume 0 1 :=
    ContinuousOn.intervalIntegrable (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hdx1_cont)
  have hint_dx0 : IntervalIntegrable
      (fun s : ℝ ↦ ⟪spatialGrad φ tn (x + s • w), v⟫_ℝ) volume 0 1 :=
    hdx0_cont.intervalIntegrable 0 1
  have hsplit_joint : ∫ s in (0 : ℝ)..1,
      ((T : ℝ)⁻¹ * deriv (fun τ ↦ φ τ (x + s • w)) (tn + s / (T : ℝ)) +
        (Real.sqrt T)⁻¹ * ⟪spatialGrad φ (tn + s / (T : ℝ)) (x + s • w), v⟫_ℝ) =
      (T : ℝ)⁻¹ * (∫ s in (0 : ℝ)..1, deriv (fun τ ↦ φ τ (x + s • w)) (tn + s / (T : ℝ))) +
        (Real.sqrt T)⁻¹ * ∫ s in (0 : ℝ)..1,
          ⟪spatialGrad φ (tn + s / (T : ℝ)) (x + s • w), v⟫_ℝ := by
    rw [integral_add (hint_dt.const_mul _) (hint_dx1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hsub_dt : ∫ s in (0 : ℝ)..1,
      (deriv (fun τ ↦ φ τ (x + s • w)) (tn + s / (T : ℝ)) - deriv (fun τ ↦ φ τ x) tn) =
      (∫ s in (0 : ℝ)..1, deriv (fun τ ↦ φ τ (x + s • w)) (tn + s / (T : ℝ))) -
        deriv (fun τ ↦ φ τ x) tn := by
    rw [integral_sub hint_dt intervalIntegrable_const, intervalIntegral.integral_const]; simp
  have hsub_dx : ∫ s in (0 : ℝ)..1,
      (⟪spatialGrad φ (tn + s / (T : ℝ)) (x + s • w), v⟫_ℝ -
        ⟪spatialGrad φ tn (x + s • w), v⟫_ℝ) =
      (∫ s in (0 : ℝ)..1, ⟪spatialGrad φ (tn + s / (T : ℝ)) (x + s • w), v⟫_ℝ) -
        ∫ s in (0 : ℝ)..1, ⟪spatialGrad φ tn (x + s • w), v⟫_ℝ :=
    integral_sub hint_dx1 hint_dx0
  rw [hsub_dt, hsub_dx]
  linarith [hftc_joint, hsplit_joint, hftc_space, hsp_tay]

/-- Uniform one-step Taylor remainder bound up to the terminal step `n = T - 1`. -/
theorem abs_phi_step_taylor_sub_le {K : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} {C : ℝ}
    (hφ : HasDerivativeGrowth φ C) {T n : ℕ} (hT : 0 < T) (hn : n < T)
    (x v : EuclideanSpace ℝ (Fin K)) (hv : ‖v‖ ≤ Real.sqrt K) :
    |φ (((n + 1 : ℕ) : ℝ) / (T : ℝ)) (x + (Real.sqrt T)⁻¹ • v) - φ ((n : ℝ) / (T : ℝ)) x -
        (Real.sqrt T)⁻¹ * ⟪spatialGrad φ ((n : ℝ) / (T : ℝ)) x, v⟫_ℝ -
        (T : ℝ)⁻¹ * (deriv (fun τ ↦ φ τ x) ((n : ℝ) / (T : ℝ)) +
          (1 / 2 : ℝ) * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ ((n : ℝ) / (T : ℝ)) x) v⟫_ℝ)| ≤
      taylorErrorTerm ((1 + Real.sqrt K + (K : ℝ) * Real.sqrt K) * C) T n := by
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqT : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.mpr hTR
  set tn : ℝ := (n : ℝ) / (T : ℝ)
  set w : EuclideanSpace ℝ (Fin K) := (Real.sqrt T)⁻¹ • v
  have htn_mem : tn ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one hTR).mpr (by exact_mod_cast hn)⟩
  have hgrad_w : ⟪spatialGrad φ tn x, w⟫_ℝ =
      (Real.sqrt T)⁻¹ * ⟪spatialGrad φ tn x, v⟫_ℝ := by dsimp [w]; rw [inner_smul_right]
  have hhess_w : ⟪w, Matrix.toEuclideanLin (hessianMatrix φ tn x) w⟫_ℝ =
      (T : ℝ)⁻¹ * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ tn x) v⟫_ℝ := by
    dsimp [w]
    rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc, ← mul_inv,
      ← sq, Real.sq_sqrt hTR.le]
  let R₁ := φ tn (x + w) - φ tn x - ⟪spatialGrad φ tn x, w⟫_ℝ -
    (1 / 2 : ℝ) * ⟪w, Matrix.toEuclideanLin (hessianMatrix φ tn x) w⟫_ℝ
  let R₂ := φ (((n + 1 : ℕ) : ℝ) / (T : ℝ)) (x + w) - φ tn (x + w) -
    (T : ℝ)⁻¹ * deriv (fun τ ↦ φ τ (x + w)) tn
  let R₃ := (T : ℝ)⁻¹ * (deriv (fun τ ↦ φ τ (x + w)) tn - deriv (fun τ ↦ φ τ x) tn)
  have hsplit : φ (((n + 1 : ℕ) : ℝ) / (T : ℝ)) (x + w) - φ tn x -
      (Real.sqrt T)⁻¹ * ⟪spatialGrad φ tn x, v⟫_ℝ -
      (T : ℝ)⁻¹ * (deriv (fun τ ↦ φ τ x) tn +
        (1 / 2 : ℝ) * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ tn x) v⟫_ℝ) =
      R₁ + R₂ + R₃ := by dsimp [R₁, R₂, R₃]; rw [hgrad_w, hhess_w]; ring
  have hw_norm : ‖w‖ ≤ Real.sqrt K / Real.sqrt T := by
    dsimp [w]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqT.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hsqT.le)
  have hT_mul : (T : ℝ) * Real.sqrt T = (T : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by ring, Real.rpow_add hTR, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hT32 : (Real.sqrt T) ^ 3 = (T : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (Real.sqrt T) ^ 3 = (Real.sqrt T) ^ 2 * Real.sqrt T := by ring
      _ = (T : ℝ) ^ ((3 : ℝ) / 2) := by rw [Real.sq_sqrt hTR.le, hT_mul]
  have hK32 : (Real.sqrt K) ^ 3 = (K : ℝ) * Real.sqrt K := by
    calc (Real.sqrt K) ^ 3 = (Real.sqrt K) ^ 2 * Real.sqrt K := by ring
      _ = (K : ℝ) * Real.sqrt K := by rw [Real.sq_sqrt (Nat.cast_nonneg K)]
  have h1tn_pos : 0 < 1 - tn := sub_pos.mpr htn_mem.2
  have hR₁ : |R₁| ≤ ((K : ℝ) * Real.sqrt K * C) *
      (1 / ((T : ℝ) ^ ((3 : ℝ) / 2) * (1 - tn))) := by
    have hw3 : ‖w‖ ^ 3 ≤ ((K : ℝ) * Real.sqrt K) / (T : ℝ) ^ ((3 : ℝ) / 2) := by
      calc ‖w‖ ^ 3 ≤ (Real.sqrt K / Real.sqrt T) ^ 3 :=
            pow_le_pow_left₀ (norm_nonneg w) hw_norm 3
        _ = ((K : ℝ) * Real.sqrt K) / (T : ℝ) ^ ((3 : ℝ) / 2) := by
            rw [div_pow, hK32, hT32]
    calc |R₁| ≤ C * (1 - tn)⁻¹ * ‖w‖ ^ 3 := abs_spatial_taylor_le hφ htn_mem x w
      _ ≤ C * (1 - tn)⁻¹ * (((K : ℝ) * Real.sqrt K) / (T : ℝ) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hw3 (by positivity [hφ.1])
      _ = ((K : ℝ) * Real.sqrt K * C) * (1 / ((T : ℝ) ^ ((3 : ℝ) / 2) * (1 - tn))) := by
          field_simp
  have hR₂ : |R₂| ≤ C * ∫ s in (0 : ℝ)..(1 / (T : ℝ)),
      (1 / (T : ℝ) - s) / (1 - tn - s) ^ ((3 : ℝ) / 2) :=
    abs_temporal_taylor_le hφ hT hn (x + w)
  have hR₃ : |R₃| ≤ (Real.sqrt K * C) * (1 / ((T : ℝ) ^ ((3 : ℝ) / 2) * (1 - tn))) := by
    dsimp [R₃]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hTR.le)]
    calc (T : ℝ)⁻¹ * |deriv (fun τ ↦ φ τ (x + w)) tn - deriv (fun τ ↦ φ τ x) tn|
        ≤ (T : ℝ)⁻¹ * (C * (1 - tn)⁻¹ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (abs_deriv_time_sub_le hφ htn_mem x w) (inv_nonneg.mpr hTR.le)
      _ ≤ (T : ℝ)⁻¹ * (C * (1 - tn)⁻¹ * (Real.sqrt K / Real.sqrt T)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hw_norm (by positivity [hφ.1])) (inv_nonneg.mpr hTR.le)
      _ = (Real.sqrt K * C) * (1 / ((T : ℝ) ^ ((3 : ℝ) / 2) * (1 - tn))) := by
          rw [← hT_mul]; field_simp
  set I₁ := ∫ s in (0 : ℝ)..(1 / (T : ℝ)),
    (1 / (T : ℝ) - s) / (1 - tn - s) ^ ((3 : ℝ) / 2)
  set I₂ := Real.sqrt T * ∫ s in (0 : ℝ)..(1 / (T : ℝ)),
    (1 / (T : ℝ) - s) / (1 - tn - s)
  set I₃ := 1 / ((T : ℝ) ^ ((3 : ℝ) / 2) * (1 - tn))
  have hn_le : tn + 1 / (T : ℝ) ≤ 1 := by
    dsimp [tn]; rw [← add_div, div_le_one hTR]; exact_mod_cast Nat.succ_le_of_lt hn
  have hI₁_nn : 0 ≤ I₁ := intervalIntegral.integral_nonneg (by positivity) fun s hs ↦
    div_nonneg (sub_nonneg.mpr hs.2) (Real.rpow_nonneg (by linarith [hs.2]) _)
  have hI₂_nn : 0 ≤ I₂ := mul_nonneg (Real.sqrt_nonneg _)
    (intervalIntegral.integral_nonneg (by positivity) fun s hs ↦
      div_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.2]))
  have hI₃_nn : 0 ≤ I₃ := by positivity
  have hC0 : 0 ≤ C := hφ.1.le
  have hK_nn : 0 ≤ Real.sqrt K := Real.sqrt_nonneg _
  have hK_cast_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have htri : |R₁ + R₂ + R₃| ≤ |R₁| + |R₂| + |R₃| := by
    linarith [abs_add_le (R₁ + R₂) R₃, abs_add_le R₁ R₂]
  rw [hsplit, taylorErrorTerm_def]
  calc |R₁ + R₂ + R₃|
      ≤ |R₁| + |R₂| + |R₃| := htri
    _ ≤ ((K : ℝ) * Real.sqrt K * C) * I₃ + C * I₁ + (Real.sqrt K * C) * I₃ :=
        add_le_add (add_le_add hR₁ hR₂) hR₃
    _ ≤ ((1 + Real.sqrt K + (K : ℝ) * Real.sqrt K) * C) * (I₁ + I₂ + I₃) := by
        nlinarith [mul_nonneg hK_nn hC0, mul_nonneg (mul_nonneg hK_cast_nn hK_nn) hC0,
          mul_nonneg (by positivity : 0 ≤ (1 + Real.sqrt K + (K : ℝ) * Real.sqrt K) * C) hI₂_nn]

end StepTaylorRemainder

/-! ### Cumulative Error Bound and Vanishing Limit as $T \to \infty$ -/

section CumulativeError

private lemma taylorErrorTerm_terminal_le {T : ℕ} (hT : 0 < T) :
    taylorErrorTerm 1 T (T - 1) ≤ 4 / Real.sqrt T := by
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqT : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.mpr hTR
  have hT_mul : (T : ℝ) * Real.sqrt T = (T : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by ring, Real.rpow_add hTR, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hbase : 1 - ((T - 1 : ℕ) : ℝ) / (T : ℝ) = 1 / (T : ℝ) := by
    have h1 : ((T - 1 : ℕ) : ℝ) + 1 = T := by exact_mod_cast Nat.sub_add_cancel hT
    field_simp; linarith
  have hI₁ : ∫ s in (0 : ℝ)..(1 / (T : ℝ)),
      (1 / (T : ℝ) - s) / (1 - ((T - 1 : ℕ) : ℝ) / (T : ℝ) - s) ^ ((3 : ℝ) / 2) =
      2 / Real.sqrt T := by
    have heq : ∫ s in (0 : ℝ)..(1 / (T : ℝ)),
        (1 / (T : ℝ) - s) / (1 - ((T - 1 : ℕ) : ℝ) / (T : ℝ) - s) ^ ((3 : ℝ) / 2) =
        ∫ s in (0 : ℝ)..(1 / (T : ℝ)), (1 / (T : ℝ) - s) ^ (-(1 : ℝ) / 2) := by
      refine integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by positivity)] at hs
      rw [hbase]
      rcases lt_or_eq_of_le hs.2 with hslt | rfl
      · have hu : 0 < 1 / (T : ℝ) - s := sub_pos.mpr hslt
        conv_lhs => arg 1; rw [← Real.rpow_one (1 / (T : ℝ) - s)]
        rw [← Real.rpow_sub hu]
        norm_num
      · simp [Real.zero_rpow (by norm_num : (-(1 : ℝ) / 2) ≠ 0)]
    rw [heq, integral_comp_sub_left (fun u ↦ u ^ (-(1 : ℝ) / 2)) (1 / (T : ℝ)),
      sub_self, sub_zero, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2))]
    have hhalf : -(1 : ℝ) / 2 + 1 = (1 : ℝ) / 2 := by norm_num
    rw [hhalf, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow,
      Real.sqrt_div zero_le_one, Real.sqrt_one]
    ring
  have hI₂ : Real.sqrt T * (∫ s in (0 : ℝ)..(1 / (T : ℝ)),
      (1 / (T : ℝ) - s) / (1 - ((T - 1 : ℕ) : ℝ) / (T : ℝ) - s)) = 1 / Real.sqrt T := by
    have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) (1 / (T : ℝ)) →
        (1 / (T : ℝ) - s) / (1 - ((T - 1 : ℕ) : ℝ) / (T : ℝ) - s) = (1 : ℝ) := by
      have hne : ∀ᵐ s ∂volume, s ≠ 1 / (T : ℝ) := by simp [ae_iff]
      filter_upwards [hne] with s hs _
      rw [hbase, div_self (sub_ne_zero.mpr (Ne.symm hs))]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, mul_one]
    have hsq : Real.sqrt T / (T : ℝ) = 1 / Real.sqrt T := by
      rw [div_eq_iff hTR.ne', one_div_mul_eq_div]
      symm
      rw [div_eq_iff hsqT.ne']
      exact (Real.mul_self_sqrt hTR.le).symm
    linarith [show Real.sqrt T * (1 / (T : ℝ)) = Real.sqrt T / (T : ℝ) by ring]
  have hI₃ : 1 / ((T : ℝ) ^ ((3 : ℝ) / 2) * (1 - ((T - 1 : ℕ) : ℝ) / (T : ℝ))) =
      1 / Real.sqrt T := by
    rw [hbase, ← hT_mul]; field_simp
  rw [taylorErrorTerm_def, one_mul, hI₁, hI₂, hI₃]
  exact le_of_eq (by ring)

private lemma taylorErrorTerm_interior_le {T n : ℕ} (hT : 0 < T) (hn : n + 1 < T) :
    taylorErrorTerm 1 T n ≤ (3 / Real.sqrt T) * ((T - 1 - n : ℕ) : ℝ)⁻¹ := by
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqT : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.mpr hTR
  set k : ℕ := T - 1 - n
  have hk_pos : 0 < k := by omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
  have hkR : (0 : ℝ) < k := by positivity
  have hT_mul : (T : ℝ) * Real.sqrt T = (T : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by ring, Real.rpow_add hTR, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hden_lb : ∀ s ∈ Set.Icc (0 : ℝ) (1 / (T : ℝ)),
      (k : ℝ) / (T : ℝ) ≤ 1 - (n : ℝ) / (T : ℝ) - s := fun s hs ↦ by
    have hk_eq : (k : ℝ) + (n : ℝ) + 1 = T := by
      have : k + n + 1 = T := by omega
      exact_mod_cast this
    have h1 : 1 - (n : ℝ) / (T : ℝ) - 1 / (T : ℝ) = (k : ℝ) / (T : ℝ) := by
      field_simp; linarith
    linarith [hs.2]
  have hdiv_sqrt : Real.sqrt T / (T : ℝ) = 1 / Real.sqrt T := by
    rw [div_eq_iff hTR.ne', one_div_mul_eq_div]
    symm
    rw [div_eq_iff hsqT.ne']
    exact (Real.mul_self_sqrt hTR.le).symm
  have hI₁ : ∫ s in (0 : ℝ)..(1 / (T : ℝ)),
      (1 / (T : ℝ) - s) / (1 - (n : ℝ) / (T : ℝ) - s) ^ ((3 : ℝ) / 2) ≤
      (1 / Real.sqrt T) * (k : ℝ)⁻¹ := by
    have hpow_lb : ∀ s ∈ Set.Icc (0 : ℝ) (1 / (T : ℝ)),
        (k : ℝ) / ((T : ℝ) * Real.sqrt T) ≤ (1 - (n : ℝ) / (T : ℝ) - s) ^ ((3 : ℝ) / 2) :=
      fun s hs ↦ by
        calc (k : ℝ) / ((T : ℝ) * Real.sqrt T)
            ≤ (k : ℝ) ^ ((3 : ℝ) / 2) / (T : ℝ) ^ ((3 : ℝ) / 2) := by
              rw [hT_mul]
              exact div_le_div_of_nonneg_right
                ((Real.rpow_one (k : ℝ)).symm.trans_le
                  (Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num))) (by positivity)
          _ = ((k : ℝ) / (T : ℝ)) ^ ((3 : ℝ) / 2) :=
              (Real.div_rpow hkR.le hTR.le _).symm
          _ ≤ (1 - (n : ℝ) / (T : ℝ) - s) ^ ((3 : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) (hden_lb s hs) (by norm_num)
    calc ∫ s in (0 : ℝ)..(1 / (T : ℝ)),
            (1 / (T : ℝ) - s) / (1 - (n : ℝ) / (T : ℝ) - s) ^ ((3 : ℝ) / 2)
        ≤ ∫ _ in (0 : ℝ)..(1 / (T : ℝ)), Real.sqrt T / (k : ℝ) := by
          refine intervalIntegral.integral_mono_on (by positivity)
            (intervalIntegrable_first_kernel hT (Nat.lt_of_succ_lt hn)) intervalIntegrable_const
            fun s hs ↦ ?_
          calc (1 / (T : ℝ) - s) / (1 - (n : ℝ) / (T : ℝ) - s) ^ ((3 : ℝ) / 2)
              ≤ (1 / (T : ℝ)) / ((k : ℝ) / ((T : ℝ) * Real.sqrt T)) :=
                div_le_div₀ (by positivity) (by linarith [hs.1]) (by positivity) (hpow_lb s hs)
            _ = Real.sqrt T / (k : ℝ) := by field_simp
      _ = (1 / Real.sqrt T) * (k : ℝ)⁻¹ := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          calc (1 / (T : ℝ)) * (Real.sqrt T / (k : ℝ))
              = (Real.sqrt T / (T : ℝ)) * (k : ℝ)⁻¹ := by ring
            _ = (1 / Real.sqrt T) * (k : ℝ)⁻¹ := by rw [hdiv_sqrt]
  have hI₂ : Real.sqrt T * (∫ s in (0 : ℝ)..(1 / (T : ℝ)),
      (1 / (T : ℝ) - s) / (1 - (n : ℝ) / (T : ℝ) - s)) ≤
      (1 / Real.sqrt T) * (k : ℝ)⁻¹ := by
    have hint2 : IntervalIntegrable
        (fun s : ℝ ↦ (1 / (T : ℝ) - s) / (1 - (n : ℝ) / (T : ℝ) - s)) volume 0 (1 / (T : ℝ)) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by positivity)]
      exact (continuousOn_const.sub continuousOn_id).div
        (continuousOn_const.sub continuousOn_id) fun s hs ↦
          (lt_of_lt_of_le (by positivity) (hden_lb s hs)).ne'
    have hb2 : ∫ s in (0 : ℝ)..(1 / (T : ℝ)),
        (1 / (T : ℝ) - s) / (1 - (n : ℝ) / (T : ℝ) - s) ≤ (1 / (T : ℝ)) * (k : ℝ)⁻¹ := by
      calc ∫ s in (0 : ℝ)..(1 / (T : ℝ)), (1 / (T : ℝ) - s) / (1 - (n : ℝ) / (T : ℝ) - s)
          ≤ ∫ _ in (0 : ℝ)..(1 / (T : ℝ)), (k : ℝ)⁻¹ := by
            refine intervalIntegral.integral_mono_on (by positivity) hint2 intervalIntegrable_const
              fun s hs ↦ ?_
            calc (1 / (T : ℝ) - s) / (1 - (n : ℝ) / (T : ℝ) - s)
                ≤ (1 / (T : ℝ)) / ((k : ℝ) / (T : ℝ)) :=
                  div_le_div₀ (by positivity) (by linarith [hs.1]) (by positivity) (hden_lb s hs)
              _ = (k : ℝ)⁻¹ := by field_simp
        _ = (1 / (T : ℝ)) * (k : ℝ)⁻¹ := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    calc Real.sqrt T * (∫ s in (0 : ℝ)..(1 / (T : ℝ)),
            (1 / (T : ℝ) - s) / (1 - (n : ℝ) / (T : ℝ) - s))
        ≤ Real.sqrt T * ((1 / (T : ℝ)) * (k : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hb2 hsqT.le
      _ = (Real.sqrt T / (T : ℝ)) * (k : ℝ)⁻¹ := by ring
      _ = (1 / Real.sqrt T) * (k : ℝ)⁻¹ := by rw [hdiv_sqrt]
  have hI₃ : 1 / ((T : ℝ) ^ ((3 : ℝ) / 2) * (1 - (n : ℝ) / (T : ℝ))) ≤
      (1 / Real.sqrt T) * (k : ℝ)⁻¹ := by
    have h0 := hden_lb 0 ⟨le_rfl, by positivity⟩
    rw [sub_zero] at h0
    calc 1 / ((T : ℝ) ^ ((3 : ℝ) / 2) * (1 - (n : ℝ) / (T : ℝ)))
        ≤ 1 / (((T : ℝ) * Real.sqrt T) * ((k : ℝ) / (T : ℝ))) := by
          rw [hT_mul]
          exact one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left h0 (by positivity))
      _ = (1 / Real.sqrt T) * (k : ℝ)⁻¹ := by field_simp
  rw [taylorErrorTerm_def, one_mul]
  calc ((∫ s in (0 : ℝ)..(1 / (T : ℝ)),
            (1 / (T : ℝ) - s) / (1 - (n : ℝ) / (T : ℝ) - s) ^ ((3 : ℝ) / 2)) +
          Real.sqrt T * (∫ s in (0 : ℝ)..(1 / (T : ℝ)),
            (1 / (T : ℝ) - s) / (1 - (n : ℝ) / (T : ℝ) - s)) +
          1 / ((T : ℝ) ^ ((3 : ℝ) / 2) * (1 - (n : ℝ) / (T : ℝ))))
      ≤ (1 / Real.sqrt T) * (k : ℝ)⁻¹ + (1 / Real.sqrt T) * (k : ℝ)⁻¹ +
          (1 / Real.sqrt T) * (k : ℝ)⁻¹ := add_le_add (add_le_add hI₁ hI₂) hI₃
    _ = (3 / Real.sqrt T) * (k : ℝ)⁻¹ := by ring

/-- Explicit logarithmic upper bound on the cumulative Taylor error sum for `0 ≤ C` and `0 < T`. -/
theorem sum_taylorErrorTerm_le {C : ℝ} (hC : 0 ≤ C) {T : ℕ} (hT : 0 < T) :
    ∑ n ∈ Finset.range T, taylorErrorTerm C T n ≤
      C * (7 + 3 * Real.log T) / Real.sqrt T := by
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqT : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.mpr hTR
  have hsum_eq : ∑ n ∈ Finset.range T, taylorErrorTerm C T n =
      C * ∑ n ∈ Finset.range T, taylorErrorTerm 1 T n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ taylorErrorTerm_mul_one C T n
  rw [hsum_eq]
  have hsplit : ∑ n ∈ Finset.range T, taylorErrorTerm 1 T n =
      (∑ n ∈ Finset.range (T - 1), taylorErrorTerm 1 T n) + taylorErrorTerm 1 T (T - 1) := by
    rw [← Finset.sum_range_succ (fun n ↦ taylorErrorTerm 1 T n) (T - 1), Nat.sub_add_cancel hT]
  have hsum_int : ∑ n ∈ Finset.range (T - 1), taylorErrorTerm 1 T n ≤
      (3 / Real.sqrt T) * (1 + Real.log T) := by
    calc ∑ n ∈ Finset.range (T - 1), taylorErrorTerm 1 T n
        ≤ ∑ n ∈ Finset.range (T - 1), (3 / Real.sqrt T) * ((T - 1 - n : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          exact taylorErrorTerm_interior_le hT (by have := Finset.mem_range.mp hn; omega)
      _ = (3 / Real.sqrt T) * ∑ n ∈ Finset.range (T - 1), ((T - 1 - n : ℕ) : ℝ)⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ = (3 / Real.sqrt T) * (harmonic (T - 1) : ℝ) := by
          congr 1
          have hrefl : ∑ n ∈ Finset.range (T - 1), ((T - 1 - n : ℕ) : ℝ)⁻¹ =
              ∑ n ∈ Finset.range (T - 1), ((n + 1 : ℕ) : ℝ)⁻¹ := by
            conv_lhs =>
              rw [← Finset.sum_range_reflect (fun k ↦ ((T - 1 - k : ℕ) : ℝ)⁻¹) (T - 1)]
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            have hnlt := Finset.mem_range.mp hn
            congr 2; omega
          rw [hrefl, harmonic, Rat.cast_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp
      _ ≤ (3 / Real.sqrt T) * (1 + Real.log ((T - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_le_one_add_log (T - 1)) (by positivity)
      _ ≤ (3 / Real.sqrt T) * (1 + Real.log T) := by
          refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ 1) (by positivity)
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hT) with hT1 | hT2
          · rw [← hT1]; simp
          · exact Real.log_le_log (by exact_mod_cast Nat.sub_pos_of_lt hT2)
              (by exact_mod_cast Nat.sub_le T 1)
  have hterm := taylorErrorTerm_terminal_le hT
  have h1_bound : ∑ n ∈ Finset.range T, taylorErrorTerm 1 T n ≤
      (7 + 3 * Real.log T) / Real.sqrt T := by
    rw [hsplit]
    calc (∑ n ∈ Finset.range (T - 1), taylorErrorTerm 1 T n) + taylorErrorTerm 1 T (T - 1)
        ≤ (3 / Real.sqrt T) * (1 + Real.log T) + 4 / Real.sqrt T := add_le_add hsum_int hterm
      _ = (7 + 3 * Real.log T) / Real.sqrt T := by ring
  calc C * ∑ n ∈ Finset.range T, taylorErrorTerm 1 T n
      ≤ C * ((7 + 3 * Real.log T) / Real.sqrt T) := mul_le_mul_of_nonneg_left h1_bound hC
    _ = C * (7 + 3 * Real.log T) / Real.sqrt T := (mul_div_assoc _ _ _).symm

/-- Cumulative Taylor remainder $\sum_{n=0}^{T-1} O(T, n)$ tends to $0$ as $T \to \infty$. -/
theorem tendsto_sum_taylorErrorTerm_zero (C : ℝ) :
    Tendsto (fun T : ℕ ↦ ∑ n ∈ Finset.range T, taylorErrorTerm C T n) atTop (𝓝 0) := by
  have h1_zero : Tendsto (fun T : ℕ ↦ ∑ n ∈ Finset.range T, taylorErrorTerm 1 T n)
      atTop (𝓝 0) := by
    have hinv_sqrt : Tendsto (fun T : ℕ ↦ (Real.sqrt T)⁻¹) atTop (𝓝 0) := by
      have hr : Tendsto (fun x : ℝ ↦ x ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
        simpa [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      refine (hr.comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with T hT
      dsimp only [Function.comp_apply]
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (Nat.cast_nonneg T),
        Real.sqrt_eq_rpow]
    have hlog_sqrt : Tendsto (fun T : ℕ ↦ Real.log T / Real.sqrt T) atTop (𝓝 0) := by
      have hr := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simp only [pow_one, one_mul, add_zero] at hr
      have hsub : Tendsto (fun T : ℕ ↦ Real.log (Real.sqrt T) / Real.sqrt T) atTop (𝓝 0) :=
        hr.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have heq : (fun T : ℕ ↦ Real.log T / Real.sqrt T) =
          fun T : ℕ ↦ 2 * (Real.log (Real.sqrt T) / Real.sqrt T) := funext fun T ↦ by
        rw [Real.log_sqrt (Nat.cast_nonneg T)]; ring
      rw [heq, show (0 : ℝ) = 2 * 0 by ring]
      exact hsub.const_mul 2
    have hub : Tendsto (fun T : ℕ ↦ (7 + 3 * Real.log T) / Real.sqrt T) atTop (𝓝 0) := by
      have heq : (fun T : ℕ ↦ (7 + 3 * Real.log T) / Real.sqrt T) =
          fun T : ℕ ↦ 7 * (Real.sqrt T)⁻¹ + 3 * (Real.log T / Real.sqrt T) :=
        funext fun T ↦ by ring
      rw [heq, show (0 : ℝ) = 7 * 0 + 3 * 0 by ring]
      exact (hinv_sqrt.const_mul 7).add (hlog_sqrt.const_mul 3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with T hT
      exact Finset.sum_nonneg fun n hn ↦
        taylorErrorTerm_nonneg zero_le_one hT (Finset.mem_range.mp hn)
    · filter_upwards [eventually_gt_atTop 0] with T hT
      simpa using sum_taylorErrorTerm_le zero_le_one hT
  have heq : (fun T : ℕ ↦ ∑ n ∈ Finset.range T, taylorErrorTerm C T n) =
      fun T : ℕ ↦ C * ∑ n ∈ Finset.range T, taylorErrorTerm 1 T n := funext fun T ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ taylorErrorTerm_mul_one C T n
  rw [heq, show (0 : ℝ) = C * 0 by ring]
  exact h1_zero.const_mul C

end CumulativeError

end Papers.arxiv_2209_01256
