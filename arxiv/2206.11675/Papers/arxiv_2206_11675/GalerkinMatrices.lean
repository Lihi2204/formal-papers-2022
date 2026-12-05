module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael V. Klibanov, Jingzhi Li, Loc H.
   Nguyen, Zhipeng Yang, "Convexification Numerical Method for a Coefficient Inverse Problem for
   the Radiative Transport Equation", arXiv:2206.11675v1, https://arxiv.org/abs/2206.11675.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2206_11675.Geometry
public import Papers.arxiv_2206_11675.ExponentialBasis
public import Papers.arxiv_2206_11675.SemiDiscreteSpaces

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Galerkin Transport Matrices, Perturbation Invertibility, and Normalized Transport Coercivity

This module formalizes the truncated exponential-polynomial modal expansion, boundary Fourier
projection coefficients, spatial Galerkin coefficient matrices, large-distance perturbation
invertibility of the principal vertical-transport matrix, semi-discrete spatial grid embedding into
$\mathbb{R}^{n+1}$, normalized horizontal transport matrices, and pointwise Euclidean transport
coercivity for the radiative transport coefficient inverse problem in `arXiv:2206.11675v1`.

## Main declarations

* `rteModalExpansion`, `hasDerivAt_rteModalExpansion`,
  `deriv_rteModalExpansion`,
  `intervalIntegral_rteModalExpansion_mul_klibanovBasis`,
  `intervalIntegral_rteModalExpansion_sq`, `rteBoundaryFourierCoeff`,
  `rteBoundaryFourierCoeff_exp_rteModalExpansion`,
  `intervalIntegral_log_sub_rteBoundaryFourierCoeff_mul_eq_zero`:
  truncated modal series in $\{\Psi_s\}_{s=0}^{N-1}$, term-by-term derivative, $L^2(-d, d)$
  Parseval identity, and boundary log-data Fourier coefficients.
* `klibanovDerivMatrix_one_zero_eq`, `klibanovDerivMatrix_one_zero_ne_zero`,
  `klibanovDerivMatrix_transpose_ne`: nonvanishing of $(M_2)_{1, 0}$ and asymmetry
  $M_N^T \neq M_N$ for $d > 0$ and $N \ge 2$.
* `rteGalerkinMatrixY`, `rteGalerkinMatrixX`,
  `transpose_rteGalerkinMatrixY`, `continuousOn_rteGalerkinMatrixY`,
  `continuousOn_rteGalerkinMatrixX`, `rteLinearTransport`,
  `intervalIntegral_rteLinearTransport_mul_klibanovBasis`,
  `rteGalerkinMatrixBound`, `abs_rteGalerkinMatrixY_le`,
  `abs_rteGalerkinMatrixX_le`: Galerkin matrices $A_{n+1}(\mathbf{x})$ and
  $A_i(\mathbf{x})$, continuity on $\overline{\Omega}$, exact Galerkin projection of the linear
  transport operator, and uniform $O(1 / a)$ bounds independent of $a$ and $b$.
* `exists_threshold_perturbation_rteGalerkinMatrixY`,
  `rtePrincipalMatrix`, `rtePrincipalMatrixLit`,
  `rtePrincipalMatrixBound`, `rteInvertibilityThreshold`,
  `rtePrincipalInvBound`, `isUnit_rtePrincipalMatrix`,
  `isUnit_rtePrincipalMatrixLit`, `abs_rtePrincipalMatrix_inv_le`,
  `abs_rtePrincipalMatrixLit_inv_le`,
  `norm_sq_toEuclideanLin_rtePrincipalMatrix_ge`,
  `norm_sq_toEuclideanLin_rtePrincipalMatrixLit_ge`,
  `continuousOn_rtePrincipalMatrix_inv`,
  `continuousOn_rtePrincipalMatrixLit_inv`: principal matrices
  $M_N^T + A_{n+1}(\mathbf{x})$ and $M_N + A_{n+1}(\mathbf{x})$, threshold $a_0(A, d, N) > 1$,
  uniform inverse and Euclidean coercivity bounds, and inverse continuity on $\overline{\Omega}$.
* `rteGridPoint`, `rteGridPoint_mem_rteClosedPrism`,
  `rteGridPoint_interior_mem_rtePrism`, `rteNormalizedMatrixG`,
  `rteNormalizedMatrixGLit`, `rteNormalizedMatrixGBound`,
  `abs_rteNormalizedMatrixG_le`, `abs_rteNormalizedMatrixGLit_le`,
  `toEuclideanLin_principal_transport_add_eq`,
  `norm_sq_principal_transport_ge`, `norm_sq_principalLit_transport_ge`,
  `norm_sq_principal_transport_add_ge`,
  `norm_sq_principalLit_transport_add_ge`: spatial grid embedding, normalized
  horizontal matrices $G_i = D_N^{-1} A_i$, uniform bounds, and pointwise transport coercivity.

## Source correspondence

`TRv4.tex` (`arXiv:2206.11675v1`):
* Section 3.3 (`\label{sec:3.3}`), `(3.19)`–`(3.29)` and Section 3.4, `(3.46)`–`(3.47)`:
  `rteModalExpansion`, `deriv_rteModalExpansion`, `intervalIntegral_rteModalExpansion_sq`,
  `rteBoundaryFourierCoeff`, `rteGalerkinMatrixY`, `rteGalerkinMatrixX`, `rteLinearTransport`,
  `intervalIntegral_rteLinearTransport_mul_klibanovBasis`, `rteGalerkinMatrixBound`,
  `rtePrincipalMatrix`, `rtePrincipalMatrixLit`, `rteInvertibilityThreshold`,
  `rtePrincipalInvBound`.
* Section 3.4 (`\label{sec:3.4}`), `(3.31)`–`(3.32)`, `(3.430)`–`(3.45)` and Section 4
  (`\label{sec:4}`), `(4.2)`–`(4.4)`, Corollary 4.1, `(4.62)`–`(4.63)`: `rteGridPoint`,
  `rteNormalizedMatrixG`, `rteNormalizedMatrixGLit`, `abs_rteNormalizedMatrixG_le`,
  `norm_sq_principal_transport_ge`, `norm_sq_principal_transport_add_ge`.

## Formalization notes

* Statement discrepancy in `arXiv:2206.11675v1`, Section 3.3, equations `(3.26)` and `(3.28)`
  (`TRv4.tex:879, 905`): with $M_N = (a_{s, k})$ defined by
  $a_{s, k} = \int_{-d}^d \Psi_s'(\alpha)\Psi_k(\alpha)\,d\alpha$ in `(3.11)`, multiplying `(3.22)`
  by $\Psi_k(\alpha)$ ($k = 0, \dots, N - 1$) yields row-$k$, column-$s$ entries
  $a_{s, k} = (M_N^T)_{k, s}$, giving $M_N^T + A_{n+1}(\mathbf{x})$ (`rtePrincipalMatrix`) rather
  than $M_N + A_{n+1}(\mathbf{x})$ (`rtePrincipalMatrixLit`; `(3.28)` also prints $A_1(\mathbf{x})$
  for $A_{n+1}(\mathbf{x})$ in the right-hand factorization). For $d > 0$ and $N \ge 2$,
  $M_N^T \neq M_N$ (`klibanovDerivMatrix_transpose_ne`). Since $\det M_N^T = \det M_N = 1$ and
  $A_{n+1}(\mathbf{x})$ is symmetric, $(M_N + A_{n+1}(\mathbf{x}))^T = M_N^T + A_{n+1}(\mathbf{x})$,
  and all invertibility and coercivity bounds hold simultaneously for both matrices above
  `rteInvertibilityThreshold`.
* Formalization note on `arXiv:2206.11675v1`, Section 4, equations `(4.62)`–`(4.63)`
  (`TRv4.tex:1268-1279`): `(4.62)` includes $\Phi^h = (D_N^h)^{-1} F^h$ in $Y$, whereas `(4.63)`
  omits $+ F^h$ on the left-hand side when proving homogeneous Corollary 4.1 (and `(5.8)` restores
  $+ F^h$). Both homogeneous and inhomogeneous versions are proved here.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_11675

open TauCeti

open Filter Finset MeasureTheory Set
open scoped Matrix Polynomial Topology

/-! ### 1. Truncated Exponential-Polynomial Modal Expansion and Boundary Coefficients -/

/-- Truncated $N$-mode Fourier-like expansion $\sum_{s=0}^{N-1} v_s \Psi_s(\alpha)$ in
`klibanovBasis d`. -/
def rteModalExpansion (d : ℝ) {N : ℕ} (v : Fin N → ℝ) (α : ℝ) : ℝ :=
  ∑ s : Fin N, v s * klibanovBasis d s α
theorem rteModalExpansion_def (d : ℝ) {N : ℕ} (v : Fin N → ℝ) :
    rteModalExpansion d v = fun α ↦ ∑ s : Fin N, v s * klibanovBasis d s α := by rfl
@[grind =] theorem rteModalExpansion_apply (d : ℝ) {N : ℕ} (v : Fin N → ℝ) (α : ℝ) :
    rteModalExpansion d v α = ∑ s : Fin N, v s * klibanovBasis d s α := by rfl
@[simp, grind =] theorem rteModalExpansion_zero (d : ℝ) {N : ℕ} (α : ℝ) :
    rteModalExpansion d (0 : Fin N → ℝ) α = 0 := by simp [rteModalExpansion_apply]
@[simp, grind =] theorem rteModalExpansion_add (d : ℝ) {N : ℕ} (u v : Fin N → ℝ) (α : ℝ) :
    rteModalExpansion d (u + v) α = rteModalExpansion d u α + rteModalExpansion d v α := by
  simp [rteModalExpansion_apply, add_mul, Finset.sum_add_distrib]
@[simp, grind =] theorem rteModalExpansion_neg (d : ℝ) {N : ℕ} (v : Fin N → ℝ) (α : ℝ) :
    rteModalExpansion d (-v) α = -rteModalExpansion d v α := by
  simp [rteModalExpansion_apply, Finset.sum_neg_distrib]
@[simp, grind =] theorem rteModalExpansion_sub (d : ℝ) {N : ℕ} (u v : Fin N → ℝ) (α : ℝ) :
    rteModalExpansion d (u - v) α = rteModalExpansion d u α - rteModalExpansion d v α := by
  simp [rteModalExpansion_apply, sub_mul, Finset.sum_sub_distrib]
@[simp, grind =] theorem rteModalExpansion_smul (d : ℝ) {N : ℕ} (c : ℝ) (v : Fin N → ℝ) (α : ℝ) :
    rteModalExpansion d (c • v) α = c * rteModalExpansion d v α := by
  simp [rteModalExpansion_apply, mul_assoc, Finset.mul_sum]
/-- Smoothness ($C^\infty$) of `rteModalExpansion d v` on $\mathbb{R}$. -/
@[fun_prop] theorem contDiff_rteModalExpansion (d : ℝ) {N : ℕ} (v : Fin N → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (rteModalExpansion d v) := by
  rw [rteModalExpansion_def]
  exact ContDiff.sum fun (s : Fin N) _ ↦ contDiff_const.mul (contDiff_klibanovBasis d s)
/-- Continuity of `rteModalExpansion d v` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_rteModalExpansion (d : ℝ) {N : ℕ} (v : Fin N → ℝ) :
    Continuous (rteModalExpansion d v) := (contDiff_rteModalExpansion d v).continuous
/-- Differentiability of `rteModalExpansion d v` on $\mathbb{R}$. -/
@[fun_prop] theorem differentiable_rteModalExpansion (d : ℝ) {N : ℕ} (v : Fin N → ℝ) :
    Differentiable ℝ (rteModalExpansion d v) :=
  (contDiff_rteModalExpansion d v).differentiable (by simp)
/-- Term-by-term `HasDerivAt` formula for `rteModalExpansion d v` at $\alpha \in \mathbb{R}$. -/
theorem hasDerivAt_rteModalExpansion (d : ℝ) {N : ℕ} (v : Fin N → ℝ) (α : ℝ) :
    HasDerivAt (rteModalExpansion d v)
      (∑ s : Fin N, v s * deriv (klibanovBasis d s) α) α := by
  rw [rteModalExpansion_def]
  exact HasDerivAt.fun_sum fun (s : Fin N) _ ↦
    ((differentiable_klibanovBasis d s α).hasDerivAt).const_mul (v s)
/-- Term-by-term derivative identity for `rteModalExpansion d v`. -/
theorem deriv_rteModalExpansion (d : ℝ) {N : ℕ} (v : Fin N → ℝ) (α : ℝ) :
    deriv (rteModalExpansion d v) α = ∑ s : Fin N, v s * deriv (klibanovBasis d s) α :=
  (hasDerivAt_rteModalExpansion d v α).deriv

private lemma integral_sum_mul_klibanovBasis {d : ℝ} {N : ℕ} (v : Fin N → ℝ) (g : Fin N → ℝ → ℝ)
    (hg : ∀ s, Continuous (g s)) (k : Fin N) :
    ∫ α in (-d)..d, (∑ s : Fin N, v s * g s α) * klibanovBasis d k α =
      ∑ s : Fin N, (∫ α in (-d)..d, g s α * klibanovBasis d k α) * v s := by
  have hfun : (fun α ↦ (∑ s : Fin N, v s * g s α) * klibanovBasis d k α) =
      fun α ↦ ∑ s : Fin N, v s * (g s α * klibanovBasis d k α) := by
    ext α; simp [Finset.sum_mul, mul_assoc]
  rw [hfun, intervalIntegral.integral_finsetSum fun s _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [intervalIntegral.integral_const_mul, mul_comm (v s)]

/-- Orthonormal coordinate recovery: for $d > 0$, integrating `rteModalExpansion d v` against
`klibanovBasis d k` over $(-d, d)$ recovers `v k`. -/
theorem intervalIntegral_rteModalExpansion_mul_klibanovBasis {d : ℝ} (hd : 0 < d) {N : ℕ}
    (v : Fin N → ℝ) (k : Fin N) :
    ∫ α in (-d)..d, rteModalExpansion d v α * klibanovBasis d k α = v k := by
  rw [show (fun α ↦ rteModalExpansion d v α * klibanovBasis d k α) =
      fun α ↦ (∑ s : Fin N, v s * klibanovBasis d s α) * klibanovBasis d k α from rfl,
    integral_sum_mul_klibanovBasis v (fun s ↦ klibanovBasis d s)
      (fun s ↦ continuous_klibanovBasis d s) k]
  simp [intervalIntegral_klibanovBasis_mul hd, Fin.val_inj]
/-- Parseval identity for `rteModalExpansion` on $(-d, d)$ when $d > 0$. -/
theorem intervalIntegral_rteModalExpansion_sq {d : ℝ} (hd : 0 < d) {N : ℕ} (v : Fin N → ℝ) :
    ∫ α in (-d)..d, (rteModalExpansion d v α) ^ 2 = ∑ s : Fin N, (v s) ^ 2 := by
  have hfun : (fun α ↦ (rteModalExpansion d v α) ^ 2) =
      fun α ↦ ∑ k : Fin N, v k * (rteModalExpansion d v α * klibanovBasis d k α) := by
    ext α; rw [sq, rteModalExpansion_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun, intervalIntegral.integral_finsetSum fun k _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral_rteModalExpansion_mul_klibanovBasis hd v k, sq]

/-- Boundary Fourier coefficient
$p_s(\mathbf{x}) = \int_{-d}^d \ln(g_1(\mathbf{x}, \alpha)) \Psi_s(\alpha)\,d\alpha$. -/
def rteBoundaryFourierCoeff {n : ℕ} (d : ℝ) (N : ℕ)
    (g1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (s : Fin N) : ℝ :=
  ∫ α in (-d)..d, Real.log (g1 x α) * klibanovBasis d s α
theorem rteBoundaryFourierCoeff_def {n : ℕ} (d : ℝ) (N : ℕ)
    (g1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (s : Fin N) :
    rteBoundaryFourierCoeff d N g1 x s =
      ∫ α in (-d)..d, Real.log (g1 x α) * klibanovBasis d s α := by rfl
@[grind =] theorem rteBoundaryFourierCoeff_apply {n : ℕ} (d : ℝ) (N : ℕ)
    (g1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (s : Fin N) :
    rteBoundaryFourierCoeff d N g1 x s =
      ∫ α in (-d)..d, Real.log (g1 x α) * klibanovBasis d s α := by rfl
/-- Modal recovery when $g_1(\mathbf{x}, \alpha) = \exp(\mathrm{rteModalExpansion}\,d\,v\,\alpha)$
on $[-d, d]$ for $d > 0$. -/
theorem rteBoundaryFourierCoeff_exp_rteModalExpansion {n : ℕ} {d : ℝ} (hd : 0 < d) {N : ℕ}
    {g1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (v : Fin N → ℝ)
    (hg1 : ∀ α ∈ Set.Icc (-d) d, g1 x α = Real.exp (rteModalExpansion d v α)) :
    rteBoundaryFourierCoeff d N g1 x = v := by
  ext s; rw [rteBoundaryFourierCoeff_apply]
  have hcongr : EqOn (fun α ↦ Real.log (g1 x α) * klibanovBasis d s α)
      (fun α ↦ rteModalExpansion d v α * klibanovBasis d s α) (Set.uIcc (-d) d) := by
    rw [Set.uIcc_of_le (by linarith : -d ≤ d)]
    intro α hα; dsimp only; rw [hg1 α hα, Real.log_exp]
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral_rteModalExpansion_mul_klibanovBasis hd v s]
/-- $L^2(-d, d)$ orthogonality of the boundary modal projection residual for continuous positive
$g_1(\mathbf{x}, \cdot)$ on $[-d, d]$ ($d > 0$). -/
theorem intervalIntegral_log_sub_rteBoundaryFourierCoeff_mul_eq_zero {n : ℕ} {d : ℝ} (hd : 0 < d)
    {N : ℕ} {g1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hcont : ContinuousOn (g1 x) (Set.Icc (-d) d))
    (hpos : ∀ α ∈ Set.Icc (-d) d, 0 < g1 x α) (k : Fin N) :
    ∫ α in (-d)..d,
      (Real.log (g1 x α) - rteModalExpansion d (rteBoundaryFourierCoeff d N g1 x) α) *
        klibanovBasis d k α = 0 := by
  have hlog_cont : ContinuousOn (fun α ↦ Real.log (g1 x α)) (Set.uIcc (-d) d) := by
    rw [Set.uIcc_of_le (by linarith : -d ≤ d)]
    exact ContinuousOn.log hcont fun α hα ↦ (hpos α hα).ne'
  have hint1 : IntervalIntegrable (fun α ↦ Real.log (g1 x α) * klibanovBasis d k α) volume (-d) d :=
    (hlog_cont.mul (continuous_klibanovBasis d k).continuousOn).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun α ↦ rteModalExpansion d (rteBoundaryFourierCoeff d N g1 x) α * klibanovBasis d k α)
      volume (-d) d := Continuous.intervalIntegrable (by fun_prop) _ _
  have hsub : (fun α ↦
      (Real.log (g1 x α) - rteModalExpansion d (rteBoundaryFourierCoeff d N g1 x) α) *
        klibanovBasis d k α) =
      fun α ↦ Real.log (g1 x α) * klibanovBasis d k α -
        rteModalExpansion d (rteBoundaryFourierCoeff d N g1 x) α * klibanovBasis d k α := by
    ext α; ring
  rw [hsub, intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral_rteModalExpansion_mul_klibanovBasis hd _ k, rteBoundaryFourierCoeff_apply,
    sub_self]

/-! ### 2. Asymmetry of `M_N` and Concrete Spatial Galerkin Matrices -/

/-- Explicit value `(klibanovPoly d 1).leadingCoeff / (klibanovPoly d 0).leadingCoeff` of
`klibanovDerivMatrix d 2 1 0` for $d > 0$. -/
theorem klibanovDerivMatrix_one_zero_eq {d : ℝ} (hd : 0 < d) :
    klibanovDerivMatrix d 2 1 0 =
      (klibanovPoly d 1).leadingCoeff / (klibanovPoly d 0).leadingCoeff := by
  set P₀ := klibanovPoly d 0; set P₁ := klibanovPoly d 1
  have hdeg₀ : P₀.natDegree = 0 := natDegree_klibanovPoly hd 0
  have hdeg₁ : P₁.natDegree = 1 := natDegree_klibanovPoly hd 1
  have hP₀_eval : ∀ α, P₀.eval α = P₀.leadingCoeff := fun α ↦ by
    have hc := Polynomial.eq_C_of_natDegree_eq_zero hdeg₀
    rw [Polynomial.leadingCoeff, hdeg₀]; conv_lhs => rw [hc]
    rw [Polynomial.eval_C]
  have hP₁_deriv : ∀ α, (Polynomial.derivative P₁).eval α = P₁.leadingCoeff := fun α ↦ by
    have hle : (Polynomial.derivative P₁).natDegree ≤ 0 := by
      have h := Polynomial.natDegree_derivative_le P₁; omega
    rw [Polynomial.eq_C_of_natDegree_le_zero hle, Polynomial.eval_C, Polynomial.coeff_derivative,
      zero_add, Nat.cast_zero, zero_add, mul_one, Polynomial.leadingCoeff, hdeg₁]
  have hc₀_ne : P₀.leadingCoeff ≠ 0 := leadingCoeff_klibanovPoly_ne_zero hd 0
  have hfun : (fun α ↦ deriv (klibanovBasis d 1) α * klibanovBasis d 0 α) =
      fun α ↦ klibanovBasis d 1 α * klibanovBasis d 0 α +
        (P₁.leadingCoeff / P₀.leadingCoeff) * (klibanovBasis d 0 α * klibanovBasis d 0 α) := by
    ext α
    have hexp : P₀.leadingCoeff * Real.exp α = klibanovBasis d 0 α := by
      rw [klibanovBasis_apply, ← hP₀_eval α]
    rw [deriv_klibanovBasis d 1 α, hP₁_deriv α, ← hexp]; field_simp [hc₀_ne]
  have hint1 : IntervalIntegrable (fun α ↦ klibanovBasis d 1 α * klibanovBasis d 0 α)
      volume (-d) d := Continuous.intervalIntegrable (by fun_prop) _ _
  have hint2 : IntervalIntegrable (fun α ↦ (P₁.leadingCoeff / P₀.leadingCoeff) *
      (klibanovBasis d 0 α * klibanovBasis d 0 α)) volume (-d) d :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [klibanovDerivMatrix_apply]; simp only [Fin.isValue, Fin.val_one, Fin.val_zero]
  rw [hfun, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral_klibanovBasis_mul hd 1 0, intervalIntegral_klibanovBasis_mul hd 0 0]
  norm_num
/-- For $d > 0$, `klibanovDerivMatrix d 2 1 0 ≠ 0`. -/
theorem klibanovDerivMatrix_one_zero_ne_zero {d : ℝ} (hd : 0 < d) :
    klibanovDerivMatrix d 2 1 0 ≠ 0 := by
  rw [klibanovDerivMatrix_one_zero_eq hd]
  exact div_ne_zero (leadingCoeff_klibanovPoly_ne_zero hd 1)
    (leadingCoeff_klibanovPoly_ne_zero hd 0)
/-- Asymmetry `(klibanovDerivMatrix d N)ᵀ ≠ klibanovDerivMatrix d N` for $d > 0$ and $2 \le N$. -/
theorem klibanovDerivMatrix_transpose_ne {d : ℝ} {N : ℕ} (hd : 0 < d) (hN : 2 ≤ N) :
    (klibanovDerivMatrix d N)ᵀ ≠ klibanovDerivMatrix d N := fun h ↦ by
  let i₀ : Fin N := ⟨0, by omega⟩; let i₁ : Fin N := ⟨1, by omega⟩
  have hentry : klibanovDerivMatrix d N i₁ i₀ = klibanovDerivMatrix d N i₀ i₁ :=
    congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i₀ i₁) h
  rw [show klibanovDerivMatrix d N i₁ i₀ = klibanovDerivMatrix d 2 1 0 by
      simp [klibanovDerivMatrix_apply, i₀, i₁],
    klibanovDerivMatrix_apply_eq_zero_of_lt hd (show i₀ < i₁ by simp [i₀, i₁])] at hentry
  exact klibanovDerivMatrix_one_zero_ne_zero hd hentry

/-- Vertical Galerkin coefficient matrix $A_{n+1}(\mathbf{x}) \in \mathbb{R}^{N \times N}$. -/
def rteGalerkinMatrixY (n : ℕ) (d : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k s : Fin N ↦ ∫ α in (-d)..d,
    (deriv (fun β ↦ rteRayDir n x β (Fin.last n)) α / rteRayDir n x α (Fin.last n)) *
      klibanovBasis d s α * klibanovBasis d k α
theorem rteGalerkinMatrixY_def (n : ℕ) (d : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteGalerkinMatrixY n d N x = Matrix.of fun k s : Fin N ↦ ∫ α in (-d)..d,
      (deriv (fun β ↦ rteRayDir n x β (Fin.last n)) α / rteRayDir n x α (Fin.last n)) *
        klibanovBasis d s α * klibanovBasis d k α := by rfl
@[grind =] theorem rteGalerkinMatrixY_apply (n : ℕ) (d : ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (k s : Fin N) :
    rteGalerkinMatrixY n d N x k s = ∫ α in (-d)..d,
      (deriv (fun β ↦ rteRayDir n x β (Fin.last n)) α / rteRayDir n x α (Fin.last n)) *
        klibanovBasis d s α * klibanovBasis d k α := by rfl
/-- Symmetry `(rteGalerkinMatrixY n d N x)ᵀ = rteGalerkinMatrixY n d N x`. -/
@[simp, grind =] theorem transpose_rteGalerkinMatrixY (n : ℕ) (d : ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (rteGalerkinMatrixY n d N x)ᵀ = rteGalerkinMatrixY n d N x := by
  ext k s; simp only [Matrix.transpose_apply, rteGalerkinMatrixY_apply]
  exact intervalIntegral.integral_congr fun α _ ↦ mul_right_comm _ _ _
/-- `rteGalerkinMatrixY n d N x` is symmetric (`Matrix.IsSymm`). -/
theorem isSymm_rteGalerkinMatrixY (n : ℕ) (d : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (rteGalerkinMatrixY n d N x).IsSymm := transpose_rteGalerkinMatrixY n d N x

/-- Horizontal Galerkin coefficient matrix $A_i(\mathbf{x}) \in \mathbb{R}^{N \times N}$
($i \in \mathrm{Fin}\,n$). -/
def rteGalerkinMatrixX (n : ℕ) (d : ℝ) (N : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k s : Fin N ↦ ∫ α in (-d)..d,
    ((rteRayDir n x α i.castSucc / rteRayDir n x α (Fin.last n)) * deriv (klibanovBasis d s) α +
      (deriv (fun β ↦ rteRayDir n x β i.castSucc) α / rteRayDir n x α (Fin.last n)) *
        klibanovBasis d s α) * klibanovBasis d k α
theorem rteGalerkinMatrixX_def (n : ℕ) (d : ℝ) (N : ℕ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteGalerkinMatrixX n d N i x = Matrix.of fun k s : Fin N ↦ ∫ α in (-d)..d,
      ((rteRayDir n x α i.castSucc / rteRayDir n x α (Fin.last n)) * deriv (klibanovBasis d s) α +
        (deriv (fun β ↦ rteRayDir n x β i.castSucc) α / rteRayDir n x α (Fin.last n)) *
          klibanovBasis d s α) * klibanovBasis d k α := by rfl
@[grind =] theorem rteGalerkinMatrixX_apply (n : ℕ) (d : ℝ) (N : ℕ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (k s : Fin N) :
    rteGalerkinMatrixX n d N i x k s = ∫ α in (-d)..d,
      ((rteRayDir n x α i.castSucc / rteRayDir n x α (Fin.last n)) * deriv (klibanovBasis d s) α +
        (deriv (fun β ↦ rteRayDir n x β i.castSucc) α / rteRayDir n x α (Fin.last n)) *
          klibanovBasis d s α) * klibanovBasis d k α := by rfl

private lemma last_pos_of_mem_rteClosedPrism {n : ℕ} {A a b : ℝ} (ha : 0 < a)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ rteClosedPrism n A a b) :
    0 < x (Fin.last n) := ha.trans_le (mem_rteClosedPrism.mp hx).2.1

private lemma continuous_rteRayDir_on_prism {n : ℕ} {A a b : ℝ} (hn : 1 ≤ n) (ha : 0 < a)
    (c : Fin (n + 1)) :
    Continuous (fun p : ↑(rteClosedPrism n A a b) × ℝ ↦ rteRayDir n p.1.1 p.2 c) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  have hy := last_pos_of_mem_rteClosedPrism ha p.1.2
  have hcd := (contDiffAt_rteRayDir (p := (p.1.1, p.2))
    (rteSourcePoint_ne_of_last_pos hn hy)).continuousAt
  have hemb : Continuous (fun q : ↑(rteClosedPrism n A a b) × ℝ ↦ (q.1.1, q.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  exact Filter.Tendsto.comp (PiLp.continuous_apply 2 _ c).continuousAt
    (Filter.Tendsto.comp hcd (hemb.continuousAt (x := p)))

private lemma continuous_deriv_rteRayDir_div_last_on_prism {n : ℕ} {A a b : ℝ}
    (hn : 1 ≤ n) (ha : 0 < a) (c : Fin (n + 1)) :
    Continuous (fun p : ↑(rteClosedPrism n A a b) × ℝ ↦
      deriv (fun β ↦ rteRayDir n p.1.1 β c) p.2 / rteRayDir n p.1.1 p.2 (Fin.last n)) := by
  have hfun : (fun p : ↑(rteClosedPrism n A a b) × ℝ ↦
      deriv (fun β ↦ rteRayDir n p.1.1 β c) p.2 / rteRayDir n p.1.1 p.2 (Fin.last n)) =
      fun p ↦ (-(if c = 0 then (1 : ℝ) else 0) +
        rteRayDir n p.1.1 p.2 0 * rteRayDir n p.1.1 p.2 c) / p.1.1 (Fin.last n) := by
    ext p
    have hy := last_pos_of_mem_rteClosedPrism ha p.1.2
    have hne : p.1.1 ≠ rteSourcePoint n p.2 := rteSourcePoint_ne_of_last_pos hn hy
    have : ‖p.1.1 - rteSourcePoint n p.2‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
    rw [deriv_rteRayDir_coord hne c, rteRayDir_last_eq hn p.1.1 p.2]; field_simp
  rw [hfun]
  exact (continuous_const.add
    ((continuous_rteRayDir_on_prism hn ha 0).mul (continuous_rteRayDir_on_prism hn ha c))).div
    ((PiLp.continuous_apply 2 _ (Fin.last n)).comp (continuous_subtype_val.comp continuous_fst))
    fun p ↦ (last_pos_of_mem_rteClosedPrism ha p.1.2).ne'

private lemma continuous_rteRayDir_div_last_on_prism {n : ℕ} {A a b : ℝ}
    (hn : 1 ≤ n) (ha : 0 < a) (i : Fin n) :
    Continuous (fun p : ↑(rteClosedPrism n A a b) × ℝ ↦
      rteRayDir n p.1.1 p.2 i.castSucc / rteRayDir n p.1.1 p.2 (Fin.last n)) :=
  (continuous_rteRayDir_on_prism hn ha i.castSucc).div
    (continuous_rteRayDir_on_prism hn ha (Fin.last n))
    fun p ↦ (rteRayDir_last_pos hn (last_pos_of_mem_rteClosedPrism ha p.1.2) p.2).ne'

private lemma continuous_deriv_rteRayDir_div_last_at {n : ℕ} {A a b : ℝ} (hn : 1 ≤ n) (ha : 0 < a)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ rteClosedPrism n A a b) (c : Fin (n + 1)) :
    Continuous (fun α : ℝ ↦
      deriv (fun β ↦ rteRayDir n x β c) α / rteRayDir n x α (Fin.last n)) :=
  (continuous_deriv_rteRayDir_div_last_on_prism hn ha c).comp
    ((continuous_const (y := (⟨x, hx⟩ : ↑(rteClosedPrism n A a b)))).prodMk continuous_id)

private lemma continuous_rteRayDir_div_last_at {n : ℕ} {A a b : ℝ} (hn : 1 ≤ n) (ha : 0 < a)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ rteClosedPrism n A a b) (i : Fin n) :
    Continuous (fun α : ℝ ↦ rteRayDir n x α i.castSucc / rteRayDir n x α (Fin.last n)) :=
  (continuous_rteRayDir_div_last_on_prism hn ha i).comp
    ((continuous_const (y := (⟨x, hx⟩ : ↑(rteClosedPrism n A a b)))).prodMk continuous_id)

/-- Continuity of `rteGalerkinMatrixY n d N` on `rteClosedPrism n A a b` for $n \ge 1$ and
$a > 0$. -/
theorem continuousOn_rteGalerkinMatrixY {n : ℕ} {A a b : ℝ} (d : ℝ) (N : ℕ)
    (hn : 1 ≤ n) (ha : 0 < a) :
    ContinuousOn (rteGalerkinMatrixY n d N) (rteClosedPrism n A a b) := by
  rw [continuousOn_iff_continuous_domRestrict]; refine continuous_matrix fun k s ↦ ?_
  change Continuous fun x : ↑(rteClosedPrism n A a b) ↦ ∫ α in (-d)..d,
    (deriv (fun β ↦ rteRayDir n x.1 β (Fin.last n)) α / rteRayDir n x.1 α (Fin.last n)) *
      klibanovBasis d s α * klibanovBasis d k α
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (((continuous_deriv_rteRayDir_div_last_on_prism hn ha (Fin.last n)).mul
      ((continuous_klibanovBasis d s).comp continuous_snd)).mul
      ((continuous_klibanovBasis d k).comp continuous_snd)) (-d) d

/-- Continuity of `rteGalerkinMatrixX n d N i` on `rteClosedPrism n A a b` for $n \ge 1$ and
$a > 0$. -/
theorem continuousOn_rteGalerkinMatrixX {n : ℕ} {A a b : ℝ} (d : ℝ) (N : ℕ) (i : Fin n)
    (hn : 1 ≤ n) (ha : 0 < a) :
    ContinuousOn (rteGalerkinMatrixX n d N i) (rteClosedPrism n A a b) := by
  rw [continuousOn_iff_continuous_domRestrict]; refine continuous_matrix fun k s ↦ ?_
  change Continuous fun x : ↑(rteClosedPrism n A a b) ↦ ∫ α in (-d)..d,
    ((rteRayDir n x.1 α i.castSucc / rteRayDir n x.1 α (Fin.last n)) *
        deriv (klibanovBasis d s) α +
      (deriv (fun β ↦ rteRayDir n x.1 β i.castSucc) α / rteRayDir n x.1 α (Fin.last n)) *
        klibanovBasis d s α) * klibanovBasis d k α
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((((continuous_rteRayDir_div_last_on_prism hn ha i).mul
        ((continuous_deriv_klibanovBasis d s).comp continuous_snd)).add
      ((continuous_deriv_rteRayDir_div_last_on_prism hn ha i.castSucc).mul
        ((continuous_klibanovBasis d s).comp continuous_snd))).mul
      ((continuous_klibanovBasis d k).comp continuous_snd)) (-d) d

/-- Linear transport differential expression in the $\alpha$-differentiated radiative transport
equation evaluated on modal derivative vectors `wy : Fin N → ℝ` and `wx : Fin n → Fin N → ℝ`. -/
def rteLinearTransport (n : ℕ) (d : ℝ) {N : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1)))
    (wy : Fin N → ℝ) (wx : Fin n → Fin N → ℝ) (α : ℝ) : ℝ :=
  deriv (rteModalExpansion d wy) α +
    (deriv (fun β ↦ rteRayDir n x β (Fin.last n)) α / rteRayDir n x α (Fin.last n)) *
      rteModalExpansion d wy α +
    ∑ i : Fin n,
      ((rteRayDir n x α i.castSucc / rteRayDir n x α (Fin.last n)) *
          deriv (rteModalExpansion d (wx i)) α +
        (deriv (fun β ↦ rteRayDir n x β i.castSucc) α / rteRayDir n x α (Fin.last n)) *
          rteModalExpansion d (wx i) α)
theorem rteLinearTransport_def (n : ℕ) (d : ℝ) {N : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1)))
    (wy : Fin N → ℝ) (wx : Fin n → Fin N → ℝ) (α : ℝ) :
    rteLinearTransport n d x wy wx α =
      deriv (rteModalExpansion d wy) α +
        (deriv (fun β ↦ rteRayDir n x β (Fin.last n)) α / rteRayDir n x α (Fin.last n)) *
          rteModalExpansion d wy α +
        ∑ i : Fin n,
          ((rteRayDir n x α i.castSucc / rteRayDir n x α (Fin.last n)) *
              deriv (rteModalExpansion d (wx i)) α +
            (deriv (fun β ↦ rteRayDir n x β i.castSucc) α / rteRayDir n x α (Fin.last n)) *
              rteModalExpansion d (wx i) α) := by rfl
/-- Explicit mode-by-mode sum expansion of `rteLinearTransport`. -/
theorem rteLinearTransport_eq_sum (n : ℕ) (d : ℝ) {N : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1)))
    (wy : Fin N → ℝ) (wx : Fin n → Fin N → ℝ) (α : ℝ) :
    rteLinearTransport n d x wy wx α =
      (∑ s : Fin N, wy s * deriv (klibanovBasis d s) α) +
        (deriv (fun β ↦ rteRayDir n x β (Fin.last n)) α / rteRayDir n x α (Fin.last n)) *
          (∑ s : Fin N, wy s * klibanovBasis d s α) +
        ∑ i : Fin n,
          ((rteRayDir n x α i.castSucc / rteRayDir n x α (Fin.last n)) *
              (∑ s : Fin N, wx i s * deriv (klibanovBasis d s) α) +
            (deriv (fun β ↦ rteRayDir n x β i.castSucc) α / rteRayDir n x α (Fin.last n)) *
              (∑ s : Fin N, wx i s * klibanovBasis d s α)) := by
  simp [rteLinearTransport_def, deriv_rteModalExpansion, rteModalExpansion_apply]

/-- Exact Galerkin projection of `rteLinearTransport`: for $n \ge 1$, $a > 0$, and
$\mathbf{x} \in \overline{\Omega}$, testing `rteLinearTransport n d x wy wx` against
`klibanovBasis d k` on $(-d, d)$ yields the $k$-th entry of
`((M_Nᵀ + A_{n+1}(x)) wy + ∑ i, A_i(x) (wx i))`. -/
theorem intervalIntegral_rteLinearTransport_mul_klibanovBasis {n : ℕ} {A a b : ℝ} (d : ℝ)
    {N : ℕ} (hn : 1 ≤ n) (ha : 0 < a) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ rteClosedPrism n A a b) (wy : Fin N → ℝ) (wx : Fin n → Fin N → ℝ) (k : Fin N) :
    ∫ α in (-d)..d, rteLinearTransport n d x wy wx α * klibanovBasis d k α =
      (((klibanovDerivMatrix d N)ᵀ + rteGalerkinMatrixY n d N x).mulVec wy +
        ∑ i : Fin n, (rteGalerkinMatrixX n d N i x).mulVec (wx i)) k := by
  let ry : ℝ → ℝ := fun α ↦
    deriv (fun β ↦ rteRayDir n x β (Fin.last n)) α / rteRayDir n x α (Fin.last n)
  let rx : Fin n → ℝ → ℝ := fun i α ↦ rteRayDir n x α i.castSucc / rteRayDir n x α (Fin.last n)
  let drx : Fin n → ℝ → ℝ := fun i α ↦
    deriv (fun β ↦ rteRayDir n x β i.castSucc) α / rteRayDir n x α (Fin.last n)
  have hcry : Continuous ry := continuous_deriv_rteRayDir_div_last_at hn ha hx (Fin.last n)
  have hcrx : ∀ i, Continuous (rx i) := fun i ↦ continuous_rteRayDir_div_last_at hn ha hx i
  have hcdrx : ∀ i, Continuous (drx i) := fun i ↦
    continuous_deriv_rteRayDir_div_last_at hn ha hx i.castSucc
  have hdm : ∀ v : Fin N → ℝ, Continuous (deriv (rteModalExpansion d v)) := fun v ↦ by
    rw [_root_.funext (deriv_rteModalExpansion d v)]; fun_prop
  have hdwy := hdm wy; have hdwx : ∀ i, Continuous (deriv (rteModalExpansion d (wx i))) :=
    fun i ↦ hdm (wx i)
  have h1 : ∫ α in (-d)..d, deriv (rteModalExpansion d wy) α * klibanovBasis d k α =
      ((klibanovDerivMatrix d N)ᵀ.mulVec wy) k := by
    rw [_root_.funext (deriv_rteModalExpansion d wy),
      integral_sum_mul_klibanovBasis wy (fun s ↦ deriv (klibanovBasis d s))
        (fun s ↦ continuous_deriv_klibanovBasis d s) k]
    simp [Matrix.mulVec, dotProduct, klibanovDerivMatrix_apply]
  have h2 : ∫ α in (-d)..d, ry α * rteModalExpansion d wy α * klibanovBasis d k α =
      ((rteGalerkinMatrixY n d N x).mulVec wy) k := by
    have hfun : (fun α ↦ ry α * rteModalExpansion d wy α * klibanovBasis d k α) =
        fun α ↦ (∑ s : Fin N, wy s * (ry α * klibanovBasis d s α)) * klibanovBasis d k α := by
      ext α; simp [rteModalExpansion_apply, Finset.mul_sum, mul_left_comm]
    rw [hfun, integral_sum_mul_klibanovBasis wy (fun s α ↦ ry α * klibanovBasis d s α)
      (fun s ↦ by fun_prop) k]
    simp [Matrix.mulVec, dotProduct, rteGalerkinMatrixY_apply, ry]
  have h3 : ∀ i : Fin n, ∫ α in (-d)..d,
      (rx i α * deriv (rteModalExpansion d (wx i)) α +
        drx i α * rteModalExpansion d (wx i) α) * klibanovBasis d k α =
      ((rteGalerkinMatrixX n d N i x).mulVec (wx i)) k := fun i ↦ by
    have := hcrx i; have := hcdrx i
    have hfun : (fun α ↦ (rx i α * deriv (rteModalExpansion d (wx i)) α +
          drx i α * rteModalExpansion d (wx i) α) * klibanovBasis d k α) =
        fun α ↦ (∑ s : Fin N, wx i s * (rx i α * deriv (klibanovBasis d s) α +
          drx i α * klibanovBasis d s α)) * klibanovBasis d k α := by
      ext α; simp only [deriv_rteModalExpansion, rteModalExpansion_apply, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfun, integral_sum_mul_klibanovBasis (wx i)
      (fun s α ↦ rx i α * deriv (klibanovBasis d s) α + drx i α * klibanovBasis d s α)
      (fun s ↦ by fun_prop) k]
    simp [Matrix.mulVec, dotProduct, rteGalerkinMatrixX_apply, rx, drx]
  have hint_y1 : IntervalIntegrable
      (fun α ↦ deriv (rteModalExpansion d wy) α * klibanovBasis d k α) volume (-d) d :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_y2 : IntervalIntegrable
      (fun α ↦ ry α * rteModalExpansion d wy α * klibanovBasis d k α) volume (-d) d :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_x : ∀ i : Fin n, IntervalIntegrable (fun α ↦
      (rx i α * deriv (rteModalExpansion d (wx i)) α +
        drx i α * rteModalExpansion d (wx i) α) * klibanovBasis d k α) volume (-d) d := fun i ↦ by
    have := hcrx i; have := hcdrx i; have := hdwx i
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_x_sum : IntervalIntegrable (fun α ↦ ∑ i : Fin n,
      (rx i α * deriv (rteModalExpansion d (wx i)) α +
        drx i α * rteModalExpansion d (wx i) α) * klibanovBasis d k α) volume (-d) d :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hsplit : (fun α ↦ rteLinearTransport n d x wy wx α * klibanovBasis d k α) =
      fun α ↦ (deriv (rteModalExpansion d wy) α * klibanovBasis d k α +
        ry α * rteModalExpansion d wy α * klibanovBasis d k α) +
        ∑ i : Fin n, (rx i α * deriv (rteModalExpansion d (wx i)) α +
          drx i α * rteModalExpansion d (wx i) α) * klibanovBasis d k α := by
    ext α; simp only [rteLinearTransport_def, ry, rx, drx, add_mul, Finset.sum_mul, mul_assoc]
  rw [hsplit, intervalIntegral.integral_add (hint_y1.add hint_y2) hint_x_sum,
    intervalIntegral.integral_add hint_y1 hint_y2,
    intervalIntegral.integral_finsetSum fun i _ ↦ hint_x i, h1, h2]
  simp only [Pi.add_apply, Finset.sum_apply, Matrix.add_mulVec, h3]

/-- Explicit positive constant bounding $A_{n+1}(\mathbf{x})$ and $A_i(\mathbf{x})$ via
`rteGalerkinMatrixBound A d N / a`, depending only on $A$, $d$, and $N$. -/
def rteGalerkinMatrixBound (A d : ℝ) (N : ℕ) : ℝ :=
  rteRayRatioBound A d *
    (2 + ∑ r : Fin N, ∫ α in Set.Icc (-d) d, (deriv (klibanovBasis d r) α) ^ 2)
theorem rteGalerkinMatrixBound_def (A d : ℝ) (N : ℕ) :
    rteGalerkinMatrixBound A d N =
      rteRayRatioBound A d *
        (2 + ∑ r : Fin N, ∫ α in Set.Icc (-d) d, (deriv (klibanovBasis d r) α) ^ 2) := by rfl
/-- Strict positivity of `rteGalerkinMatrixBound A d N`. -/
theorem rteGalerkinMatrixBound_pos (A d : ℝ) (N : ℕ) : 0 < rteGalerkinMatrixBound A d N := by
  rw [rteGalerkinMatrixBound_def]
  have hsum : 0 ≤ ∑ r : Fin N, ∫ α in Set.Icc (-d) d, (deriv (klibanovBasis d r) α) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  exact mul_pos (rteRayRatioBound_pos A d) (by linarith)

private lemma intervalIntegral_abs_mul_klibanovBasis_le_one {d : ℝ} (hd : 0 < d) (s k : ℕ) :
    ∫ α in (-d)..d, |klibanovBasis d s α| * |klibanovBasis d k α| ≤ 1 := by
  have hle : -d ≤ d := by linarith
  have hint_abs : IntervalIntegrable (fun α ↦ |klibanovBasis d s α| * |klibanovBasis d k α|)
      volume (-d) d := Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_maj : IntervalIntegrable
      (fun α ↦ ((klibanovBasis d s α) ^ 2 + (klibanovBasis d k α) ^ 2) / 2) volume (-d) d :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hmono := intervalIntegral.integral_mono_on hle hint_abs hint_maj fun α _ ↦ by
    nlinarith [sq_nonneg (|klibanovBasis d s α| - |klibanovBasis d k α|),
      sq_abs (klibanovBasis d s α), sq_abs (klibanovBasis d k α)]
  have hdiv : (fun α ↦ ((klibanovBasis d s α) ^ 2 + (klibanovBasis d k α) ^ 2) / 2) =
      fun α ↦ (1 / 2 : ℝ) * (klibanovBasis d s α * klibanovBasis d s α +
        klibanovBasis d k α * klibanovBasis d k α) := by ext α; ring
  have hint_ss : IntervalIntegrable (fun α ↦ klibanovBasis d s α * klibanovBasis d s α)
      volume (-d) d := Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_kk : IntervalIntegrable (fun α ↦ klibanovBasis d k α * klibanovBasis d k α)
      volume (-d) d := Continuous.intervalIntegrable (by fun_prop) _ _
  refine hmono.trans_eq ?_
  rw [hdiv, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_ss hint_kk,
    intervalIntegral_klibanovBasis_mul hd s s, intervalIntegral_klibanovBasis_mul hd k k]
  norm_num

/-- Uniform $O(1 / a)$ entrywise bound on `rteGalerkinMatrixY` over `rteClosedPrism n A a b`. -/
theorem abs_rteGalerkinMatrixY_le {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n) (ha : 0 < a)
    (hd : 0 < d) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ rteClosedPrism n A a b)
    (k s : Fin N) :
    |rteGalerkinMatrixY n d N x k s| ≤ rteGalerkinMatrixBound A d N / a := by
  have hle : -d ≤ d := by linarith
  let ry : ℝ → ℝ := fun α ↦
    deriv (fun β ↦ rteRayDir n x β (Fin.last n)) α / rteRayDir n x α (Fin.last n)
  have : Continuous ry := continuous_deriv_rteRayDir_div_last_at hn ha hx (Fin.last n)
  have hint_abs : IntervalIntegrable
      (fun α ↦ |ry α * klibanovBasis d s α * klibanovBasis d k α|) volume (-d) d :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_rhs : IntervalIntegrable
      (fun α ↦ (rteRayRatioBound A d / a) * (|klibanovBasis d s α| * |klibanovBasis d k α|))
      volume (-d) d := Continuous.intervalIntegrable (by fun_prop) _ _
  have h1 : |rteGalerkinMatrixY n d N x k s| ≤
      ∫ α in (-d)..d, |ry α * klibanovBasis d s α * klibanovBasis d k α| := by
    rw [rteGalerkinMatrixY_apply]; exact intervalIntegral.abs_integral_le_integral_abs hle
  have h2 := intervalIntegral.integral_mono_on hle hint_abs hint_rhs fun α _ ↦ by
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (abs_deriv_rteRayDir_div_last_le hn ha hx (Fin.last n)) (by positivity)
  have hsum : 0 ≤ ∑ r : Fin N, ∫ α in Set.Icc (-d) d, (deriv (klibanovBasis d r) α) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hM3 : 0 ≤ rteRayRatioBound A d / a := div_nonneg (rteRayRatioBound_pos A d).le ha.le
  calc |rteGalerkinMatrixY n d N x k s|
      ≤ (rteRayRatioBound A d / a) *
          ∫ α in (-d)..d, |klibanovBasis d s α| * |klibanovBasis d k α| :=
        h1.trans (h2.trans_eq (intervalIntegral.integral_const_mul _ _))
    _ ≤ (rteRayRatioBound A d / a) * 1 :=
        mul_le_mul_of_nonneg_left (intervalIntegral_abs_mul_klibanovBasis_le_one hd s k) hM3
    _ ≤ rteGalerkinMatrixBound A d N / a := by
        rw [mul_one, rteGalerkinMatrixBound_def]
        exact div_le_div_of_nonneg_right
          (le_mul_of_one_le_right (rteRayRatioBound_pos A d).le (by linarith)) ha.le

/-- Uniform $O(1 / a)$ entrywise bound on `rteGalerkinMatrixX` over `rteClosedPrism n A a b`. -/
theorem abs_rteGalerkinMatrixX_le {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n) (ha : 0 < a)
    (hd : 0 < d) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ rteClosedPrism n A a b)
    (i : Fin n) (k s : Fin N) :
    |rteGalerkinMatrixX n d N i x k s| ≤ rteGalerkinMatrixBound A d N / a := by
  have hle : -d ≤ d := by linarith
  let rx : ℝ → ℝ := fun α ↦ rteRayDir n x α i.castSucc / rteRayDir n x α (Fin.last n)
  let drx : ℝ → ℝ := fun α ↦
    deriv (fun β ↦ rteRayDir n x β i.castSucc) α / rteRayDir n x α (Fin.last n)
  have : Continuous rx := continuous_rteRayDir_div_last_at hn ha hx i
  have : Continuous drx := continuous_deriv_rteRayDir_div_last_at hn ha hx i.castSucc
  have hint_abs : IntervalIntegrable
      (fun α ↦ |(rx α * deriv (klibanovBasis d s) α + drx α * klibanovBasis d s α) *
        klibanovBasis d k α|) volume (-d) d := Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_ds : IntervalIntegrable (fun α ↦ (deriv (klibanovBasis d s) α) ^ 2) volume (-d) d :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_kk : IntervalIntegrable (fun α ↦ klibanovBasis d k α * klibanovBasis d k α)
      volume (-d) d := Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_sk : IntervalIntegrable (fun α ↦ |klibanovBasis d s α| * |klibanovBasis d k α|)
      volume (-d) d := Continuous.intervalIntegrable (by fun_prop) _ _
  have h1 : |rteGalerkinMatrixX n d N i x k s| ≤
      ∫ α in (-d)..d, |(rx α * deriv (klibanovBasis d s) α + drx α * klibanovBasis d s α) *
        klibanovBasis d k α| := by
    rw [rteGalerkinMatrixX_apply]; exact intervalIntegral.abs_integral_le_integral_abs hle
  have h2 := intervalIntegral.integral_mono_on hle hint_abs
      ((((hint_ds.add hint_kk).div_const 2).add hint_sk).const_mul (rteRayRatioBound A d / a))
      fun α hα ↦ by
    have hr1 : |rx α| ≤ rteRayRatioBound A d / a := abs_rteRayDir_div_last_le hn ha hx hα i
    have hr2 : |drx α| ≤ rteRayRatioBound A d / a :=
      abs_deriv_rteRayDir_div_last_le hn ha hx i.castSucc
    have hsum_le : |rx α * deriv (klibanovBasis d s) α + drx α * klibanovBasis d s α| ≤
        (rteRayRatioBound A d / a) * |deriv (klibanovBasis d s) α| +
          (rteRayRatioBound A d / a) * |klibanovBasis d s α| := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hr1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hr2 (abs_nonneg _))
    have htri : |(rx α * deriv (klibanovBasis d s) α + drx α * klibanovBasis d s α) *
          klibanovBasis d k α| ≤
        (rteRayRatioBound A d / a) * (|deriv (klibanovBasis d s) α| * |klibanovBasis d k α| +
          |klibanovBasis d s α| * |klibanovBasis d k α|) := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)).trans_eq (by ring)
    refine htri.trans (mul_le_mul_of_nonneg_left ?_
      (div_nonneg (rteRayRatioBound_pos A d).le ha.le))
    nlinarith [sq_nonneg (|deriv (klibanovBasis d s) α| - |klibanovBasis d k α|),
      sq_abs (deriv (klibanovBasis d s) α), sq_abs (klibanovBasis d k α)]
  have hds_le : ∫ α in (-d)..d, (deriv (klibanovBasis d s) α) ^ 2 ≤
      ∑ r : Fin N, ∫ α in Set.Icc (-d) d, (deriv (klibanovBasis d r) α) ^ 2 := by
    rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
    exact Finset.single_le_sum
      (f := fun r : Fin N ↦ ∫ α in Set.Icc (-d) d, (deriv (klibanovBasis d r) α) ^ 2)
      (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ s)
  have hinner : ∫ α in (-d)..d,
      (((deriv (klibanovBasis d s) α) ^ 2 + klibanovBasis d k α * klibanovBasis d k α) / 2 +
        |klibanovBasis d s α| * |klibanovBasis d k α|) ≤
      2 + ∑ r : Fin N, ∫ α in Set.Icc (-d) d, (deriv (klibanovBasis d r) α) ^ 2 := by
    rw [intervalIntegral.integral_add ((hint_ds.add hint_kk).div_const 2) hint_sk,
      intervalIntegral.integral_div, intervalIntegral.integral_add hint_ds hint_kk,
      intervalIntegral_klibanovBasis_mul hd k k]; simp only [↓reduceIte]
    have : 0 ≤ ∑ r : Fin N, ∫ α in Set.Icc (-d) d, (deriv (klibanovBasis d r) α) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    linarith [hds_le, intervalIntegral_abs_mul_klibanovBasis_le_one hd s k]
  calc |rteGalerkinMatrixX n d N i x k s|
      ≤ (rteRayRatioBound A d / a) * ∫ α in (-d)..d,
          (((deriv (klibanovBasis d s) α) ^ 2 + klibanovBasis d k α * klibanovBasis d k α) / 2 +
            |klibanovBasis d s α| * |klibanovBasis d k α|) :=
        h1.trans (h2.trans_eq (intervalIntegral.integral_const_mul _ _))
    _ ≤ (rteRayRatioBound A d / a) *
          (2 + ∑ r : Fin N, ∫ α in Set.Icc (-d) d, (deriv (klibanovBasis d r) α) ^ 2) :=
        mul_le_mul_of_nonneg_left hinner (div_nonneg (rteRayRatioBound_pos A d).le ha.le)
    _ = rteGalerkinMatrixBound A d N / a := by rw [rteGalerkinMatrixBound_def, div_mul_eq_mul_div]

/-! ### 3. Principal Matrix `D_N(x)` and Uniform Perturbation Invertibility -/

/-- For any invertible $M_0 \in \mathbb{R}^{N \times N}$ and $d > 0$, there exist $a_0 > 1$ and
$C > 0$ depending only on $(A, d, N, M_0)$ such that for all $n \ge 1$, $a \ge a_0$,
$b \in \mathbb{R}$, and $\mathbf{x} \in \overline{\Omega}$, $M_0 + A_{n+1}(\mathbf{x})$ is
invertible with entrywise inverse bound $C$ and Euclidean coercivity constant $C^{-2}$. -/
theorem exists_threshold_perturbation_rteGalerkinMatrixY (A d : ℝ) {N : ℕ} (hd : 0 < d)
    (M₀ : Matrix (Fin N) (Fin N) ℝ) (hM₀ : IsUnit M₀) :
    ∃ a₀ > 1, ∃ C > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃a b : ℝ⦄, a₀ ≤ a →
      ∀ ⦃x : EuclideanSpace ℝ (Fin (n + 1))⦄, x ∈ rteClosedPrism n A a b →
        IsUnit (M₀ + rteGalerkinMatrixY n d N x) ∧
        (∀ k s : Fin N, |(M₀ + rteGalerkinMatrixY n d N x)⁻¹ k s| ≤ C) ∧
        (∀ v : EuclideanSpace ℝ (Fin N),
          C⁻¹ ^ 2 * ‖v‖ ^ 2 ≤
            ‖Matrix.toEuclideanLin (M₀ + rteGalerkinMatrixY n d N x) v‖ ^ 2) := by
  obtain ⟨η, hη_pos, C, hC_pos, hpert⟩ := exists_perturbation_inv_bound M₀ hM₀
  let a₀ : ℝ := max 2 (rteGalerkinMatrixBound A d N / η)
  have ha₀_gt : 1 < a₀ := lt_of_lt_of_le one_lt_two (le_max_left 2 _)
  refine ⟨a₀, ha₀_gt, C, hC_pos, fun n hn a b ha x hx ↦ hpert _ fun k s ↦ ?_⟩
  have ha_pos : 0 < a := (zero_lt_one.trans ha₀_gt).trans_le ha
  have hdiv : rteGalerkinMatrixBound A d N / a ≤ η := by
    have hle : rteGalerkinMatrixBound A d N / η ≤ a := (le_max_right 2 _).trans ha
    rwa [div_le_iff₀ ha_pos, mul_comm, ← div_le_iff₀ hη_pos]
  exact (abs_rteGalerkinMatrixY_le hn ha_pos hd hx k s).trans hdiv

/-- Exact Galerkin principal vertical-transport matrix
$D_N(\mathbf{x}) = M_N^T + A_{n+1}(\mathbf{x})$. -/
def rtePrincipalMatrix (n : ℕ) (d : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin N) (Fin N) ℝ := (klibanovDerivMatrix d N)ᵀ + rteGalerkinMatrixY n d N x
theorem rtePrincipalMatrix_def (n : ℕ) (d : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rtePrincipalMatrix n d N x = (klibanovDerivMatrix d N)ᵀ + rteGalerkinMatrixY n d N x := by rfl
@[grind =] theorem rtePrincipalMatrix_apply (n : ℕ) (d : ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (k s : Fin N) :
    rtePrincipalMatrix n d N x k s =
      klibanovDerivMatrix d N s k + rteGalerkinMatrixY n d N x k s := by rfl

/-- Literal principal vertical-transport matrix
$D_N^{\mathrm{lit}}(\mathbf{x}) = M_N + A_{n+1}(\mathbf{x})$. -/
def rtePrincipalMatrixLit (n : ℕ) (d : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin N) (Fin N) ℝ := klibanovDerivMatrix d N + rteGalerkinMatrixY n d N x
theorem rtePrincipalMatrixLit_def (n : ℕ) (d : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rtePrincipalMatrixLit n d N x = klibanovDerivMatrix d N + rteGalerkinMatrixY n d N x := by rfl
@[grind =] theorem rtePrincipalMatrixLit_apply (n : ℕ) (d : ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (k s : Fin N) :
    rtePrincipalMatrixLit n d N x k s =
      klibanovDerivMatrix d N k s + rteGalerkinMatrixY n d N x k s := by rfl
/-- Transpose duality `(rtePrincipalMatrixLit n d N x)ᵀ = rtePrincipalMatrix n d N x`. -/
@[simp, grind =] theorem transpose_rtePrincipalMatrixLit (n : ℕ) (d : ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (rtePrincipalMatrixLit n d N x)ᵀ = rtePrincipalMatrix n d N x := by
  rw [rtePrincipalMatrixLit_def, Matrix.transpose_add, transpose_rteGalerkinMatrixY,
    rtePrincipalMatrix_def]
/-- Transpose duality `(rtePrincipalMatrix n d N x)ᵀ = rtePrincipalMatrixLit n d N x`. -/
@[simp, grind =] theorem transpose_rtePrincipalMatrix (n : ℕ) (d : ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (rtePrincipalMatrix n d N x)ᵀ = rtePrincipalMatrixLit n d N x := by
  rw [← transpose_rtePrincipalMatrixLit, Matrix.transpose_transpose]
/-- Factorization `rtePrincipalMatrix n d N x = M_Nᵀ * (1 + (M_Nᵀ)⁻¹ * A_{n+1}(x))` for $d > 0$. -/
theorem rtePrincipalMatrix_eq_mul_one_add {d : ℝ} (hd : 0 < d) (n N : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rtePrincipalMatrix n d N x =
      (klibanovDerivMatrix d N)ᵀ *
        (1 + ((klibanovDerivMatrix d N)ᵀ)⁻¹ * rteGalerkinMatrixY n d N x) := by
  have hdet : IsUnit (klibanovDerivMatrix d N)ᵀ.det := by
    rw [det_transpose_klibanovDerivMatrix hd N]; exact isUnit_one
  rw [mul_add, mul_one, ← mul_assoc, Matrix.mul_nonsing_inv _ hdet, one_mul, rtePrincipalMatrix_def]
/-- Factorization `rtePrincipalMatrixLit n d N x = M_N * (1 + M_N⁻¹ * A_{n+1}(x))` for $d > 0$. -/
theorem rtePrincipalMatrixLit_eq_mul_one_add {d : ℝ} (hd : 0 < d) (n N : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rtePrincipalMatrixLit n d N x =
      klibanovDerivMatrix d N *
        (1 + (klibanovDerivMatrix d N)⁻¹ * rteGalerkinMatrixY n d N x) := by
  have hdet : IsUnit (klibanovDerivMatrix d N).det := by
    rw [det_klibanovDerivMatrix hd N]; exact isUnit_one
  rw [mul_add, mul_one, ← mul_assoc, Matrix.mul_nonsing_inv _ hdet, one_mul,
    rtePrincipalMatrixLit_def]
/-- Continuity of `rtePrincipalMatrix n d N` on `rteClosedPrism n A a b` ($n \ge 1$, $a > 0$). -/
theorem continuousOn_rtePrincipalMatrix {n : ℕ} {A a b : ℝ} (d : ℝ) (N : ℕ)
    (hn : 1 ≤ n) (ha : 0 < a) :
    ContinuousOn (rtePrincipalMatrix n d N) (rteClosedPrism n A a b) :=
  continuousOn_const.add (continuousOn_rteGalerkinMatrixY d N hn ha)
/-- Continuity of `rtePrincipalMatrixLit n d N` on `rteClosedPrism n A a b` ($n \ge 1$, $a > 0$). -/
theorem continuousOn_rtePrincipalMatrixLit {n : ℕ} {A a b : ℝ} (d : ℝ) (N : ℕ)
    (hn : 1 ≤ n) (ha : 0 < a) :
    ContinuousOn (rtePrincipalMatrixLit n d N) (rteClosedPrism n A a b) :=
  continuousOn_const.add (continuousOn_rteGalerkinMatrixY d N hn ha)

/-- Explicit positive entrywise upper bound constant for `rtePrincipalMatrix` and
`rtePrincipalMatrixLit` on $\overline{\Omega}$ when $a \ge 1$. -/
def rtePrincipalMatrixBound (A d : ℝ) (N : ℕ) : ℝ :=
  (∑ r : Fin N, ∑ c : Fin N, |klibanovDerivMatrix d N r c|) + rteGalerkinMatrixBound A d N
theorem rtePrincipalMatrixBound_def (A d : ℝ) (N : ℕ) :
    rtePrincipalMatrixBound A d N =
      (∑ r : Fin N, ∑ c : Fin N, |klibanovDerivMatrix d N r c|) +
        rteGalerkinMatrixBound A d N := by rfl
/-- Strict positivity of `rtePrincipalMatrixBound A d N`. -/
theorem rtePrincipalMatrixBound_pos (A d : ℝ) (N : ℕ) : 0 < rtePrincipalMatrixBound A d N := by
  rw [rtePrincipalMatrixBound_def]
  have hsum : 0 ≤ ∑ r : Fin N, ∑ c : Fin N, |klibanovDerivMatrix d N r c| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith [rteGalerkinMatrixBound_pos A d N]

/-- Canonical distance threshold $a_0(A, d, N) > 1$ ensuring simultaneous invertibility and uniform
inverse/coercivity bounds for both `rtePrincipalMatrix` and `rtePrincipalMatrixLit`. -/
def rteInvertibilityThreshold (A d : ℝ) (N : ℕ) : ℝ :=
  if hd : 0 < d then
    max (exists_threshold_perturbation_rteGalerkinMatrixY A d hd (klibanovDerivMatrix d N)ᵀ
          (isUnit_transpose_klibanovDerivMatrix hd N)).choose
        (exists_threshold_perturbation_rteGalerkinMatrixY A d hd (klibanovDerivMatrix d N)
          (isUnit_klibanovDerivMatrix hd N)).choose
  else 2
/-- `1 < rteInvertibilityThreshold A d N` for all $A, d \in \mathbb{R}$ and $N \in \mathbb{N}$. -/
theorem one_lt_rteInvertibilityThreshold (A d : ℝ) (N : ℕ) :
    1 < rteInvertibilityThreshold A d N := by
  dsimp [rteInvertibilityThreshold]; split_ifs with hd
  · exact lt_max_of_lt_left
      (exists_threshold_perturbation_rteGalerkinMatrixY A d hd (klibanovDerivMatrix d N)ᵀ
        (isUnit_transpose_klibanovDerivMatrix hd N)).choose_spec.1
  · exact one_lt_two
/-- Strict positivity of `rteInvertibilityThreshold A d N`. -/
theorem rteInvertibilityThreshold_pos (A d : ℝ) (N : ℕ) : 0 < rteInvertibilityThreshold A d N :=
  zero_lt_one.trans (one_lt_rteInvertibilityThreshold A d N)

/-- Uniform upper bound constant on the entries of `(rtePrincipalMatrix n d N x)⁻¹` and
`(rtePrincipalMatrixLit n d N x)⁻¹` (and inverse-square Euclidean coercivity constant) for
$a \ge \mathrm{rteInvertibilityThreshold}\,A\,d\,N$, depending only on $A$, $d$, and $N$. -/
def rtePrincipalInvBound (A d : ℝ) (N : ℕ) : ℝ :=
  if hd : 0 < d then
    max (rtePrincipalMatrixBound A d N)
      (max (exists_threshold_perturbation_rteGalerkinMatrixY A d hd (klibanovDerivMatrix d N)ᵀ
              (isUnit_transpose_klibanovDerivMatrix hd N)).choose_spec.2.choose
           (exists_threshold_perturbation_rteGalerkinMatrixY A d hd (klibanovDerivMatrix d N)
              (isUnit_klibanovDerivMatrix hd N)).choose_spec.2.choose)
  else rtePrincipalMatrixBound A d N
/-- Strict positivity of `rtePrincipalInvBound A d N`. -/
theorem rtePrincipalInvBound_pos (A d : ℝ) (N : ℕ) : 0 < rtePrincipalInvBound A d N := by
  dsimp [rtePrincipalInvBound]; split_ifs <;>
    first | exact lt_max_of_lt_left (rtePrincipalMatrixBound_pos A d N)
          | exact rtePrincipalMatrixBound_pos A d N

private lemma abs_klibanovDerivMatrix_le_sum (d : ℝ) {N : ℕ} (r c : Fin N) :
    |klibanovDerivMatrix d N r c| ≤ ∑ i : Fin N, ∑ j : Fin N, |klibanovDerivMatrix d N i j| :=
  (Finset.single_le_sum (fun j _ ↦ abs_nonneg (klibanovDerivMatrix d N r j))
    (Finset.mem_univ c)).trans (Finset.single_le_sum
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (klibanovDerivMatrix d N i j))
      (Finset.mem_univ r))

/-- Uniform entrywise upper bound on `rtePrincipalMatrix` across $\overline{\Omega}$. -/
theorem abs_rtePrincipalMatrix_le {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n) (hd : 0 < d)
    (ha : rteInvertibilityThreshold A d N ≤ a) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ rteClosedPrism n A a b) (k s : Fin N) :
    |rtePrincipalMatrix n d N x k s| ≤ rtePrincipalMatrixBound A d N := by
  have ha_gt : 1 < a := (one_lt_rteInvertibilityThreshold A d N).trans_le ha
  rw [rtePrincipalMatrix_apply, rtePrincipalMatrixBound_def]
  exact (abs_add_le _ _).trans (add_le_add (abs_klibanovDerivMatrix_le_sum d s k)
    ((abs_rteGalerkinMatrixY_le hn (zero_lt_one.trans ha_gt) hd hx k s).trans
      (div_le_self (rteGalerkinMatrixBound_pos A d N).le ha_gt.le)))
/-- Uniform entrywise upper bound on `rtePrincipalMatrixLit` across $\overline{\Omega}$. -/
theorem abs_rtePrincipalMatrixLit_le {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n) (hd : 0 < d)
    (ha : rteInvertibilityThreshold A d N ≤ a) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ rteClosedPrism n A a b) (k s : Fin N) :
    |rtePrincipalMatrixLit n d N x k s| ≤ rtePrincipalMatrixBound A d N := by
  have ha_gt : 1 < a := (one_lt_rteInvertibilityThreshold A d N).trans_le ha
  rw [rtePrincipalMatrixLit_apply, rtePrincipalMatrixBound_def]
  exact (abs_add_le _ _).trans (add_le_add (abs_klibanovDerivMatrix_le_sum d k s)
    ((abs_rteGalerkinMatrixY_le hn (zero_lt_one.trans ha_gt) hd hx k s).trans
      (div_le_self (rteGalerkinMatrixBound_pos A d N).le ha_gt.le)))

private lemma rtePrincipalMatrix_perturb_core {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n)
    (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ rteClosedPrism n A a b) :
    (IsUnit (rtePrincipalMatrix n d N x) ∧
      (∀ k s : Fin N, |(rtePrincipalMatrix n d N x)⁻¹ k s| ≤ rtePrincipalInvBound A d N) ∧
      (∀ v : EuclideanSpace ℝ (Fin N),
        (rtePrincipalInvBound A d N)⁻¹ ^ 2 * ‖v‖ ^ 2 ≤
          ‖Matrix.toEuclideanLin (rtePrincipalMatrix n d N x) v‖ ^ 2)) ∧
    (IsUnit (rtePrincipalMatrixLit n d N x) ∧
      (∀ k s : Fin N, |(rtePrincipalMatrixLit n d N x)⁻¹ k s| ≤ rtePrincipalInvBound A d N) ∧
      (∀ v : EuclideanSpace ℝ (Fin N),
        (rtePrincipalInvBound A d N)⁻¹ ^ 2 * ‖v‖ ^ 2 ≤
          ‖Matrix.toEuclideanLin (rtePrincipalMatrixLit n d N x) v‖ ^ 2)) := by
  let ht := exists_threshold_perturbation_rteGalerkinMatrixY A d hd (klibanovDerivMatrix d N)ᵀ
    (isUnit_transpose_klibanovDerivMatrix hd N)
  let hl := exists_threshold_perturbation_rteGalerkinMatrixY A d hd (klibanovDerivMatrix d N)
    (isUnit_klibanovDerivMatrix hd N)
  have hth_eq : rteInvertibilityThreshold A d N = max ht.choose hl.choose := by
    simp only [rteInvertibilityThreshold, hd, ↓reduceDIte]
  have hinv_eq : rtePrincipalInvBound A d N =
      max (rtePrincipalMatrixBound A d N)
        (max ht.choose_spec.2.choose hl.choose_spec.2.choose) := by
    simp only [rtePrincipalInvBound, hd, ↓reduceDIte]
  obtain ⟨hUnit_t, hInv_t, hCoerc_t⟩ :=
    ht.choose_spec.2.choose_spec.2 hn ((le_max_left _ _).trans (hth_eq ▸ ha)) hx
  obtain ⟨hUnit_l, hInv_l, hCoerc_l⟩ :=
    hl.choose_spec.2.choose_spec.2 hn ((le_max_right _ _).trans (hth_eq ▸ ha)) hx
  have hCt_le : ht.choose_spec.2.choose ≤ rtePrincipalInvBound A d N :=
    hinv_eq ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hCl_le : hl.choose_spec.2.choose ≤ rtePrincipalInvBound A d N :=
    hinv_eq ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hC_pos := rtePrincipalInvBound_pos A d N
  refine ⟨⟨hUnit_t, fun k s ↦ (hInv_t k s).trans hCt_le, fun v ↦ ?_⟩,
    ⟨hUnit_l, fun k s ↦ (hInv_l k s).trans hCl_le, fun v ↦ ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hC_pos.le)
      (inv_anti₀ ht.choose_spec.2.choose_spec.1 hCt_le) 2) (sq_nonneg _)).trans (hCoerc_t v)
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hC_pos.le)
      (inv_anti₀ hl.choose_spec.2.choose_spec.1 hCl_le) 2) (sq_nonneg _)).trans (hCoerc_l v)

/-- Invertibility (`IsUnit`) of `rtePrincipalMatrix n d N x` on $\overline{\Omega}$. -/
theorem isUnit_rtePrincipalMatrix {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n) (hd : 0 < d)
    (ha : rteInvertibilityThreshold A d N ≤ a) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ rteClosedPrism n A a b) : IsUnit (rtePrincipalMatrix n d N x) :=
  (rtePrincipalMatrix_perturb_core hn hd ha hx).1.1
/-- Invertibility (`IsUnit`) of `rtePrincipalMatrixLit n d N x` on $\overline{\Omega}$. -/
theorem isUnit_rtePrincipalMatrixLit {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n) (hd : 0 < d)
    (ha : rteInvertibilityThreshold A d N ≤ a) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ rteClosedPrism n A a b) : IsUnit (rtePrincipalMatrixLit n d N x) :=
  (rtePrincipalMatrix_perturb_core hn hd ha hx).2.1
/-- Uniform entrywise inverse bound on `(rtePrincipalMatrix n d N x)⁻¹` across $\overline{\Omega}$.
-/
theorem abs_rtePrincipalMatrix_inv_le {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n) (hd : 0 < d)
    (ha : rteInvertibilityThreshold A d N ≤ a) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ rteClosedPrism n A a b) (k s : Fin N) :
    |(rtePrincipalMatrix n d N x)⁻¹ k s| ≤ rtePrincipalInvBound A d N :=
  (rtePrincipalMatrix_perturb_core hn hd ha hx).1.2.1 k s
/-- Uniform entrywise inverse bound on `(rtePrincipalMatrixLit n d N x)⁻¹` across
$\overline{\Omega}$. -/
theorem abs_rtePrincipalMatrixLit_inv_le {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n) (hd : 0 < d)
    (ha : rteInvertibilityThreshold A d N ≤ a) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ rteClosedPrism n A a b) (k s : Fin N) :
    |(rtePrincipalMatrixLit n d N x)⁻¹ k s| ≤ rtePrincipalInvBound A d N :=
  (rtePrincipalMatrix_perturb_core hn hd ha hx).2.2.1 k s
/-- Uniform Euclidean coercivity of `rtePrincipalMatrix n d N x` across $\overline{\Omega}$. -/
theorem norm_sq_toEuclideanLin_rtePrincipalMatrix_ge {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n)
    (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ rteClosedPrism n A a b) (v : EuclideanSpace ℝ (Fin N)) :
    (rtePrincipalInvBound A d N)⁻¹ ^ 2 * ‖v‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin (rtePrincipalMatrix n d N x) v‖ ^ 2 :=
  (rtePrincipalMatrix_perturb_core hn hd ha hx).1.2.2 v
/-- Uniform Euclidean coercivity of `rtePrincipalMatrixLit n d N x` across $\overline{\Omega}$. -/
theorem norm_sq_toEuclideanLin_rtePrincipalMatrixLit_ge {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n)
    (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ rteClosedPrism n A a b) (v : EuclideanSpace ℝ (Fin N)) :
    (rtePrincipalInvBound A d N)⁻¹ ^ 2 * ‖v‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin (rtePrincipalMatrixLit n d N x) v‖ ^ 2 :=
  (rtePrincipalMatrix_perturb_core hn hd ha hx).2.2.2 v

private lemma continuousOn_matrix_inv_of_isUnit {X : Type*} [TopologicalSpace X] {N : ℕ}
    {D : X → Matrix (Fin N) (Fin N) ℝ} {S : Set X} (hD : ContinuousOn D S)
    (hUnit : ∀ x ∈ S, IsUnit (D x)) : ContinuousOn (fun x ↦ (D x)⁻¹) S := fun x hx ↦ by
  have hdet_ne : (D x).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det (D x)).mp (hUnit x hx)).ne_zero
  exact (continuousAt_matrix_inv (D x)
    ((Ring.inverse_eq_inv' (G₀ := ℝ)) ▸ continuousAt_inv₀ hdet_ne)).comp_continuousWithinAt
    (hD x hx)

/-- Continuity of `x ↦ (rtePrincipalMatrix n d N x)⁻¹` on `rteClosedPrism n A a b`. -/
theorem continuousOn_rtePrincipalMatrix_inv {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n)
    (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a) :
    ContinuousOn (fun x ↦ (rtePrincipalMatrix n d N x)⁻¹) (rteClosedPrism n A a b) :=
  continuousOn_matrix_inv_of_isUnit
    (continuousOn_rtePrincipalMatrix d N hn ((rteInvertibilityThreshold_pos A d N).trans_le ha))
    fun _ hx ↦ isUnit_rtePrincipalMatrix hn hd ha hx
/-- Continuity of `x ↦ (rtePrincipalMatrixLit n d N x)⁻¹` on `rteClosedPrism n A a b`. -/
theorem continuousOn_rtePrincipalMatrixLit_inv {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n)
    (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a) :
    ContinuousOn (fun x ↦ (rtePrincipalMatrixLit n d N x)⁻¹) (rteClosedPrism n A a b) :=
  continuousOn_matrix_inv_of_isUnit
    (continuousOn_rtePrincipalMatrixLit d N hn ((rteInvertibilityThreshold_pos A d N).trans_le ha))
    fun _ hx ↦ isUnit_rtePrincipalMatrixLit hn hd ha hx

/-! ### 4. Spatial Grid Embedding, Normalized Matrices `G_i`, and Pointwise Transport Coercivity -/

/-- Every grid coordinate `rteGridCoord A m r` lies in $[-A, A]$ whenever $0 \le A$. -/
theorem rteGridCoord_mem_Icc {A : ℝ} {m : ℕ} (hA : 0 ≤ A) (r : Fin (m + 1)) :
    rteGridCoord A m r ∈ Set.Icc (-A) A := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Fin.eq_zero r, rteGridCoord_zero]; exact ⟨le_rfl, by linarith⟩
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hstep_nonneg : 0 ≤ rteGridStep A m := by rw [rteGridStep_def]; positivity
    have hr_le : ((r : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr (Nat.le_of_lt_succ r.isLt)
    rw [Set.mem_Icc, rteGridCoord_def]
    refine ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (r : ℕ)) hstep_nonneg], ?_⟩
    have hmul := mul_le_mul_of_nonneg_right hr_le hstep_nonneg
    have hfull : (m : ℝ) * rteGridStep A m = 2 * A := by
      rw [rteGridStep_def, mul_div_cancel₀ _ hm_pos.ne']
    linarith

/-- Spatial grid point $\mathbf{x}^h = (x_{1, j_1}, \dots, x_{n, j_n}, y) \in \mathbb{R}^{n+1}$. -/
def rteGridPoint {n m : ℕ} (A : ℝ) (j : FullGridIndex n m) (y : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.lastCases y fun i : Fin n ↦ rteGridCoord A m (j i))
theorem rteGridPoint_def {n m : ℕ} (A : ℝ) (j : FullGridIndex n m) (y : ℝ) :
    rteGridPoint A j y =
      WithLp.toLp 2 (Fin.lastCases y fun i : Fin n ↦ rteGridCoord A m (j i)) := by rfl
@[simp, grind =] theorem rteGridPoint_castSucc {n m : ℕ} (A : ℝ) (j : FullGridIndex n m) (y : ℝ)
    (i : Fin n) : rteGridPoint A j y i.castSucc = rteGridCoord A m (j i) := by
  simp [rteGridPoint_def]
@[simp, grind =] theorem rteGridPoint_last {n m : ℕ} (A : ℝ) (j : FullGridIndex n m) (y : ℝ) :
    rteGridPoint A j y (Fin.last n) = y := by simp [rteGridPoint_def]
/-- Continuity of `y ↦ rteGridPoint A j y` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_rteGridPoint {n m : ℕ} (A : ℝ) (j : FullGridIndex n m) :
    Continuous (rteGridPoint A j) := by
  have hdecomp : rteGridPoint A j =
      fun y ↦ rteGridPoint A j 0 + y • EuclideanSpace.single (Fin.last n) 1 := by
    ext y k; refine Fin.lastCases (by simp) (fun i ↦ by simp [Fin.castSucc_ne_last]) k
  rw [hdecomp]; exact continuous_const.add (continuous_id.smul continuous_const)
/-- For $0 \le A$ and $y \in [a, b]$, `rteGridPoint A j y ∈ rteClosedPrism n A a b`. -/
theorem rteGridPoint_mem_rteClosedPrism {n m : ℕ} {A a b y : ℝ} (hA : 0 ≤ A)
    (j : FullGridIndex n m) (hy : y ∈ Set.Icc a b) :
    rteGridPoint A j y ∈ rteClosedPrism n A a b := by
  rw [mem_rteClosedPrism]
  exact ⟨fun i ↦ by simpa using rteGridCoord_mem_Icc hA (j i), by simpa using hy⟩
/-- For $0 < A$, $2 \le m$, `j : InteriorGridIndex n m`, and $y \in (a, b)$,
`rteGridPoint A (interiorToFullGrid hm j) y ∈ rtePrism n A a b`. -/
theorem rteGridPoint_interior_mem_rtePrism {n m : ℕ} {A a b y : ℝ} (hA : 0 < A) (hm : 2 ≤ m)
    (j : InteriorGridIndex n m) (hy : y ∈ Set.Ioo a b) :
    rteGridPoint A (interiorToFullGrid hm j) y ∈ rtePrism n A a b := by
  rw [mem_rtePrism]
  refine ⟨fun i ↦ ?_, by simpa using hy⟩
  rw [rteGridPoint_castSucc]; have hj := (j i).isLt
  exact rteGridCoord_mem_Ioo hA hm (interiorToFullGrid hm j i)
    (by simp [interiorToFullGrid_apply]) (by simp [interiorToFullGrid_apply]; omega)

/-- Normalized horizontal transport matrix
$G_i(\mathbf{x}) = (D_N(\mathbf{x}))^{-1} A_i(\mathbf{x})$. -/
def rteNormalizedMatrixG (n : ℕ) (d : ℝ) (N : ℕ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : Matrix (Fin N) (Fin N) ℝ :=
  (rtePrincipalMatrix n d N x)⁻¹ * rteGalerkinMatrixX n d N i x
theorem rteNormalizedMatrixG_def (n : ℕ) (d : ℝ) (N : ℕ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteNormalizedMatrixG n d N i x =
      (rtePrincipalMatrix n d N x)⁻¹ * rteGalerkinMatrixX n d N i x := by rfl
@[grind =] theorem rteNormalizedMatrixG_apply (n : ℕ) (d : ℝ) (N : ℕ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (k s : Fin N) :
    rteNormalizedMatrixG n d N i x k s =
      ∑ r : Fin N, (rtePrincipalMatrix n d N x)⁻¹ k r * rteGalerkinMatrixX n d N i x r s := by
  rw [rteNormalizedMatrixG_def, Matrix.mul_apply]

/-- Normalized horizontal transport matrix
$G_i^{\mathrm{lit}}(\mathbf{x}) = (D_N^{\mathrm{lit}}(\mathbf{x}))^{-1} A_i(\mathbf{x})$. -/
def rteNormalizedMatrixGLit (n : ℕ) (d : ℝ) (N : ℕ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : Matrix (Fin N) (Fin N) ℝ :=
  (rtePrincipalMatrixLit n d N x)⁻¹ * rteGalerkinMatrixX n d N i x
theorem rteNormalizedMatrixGLit_def (n : ℕ) (d : ℝ) (N : ℕ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteNormalizedMatrixGLit n d N i x =
      (rtePrincipalMatrixLit n d N x)⁻¹ * rteGalerkinMatrixX n d N i x := by rfl
@[grind =] theorem rteNormalizedMatrixGLit_apply (n : ℕ) (d : ℝ) (N : ℕ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (k s : Fin N) :
    rteNormalizedMatrixGLit n d N i x k s =
      ∑ r : Fin N, (rtePrincipalMatrixLit n d N x)⁻¹ k r * rteGalerkinMatrixX n d N i x r s := by
  rw [rteNormalizedMatrixGLit_def, Matrix.mul_apply]
/-- Continuity of `rteNormalizedMatrixG n d N i` on `rteClosedPrism n A a b`. -/
theorem continuousOn_rteNormalizedMatrixG {n : ℕ} {A a b d : ℝ} {N : ℕ} (i : Fin n) (hn : 1 ≤ n)
    (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a) :
    ContinuousOn (rteNormalizedMatrixG n d N i) (rteClosedPrism n A a b) :=
  (continuousOn_rtePrincipalMatrix_inv hn hd ha).mul
    (continuousOn_rteGalerkinMatrixX d N i hn ((rteInvertibilityThreshold_pos A d N).trans_le ha))
/-- Continuity of `rteNormalizedMatrixGLit n d N i` on `rteClosedPrism n A a b`. -/
theorem continuousOn_rteNormalizedMatrixGLit {n : ℕ} {A a b d : ℝ} {N : ℕ} (i : Fin n) (hn : 1 ≤ n)
    (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a) :
    ContinuousOn (rteNormalizedMatrixGLit n d N i) (rteClosedPrism n A a b) :=
  (continuousOn_rtePrincipalMatrixLit_inv hn hd ha).mul
    (continuousOn_rteGalerkinMatrixX d N i hn ((rteInvertibilityThreshold_pos A d N).trans_le ha))
/-- Continuity of `y ↦ rteNormalizedMatrixG n d N i (rteGridPoint A j y)` on $[a, b]$. -/
theorem continuousOn_rteNormalizedMatrixG_rteGridPoint {n m : ℕ} {A a b d : ℝ} {N : ℕ} (i : Fin n)
    (j : FullGridIndex n m) (hA : 0 ≤ A) (hn : 1 ≤ n) (hd : 0 < d)
    (ha : rteInvertibilityThreshold A d N ≤ a) :
    ContinuousOn (fun y ↦ rteNormalizedMatrixG n d N i (rteGridPoint A j y)) (Set.Icc a b) :=
  (continuousOn_rteNormalizedMatrixG i hn hd ha).comp (continuous_rteGridPoint A j).continuousOn
    fun _ hy ↦ rteGridPoint_mem_rteClosedPrism hA j hy

/-- Explicit positive constant bounding `rteNormalizedMatrixG` and `rteNormalizedMatrixGLit`
entrywise across $\overline{\Omega}$ for $a \ge \mathrm{rteInvertibilityThreshold}\,A\,d\,N$. -/
def rteNormalizedMatrixGBound (A d : ℝ) (N : ℕ) : ℝ :=
  ((N : ℝ) + 1) * rtePrincipalInvBound A d N * rteGalerkinMatrixBound A d N
theorem rteNormalizedMatrixGBound_def (A d : ℝ) (N : ℕ) :
    rteNormalizedMatrixGBound A d N =
      ((N : ℝ) + 1) * rtePrincipalInvBound A d N * rteGalerkinMatrixBound A d N := by rfl
/-- Strict positivity of `rteNormalizedMatrixGBound A d N`. -/
theorem rteNormalizedMatrixGBound_pos (A d : ℝ) (N : ℕ) : 0 < rteNormalizedMatrixGBound A d N := by
  rw [rteNormalizedMatrixGBound_def]
  have := rtePrincipalInvBound_pos A d N; have := rteGalerkinMatrixBound_pos A d N; positivity

private lemma abs_mul_matrix_entry_le {N : ℕ} {P Q : Matrix (Fin N) (Fin N) ℝ} {C B a : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (ha : 0 < a) (hP : ∀ k r, |P k r| ≤ C)
    (hQ : ∀ r s, |Q r s| ≤ B / a) (k s : Fin N) :
    |(P * Q) k s| ≤ (((N : ℝ) + 1) * C * B) / a := by
  rw [Matrix.mul_apply]
  calc |∑ r : Fin N, P k r * Q r s|
      ≤ ∑ r : Fin N, |P k r| * |Q r s| := by
        simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun r : Fin N ↦ P k r * Q r s) Finset.univ
    _ ≤ ∑ _ : Fin N, C * (B / a) :=
        Finset.sum_le_sum fun r _ ↦ mul_le_mul (hP k r) (hQ r s) (abs_nonneg _) hC
    _ = ((N : ℝ) * C * B) / a := by simp [mul_div_assoc, mul_assoc]
    _ ≤ (((N : ℝ) + 1) * C * B) / a := div_le_div_of_nonneg_right (by nlinarith) ha.le

/-- Uniform $O(1 / a)$ entrywise bound on `rteNormalizedMatrixG` over `rteClosedPrism n A a b`. -/
theorem abs_rteNormalizedMatrixG_le_div_a {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n) (hd : 0 < d)
    (ha : rteInvertibilityThreshold A d N ≤ a) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ rteClosedPrism n A a b) (i : Fin n) (k s : Fin N) :
    |rteNormalizedMatrixG n d N i x k s| ≤ rteNormalizedMatrixGBound A d N / a := by
  have ha_pos : 0 < a := (rteInvertibilityThreshold_pos A d N).trans_le ha
  rw [rteNormalizedMatrixG_def, rteNormalizedMatrixGBound_def]
  exact abs_mul_matrix_entry_le (rtePrincipalInvBound_pos A d N).le
    (rteGalerkinMatrixBound_pos A d N).le ha_pos (abs_rtePrincipalMatrix_inv_le hn hd ha hx)
    (abs_rteGalerkinMatrixX_le hn ha_pos hd hx i) k s
/-- Uniform $a$-independent entrywise bound on `rteNormalizedMatrixG` across $\overline{\Omega}$. -/
theorem abs_rteNormalizedMatrixG_le {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n) (hd : 0 < d)
    (ha : rteInvertibilityThreshold A d N ≤ a) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ rteClosedPrism n A a b) (i : Fin n) (k s : Fin N) :
    |rteNormalizedMatrixG n d N i x k s| ≤ rteNormalizedMatrixGBound A d N :=
  (abs_rteNormalizedMatrixG_le_div_a hn hd ha hx i k s).trans
    (div_le_self (rteNormalizedMatrixGBound_pos A d N).le
      ((one_lt_rteInvertibilityThreshold A d N).trans_le ha).le)
/-- Uniform $O(1 / a)$ entrywise bound on `rteNormalizedMatrixGLit` over `rteClosedPrism n A a b`.
-/
theorem abs_rteNormalizedMatrixGLit_le_div_a {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n)
    (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ rteClosedPrism n A a b) (i : Fin n) (k s : Fin N) :
    |rteNormalizedMatrixGLit n d N i x k s| ≤ rteNormalizedMatrixGBound A d N / a := by
  have ha_pos : 0 < a := (rteInvertibilityThreshold_pos A d N).trans_le ha
  rw [rteNormalizedMatrixGLit_def, rteNormalizedMatrixGBound_def]
  exact abs_mul_matrix_entry_le (rtePrincipalInvBound_pos A d N).le
    (rteGalerkinMatrixBound_pos A d N).le ha_pos (abs_rtePrincipalMatrixLit_inv_le hn hd ha hx)
    (abs_rteGalerkinMatrixX_le hn ha_pos hd hx i) k s
/-- Uniform $a$-independent entrywise bound on `rteNormalizedMatrixGLit` across
$\overline{\Omega}$. -/
theorem abs_rteNormalizedMatrixGLit_le {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n) (hd : 0 < d)
    (ha : rteInvertibilityThreshold A d N ≤ a) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ rteClosedPrism n A a b) (i : Fin n) (k s : Fin N) :
    |rteNormalizedMatrixGLit n d N i x k s| ≤ rteNormalizedMatrixGBound A d N :=
  (abs_rteNormalizedMatrixGLit_le_div_a hn hd ha hx i k s).trans
    (div_le_self (rteNormalizedMatrixGBound_pos A d N).le
      ((one_lt_rteInvertibilityThreshold A d N).trans_le ha).le)

private lemma toEuclideanLin_mul_inv_factor {n N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (hD : IsUnit D) (X : Fin n → Matrix (Fin N) (Fin N) ℝ)
    (wy : EuclideanSpace ℝ (Fin N)) (wx : Fin n → EuclideanSpace ℝ (Fin N))
    (F : EuclideanSpace ℝ (Fin N)) :
    Matrix.toEuclideanLin D
        (wy + (∑ i : Fin n, Matrix.toEuclideanLin (D⁻¹ * X i) (wx i)) +
          Matrix.toEuclideanLin D⁻¹ F) =
      Matrix.toEuclideanLin D wy + (∑ i : Fin n, Matrix.toEuclideanLin (X i) (wx i)) + F := by
  have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
  rw [map_add, map_add, map_sum]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← mul_assoc,
      Matrix.mul_nonsing_inv D hdet, one_mul]
  · rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv D hdet, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Affine inhomogeneous factorization of the principal transport residual on $\overline{\Omega}$.
-/
theorem toEuclideanLin_principal_transport_add_eq {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n)
    (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ rteClosedPrism n A a b) (wy : EuclideanSpace ℝ (Fin N))
    (wx : Fin n → EuclideanSpace ℝ (Fin N)) (F : EuclideanSpace ℝ (Fin N)) :
    Matrix.toEuclideanLin (rtePrincipalMatrix n d N x)
        (wy + (∑ i : Fin n, Matrix.toEuclideanLin (rteNormalizedMatrixG n d N i x) (wx i)) +
          Matrix.toEuclideanLin (rtePrincipalMatrix n d N x)⁻¹ F) =
      Matrix.toEuclideanLin (rtePrincipalMatrix n d N x) wy +
        (∑ i : Fin n, Matrix.toEuclideanLin (rteGalerkinMatrixX n d N i x) (wx i)) + F :=
  toEuclideanLin_mul_inv_factor (rtePrincipalMatrix n d N x)
    (isUnit_rtePrincipalMatrix hn hd ha hx) (fun i ↦ rteGalerkinMatrixX n d N i x) wy wx F
/-- Affine inhomogeneous factorization of `rtePrincipalMatrixLit` on $\overline{\Omega}$. -/
theorem toEuclideanLin_principalLit_transport_add_eq {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n)
    (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ rteClosedPrism n A a b) (wy : EuclideanSpace ℝ (Fin N))
    (wx : Fin n → EuclideanSpace ℝ (Fin N)) (F : EuclideanSpace ℝ (Fin N)) :
    Matrix.toEuclideanLin (rtePrincipalMatrixLit n d N x)
        (wy + (∑ i : Fin n, Matrix.toEuclideanLin (rteNormalizedMatrixGLit n d N i x) (wx i)) +
          Matrix.toEuclideanLin (rtePrincipalMatrixLit n d N x)⁻¹ F) =
      Matrix.toEuclideanLin (rtePrincipalMatrixLit n d N x) wy +
        (∑ i : Fin n, Matrix.toEuclideanLin (rteGalerkinMatrixX n d N i x) (wx i)) + F :=
  toEuclideanLin_mul_inv_factor (rtePrincipalMatrixLit n d N x)
    (isUnit_rtePrincipalMatrixLit hn hd ha hx) (fun i ↦ rteGalerkinMatrixX n d N i x) wy wx F
/-- Pointwise Euclidean coercivity of the inhomogeneous principal transport residual on
`rteClosedPrism n A a b`. -/
theorem norm_sq_principal_transport_add_ge {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n) (hd : 0 < d)
    (ha : rteInvertibilityThreshold A d N ≤ a) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ rteClosedPrism n A a b) (wy : EuclideanSpace ℝ (Fin N))
    (wx : Fin n → EuclideanSpace ℝ (Fin N)) (F : EuclideanSpace ℝ (Fin N)) :
    (rtePrincipalInvBound A d N)⁻¹ ^ 2 *
        ‖wy + (∑ i : Fin n, Matrix.toEuclideanLin (rteNormalizedMatrixG n d N i x) (wx i)) +
          Matrix.toEuclideanLin (rtePrincipalMatrix n d N x)⁻¹ F‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin (rtePrincipalMatrix n d N x) wy +
        (∑ i : Fin n, Matrix.toEuclideanLin (rteGalerkinMatrixX n d N i x) (wx i)) + F‖ ^ 2 := by
  rw [← toEuclideanLin_principal_transport_add_eq hn hd ha hx wy wx F]
  exact norm_sq_toEuclideanLin_rtePrincipalMatrix_ge hn hd ha hx _
/-- Pointwise Euclidean coercivity of the inhomogeneous literal principal transport residual on
`rteClosedPrism n A a b`. -/
theorem norm_sq_principalLit_transport_add_ge {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n)
    (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ rteClosedPrism n A a b) (wy : EuclideanSpace ℝ (Fin N))
    (wx : Fin n → EuclideanSpace ℝ (Fin N)) (F : EuclideanSpace ℝ (Fin N)) :
    (rtePrincipalInvBound A d N)⁻¹ ^ 2 *
        ‖wy + (∑ i : Fin n, Matrix.toEuclideanLin (rteNormalizedMatrixGLit n d N i x) (wx i)) +
          Matrix.toEuclideanLin (rtePrincipalMatrixLit n d N x)⁻¹ F‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin (rtePrincipalMatrixLit n d N x) wy +
        (∑ i : Fin n, Matrix.toEuclideanLin (rteGalerkinMatrixX n d N i x) (wx i)) + F‖ ^ 2 := by
  rw [← toEuclideanLin_principalLit_transport_add_eq hn hd ha hx wy wx F]
  exact norm_sq_toEuclideanLin_rtePrincipalMatrixLit_ge hn hd ha hx _
/-- Pointwise Euclidean coercivity of the homogeneous principal transport operator on
`rteClosedPrism n A a b`. -/
theorem norm_sq_principal_transport_ge {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n) (hd : 0 < d)
    (ha : rteInvertibilityThreshold A d N ≤ a) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ rteClosedPrism n A a b) (wy : EuclideanSpace ℝ (Fin N))
    (wx : Fin n → EuclideanSpace ℝ (Fin N)) :
    (rtePrincipalInvBound A d N)⁻¹ ^ 2 *
        ‖wy + ∑ i : Fin n, Matrix.toEuclideanLin (rteNormalizedMatrixG n d N i x) (wx i)‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin (rtePrincipalMatrix n d N x) wy +
        ∑ i : Fin n, Matrix.toEuclideanLin (rteGalerkinMatrixX n d N i x) (wx i)‖ ^ 2 := by
  simpa using norm_sq_principal_transport_add_ge hn hd ha hx wy wx 0
/-- Pointwise Euclidean coercivity of the homogeneous literal principal transport operator on
`rteClosedPrism n A a b`. -/
theorem norm_sq_principalLit_transport_ge {n : ℕ} {A a b d : ℝ} {N : ℕ} (hn : 1 ≤ n) (hd : 0 < d)
    (ha : rteInvertibilityThreshold A d N ≤ a) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ rteClosedPrism n A a b) (wy : EuclideanSpace ℝ (Fin N))
    (wx : Fin n → EuclideanSpace ℝ (Fin N)) :
    (rtePrincipalInvBound A d N)⁻¹ ^ 2 *
        ‖wy + ∑ i : Fin n, Matrix.toEuclideanLin (rteNormalizedMatrixGLit n d N i x) (wx i)‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin (rtePrincipalMatrixLit n d N x) wy +
        ∑ i : Fin n, Matrix.toEuclideanLin (rteGalerkinMatrixX n d N i x) (wx i)‖ ^ 2 := by
  simpa using norm_sq_principalLit_transport_add_ge hn hd ha hx wy wx 0

end Papers.arxiv_2206_11675
end
