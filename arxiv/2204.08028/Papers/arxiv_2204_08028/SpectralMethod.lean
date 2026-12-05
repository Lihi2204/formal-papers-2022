module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rohollah Bakhshandeh-Chamazkoti and Mohsen Alipour, "Lie symmetries reduction and spectral methods
on the fractional two-dimensional heat equation", arXiv:2204.08028,
https://arxiv.org/abs/2204.08028. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, corrected where noted, and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.BernsteinOperational.OperationalMatrix
public import Papers.arxiv_2204_08028.HeatEquation

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Bernstein Operational-Matrix Spectral Method and Example 1 (`arXiv:2204.08028`, Section 5)

Formalizes the operational-matrix spectral discretization and illustrative numerical benchmark of
Bakhshandeh-Chamazkoti and Alipour (`arXiv:2204.08028`, Section 5, Eqs. `(27)–(35)` and
Example 1):

1. **Operational-matrix residual and Sylvester-like linear system**: defines the space-time
   coefficient residual
   $$\mathcal{R}_M(K, F) = K - (P_M^{(\alpha)})^{\mathsf{T}} K H_x^{(\beta)} -
   (P_M^{(\alpha)})^{\mathsf{T}} K H_y^{(\beta)} - F$$
   and proves that its three-dimensional Bernstein expansion vanishes identically on $[0, 1]^3$ if
   and only if $\mathcal{R}_M(K, F) = 0$ (Eq. `(35)`).
2. **Exactness on polynomial solutions at $(\alpha, \beta) = (1, 2)$**: for any separable
   polynomial $u(t, x, y) = p_t(t)\, p_x(x)\, p_y(y)$ with $\deg(p_t), \deg(p_x), \deg(p_y) \le M$
   ($M \ge 1$) satisfying $p_t(0) = 0$, the exact operational-matrix system recovers $u$ on
   $[0, \infty) \times \mathbb{R}^2$ with zero residual.
3. **Illustrative Example 1 (`RevisedNew.tex`, lines 533–544)**: formalizes
   $f(t, x, y) = 2 t x^3 y^3 - 6 t^2 x y^3 - 6 t^2 x^3 y$ and $u(t, x, y) = t^2 x^3 y^3$, proving
   that $u$ is an exact global Riemann–Liouville and Caputo solution for $(\alpha, \beta) = (1, 2)$
   satisfying all five homogeneous initial/boundary conditions, is recovered with identically zero
   error by the Bernstein operational-matrix scheme for every $M \ge 3$, and admits an exact
   closed-form Gamma-function fractional residual for all $0 < \alpha \le 1$, $1 < \beta \le 2$ on
   $(0, \infty)^3$ converging to zero as $(\alpha, \beta) \to (1^-, 2^-)$.

## Main declarations

- `Papers.arxiv_2204_08028.bernsteinSpectralResidual`,
  `Papers.arxiv_2204_08028.bernsteinSpectralResidual_def`,
  `Papers.arxiv_2204_08028.bernsteinExpansion3D_bernsteinSpectralResidual`,
  `Papers.arxiv_2204_08028.bernsteinExpansion3D_bernsteinSpectralResidual_eq_zero_iff`
- `Papers.arxiv_2204_08028.bernsteinSpectral_separable_exact_one_two`
- `Papers.arxiv_2204_08028.example1Source`, `Papers.arxiv_2204_08028.example1Exact`,
  `Papers.arxiv_2204_08028.example1Exact_isFracHeatSolution`,
  `Papers.arxiv_2204_08028.example1Exact_isCaputoHeatSolution`,
  `Papers.arxiv_2204_08028.example1Exact_bernsteinSpectral_exact`,
  `Papers.arxiv_2204_08028.example1Exact_fractional_residual`,
  `Papers.arxiv_2204_08028.example1Exact_caputo_fractional_residual`,
  `Papers.arxiv_2204_08028.tendsto_example1Exact_fractional_residual`

## Source correspondence

- Section 5, Eqs. (29)–(35) (`RevisedNew.tex`, lines 495–532): `bernsteinSpectralResidual`,
  `bernsteinExpansion3D_bernsteinSpectralResidual`,
  `bernsteinExpansion3D_bernsteinSpectralResidual_eq_zero_iff`, and
  `bernsteinSpectral_separable_exact_one_two`.
- Section 5, Example 1 (`RevisedNew.tex`, lines 533–544): `example1Source`, `example1Exact`,
  `example1Exact_isFracHeatSolution`, `example1Exact_isCaputoHeatSolution`,
  `example1Exact_bernsteinSpectral_exact`, `example1Exact_fractional_residual`,
  `example1Exact_caputo_fractional_residual`, and
  `tendsto_example1Exact_fractional_residual`.

## Formalization Notes

- Section 5 (`RevisedNew.tex`, line 483) writes $u(x, 0, y) = 0$ for the homogeneous $x = 0$
  boundary condition $u(t, 0, y) = 0$, and line 532 refers to recovering the approximate solution
  from Eq. `(2)` (, the source expansion) instead of Eq. `(31)`
  ($u \approx \psi^{\mathsf{T}} (P^{(\alpha)})^{\mathsf{T}} K \hat{\psi}$). Both are corrected.
-/

@[expose] public section

open Filter MeasureTheory PaperLib.NumericalAnalysis Polynomial Set
open scoped Matrix Topology

namespace Papers.arxiv_2204_08028

/-! ### Bernstein Operational-Matrix Discretization of the Fractional Heat PDE -/

/-- Space-time operational-matrix residual
$K - (P_M^{(\alpha)})^{\mathsf{T}} K H_x^{(\beta)} -
(P_M^{(\alpha)})^{\mathsf{T}} K H_y^{(\beta)} - F$
for the $(2 + 1)$-dimensional Caputo fractional heat equation (`RevisedNew.tex`, Eq. `(3)`). -/
noncomputable def bernsteinSpectralResidual (M : ℕ) (α β : ℝ)
    (K F : Matrix (Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℝ :=
  K - (bernsteinFracIntOp M α)ᵀ * K * bernsteinCaputo2DX M β -
    (bernsteinFracIntOp M α)ᵀ * K * bernsteinCaputo2DY M β - F

/-- Definitional unfolding of `bernsteinSpectralResidual`. -/
lemma bernsteinSpectralResidual_def (M : ℕ) (α β : ℝ)
    (K F : Matrix (Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℝ) :
    bernsteinSpectralResidual M α β K F =
      K - (bernsteinFracIntOp M α)ᵀ * K * bernsteinCaputo2DX M β -
        (bernsteinFracIntOp M α)ᵀ * K * bernsteinCaputo2DY M β - F := rfl

/-- Pointwise expansion identity (`RevisedNew.tex`, lines 522–526): the three-dimensional
Bernstein expansion of `bernsteinSpectralResidual M α β K F` at $(t, x, y)$ equals the linear
combination of the four operational-matrix approximations. -/
theorem bernsteinExpansion3D_bernsteinSpectralResidual (M : ℕ) (α β : ℝ)
    (K F : Matrix (Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℝ) (p : ℝ × ℝ × ℝ) :
    bernsteinExpansion3D M (bernsteinSpectralResidual M α β K F) p.1 p.2.1 p.2.2 =
      bernsteinExpansion3D M K p.1 p.2.1 p.2.2 -
        bernsteinExpansion3D M ((bernsteinFracIntOp M α)ᵀ * K * bernsteinCaputo2DX M β)
          p.1 p.2.1 p.2.2 -
        bernsteinExpansion3D M ((bernsteinFracIntOp M α)ᵀ * K * bernsteinCaputo2DY M β)
          p.1 p.2.1 p.2.2 -
        bernsteinExpansion3D M F p.1 p.2.1 p.2.2 := by
  simp only [bernsteinSpectralResidual_def, bernsteinExpansion3D_sub]

/-- **Equivalence with the matrix equation (`RevisedNew.tex`, Eq. `(3)`, lines 526–530)**: the
three-dimensional space-time Bernstein residual vanishes identically on the unit cube $[0, 1]^3$
if and only if $K - (P_M^{(\alpha)})^{\mathsf{T}} K H_x^{(\beta)} -
(P_M^{(\alpha)})^{\mathsf{T}} K H_y^{(\beta)} - F = 0$. -/
theorem bernsteinExpansion3D_bernsteinSpectralResidual_eq_zero_iff (M : ℕ) (α β : ℝ)
    (K F : Matrix (Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℝ) :
    (∀ p ∈ unitCube,
      bernsteinExpansion3D M (bernsteinSpectralResidual M α β K F) p.1 p.2.1 p.2.2 = 0) ↔
    bernsteinSpectralResidual M α β K F = 0 := by
  rw [← bernsteinExpansion3D_eq_zero_iff M]
  refine ⟨fun h t ht x hx y hy ↦ h (t, x, y) (mem_unitCube_iff.mpr ⟨ht, hx, hy⟩),
    fun h p hp ↦ ?_⟩
  obtain ⟨ht, hx, hy⟩ := mem_unitCube_iff.mp hp
  exact h p.1 ht p.2.1 hx p.2.2 hy

private lemma integral_Ioo_zero_eq_intervalIntegral {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Ioo (0 : ℝ) t, f s) = ∫ s in (0 : ℝ)..t, f s := by
  rw [intervalIntegral.integral_of_le ht, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma riemannLiouvilleIntegral_one_poly_deriv {p : ℝ[X]} {t : ℝ} (ht : 0 ≤ t) :
    MeasureTheory.riemannLiouvilleIntegral 1 0 (Polynomial.derivative p).eval t =
      p.eval t - p.eval 0 := by
  rw [MeasureTheory.riemannLiouvilleIntegral_def]
  simp only [sub_self, Real.rpow_zero, Real.Gamma_one, div_one, one_smul]
  rw [integral_Ioo_zero_eq_intervalIntegral ht]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u ↦ p.eval u) ((Polynomial.derivative p).eval s) s :=
    fun s _ ↦ Polynomial.hasDerivAt p s
  have hint :
      IntervalIntegrable (fun u ↦ (Polynomial.derivative p).eval u) MeasureTheory.volume 0 t :=
    (Polynomial.derivative p).continuous.intervalIntegrable 0 t
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma natDegree_poly_derivative_lt {p : ℝ[X]} {M : ℕ} (hM : 1 ≤ M)
    (hdeg : p.natDegree ≤ M) : (Polynomial.derivative p).natDegree < M := by
  by_cases hd : p.natDegree = 0
  · rw [Polynomial.natDegree_eq_zero] at hd
    rcases hd with ⟨c, rfl⟩
    simp; omega
  · exact lt_of_lt_of_le (Polynomial.natDegree_derivative_lt hd) hdeg

/-- **Exactness of the Bernstein operational-matrix scheme at $(\alpha, \beta) = (1, 2)$ on
homogeneous-boundary polynomial solutions**: for $M \ge 1$ and separable polynomials
$p_t, p_x, p_y \in \mathbb{R}[X]$ of degree at most $M$ satisfying $p_t(0) = 0$, setting
$K = C_M(p_t', p_x, p_y)$ and
$F = C_M(p_t', p_x, p_y) - C_M(p_t, p_x'', p_y) - C_M(p_t, p_x, p_y'')$ yields exact
recovery of $u(t, x, y) = p_t(t)\, p_x(x)\, p_y(y)$ on $[0, \infty) \times \mathbb{R}^2$ and
exact satisfaction of the matrix equation $\mathcal{R}_M(K, F) = 0$. -/
theorem bernsteinSpectral_separable_exact_one_two {M : ℕ} (hM : 1 ≤ M)
    {pt px py : ℝ[X]} (hpt : pt.natDegree ≤ M) (hpx : px.natDegree ≤ M)
    (hpy : py.natDegree ≤ M) (hpt0 : pt.eval 0 = 0) :
    let K := bernsteinSeparableMatrix M (Polynomial.derivative pt) px py
    let F := bernsteinSeparableMatrix M (Polynomial.derivative pt) px py -
      bernsteinSeparableMatrix M pt (Polynomial.derivative (Polynomial.derivative px)) py -
      bernsteinSeparableMatrix M pt px (Polynomial.derivative (Polynomial.derivative py))
    (∀ t : ℝ, 0 ≤ t → ∀ x y : ℝ,
      bernsteinExpansion3D M ((bernsteinFracIntOp M 1)ᵀ * K) t x y =
        pt.eval t * px.eval x * py.eval y) ∧
    bernsteinSpectralResidual M 1 2 K F = 0 := by
  intro K F
  have hpt'_lt : (Polynomial.derivative pt).natDegree < M :=
    natDegree_poly_derivative_lt hM hpt
  have hrec : ∀ t : ℝ, 0 ≤ t → ∀ x y : ℝ,
      bernsteinExpansion3D M ((bernsteinFracIntOp M 1)ᵀ * K) t x y =
        pt.eval t * px.eval x * py.eval y := by
    intro t ht x y
    rw [bernsteinExpansion3D_mul_fracIntOp_one hpt'_lt hpx hpy ht x y,
      riemannLiouvilleIntegral_one_poly_deriv ht, hpt0, sub_zero]
  refine ⟨hrec, ?_⟩
  rw [← bernsteinExpansion3D_bernsteinSpectralResidual_eq_zero_iff]
  intro p hp
  have ht0 : 0 ≤ p.1 := (mem_unitCube_iff.mp hp).1.1
  rw [bernsteinExpansion3D_bernsteinSpectralResidual]
  have hK : bernsteinExpansion3D M K p.1 p.2.1 p.2.2 =
      (Polynomial.derivative pt).eval p.1 * px.eval p.2.1 * py.eval p.2.2 :=
    bernsteinExpansion3D_separable M hpt'_lt.le hpx hpy p.1 p.2.1 p.2.2
  have hF : bernsteinExpansion3D M F p.1 p.2.1 p.2.2 =
      (Polynomial.derivative pt).eval p.1 * px.eval p.2.1 * py.eval p.2.2 -
      pt.eval p.1 * (Polynomial.derivative (Polynomial.derivative px)).eval p.2.1 *
        py.eval p.2.2 -
      pt.eval p.1 * px.eval p.2.1 *
        (Polynomial.derivative (Polynomial.derivative py)).eval p.2.2 := by
    simp only [F, bernsteinExpansion3D_sub]
    rw [bernsteinExpansion3D_separable M hpt'_lt.le hpx hpy,
      bernsteinExpansion3D_separable M hpt
        (((Polynomial.natDegree_derivative_le (Polynomial.derivative px)).trans
          (Nat.sub_le _ 1)).trans
            (((Polynomial.natDegree_derivative_le px).trans (Nat.sub_le _ 1)).trans hpx))
        hpy,
      bernsteinExpansion3D_separable M hpt hpx
        (((Polynomial.natDegree_derivative_le (Polynomial.derivative py)).trans
          (Nat.sub_le _ 1)).trans
            (((Polynomial.natDegree_derivative_le py).trans (Nat.sub_le _ 1)).trans hpy))]
  have hHx :
      bernsteinExpansion3D M ((bernsteinFracIntOp M 1)ᵀ * K * bernsteinCaputo2DX M 2)
        p.1 p.2.1 p.2.2 =
      pt.eval p.1 * (Polynomial.derivative (Polynomial.derivative px)).eval p.2.1 *
        py.eval p.2.2 := by
    have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [← h2, bernsteinExpansion3D_mul_caputo2DX_nat]
    have hfn : (fun s ↦ bernsteinExpansion3D M ((bernsteinFracIntOp M 1)ᵀ * K) p.1 s p.2.2) =
        fun s ↦ pt.eval p.1 * px.eval s * py.eval p.2.2 :=
      funext fun s ↦ hrec p.1 ht0 s p.2.2
    rw [hfn, iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_zero]
    have hd1 : deriv (fun s ↦ pt.eval p.1 * px.eval s * py.eval p.2.2) =
        fun s ↦ pt.eval p.1 * (Polynomial.derivative px).eval s * py.eval p.2.2 := by
      ext s
      have h1 : HasDerivAt (fun u ↦ pt.eval p.1 * px.eval u * py.eval p.2.2)
          (pt.eval p.1 * (Polynomial.derivative px).eval s * py.eval p.2.2) s := by
        simpa [mul_assoc] using
          (((Polynomial.hasDerivAt px s).const_mul (pt.eval p.1)).mul_const (py.eval p.2.2))
      exact h1.deriv
    rw [hd1]
    have hd2 : HasDerivAt
        (fun s ↦ pt.eval p.1 * (Polynomial.derivative px).eval s * py.eval p.2.2)
        (pt.eval p.1 * (Polynomial.derivative (Polynomial.derivative px)).eval p.2.1 *
          py.eval p.2.2) p.2.1 := by
      simpa [mul_assoc] using
        (((Polynomial.hasDerivAt (Polynomial.derivative px) p.2.1).const_mul
          (pt.eval p.1)).mul_const (py.eval p.2.2))
    exact hd2.deriv
  have hHy :
      bernsteinExpansion3D M ((bernsteinFracIntOp M 1)ᵀ * K * bernsteinCaputo2DY M 2)
        p.1 p.2.1 p.2.2 =
      pt.eval p.1 * px.eval p.2.1 *
        (Polynomial.derivative (Polynomial.derivative py)).eval p.2.2 := by
    have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [← h2, bernsteinExpansion3D_mul_caputo2DY_nat]
    have hfn : (fun s ↦ bernsteinExpansion3D M ((bernsteinFracIntOp M 1)ᵀ * K) p.1 p.2.1 s) =
        fun s ↦ pt.eval p.1 * px.eval p.2.1 * py.eval s :=
      funext fun s ↦ hrec p.1 ht0 p.2.1 s
    rw [hfn, iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_zero]
    have hd1 : deriv (fun s ↦ pt.eval p.1 * px.eval p.2.1 * py.eval s) =
        fun s ↦ pt.eval p.1 * px.eval p.2.1 * (Polynomial.derivative py).eval s := by
      ext s
      exact ((Polynomial.hasDerivAt py s).const_mul (pt.eval p.1 * px.eval p.2.1)).deriv
    rw [hd1]
    exact ((Polynomial.hasDerivAt (Polynomial.derivative py) p.2.2).const_mul
      (pt.eval p.1 * px.eval p.2.1)).deriv
  rw [hK, hHx, hHy, hF]; ring

/-! ### Illustrative Example 1 (`RevisedNew.tex`, Section 5, lines 533–544) -/

/-- Source term $f(t, x, y) = 2 t x^3 y^3 - 6 t^2 x y^3 - 6 t^2 x^3 y$ of Example 1
(`RevisedNew.tex`, line 536). -/
def example1Source (p : ℝ × ℝ × ℝ) : ℝ :=
  2 * p.1 * p.2.1 ^ 3 * p.2.2 ^ 3 - 6 * p.1 ^ 2 * p.2.1 * p.2.2 ^ 3 -
    6 * p.1 ^ 2 * p.2.1 ^ 3 * p.2.2

/-- Definitional unfolding of `example1Source`. -/
lemma example1Source_def (p : ℝ × ℝ × ℝ) :
    example1Source p =
      2 * p.1 * p.2.1 ^ 3 * p.2.2 ^ 3 - 6 * p.1 ^ 2 * p.2.1 * p.2.2 ^ 3 -
        6 * p.1 ^ 2 * p.2.1 ^ 3 * p.2.2 := rfl

/-- Exact solution $u(t, x, y) = t^2 x^3 y^3$ of Example 1 at $(\alpha, \beta) = (1, 2)$
(`RevisedNew.tex`, line 539). -/
def example1Exact (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 ^ 2 * p.2.1 ^ 3 * p.2.2 ^ 3

/-- Definitional unfolding of `example1Exact`. -/
lemma example1Exact_def (p : ℝ × ℝ × ℝ) :
    example1Exact p = p.1 ^ 2 * p.2.1 ^ 3 * p.2.2 ^ 3 := rfl

/-- `example1Exact` satisfies all five homogeneous initial and boundary conditions of Section 5
(`RevisedNew.tex`, lines 483–484): $u(0, x, y) = u(t, 0, y) = u(t, x, 0) = 0$ and
$\partial_x u(t, 0, y) = \partial_y u(t, x, 0) = 0$. -/
theorem example1Exact_boundary_conditions (t x y : ℝ) :
    example1Exact (0, x, y) = 0 ∧
    example1Exact (t, 0, y) = 0 ∧
    example1Exact (t, x, 0) = 0 ∧
    deriv (fun s ↦ example1Exact (t, s, y)) 0 = 0 ∧
    deriv (fun s ↦ example1Exact (t, x, s)) 0 = 0 := by
  refine ⟨by simp [example1Exact_def], by simp [example1Exact_def], by simp [example1Exact_def],
    ?_, ?_⟩
  · have hd : HasDerivAt (fun s ↦ example1Exact (t, s, y))
        (t ^ 2 * (3 * (0 : ℝ) ^ 2) * y ^ 3) 0 := by
      simpa [example1Exact_def] using
        (((hasDerivAt_pow 3 (0 : ℝ)).const_mul (t ^ 2)).mul_const (y ^ 3))
    simpa using hd.deriv
  · have hd : HasDerivAt (fun s ↦ example1Exact (t, x, s))
        (t ^ 2 * x ^ 3 * (3 * (0 : ℝ) ^ 2)) 0 := by
      simpa [example1Exact_def] using
        ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (t ^ 2 * x ^ 3))
    simpa using hd.deriv

private lemma rlPartialT_example1Exact_one (p : ℝ × ℝ × ℝ) :
    rlPartialT 1 example1Exact p = 2 * p.1 * p.2.1 ^ 3 * p.2.2 ^ 3 := by
  rw [rlPartialT_def, rlDeriv0_one]
  have hd : HasDerivAt (fun s ↦ example1Exact (s, p.2.1, p.2.2))
      (2 * p.1 * p.2.1 ^ 3 * p.2.2 ^ 3) p.1 := by
    have h0 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * p.1) p.1 := by
      simpa using hasDerivAt_pow 2 p.1
    simpa [example1Exact_def, mul_assoc] using (h0.mul_const (p.2.1 ^ 3 * p.2.2 ^ 3))
  exact hd.deriv

private lemma rlPartialX_example1Exact_two (p : ℝ × ℝ × ℝ) :
    rlPartialX 2 example1Exact p = 6 * p.1 ^ 2 * p.2.1 * p.2.2 ^ 3 := by
  rw [rlPartialX_def, rlDeriv0_two, iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_zero]
  have hd1 : deriv (fun s ↦ example1Exact (p.1, s, p.2.2)) =
      fun s ↦ p.1 ^ 2 * (3 * s ^ 2) * p.2.2 ^ 3 := by
    ext s
    have h0 : HasDerivAt (fun u ↦ example1Exact (p.1, u, p.2.2))
        (p.1 ^ 2 * (3 * s ^ 2) * p.2.2 ^ 3) s := by
      simpa [example1Exact_def] using
        (((hasDerivAt_pow 3 s).const_mul (p.1 ^ 2)).mul_const (p.2.2 ^ 3))
    exact h0.deriv
  rw [hd1]
  have hd2 : HasDerivAt (fun s ↦ p.1 ^ 2 * (3 * s ^ 2) * p.2.2 ^ 3)
      (p.1 ^ 2 * (3 * (2 * p.2.1)) * p.2.2 ^ 3) p.2.1 := by
    have h0 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * p.2.1) p.2.1 := by
      simpa using hasDerivAt_pow 2 p.2.1
    simpa [mul_assoc] using (((h0.const_mul 3).const_mul (p.1 ^ 2)).mul_const (p.2.2 ^ 3))
  rw [hd2.deriv]; ring

private lemma rlPartialY_example1Exact_two (p : ℝ × ℝ × ℝ) :
    rlPartialY 2 example1Exact p = 6 * p.1 ^ 2 * p.2.1 ^ 3 * p.2.2 := by
  rw [rlPartialY_def, rlDeriv0_two, iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_zero]
  have hd1 : deriv (fun s ↦ example1Exact (p.1, p.2.1, s)) =
      fun s ↦ p.1 ^ 2 * p.2.1 ^ 3 * (3 * s ^ 2) := by
    ext s
    have h0 : HasDerivAt (fun u ↦ example1Exact (p.1, p.2.1, u))
        (p.1 ^ 2 * p.2.1 ^ 3 * (3 * s ^ 2)) s := by
      simpa [example1Exact_def] using
        ((hasDerivAt_pow 3 s).const_mul (p.1 ^ 2 * p.2.1 ^ 3))
    exact h0.deriv
  rw [hd1]
  have hd2 : HasDerivAt (fun s ↦ p.1 ^ 2 * p.2.1 ^ 3 * (3 * s ^ 2))
      (p.1 ^ 2 * p.2.1 ^ 3 * (3 * (2 * p.2.2))) p.2.2 := by
    have h0 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * p.2.2) p.2.2 := by
      simpa using hasDerivAt_pow 2 p.2.2
    exact (h0.const_mul 3).const_mul (p.1 ^ 2 * p.2.1 ^ 3)
  rw [hd2.deriv]; ring

/-- **Exact solution verification for Example 1 (`RevisedNew.tex`, line 539)**: for
$\alpha = 1$ and $\beta = 2$, $u(t, x, y) = t^2 x^3 y^3$ solves the Riemann–Liouville fractional
heat equation `IsFracHeatSolution 1 2 example1Source example1Exact Set.univ` everywhere on
$\mathbb{R}^3$. -/
theorem example1Exact_isFracHeatSolution :
    IsFracHeatSolution 1 2 example1Source example1Exact Set.univ := by
  intro p _
  rw [rlPartialT_example1Exact_one, rlPartialX_example1Exact_two, rlPartialY_example1Exact_two,
    example1Source_def]
  ring

/-- `example1Exact` also solves the Caputo fractional heat equation
`IsCaputoHeatSolution 1 2 example1Source example1Exact Set.univ` for $(\alpha, \beta) = (1, 2)$. -/
theorem example1Exact_isCaputoHeatSolution :
    IsCaputoHeatSolution 1 2 example1Source example1Exact Set.univ := by
  intro p _
  have h1 : caputoPartialT 1 example1Exact p = rlPartialT 1 example1Exact p := by
    rw [caputoPartialT_def, rlPartialT_def, caputoDeriv0_one, rlDeriv0_one]
  have h2 : caputoPartialX 2 example1Exact p = rlPartialX 2 example1Exact p := by
    rw [caputoPartialX_def, rlPartialX_def, caputoDeriv0_two, rlDeriv0_two]
  have h3 : caputoPartialY 2 example1Exact p = rlPartialY 2 example1Exact p := by
    rw [caputoPartialY_def, rlPartialY_def, caputoDeriv0_two, rlDeriv0_two]
  rw [h1, h2, h3]
  exact example1Exact_isFracHeatSolution p (Set.mem_univ p)

/-- **Zero-error Bernstein operational-matrix recovery for Example 1**: for every basis order
$M \ge 3$ and $(\alpha, \beta) = (1, 2)$, the exact operational-matrix system recovers
$u(t, x, y) = t^2 x^3 y^3$ identically on the closed unit cube $[0, 1]^3$ with zero matrix
residual. -/
theorem example1Exact_bernsteinSpectral_exact {M : ℕ} (hM : 3 ≤ M) :
    let pt : ℝ[X] := Polynomial.X ^ 2
    let px : ℝ[X] := Polynomial.X ^ 3
    let py : ℝ[X] := Polynomial.X ^ 3
    let K := bernsteinSeparableMatrix M (Polynomial.derivative pt) px py
    let F := bernsteinSeparableMatrix M (Polynomial.derivative pt) px py -
      bernsteinSeparableMatrix M pt (Polynomial.derivative (Polynomial.derivative px)) py -
      bernsteinSeparableMatrix M pt px (Polynomial.derivative (Polynomial.derivative py))
    (∀ p ∈ unitCube,
      bernsteinExpansion3D M ((bernsteinFracIntOp M 1)ᵀ * K) p.1 p.2.1 p.2.2 =
        example1Exact p) ∧
    bernsteinSpectralResidual M 1 2 K F = 0 := by
  intro pt px py K F
  have hpt : pt.natDegree ≤ M := by simp [pt]; omega
  have hpx : px.natDegree ≤ M := by simp [px]; omega
  have hpy : py.natDegree ≤ M := by simp [py]; omega
  have hpt0 : pt.eval 0 = 0 := by simp [pt]
  obtain ⟨hrec, hres⟩ := bernsteinSpectral_separable_exact_one_two (by omega) hpt hpx hpy hpt0
  refine ⟨fun p hp ↦ ?_, hres⟩
  rw [hrec p.1 (mem_unitCube_iff.mp hp).1.1 p.2.1 p.2.2]
  simp [pt, px, py, example1Exact_def]

/-- **Exact closed-form Riemann–Liouville fractional residual of $u(t, x, y) = t^2 x^3 y^3$** for
general $0 < \alpha \le 1$, $1 < \beta \le 2$, and $(t, x, y) \in (0, \infty)^3$ (`RevisedNew.tex`,
Example 1, lines 536–541): the Riemann–Liouville PDE residual equals
$$\left(\frac{2 t^{2 - \alpha}}{\Gamma(3 - \alpha)} - 2 t\right) x^3 y^3 -
\left(\frac{6 x^{3 - \beta}}{\Gamma(4 - \beta)} - 6 x\right) t^2 y^3 -
\left(\frac{6 y^{3 - \beta}}{\Gamma(4 - \beta)} - 6 y\right) t^2 x^3.$$ -/
theorem example1Exact_fractional_residual {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ1 : 1 < β) (hβ2 : β ≤ 2) {p : ℝ × ℝ × ℝ} (hp : p ∈ posOctant) :
    rlPartialT α example1Exact p -
      (rlPartialX β example1Exact p + rlPartialY β example1Exact p + example1Source p) =
    (2 / Real.Gamma (3 - α) * p.1 ^ (2 - α) - 2 * p.1) * p.2.1 ^ 3 * p.2.2 ^ 3 -
      (6 / Real.Gamma (4 - β) * p.2.1 ^ (3 - β) - 6 * p.2.1) * p.1 ^ 2 * p.2.2 ^ 3 -
      (6 / Real.Gamma (4 - β) * p.2.2 ^ (3 - β) - 6 * p.2.2) * p.1 ^ 2 * p.2.1 ^ 3 := by
  obtain ⟨ht, hx, hy⟩ := hp
  have hcα : ⌈α⌉₊ = 1 := ceil_eq_of_mem_Ioc (by norm_num; exact hα0) (by norm_num; exact hα1)
  have hcβ : ⌈β⌉₊ = 2 := ceil_eq_of_mem_Ioc (by norm_num; exact hβ1) (by norm_num; exact hβ2)
  have heq : example1Exact =
      fun q : ℝ × ℝ × ℝ ↦ (fun s ↦ s ^ 2) q.1 * (fun s ↦ s ^ 3) q.2.1 * (fun s ↦ s ^ 3) q.2.2 :=
    funext fun _ ↦ rfl
  have hT : rlPartialT α example1Exact p =
      2 / Real.Gamma (3 - α) * p.1 ^ (2 - α) * p.2.1 ^ 3 * p.2.2 ^ 3 := by
    rw [heq, rlPartialT_mul α (fun s ↦ s ^ 2) (fun s ↦ s ^ 3) (fun s ↦ s ^ 3) p,
      ← caputoDeriv0_eq_rlDeriv0_of_iteratedDeriv_zero (g := fun s : ℝ ↦ s ^ 2) hα0 ht
        ((contDiff_id.pow 2).of_le le_top) (fun k hk ↦ by
          rw [hcα] at hk; obtain rfl : k = 0 := (by omega); simp),
      caputoDeriv0_pow hα0 ht 2, hcα]
    norm_num [show (2 : ℝ) + 1 - α = 3 - α by ring]
  have hX : rlPartialX β example1Exact p =
      p.1 ^ 2 * (6 / Real.Gamma (4 - β) * p.2.1 ^ (3 - β)) * p.2.2 ^ 3 := by
    rw [heq, rlPartialX_mul β (fun s ↦ s ^ 2) (fun s ↦ s ^ 3) (fun s ↦ s ^ 3) p,
      ← caputoDeriv0_eq_rlDeriv0_of_iteratedDeriv_zero (g := fun s : ℝ ↦ s ^ 3) (by linarith) hx
        ((contDiff_id.pow 3).of_le le_top) (fun k hk ↦ by
          rw [hcβ] at hk
          rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp),
      caputoDeriv0_pow (by linarith) hx 3, hcβ]
    norm_num [show (3 : ℝ) + 1 - β = 4 - β by ring]
  have hY : rlPartialY β example1Exact p =
      p.1 ^ 2 * p.2.1 ^ 3 * (6 / Real.Gamma (4 - β) * p.2.2 ^ (3 - β)) := by
    rw [heq, rlPartialY_mul β (fun s ↦ s ^ 2) (fun s ↦ s ^ 3) (fun s ↦ s ^ 3) p,
      ← caputoDeriv0_eq_rlDeriv0_of_iteratedDeriv_zero (g := fun s : ℝ ↦ s ^ 3) (by linarith) hy
        ((contDiff_id.pow 3).of_le le_top) (fun k hk ↦ by
          rw [hcβ] at hk
          rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp),
      caputoDeriv0_pow (by linarith) hy 3, hcβ]
    norm_num [show (3 : ℝ) + 1 - β = 4 - β by ring]
  rw [hT, hX, hY, example1Source_def]
  ring

/-- **Exact closed-form Caputo fractional residual of $u(t, x, y) = t^2 x^3 y^3$** for general
$0 < \alpha \le 1$, $1 < \beta \le 2$, and $(t, x, y) \in (0, \infty)^3$: the Caputo PDE residual
equals
$$\left(\frac{2 t^{2 - \alpha}}{\Gamma(3 - \alpha)} - 2 t\right) x^3 y^3 -
\left(\frac{6 x^{3 - \beta}}{\Gamma(4 - \beta)} - 6 x\right) t^2 y^3 -
\left(\frac{6 y^{3 - \beta}}{\Gamma(4 - \beta)} - 6 y\right) t^2 x^3.$$ -/
theorem example1Exact_caputo_fractional_residual {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ1 : 1 < β) (hβ2 : β ≤ 2) {p : ℝ × ℝ × ℝ} (hp : p ∈ posOctant) :
    caputoPartialT α example1Exact p -
      (caputoPartialX β example1Exact p + caputoPartialY β example1Exact p + example1Source p) =
    (2 / Real.Gamma (3 - α) * p.1 ^ (2 - α) - 2 * p.1) * p.2.1 ^ 3 * p.2.2 ^ 3 -
      (6 / Real.Gamma (4 - β) * p.2.1 ^ (3 - β) - 6 * p.2.1) * p.1 ^ 2 * p.2.2 ^ 3 -
      (6 / Real.Gamma (4 - β) * p.2.2 ^ (3 - β) - 6 * p.2.2) * p.1 ^ 2 * p.2.1 ^ 3 := by
  obtain ⟨ht, hx, hy⟩ := hp
  have hcα : ⌈α⌉₊ = 1 := ceil_eq_of_mem_Ioc (by norm_num; exact hα0) (by norm_num; exact hα1)
  have hcβ : ⌈β⌉₊ = 2 := ceil_eq_of_mem_Ioc (by norm_num; exact hβ1) (by norm_num; exact hβ2)
  have heq : example1Exact =
      fun q : ℝ × ℝ × ℝ ↦ (fun s ↦ s ^ 2) q.1 * (fun s ↦ s ^ 3) q.2.1 * (fun s ↦ s ^ 3) q.2.2 :=
    funext fun _ ↦ rfl
  have hT : caputoPartialT α example1Exact p =
      2 / Real.Gamma (3 - α) * p.1 ^ (2 - α) * p.2.1 ^ 3 * p.2.2 ^ 3 := by
    rw [heq, caputoPartialT_mul α (fun s ↦ s ^ 2) (fun s ↦ s ^ 3) (fun s ↦ s ^ 3) p,
      caputoDeriv0_pow hα0 ht 2, hcα]
    norm_num [show (2 : ℝ) + 1 - α = 3 - α by ring]
  have hX : caputoPartialX β example1Exact p =
      p.1 ^ 2 * (6 / Real.Gamma (4 - β) * p.2.1 ^ (3 - β)) * p.2.2 ^ 3 := by
    rw [heq, caputoPartialX_mul β (fun s ↦ s ^ 2) (fun s ↦ s ^ 3) (fun s ↦ s ^ 3) p,
      caputoDeriv0_pow (by linarith) hx 3, hcβ]
    norm_num [show (3 : ℝ) + 1 - β = 4 - β by ring]
  have hY : caputoPartialY β example1Exact p =
      p.1 ^ 2 * p.2.1 ^ 3 * (6 / Real.Gamma (4 - β) * p.2.2 ^ (3 - β)) := by
    rw [heq, caputoPartialY_mul β (fun s ↦ s ^ 2) (fun s ↦ s ^ 3) (fun s ↦ s ^ 3) p,
      caputoDeriv0_pow (by linarith) hy 3, hcβ]
    norm_num [show (3 : ℝ) + 1 - β = 4 - β by ring]
  rw [hT, hX, hY, example1Source_def]
  ring

private lemma gamma_two_eq_one : Real.Gamma (2 : ℝ) = 1 := by
  simp

/-- **Convergence to the exact solution as $(\alpha, \beta) \to (1, 2)$ (`RevisedNew.tex`,
line 541)**: for every point $p = (t, x, y) \in (0, \infty)^3$, the closed-form fractional residual
of $u(t, x, y) = t^2 x^3 y^3$ vanishes in the limit $(\alpha, \beta) \to (1, 2)$. -/
theorem tendsto_example1Exact_fractional_residual {p : ℝ × ℝ × ℝ} (hp : p ∈ posOctant) :
    Tendsto (fun q : ℝ × ℝ ↦
      (2 / Real.Gamma (3 - q.1) * p.1 ^ (2 - q.1) - 2 * p.1) * p.2.1 ^ 3 * p.2.2 ^ 3 -
        (6 / Real.Gamma (4 - q.2) * p.2.1 ^ (3 - q.2) - 6 * p.2.1) * p.1 ^ 2 * p.2.2 ^ 3 -
        (6 / Real.Gamma (4 - q.2) * p.2.2 ^ (3 - q.2) - 6 * p.2.2) * p.1 ^ 2 * p.2.1 ^ 3)
      (𝓝 ((1 : ℝ), (2 : ℝ))) (𝓝 0) := by
  obtain ⟨ht, hx, hy⟩ := hp
  have hg1 : ContinuousAt (fun q : ℝ × ℝ ↦ Real.Gamma (3 - q.1)) ((1 : ℝ), (2 : ℝ)) :=
    ((Real.differentiableAt_Gamma fun m hm ↦ by
      simp only [Pi.sub_apply, id_eq] at hm
      linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp
      (continuousAt_const.sub continuousAt_id)).comp (x := ((1 : ℝ), (2 : ℝ))) continuousAt_fst
  have hg2 : ContinuousAt (fun q : ℝ × ℝ ↦ Real.Gamma (4 - q.2)) ((1 : ℝ), (2 : ℝ)) :=
    ((Real.differentiableAt_Gamma fun m hm ↦ by
      simp only [Pi.sub_apply, id_eq] at hm
      linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp
      (continuousAt_const.sub continuousAt_id)).comp (x := ((1 : ℝ), (2 : ℝ))) continuousAt_snd
  have hfst : ContinuousAt (Prod.fst : ℝ × ℝ → ℝ) ((1 : ℝ), (2 : ℝ)) := continuousAt_fst
  have hsnd : ContinuousAt (Prod.snd : ℝ × ℝ → ℝ) ((1 : ℝ), (2 : ℝ)) := continuousAt_snd
  have h1 : Tendsto (fun q : ℝ × ℝ ↦
      (2 / Real.Gamma (3 - q.1) * p.1 ^ (2 - q.1) - 2 * p.1) * p.2.1 ^ 3 * p.2.2 ^ 3)
      (𝓝 ((1 : ℝ), (2 : ℝ))) (𝓝 0) := by
    have hc : ContinuousAt (fun q : ℝ × ℝ ↦
        (2 / Real.Gamma (3 - q.1) * p.1 ^ (2 - q.1) - 2 * p.1) * p.2.1 ^ 3 * p.2.2 ^ 3)
        ((1 : ℝ), (2 : ℝ)) :=
      ((((continuousAt_const.div hg1 (by norm_num)).mul
        (continuousAt_const.rpow
          (continuousAt_const.sub hfst)
          (Or.inl ht.ne'))).sub continuousAt_const).mul continuousAt_const).mul continuousAt_const
    have hev := hc.tendsto
    norm_num [gamma_two_eq_one] at hev
    exact hev
  have h2 : Tendsto (fun q : ℝ × ℝ ↦
      (6 / Real.Gamma (4 - q.2) * p.2.1 ^ (3 - q.2) - 6 * p.2.1) * p.1 ^ 2 * p.2.2 ^ 3)
      (𝓝 ((1 : ℝ), (2 : ℝ))) (𝓝 0) := by
    have hc : ContinuousAt (fun q : ℝ × ℝ ↦
        (6 / Real.Gamma (4 - q.2) * p.2.1 ^ (3 - q.2) - 6 * p.2.1) * p.1 ^ 2 * p.2.2 ^ 3)
        ((1 : ℝ), (2 : ℝ)) :=
      ((((continuousAt_const.div hg2 (by norm_num)).mul
        (continuousAt_const.rpow
          (continuousAt_const.sub hsnd)
          (Or.inl hx.ne'))).sub continuousAt_const).mul continuousAt_const).mul continuousAt_const
    have hev := hc.tendsto
    norm_num [gamma_two_eq_one] at hev
    exact hev
  have h3 : Tendsto (fun q : ℝ × ℝ ↦
      (6 / Real.Gamma (4 - q.2) * p.2.2 ^ (3 - q.2) - 6 * p.2.2) * p.1 ^ 2 * p.2.1 ^ 3)
      (𝓝 ((1 : ℝ), (2 : ℝ))) (𝓝 0) := by
    have hc : ContinuousAt (fun q : ℝ × ℝ ↦
        (6 / Real.Gamma (4 - q.2) * p.2.2 ^ (3 - q.2) - 6 * p.2.2) * p.1 ^ 2 * p.2.1 ^ 3)
        ((1 : ℝ), (2 : ℝ)) :=
      ((((continuousAt_const.div hg2 (by norm_num)).mul
        (continuousAt_const.rpow
          (continuousAt_const.sub hsnd)
          (Or.inl hy.ne'))).sub continuousAt_const).mul continuousAt_const).mul continuousAt_const
    have hev := hc.tendsto
    norm_num [gamma_two_eq_one] at hev
    exact hev
  simpa using (h1.sub h2).sub h3

end Papers.arxiv_2204_08028
