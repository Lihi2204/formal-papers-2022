module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lili Ju, Xiao Li, and Zhonghua Qiao, "Generalized SAV-Exponential Integrator Schemes for
Allen--Cahn Type Gradient Flows", arXiv:2203.04532, https://arxiv.org/abs/2203.04532
(journal version: SIAM Journal on Numerical Analysis (2022), DOI: 10.1137/21M1446496).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Preliminaries: Nonlinearity Bounds, Matrix Functions, and Exponential Integrator Estimates

Analytical and matrix-algebraic preliminaries for generalized scalar auxiliary variable
exponential integrator (GSAV-EI) schemes for Allen--Cahn type gradient flows:
$C[-\beta, \beta]$ supremum norms and the stabilized reaction bound; the scalar function
$\varphi_1$, equivalence with `NumericalAnalysis.phiSeries 1`, and sharp exponential inequalities;
Lagrange--Sylvester functions of diagonalizable matrices and their `cfc` bridge; and Euclidean
operator-norm, negative-definiteness, and energy-step identities for positive-(semi)definite
matrices.

## Main declarations

* **$C[-\beta, \beta]$ supremum norm and stabilized reaction bound** (`Papers.arxiv_2203_04532`):
  `c0NormOn`, `c0NormOn_def`, `bddAbove_abs_image_Icc`, `c0NormOn_nonneg`, `abs_le_c0NormOn`,
  `c0NormOn_le_of_forall_le`, `c0NormOn_le_iff`, `abs_add_mul_le_of_forall_abs_deriv_le`,
  `abs_add_mul_le_of_deriv_le`.
* **Scalar $\varphi_1$ function and exponential inequalities** (`Papers.arxiv_2203_04532`):
  `phi1Fun`, `phi1Fun_def`, `phi1Fun_zero`, `phi1Fun_of_ne_zero`, `phi1Fun_eq_phiSeries_one`,
  `continuous_phi1Fun`, `phi1Fun_pos`, `one_sub_exp_neg_pos`, `one_sub_exp_neg_bounds`,
  `phi1Fun_neg_bounds`, `one_add_mul_phi1Fun_neg_bounds`, `expfuns_inequalities`,
  `sub_inv_one_sub_exp_neg_mul_neg`.
* **Functions of diagonalizable matrices and `cfc` bridge** (`Papers.arxiv_2203_04532`):
  `diagMatFun`, `diagMatFun_def`, `diagMatFun_diagonal`, `commute_diagMatFun`,
  `diagMatFun_transpose`, `diagMatFun_units_conj`, `diagMatFun_units_conj_mul_inv`,
  `diagMatFun_conj`, `diagMatFun_conj_mul_inv`, `diagMatFun_eq_units_mul_diagonal_mul_inv`,
  `diagMatFun_of_units_inv_mul_eq_diagonal`, `units_inv_mul_diagMatFun_eq_diagonal`,
  `diagMatFun_eq_mul_diagonal_mul_inv`, `diagMatFun_of_inv_mul_eq_diagonal`,
  `charpoly_diagMatFun`, `charpoly_diagMatFun_of_isUnit`, `spectrum_diagMatFun`, `diagMatFun_id`,
  `diagMatFun_const`, `diagMatFun_add`, `diagMatFun_sub`, `diagMatFun_mul`, `diagMatFun_smul`,
  `diagMatFun_exp_eq_exp`, `diagMatFun_phi1Fun_eq_phiSeries`, `isDiagonalizable_of_isHermitian`,
  `diagMatFun_eq_cfc`, `cfc_exp_eq_exp`, `cfc_phi1Fun_eq_phiSeries`.
* **Symmetric and positive-(semi)definite functional calculus bounds**:
  `l2_opNorm_cfc_le`, `dotProduct_cfc_nonpos`, `dotProduct_cfc_neg`,
  `isUnit_one_sub_exp_neg_smul`, `isUnit_tau_smul_phiSeries_one_neg`,
  `inv_tau_smul_phiSeries_one_neg_eq`, `dotProduct_energyDissipOp_nonpos`,
  `dotProduct_energyDissipOp_neg`, `energy_step_identity`, `l2_opNorm_exp_neg_smul_le_one`,
  `l2_opNorm_one_sub_exp_neg_smul_le`, `l2_opNorm_exp_neg_smul_sub_one_le`,
  `l2_opNorm_one_sub_exp_neg_smul_le_two`, `l2_opNorm_exp_neg_smul_sub_one_le_two`,
  `l2_opNorm_phiSeries_one_neg_smul_le_one`, `l2_opNorm_one_add_smul_mul_phiSeries_one_le_two`,
  `l2_opNorm_one_add_smul_le`, `dotProduct_mulVec_self_le_sq_l2_opNorm`,
  `sqrt_dotProduct_mulVec_self_le_l2_opNorm`.

## Source correspondence

Corresponds to `GSAV-EI_f.tex`:
* Section 2, Lemma 2.1: `c0NormOn`,
  `abs_add_mul_le_of_forall_abs_deriv_le`, `abs_add_mul_le_of_deriv_le`.
* Section 2, Lemma 2.2: `diagMatFun`, `commute_diagMatFun`,
  `diagMatFun_transpose`, `charpoly_diagMatFun`, `spectrum_diagMatFun`, `diagMatFun_units_conj`,
  `diagMatFun_conj`, `diagMatFun_eq_cfc`.
* Section 3.1, Eq. (3.5) and Lemma 3.4: `phi1Fun`,
  `phi1Fun_eq_phiSeries_one`, `one_sub_exp_neg_bounds`, `phi1Fun_neg_bounds`,
  `one_add_mul_phi1Fun_neg_bounds`, `expfuns_inequalities`.
* Section 3.1.1, Eq. (3.7) and spectral estimates in Sections 3.1--3.2:
  `sub_inv_one_sub_exp_neg_mul_neg`, `inv_tau_smul_phiSeries_one_neg_eq`,
  `dotProduct_energyDissipOp_nonpos`, `dotProduct_energyDissipOp_neg`, `energy_step_identity`,
  `l2_opNorm_exp_neg_smul_le_one`, `l2_opNorm_one_sub_exp_neg_smul_le`,
  `l2_opNorm_exp_neg_smul_sub_one_le_two`, `l2_opNorm_phiSeries_one_neg_smul_le_one`,
  `l2_opNorm_one_add_smul_mul_phiSeries_one_le_two`, `l2_opNorm_one_add_smul_le`.

## Formalization Notes

None.
-/

public section

open Matrix Polynomial MeasureTheory
open scoped Matrix Polynomial Topology

namespace Papers.arxiv_2203_04532

open NumericalAnalysis

/-! ### 1. Supremum norm on $[-\beta, \beta]$ and stabilized reaction bound -/

section C0NormOn

/-- Uniform supremum norm $\|g\|_{C[-\beta, \beta]} = \sup_{x \in [-\beta, \beta]} |g(x)|$ of a
real-valued function $g : \mathbb{R} \to \mathbb{R}$ on the closed interval $[-\beta, \beta]$. -/
noncomputable def c0NormOn (β : ℝ) (g : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |g x|) '' Set.Icc (-β) β)

/-- Definitional expansion of `c0NormOn`. -/
theorem c0NormOn_def (β : ℝ) (g : ℝ → ℝ) :
    c0NormOn β g = sSup ((fun x ↦ |g x|) '' Set.Icc (-β) β) := by unfold c0NormOn; rfl

/-- If $g$ is continuous on $[-\beta, \beta]$, then $\{|g(x)| : x \in [-\beta, \beta]\}$ is bounded
above. -/
theorem bddAbove_abs_image_Icc {β : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-β) β)) :
    BddAbove ((fun x ↦ |g x|) '' Set.Icc (-β) β) :=
  (isCompact_Icc.image_of_continuousOn hg.abs).bddAbove

/-- For $\beta \ge 0$, the supremum norm `c0NormOn β g` is nonnegative. -/
theorem c0NormOn_nonneg {β : ℝ} (hβ : 0 ≤ β) (g : ℝ → ℝ) : 0 ≤ c0NormOn β g := by
  rw [c0NormOn_def]
  by_cases hbdd : BddAbove ((fun x ↦ |g x|) '' Set.Icc (-β) β)
  · exact (abs_nonneg (g 0)).trans (le_csSup hbdd ⟨0, ⟨neg_nonpos.mpr hβ, hβ⟩, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Pointwise bound $|g(x)| \le \|g\|_{C[-\beta, \beta]}$ for continuous $g$ on $[-\beta, \beta]$
and $x \in [-\beta, \beta]$. -/
theorem abs_le_c0NormOn {β : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-β) β))
    {x : ℝ} (hx : x ∈ Set.Icc (-β) β) : |g x| ≤ c0NormOn β g :=
  le_csSup (bddAbove_abs_image_Icc hg) ⟨x, hx, rfl⟩

/-- Upper bound on `c0NormOn β g` from a nonnegative pointwise bound on $[-\beta, \beta]$. -/
theorem c0NormOn_le_of_forall_le {β C : ℝ} {g : ℝ → ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ Set.Icc (-β) β, |g x| ≤ C) : c0NormOn β g ≤ C := by
  rw [c0NormOn_def]
  refine Real.sSup_le ?_ hC
  rintro _ ⟨x, hx, rfl⟩; exact h x hx

/-- For $\beta \ge 0$ and continuous $g$ on $[-\beta, \beta]$, `c0NormOn β g ≤ C` holds if and only
if $|g(x)| \le C$ for every $x \in [-\beta, \beta]$. -/
theorem c0NormOn_le_iff {β C : ℝ} {g : ℝ → ℝ} (hβ : 0 ≤ β)
    (hg : ContinuousOn g (Set.Icc (-β) β)) :
    c0NormOn β g ≤ C ↔ ∀ x ∈ Set.Icc (-β) β, |g x| ≤ C := by
  refine ⟨fun h x hx ↦ (abs_le_c0NormOn hg hx).trans h, fun h ↦ ?_⟩
  rw [c0NormOn_def]
  refine csSup_le ⟨|g 0|, 0, ⟨neg_nonpos.mpr hβ, hβ⟩, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩; exact h x hx

/-- Pointwise-derivative version of the stabilized reaction bound: if
$f(\beta) \le 0 \le f(-\beta)$, $f$ is differentiable on $[-\beta, \beta]$, and
$|f'(x)| \le \kappa$ for all $x \in [-\beta, \beta]$, then $|f(\xi) + \kappa \xi| \le \kappa \beta$
for every $\xi \in [-\beta, \beta]$. -/
theorem abs_add_mul_le_of_forall_abs_deriv_le {β κ : ℝ} {f : ℝ → ℝ}
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hf : DifferentiableOn ℝ f (Set.Icc (-β) β))
    (hderiv : ∀ x ∈ Set.Icc (-β) β, |deriv f x| ≤ κ) {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-β) β) :
    |f ξ + κ * ξ| ≤ κ * β := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hξ.1 with h_eq | h_lt
    · rw [← h_eq]; linarith
    · have hsub1 : Set.Icc (-β) ξ ⊆ Set.Icc (-β) β := Set.Icc_subset_Icc_right hξ.2
      have hsub2 : Set.Ioo (-β) ξ ⊆ Set.Icc (-β) β := Set.Ioo_subset_Icc_self.trans hsub1
      obtain ⟨c, hc, hslope⟩ :=
        exists_deriv_eq_slope f h_lt (hf.continuousOn.mono hsub1) (hf.mono hsub2)
      have hc_bd : -κ ≤ deriv f c := (abs_le.mp (hderiv c (hsub2 hc))).1
      rw [hslope, le_div_iff₀ (sub_pos.mpr h_lt)] at hc_bd
      linarith
  · rcases eq_or_lt_of_le hξ.2 with h_eq | h_lt
    · rw [h_eq]; linarith
    · have hsub1 : Set.Icc ξ β ⊆ Set.Icc (-β) β := Set.Icc_subset_Icc_left hξ.1
      have hsub2 : Set.Ioo ξ β ⊆ Set.Icc (-β) β := Set.Ioo_subset_Icc_self.trans hsub1
      obtain ⟨c, hc, hslope⟩ :=
        exists_deriv_eq_slope f h_lt (hf.continuousOn.mono hsub1) (hf.mono hsub2)
      have hc_bd : -κ ≤ deriv f c := (abs_le.mp (hderiv c (hsub2 hc))).1
      rw [hslope, le_div_iff₀ (sub_pos.mpr h_lt)] at hc_bd
      linarith

/-- Stabilized reaction bound on $[-\beta, \beta]$: for $\beta > 0$ and continuously differentiable
$f : \mathbb{R} \to \mathbb{R}$ satisfying $f(\beta) \le 0 \le f(-\beta)$ and
$\|f'\|_{C[-\beta, \beta]} \le \kappa$, every $\xi \in [-\beta, \beta]$ satisfies
$|f(\xi) + \kappa \xi| \le \kappa \beta$. -/
theorem abs_add_mul_le_of_deriv_le {β κ : ℝ} {f : ℝ → ℝ}
    (hβ : 0 < β) (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hf : ContDiff ℝ 1 f)
    (hκ : c0NormOn β (deriv f) ≤ κ) {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-β) β) :
    |f ξ + κ * ξ| ≤ κ * β :=
  abs_add_mul_le_of_forall_abs_deriv_le hfβ hfnβ (hf.differentiable one_ne_zero).differentiableOn
    ((c0NormOn_le_iff hβ.le (hf.continuous_deriv le_rfl).continuousOn).mp hκ) hξ

end C0NormOn

/-! ### 2. Scalar $\varphi_1$ function and exponential-integrator inequalities -/

section Phi1Scalar

/-- The scalar exponential-integrator function $\varphi_1 : \mathbb{R} \to \mathbb{R}$ given by
$\varphi_1(0) = 1$ and $\varphi_1(a) = (e^a - 1) / a$ for $a \ne 0$. -/
noncomputable def phi1Fun (a : ℝ) : ℝ :=
  if a = 0 then 1 else (Real.exp a - 1) / a

/-- Definitional expansion of `phi1Fun`. -/
theorem phi1Fun_def (a : ℝ) : phi1Fun a = if a = 0 then 1 else (Real.exp a - 1) / a := by
  unfold phi1Fun; rfl

@[simp, grind =]
theorem phi1Fun_zero : phi1Fun 0 = 1 := by rw [phi1Fun_def, ite_eq_left rfl]

/-- Formula $\varphi_1(a) = (e^a - 1) / a$ for $a \ne 0$. -/
theorem phi1Fun_of_ne_zero {a : ℝ} (ha : a ≠ 0) : phi1Fun a = (Real.exp a - 1) / a := by
  rw [phi1Fun_def, ite_eq_right ha]

/-- `phi1Fun` coincides everywhere on $\mathbb{R}$ with the entire power series
`NumericalAnalysis.phiSeries 1`. -/
theorem phi1Fun_eq_phiSeries_one (a : ℝ) : phi1Fun a = NumericalAnalysis.phiSeries 1 a := by
  by_cases ha : a = 0
  · subst ha; rw [phi1Fun_zero, phiSeries_apply_zero_field]; norm_num
  · rw [phi1Fun_of_ne_zero ha, phiSeries_succ_eq_div 0 ha, phiSeries_zero, ← Real.exp_eq_exp_ℝ]
    norm_num

/-- `phi1Fun` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_phi1Fun : Continuous phi1Fun := by
  have heq : phi1Fun = fun a : ℝ ↦ ∫ θ in (0 : ℝ)..1, Real.exp ((1 - θ) * a) := by
    ext a
    rw [phi1Fun_eq_phiSeries_one, phiSeries_succ_eq_integral]
    exact intervalIntegral.integral_congr fun θ _ ↦ by simp [Real.exp_eq_exp_ℝ]
  rw [heq]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun a θ ↦ Real.exp ((1 - θ) * a)) (by fun_prop) 0 1

/-- Strict positivity $\varphi_1(a) > 0$ for every $a \in \mathbb{R}$. -/
theorem phi1Fun_pos (a : ℝ) : 0 < phi1Fun a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [phi1Fun_of_ne_zero ha.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr ha)) ha
  · simp
  · rw [phi1Fun_of_ne_zero ha.ne']
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)) ha

/-- For every $a > 0$, $0 < 1 - e^{-a}$. -/
theorem one_sub_exp_neg_pos {a : ℝ} (ha : 0 < a) : 0 < 1 - Real.exp (-a) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))

/-- For every $a > 0$, $0 < 1 - e^{-a} < a$. -/
theorem one_sub_exp_neg_bounds {a : ℝ} (ha : 0 < a) :
    0 < 1 - Real.exp (-a) ∧ 1 - Real.exp (-a) < a := by
  refine ⟨one_sub_exp_neg_pos ha, ?_⟩
  have hexp := Real.add_one_lt_exp (neg_ne_zero.mpr ha.ne')
  linarith

/-- For every $a > 0$, $0 < \varphi_1(-a) < 1$. -/
theorem phi1Fun_neg_bounds {a : ℝ} (ha : 0 < a) : 0 < phi1Fun (-a) ∧ phi1Fun (-a) < 1 := by
  refine ⟨phi1Fun_pos (-a), ?_⟩
  have hrew : phi1Fun (-a) = (1 - Real.exp (-a)) / a := by
    rw [phi1Fun_of_ne_zero (neg_ne_zero.mpr ha.ne')]; ring
  rw [hrew, div_lt_one ha]
  exact (one_sub_exp_neg_bounds ha).2

/-- For every $a > 0$, $1 < (1 + a)\varphi_1(-a) < 2$. -/
theorem one_add_mul_phi1Fun_neg_bounds {a : ℝ} (ha : 0 < a) :
    1 < (1 + a) * phi1Fun (-a) ∧ (1 + a) * phi1Fun (-a) < 2 := by
  have hrew : (1 + a) * phi1Fun (-a) = ((1 + a) * (1 - Real.exp (-a))) / a := by
    rw [phi1Fun_of_ne_zero (neg_ne_zero.mpr ha.ne')]; ring
  rw [hrew, one_lt_div ha, div_lt_iff₀ ha]
  have hexp_pos : 0 < Real.exp (-a) := Real.exp_pos (-a)
  have h1 : (1 + a) * Real.exp (-a) < 1 := by
    have hlt := mul_lt_mul_of_pos_right (Real.add_one_lt_exp ha.ne') hexp_pos
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm] at hlt
  have h2 : 1 - Real.exp (-a) < a := (one_sub_exp_neg_bounds ha).2
  exact ⟨by linarith, by nlinarith⟩

/-- Combined exponential-function bounds for $a > 0$:
$0 < 1 - e^{-a} < a$, $0 < \varphi_1(-a) < 1$, and $1 < (1 + a)\varphi_1(-a) < 2$. -/
theorem expfuns_inequalities {a : ℝ} (ha : 0 < a) :
    (0 < 1 - Real.exp (-a) ∧ 1 - Real.exp (-a) < a) ∧
      (0 < phi1Fun (-a) ∧ phi1Fun (-a) < 1) ∧
      (1 < (1 + a) * phi1Fun (-a) ∧ (1 + a) * phi1Fun (-a) < 2) :=
  ⟨one_sub_exp_neg_bounds ha, phi1Fun_neg_bounds ha, one_add_mul_phi1Fun_neg_bounds ha⟩

/-- Scalar energy-dissipation inequality: for every $a > 0$, $a - (1 - e^{-a})^{-1} a < 0$. -/
theorem sub_inv_one_sub_exp_neg_mul_neg {a : ℝ} (ha : 0 < a) :
    a - (1 - Real.exp (-a))⁻¹ * a < 0 := by
  have hinv : 1 < (1 - Real.exp (-a))⁻¹ :=
    (one_lt_inv₀ (one_sub_exp_neg_pos ha)).mpr (sub_lt_self 1 (Real.exp_pos (-a)))
  have hmul : 1 * a < (1 - Real.exp (-a))⁻¹ * a := mul_lt_mul_of_pos_right hinv ha
  linarith

end Phi1Scalar

/-! ### 3. Functions of diagonalizable matrices and Hermitian `cfc` bridge -/

section DiagMatFun

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Lagrange--Sylvester matrix function $\varphi(A)$ of a real square matrix
$A \in \mathbb{R}^{m \times m}$ associated with $\varphi : \mathbb{R} \to \mathbb{R}$, defined by
evaluating the Lagrange interpolating polynomial of $\varphi$ on the real roots of $A$'s
characteristic polynomial. -/
noncomputable def diagMatFun (φ : ℝ → ℝ) (A : Matrix m m ℝ) : Matrix m m ℝ :=
  Polynomial.aeval A (Lagrange.interpolate A.charpoly.roots.toFinset id φ)

/-- Definitional expansion of `diagMatFun`. -/
theorem diagMatFun_def (φ : ℝ → ℝ) (A : Matrix m m ℝ) :
    diagMatFun φ A = Polynomial.aeval A (Lagrange.interpolate A.charpoly.roots.toFinset id φ) := by
  unfold diagMatFun; rfl

private lemma aeval_diagonal_real (d : m → ℝ) (p : ℝ[X]) :
    Polynomial.aeval (Matrix.diagonal d) p = Matrix.diagonal (fun i ↦ p.eval (d i)) := by
  induction p using Polynomial.induction_on with
  | C a => ext i j; by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij]
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, hp₁, hp₂]; ext i j; by_cases hij : i = j <;> simp [hij]
  | monomial k a ih =>
    have hEq : C a * X ^ (k + 1) = (C a * X ^ k) * X := by ring
    rw [hEq, map_mul, aeval_X, ih, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, eval_mul]

private lemma commute_aeval_self (A : Matrix m m ℝ) (p : ℝ[X]) :
    Commute (Polynomial.aeval A p) A := by
  rw [Commute, SemiconjBy]
  calc Polynomial.aeval A p * A
      = Polynomial.aeval A p * Polynomial.aeval A (X : ℝ[X]) := by rw [Polynomial.aeval_X]
    _ = Polynomial.aeval A (p * X) := (map_mul _ _ _).symm
    _ = Polynomial.aeval A (X * p) := by rw [mul_comm]
    _ = A * Polynomial.aeval A p := by rw [map_mul, Polynomial.aeval_X]

private lemma aeval_transpose_real (A : Matrix m m ℝ) (p : ℝ[X]) :
    Polynomial.aeval Aᵀ p = (Polynomial.aeval A p)ᵀ := by
  induction p using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, Matrix.transpose_add, hp₁, hp₂]
  | monomial k a ih =>
    have hEq : C a * X ^ (k + 1) = (C a * X ^ k) * X := by ring
    rw [hEq]; generalize C a * X ^ k = q at ih ⊢
    rw [map_mul, map_mul, aeval_X, aeval_X, ih, (commute_aeval_self A q).eq, Matrix.transpose_mul]

private def unitsConjAlgEquiv (P : (Matrix m m ℝ)ˣ) : Matrix m m ℝ ≃ₐ[ℝ] Matrix m m ℝ where
  toFun M := ((P⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ) * M * (P : Matrix m m ℝ)
  invFun M := (P : Matrix m m ℝ) * M * ((P⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ)
  left_inv M := by simp [Matrix.mul_assoc, ← Matrix.mul_assoc (P : Matrix m m ℝ)]
  right_inv M := by
    dsimp only
    rw [Matrix.mul_assoc, Matrix.mul_assoc ((P : Matrix m m ℝ) * M), Units.inv_mul, mul_one,
      ← Matrix.mul_assoc, Units.inv_mul, one_mul]
  map_mul' M N := by
    calc ((P⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ) * (M * N) * (P : Matrix m m ℝ)
        = ((P⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ) * M *
            ((P : Matrix m m ℝ) * ((P⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ)) * N *
            (P : Matrix m m ℝ) := by simp [Matrix.mul_assoc]
      _ = _ := by simp [Matrix.mul_assoc]
  map_add' M N := by simp [mul_add, add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, mul_one, Units.inv_mul]

/-- Evaluating `diagMatFun φ` on a diagonal matrix applies `φ` entrywise along the diagonal. -/
@[simp]
theorem diagMatFun_diagonal (φ : ℝ → ℝ) (d : m → ℝ) :
    diagMatFun φ (Matrix.diagonal d) = Matrix.diagonal (φ ∘ d) := by
  rw [diagMatFun_def, aeval_diagonal_real]
  congr 1; ext i
  have hmem : d i ∈ (Matrix.diagonal d).charpoly.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
      Polynomial.IsRoot.def, Matrix.charpoly_diagonal, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  exact Lagrange.eval_interpolate_at_node φ Function.injective_id.injOn hmem

/-- `diagMatFun φ A` commutes with `A` for every square matrix `A`. -/
theorem commute_diagMatFun (φ : ℝ → ℝ) (A : Matrix m m ℝ) : Commute (diagMatFun φ A) A := by
  rw [diagMatFun_def]; exact commute_aeval_self A _

/-- `diagMatFun` commutes with matrix transposition:
$\varphi(A^{\mathsf{T}}) = \varphi(A)^{\mathsf{T}}$. -/
theorem diagMatFun_transpose (φ : ℝ → ℝ) (A : Matrix m m ℝ) :
    diagMatFun φ Aᵀ = (diagMatFun φ A)ᵀ := by
  rw [diagMatFun_def, diagMatFun_def, Matrix.charpoly_transpose, aeval_transpose_real]

/-- Similarity equivariance of `diagMatFun` under conjugation by a matrix unit $P^{-1} A P$. -/
theorem diagMatFun_units_conj (φ : ℝ → ℝ) (A : Matrix m m ℝ) (P : (Matrix m m ℝ)ˣ) :
    diagMatFun φ (((P⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ) * A * (P : Matrix m m ℝ)) =
      ((P⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ) * diagMatFun φ A * (P : Matrix m m ℝ) := by
  have hchar : (((P⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ) * A * (P : Matrix m m ℝ)).charpoly =
      A.charpoly := by
    rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, Units.mul_inv, mul_one]
  rw [diagMatFun_def, diagMatFun_def, hchar]
  exact Polynomial.aeval_algHom_apply (unitsConjAlgEquiv P).toAlgHom A _

/-- Similarity equivariance of `diagMatFun` under conjugation $P A P^{-1}$ by a matrix unit $P$. -/
theorem diagMatFun_units_conj_mul_inv (φ : ℝ → ℝ) (A : Matrix m m ℝ) (P : (Matrix m m ℝ)ˣ) :
    diagMatFun φ ((P : Matrix m m ℝ) * A * ((P⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ)) =
      (P : Matrix m m ℝ) * diagMatFun φ A * ((P⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ) := by
  simpa using diagMatFun_units_conj φ A P⁻¹

/-- Similarity equivariance $\varphi(P^{-1} A P) = P^{-1} \varphi(A) P$ for nonsingular $P$. -/
theorem diagMatFun_conj (φ : ℝ → ℝ) (A : Matrix m m ℝ) {P : Matrix m m ℝ} (hP : IsUnit P) :
    diagMatFun φ (P⁻¹ * A * P) = P⁻¹ * diagMatFun φ A * P := by
  obtain ⟨u, rfl⟩ := hP; simpa only [Matrix.coe_units_inv] using diagMatFun_units_conj φ A u

/-- Similarity equivariance $\varphi(P A P^{-1}) = P \varphi(A) P^{-1}$ for nonsingular $P$. -/
theorem diagMatFun_conj_mul_inv (φ : ℝ → ℝ) (A : Matrix m m ℝ) {P : Matrix m m ℝ} (hP : IsUnit P) :
    diagMatFun φ (P * A * P⁻¹) = P * diagMatFun φ A * P⁻¹ := by
  obtain ⟨u, rfl⟩ := hP; simpa only [Matrix.coe_units_inv] using diagMatFun_units_conj_mul_inv φ A u

/-- Diagonalization formula: if $A = P \, \mathrm{diag}(d) \, P^{-1}$, then
$\varphi(A) = P \, \mathrm{diag}(\varphi \circ d) \, P^{-1}$. -/
theorem diagMatFun_eq_units_mul_diagonal_mul_inv (φ : ℝ → ℝ) {A : Matrix m m ℝ}
    {P : (Matrix m m ℝ)ˣ} {d : m → ℝ}
    (hA : A = (P : Matrix m m ℝ) * Matrix.diagonal d * ((P⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ)) :
    diagMatFun φ A =
      (P : Matrix m m ℝ) * Matrix.diagonal (φ ∘ d) * ((P⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ) := by
  rw [hA, diagMatFun_units_conj_mul_inv, diagMatFun_diagonal]

/-- Diagonalization formula from $P^{-1} A P = \mathrm{diag}(d)$:
$\varphi(A) = P \, \mathrm{diag}(\varphi \circ d) \, P^{-1}$. -/
theorem diagMatFun_of_units_inv_mul_eq_diagonal (φ : ℝ → ℝ) {A : Matrix m m ℝ}
    {P : (Matrix m m ℝ)ˣ} {d : m → ℝ}
    (hA : ((P⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ) * A * (P : Matrix m m ℝ) = Matrix.diagonal d) :
    diagMatFun φ A =
      (P : Matrix m m ℝ) * Matrix.diagonal (φ ∘ d) * ((P⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ) := by
  refine diagMatFun_eq_units_mul_diagonal_mul_inv φ ?_
  rw [← hA]; simp [Matrix.mul_assoc, ← Matrix.mul_assoc (P : Matrix m m ℝ)]

/-- Conjugated diagonalization: if $P^{-1} A P = \mathrm{diag}(d)$, then
$P^{-1} \varphi(A) P = \mathrm{diag}(\varphi \circ d)$. -/
theorem units_inv_mul_diagMatFun_eq_diagonal (φ : ℝ → ℝ) {A : Matrix m m ℝ}
    {P : (Matrix m m ℝ)ˣ} {d : m → ℝ}
    (hA : ((P⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ) * A * (P : Matrix m m ℝ) = Matrix.diagonal d) :
    ((P⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ) * diagMatFun φ A * (P : Matrix m m ℝ) =
      Matrix.diagonal (φ ∘ d) := by rw [← diagMatFun_units_conj, hA, diagMatFun_diagonal]

/-- `IsUnit P` diagonalization formula for $A = P \, \mathrm{diag}(d) \, P^{-1}$. -/
theorem diagMatFun_eq_mul_diagonal_mul_inv (φ : ℝ → ℝ) {A P : Matrix m m ℝ} {d : m → ℝ}
    (hP : IsUnit P) (hA : A = P * Matrix.diagonal d * P⁻¹) :
    diagMatFun φ A = P * Matrix.diagonal (φ ∘ d) * P⁻¹ := by
  obtain ⟨u, rfl⟩ := hP; simp only [← Matrix.coe_units_inv] at hA ⊢
  exact diagMatFun_eq_units_mul_diagonal_mul_inv φ hA

/-- `IsUnit P` diagonalization formula for $P^{-1} A P = \mathrm{diag}(d)$. -/
theorem diagMatFun_of_inv_mul_eq_diagonal (φ : ℝ → ℝ) {A P : Matrix m m ℝ} {d : m → ℝ}
    (hP : IsUnit P) (hA : P⁻¹ * A * P = Matrix.diagonal d) :
    diagMatFun φ A = P * Matrix.diagonal (φ ∘ d) * P⁻¹ := by
  obtain ⟨u, rfl⟩ := hP; simp only [← Matrix.coe_units_inv] at hA ⊢
  exact diagMatFun_of_units_inv_mul_eq_diagonal φ hA

/-- Characteristic polynomial of $\varphi(A)$ for a diagonalized matrix
$A = P \, \mathrm{diag}(d) \, P^{-1}$: $\chi_{\varphi(A)}(X) = \prod_i (X - \varphi(d_i))$. -/
theorem charpoly_diagMatFun (φ : ℝ → ℝ) {A : Matrix m m ℝ} {P : (Matrix m m ℝ)ˣ} {d : m → ℝ}
    (hA : A = (P : Matrix m m ℝ) * Matrix.diagonal d * ((P⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ)) :
    (diagMatFun φ A).charpoly = ∏ i : m, (Polynomial.X - Polynomial.C (φ (d i))) := by
  rw [diagMatFun_eq_units_mul_diagonal_mul_inv φ hA, Matrix.mul_assoc, Matrix.charpoly_mul_comm,
    Matrix.mul_assoc, Units.inv_mul, mul_one, Matrix.charpoly_diagonal]; rfl

/-- `IsUnit P` variant of `charpoly_diagMatFun` for $A = P \, \mathrm{diag}(d) \, P^{-1}$. -/
theorem charpoly_diagMatFun_of_isUnit (φ : ℝ → ℝ) {A P : Matrix m m ℝ} {d : m → ℝ}
    (hP : IsUnit P) (hA : A = P * Matrix.diagonal d * P⁻¹) :
    (diagMatFun φ A).charpoly = ∏ i : m, (Polynomial.X - Polynomial.C (φ (d i))) := by
  obtain ⟨u, rfl⟩ := hP; simp only [← Matrix.coe_units_inv] at hA; exact charpoly_diagMatFun φ hA

/-- Spectral mapping theorem: if `A.IsDiagonalizable`, then
$\sigma_{\mathbb{R}}(\varphi(A)) = \varphi(\sigma_{\mathbb{R}}(A))$. -/
theorem spectrum_diagMatFun {A : Matrix m m ℝ} (hA : A.IsDiagonalizable) (φ : ℝ → ℝ) :
    spectrum ℝ (diagMatFun φ A) = φ '' spectrum ℝ A := by
  obtain ⟨u, d, hu⟩ := Matrix.isDiagonalizable_iff.mp hA
  have hspecA : spectrum ℝ A = Set.range d := by
    rw [← AlgEquiv.spectrum_eq (unitsConjAlgEquiv u) A]
    change spectrum ℝ (((u⁻¹ : GL m ℝ) : Matrix m m ℝ) * A * (u : Matrix m m ℝ)) = Set.range d
    rw [hu, spectrum_diagonal]
  have hspecPhi : spectrum ℝ (diagMatFun φ A) = Set.range (φ ∘ d) := by
    rw [← AlgEquiv.spectrum_eq (unitsConjAlgEquiv u) (diagMatFun φ A)]
    change spectrum ℝ (((u⁻¹ : GL m ℝ) : Matrix m m ℝ) * diagMatFun φ A * (u : Matrix m m ℝ)) =
      Set.range (φ ∘ d)
    rw [units_inv_mul_diagMatFun_eq_diagonal φ hu, spectrum_diagonal]
  rw [hspecPhi, hspecA, Set.range_comp]

/-- On any diagonalizable matrix `A`, `diagMatFun id A = A`. -/
theorem diagMatFun_id {A : Matrix m m ℝ} (hA : A.IsDiagonalizable) : diagMatFun id A = A := by
  obtain ⟨u, d, hu⟩ := Matrix.isDiagonalizable_iff.mp hA
  rw [diagMatFun_of_units_inv_mul_eq_diagonal id hu]
  change (u : Matrix m m ℝ) * Matrix.diagonal d * ((u⁻¹ : GL m ℝ) : Matrix m m ℝ) = A
  rw [← hu]; simp [Matrix.mul_assoc, ← Matrix.mul_assoc (u : Matrix m m ℝ)]

/-- On any diagonalizable matrix `A`, a constant function maps to `c • 1`. -/
theorem diagMatFun_const {A : Matrix m m ℝ} (hA : A.IsDiagonalizable) (c : ℝ) :
    diagMatFun (fun _ ↦ c) A = c • 1 := by
  obtain ⟨u, d, hu⟩ := Matrix.isDiagonalizable_iff.mp hA
  rw [diagMatFun_of_units_inv_mul_eq_diagonal (fun _ ↦ c) hu]
  have hdiag : Matrix.diagonal ((fun _ : ℝ ↦ c) ∘ d) = c • (1 : Matrix m m ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, mul_one, Units.mul_inv]

/-- Additivity of `diagMatFun` on diagonalizable matrices. -/
theorem diagMatFun_add {A : Matrix m m ℝ} (hA : A.IsDiagonalizable) (φ ψ : ℝ → ℝ) :
    diagMatFun (fun x ↦ φ x + ψ x) A = diagMatFun φ A + diagMatFun ψ A := by
  obtain ⟨u, d, hu⟩ := Matrix.isDiagonalizable_iff.mp hA
  rw [diagMatFun_of_units_inv_mul_eq_diagonal _ hu, diagMatFun_of_units_inv_mul_eq_diagonal φ hu,
    diagMatFun_of_units_inv_mul_eq_diagonal ψ hu]
  have hdiag : Matrix.diagonal ((fun x ↦ φ x + ψ x) ∘ d) =
      Matrix.diagonal (φ ∘ d) + Matrix.diagonal (ψ ∘ d) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, mul_add, add_mul]

/-- Subtraction preservation of `diagMatFun` on diagonalizable matrices. -/
theorem diagMatFun_sub {A : Matrix m m ℝ} (hA : A.IsDiagonalizable) (φ ψ : ℝ → ℝ) :
    diagMatFun (fun x ↦ φ x - ψ x) A = diagMatFun φ A - diagMatFun ψ A := by
  obtain ⟨u, d, hu⟩ := Matrix.isDiagonalizable_iff.mp hA
  rw [diagMatFun_of_units_inv_mul_eq_diagonal _ hu, diagMatFun_of_units_inv_mul_eq_diagonal φ hu,
    diagMatFun_of_units_inv_mul_eq_diagonal ψ hu]
  have hdiag : Matrix.diagonal ((fun x ↦ φ x - ψ x) ∘ d) =
      Matrix.diagonal (φ ∘ d) - Matrix.diagonal (ψ ∘ d) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, mul_sub, sub_mul]

/-- Multiplicativity of `diagMatFun` on diagonalizable matrices. -/
theorem diagMatFun_mul {A : Matrix m m ℝ} (hA : A.IsDiagonalizable) (φ ψ : ℝ → ℝ) :
    diagMatFun (fun x ↦ φ x * ψ x) A = diagMatFun φ A * diagMatFun ψ A := by
  obtain ⟨u, d, hu⟩ := Matrix.isDiagonalizable_iff.mp hA
  rw [diagMatFun_of_units_inv_mul_eq_diagonal _ hu, diagMatFun_of_units_inv_mul_eq_diagonal φ hu,
    diagMatFun_of_units_inv_mul_eq_diagonal ψ hu]
  have hdiag : Matrix.diagonal ((fun x ↦ φ x * ψ x) ∘ d) =
      Matrix.diagonal (φ ∘ d) * Matrix.diagonal (ψ ∘ d) := by rw [Matrix.diagonal_mul_diagonal]; rfl
  rw [hdiag]
  calc (u : Matrix m m ℝ) * (Matrix.diagonal (φ ∘ d) * Matrix.diagonal (ψ ∘ d)) *
        ((u⁻¹ : GL m ℝ) : Matrix m m ℝ)
      = (u : Matrix m m ℝ) * Matrix.diagonal (φ ∘ d) *
          (((u⁻¹ : GL m ℝ) : Matrix m m ℝ) * (u : Matrix m m ℝ)) *
          Matrix.diagonal (ψ ∘ d) * ((u⁻¹ : GL m ℝ) : Matrix m m ℝ) := by
          rw [Units.inv_mul, mul_one, ← Matrix.mul_assoc ((u : Matrix m m ℝ))]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Scalar-multiplication preservation of `diagMatFun` on diagonalizable matrices. -/
theorem diagMatFun_smul {A : Matrix m m ℝ} (hA : A.IsDiagonalizable) (c : ℝ) (φ : ℝ → ℝ) :
    diagMatFun (fun x ↦ c * φ x) A = c • diagMatFun φ A := by
  obtain ⟨u, d, hu⟩ := Matrix.isDiagonalizable_iff.mp hA
  rw [diagMatFun_of_units_inv_mul_eq_diagonal _ hu, diagMatFun_of_units_inv_mul_eq_diagonal φ hu]
  have hdiag : Matrix.diagonal ((fun x ↦ c * φ x) ∘ d) = c • Matrix.diagonal (φ ∘ d) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]

/-- On any diagonalizable matrix `A`, `diagMatFun Real.exp A = NormedSpace.exp A`. -/
theorem diagMatFun_exp_eq_exp {A : Matrix m m ℝ} (hA : A.IsDiagonalizable) :
    diagMatFun Real.exp A = NormedSpace.exp A := by
  obtain ⟨u, d, hu⟩ := Matrix.isDiagonalizable_iff.mp hA
  have hA_eq : A = (u : Matrix m m ℝ) * Matrix.diagonal d * ((u⁻¹ : GL m ℝ) : Matrix m m ℝ) := by
    rw [← hu]; simp [Matrix.mul_assoc, ← Matrix.mul_assoc (u : Matrix m m ℝ)]
  have hexp_d : NormedSpace.exp d = Real.exp ∘ d := by ext i; simp [Real.exp_eq_exp_ℝ]
  rw [diagMatFun_eq_units_mul_diagonal_mul_inv Real.exp hA_eq]
  conv_rhs => rw [hA_eq]
  rw [Matrix.exp_units_conj u (Matrix.diagonal d), Matrix.exp_diagonal, hexp_d]

private lemma phiSeries_units_conj (j : ℕ) (u : (Matrix m m ℝ)ˣ) (M : Matrix m m ℝ) :
    NumericalAnalysis.phiSeries j
        ((u : Matrix m m ℝ) * M * ((u⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ)) =
      (u : Matrix m m ℝ) * NumericalAnalysis.phiSeries j M *
        ((u⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ) := by
  let f : Matrix m m ℝ →+ Matrix m m ℝ :=
    { toFun := fun X ↦ (u : Matrix m m ℝ) * X * ((u⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ)
      map_zero' := by simp
      map_add' := fun X Y ↦ by simp [mul_add, add_mul] }
  have hpow (k : ℕ) : ((u : Matrix m m ℝ) * M * ((u⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ)) ^ k =
      (u : Matrix m m ℝ) * M ^ k * ((u⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc ((u : Matrix m m ℝ) * M * ((u⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ)) ^ (k + 1)
          = (u : Matrix m m ℝ) * M ^ k *
              (((u⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ) * (u : Matrix m m ℝ)) *
              M * ((u⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ) := by
              rw [pow_succ, ih]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [Units.inv_mul, mul_one, Matrix.mul_assoc (u : Matrix m m ℝ), ← pow_succ]
  have hmap := (hasSum_matrix_phiSeries j M).map f
    ((continuous_const.mul continuous_id).mul continuous_const)
  have hcongr : (f ∘ fun k : ℕ ↦ (((k + j).factorial : ℚ)⁻¹) • M ^ k) =
      fun k : ℕ ↦ (((k + j).factorial : ℚ)⁻¹) •
        ((u : Matrix m m ℝ) * M * ((u⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ)) ^ k := by
    funext k
    change (u : Matrix m m ℝ) * ((((k + j).factorial : ℚ)⁻¹) • M ^ k) *
        ((u⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ) = _
    rw [mul_smul_comm, smul_mul_assoc, ← hpow k]
  rw [hcongr] at hmap; exact (hasSum_matrix_phiSeries j _).unique hmap

private lemma phiSeries_one_diagonal (d : m → ℝ) :
    NumericalAnalysis.phiSeries 1 (Matrix.diagonal d) = Matrix.diagonal (phi1Fun ∘ d) := by
  ext i j
  have hentry := matrix_phiSeries_entry_hasSum 1 (Matrix.diagonal d) i j
  by_cases hij : i = j
  · subst hij
    have hcongr : (fun k : ℕ ↦ (((k + 1).factorial : ℚ)⁻¹) • ((Matrix.diagonal d) ^ k) i i) =
        fun k : ℕ ↦ (((k + 1).factorial : ℚ)⁻¹) • (d i) ^ k := by
      funext k; rw [Matrix.diagonal_pow]; simp
    rw [hcongr] at hentry
    simpa [phi1Fun_eq_phiSeries_one] using hentry.unique (hasSum_phiSeries 1 (d i))
  · have hcongr : (fun k : ℕ ↦ (((k + 1).factorial : ℚ)⁻¹) • ((Matrix.diagonal d) ^ k) i j) =
        fun _ : ℕ ↦ (0 : ℝ) := by
      funext k; rw [Matrix.diagonal_pow, Matrix.diagonal_apply_ne _ hij, smul_zero]
    rw [hcongr] at hentry; simpa [hij] using hentry.unique hasSum_zero

/-- On any diagonalizable matrix `A`, `diagMatFun phi1Fun A = NumericalAnalysis.phiSeries 1 A`. -/
theorem diagMatFun_phi1Fun_eq_phiSeries {A : Matrix m m ℝ} (hA : A.IsDiagonalizable) :
    diagMatFun phi1Fun A = NumericalAnalysis.phiSeries 1 A := by
  obtain ⟨u, d, hu⟩ := Matrix.isDiagonalizable_iff.mp hA
  have hA_eq : A = (u : Matrix m m ℝ) * Matrix.diagonal d * ((u⁻¹ : GL m ℝ) : Matrix m m ℝ) := by
    rw [← hu]; simp [Matrix.mul_assoc, ← Matrix.mul_assoc (u : Matrix m m ℝ)]
  rw [diagMatFun_eq_units_mul_diagonal_mul_inv phi1Fun hA_eq]; conv_rhs => rw [hA_eq]
  rw [phiSeries_units_conj 1 u (Matrix.diagonal d), phiSeries_one_diagonal]

/-- Every real symmetric (`Matrix.IsHermitian`) matrix is diagonalizable over $\mathbb{R}$. -/
theorem isDiagonalizable_of_isHermitian {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    A.IsDiagonalizable :=
  ⟨Unitary.toUnits hA.eigenvectorUnitary, hA.eigenvalues, by
    simpa [Unitary.conjStarAlgAut_star_apply] using hA.conjStarAlgAut_star_eigenvectorUnitary⟩

/-- For symmetric `A`, `diagMatFun φ A` agrees with the continuous functional calculus `cfc φ A`. -/
theorem diagMatFun_eq_cfc {A : Matrix m m ℝ} (hA : A.IsHermitian) (φ : ℝ → ℝ) :
    diagMatFun φ A = cfc φ A := by
  let U : (Matrix m m ℝ)ˣ := Unitary.toUnits hA.eigenvectorUnitary
  have hA_eq : A = (U : Matrix m m ℝ) * Matrix.diagonal hA.eigenvalues *
      ((U⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ) := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  rw [diagMatFun_eq_units_mul_diagonal_mul_inv φ hA_eq, hA.cfc_eq φ]
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, U]

/-- For symmetric `A`, `cfc Real.exp A = NormedSpace.exp A`. -/
theorem cfc_exp_eq_exp {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    cfc Real.exp A = NormedSpace.exp A := by
  rw [← diagMatFun_eq_cfc hA, diagMatFun_exp_eq_exp (isDiagonalizable_of_isHermitian hA)]

/-- For symmetric `A`, `cfc phi1Fun A = NumericalAnalysis.phiSeries 1 A`. -/
theorem cfc_phi1Fun_eq_phiSeries {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    cfc phi1Fun A = NumericalAnalysis.phiSeries 1 A := by
  rw [← diagMatFun_eq_cfc hA, diagMatFun_phi1Fun_eq_phiSeries (isDiagonalizable_of_isHermitian hA)]

end DiagMatFun

/-! ### 4. Symmetric and positive-(semi)definite functional calculus bounds and energy identity -/

section SpectralBounds

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Euclidean operator-norm bound for the Hermitian continuous functional calculus: if `A` is
symmetric, $C \ge 0$, and $|\varphi(\mu)| \le C$ for every $\mu \in \sigma_{\mathbb{R}}(A)$, then
$\|\mathrm{cfc}\,\varphi\,A\|_2 \le C$. -/
theorem l2_opNorm_cfc_le {A : Matrix m m ℝ} (hA : A.IsHermitian) {φ : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hφ : ∀ μ ∈ spectrum ℝ A, |φ μ| ≤ C) :
    open scoped Matrix.Norms.L2Operator in ‖cfc φ A‖ ≤ C := by
  open scoped Matrix.Norms.L2Operator in
  rw [hA.cfc_eq φ, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hC).mpr fun i ↦ by
    simpa using hφ (hA.eigenvalues i) (hA.eigenvalues_mem_spectrum_real i)

private lemma dotProduct_cfc_eq_sum {A : Matrix m m ℝ} (hA : A.IsHermitian) (φ : ℝ → ℝ)
    (v : m → ℝ) : v ⬝ᵥ (cfc φ A *ᵥ v) =
      ∑ i : m, φ (hA.eigenvalues i) * (((hA.eigenvectorUnitary : Matrix m m ℝ)ᵀ *ᵥ v) i) ^ 2 := by
  set U : Matrix m m ℝ := (hA.eigenvectorUnitary : Matrix m m ℝ)
  have hcfc : cfc φ A = U * Matrix.diagonal (φ ∘ hA.eigenvalues) * Uᵀ := by
    rw [hA.cfc_eq φ]
    simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, U, Matrix.star_eq_conjTranspose]
  have hvU : v ᵥ* U = Uᵀ *ᵥ v := by ext i; simp [vecMul, mulVec, dotProduct, mul_comm]
  rw [hcfc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, hvU]
  simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonpositive quadratic-form bound $v^{\mathsf{T}} (\mathrm{cfc}\,\varphi\,A) v \le 0$ when
$\varphi(\mu) \le 0$ on $\sigma_{\mathbb{R}}(A)$. -/
theorem dotProduct_cfc_nonpos {A : Matrix m m ℝ} (hA : A.IsHermitian) {φ : ℝ → ℝ}
    (hφ : ∀ μ ∈ spectrum ℝ A, φ μ ≤ 0) (v : m → ℝ) : v ⬝ᵥ (cfc φ A *ᵥ v) ≤ 0 := by
  rw [dotProduct_cfc_eq_sum hA φ v]
  exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg
    (hφ (hA.eigenvalues i) (hA.eigenvalues_mem_spectrum_real i)) (sq_nonneg _)

/-- Strict negative-definiteness $v^{\mathsf{T}} (\mathrm{cfc}\,\varphi\,A) v < 0$ ($v \ne 0$) when
$\varphi(\mu) < 0$ on $\sigma_{\mathbb{R}}(A)$. -/
theorem dotProduct_cfc_neg {A : Matrix m m ℝ} (hA : A.IsHermitian) {φ : ℝ → ℝ}
    (hφ : ∀ μ ∈ spectrum ℝ A, φ μ < 0) {v : m → ℝ} (hv : v ≠ 0) : v ⬝ᵥ (cfc φ A *ᵥ v) < 0 := by
  rw [dotProduct_cfc_eq_sum hA φ v]
  set U : Matrix m m ℝ := (hA.eigenvectorUnitary : Matrix m m ℝ)
  set w : m → ℝ := Uᵀ *ᵥ v
  have hw : w ≠ 0 := fun hw0 ↦ hv <| by
    have hUU : U * Uᵀ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
    rw [← Matrix.one_mulVec v, ← hUU, ← Matrix.mulVec_mulVec]
    change U *ᵥ w = 0; rw [hw0, Matrix.mulVec_zero]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hneg := mul_neg_of_neg_of_pos
    (hφ (hA.eigenvalues i₀) (hA.eigenvalues_mem_spectrum_real i₀)) (sq_pos_of_ne_zero hi₀)
  have hrest := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ.erase i₀) ↦
    mul_nonpos_of_nonpos_of_nonneg
      (hφ (hA.eigenvalues i) (hA.eigenvalues_mem_spectrum_real i)).le (sq_nonneg (w i))
  linarith

private lemma cfc_smul_arg_diagonal_eq {L : Matrix m m ℝ} (hL : L.IsHermitian) (c : ℝ) :
    c • L = (Unitary.toUnits hL.eigenvectorUnitary : Matrix m m ℝ) *
      Matrix.diagonal (fun i ↦ c * hL.eigenvalues i) *
      (((Unitary.toUnits hL.eigenvectorUnitary)⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ) := by
  conv_lhs => rw [hL.spectral_theorem]
  rw [← map_smul, Unitary.conjStarAlgAut_apply]
  congr 1; congr 1; ext i j; by_cases hij : i = j <;> simp [hij]

private lemma exp_smul_eq_cfc {L : Matrix m m ℝ} (hL : L.IsHermitian) (c : ℝ) :
    NormedSpace.exp (c • L) = cfc (fun μ ↦ Real.exp (c * μ)) L := by
  let U : (Matrix m m ℝ)ˣ := Unitary.toUnits hL.eigenvectorUnitary
  have hexp_d : NormedSpace.exp (fun i ↦ c * hL.eigenvalues i) =
      fun i ↦ Real.exp (c * hL.eigenvalues i) := by ext i; simp [Real.exp_eq_exp_ℝ]
  rw [cfc_smul_arg_diagonal_eq hL c, Matrix.exp_units_conj U, Matrix.exp_diagonal, hexp_d,
    hL.cfc_eq]
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, U, Function.comp_def]

private lemma phiSeries_one_smul_eq_cfc {L : Matrix m m ℝ} (hL : L.IsHermitian) (c : ℝ) :
    NumericalAnalysis.phiSeries 1 (c • L) = cfc (fun μ ↦ phi1Fun (c * μ)) L := by
  let U : (Matrix m m ℝ)ˣ := Unitary.toUnits hL.eigenvectorUnitary
  rw [cfc_smul_arg_diagonal_eq hL c, phiSeries_units_conj 1 U, phiSeries_one_diagonal, hL.cfc_eq]
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, U, Function.comp_def]

private lemma one_sub_exp_neg_smul_eq_cfc {L : Matrix m m ℝ} (hL : L.IsHermitian) (τ : ℝ) :
    1 - NormedSpace.exp (-τ • L) = cfc (fun μ ↦ 1 - Real.exp (-τ * μ)) L := by
  have hLd := isDiagonalizable_of_isHermitian hL
  rw [exp_smul_eq_cfc hL (-τ), ← diagMatFun_eq_cfc hL, ← diagMatFun_eq_cfc hL,
    diagMatFun_sub hLd, diagMatFun_const hLd, one_smul]

private lemma one_add_smul_eq_cfc {L : Matrix m m ℝ} (hL : L.IsHermitian) (τ : ℝ) :
    1 + τ • L = cfc (fun μ ↦ 1 + τ * μ) L := by
  have hLd := isDiagonalizable_of_isHermitian hL
  rw [← diagMatFun_eq_cfc hL, diagMatFun_add hLd, diagMatFun_const hLd, diagMatFun_smul hLd,
    one_smul]
  change 1 + τ • L = 1 + τ • diagMatFun id L
  rw [diagMatFun_id hLd]

private lemma one_add_smul_mul_phiSeries_one_eq_cfc {L : Matrix m m ℝ} (hL : L.IsHermitian)
    (τ : ℝ) :
    (1 + τ • L) * NumericalAnalysis.phiSeries 1 (-τ • L) =
      cfc (fun μ ↦ (1 + τ * μ) * phi1Fun (-τ * μ)) L := by
  rw [one_add_smul_eq_cfc hL τ, phiSeries_one_smul_eq_cfc hL (-τ), ← diagMatFun_eq_cfc hL,
    ← diagMatFun_eq_cfc hL, ← diagMatFun_eq_cfc hL,
    diagMatFun_mul (isDiagonalizable_of_isHermitian hL)]

private lemma isUnit_cfc_of_forall_ne_zero {A : Matrix m m ℝ} (hA : A.IsHermitian) {φ : ℝ → ℝ}
    (hφ : ∀ μ ∈ spectrum ℝ A, φ μ ≠ 0) : IsUnit (cfc φ A) := by
  rw [Matrix.isUnit_iff_isUnit_det, hA.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul, mul_assoc,
    mul_comm _ (Matrix.det _), ← mul_assoc, ← Matrix.det_mul, ← Unitary.coe_star,
    Unitary.coe_mul_star_self, Matrix.det_one, one_mul, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  intro i _; simpa using hφ (hA.eigenvalues i) (hA.eigenvalues_mem_spectrum_real i)

/-- For positive-definite `L` and step size $\tau > 0$, the matrix $I - e^{-\tau L}$ is
invertible (`IsUnit`). -/
theorem isUnit_one_sub_exp_neg_smul {L : Matrix m m ℝ} (hL : L.PosDef) {τ : ℝ} (hτ : 0 < τ) :
    IsUnit (1 - NormedSpace.exp (-τ • L)) := by
  rw [one_sub_exp_neg_smul_eq_cfc hL.isHermitian τ]
  refine isUnit_cfc_of_forall_ne_zero hL.isHermitian fun μ hμ ↦ ?_
  obtain ⟨i, rfl⟩ := hL.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hμ
  rw [show -τ * hL.isHermitian.eigenvalues i = -(τ * hL.isHermitian.eigenvalues i) by ring]
  exact (one_sub_exp_neg_pos (mul_pos hτ (hL.eigenvalues_pos i))).ne'

/-- For positive-definite `L` and step size $\tau > 0$, the matrix $\tau \varphi_1(-\tau L)$ is
invertible (`IsUnit`). -/
theorem isUnit_tau_smul_phiSeries_one_neg {L : Matrix m m ℝ} (hL : L.PosDef) {τ : ℝ} (hτ : 0 < τ) :
    IsUnit (τ • NumericalAnalysis.phiSeries 1 (-τ • L)) := by
  rw [phiSeries_one_smul_eq_cfc hL.isHermitian (-τ), ← diagMatFun_eq_cfc hL.isHermitian,
    ← diagMatFun_smul (isDiagonalizable_of_isHermitian hL.isHermitian),
    diagMatFun_eq_cfc hL.isHermitian]
  exact isUnit_cfc_of_forall_ne_zero hL.isHermitian fun μ _ ↦ (mul_pos hτ (phi1Fun_pos _)).ne'

private lemma mul_tau_smul_phiSeries_one_neg (L : Matrix m m ℝ) (τ : ℝ) :
    L * (τ • NumericalAnalysis.phiSeries 1 (-τ • L)) = 1 - NormedSpace.exp (-τ • L) := by
  have hrec := matrix_mul_phiSeries_succ 0 (-τ • L)
  rw [matrix_phiSeries_zero] at hrec
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul] at hrec
  calc L * (τ • NumericalAnalysis.phiSeries 1 (-τ • L))
      = -((-τ • L) * NumericalAnalysis.phiSeries 1 (-τ • L)) := by
          rw [neg_smul, neg_mul, smul_mul_assoc, mul_smul_comm, neg_neg]
    _ = 1 - NormedSpace.exp (-τ • L) := by rw [hrec, neg_sub]

private lemma tau_smul_phiSeries_one_neg_mul (L : Matrix m m ℝ) (τ : ℝ) :
    (τ • NumericalAnalysis.phiSeries 1 (-τ • L)) * L = 1 - NormedSpace.exp (-τ • L) := by
  have hcomm : Commute (NumericalAnalysis.phiSeries 1 (-τ • L)) L :=
    matrix_commute_phiSeries 1 ((Commute.refl L).smul_left (-τ))
  rw [smul_mul_assoc, hcomm.eq, ← mul_smul_comm, mul_tau_smul_phiSeries_one_neg]

/-- Exact matrix inverse identity $[\tau \varphi_1(-\tau L)]^{-1} = (I - e^{-\tau L})^{-1} L$
for any positive-definite matrix `L` and step size $\tau > 0$. -/
theorem inv_tau_smul_phiSeries_one_neg_eq {L : Matrix m m ℝ} (hL : L.PosDef) {τ : ℝ} (hτ : 0 < τ) :
    (τ • NumericalAnalysis.phiSeries 1 (-τ • L))⁻¹ =
      (1 - NormedSpace.exp (-τ • L))⁻¹ * L := by
  set P : Matrix m m ℝ := τ • NumericalAnalysis.phiSeries 1 (-τ • L)
  set Q : Matrix m m ℝ := 1 - NormedSpace.exp (-τ • L)
  have hP_det := (Matrix.isUnit_iff_isUnit_det P).mp (isUnit_tau_smul_phiSeries_one_neg hL hτ)
  have hQ_det := (Matrix.isUnit_iff_isUnit_det Q).mp (isUnit_one_sub_exp_neg_smul hL hτ)
  have hmul : (Q⁻¹ * L) * P = 1 := by
    rw [Matrix.mul_assoc, mul_tau_smul_phiSeries_one_neg, Matrix.nonsing_inv_mul Q hQ_det]
  calc P⁻¹ = ((Q⁻¹ * L) * P) * P⁻¹ := by rw [hmul, one_mul]
    _ = Q⁻¹ * L := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP_det, mul_one]

private lemma energyDissipOp_eq_cfc {L : Matrix m m ℝ} (hL : L.PosDef) {τ : ℝ} (hτ : 0 < τ) :
    L - (1 - NormedSpace.exp (-τ • L))⁻¹ * L =
      cfc (fun μ ↦ μ - (1 - Real.exp (-τ * μ))⁻¹ * μ) L := by
  let hLh := hL.isHermitian
  set Q : Matrix m m ℝ := 1 - NormedSpace.exp (-τ • L)
  have hQ_det := (Matrix.isUnit_iff_isUnit_det Q).mp (isUnit_one_sub_exp_neg_smul hL hτ)
  let R : Matrix m m ℝ := hLh.cfc (fun μ ↦ (1 - Real.exp (-τ * μ))⁻¹)
  have hQR : Q * R = 1 := by
    rw [show Q = hLh.cfc (fun μ ↦ 1 - Real.exp (-τ * μ)) by
      rw [← hLh.cfc_eq]; exact one_sub_exp_neg_smul_eq_cfc hLh τ]
    dsimp only [R, Matrix.IsHermitian.cfc]; rw [← map_mul, Matrix.diagonal_mul_diagonal]
    have hdiag1 : Matrix.diagonal
        (fun i ↦ (RCLike.ofReal ∘ (fun μ ↦ 1 - Real.exp (-τ * μ)) ∘ hLh.eigenvalues) i *
          (RCLike.ofReal ∘ (fun μ ↦ (1 - Real.exp (-τ * μ))⁻¹) ∘ hLh.eigenvalues) i) =
        (1 : Matrix m m ℝ) := by
      ext i j; by_cases hij : i = j
      · subst hij
        simp [mul_inv_cancel₀ (one_sub_exp_neg_pos (mul_pos hτ (hL.eigenvalues_pos i))).ne']
      · simp [hij]
    rw [hdiag1, map_one]
  have hQ_inv : Q⁻¹ = R := by
    rw [← mul_one Q⁻¹, ← hQR, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hQ_det, one_mul]
  have hL_cfc : L = hLh.cfc id := by
    rw [← hLh.cfc_eq, ← diagMatFun_eq_cfc hLh, diagMatFun_id (isDiagonalizable_of_isHermitian hLh)]
  rw [hQ_inv, hLh.cfc_eq]; conv_lhs => rw [hL_cfc]
  dsimp only [R, Matrix.IsHermitian.cfc]; rw [← map_mul, ← map_sub, Matrix.diagonal_mul_diagonal]
  congr 1; ext i j; by_cases hij : i = j <;> simp [hij]

/-- Strict negative definiteness of $L - (I - e^{-\tau L})^{-1} L$ for positive-definite `L` and
$\tau > 0$: for every nonzero $v \in \mathbb{R}^m$,
$v^{\mathsf{T}} [L - (I - e^{-\tau L})^{-1} L] v < 0$. -/
theorem dotProduct_energyDissipOp_neg {L : Matrix m m ℝ} (hL : L.PosDef) {τ : ℝ} (hτ : 0 < τ)
    {v : m → ℝ} (hv : v ≠ 0) :
    v ⬝ᵥ ((L - (1 - NormedSpace.exp (-τ • L))⁻¹ * L) *ᵥ v) < 0 := by
  rw [energyDissipOp_eq_cfc hL hτ]
  refine dotProduct_cfc_neg hL.isHermitian (fun μ hμ ↦ ?_) hv
  obtain ⟨i, rfl⟩ := hL.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hμ
  have hscal := sub_inv_one_sub_exp_neg_mul_neg (mul_pos hτ (hL.eigenvalues_pos i))
  have hrew : hL.isHermitian.eigenvalues i -
      (1 - Real.exp (-τ * hL.isHermitian.eigenvalues i))⁻¹ * hL.isHermitian.eigenvalues i =
      τ⁻¹ * (τ * hL.isHermitian.eigenvalues i -
        (1 - Real.exp (-(τ * hL.isHermitian.eigenvalues i)))⁻¹ *
          (τ * hL.isHermitian.eigenvalues i)) := by field_simp [hτ.ne']
  rw [hrew]; exact mul_neg_of_pos_of_neg (inv_pos.mpr hτ) hscal

/-- Nonpositivity of $v^{\mathsf{T}} [L - (I - e^{-\tau L})^{-1} L] v \le 0$ for positive-definite
`L`, $\tau > 0$, and every $v \in \mathbb{R}^m$. -/
theorem dotProduct_energyDissipOp_nonpos {L : Matrix m m ℝ} (hL : L.PosDef) {τ : ℝ} (hτ : 0 < τ)
    (v : m → ℝ) : v ⬝ᵥ ((L - (1 - NormedSpace.exp (-τ • L))⁻¹ * L) *ᵥ v) ≤ 0 := by
  by_cases hv : v = 0
  · subst hv; simp
  · exact (dotProduct_energyDissipOp_neg hL hτ hv).le

/-- Exact exponential-integrator energy-step identity: for positive-definite `L` and $\tau > 0$,
if $u_1 = e^{-\tau L} u_0 + \tau \varphi_1(-\tau L) N$, then
$L u_1 - N = [L - (I - e^{-\tau L})^{-1} L] (u_1 - u_0)$. -/
theorem energy_step_identity {L : Matrix m m ℝ} (hL : L.PosDef) {τ : ℝ} (hτ : 0 < τ)
    {u0 u1 N : m → ℝ}
    (hu1 : u1 = NormedSpace.exp (-τ • L) *ᵥ u0 +
      τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ N)) :
    L *ᵥ u1 - N = (L - (1 - NormedSpace.exp (-τ • L))⁻¹ * L) *ᵥ (u1 - u0) := by
  set P : Matrix m m ℝ := τ • NumericalAnalysis.phiSeries 1 (-τ • L)
  set Q : Matrix m m ℝ := 1 - NormedSpace.exp (-τ • L)
  have hP_det := (Matrix.isUnit_iff_isUnit_det P).mp (isUnit_tau_smul_phiSeries_one_neg hL hτ)
  have hPL : NormedSpace.exp (-τ • L) - 1 = -(P * L) := by
    dsimp only [P]; rw [tau_smul_phiSeries_one_neg_mul, neg_sub]
  have hdiff : u1 - u0 = P *ᵥ (N - L *ᵥ u0) := by
    calc u1 - u0
        = (NormedSpace.exp (-τ • L) - 1) *ᵥ u0 + P *ᵥ N := by
            rw [hu1, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.smul_mulVec]; abel
      _ = P *ᵥ (N - L *ᵥ u0) := by
            rw [hPL, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]; abel
  have hinv_apply : (Q⁻¹ * L) *ᵥ (u1 - u0) = N - L *ᵥ u0 := by
    rw [← inv_tau_smul_phiSeries_one_neg_eq hL hτ, hdiff, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul P hP_det, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, hinv_apply, Matrix.mulVec_sub]; abel

private lemma nonneg_of_mem_spectrum_of_posSemidef {L : Matrix m m ℝ} (hL : L.PosSemidef)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ L) : 0 ≤ μ := by
  obtain ⟨i, rfl⟩ := hL.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hμ
  exact hL.eigenvalues_nonneg i

/-- Contraction bound $\|e^{-\tau L}\|_2 \le 1$ for positive-semidefinite `L` and $\tau \ge 0$. -/
theorem l2_opNorm_exp_neg_smul_le_one {L : Matrix m m ℝ} (hL : L.PosSemidef) {τ : ℝ} (hτ : 0 ≤ τ) :
    open scoped Matrix.Norms.L2Operator in ‖NormedSpace.exp (-τ • L)‖ ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [exp_smul_eq_cfc hL.isHermitian (-τ)]
  refine l2_opNorm_cfc_le hL.isHermitian zero_le_one fun μ hμ ↦ ?_
  have hμ0 : 0 ≤ μ := nonneg_of_mem_spectrum_of_posSemidef hL hμ
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith

/-- Bound $\|I - e^{-\tau L}\|_2 \le \tau M$ for positive-semidefinite `L` with
$\sigma_{\mathbb{R}}(L) \subseteq (-\infty, M]$ ($M \ge 0$) and $\tau \ge 0$. -/
theorem l2_opNorm_one_sub_exp_neg_smul_le {L : Matrix m m ℝ} (hL : L.PosSemidef) {M : ℝ}
    (hM : 0 ≤ M) (hspec : ∀ μ ∈ spectrum ℝ L, μ ≤ M) {τ : ℝ} (hτ : 0 ≤ τ) :
    open scoped Matrix.Norms.L2Operator in ‖1 - NormedSpace.exp (-τ • L)‖ ≤ τ * M := by
  open scoped Matrix.Norms.L2Operator in
  rw [one_sub_exp_neg_smul_eq_cfc hL.isHermitian τ]
  refine l2_opNorm_cfc_le hL.isHermitian (mul_nonneg hτ hM) fun μ hμ ↦ ?_
  have hμ0 : 0 ≤ μ := nonneg_of_mem_spectrum_of_posSemidef hL hμ
  have hμM : μ ≤ M := hspec μ hμ
  have hexp_le1 : Real.exp (-τ * μ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_ge : -τ * μ + 1 ≤ Real.exp (-τ * μ) := Real.add_one_le_exp (-τ * μ)
  rw [abs_of_nonneg (sub_nonneg.mpr hexp_le1)]; nlinarith

/-- Bound $\|e^{-\tau L} - I\|_2 \le \tau M$ for positive-semidefinite `L` with
$\sigma_{\mathbb{R}}(L) \subseteq (-\infty, M]$ ($M \ge 0$) and $\tau \ge 0$. -/
theorem l2_opNorm_exp_neg_smul_sub_one_le {L : Matrix m m ℝ} (hL : L.PosSemidef) {M : ℝ}
    (hM : 0 ≤ M) (hspec : ∀ μ ∈ spectrum ℝ L, μ ≤ M) {τ : ℝ} (hτ : 0 ≤ τ) :
    open scoped Matrix.Norms.L2Operator in ‖NormedSpace.exp (-τ • L) - 1‖ ≤ τ * M := by
  open scoped Matrix.Norms.L2Operator in
  rw [norm_sub_rev]; exact l2_opNorm_one_sub_exp_neg_smul_le hL hM hspec hτ

/-- Uniform bound $\|I - e^{-\tau L}\|_2 \le 2$ for positive-semidefinite `L` and $\tau \ge 0$. -/
theorem l2_opNorm_one_sub_exp_neg_smul_le_two {L : Matrix m m ℝ} (hL : L.PosSemidef) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    open scoped Matrix.Norms.L2Operator in ‖1 - NormedSpace.exp (-τ • L)‖ ≤ 2 := by
  open scoped Matrix.Norms.L2Operator in
  rw [one_sub_exp_neg_smul_eq_cfc hL.isHermitian τ]
  refine l2_opNorm_cfc_le hL.isHermitian (by norm_num) fun μ hμ ↦ ?_
  have hμ0 : 0 ≤ μ := nonneg_of_mem_spectrum_of_posSemidef hL hμ
  have hexp_le1 : Real.exp (-τ * μ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_pos : 0 < Real.exp (-τ * μ) := Real.exp_pos _
  rw [abs_of_nonneg (sub_nonneg.mpr hexp_le1)]; linarith

/-- Uniform bound $\|e^{-\tau L} - I\|_2 \le 2$ for positive-semidefinite `L` and $\tau \ge 0$. -/
theorem l2_opNorm_exp_neg_smul_sub_one_le_two {L : Matrix m m ℝ} (hL : L.PosSemidef) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    open scoped Matrix.Norms.L2Operator in ‖NormedSpace.exp (-τ • L) - 1‖ ≤ 2 := by
  open scoped Matrix.Norms.L2Operator in
  rw [norm_sub_rev]; exact l2_opNorm_one_sub_exp_neg_smul_le_two hL hτ

/-- Uniform bound $\|\varphi_1(-\tau L)\|_2 \le 1$ for positive-semidefinite `L` and $\tau \ge 0$.
-/
theorem l2_opNorm_phiSeries_one_neg_smul_le_one {L : Matrix m m ℝ} (hL : L.PosSemidef) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    open scoped Matrix.Norms.L2Operator in ‖NumericalAnalysis.phiSeries 1 (-τ • L)‖ ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [phiSeries_one_smul_eq_cfc hL.isHermitian (-τ)]
  refine l2_opNorm_cfc_le hL.isHermitian zero_le_one fun μ hμ ↦ ?_
  have ha : 0 ≤ τ * μ := mul_nonneg hτ (nonneg_of_mem_spectrum_of_posSemidef hL hμ)
  rw [show -τ * μ = -(τ * μ) by ring, abs_of_pos (phi1Fun_pos _)]
  rcases eq_or_lt_of_le ha with h0 | hpos
  · rw [← h0, neg_zero, phi1Fun_zero]
  · exact (phi1Fun_neg_bounds hpos).2.le

/-- Uniform bound $\|(I + \tau L)\varphi_1(-\tau L)\|_2 \le 2$ for positive-semidefinite `L` and
$\tau \ge 0$. -/
theorem l2_opNorm_one_add_smul_mul_phiSeries_one_le_two {L : Matrix m m ℝ} (hL : L.PosSemidef)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    open scoped Matrix.Norms.L2Operator in
      ‖(1 + τ • L) * NumericalAnalysis.phiSeries 1 (-τ • L)‖ ≤ 2 := by
  open scoped Matrix.Norms.L2Operator in
  rw [one_add_smul_mul_phiSeries_one_eq_cfc hL.isHermitian τ]
  refine l2_opNorm_cfc_le hL.isHermitian (by norm_num) fun μ hμ ↦ ?_
  have ha : 0 ≤ τ * μ := mul_nonneg hτ (nonneg_of_mem_spectrum_of_posSemidef hL hμ)
  rw [show -τ * μ = -(τ * μ) by ring, abs_of_pos (mul_pos (by linarith) (phi1Fun_pos _))]
  rcases eq_or_lt_of_le ha with h0 | hpos
  · rw [← h0, neg_zero, phi1Fun_zero]; norm_num
  · exact (one_add_mul_phi1Fun_neg_bounds hpos).2.le

/-- Bound $\|I + \tau L\|_2 \le 1 + \tau M$ for positive-semidefinite `L` with
$\sigma_{\mathbb{R}}(L) \subseteq (-\infty, M]$ ($M \ge 0$) and $\tau \ge 0$. -/
theorem l2_opNorm_one_add_smul_le {L : Matrix m m ℝ} (hL : L.PosSemidef) {M : ℝ}
    (hM : 0 ≤ M) (hspec : ∀ μ ∈ spectrum ℝ L, μ ≤ M) {τ : ℝ} (hτ : 0 ≤ τ) :
    open scoped Matrix.Norms.L2Operator in ‖1 + τ • L‖ ≤ 1 + τ * M := by
  open scoped Matrix.Norms.L2Operator in
  rw [one_add_smul_eq_cfc hL.isHermitian τ]
  refine l2_opNorm_cfc_le hL.isHermitian (by positivity) fun μ hμ ↦ ?_
  have hμ0 : 0 ≤ μ := nonneg_of_mem_spectrum_of_posSemidef hL hμ
  have hμM : μ ≤ M := hspec μ hμ
  rw [abs_of_nonneg (by nlinarith)]; nlinarith

/-- Squared Euclidean bound $(A v) \cdot (A v) \le \|A\|_2^2 (v \cdot v)$ for square real `A`. -/
theorem dotProduct_mulVec_self_le_sq_l2_opNorm (A : Matrix m m ℝ) (v : m → ℝ) :
    open scoped Matrix.Norms.L2Operator in (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ ‖A‖ ^ 2 * (v ⬝ᵥ v) := by
  open scoped Matrix.Norms.L2Operator in
  let x : EuclideanSpace ℝ m := WithLp.toLp 2 v
  have hsq : ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ x)‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec x) 2
  have hlhs : ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ x)‖ ^ 2 = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq, x]
  have hrhs : ‖x‖ ^ 2 = v ⬝ᵥ v := by rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq, x]
  rwa [mul_pow, hlhs, hrhs] at hsq

/-- Euclidean norm bound $\sqrt{(A v) \cdot (A v)} \le \|A\|_2 \sqrt{v \cdot v}$. -/
theorem sqrt_dotProduct_mulVec_self_le_l2_opNorm (A : Matrix m m ℝ) (v : m → ℝ) :
    open scoped Matrix.Norms.L2Operator in
      Real.sqrt ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) ≤ ‖A‖ * Real.sqrt (v ⬝ᵥ v) := by
  open scoped Matrix.Norms.L2Operator in
  rw [← Real.sqrt_sq (norm_nonneg A), ← Real.sqrt_mul (sq_nonneg ‖A‖)]
  exact Real.sqrt_le_sqrt (dotProduct_mulVec_self_le_sq_l2_opNorm A v)

end SpectralBounds

end Papers.arxiv_2203_04532
