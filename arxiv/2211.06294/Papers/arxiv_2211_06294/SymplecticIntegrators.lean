module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein Nassar, Andrew N. Norris, Guoliang
   Huang, "Waves over a periodic progressive modulation: A python tutorial", arXiv:2211.06294,
   https://arxiv.org/abs/2211.06294. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import PaperLib.NumericalAnalysis.TimeIntegration.GaussCollocation
public import Papers.arxiv_2211_06294.ModulatedChain

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.ShiftedLegendre

/-!
# Chain Hamiltonian and Symplectic Time Integrators

This module formalizes Newton's constant-parameter spring-mass chain equation from Section 1
(line 91) and the Hamiltonian structure, symplectic Euler discretization, and 6th-order
Gauss–Legendre implicit Runge–Kutta integrator `GL6` from Section 3.2 (lines 316--360) of
Nassar, Norris, and Huang (`main.tex`, `arXiv:2211.06294v1`),
proved under standard Lean axioms:

1. **Newton's 1686 constant-parameter chain equation and chain Hamiltonian**:
   second-order finite-difference acceleration law `m₀ üₙ = k₀ (u_{n+1} - 2 uₙ + u_{n-1})`,
   potential energy `chainPotential`, kinetic energy `chainKinetic`, total Hamiltonian
   `chainHamiltonian`, Fréchet derivatives and canonical symplectic representation
   `chainMatrix m k *ᵥ [u; p] = (-J) *ᵥ [∇_u H; ∇_p H]`, autonomous energy conservation, and
   constant-mass separability `H(t, u, p) = V(t, u) + T(p)`.
2. **Symplectic Euler discretization**:
   semi-implicit step map `symplecticEulerStep`, `2N × 2N` step transition matrix
   `symplecticEulerMatrix`, step-to-matrix equivalence, symplectic shear factorization,
   unconditional exact membership in `Matrix.symplecticGroup` and unit determinant for every step
   size `h`, multi-step discrete monodromy product `symplecticEulerApprox`, first-order
   consistency (`=o[𝓝 0] h`), and `N = 2` order-1 sharpness (failure of 2nd-order Taylor match).
3. **6th-order Gauss–Legendre implicit Runge–Kutta method (`GL6`)**:
   explicit `3`-stage Butcher tableau `gl6Tableau`, full implicitness (`¬ IsDiagonallyImplicit`
   and `¬ IsExplicit`), node consistency, exact Burrage–Butcher symplecticity
   (`IsSymplecticTableau`), algebraic stability, `A`-stability, identification
   `gl6Tableau = ButcherTableau.gaussCollocation 2`, stage order `3` and quadrature order `6`
   (`HasQuadratureOrder 6`), classical order `3`, unconditional preservation of
   `canonicalSymplecticForm N` on modulated and autonomous chain Runge–Kutta steps, and concrete
   `N = 2` non-vacuity witnesses on `(witnessModMass, witnessModStiff)`.

## Main declarations

* `Papers.arxiv_2211_06294.hasDerivAt_deriv_const_isChainSol`,
  `Papers.arxiv_2211_06294.mul_deriv_deriv_const_isChainSol`.
* `Papers.arxiv_2211_06294.chainPotential`, `Papers.arxiv_2211_06294.chainKinetic`,
  `Papers.arxiv_2211_06294.chainHamiltonian`,
  `Papers.arxiv_2211_06294.hasFDerivAt_chainHamiltonian_left`,
  `Papers.arxiv_2211_06294.hasFDerivAt_chainHamiltonian_right`,
  `Papers.arxiv_2211_06294.chainMatrix_mulVec_eq_neg_J_mulVec_grad`,
  `Papers.arxiv_2211_06294.canonicalSymplecticForm_chainMatrix_mulVec`,
  `Papers.arxiv_2211_06294.hasDerivAt_chainHamiltonian_zero`,
  `Papers.arxiv_2211_06294.chainHamiltonian_eq_initial`,
  `Papers.arxiv_2211_06294.chainHamiltonian_const_mass`.
* `Papers.arxiv_2211_06294.symplecticEulerStep`,
  `Papers.arxiv_2211_06294.symplecticEulerMatrix`,
  `Papers.arxiv_2211_06294.sumElim_symplecticEulerStep`,
  `Papers.arxiv_2211_06294.symplecticEulerMatrix_eq_mul_shears`,
  `Papers.arxiv_2211_06294.symplecticEulerMatrix_mem_symplecticGroup`,
  `Papers.arxiv_2211_06294.symplecticEulerApprox`,
  `Papers.arxiv_2211_06294.symplecticEulerApprox_mem_symplecticGroup`,
  `Papers.arxiv_2211_06294.hasDerivAt_symplecticEulerMatrix_zero`,
  `Papers.arxiv_2211_06294.symplecticEulerMatrix_sub_chainFund_isLittleO`,
  `Papers.arxiv_2211_06294.symplecticEulerMatrix_quadCoeff_ne_half_chainMatrix_sq`.
* `Papers.arxiv_2211_06294.gl6Tableau`,
  `Papers.arxiv_2211_06294.gl6Tableau_not_isDiagonallyImplicit`,
  `Papers.arxiv_2211_06294.gl6Tableau_isSymplecticTableau`,
  `Papers.arxiv_2211_06294.gl6Tableau_isAlgebraicallyStable`,
  `Papers.arxiv_2211_06294.gl6Tableau_isAStable`,
  `Papers.arxiv_2211_06294.gl6Tableau_eq_gaussCollocation`,
  `Papers.arxiv_2211_06294.gl6Tableau_hasStageOrder`,
  `Papers.arxiv_2211_06294.gl6Tableau_hasQuadratureOrder`,
  `Papers.arxiv_2211_06294.gl6Tableau_canonicalSymplecticForm_stageOutNonauto`,
  `Papers.arxiv_2211_06294.gl6Tableau_canonicalSymplecticForm_stageOut`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.06294v1`):

* Section 1 (lines 90--93): `hasDerivAt_deriv_const_isChainSol`,
  `mul_deriv_deriv_const_isChainSol`.
* Section 3.2 (lines 316--334): `symplecticEulerStep`, `symplecticEulerMatrix`,
  `sumElim_symplecticEulerStep`, `symplecticEulerMatrix_eq_mul_shears`,
  `symplecticEulerMatrix_mem_symplecticGroup`, `det_symplecticEulerMatrix`,
  `symplecticEulerApprox`, `symplecticEulerApprox_mem_symplecticGroup`,
  `det_symplecticEulerApprox`, `hasDerivAt_symplecticEulerMatrix_zero`,
  `symplecticEulerMatrix_sub_chainFund_isLittleO`,
  `symplecticEulerMatrix_quadCoeff_ne_half_chainMatrix_sq`.
* Section 3.2 (lines 334--338): `chainPotential`, `chainKinetic`, `chainHamiltonian`,
  `hasFDerivAt_chainHamiltonian_left`, `hasFDerivAt_chainHamiltonian_right`,
  `chainMatrix_mulVec_eq_neg_J_mulVec_grad`, `canonicalSymplecticForm_chainMatrix_mulVec`,
  `hasDerivAt_chainHamiltonian_zero`, `chainHamiltonian_eq_initial`,
  `chainHamiltonian_const_mass`.
* Section 3.2 (lines 340--360): `gl6Tableau`, `gl6Tableau_not_isDiagonallyImplicit`,
  `gl6Tableau_not_isExplicit`, `gl6Tableau_isNodeConsistent`, `gl6Tableau_isSymplecticTableau`,
  `gl6Tableau_isAlgebraicallyStable`, `gl6Tableau_isAStable`, `gl6Tableau_eq_gaussCollocation`,
  `gl6Tableau_hasStageOrder`, `gl6Tableau_hasQuadratureOrder`, `gl6Tableau_isOrderThree`,
  `gl6Tableau_canonicalSymplecticForm_stageOutNonauto`,
  `gl6Tableau_canonicalSymplecticForm_stageOut`,
  `gl6Tableau_transitionMatrix_mem_symplecticGroup`,
  `witnessMod_symplecticEulerApprox_mem_symplecticGroup`,
  `witnessMod_exists_pos_gl6Tableau_symplecticGroup`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2211_06294

open Filter Topology
open scoped Matrix Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### Unmodulated Second-Order Chain Equation and Chain Hamiltonian -/

section ChainHamiltonian
variable {N : ℕ}

/-- **Constant-parameter second-order nodal acceleration**: for a spring-mass chain with nonzero
constant mass `m₀` and constant stiffness `k₀`, every solution `(u, p)` of `IsChainSol` is twice
differentiable in time with nodal acceleration `(k₀ / m₀) * (u_{n+1} - 2 uₙ + u_{n-1})`. -/
theorem hasDerivAt_deriv_const_isChainSol [NeZero N] {m₀ : ℝ} (hm₀ : m₀ ≠ 0) (k₀ : ℝ)
    {u p : ℝ → Fin N → ℝ} (hsol : IsChainSol (fun _ _ ↦ m₀) (fun _ _ ↦ k₀) u p)
    (t : ℝ) (n : Fin N) :
    HasDerivAt (fun s ↦ deriv (fun τ ↦ u τ n) s)
      (k₀ * (u t (n + 1) - 2 * u t n + u t (n - 1)) / m₀) t := by
  have hsol' := (isChainSol_iff _ _ u p).1 hsol
  have hfirst : (fun s ↦ deriv (fun τ ↦ u τ n) s) = fun s ↦ p s n / m₀ :=
    funext fun s ↦ (hsol' s n).1.deriv
  rw [hfirst]
  refine ((hsol' t n).2.div_const m₀).congr_deriv ?_
  field_simp [hm₀]
  ring

/-- **Newton's constant-parameter spring-mass chain equation**: for constant `m₀ ≠ 0` and
constant `k₀`, any solution `(u, p)` of `IsChainSol` satisfies
`m₀ * üₙ(t) = k₀ * (u_{n+1}(t) - 2 uₙ(t) + u_{n-1}(t))`. -/
theorem mul_deriv_deriv_const_isChainSol [NeZero N] {m₀ : ℝ} (hm₀ : m₀ ≠ 0) (k₀ : ℝ)
    {u p : ℝ → Fin N → ℝ} (hsol : IsChainSol (fun _ _ ↦ m₀) (fun _ _ ↦ k₀) u p)
    (t : ℝ) (n : Fin N) :
    m₀ * deriv (fun s ↦ deriv (fun τ ↦ u τ n) s) t =
      k₀ * (u t (n + 1) - 2 * u t n + u t (n - 1)) := by
  rw [(hasDerivAt_deriv_const_isChainSol hm₀ k₀ hsol t n).deriv, mul_div_cancel₀ _ hm₀]

/-- Elastic potential energy `V(k, u) = (1 / 2) uᵀ K u` of the periodic spring-mass chain. -/
noncomputable def chainPotential [NeZero N] (k u : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (u ⬝ᵥ (stiffMatrix k *ᵥ u))

theorem chainPotential_def [NeZero N] :
    chainPotential (N := N) = fun k u ↦ (1 / 2 : ℝ) * (u ⬝ᵥ (stiffMatrix k *ᵥ u)) := by rfl

@[simp, grind =] theorem chainPotential_apply [NeZero N] (k u : Fin N → ℝ) :
    chainPotential k u = (1 / 2 : ℝ) * (u ⬝ᵥ (stiffMatrix k *ᵥ u)) := by rfl

/-- Sum-of-squares expansion `V(k, u) = (1 / 2) ∑ i, k i * (u (i + 1) - u i) ^ 2`. -/
theorem chainPotential_eq_sum [NeZero N] (k u : Fin N → ℝ) :
    chainPotential k u = (1 / 2 : ℝ) * ∑ i : Fin N, k i * (u (i + 1) - u i) ^ 2 := by
  rw [chainPotential_apply, dotProduct_stiffMatrix_mulVec]

/-- Nonnegativity of `chainPotential` for nonnegative spring stiffnesses. -/
theorem chainPotential_nonneg [NeZero N] {k : Fin N → ℝ} (hk : ∀ i, 0 ≤ k i) (u : Fin N → ℝ) :
    0 ≤ chainPotential k u := by
  rw [chainPotential_eq_sum]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hk i) (sq_nonneg _))

/-- Kinetic energy `T(m, p) = (1 / 2) pᵀ M⁻¹ p` of the spring-mass chain. -/
noncomputable def chainKinetic (m p : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (p ⬝ᵥ ((massMatrix m)⁻¹ *ᵥ p))

theorem chainKinetic_def :
    chainKinetic (N := N) = fun m p ↦ (1 / 2 : ℝ) * (p ⬝ᵥ ((massMatrix m)⁻¹ *ᵥ p)) := by rfl

@[simp, grind =] theorem chainKinetic_apply (m p : Fin N → ℝ) :
    chainKinetic m p = (1 / 2 : ℝ) * (p ⬝ᵥ ((massMatrix m)⁻¹ *ᵥ p)) := by rfl

/-- Nodal momentum-square expansion `T(m, p) = (1 / 2) ∑ i, p i ^ 2 / m i` when `∀ i, m i ≠ 0`. -/
theorem chainKinetic_eq_sum {m : Fin N → ℝ} (hm : ∀ i, m i ≠ 0) (p : Fin N → ℝ) :
    chainKinetic m p = (1 / 2 : ℝ) * ∑ i : Fin N, p i ^ 2 / m i := by
  rw [chainKinetic_apply, massMatrix_inv_eq_diagonal hm]
  congr 1
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Total Hamiltonian `H(m, k, u, p) = V(k, u) + T(m, p)` of the spring-mass chain. -/
noncomputable def chainHamiltonian [NeZero N] (m k u p : Fin N → ℝ) : ℝ :=
  chainPotential k u + chainKinetic m p

theorem chainHamiltonian_def [NeZero N] :
    chainHamiltonian (N := N) = fun m k u p ↦ chainPotential k u + chainKinetic m p := by rfl

@[simp, grind =] theorem chainHamiltonian_apply [NeZero N] (m k u p : Fin N → ℝ) :
    chainHamiltonian m k u p = chainPotential k u + chainKinetic m p := by rfl

/-- Continuous linear covector `v ↦ w ⬝ᵥ v` on `Fin N → ℝ`. -/
noncomputable def dotCovector (w : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin N, w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i

theorem dotCovector_def (w : Fin N → ℝ) :
    dotCovector w =
      ∑ i : Fin N, w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i := by rfl

@[simp, grind =] theorem dotCovector_apply (w v : Fin N → ℝ) :
    dotCovector w v = w ⬝ᵥ v := by
  simp [dotCovector_def, dotProduct]

private theorem hasFDerivAt_half_quadForm {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.IsSymm)
    (x : Fin N → ℝ) :
    HasFDerivAt (fun y : Fin N → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (S *ᵥ y)))
      (dotCovector (S *ᵥ x)) x := by
  let P : Fin N → (Fin N → ℝ) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i
  have hexp : (fun y : Fin N → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (S *ᵥ y))) =
      fun y ↦ (1 / 2 : ℝ) * ∑ i : Fin N, y i * ∑ j : Fin N, S i j * y j := by
    ext y; simp [dotProduct, Matrix.mulVec]
  rw [hexp]
  have hrow : ∀ i : Fin N,
      HasFDerivAt (fun y : Fin N → ℝ ↦ ∑ j : Fin N, S i j * y j)
        (∑ j : Fin N, S i j • P j) x := fun i ↦
    HasFDerivAt.fun_sum fun j _ ↦ ((P j).hasFDerivAt).const_mul (S i j)
  have hprod : HasFDerivAt (fun y : Fin N → ℝ ↦ ∑ i : Fin N, y i * ∑ j : Fin N, S i j * y j)
      (∑ i : Fin N, (x i • (∑ j : Fin N, S i j • P j) + (∑ j : Fin N, S i j * x j) • P i)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ ((P i).hasFDerivAt).mul (hrow i)
  refine (hprod.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, add_apply, P, ContinuousLinearMap.proj_apply,
    dotCovector_apply, smul_eq_mul]
  have hsym : (∑ i : Fin N, x i * ∑ j : Fin N, S i j * v j) = (S *ᵥ x) ⬝ᵥ v := by
    calc (∑ i : Fin N, x i * ∑ j : Fin N, S i j * v j)
        = x ⬝ᵥ (S *ᵥ v) := by simp [dotProduct, Matrix.mulVec]
      _ = (Sᵀ *ᵥ x) ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = (S *ᵥ x) ⬝ᵥ v := by rw [hS.eq]
  have hlhs : (∑ i : Fin N, (x i * (∑ j : Fin N, S i j * v j) +
        (∑ j : Fin N, S i j * x j) * v i)) =
      (S *ᵥ x) ⬝ᵥ v + (S *ᵥ x) ⬝ᵥ v := by
    rw [Finset.sum_add_distrib, hsym]
    congr 1
  rw [hlhs]
  ring

/-- Fréchet derivative of `chainPotential k` at `u` is `dotCovector (stiffMatrix k *ᵥ u)`. -/
theorem hasFDerivAt_chainPotential [NeZero N] (k u : Fin N → ℝ) :
    HasFDerivAt (chainPotential k) (dotCovector (stiffMatrix k *ᵥ u)) u :=
  hasFDerivAt_half_quadForm (isSymm_stiffMatrix k) u

/-- Fréchet derivative of `chainKinetic m` at `p` is `dotCovector ((massMatrix m)⁻¹ *ᵥ p)`. -/
theorem hasFDerivAt_chainKinetic (m p : Fin N → ℝ) :
    HasFDerivAt (chainKinetic m) (dotCovector ((massMatrix m)⁻¹ *ᵥ p)) p := by
  have hsym : (massMatrix m)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_massMatrix m).eq]
  exact hasFDerivAt_half_quadForm hsym p

/-- Partial Fréchet derivative of `chainHamiltonian` with respect to displacement `u`. -/
theorem hasFDerivAt_chainHamiltonian_left [NeZero N] (m k u p : Fin N → ℝ) :
    HasFDerivAt (fun u' ↦ chainHamiltonian m k u' p) (dotCovector (stiffMatrix k *ᵥ u)) u := by
  have hEq : (fun u' ↦ chainHamiltonian m k u' p) =
      chainPotential k + fun _ ↦ chainKinetic m p := by
    ext u'; simp [Pi.add_apply]
  rw [hEq, ← add_zero (dotCovector (stiffMatrix k *ᵥ u))]
  exact (hasFDerivAt_chainPotential k u).add (hasFDerivAt_const (chainKinetic m p) u)

/-- Partial Fréchet derivative of `chainHamiltonian` with respect to momentum `p`. -/
theorem hasFDerivAt_chainHamiltonian_right [NeZero N] (m k u p : Fin N → ℝ) :
    HasFDerivAt (fun p' ↦ chainHamiltonian m k u p')
      (dotCovector ((massMatrix m)⁻¹ *ᵥ p)) p := by
  have hEq : (fun p' ↦ chainHamiltonian m k u p') =
      (fun _ ↦ chainPotential k u) + chainKinetic m := by
    ext p'; simp [Pi.add_apply]
  rw [hEq, ← zero_add (dotCovector ((massMatrix m)⁻¹ *ᵥ p))]
  exact (hasFDerivAt_const (chainPotential k u) p).add (hasFDerivAt_chainKinetic m p)

/-- **Canonical Hamiltonian vector-field identity**: the linear chain generator applied to
`[u; p]` equals `(Matrix.J (Fin N) ℝ)ᵀ *ᵥ [K u; M⁻¹ p] = (-Matrix.J (Fin N) ℝ) *ᵥ [K u; M⁻¹ p]`,
matching Hamilton's canonical equations `u̇ = ∂H/∂p`, `ṗ = -∂H/∂u`. -/
theorem chainMatrix_mulVec_eq_neg_J_mulVec_grad [NeZero N] (m k u p : Fin N → ℝ) :
    chainMatrix m k *ᵥ Sum.elim u p =
      (-Matrix.J (Fin N) ℝ) *ᵥ Sum.elim (stiffMatrix k *ᵥ u) ((massMatrix m)⁻¹ *ᵥ p) := by
  have helim1 : ∀ (a b : Fin N → ℝ), Sum.elim a b ∘ Sum.inl = a := fun _ _ ↦ rfl
  have helim2 : ∀ (a b : Fin N → ℝ), Sum.elim a b ∘ Sum.inr = b := fun _ _ ↦ rfl
  rw [chainMatrix_eq_fromBlocks, Matrix.J, Matrix.neg_mulVec, Matrix.fromBlocks_mulVec,
    Matrix.fromBlocks_mulVec, helim1, helim2, helim1, helim2]
  ext x; rcases x with i | i <;> simp [Matrix.neg_mulVec]

/-- Symplectic pairing of `chainMatrix m k *ᵥ [u; p]` with `[δu; δp]` reproduces the directional
derivative `∇_u H ⬝ᵥ δu + ∇_p H ⬝ᵥ δp` of `chainHamiltonian`. -/
theorem canonicalSymplecticForm_chainMatrix_mulVec [NeZero N] (m k u p du dp : Fin N → ℝ) :
    canonicalSymplecticForm N (Sum.elim du dp) (chainMatrix m k *ᵥ Sum.elim u p) =
      dotCovector (stiffMatrix k *ᵥ u) du + dotCovector ((massMatrix m)⁻¹ *ᵥ p) dp := by
  rw [canonicalSymplecticForm_apply, chainMatrix_mulVec_eq_neg_J_mulVec_grad, Matrix.neg_mulVec,
    Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.J_squared, Matrix.neg_mulVec, neg_neg,
    Matrix.one_mulVec, dotCovector_apply, dotCovector_apply]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_comm]

/-- **Autonomous energy conservation (derivative form)**: along any solution `(u, p)` of an
unmodulated chain (`m₀ i ≠ 0`), the time derivative of `chainHamiltonian m₀ k₀ (u t) (p t)` is
identically zero. -/
theorem hasDerivAt_chainHamiltonian_zero [NeZero N] {m₀ k₀ : Fin N → ℝ} (hm₀ : ∀ i, m₀ i ≠ 0)
    {u p : ℝ → Fin N → ℝ} (hsol : IsChainSol (fun _ ↦ m₀) (fun _ ↦ k₀) u p) (t : ℝ) :
    HasDerivAt (fun s ↦ chainHamiltonian m₀ k₀ (u s) (p s)) 0 t := by
  have hsol' := (isChainSol_iff _ _ u p).1 hsol
  have hu : HasDerivAt u ((massMatrix m₀)⁻¹ *ᵥ p t) t := by
    rw [hasDerivAt_pi]; intro i
    simpa [massMatrix_inv_eq_diagonal hm₀, Matrix.mulVec_diagonal, div_eq_inv_mul] using
      (hsol' t i).1
  have hp : HasDerivAt p (-(stiffMatrix k₀ *ᵥ u t)) t := by
    rw [hasDerivAt_pi]; intro i
    refine (hsol' t i).2.congr_deriv ?_
    rw [Pi.neg_apply, stiffMatrix_mulVec_apply]; ring
  have hV : HasDerivAt (chainPotential k₀ ∘ u)
      ((stiffMatrix k₀ *ᵥ u t) ⬝ᵥ ((massMatrix m₀)⁻¹ *ᵥ p t)) t := by
    rw [← dotCovector_apply]
    exact (hasFDerivAt_chainPotential k₀ (u t)).comp_hasDerivAt t hu
  have hT : HasDerivAt (chainKinetic m₀ ∘ p)
      (((massMatrix m₀)⁻¹ *ᵥ p t) ⬝ᵥ (-(stiffMatrix k₀ *ᵥ u t))) t := by
    rw [← dotCovector_apply]
    exact (hasFDerivAt_chainKinetic m₀ (p t)).comp_hasDerivAt t hp
  have hEq : (fun s ↦ chainHamiltonian m₀ k₀ (u s) (p s)) =
      (chainPotential k₀ ∘ u) + (chainKinetic m₀ ∘ p) := by
    ext s; simp [Pi.add_apply]
  rw [hEq]
  refine (hV.add hT).congr_deriv ?_
  rw [dotProduct_neg, dotProduct_comm ((massMatrix m₀)⁻¹ *ᵥ p t), add_neg_cancel]

/-- **Autonomous energy conservation**: `chainHamiltonian m₀ k₀ (u t) (p t)` is constant in time
along every solution of the time-independent chain ODEs. -/
theorem chainHamiltonian_eq_initial [NeZero N] {m₀ k₀ : Fin N → ℝ} (hm₀ : ∀ i, m₀ i ≠ 0)
    {u p : ℝ → Fin N → ℝ} (hsol : IsChainSol (fun _ ↦ m₀) (fun _ ↦ k₀) u p) (t : ℝ) :
    chainHamiltonian m₀ k₀ (u t) (p t) = chainHamiltonian m₀ k₀ (u 0) (p 0) := by
  have hd := fun s ↦ hasDerivAt_chainHamiltonian_zero hm₀ hsol s
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- **Constant-mass Hamiltonian separability**: when the mass profile `m(t) = m₀` is
time-independent, `chainHamiltonian (m t) (k t) u p` separates into time-dependent potential
energy `chainPotential (k t) u` plus time-independent kinetic energy `chainKinetic m₀ p`. -/
theorem chainHamiltonian_const_mass [NeZero N] {m k : ℝ → Fin N → ℝ} {m₀ : Fin N → ℝ}
    (hm : ∀ t, m t = m₀) (t : ℝ) (u p : Fin N → ℝ) :
    chainHamiltonian (m t) (k t) u p = chainPotential (k t) u + chainKinetic m₀ p := by
  rw [chainHamiltonian_apply, hm t]

end ChainHamiltonian

/-! ### Symplectic Euler Discretization -/

section SymplecticEuler
variable {N : ℕ} [NeZero N]

/-- One step `(u, p) ↦ (u', p')` of the semi-implicit symplectic Euler integrator with step size
`h`: `u' = u + h • (M⁻¹ *ᵥ p)` followed by `p' = p - h • (K *ᵥ u')`. -/
noncomputable def symplecticEulerStep (m k : Fin N → ℝ) (h : ℝ)
    (u p : Fin N → ℝ) : (Fin N → ℝ) × (Fin N → ℝ) :=
  let u' := u + h • ((massMatrix m)⁻¹ *ᵥ p)
  (u', p - h • (stiffMatrix k *ᵥ u'))

theorem symplecticEulerStep_def (m k : Fin N → ℝ) (h : ℝ) :
    symplecticEulerStep m k h = fun u p ↦
      let u' := u + h • ((massMatrix m)⁻¹ *ᵥ p)
      (u', p - h • (stiffMatrix k *ᵥ u')) := by rfl

@[simp, grind =] theorem symplecticEulerStep_fst (m k : Fin N → ℝ) (h : ℝ) (u p : Fin N → ℝ) :
    (symplecticEulerStep m k h u p).1 = u + h • ((massMatrix m)⁻¹ *ᵥ p) := by rfl

@[simp, grind =] theorem symplecticEulerStep_snd (m k : Fin N → ℝ) (h : ℝ) (u p : Fin N → ℝ) :
    (symplecticEulerStep m k h u p).2 =
      p - h • (stiffMatrix k *ᵥ (u + h • ((massMatrix m)⁻¹ *ᵥ p))) := by rfl

/-- The `2N × 2N` block transition matrix `Φ_SE(m, k, h) = [[I, h M⁻¹], [-h K, I - h² K M⁻¹]]`
of one symplectic Euler step. -/
noncomputable def symplecticEulerMatrix (m k : Fin N → ℝ) (h : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 1 (h • (massMatrix m)⁻¹)
    (-(h • stiffMatrix k)) (1 - (h ^ 2) • (stiffMatrix k * (massMatrix m)⁻¹))

theorem symplecticEulerMatrix_def (m k : Fin N → ℝ) (h : ℝ) :
    symplecticEulerMatrix m k h =
      Matrix.fromBlocks 1 (h • (massMatrix m)⁻¹)
        (-(h • stiffMatrix k)) (1 - (h ^ 2) • (stiffMatrix k * (massMatrix m)⁻¹)) := by rfl

@[simp, grind =] theorem symplecticEulerMatrix_apply (m k : Fin N → ℝ) (h : ℝ)
    (i j : Fin N ⊕ Fin N) :
    symplecticEulerMatrix m k h i j =
      Matrix.fromBlocks 1 (h • (massMatrix m)⁻¹)
        (-(h • stiffMatrix k)) (1 - (h ^ 2) • (stiffMatrix k * (massMatrix m)⁻¹)) i j := by rfl

/-- **Step-to-matrix equivalence**: applying `symplecticEulerStep` to `(u, p)` coincides with
multiplying `Sum.elim u p` by `symplecticEulerMatrix m k h`. -/
theorem sumElim_symplecticEulerStep (m k : Fin N → ℝ) (h : ℝ) (u p : Fin N → ℝ) :
    Sum.elim (symplecticEulerStep m k h u p).1 (symplecticEulerStep m k h u p).2 =
      symplecticEulerMatrix m k h *ᵥ Sum.elim u p := by
  have helim1 : Sum.elim u p ∘ Sum.inl = u := rfl
  have helim2 : Sum.elim u p ∘ Sum.inr = p := rfl
  rw [symplecticEulerStep_fst, symplecticEulerStep_snd, symplecticEulerMatrix_def,
    Matrix.fromBlocks_mulVec, helim1, helim2]
  congr 1
  · simp [Matrix.one_mulVec, Matrix.smul_mulVec]
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_smul, ← sq, Matrix.neg_mulVec,
      Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_mulVec]
    abel

/-- **Symplectic shear factorization**: `symplecticEulerMatrix m k h` factors as the product of a
momentum-kick lower shear and a position-drift upper shear. -/
theorem symplecticEulerMatrix_eq_mul_shears (m k : Fin N → ℝ) (h : ℝ) :
    symplecticEulerMatrix m k h =
      Matrix.fromBlocks 1 0 (-(h • stiffMatrix k)) 1 *
        Matrix.fromBlocks 1 (h • (massMatrix m)⁻¹) 0 1 := by
  rw [symplecticEulerMatrix_def, Matrix.fromBlocks_multiply]
  congr 1 <;> simp [smul_smul, ← sq, sub_eq_neg_add]

omit [NeZero N] in
private theorem upperShear_mem_symplecticGroup {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsSymm) :
    Matrix.fromBlocks 1 B 0 1 ∈ Matrix.symplecticGroup (Fin N) ℝ := by
  rw [SymplecticGroup.mem_iff', Matrix.fromBlocks_transpose, Matrix.J,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [hB.eq]

omit [NeZero N] in
private theorem lowerShear_mem_symplecticGroup {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.IsSymm) :
    Matrix.fromBlocks 1 0 S 1 ∈ Matrix.symplecticGroup (Fin N) ℝ := by
  rw [SymplecticGroup.mem_iff', Matrix.fromBlocks_transpose, Matrix.J,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [hS.eq]

/-- **Unconditional exact symplecticity of symplectic Euler**: for every `m, k : Fin N → ℝ` and
every step size `h : ℝ`, `symplecticEulerMatrix m k h` belongs to `Matrix.symplecticGroup`. -/
theorem symplecticEulerMatrix_mem_symplecticGroup (m k : Fin N → ℝ) (h : ℝ) :
    symplecticEulerMatrix m k h ∈ Matrix.symplecticGroup (Fin N) ℝ := by
  rw [symplecticEulerMatrix_eq_mul_shears]
  refine mul_mem (lowerShear_mem_symplecticGroup ?_) (upperShear_mem_symplecticGroup ?_)
  · rw [Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_smul, (isSymm_stiffMatrix k).eq]
  · rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_nonsing_inv,
      (isSymm_massMatrix m).eq]

/-- Every symplectic Euler transition matrix has determinant `1`, regardless of step size `h`. -/
theorem det_symplecticEulerMatrix (m k : Fin N → ℝ) (h : ℝ) :
    (symplecticEulerMatrix m k h).det = 1 :=
  SymplecticGroup.det_eq_one (symplecticEulerMatrix_mem_symplecticGroup m k h)

/-- Multi-step symplectic Euler monodromy/propagator approximation on a time grid `t : ℕ → ℝ`,
satisfying `Φ^{(0)} = I` and `Φ^{(i + 1)} = Φ_SE(m(t_{i+1}), k(t_{i+1}), t_{i+1} - t_i) Φ^{(i)}`.
-/
noncomputable def symplecticEulerApprox (m k : ℝ → Fin N → ℝ) (t : ℕ → ℝ) :
    ℕ → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ
  | 0 => 1
  | i + 1 =>
      symplecticEulerMatrix (m (t (i + 1))) (k (t (i + 1))) (t (i + 1) - t i) *
        symplecticEulerApprox m k t i

@[simp, grind =] theorem symplecticEulerApprox_zero (m k : ℝ → Fin N → ℝ) (t : ℕ → ℝ) :
    symplecticEulerApprox m k t 0 = 1 := by rfl

@[simp, grind =] theorem symplecticEulerApprox_succ (m k : ℝ → Fin N → ℝ) (t : ℕ → ℝ) (i : ℕ) :
    symplecticEulerApprox m k t (i + 1) =
      symplecticEulerMatrix (m (t (i + 1))) (k (t (i + 1))) (t (i + 1) - t i) *
        symplecticEulerApprox m k t i := by rfl

/-- Iterating `symplecticEulerStep` over `n` grid steps coincides with multiplying the initial
phase vector by `symplecticEulerApprox m k t n`. -/
theorem sumElim_eq_symplecticEulerApprox_mulVec (m k : ℝ → Fin N → ℝ) (t : ℕ → ℝ)
    {u p : ℕ → Fin N → ℝ}
    (hstep : ∀ i, (u (i + 1), p (i + 1)) =
      symplecticEulerStep (m (t (i + 1))) (k (t (i + 1))) (t (i + 1) - t i) (u i) (p i))
    (n : ℕ) :
    Sum.elim (u n) (p n) = symplecticEulerApprox m k t n *ᵥ Sum.elim (u 0) (p 0) := by
  induction n with
  | zero => simp
  | succ i ih =>
      have hu : u (i + 1) =
          (symplecticEulerStep (m (t (i + 1))) (k (t (i + 1))) (t (i + 1) - t i) (u i) (p i)).1 :=
        congrArg Prod.fst (hstep i)
      have hp : p (i + 1) =
          (symplecticEulerStep (m (t (i + 1))) (k (t (i + 1))) (t (i + 1) - t i) (u i) (p i)).2 :=
        congrArg Prod.snd (hstep i)
      rw [hu, hp, sumElim_symplecticEulerStep, ih, symplecticEulerApprox_succ,
        Matrix.mulVec_mulVec]

/-- **Multi-step discrete monodromy symplecticity**: `symplecticEulerApprox m k t n` belongs to
`Matrix.symplecticGroup (Fin N) ℝ` for every time grid `t` and step count `n`. -/
theorem symplecticEulerApprox_mem_symplecticGroup (m k : ℝ → Fin N → ℝ) (t : ℕ → ℝ) (n : ℕ) :
    symplecticEulerApprox m k t n ∈ Matrix.symplecticGroup (Fin N) ℝ := by
  induction n with
  | zero => rw [symplecticEulerApprox_zero]; exact one_mem _
  | succ i ih =>
      rw [symplecticEulerApprox_succ]
      exact mul_mem (symplecticEulerMatrix_mem_symplecticGroup _ _ _) ih

/-- Every multi-step symplectic Euler propagator `symplecticEulerApprox m k t n` has unit
determinant. -/
theorem det_symplecticEulerApprox (m k : ℝ → Fin N → ℝ) (t : ℕ → ℝ) (n : ℕ) :
    (symplecticEulerApprox m k t n).det = 1 :=
  SymplecticGroup.det_eq_one (symplecticEulerApprox_mem_symplecticGroup m k t n)

/-- At zero step size, `symplecticEulerMatrix m k 0 = 1`. -/
@[simp] theorem symplecticEulerMatrix_zero (m k : Fin N → ℝ) :
    symplecticEulerMatrix m k 0 = 1 := by
  simp [symplecticEulerMatrix_def]

/-- Exact quadratic expansion in `h` of `symplecticEulerMatrix m k h`. -/
theorem symplecticEulerMatrix_eq_quadratic (m k : Fin N → ℝ) (h : ℝ) :
    symplecticEulerMatrix m k h =
      1 + h • chainMatrix m k +
        (h ^ 2) • Matrix.fromBlocks 0 0 0 (-(stiffMatrix k * (massMatrix m)⁻¹)) := by
  rw [symplecticEulerMatrix_def, chainMatrix_eq_fromBlocks, ← Matrix.fromBlocks_one]
  simp only [Matrix.fromBlocks_smul, Matrix.fromBlocks_add, smul_zero, add_zero, zero_add,
    smul_neg, sub_eq_add_neg]

omit [NeZero N] in
private theorem hasDerivAt_id_smul_of_continuousAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} (hg : ContinuousAt g 0) :
    HasDerivAt (fun h : ℝ ↦ h • g h) (g 0) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
  have hlim : Tendsto (fun h : ℝ ↦ g h - g 0) (𝓝 0) (𝓝 0) := by
    have h := ContinuousAt.tendsto (hg.fun_sub (continuousAt_const (y := g 0)))
    rwa [sub_self] at h
  filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 hc)] with h hh
  rw [dist_zero_right] at hh
  simp only [zero_add, zero_smul, sub_zero, Real.norm_eq_abs]
  calc ‖h • g h - h • g 0‖ = |h| * ‖g h - g 0‖ := by rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    _ ≤ |h| * c := mul_le_mul_of_nonneg_left hh.le (abs_nonneg h)
    _ = c * |h| := mul_comm _ _

omit [NeZero N] in
private theorem hasDerivAt_sq_smul_of_continuousAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} (hg : ContinuousAt g 0) :
    HasDerivAt (fun h : ℝ ↦ (h ^ 2) • g h) 0 0 := by
  have hcont : ContinuousAt (fun h : ℝ ↦ h • g h) 0 := continuousAt_id.smul hg
  have hd := hasDerivAt_id_smul_of_continuousAt hcont
  have hEq : (fun h : ℝ ↦ (h ^ 2) • g h) = fun h ↦ h • (h • g h) := by
    ext h; rw [smul_smul, sq]
  rw [hEq, ← zero_smul ℝ (g 0)]
  exact hd

/-- **First-order generator consistency of symplectic Euler**: for continuous `m, k` with
nowhere-vanishing mass, `h ↦ symplecticEulerMatrix (m (t + h)) (k (t + h)) h` has derivative
`chainMatrix (m t) (k t)` at `h = 0`. -/
theorem hasDerivAt_symplecticEulerMatrix_zero {m k : ℝ → Fin N → ℝ} (hm : Continuous m)
    (hk : Continuous k) (hm0 : ∀ s i, m s i ≠ 0) (t : ℝ) :
    HasDerivAt (fun h ↦ symplecticEulerMatrix (m (t + h)) (k (t + h)) h)
      (chainMatrix (m t) (k t)) 0 := by
  have hA : Continuous (fun h : ℝ ↦ chainMatrix (m (t + h)) (k (t + h))) :=
    (continuous_chainMatrix hm hk hm0).comp (continuous_const.add continuous_id)
  let Q : ℝ → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := fun h ↦
    Matrix.fromBlocks 0 0 0 (-(stiffMatrix (k (t + h)) * (massMatrix (m (t + h)))⁻¹))
  have hK : Continuous (fun h : ℝ ↦ -stiffMatrix (k (t + h))) := by
    have hEq : (fun h : ℝ ↦ -stiffMatrix (k (t + h))) =
        fun h ↦ (chainMatrix (m (t + h)) (k (t + h))).toBlocks₂₁ :=
      funext fun h ↦ (chainMatrix_toBlocks₂₁ _ _).symm
    rw [hEq]
    exact continuous_matrix fun a b ↦
      (continuous_apply (Sum.inl b)).comp ((continuous_apply (Sum.inr a)).comp hA)
  have hM : Continuous (fun h : ℝ ↦ (massMatrix (m (t + h)))⁻¹) := by
    have hEq : (fun h : ℝ ↦ (massMatrix (m (t + h)))⁻¹) =
        fun h ↦ (chainMatrix (m (t + h)) (k (t + h))).toBlocks₁₂ :=
      funext fun h ↦ (chainMatrix_toBlocks₁₂ _ _).symm
    rw [hEq]
    exact continuous_matrix fun a b ↦
      (continuous_apply (Sum.inr b)).comp ((continuous_apply (Sum.inl a)).comp hA)
  have hprod : Continuous (fun h : ℝ ↦ (-stiffMatrix (k (t + h))) *
      (massMatrix (m (t + h)))⁻¹) := hK.mul hM
  have hQ : Continuous Q := by
    refine continuous_matrix fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · have hEq : (fun h : ℝ ↦ Q h (Sum.inr i) (Sum.inr j)) =
          fun h ↦ ((-stiffMatrix (k (t + h))) * (massMatrix (m (t + h)))⁻¹) i j := by
        ext h; simp [Q]
      rw [hEq]
      exact (continuous_apply j).comp ((continuous_apply i).comp hprod)
  have hexp : (fun h : ℝ ↦ symplecticEulerMatrix (m (t + h)) (k (t + h)) h) =
      ((fun _ : ℝ ↦ (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)) +
        fun h : ℝ ↦ h • chainMatrix (m (t + h)) (k (t + h))) +
      fun h : ℝ ↦ (h ^ 2) • Q h := by
    ext h a b; rw [symplecticEulerMatrix_eq_quadratic]; simp [Q, Pi.add_apply]
  rw [hexp]
  have hd1 := (hasDerivAt_const (0 : ℝ)
    (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)).add
    (hasDerivAt_id_smul_of_continuousAt hA.continuousAt)
  have hd2 := hd1.add (hasDerivAt_sq_smul_of_continuousAt hQ.continuousAt)
  rwa [add_zero, zero_add, add_zero] at hd2

/-- **First-order local truncation error (`o(h)`)**: for continuous `m, k` with nowhere-vanishing
mass, the single-step discrepancy between `symplecticEulerMatrix (m (t + h)) (k (t + h)) h` and
the exact shifted propagator `chainFund (fun s ↦ m (t + s)) (fun s ↦ k (t + s)) h` is `o(h)` as
`h → 0`. -/
theorem symplecticEulerMatrix_sub_chainFund_isLittleO {m k : ℝ → Fin N → ℝ} (hm : Continuous m)
    (hk : Continuous k) (hm0 : ∀ s i, m s i ≠ 0) (t : ℝ) :
    (fun h : ℝ ↦ symplecticEulerMatrix (m (t + h)) (k (t + h)) h -
      chainFund (fun s ↦ m (t + s)) (fun s ↦ k (t + s)) h) =o[𝓝 0] (fun h : ℝ ↦ h) := by
  have hd_se := hasDerivAt_symplecticEulerMatrix_zero hm hk hm0 t
  have hm_sh : Continuous (fun s ↦ m (t + s)) := hm.comp (continuous_const.add continuous_id)
  have hk_sh : Continuous (fun s ↦ k (t + s)) := hk.comp (continuous_const.add continuous_id)
  have hd_ex : HasDerivAt (chainFund (fun s ↦ m (t + s)) (fun s ↦ k (t + s)))
      (chainMatrix (m t) (k t)) 0 := by
    have h := hasDerivAt_chainFund hm_sh hk_sh (fun s i ↦ hm0 (t + s) i) 0
    rwa [add_zero, chainFund_zero, Matrix.mul_one] at h
  have hd_diff : HasDerivAt
      (fun h : ℝ ↦ symplecticEulerMatrix (m (t + h)) (k (t + h)) h -
        chainFund (fun s ↦ m (t + s)) (fun s ↦ k (t + s)) h) 0 0 := by
    have hEq : (fun h : ℝ ↦ symplecticEulerMatrix (m (t + h)) (k (t + h)) h -
        chainFund (fun s ↦ m (t + s)) (fun s ↦ k (t + s)) h) =
        (fun h ↦ symplecticEulerMatrix (m (t + h)) (k (t + h)) h) -
          chainFund (fun s ↦ m (t + s)) (fun s ↦ k (t + s)) := by
      ext h i j; simp
    rw [hEq, ← sub_self (chainMatrix (m t) (k t))]
    exact hd_se.sub hd_ex
  have h0 : symplecticEulerMatrix (m (t + 0)) (k (t + 0)) 0 -
      chainFund (fun s ↦ m (t + s)) (fun s ↦ k (t + s)) 0 = 0 := by
    simp [symplecticEulerMatrix_zero, chainFund_zero]
  have ho := hasDerivAt_iff_isLittleO_nhds_zero.1 hd_diff
  simpa only [zero_add, h0, sub_zero, smul_zero] using ho

/-- **Order-1 sharpness of symplectic Euler (`N = 2` constant chain)**: on `N = 2` with unit
masses `m₀ = ![1, 1]` and unit stiffnesses `k₀ = ![1, 1]`, the `h²` Taylor coefficient of
`symplecticEulerMatrix m₀ k₀ h` does not equal `(1 / 2) • chainMatrix m₀ k₀ ^ 2` (so symplectic
Euler is strictly first-order, not second-order accurate). -/
theorem symplecticEulerMatrix_quadCoeff_ne_half_chainMatrix_sq :
    let m₀ : Fin 2 → ℝ := ![1, 1]
    let k₀ : Fin 2 → ℝ := ![1, 1]
    Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
        (-(stiffMatrix k₀ * (massMatrix m₀)⁻¹)) ≠
      (1 / 2 : ℝ) • (chainMatrix m₀ k₀ ^ 2) := by
  intro m₀ k₀ hEq
  have hval := congrFun (congrFun hEq (Sum.inl 0)) (Sum.inl 0)
  have hm_inv : (massMatrix m₀)⁻¹ = 1 := by
    rw [massMatrix_inv_eq_diagonal (fun i ↦ by fin_cases i <;> norm_num [m₀])]
    ext i j; fin_cases i <;> fin_cases j <;> simp [m₀]
  have hsq : chainMatrix m₀ k₀ ^ 2 =
      Matrix.fromBlocks (-stiffMatrix k₀) 0 0 (-stiffMatrix k₀) := by
    rw [sq, chainMatrix_eq_fromBlocks, hm_inv, Matrix.fromBlocks_multiply]
    simp
  rw [hsq] at hval
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, Matrix.smul_apply, Matrix.neg_apply,
    stiffMatrix_apply, smul_eq_mul, ↓reduceIte] at hval
  have hne : ¬ ((0 : Fin 2) = 0 + 1) := by decide
  have hk0 : k₀ 0 = 1 := rfl
  have hk1 : k₀ ((0 : Fin 2) - 1) = 1 := rfl
  simp only [hne, ↓reduceIte, hk0, hk1] at hval
  norm_num at hval

end SymplecticEuler

/-! ### 6th-Order Gauss–Legendre Implicit Runge–Kutta Method (`GL6`) -/

section GL6

/-- Stage nodes `(1/2 - √15/10, 1/2, 1/2 + √15/10)` of the `3`-stage Gauss–Legendre method. -/
noncomputable def gl6Nodes : Fin 3 → ℝ :=
  fun i ↦ match i.1 with
    | 0 => 1 / 2 - Real.sqrt 15 / 10
    | 1 => 1 / 2
    | _ => 1 / 2 + Real.sqrt 15 / 10

theorem gl6Nodes_def :
    gl6Nodes = fun i : Fin 3 ↦ match i.1 with
      | 0 => 1 / 2 - Real.sqrt 15 / 10
      | 1 => 1 / 2
      | _ => 1 / 2 + Real.sqrt 15 / 10 := by rfl

@[simp] theorem gl6Nodes_zero : gl6Nodes 0 = 1 / 2 - Real.sqrt 15 / 10 := by rfl
@[simp] theorem gl6Nodes_one : gl6Nodes 1 = 1 / 2 := by rfl
@[simp] theorem gl6Nodes_two : gl6Nodes 2 = 1 / 2 + Real.sqrt 15 / 10 := by rfl

/-- Quadrature weights `(5/18, 4/9, 5/18)` of the `3`-stage Gauss–Legendre method. -/
noncomputable def gl6Weights : Fin 3 → ℝ :=
  fun i ↦ match i.1 with
    | 0 => 5 / 18
    | 1 => 4 / 9
    | _ => 5 / 18

theorem gl6Weights_def :
    gl6Weights = fun i : Fin 3 ↦ match i.1 with
      | 0 => 5 / 18
      | 1 => 4 / 9
      | _ => 5 / 18 := by rfl

@[simp] theorem gl6Weights_zero : gl6Weights 0 = 5 / 18 := by rfl
@[simp] theorem gl6Weights_one : gl6Weights 1 = 4 / 9 := by rfl
@[simp] theorem gl6Weights_two : gl6Weights 2 = 5 / 18 := by rfl

/-- Coefficient matrix `A` of the `3`-stage, 6th-order Gauss–Legendre Butcher tableau `GL6`. -/
noncomputable def gl6Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 5 / 36
    | 0, 1 => 2 / 9 - Real.sqrt 15 / 15
    | 0, _ => 5 / 36 - Real.sqrt 15 / 30
    | 1, 0 => 5 / 36 + Real.sqrt 15 / 24
    | 1, 1 => 2 / 9
    | 1, _ => 5 / 36 - Real.sqrt 15 / 24
    | _, 0 => 5 / 36 + Real.sqrt 15 / 30
    | _, 1 => 2 / 9 + Real.sqrt 15 / 15
    | _, _ => 5 / 36

theorem gl6Matrix_def :
    gl6Matrix = Matrix.of fun i j : Fin 3 ↦ match i.1, j.1 with
      | 0, 0 => 5 / 36
      | 0, 1 => 2 / 9 - Real.sqrt 15 / 15
      | 0, _ => 5 / 36 - Real.sqrt 15 / 30
      | 1, 0 => 5 / 36 + Real.sqrt 15 / 24
      | 1, 1 => 2 / 9
      | 1, _ => 5 / 36 - Real.sqrt 15 / 24
      | _, 0 => 5 / 36 + Real.sqrt 15 / 30
      | _, 1 => 2 / 9 + Real.sqrt 15 / 15
      | _, _ => 5 / 36 := by rfl

@[simp] theorem gl6Matrix_00 : gl6Matrix 0 0 = 5 / 36 := by rfl
@[simp] theorem gl6Matrix_01 : gl6Matrix 0 1 = 2 / 9 - Real.sqrt 15 / 15 := by rfl
@[simp] theorem gl6Matrix_02 : gl6Matrix 0 2 = 5 / 36 - Real.sqrt 15 / 30 := by rfl
@[simp] theorem gl6Matrix_10 : gl6Matrix 1 0 = 5 / 36 + Real.sqrt 15 / 24 := by rfl
@[simp] theorem gl6Matrix_11 : gl6Matrix 1 1 = 2 / 9 := by rfl
@[simp] theorem gl6Matrix_12 : gl6Matrix 1 2 = 5 / 36 - Real.sqrt 15 / 24 := by rfl
@[simp] theorem gl6Matrix_20 : gl6Matrix 2 0 = 5 / 36 + Real.sqrt 15 / 30 := by rfl
@[simp] theorem gl6Matrix_21 : gl6Matrix 2 1 = 2 / 9 + Real.sqrt 15 / 15 := by rfl
@[simp] theorem gl6Matrix_22 : gl6Matrix 2 2 = 5 / 36 := by rfl

/-- Butcher tableau `GL6` of the `3`-stage, 6th-order Gauss–Legendre implicit Runge–Kutta method.
-/
noncomputable def gl6Tableau : ButcherTableau 3 :=
  ⟨gl6Matrix, gl6Weights, gl6Nodes⟩

theorem gl6Tableau_def : gl6Tableau = ⟨gl6Matrix, gl6Weights, gl6Nodes⟩ := by rfl

@[simp] theorem gl6Tableau_matrix : gl6Tableau.matrix = gl6Matrix := by rfl
@[simp] theorem gl6Tableau_weights : gl6Tableau.weights = gl6Weights := by rfl
@[simp] theorem gl6Tableau_nodes : gl6Tableau.nodes = gl6Nodes := by rfl

/-- `gl6Tableau` is fully implicit (not diagonally implicit, since `a_{0,1} ≠ 0`). -/
theorem gl6Tableau_not_isDiagonallyImplicit : ¬ gl6Tableau.IsDiagonallyImplicit := by
  rw [ButcherTableau.isDiagonallyImplicit_iff]
  intro hdiag
  have h01 := hdiag 0 1 (by decide)
  simp only [gl6Tableau_matrix, gl6Matrix_01] at h01
  have hsq : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hrt : Real.sqrt 15 = 10 / 3 := by linarith
  rw [hrt] at hsq
  norm_num at hsq

/-- `gl6Tableau` is not an explicit Runge–Kutta method. -/
theorem gl6Tableau_not_isExplicit : ¬ gl6Tableau.IsExplicit :=
  fun hexp ↦ gl6Tableau_not_isDiagonallyImplicit hexp.isDiagonallyImplicit

/-- Row-sum node consistency `c_i = ∑_j a_{ij}` of `gl6Tableau`. -/
theorem gl6Tableau_isNodeConsistent : gl6Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i <;>
    simp [Fin.sum_univ_three] <;> ring

/-- **Exact Burrage–Butcher symplecticity of `GL6`**: `b_i a_{ij} + b_j a_{ji} - b_i b_j = 0`
for all `i, j : Fin 3`. -/
theorem gl6Tableau_isSymplecticTableau : gl6Tableau.IsSymplecticTableau := by
  rw [ButcherTableau.isSymplecticTableau_iff_forall]
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- All quadrature weights of `gl6Tableau` are strictly positive. -/
theorem gl6Tableau_weights_pos (i : Fin 3) : 0 < gl6Tableau.weights i := by
  fin_cases i <;> norm_num [gl6Tableau_weights]

/-- `gl6Tableau` is algebraically stable (`B`-stable). -/
theorem gl6Tableau_isAlgebraicallyStable : gl6Tableau.IsAlgebraicallyStable :=
  gl6Tableau_isSymplecticTableau.isAlgebraicallyStable fun i ↦ (gl6Tableau_weights_pos i).le

/-- Exact `(3, 3)`-Padé denominator `det(I_3 - z A) = 1 - z / 2 + z² / 10 - z³ / 120` of the
`GL6` stability pencil. -/
theorem det_gl6Tableau_stabilityPencil (z : ℂ) :
    (gl6Tableau.stabilityPencil z).det = 1 - z / 2 + z ^ 2 / 10 - z ^ 3 / 120 := by
  rw [Matrix.det_fin_three]
  simp only [ButcherTableau.stabilityPencil_apply, gl6Tableau_matrix, Fin.isValue,
    Matrix.one_apply, ↓reduceIte, show ¬ ((0 : Fin 3) = 1) by decide,
    show ¬ ((0 : Fin 3) = 2) by decide,
    show ¬ ((1 : Fin 3) = 0) by decide, show ¬ ((1 : Fin 3) = 2) by decide,
    show ¬ ((2 : Fin 3) = 0) by decide, show ¬ ((2 : Fin 3) = 1) by decide,
    gl6Matrix_00, gl6Matrix_01, gl6Matrix_02, gl6Matrix_10, gl6Matrix_11, gl6Matrix_12,
    gl6Matrix_20, gl6Matrix_21, gl6Matrix_22, zero_sub]
  push_cast
  have hsq : ((Real.sqrt 15 : ℝ) : ℂ) ^ 2 = 15 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)
  linear_combination (1 / 150 * z ^ 2 - 1 / 1800 * z ^ 3) * hsq

/-- `gl6Tableau` is `A`-stable on the entire closed left half-plane `{z : ℂ | z.re ≤ 0}`. -/
theorem gl6Tableau_isAStable : gl6Tableau.IsAStable := by
  refine gl6Tableau_isAlgebraicallyStable.isAStable fun z hz ↦ ?_
  rcases lt_or_eq_of_le hz with hlt | heq
  · exact gl6Tableau.det_stabilityPencil_ne_zero_of_re_neg gl6Tableau_isAlgebraicallyStable
      gl6Tableau_weights_pos hlt
  · intro hdet0
    rw [det_gl6Tableau_stabilityPencil] at hdet0
    let y : ℝ := z.im
    have hz_eq : z = (y : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [y, heq]
    have hsplit : 1 - ((y : ℂ) * Complex.I) / 2 + ((y : ℂ) * Complex.I) ^ 2 / 10 -
          ((y : ℂ) * Complex.I) ^ 3 / 120 =
        ((1 - y ^ 2 / 10 : ℝ) : ℂ) + ((-y / 2 + y ^ 3 / 120 : ℝ) : ℂ) * Complex.I := by
      push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hI3 : Complex.I ^ 3 = -Complex.I := by
        calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
          _ = -Complex.I := by rw [hI2, neg_one_mul]
      rw [mul_pow, mul_pow, hI2, hI3]
      ring
    rw [hz_eq, hsplit] at hdet0
    have hre : 1 - y ^ 2 / 10 = 0 := by
      have hr := congrArg Complex.re hdet0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, Complex.zero_re] at hr
      linear_combination hr
    have him : -y / 2 + y ^ 3 / 120 = 0 := by
      have hi := congrArg Complex.im hdet0
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, zero_add, Complex.zero_im] at hi
      linear_combination hi
    have hy2 : y ^ 2 = 10 := by linarith
    have him' : -y / 2 + y * y ^ 2 / 120 = 0 := by linear_combination him
    rw [hy2] at him'
    have hy0 : y = 0 := by linarith
    rw [hy0] at hy2
    norm_num at hy2

private theorem shiftedLegendreReal_three_eval (x : ℝ) :
    (Quadrature.shiftedLegendreReal 3).eval x = 1 - 12 * x + 30 * x ^ 2 - 20 * x ^ 3 := by
  have hc : Nat.choose 3 0 = 1 ∧ Nat.choose 3 1 = 3 ∧ Nat.choose 4 3 = 4 ∧
      Nat.choose 3 2 = 3 ∧ Nat.choose 5 3 = 10 ∧ Nat.choose 3 3 = 1 ∧
      Nat.choose 6 3 = 20 := by decide
  rcases hc with ⟨h30, h31, h43, h32, h53, h33, h63⟩
  simp only [Quadrature.shiftedLegendreReal_def, Polynomial.shiftedLegendre,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [h30, h31, h43, h32, h53, h33, h63]
  ring

/-- The nodes of `gl6Tableau` coincide with the `3`-point Gauss–Legendre nodes on `[0, 1]`. -/
theorem gl6Tableau_nodes_eq_gaussLegendreUnitNodes :
    gl6Tableau.nodes = Quadrature.gaussLegendreUnitNodes 2 := by
  have hpos : (0 : ℝ) < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hcub : Real.sqrt 15 ^ 3 = 15 * Real.sqrt 15 := by
    calc Real.sqrt 15 ^ 3 = Real.sqrt 15 ^ 2 * Real.sqrt 15 := by ring
      _ = 15 * Real.sqrt 15 := by rw [hsq]
  have hmono : StrictMono gl6Tableau.nodes := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · simp
    · simp; linarith
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
    · simp
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  have hroot : ∀ j : Fin 3,
      (Quadrature.shiftedLegendreReal 3).eval (gl6Tableau.nodes j) = 0 := by
    intro j
    fin_cases j
    · simp [shiftedLegendreReal_three_eval]; nlinarith [hsq, hcub]
    · simp [shiftedLegendreReal_three_eval]; norm_num
    · simp [shiftedLegendreReal_three_eval]; nlinarith [hsq, hcub]
  exact Quadrature.eq_gaussLegendreUnitNodes_of_strictMono_roots hmono hroot

/-- `gl6Tableau` has stage order `3` (`∑_j a_{ij} c_j^{k-1} = c_i^k / k` for `1 ≤ k ≤ 3`). -/
theorem gl6Tableau_hasStageOrder : gl6Tableau.HasStageOrder 3 := by
  rw [ButcherTableau.hasStageOrder_iff]
  have hsq : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hcub : Real.sqrt 15 ^ 3 = 15 * Real.sqrt 15 := by
    calc Real.sqrt 15 ^ 3 = Real.sqrt 15 ^ 2 * Real.sqrt 15 := by ring
      _ = 15 * Real.sqrt 15 := by rw [hsq]
  intro i k hk1 hk3
  have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl
  · fin_cases i <;> simp [Fin.sum_univ_three] <;> ring
  · fin_cases i <;> simp [Fin.sum_univ_three] <;> nlinarith [hsq]
  · fin_cases i <;> simp [Fin.sum_univ_three] <;> nlinarith [hsq, hcub]

/-- **Exact collocation identification**: `gl6Tableau` is identical to the `3`-stage
Gauss–Legendre collocation Butcher tableau `ButcherTableau.gaussCollocation 2`. -/
theorem gl6Tableau_eq_gaussCollocation : gl6Tableau = ButcherTableau.gaussCollocation 2 := by
  have hnodes : gl6Tableau.nodes = (ButcherTableau.gaussCollocation 2).nodes := by
    ext i; rw [ButcherTableau.gaussCollocation_nodes_apply,
      gl6Tableau_nodes_eq_gaussLegendreUnitNodes]
  have hweights : gl6Tableau.weights = (ButcherTableau.gaussCollocation 2).weights := by
    have hsq : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    let Q : Quadrature.UnitRule 3 := ⟨Quadrature.gaussLegendreUnitNodes 2, gl6Tableau.weights⟩
    have hQ : Q.IsExactOfDegree 2 := Quadrature.UnitRule.isExactOfDegree_iff_pow.mpr fun k hk ↦ by
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk' with rfl | rfl | rfl <;>
        simp only [Q, Quadrature.UnitRule.eval_apply, Fin.sum_univ_three, Fin.isValue,
          ← gl6Tableau_nodes_eq_gaussLegendreUnitNodes, gl6Tableau_weights, gl6Tableau_nodes,
          gl6Weights_zero, gl6Weights_one, gl6Weights_two, gl6Nodes_zero, gl6Nodes_one,
          gl6Nodes_two, smul_eq_mul]
      · norm_num
      · ring_nf
      · nlinarith [hsq]
    have hEq : Q = Quadrature.gaussLegendreUnitRule 2 :=
      Quadrature.eq_interpolatoryUnitRule_of_isExactOfDegree
        (Quadrature.injective_gaussLegendreUnitNodes 2) hQ
    rw [ButcherTableau.gaussCollocation_weights_eq_gaussLegendreUnitRule]
    exact congrArg Quadrature.UnitRule.weights hEq
  have hmat : gl6Tableau.matrix = (ButcherTableau.gaussCollocation 2).matrix := by
    have hC1 := ButcherTableau.hasStageOrder_iff.1 gl6Tableau_hasStageOrder
    have hC2 :=
      ButcherTableau.hasStageOrder_iff.1 (ButcherTableau.gaussCollocation_hasStageOrder 2)
    let c := gl6Tableau.nodes
    have hmono : StrictMono c := by
      dsimp only [c]; rw [gl6Tableau_nodes_eq_gaussLegendreUnitNodes]
      exact Quadrature.strictMono_gaussLegendreUnitNodes 2
    have hc01 : c 0 ≠ c 1 := (hmono (by decide : (0 : Fin 3) < 1)).ne
    have hc02 : c 0 ≠ c 2 := (hmono (by decide : (0 : Fin 3) < 2)).ne
    have hc12 : c 1 ≠ c 2 := (hmono (by decide : (1 : Fin 3) < 2)).ne
    ext i j
    let d : Fin 3 → ℝ := fun r ↦
      gl6Tableau.matrix i r - (ButcherTableau.gaussCollocation 2).matrix i r
    have hrow : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∑ r : Fin 3, d r * c r ^ (k - 1) = 0 := by
      intro k hk1 hk3
      have eq1 := hC1 i k hk1 hk3
      have eq2 := hC2 i k hk1 hk3
      rw [← hnodes] at eq2
      simp only [d, sub_mul, Finset.sum_sub_distrib, c, eq1, eq2, sub_self]
    have eq0 := hrow 1 (by omega) (by omega)
    have eq1 := hrow 2 (by omega) (by omega)
    have eq2 := hrow 3 (by omega) (by omega)
    simp only [Fin.sum_univ_three, Nat.sub_self, pow_zero, mul_one,
      show 2 - 1 = 1 by rfl, pow_one, show 3 - 1 = 2 by rfl] at eq0 eq1 eq2
    fin_cases j
    · have hmul : d 0 * ((c 0 - c 1) * (c 0 - c 2)) = 0 := by
        linear_combination eq2 - (c 1 + c 2) * eq1 + c 1 * c 2 * eq0
      exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right
        (mul_ne_zero (sub_ne_zero.2 hc01) (sub_ne_zero.2 hc02)))
    · have hmul : d 1 * ((c 1 - c 0) * (c 1 - c 2)) = 0 := by
        linear_combination eq2 - (c 0 + c 2) * eq1 + c 0 * c 2 * eq0
      exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right
        (mul_ne_zero (sub_ne_zero.2 hc01.symm) (sub_ne_zero.2 hc12)))
    · have hmul : d 2 * ((c 2 - c 0) * (c 2 - c 1)) = 0 := by
        linear_combination eq2 - (c 0 + c 1) * eq1 + c 0 * c 1 * eq0
      exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right
        (mul_ne_zero (sub_ne_zero.2 hc02.symm) (sub_ne_zero.2 hc12.symm)))
  let G : ButcherTableau 3 := ButcherTableau.gaussCollocation 2
  change gl6Tableau = G
  have hmat' : gl6Matrix = G.matrix := hmat
  have hweights' : gl6Weights = G.weights := hweights
  have hnodes' : gl6Nodes = G.nodes := hnodes
  rw [gl6Tableau_def, hmat', hweights', hnodes']

/-- **6th-order quadrature accuracy of `GL6`**: `gl6Tableau` has quadrature order `6`
(`∑_i b_i c_i^{k-1} = 1 / k` for `1 ≤ k ≤ 6`). -/
theorem gl6Tableau_hasQuadratureOrder : gl6Tableau.HasQuadratureOrder 6 := by
  rw [gl6Tableau_eq_gaussCollocation]
  exact ButcherTableau.gaussCollocation_hasQuadratureOrder 2

/-- `gl6Tableau` satisfies the classical Runge–Kutta order-`3` tree conditions. -/
theorem gl6Tableau_isOrderThree : gl6Tableau.IsOrderThree := by
  rw [gl6Tableau_eq_gaussCollocation]
  exact ButcherTableau.gaussCollocation_isOrderThree (by omega)

/-- `gl6Tableau` satisfies the classical Runge–Kutta order-`2` conditions. -/
theorem gl6Tableau_isOrderTwo : gl6Tableau.IsOrderTwo := gl6Tableau_isOrderThree.isOrderTwo

/-- `gl6Tableau` satisfies the classical Runge–Kutta order-`1` weight-sum condition. -/
theorem gl6Tableau_isOrderOne : gl6Tableau.IsOrderOne := gl6Tableau_isOrderThree.isOrderOne

private theorem canonicalSymplecticForm_chainMatrix_add {N : ℕ} [NeZero N] (m k : Fin N → ℝ)
    (x y : Fin N ⊕ Fin N → ℝ) :
    canonicalSymplecticForm N (chainMatrix m k *ᵥ x) y +
      canonicalSymplecticForm N x (chainMatrix m k *ᵥ y) = 0 := by
  simp only [canonicalSymplecticForm_apply]
  have hgen := (Matrix.isHamiltonianGenerator_iff _).1 (isHamiltonianGenerator_chainMatrix m k)
  rw [← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← add_dotProduct, ← Matrix.vecMul_add,
    hgen, Matrix.vecMul_zero, zero_dotProduct]

/-- **Unconditional discrete symplecticity of `GL6` on time-modulated chains**: for any modulated
chain `(m, k)`, initial time `t₀`, and step size `h : ℝ`, if `Y_u` and `Y_v` solve the
non-autonomous `GL6` stage equations from `u` and `v`, then the `GL6` step outputs preserve
`canonicalSymplecticForm N` exactly. -/
theorem gl6Tableau_canonicalSymplecticForm_stageOutNonauto {N : ℕ} [NeZero N]
    (m k : ℝ → Fin N → ℝ) (t₀ h : ℝ) {u v : Fin N ⊕ Fin N → ℝ}
    {Y_u Y_v : Fin 3 → Fin N ⊕ Fin N → ℝ}
    (hYu : gl6Tableau.IsStageSolutionNonauto (fun t φ ↦ chainMatrix (m t) (k t) *ᵥ φ) t₀ h u Y_u)
    (hYv :
      gl6Tableau.IsStageSolutionNonauto (fun t φ ↦ chainMatrix (m t) (k t) *ᵥ φ) t₀ h v Y_v) :
    canonicalSymplecticForm N
        (gl6Tableau.stageOutNonauto (fun t φ ↦ chainMatrix (m t) (k t) *ᵥ φ) t₀ h u Y_u)
        (gl6Tableau.stageOutNonauto (fun t φ ↦ chainMatrix (m t) (k t) *ᵥ φ) t₀ h v Y_v) =
      canonicalSymplecticForm N u v := by
  let f : ℝ → (Fin N ⊕ Fin N → ℝ) → (Fin N ⊕ Fin N → ℝ) :=
    fun t φ ↦ chainMatrix (m t) (k t) *ᵥ φ
  let K_u : Fin 3 → Fin N ⊕ Fin N → ℝ := fun i ↦ f (t₀ + h * gl6Tableau.nodes i) (Y_u i)
  let K_v : Fin 3 → Fin N ⊕ Fin N → ℝ := fun i ↦ f (t₀ + h * gl6Tableau.nodes i) (Y_v i)
  have hu_sub : ∀ i : Fin 3, u = Y_u i - h • ∑ j : Fin 3, gl6Tableau.matrix i j • K_u j :=
    fun i ↦ by
      have hi := ButcherTableau.isStageSolutionNonauto_iff_forall.1 hYu i
      dsimp only [K_u, f]; rw [← hi]; abel
  have hv_sub : ∀ i : Fin 3, v = Y_v i - h • ∑ j : Fin 3, gl6Tableau.matrix i j • K_v j :=
    fun i ↦ by
      have hi := ButcherTableau.isStageSolutionNonauto_iff_forall.1 hYv i
      dsimp only [K_v, f]; rw [← hi]; abel
  have hKY : ∀ i : Fin 3, canonicalSymplecticForm N (K_u i) (Y_v i) +
      canonicalSymplecticForm N (Y_u i) (K_v i) = 0 := fun i ↦
    canonicalSymplecticForm_chainMatrix_add (m (t₀ + h * gl6Tableau.nodes i))
      (k (t₀ + h * gl6Tableau.nodes i)) (Y_u i) (Y_v i)
  have hexp : canonicalSymplecticForm N (gl6Tableau.stageOutNonauto f t₀ h u Y_u)
        (gl6Tableau.stageOutNonauto f t₀ h v Y_v) =
      canonicalSymplecticForm N u v +
        h * (∑ i : Fin 3, gl6Tableau.weights i *
          (canonicalSymplecticForm N (K_u i) v + canonicalSymplecticForm N u (K_v i))) +
        h ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3,
          (gl6Tableau.weights i * gl6Tableau.weights j) *
            canonicalSymplecticForm N (K_u i) (K_v j) := by
    rw [ButcherTableau.stageOutNonauto_apply, ButcherTableau.stageOutNonauto_apply]
    simp only [map_add, add_apply, map_smul, smul_apply, map_sum, sum_apply, smul_eq_mul,
      K_u, K_v, f]
    have h1 : (∑ i : Fin 3, gl6Tableau.weights i *
          (canonicalSymplecticForm N u (K_v i) +
            h * ∑ j : Fin 3, gl6Tableau.weights j * canonicalSymplecticForm N (K_u j) (K_v i))) =
        (∑ i : Fin 3, gl6Tableau.weights i * canonicalSymplecticForm N u (K_v i)) +
          h * ∑ i : Fin 3, ∑ j : Fin 3, (gl6Tableau.weights i * gl6Tableau.weights j) *
            canonicalSymplecticForm N (K_u i) (K_v j) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (gl6Tableau.weights _) h,
        mul_assoc, ← Finset.mul_sum]
      congr 2; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : (∑ i : Fin 3, gl6Tableau.weights i * canonicalSymplecticForm N (K_u i) v) +
          (∑ i : Fin 3, gl6Tableau.weights i * canonicalSymplecticForm N u (K_v i)) =
        ∑ i : Fin 3, gl6Tableau.weights i *
          (canonicalSymplecticForm N (K_u i) v + canonicalSymplecticForm N u (K_v i)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    dsimp only [K_u, K_v, f] at h1 h2
    rw [h1]; linear_combination h * h2
  have hlin : ∀ i : Fin 3,
      canonicalSymplecticForm N (K_u i) v + canonicalSymplecticForm N u (K_v i) =
        -h * ∑ j : Fin 3, gl6Tableau.matrix i j *
          (canonicalSymplecticForm N (K_u i) (K_v j) +
            canonicalSymplecticForm N (K_u j) (K_v i)) := fun i ↦ by
    have ht1 : canonicalSymplecticForm N (K_u i) v =
        canonicalSymplecticForm N (K_u i) (Y_v i) -
          h * ∑ j : Fin 3, gl6Tableau.matrix i j * canonicalSymplecticForm N (K_u i) (K_v j) := by
      calc canonicalSymplecticForm N (K_u i) v
          = canonicalSymplecticForm N (K_u i)
              (Y_v i - h • ∑ j : Fin 3, gl6Tableau.matrix i j • K_v j) :=
                congrArg (canonicalSymplecticForm N (K_u i)) (hv_sub i)
        _ = canonicalSymplecticForm N (K_u i) (Y_v i) -
              h * ∑ j : Fin 3, gl6Tableau.matrix i j *
                canonicalSymplecticForm N (K_u i) (K_v j) := by
              simp only [map_sub, map_smul, map_sum, smul_eq_mul]
    have ht2 : canonicalSymplecticForm N u (K_v i) =
        canonicalSymplecticForm N (Y_u i) (K_v i) -
          h * ∑ j : Fin 3, gl6Tableau.matrix i j * canonicalSymplecticForm N (K_u j) (K_v i) := by
      have hskew : canonicalSymplecticForm N (K_v i) u =
          canonicalSymplecticForm N (K_v i) (Y_u i) -
            h * ∑ j : Fin 3, gl6Tableau.matrix i j *
              canonicalSymplecticForm N (K_v i) (K_u j) := by
        calc canonicalSymplecticForm N (K_v i) u
            = canonicalSymplecticForm N (K_v i)
                (Y_u i - h • ∑ j : Fin 3, gl6Tableau.matrix i j • K_u j) :=
                  congrArg (canonicalSymplecticForm N (K_v i)) (hu_sub i)
          _ = canonicalSymplecticForm N (K_v i) (Y_u i) -
                h * ∑ j : Fin 3, gl6Tableau.matrix i j *
                  canonicalSymplecticForm N (K_v i) (K_u j) := by
                simp only [map_sub, map_smul, map_sum, smul_eq_mul]
      rw [canonicalSymplecticForm_skew N (K_v i) u,
        canonicalSymplecticForm_skew N (K_v i) (Y_u i)] at hskew
      have hsum_skew : (∑ j : Fin 3, gl6Tableau.matrix i j *
            canonicalSymplecticForm N (K_v i) (K_u j)) =
          -(∑ j : Fin 3, gl6Tableau.matrix i j *
            canonicalSymplecticForm N (K_u j) (K_v i)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [canonicalSymplecticForm_skew N (K_v i) (K_u j), mul_neg]
      rw [hsum_skew] at hskew
      linarith
    have hs : (∑ j : Fin 3, gl6Tableau.matrix i j * canonicalSymplecticForm N (K_u i) (K_v j)) +
          (∑ j : Fin 3, gl6Tableau.matrix i j * canonicalSymplecticForm N (K_u j) (K_v i)) =
        ∑ j : Fin 3, gl6Tableau.matrix i j *
          (canonicalSymplecticForm N (K_u i) (K_v j) +
            canonicalSymplecticForm N (K_u j) (K_v i)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [ht1, ht2]
    linear_combination hKY i - h * hs
  have hcross : h * (∑ i : Fin 3, gl6Tableau.weights i *
        (canonicalSymplecticForm N (K_u i) v + canonicalSymplecticForm N u (K_v i))) =
      -h ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3,
        (gl6Tableau.weights i * gl6Tableau.matrix i j +
          gl6Tableau.weights j * gl6Tableau.matrix j i) *
          canonicalSymplecticForm N (K_u i) (K_v j) := by
    have hstep1 : (∑ i : Fin 3, gl6Tableau.weights i *
          (canonicalSymplecticForm N (K_u i) v + canonicalSymplecticForm N u (K_v i))) =
        -h * ∑ i : Fin 3, ∑ j : Fin 3,
          gl6Tableau.weights i * gl6Tableau.matrix i j *
            (canonicalSymplecticForm N (K_u i) (K_v j) +
              canonicalSymplecticForm N (K_u j) (K_v i)) := by
      have hterm : ∀ i : Fin 3,
          gl6Tableau.weights i *
            (canonicalSymplecticForm N (K_u i) v + canonicalSymplecticForm N u (K_v i)) =
          -h * ∑ j : Fin 3, gl6Tableau.matrix i j * gl6Tableau.weights i *
            (canonicalSymplecticForm N (K_u i) (K_v j) +
              canonicalSymplecticForm N (K_u j) (K_v i)) := fun i ↦ by
        rw [hlin i, ← mul_assoc, mul_comm (gl6Tableau.weights i) (-h), mul_assoc, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      calc (∑ i : Fin 3, gl6Tableau.weights i *
              (canonicalSymplecticForm N (K_u i) v + canonicalSymplecticForm N u (K_v i)))
          = ∑ i : Fin 3, (-h * ∑ j : Fin 3, gl6Tableau.matrix i j * gl6Tableau.weights i *
              (canonicalSymplecticForm N (K_u i) (K_v j) +
                canonicalSymplecticForm N (K_u j) (K_v i))) :=
            Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = -h * ∑ i : Fin 3, ∑ j : Fin 3,
              gl6Tableau.weights i * gl6Tableau.matrix i j *
                (canonicalSymplecticForm N (K_u i) (K_v j) +
                  canonicalSymplecticForm N (K_u j) (K_v i)) := by
            rw [← Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hswap : (∑ i : Fin 3, ∑ j : Fin 3,
          gl6Tableau.weights i * gl6Tableau.matrix i j *
            (canonicalSymplecticForm N (K_u i) (K_v j) +
              canonicalSymplecticForm N (K_u j) (K_v i))) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (gl6Tableau.weights i * gl6Tableau.matrix i j +
            gl6Tableau.weights j * gl6Tableau.matrix j i) *
            canonicalSymplecticForm N (K_u i) (K_v j) := by
      have hdist1 : (∑ i : Fin 3, ∑ j : Fin 3,
            gl6Tableau.weights i * gl6Tableau.matrix i j *
              (canonicalSymplecticForm N (K_u i) (K_v j) +
                canonicalSymplecticForm N (K_u j) (K_v i))) =
          (∑ i : Fin 3, ∑ j : Fin 3,
            gl6Tableau.weights i * gl6Tableau.matrix i j *
              canonicalSymplecticForm N (K_u i) (K_v j)) +
          (∑ i : Fin 3, ∑ j : Fin 3,
            gl6Tableau.weights i * gl6Tableau.matrix i j *
              canonicalSymplecticForm N (K_u j) (K_v i)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hdist2 : (∑ i : Fin 3, ∑ j : Fin 3,
            (gl6Tableau.weights i * gl6Tableau.matrix i j +
              gl6Tableau.weights j * gl6Tableau.matrix j i) *
              canonicalSymplecticForm N (K_u i) (K_v j)) =
          (∑ i : Fin 3, ∑ j : Fin 3,
            gl6Tableau.weights i * gl6Tableau.matrix i j *
              canonicalSymplecticForm N (K_u i) (K_v j)) +
          (∑ i : Fin 3, ∑ j : Fin 3,
            gl6Tableau.weights j * gl6Tableau.matrix j i *
              canonicalSymplecticForm N (K_u i) (K_v j)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hdist1, hdist2]
      congr 1
      rw [Finset.sum_comm]
    rw [hstep1, hswap]; ring
  have hbb := ButcherTableau.isSymplecticTableau_iff_forall.1 gl6Tableau_isSymplecticTableau
  have hcancel : (∑ i : Fin 3, ∑ j : Fin 3,
        (gl6Tableau.weights i * gl6Tableau.matrix i j +
          gl6Tableau.weights j * gl6Tableau.matrix j i) *
          canonicalSymplecticForm N (K_u i) (K_v j)) -
      (∑ i : Fin 3, ∑ j : Fin 3, (gl6Tableau.weights i * gl6Tableau.weights j) *
        canonicalSymplecticForm N (K_u i) (K_v j)) = 0 := by
    have h0 : (∑ i : Fin 3, ∑ j : Fin 3,
        (gl6Tableau.weights i * gl6Tableau.matrix i j +
          gl6Tableau.weights j * gl6Tableau.matrix j i -
          gl6Tableau.weights i * gl6Tableau.weights j) *
          canonicalSymplecticForm N (K_u i) (K_v j)) = 0 := by
      simp only [hbb, zero_mul, Finset.sum_const_zero]
    simpa only [sub_mul, Finset.sum_sub_distrib] using h0
  dsimp only [f] at hexp
  rw [hexp, hcross]
  linear_combination -h ^ 2 * hcancel

/-- **Unconditional discrete symplecticity of `GL6` on autonomous chains**: for any `(m, k)` and
any step size `h : ℝ`, `gl6Tableau.stageOut` preserves `canonicalSymplecticForm N` on solutions of
`gl6Tableau.IsStageSolution (fun φ ↦ chainMatrix m k *ᵥ φ) h`. -/
theorem gl6Tableau_canonicalSymplecticForm_stageOut {N : ℕ} [NeZero N]
    (m k : Fin N → ℝ) (h : ℝ) {u v : Fin N ⊕ Fin N → ℝ}
    {Y_u Y_v : Fin 3 → Fin N ⊕ Fin N → ℝ}
    (hYu : gl6Tableau.IsStageSolution (fun φ ↦ chainMatrix m k *ᵥ φ) h u Y_u)
    (hYv : gl6Tableau.IsStageSolution (fun φ ↦ chainMatrix m k *ᵥ φ) h v Y_v) :
    canonicalSymplecticForm N
        (gl6Tableau.stageOut (fun φ ↦ chainMatrix m k *ᵥ φ) h u Y_u)
        (gl6Tableau.stageOut (fun φ ↦ chainMatrix m k *ᵥ φ) h v Y_v) =
      canonicalSymplecticForm N u v := by
  rw [← gl6Tableau.stageOutNonauto_const (fun φ ↦ chainMatrix m k *ᵥ φ) 0 h u Y_u,
    ← gl6Tableau.stageOutNonauto_const (fun φ ↦ chainMatrix m k *ᵥ φ) 0 h v Y_v]
  exact gl6Tableau_canonicalSymplecticForm_stageOutNonauto (fun _ ↦ m) (fun _ ↦ k) 0 h
    (gl6Tableau.isStageSolutionNonauto_const.2 hYu)
    (gl6Tableau.isStageSolutionNonauto_const.2 hYv)

/-- **Exact symplectic transition matrix of a `GL6` step**: if `Y j` solves the non-autonomous
`GL6` stage system starting from the `j`-th basis column `Pi.single j 1`, then the matrix whose
columns are the `GL6` step outputs belongs to `Matrix.symplecticGroup (Fin N) ℝ`. -/
theorem gl6Tableau_transitionMatrix_mem_symplecticGroup {N : ℕ} [NeZero N]
    (m k : ℝ → Fin N → ℝ) (t₀ h : ℝ)
    (Y : (Fin N ⊕ Fin N) → Fin 3 → (Fin N ⊕ Fin N → ℝ))
    (hY : ∀ j : Fin N ⊕ Fin N, gl6Tableau.IsStageSolutionNonauto
      (fun t φ ↦ chainMatrix (m t) (k t) *ᵥ φ) t₀ h (Pi.single j 1) (Y j)) :
    (Matrix.of fun i j ↦
      gl6Tableau.stageOutNonauto (fun t φ ↦ chainMatrix (m t) (k t) *ᵥ φ) t₀ h
        (Pi.single j 1) (Y j) i) ∈ Matrix.symplecticGroup (Fin N) ℝ := by
  let M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := Matrix.of fun i j ↦
    gl6Tableau.stageOutNonauto (fun t φ ↦ chainMatrix (m t) (k t) *ᵥ φ) t₀ h
      (Pi.single j 1) (Y j) i
  rw [SymplecticGroup.mem_iff']
  ext a b
  have hab := gl6Tableau_canonicalSymplecticForm_stageOutNonauto m k t₀ h (hY a) (hY b)
  have hcol : ∀ c : Fin N ⊕ Fin N,
      gl6Tableau.stageOutNonauto (fun t φ ↦ chainMatrix (m t) (k t) *ᵥ φ) t₀ h
        (Pi.single c 1) (Y c) = M *ᵥ Pi.single c 1 := fun c ↦ by
    ext i; simp [M, Matrix.mulVec_single]
  rw [hcol a, hcol b, canonicalSymplecticForm_apply, canonicalSymplecticForm_apply,
    ← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.single_vecMul, one_smul,
    dotProduct_single, mul_one, Matrix.mulVec_single_one, single_dotProduct, one_mul] at hab
  exact hab

end GL6

/-! ### Concrete Non-Vacuity Witnesses (`N = 2 = 2 * 1`) -/

section Witness

/-- **Symplectic Euler non-vacuity on `N = 2`**: on `(witnessModMass, witnessModStiff)`, every
multi-step symplectic Euler propagator belongs to `Matrix.symplecticGroup (Fin 2) ℝ` with unit
determinant. -/
theorem witnessMod_symplecticEulerApprox_mem_symplecticGroup (t : ℕ → ℝ) (n : ℕ) :
    symplecticEulerApprox witnessModMass witnessModStiff t n ∈
      Matrix.symplecticGroup (Fin 2) ℝ ∧
    (symplecticEulerApprox witnessModMass witnessModStiff t n).det = 1 :=
  ⟨symplecticEulerApprox_mem_symplecticGroup witnessModMass witnessModStiff t n,
   det_symplecticEulerApprox witnessModMass witnessModStiff t n⟩

/-- **`GL6` non-vacuity on `N = 2` with positive step size**: on `(witnessModMass,
witnessModStiff)`, for every initial time `t₀ : ℝ` there exists a positive step size `h > 0` and
stage family `Y` solving the `GL6` stage equations whose transition matrix lies in
`Matrix.symplecticGroup (Fin 2) ℝ`. -/
theorem witnessMod_exists_pos_gl6Tableau_symplecticGroup (t₀ : ℝ) :
    ∃ h > 0, ∃ Y : (Fin (2 * 1) ⊕ Fin (2 * 1)) → Fin 3 → (Fin (2 * 1) ⊕ Fin (2 * 1) → ℝ),
      (∀ j, gl6Tableau.IsStageSolutionNonauto
        (fun t φ ↦ chainMatrix (witnessModMass t) (witnessModStiff t) *ᵥ φ) t₀ h
        (Pi.single j 1) (Y j)) ∧
      (Matrix.of fun i j ↦
        gl6Tableau.stageOutNonauto
          (fun t φ ↦ chainMatrix (witnessModMass t) (witnessModStiff t) *ᵥ φ) t₀ h
          (Pi.single j 1) (Y j) i) ∈ Matrix.symplecticGroup (Fin 2) ℝ := by
  let A : ℝ → Matrix (Fin (2 * 1) ⊕ Fin (2 * 1)) (Fin (2 * 1) ⊕ Fin (2 * 1)) ℝ :=
    fun t ↦ chainMatrix (witnessModMass t) (witnessModStiff t)
  have hcont : Continuous A := by
    dsimp only [A]; rw [witnessModMass_def, witnessModStiff_def]
    exact continuous_chainMatrix (continuous_progMod (c := 1) 2 1 2 1)
      (continuous_progMod (c := 1) 2 1 2 1)
      (fun t n ↦ (progMod_pos (c := 1) (by norm_num) 2 1 t n).ne')
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := t₀ - 1) (b := t₀ + 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  let M : ℝ := max L 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  let D : ℝ := max gl6Tableau.rowSumNorm 1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  let h : ℝ := min (1 / 2) ((1 / 2) / (D * M))
  have hh_pos : 0 < h := lt_min (by norm_num) (div_pos (by norm_num) (mul_pos hD_pos hM_pos))
  have hh_le_half : h ≤ 1 / 2 := min_le_left _ _
  have hlip : ∀ j : Fin 3, ∀ u v : Fin (2 * 1) ⊕ Fin (2 * 1) → ℝ,
      ‖A (t₀ + h * gl6Tableau.nodes j) *ᵥ u - A (t₀ + h * gl6Tableau.nodes j) *ᵥ v‖ ≤
        M * ‖u - v‖ := by
    intro j u v
    have hc_mem : gl6Tableau.nodes j ∈ Set.Icc (0 : ℝ) 1 := by
      rw [gl6Tableau_nodes_eq_gaussLegendreUnitNodes]
      exact Quadrature.gaussLegendreUnitNodes_mem_Icc 2 j
    have ht_mem : t₀ + h * gl6Tableau.nodes j ∈ Set.Icc (t₀ - 1) (t₀ + 1) := by
      refine ⟨?_, ?_⟩
      · nlinarith [hc_mem.1, hh_pos]
      · nlinarith [hc_mem.2, hh_le_half, hh_pos]
    have hnormA : ‖A (t₀ + h * gl6Tableau.nodes j)‖ ≤ M :=
      (hL _ ht_mem).trans (le_max_left L 1)
    rw [← Matrix.mulVec_sub]
    exact (Matrix.linfty_opNorm_mulVec _ (u - v)).trans
      (mul_le_mul_of_nonneg_right hnormA (norm_nonneg _))
  have hcontr : |h| * gl6Tableau.rowSumNorm * M ≤ 1 / 2 := by
    rw [abs_of_pos hh_pos]
    have hh_bound : h ≤ (1 / 2) / (D * M) := min_le_right _ _
    have hrow : gl6Tableau.rowSumNorm ≤ D := le_max_left _ 1
    calc h * gl6Tableau.rowSumNorm * M ≤ h * (D * M) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hrow hM_pos.le) hh_pos.le
      _ ≤ ((1 / 2) / (D * M)) * (D * M) :=
          mul_le_mul_of_nonneg_right hh_bound (mul_pos hD_pos hM_pos).le
      _ = 1 / 2 := div_mul_cancel₀ _ (mul_pos hD_pos hM_pos).ne'
  have hex : ∀ j : Fin (2 * 1) ⊕ Fin (2 * 1), ∃ Yj,
      gl6Tableau.IsStageSolutionNonauto (fun t φ ↦ A t *ᵥ φ) t₀ h (Pi.single j 1) Yj := fun j ↦
    (gl6Tableau.existsUnique_isStageSolutionNonauto hlip hM_pos.le
      ⟨by norm_num, by norm_num⟩ hcontr (Pi.single j 1)).exists
  choose Y hY using hex
  exact ⟨h, hh_pos, Y, hY, gl6Tableau_transitionMatrix_mem_symplecticGroup
    witnessModMass witnessModStiff t₀ h Y hY⟩

end Witness

end Papers.arxiv_2211_06294
