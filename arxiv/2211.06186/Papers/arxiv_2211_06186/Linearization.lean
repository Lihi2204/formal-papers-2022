module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rasulov Xaydar Raupovich, "Qualitative
   analysis of strictly non-Volterra quadratic dynamical systems with continuous time",
   arXiv:2211.06186v2, https://arxiv.org/abs/2211.06186, DOI: https://doi.org/10.46298/cm.10528.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HyperbolicSaddle
public import Papers.arxiv_2211_06186.System

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Jacobian Linearization, Hyperbolic Saddle Structure, and Linearized Flow at M₂

This module formalizes the local linearization analysis at the interior equilibrium
$M_2 = (1/3, 1/3, 1/3)$ in Section 3 (equations (6)–(9) and Definition 2) of
`CiM-798-Rasulov.tex` (`arXiv:2211.06186v2`):

1. **Jacobian matrix $A$ at $M_2$**: `rasulovJacobianM2`, proof that `rasulovField` is Fréchet
   differentiable at `eqM2` with derivative `rasulovJacobianM2.mulVecLin.toContinuousLinearMap`,
   determinant $\det A = 4 \neq 0$, characteristic polynomial $(\lambda + 2)^2 (\lambda - 1)$,
   spectrum $\{-2, 1\}$, and explicit stable/unstable eigenspaces.
2. **Hyperbolic saddle & instability in $\mathbb{R}^3$ (Definition 2)**: canonical
   `Matrix.IsSpectrallyHyperbolic`, `Matrix.IsSpectrallyHyperbolicSaddle`,
   `ODE.IsHyperbolicEquilibrium`, and `ODE.IsHyperbolicSaddle` instances for `rasulovJacobianM2`,
   `shiftedLinearField` at `0`, and `rasulovField` at `eqM2` ($n_+ = 1, n_0 = 0, n_- = 2$),
   together with nonlinear Lyapunov instability of `eqM2` in $\mathbb{R}^3$.
3. **Linearized systems `(6)`–`(7)` and explicit general solutions `(8)`–`(9)`**:
   `linearizedField`, `shiftedLinearField`, `linearizedGeneralSol`, `linearizedSimplexSol`,
   uniqueness on $\mathbb{R}$, simplex-plane characterization $C_2 = 0$, exponential convergence
   to $M_2$, non-uniqueness from `x₁(0)` alone, and uniqueness on the invariant line $x_1 = x_2$.

## Main declarations

* `Papers.arxiv_2211_06186.rasulovJacobianM2`,
  `Papers.arxiv_2211_06186.hasFDerivAt_rasulovField_eqM2`,
  `Papers.arxiv_2211_06186.det_rasulovJacobianM2`,
  `Papers.arxiv_2211_06186.charpoly_rasulovJacobianM2`,
  `Papers.arxiv_2211_06186.eigenvalue_rasulovJacobianM2_iff`,
  `Papers.arxiv_2211_06186.charpoly_map_complex_rasulovJacobianM2`.
* `Papers.arxiv_2211_06186.isSpectrallyHyperbolic_rasulovJacobianM2`,
  `Papers.arxiv_2211_06186.isSpectrallyHyperbolicSaddle_rasulovJacobianM2`,
  `Papers.arxiv_2211_06186.isHyperbolicEquilibrium_shiftedLinearField_zero`,
  `Papers.arxiv_2211_06186.isHyperbolicSaddle_shiftedLinearField_zero`,
  `Papers.arxiv_2211_06186.isHyperbolicEquilibrium_rasulovField_eqM2`,
  `Papers.arxiv_2211_06186.isHyperbolicSaddle_rasulovField_eqM2`,
  `Papers.arxiv_2211_06186.not_isLyapunovStable_rasulovField_eqM2`.
* `Papers.arxiv_2211_06186.linearizedField`, `Papers.arxiv_2211_06186.shiftedLinearField`,
  `Papers.arxiv_2211_06186.linearizedGeneralSol`,
  `Papers.arxiv_2211_06186.linearizedGeneralSol_unique`,
  `Papers.arxiv_2211_06186.linearizedSimplexSol`,
  `Papers.arxiv_2211_06186.tendsto_linearizedSimplexSol_atTop`,
  `Papers.arxiv_2211_06186.linearizedSimplexSol_not_unique_of_coord_one`,
  `Papers.arxiv_2211_06186.linearizedSimplexSol_unique_of_coord_eq`.

## Source correspondence

* `CiM-798-Rasulov.tex`, Section 3:
  * Jacobian matrix $A$ at $M_2$ and $\det |A| = 4 \neq 0$: `rasulovJacobianM2`,
    `hasFDerivAt_rasulovField_eqM2`, `det_rasulovJacobianM2`.
  * Eigenvalues $\lambda_{1,2} = -2, \lambda_3 = 1$ and instability of $M_2$:
    `charpoly_rasulovJacobianM2`, `eigenvalue_rasulovJacobianM2_iff`,
    `charpoly_map_complex_rasulovJacobianM2`, `not_isLyapunovStable_rasulovField_eqM2`.
  * Definition 2 (hyperbolic equilibrium and hyperbolic saddle):
    `isSpectrallyHyperbolic_rasulovJacobianM2`, `isSpectrallyHyperbolicSaddle_rasulovJacobianM2`,
    `isHyperbolicEquilibrium_shiftedLinearField_zero`,
    `isHyperbolicSaddle_shiftedLinearField_zero`,
    `isHyperbolicEquilibrium_rasulovField_eqM2`, `isHyperbolicSaddle_rasulovField_eqM2`.
  * Linearized systems `(6)`–`(7)` and solutions `(8)`–`(9)`: `linearizedField`,
    `shiftedLinearField`, `linearizedGeneralSol`, `linearizedGeneralSol_unique`,
    `linearizedSimplexSol`, `linearizedGeneralSol_sum_eq_one_iff`,
    `tendsto_linearizedSimplexSol_atTop`, `linearizedSimplexSol_not_unique_of_coord_one`,
    `linearizedSimplexSol_eq_of_coord_eq`, `linearizedSimplexSol_unique_of_coord_eq`.
-/

public section

namespace Papers.arxiv_2211_06186

open Filter Function Matrix Polynomial Set
open scoped Topology

/-! ### 1. Jacobian Matrix at M₂ and Spectral Analysis -/

section Jacobian

/-- The Jacobian matrix $A = Df(M_2)$ of `rasulovField` at $M_2 = (1/3, 1/3, 1/3)$, with $-1$ on
the diagonal and $1$ off the diagonal. -/
@[expose] def rasulovJacobianM2 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then -1 else 1

theorem rasulovJacobianM2_def :
    rasulovJacobianM2 = Matrix.of fun i j ↦ if i = j then -1 else 1 := rfl

@[simp, grind =]
theorem rasulovJacobianM2_apply (i j : Fin 3) :
    rasulovJacobianM2 i j = if i = j then -1 else 1 := rfl

/-- Action of `rasulovJacobianM2` on a vector `u : Fin 3 → ℝ`. -/
theorem rasulovJacobianM2_mulVec (u : Fin 3 → ℝ) :
    rasulovJacobianM2 *ᵥ u =
      ![-u 0 + u 1 + u 2, u 0 - u 1 + u 2, u 0 + u 1 - u 2] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rasulovJacobianM2_apply] <;>
    ring

/-- The vector field `rasulovField` is Fréchet differentiable at `eqM2` with derivative
`rasulovJacobianM2.mulVecLin.toContinuousLinearMap`. -/
theorem hasFDerivAt_rasulovField_eqM2 :
    HasFDerivAt rasulovField rasulovJacobianM2.mulVecLin.toContinuousLinearMap eqM2 := by
  let p : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j
  have hp : ∀ j : Fin 3, HasFDerivAt (fun x : Fin 3 → ℝ ↦ x j) (p j) eqM2 :=
    fun j ↦ (p j).hasFDerivAt
  have hd0 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ rasulovField x 0)
      (-p 0 + p 1 + p 2) eqM2 := by
    have hraw : HasFDerivAt (fun x : Fin 3 → ℝ ↦
        (1 / 2 : ℝ) * x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 + 2 * x 1 * x 2 - x 0) _ eqM2 :=
      (((hp 1).pow 2).const_mul (1 / 2 : ℝ)).add (((hp 2).pow 2).const_mul (1 / 2 : ℝ))
        |>.add (((hp 1).const_mul 2).mul (hp 2)) |>.sub (hp 0)
    have hfn : (fun x : Fin 3 → ℝ ↦ rasulovField x 0) =
        fun x : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 + 2 * x 1 * x 2 - x 0 :=
      funext rasulovField_zero
    rw [hfn]
    refine hraw.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    simp [p, eqM2_apply]
    ring
  have hd1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ rasulovField x 1)
      (p 0 - p 1 + p 2) eqM2 := by
    have hraw : HasFDerivAt (fun x : Fin 3 → ℝ ↦
        (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 + 2 * x 0 * x 2 - x 1) _ eqM2 :=
      (((hp 0).pow 2).const_mul (1 / 2 : ℝ)).add (((hp 2).pow 2).const_mul (1 / 2 : ℝ))
        |>.add (((hp 0).const_mul 2).mul (hp 2)) |>.sub (hp 1)
    have hfn : (fun x : Fin 3 → ℝ ↦ rasulovField x 1) =
        fun x : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 + 2 * x 0 * x 2 - x 1 :=
      funext rasulovField_one
    rw [hfn]
    refine hraw.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    simp [p, eqM2_apply]
    ring
  have hd2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ rasulovField x 2)
      (p 0 + p 1 - p 2) eqM2 := by
    have hraw : HasFDerivAt (fun x : Fin 3 → ℝ ↦
        (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 + 2 * x 0 * x 1 - x 2) _ eqM2 :=
      (((hp 0).pow 2).const_mul (1 / 2 : ℝ)).add (((hp 1).pow 2).const_mul (1 / 2 : ℝ))
        |>.add (((hp 0).const_mul 2).mul (hp 1)) |>.sub (hp 2)
    have hfn : (fun x : Fin 3 → ℝ ↦ rasulovField x 2) =
        fun x : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 + 2 * x 0 * x 1 - x 2 :=
      funext rasulovField_two
    rw [hfn]
    refine hraw.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    simp [p, eqM2_apply]
    ring
  let f' : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ![-p 0 + p 1 + p 2, p 0 - p 1 + p 2, p 0 + p 1 - p 2]
  have hpi : HasFDerivAt (fun x : Fin 3 → ℝ ↦ fun k : Fin 3 ↦ rasulovField x k)
      (ContinuousLinearMap.pi f') eqM2 := by
    refine hasFDerivAt_pi.mpr fun k ↦ ?_
    fin_cases k
    · exact hd0
    · exact hd1
    · exact hd2
  refine hpi.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun u ↦ ?_
  ext k
  fin_cases k
  all_goals simp [f', p, rasulovJacobianM2_mulVec]

/-- The determinant of `rasulovJacobianM2` equals `4` (in particular,
`rasulovJacobianM2.det ≠ 0`). -/
@[simp]
theorem det_rasulovJacobianM2 : rasulovJacobianM2.det = 4 := by
  rw [Matrix.det_fin_three]
  norm_num [rasulovJacobianM2_apply]

/-- The characteristic polynomial of `rasulovJacobianM2` factors as `(X + 2)^2 * (X - 1)`. -/
theorem charpoly_rasulovJacobianM2 :
    rasulovJacobianM2.charpoly = (X + C (2 : ℝ)) ^ 2 * (X - C (1 : ℝ)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, rasulovJacobianM2_apply, Fin.isValue, ↓reduceIte,
    zero_ne_one, one_ne_zero, map_ofNat, map_one]
  norm_num
  ring

/-- The real eigenvalues of `rasulovJacobianM2` are `-2` (multiplicity 2) and `1`
(multiplicity 1). -/
theorem eigenvalue_rasulovJacobianM2_iff (μ : ℝ) :
    Polynomial.aeval μ rasulovJacobianM2.charpoly = 0 ↔ μ = -2 ∨ μ = 1 := by
  rw [charpoly_rasulovJacobianM2, map_mul, map_pow, map_add, map_sub, aeval_X, aeval_C, aeval_C]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact Or.inl (by norm_num)
    · exact Or.inr rfl

/-- The diagonal direction `![1, 1, 1]` is an eigenvector of `rasulovJacobianM2` with eigenvalue
`1`. -/
theorem rasulovJacobianM2_mulVec_unstable :
    rasulovJacobianM2 *ᵥ (![1, 1, 1] : Fin 3 → ℝ) = (1 : ℝ) • ![1, 1, 1] := by
  rw [rasulovJacobianM2_mulVec]
  ext i
  fin_cases i <;> simp

/-- Every vector `w : Fin 3 → ℝ` in the zero-sum subspace `w 0 + w 1 + w 2 = 0` is an eigenvector
of `rasulovJacobianM2` with eigenvalue `-2`. -/
theorem rasulovJacobianM2_mulVec_stable {w : Fin 3 → ℝ} (hsum : w 0 + w 1 + w 2 = 0) :
    rasulovJacobianM2 *ᵥ w = (-2 : ℝ) • w := by
  rw [rasulovJacobianM2_mulVec]
  ext i
  fin_cases i <;> simp <;> linarith

/-- The complex characteristic polynomial of `rasulovJacobianM2` factors as
`(X + 2)^2 * (X - 1)`. -/
theorem charpoly_map_complex_rasulovJacobianM2 :
    (rasulovJacobianM2.map Complex.ofReal).charpoly =
      (X + C (2 : ℂ)) ^ 2 * (X - C (1 : ℂ)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.map_apply, rasulovJacobianM2_apply, Fin.isValue,
    ↓reduceIte, zero_ne_one, one_ne_zero, Complex.ofReal_neg, Complex.ofReal_one,
    map_ofNat, map_one]
  norm_num
  ring

end Jacobian

/-! ### 2. Linearized Systems (6)–(7) and Hyperbolic Saddle Structure (Definition 2) -/

section LinearizedAndSaddle

/-- Linearized vector field `(6)` around $M_2 = (1/3, 1/3, 1/3)$. -/
@[expose] noncomputable def linearizedField (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-x 0 + x 1 + x 2 - 1 / 3,
    x 0 - x 1 + x 2 - 1 / 3,
    x 0 + x 1 - x 2 - 1 / 3]

theorem linearizedField_def :
    linearizedField = fun x : Fin 3 → ℝ ↦
      ![-x 0 + x 1 + x 2 - 1 / 3,
        x 0 - x 1 + x 2 - 1 / 3,
        x 0 + x 1 - x 2 - 1 / 3] := rfl

@[simp, grind =]
theorem linearizedField_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    linearizedField x i =
      (![-x 0 + x 1 + x 2 - 1 / 3,
        x 0 - x 1 + x 2 - 1 / 3,
        x 0 + x 1 - x 2 - 1 / 3] : Fin 3 → ℝ) i := rfl

/-- Shifted linear vector field `(7)` in coordinates `u = x - eqM2`. -/
@[expose] def shiftedLinearField (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-u 0 + u 1 + u 2, u 0 - u 1 + u 2, u 0 + u 1 - u 2]

theorem shiftedLinearField_def :
    shiftedLinearField = fun u : Fin 3 → ℝ ↦
      ![-u 0 + u 1 + u 2, u 0 - u 1 + u 2, u 0 + u 1 - u 2] := rfl

@[simp, grind =]
theorem shiftedLinearField_apply (u : Fin 3 → ℝ) (i : Fin 3) :
    shiftedLinearField u i =
      (![-u 0 + u 1 + u 2, u 0 - u 1 + u 2, u 0 + u 1 - u 2] : Fin 3 → ℝ) i := rfl

/-- Equivalence between `linearizedField` and `shiftedLinearField` via translation by `eqM2`. -/
theorem linearizedField_eq_shiftedLinearField (x : Fin 3 → ℝ) :
    linearizedField x = shiftedLinearField (x - eqM2) ∧
      shiftedLinearField (x - eqM2) = rasulovJacobianM2 *ᵥ (x - eqM2) := by
  refine ⟨?_, (rasulovJacobianM2_mulVec (x - eqM2)).symm⟩
  ext i
  fin_cases i <;>
    simp [linearizedField_apply, shiftedLinearField_apply, eqM2_apply] <;>
    ring

private lemma aeval_complex_charpoly_rasulovJacobianM2_iff (z : ℂ) :
    Polynomial.aeval z rasulovJacobianM2.charpoly = 0 ↔ z = -2 ∨ z = 1 := by
  rw [charpoly_rasulovJacobianM2, map_mul, map_pow, map_add, map_sub,
    Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C]
  simp only [map_ofNat, map_one, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inl (eq_neg_of_add_eq_zero_left h)
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact Or.inl (by norm_num)
    · exact Or.inr rfl

/-- `rasulovJacobianM2` is spectrally hyperbolic (`n₀ = 0`: no eigenvalues on the imaginary
axis). -/
theorem isSpectrallyHyperbolic_rasulovJacobianM2 :
    Matrix.IsSpectrallyHyperbolic rasulovJacobianM2 := by
  rw [Matrix.isSpectrallyHyperbolic_iff]
  intro z hz
  rcases (aeval_complex_charpoly_rasulovJacobianM2_iff z).mp hz with rfl | rfl <;> norm_num

/-- `rasulovJacobianM2` is a spectrally hyperbolic saddle (`n₊ = 1`, `n₀ = 0`, `n₋ = 2`). -/
theorem isSpectrallyHyperbolicSaddle_rasulovJacobianM2 :
    Matrix.IsSpectrallyHyperbolicSaddle rasulovJacobianM2 := by
  refine Matrix.isSpectrallyHyperbolicSaddle_iff.mpr
    ⟨isSpectrallyHyperbolic_rasulovJacobianM2, ?_, ?_⟩
  · exact ⟨1, (aeval_complex_charpoly_rasulovJacobianM2_iff 1).mpr (Or.inr rfl), by norm_num⟩
  · exact ⟨-2, (aeval_complex_charpoly_rasulovJacobianM2_iff (-2)).mpr (Or.inl rfl), by norm_num⟩

private lemma shiftedLinearField_eq_mulVecLin :
    shiftedLinearField =
      fun u : Fin 3 → ℝ ↦
        (LinearMap.toContinuousLinearMap rasulovJacobianM2.mulVecLin) u := by
  ext u i
  fin_cases i <;>
    simp [shiftedLinearField_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      rasulovJacobianM2_apply] <;>
    ring

private lemma shiftedLinearField_zero_eq : shiftedLinearField 0 = 0 := by
  ext i; fin_cases i <;> simp [shiftedLinearField_apply]

private lemma hasFDerivAt_shiftedLinearField_zero :
    HasFDerivAt shiftedLinearField
      (LinearMap.toContinuousLinearMap rasulovJacobianM2.mulVecLin) 0 := by
  rw [shiftedLinearField_eq_mulVecLin]
  exact (LinearMap.toContinuousLinearMap rasulovJacobianM2.mulVecLin).hasFDerivAt

/-- Definition 2: the origin `0` is a hyperbolic equilibrium of the shifted linear system `(7)`. -/
theorem isHyperbolicEquilibrium_shiftedLinearField_zero :
    ODE.IsHyperbolicEquilibrium shiftedLinearField 0 :=
  (ODE.isHyperbolicEquilibrium_matrix_iff shiftedLinearField_zero_eq
    hasFDerivAt_shiftedLinearField_zero).mpr isSpectrallyHyperbolic_rasulovJacobianM2

/-- Definition 2: the origin `0` is a hyperbolic saddle of the shifted linear system `(7)`. -/
theorem isHyperbolicSaddle_shiftedLinearField_zero :
    ODE.IsHyperbolicSaddle shiftedLinearField 0 :=
  (ODE.isHyperbolicSaddle_matrix_iff shiftedLinearField_zero_eq
    hasFDerivAt_shiftedLinearField_zero).mpr isSpectrallyHyperbolicSaddle_rasulovJacobianM2

/-- Definition 2: `eqM2 = (1/3, 1/3, 1/3)` is a hyperbolic equilibrium of `rasulovField` in
`ℝ³`. -/
theorem isHyperbolicEquilibrium_rasulovField_eqM2 :
    ODE.IsHyperbolicEquilibrium rasulovField eqM2 :=
  (ODE.isHyperbolicEquilibrium_matrix_iff rasulovField_equilibria.2.1
    hasFDerivAt_rasulovField_eqM2).mpr isSpectrallyHyperbolic_rasulovJacobianM2

/-- Definition 2: `eqM2 = (1/3, 1/3, 1/3)` is a hyperbolic saddle of `rasulovField` in `ℝ³`. -/
theorem isHyperbolicSaddle_rasulovField_eqM2 :
    ODE.IsHyperbolicSaddle rasulovField eqM2 :=
  (ODE.isHyperbolicSaddle_matrix_iff rasulovField_equilibria.2.1
    hasFDerivAt_rasulovField_eqM2).mpr isSpectrallyHyperbolicSaddle_rasulovJacobianM2

/-- Because `eqM2` is a hyperbolic saddle of the smooth vector field `rasulovField`, `eqM2` is
not Lyapunov stable in `Fin 3 → ℝ`. -/
theorem not_isLyapunovStable_rasulovField_eqM2 :
    ¬ ODE.IsLyapunovStable rasulovField eqM2 := by
  have h1 : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  exact isHyperbolicSaddle_rasulovField_eqM2.not_isLyapunovStable_of_contDiffAt
    (contDiff_rasulovField.of_le h1).contDiffAt

end LinearizedAndSaddle

/-! ### 3. General and Simplex-Restricted Solutions (8)–(9) -/

section LinearizedSolutions

/-- General closed-form solution `(8)` of the linearized system `(6)` parameterized by
constants `C₀, C₁, C₂ : ℝ`. -/
@[expose] noncomputable def linearizedGeneralSol (C₀ C₁ C₂ t : ℝ) : Fin 3 → ℝ :=
  ![1 / 3 - (C₀ + C₁) * Real.exp (-2 * t) + C₂ * Real.exp t,
    1 / 3 + C₀ * Real.exp (-2 * t) + C₂ * Real.exp t,
    1 / 3 + C₁ * Real.exp (-2 * t) + C₂ * Real.exp t]

theorem linearizedGeneralSol_def :
    linearizedGeneralSol = fun C₀ C₁ C₂ t : ℝ ↦
      ![1 / 3 - (C₀ + C₁) * Real.exp (-2 * t) + C₂ * Real.exp t,
        1 / 3 + C₀ * Real.exp (-2 * t) + C₂ * Real.exp t,
        1 / 3 + C₁ * Real.exp (-2 * t) + C₂ * Real.exp t] := rfl

@[simp, grind =]
theorem linearizedGeneralSol_apply (C₀ C₁ C₂ t : ℝ) (i : Fin 3) :
    linearizedGeneralSol C₀ C₁ C₂ t i =
      (![1 / 3 - (C₀ + C₁) * Real.exp (-2 * t) + C₂ * Real.exp t,
        1 / 3 + C₀ * Real.exp (-2 * t) + C₂ * Real.exp t,
        1 / 3 + C₁ * Real.exp (-2 * t) + C₂ * Real.exp t] : Fin 3 → ℝ) i := rfl

/-- `linearizedGeneralSol C₀ C₁ C₂` solves the linearized system `(6)` for all `t : ℝ`. -/
theorem hasDerivAt_linearizedGeneralSol (C₀ C₁ C₂ t : ℝ) :
    HasDerivAt (linearizedGeneralSol C₀ C₁ C₂)
      (linearizedField (linearizedGeneralSol C₀ C₁ C₂ t)) t := by
  rw [hasDerivAt_pi]
  have hd_neg : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  have hd_pos : HasDerivAt (fun s : ℝ ↦ Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
  intro k
  fin_cases k
  · have h0 := ((hasDerivAt_const t (1 / 3 : ℝ)).sub (hd_neg.const_mul (C₀ + C₁))).add
      (hd_pos.const_mul C₂)
    refine h0.congr_deriv ?_
    simp [linearizedField_apply, linearizedGeneralSol_apply]
    ring
  · have h1 := ((hasDerivAt_const t (1 / 3 : ℝ)).add (hd_neg.const_mul C₀)).add
      (hd_pos.const_mul C₂)
    refine h1.congr_deriv ?_
    simp [linearizedField_apply, linearizedGeneralSol_apply]
    ring
  · have h2 := ((hasDerivAt_const t (1 / 3 : ℝ)).add (hd_neg.const_mul C₁)).add
      (hd_pos.const_mul C₂)
    refine h2.congr_deriv ?_
    simp [linearizedField_apply, linearizedGeneralSol_apply]
    ring

/-- Every differentiable solution `x : ℝ → Fin 3 → ℝ` of the linearized system `(6)` on `ℝ`
equals `linearizedGeneralSol C₀ C₁ C₂` with `C₂ = (x 0 0 + x 0 1 + x 0 2 - 1) / 3`,
`C₀ = x 0 1 - 1/3 - C₂`, and `C₁ = x 0 2 - 1/3 - C₂`. -/
theorem linearizedGeneralSol_unique {x : ℝ → Fin 3 → ℝ}
    (hx : ∀ t : ℝ, HasDerivAt x (linearizedField (x t)) t) :
    ∀ t : ℝ, x t =
      linearizedGeneralSol
        ((3 * x 0 1 - (x 0 0 + x 0 1 + x 0 2)) / 3)
        ((3 * x 0 2 - (x 0 0 + x 0 1 + x 0 2)) / 3)
        ((x 0 0 + x 0 1 + x 0 2 - 1) / 3) t := by
  have hx_i : ∀ (i : Fin 3) (t : ℝ), HasDerivAt (fun s ↦ x s i) (linearizedField (x t) i) t :=
    fun i t ↦ (hasDerivAt_pi.mp (hx t)) i
  have hsum_d : ∀ t : ℝ, HasDerivAt (fun s ↦ x s 0 + x s 1 + x s 2 - 1)
      (1 * (x t 0 + x t 1 + x t 2 - 1)) t := fun t ↦ by
    refine (((hx_i 0 t).add (hx_i 1 t)).add (hx_i 2 t)).sub_const 1 |>.congr_deriv ?_
    simp [linearizedField_apply]
    ring
  have hsum_eq : ∀ t : ℝ, x t 0 + x t 1 + x t 2 - 1 =
      (x 0 0 + x 0 1 + x 0 2 - 1) * Real.exp (1 * t) := fun t ↦ by
    have h := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_univ
      continuousOn_const (fun u _ ↦ (hsum_d u).hasDerivWithinAt) (Set.mem_univ 0) (Set.mem_univ t)
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
  have hdiff_d : ∀ (i : Fin 3) (t : ℝ),
      HasDerivAt (fun s ↦ 3 * x s i - (x s 0 + x s 1 + x s 2))
        ((-2 : ℝ) * (3 * x t i - (x t 0 + x t 1 + x t 2))) t := fun i t ↦ by
    have hd := ((hx_i i t).const_mul 3).sub (((hx_i 0 t).add (hx_i 1 t)).add (hx_i 2 t))
    refine hd.congr_deriv ?_
    fin_cases i <;> simp [linearizedField_apply] <;> ring
  have hdiff_eq : ∀ (i : Fin 3) (t : ℝ),
      3 * x t i - (x t 0 + x t 1 + x t 2) =
        (3 * x 0 i - (x 0 0 + x 0 1 + x 0 2)) * Real.exp (-2 * t) := fun i t ↦ by
    have h := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_univ
      continuousOn_const (fun u _ ↦ (hdiff_d i u).hasDerivWithinAt) (Set.mem_univ 0)
      (Set.mem_univ t)
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
  intro t
  have hs := hsum_eq t
  have hd1 := hdiff_eq 1 t
  have hd2 := hdiff_eq 2 t
  rw [one_mul] at hs
  ext i
  fin_cases i
  · change x t 0 = 1 / 3 -
        ((3 * x 0 1 - (x 0 0 + x 0 1 + x 0 2)) / 3 +
          (3 * x 0 2 - (x 0 0 + x 0 1 + x 0 2)) / 3) * Real.exp (-2 * t) +
      ((x 0 0 + x 0 1 + x 0 2 - 1) / 3) * Real.exp t
    linear_combination (hs - hd1 - hd2) / 3
  · change x t 1 = 1 / 3 + ((3 * x 0 1 - (x 0 0 + x 0 1 + x 0 2)) / 3) * Real.exp (-2 * t) +
      ((x 0 0 + x 0 1 + x 0 2 - 1) / 3) * Real.exp t
    linear_combination (hs + hd1) / 3
  · change x t 2 = 1 / 3 + ((3 * x 0 2 - (x 0 0 + x 0 1 + x 0 2)) / 3) * Real.exp (-2 * t) +
      ((x 0 0 + x 0 1 + x 0 2 - 1) / 3) * Real.exp t
    linear_combination (hs + hd2) / 3

/-- Simplex-restricted linearized solution `(9)` (`C₂ = 0`). -/
@[expose] noncomputable def linearizedSimplexSol (C₀ C₁ t : ℝ) : Fin 3 → ℝ :=
  linearizedGeneralSol C₀ C₁ 0 t

theorem linearizedSimplexSol_def :
    linearizedSimplexSol = fun C₀ C₁ t : ℝ ↦ linearizedGeneralSol C₀ C₁ 0 t := rfl

@[simp, grind =]
theorem linearizedSimplexSol_apply (C₀ C₁ t : ℝ) (i : Fin 3) :
    linearizedSimplexSol C₀ C₁ t i =
      (![1 / 3 - (C₀ + C₁) * Real.exp (-2 * t),
        1 / 3 + C₀ * Real.exp (-2 * t),
        1 / 3 + C₁ * Real.exp (-2 * t)] : Fin 3 → ℝ) i := by
  fin_cases i <;> simp [linearizedSimplexSol, linearizedGeneralSol_apply]

/-- The general linearized solution `(8)` satisfies `∑ i, x t i = 1` if and only if `C₂ = 0`,
reducing `(8)` to `(9)`. -/
theorem linearizedGeneralSol_sum_eq_one_iff (C₀ C₁ C₂ t : ℝ) :
    (∑ i, linearizedGeneralSol C₀ C₁ C₂ t i = 1) ↔ C₂ = 0 := by
  rw [Fin.sum_univ_three]
  change (1 / 3 - (C₀ + C₁) * Real.exp (-2 * t) + C₂ * Real.exp t) +
      (1 / 3 + C₀ * Real.exp (-2 * t) + C₂ * Real.exp t) +
      (1 / 3 + C₁ * Real.exp (-2 * t) + C₂ * Real.exp t) = 1 ↔ C₂ = 0
  have hexp : Real.exp t ≠ 0 := Real.exp_ne_zero t
  constructor
  · intro h
    have hmul : 3 * C₂ * Real.exp t = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h3 | he
    · linarith
    · exact absurd he hexp
  · rintro rfl
    ring

/-- Every simplex-restricted linearized trajectory `(9)` converges exponentially fast to `eqM2`
as `t → +∞`. -/
theorem tendsto_linearizedSimplexSol_atTop (C₀ C₁ : ℝ) :
    Tendsto (linearizedSimplexSol C₀ C₁) atTop (𝓝 eqM2) := by
  rw [tendsto_pi_nhds]
  intro i
  have hdec : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  fin_cases i
  · simpa [linearizedSimplexSol_apply, eqM2_apply] using
      tendsto_const_nhds.sub (hdec.const_mul (C₀ + C₁))
  · simpa [linearizedSimplexSol_apply, eqM2_apply] using
      tendsto_const_nhds.add (hdec.const_mul C₀)
  · simpa [linearizedSimplexSol_apply, eqM2_apply] using
      tendsto_const_nhds.add (hdec.const_mul C₁)

/-- Two constants `C₀, C₁` in `(9)` cannot uniquely determine the solution to the Cauchy
problem for `(6)` from the single initial coordinate `x₁(0) = v₀` alone. -/
theorem linearizedSimplexSol_not_unique_of_coord_one (v₀ : ℝ) :
    ∃ C₀ C₁ C₀' C₁' : ℝ,
      linearizedSimplexSol C₀ C₁ 0 1 = v₀ ∧
      linearizedSimplexSol C₀' C₁' 0 1 = v₀ ∧
      linearizedSimplexSol C₀ C₁ ≠ linearizedSimplexSol C₀' C₁' := by
  refine ⟨v₀ - 1 / 3, 0, v₀ - 1 / 3, 1, ?_, ?_, ?_⟩
  · simp [linearizedSimplexSol_apply]
  · simp [linearizedSimplexSol_apply]
  · intro h
    have h02 : linearizedSimplexSol (v₀ - 1 / 3) 0 0 2 =
        linearizedSimplexSol (v₀ - 1 / 3) 1 0 2 :=
      congrFun (congrFun h 0) 2
    simp [linearizedSimplexSol_apply] at h02

/-- On the invariant line `x₁ = x₂`, the simplex-restricted linearized solution `(9)` is uniquely
determined by `x₁(0)` (`C₀ = C₁ = x₁(0) - 1/3`). -/
theorem linearizedSimplexSol_eq_of_coord_eq {C₀ C₁ : ℝ}
    (h12 : linearizedSimplexSol C₀ C₁ 0 1 = linearizedSimplexSol C₀ C₁ 0 2) :
    C₀ = C₁ := by
  simp [linearizedSimplexSol_apply] at h12
  linarith

/-- On the simplex plane `x₀ + x₁ + x₂ = 1` with `x₁(0) = x₂(0)`, the Cauchy problem for the
linearized system `(6)` has a unique solution, which preserves `x₁(t) = x₂(t)` for all `t`. -/
theorem linearizedSimplexSol_unique_of_coord_eq {x : ℝ → Fin 3 → ℝ}
    (hx : ∀ t : ℝ, HasDerivAt x (linearizedField (x t)) t)
    (hsum : x 0 0 + x 0 1 + x 0 2 = 1) (h12 : x 0 1 = x 0 2) :
    ∀ t : ℝ, x t = linearizedSimplexSol (x 0 1 - 1 / 3) (x 0 1 - 1 / 3) t ∧ x t 1 = x t 2 := by
  intro t
  have huniq := linearizedGeneralSol_unique hx t
  have hc0 : (3 * x 0 1 - (x 0 0 + x 0 1 + x 0 2)) / 3 = x 0 1 - 1 / 3 := by linarith
  have hc1 : (3 * x 0 2 - (x 0 0 + x 0 1 + x 0 2)) / 3 = x 0 1 - 1 / 3 := by linarith
  have hc2 : (x 0 0 + x 0 1 + x 0 2 - 1) / 3 = 0 := by linarith
  rw [hc0, hc1, hc2] at huniq
  have hsol : x t = linearizedSimplexSol (x 0 1 - 1 / 3) (x 0 1 - 1 / 3) t := huniq
  refine ⟨hsol, ?_⟩
  rw [hsol]
  simp [linearizedSimplexSol_apply]

end LinearizedSolutions

end Papers.arxiv_2211_06186
