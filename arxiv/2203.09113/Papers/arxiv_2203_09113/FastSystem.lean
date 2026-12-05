module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weishi Liu, Hamid Mofidi, "Local
   Hard-Sphere Poisson-Nernst-Planck Models for Ionic Channels with Permanent Charges",
   arXiv:2203.09113 (v1), https://arxiv.org/abs/2203.09113. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2203_09113.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Limiting Fast System: Normal Hyperbolicity and First Integrals

Linearization and normal hyperbolicity of the five-dimensional slow manifold $\mathscr{Z}$,
exact full-$d$ first integrals of `limitingFastField`, and complete sets of first integrals
for the zeroth-order and first-order fast systems (`arXiv:2203.09113v1`, Sections 2–3).

## Main declarations

* `limitingFastJacobian`, `limitingFastJacobian_mulVec`,
  `hasFDerivAt_limitingFastField_of_mem_slowManifold`, `charpoly_limitingFastJacobian`,
  `slowManifoldTangent`, `fastUnstableVec`, `fastStableVec`, `ker_limitingFastJacobian`,
  `lemma_0nh_normalHyperbolicity`: normal hyperbolicity of $\mathscr{Z}$ for any $Q \in \mathbb{R}$.
* `hasDerivAt_psi1Full_limitingFast`, `hasDerivAt_psi2Full_limitingFast`,
  `hasDerivAt_energyFull_limitingFast`, `hasDerivAt_J1_limitingFast`, `hasDerivAt_J2_limitingFast`,
  `hasDerivAt_tau_limitingFast`, `limitingFast_firstIntegrals_constOn`: full-$d$ first integrals.
* `fastZeroOrder_firstIntegrals`, `fastZeroOrder_firstIntegrals_constOn`,
  `fastZeroOrder_firstIntegrals_complete`, `fastFirstOrder_firstIntegrals`,
  `fastFirstOrder_firstIntegrals_constOn`, `fastFirstOrder_firstIntegrals_complete`, and the $Q = 0$
  specializations `fastZeroOrder_Q0_firstIntegrals`, `fastZeroOrder_Q0_firstIntegrals_complete`,
  `fastFirstOrder_Q0_firstIntegrals`, `fastFirstOrder_Q0_firstIntegrals_complete`.

## Source correspondence

* Source: `arXiv:2203.09113v1`, `main.tex`:
  * Section 2, `\eqref{fzero02}`, : `limitingFastJacobian`,
    `hasFDerivAt_limitingFastField_of_mem_slowManifold`, `charpoly_limitingFastJacobian`,
    `slowManifoldTangent`, `fastUnstableVec`, `fastStableVec`, `lemma_0nh_normalHyperbolicity`.
  * Section 3.1, `\eqref{f0th0a}`, `\eqref{f1st0a}`, :
    `fastZeroOrder_Q0_firstIntegrals`, `fastZeroOrder_Q0_firstIntegrals_complete`,
    `fastFirstOrder_Q0_firstIntegrals`, `fastFirstOrder_Q0_firstIntegrals_complete`.
  * Section 3.2, `\eqref{0th12}`, `\eqref{1st12}`, :
    `fastZeroOrder_firstIntegrals`, `fastZeroOrder_firstIntegrals_constOn`,
    `fastZeroOrder_firstIntegrals_complete`, `fastFirstOrder_firstIntegrals`,
    `fastFirstOrder_firstIntegrals_constOn`, `fastFirstOrder_firstIntegrals_complete`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_09113

/-! ### Private matrix-determinant and calculus helpers -/

private lemma det_of_last_row_diag {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hrow : ∀ j : Fin n, M (Fin.last n) j.castSucc = 0) :
    M.det = M (Fin.last n) (Fin.last n) * (M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_row M (Fin.last n), Finset.sum_eq_single (Fin.last n)]
  · simp only [Fin.val_last, Fin.succAbove_last]
    rw [show (-1 : R) ^ (n + n) = 1 by rw [← two_mul]; exact Even.neg_one_pow ⟨n, two_mul n⟩,
      one_mul]
  · intro j _ hj; obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj; simp [hrow k]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma det_of_zero_col_diag {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hcol : ∀ i : Fin n, M i.succ 0 = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero M, Finset.sum_eq_single 0]
  · simp [Fin.succAbove_zero]
  · intro i _ hi; obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi; simp [hcol k]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma hasDerivAt_coord {n : ℕ} {γ : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {ξ : ℝ}
    (hγ : HasDerivAt γ v ξ) (k : Fin n) : HasDerivAt (fun s ↦ γ s k) (v k) ξ := by
  simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).hasFDerivAt.comp_hasDerivAt ξ hγ

private lemma hasFDerivAt_coord {n : ℕ} (k : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ y k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k) x := by
  rw [show (fun y : Fin n → ℝ ↦ y k) =
      ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k) by ext y; rfl]
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).hasFDerivAt

private lemma eq_of_hasDerivAt_zero_on_convex {f : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hf : ∀ ξ ∈ s, HasDerivAt f 0 ξ) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) : f a = f b := by
  have hlt : ∀ {u v : ℝ}, u ∈ s → v ∈ s → u < v → f u = f v := by
    intro u v hu hv huv
    have hsub : Set.Icc u v ⊆ s := hs.ordConnected.out hu hv
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) huv
      (fun x hx ↦ (hf x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hf x (hsub (Set.Ioo_subset_Icc_self hx)))
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr huv.ne')]
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hlt ha hb hab
  · rfl
  · exact (hlt hb ha hba).symm

private lemma hasDerivAt_limitingFast_coords {z₁ z₂ lam Q d ξ : ℝ} {γ : ℝ → Fin 7 → ℝ}
    (hγ : HasDerivAt γ (limitingFastField z₁ z₂ lam Q d (γ ξ)) ξ) :
    HasDerivAt (fun s ↦ γ s 0) (γ ξ 1) ξ ∧
      HasDerivAt (fun s ↦ γ s 1) (-z₁ * γ ξ 2 - z₂ * γ ξ 3 - Q) ξ ∧
      HasDerivAt (fun s ↦ γ s 2) (-f1 z₁ z₂ lam (γ ξ 2) (γ ξ 3) d * γ ξ 1) ξ ∧
      HasDerivAt (fun s ↦ γ s 3) (-f2 z₁ z₂ lam (γ ξ 2) (γ ξ 3) d * γ ξ 1) ξ ∧
      HasDerivAt (fun s ↦ 1 - d * γ s 2 - lam * d * γ s 3)
        (d * f1 z₁ z₂ lam (γ ξ 2) (γ ξ 3) d * γ ξ 1 +
          lam * d * f2 z₁ z₂ lam (γ ξ 2) (γ ξ 3) d * γ ξ 1) ξ := by
  have h2 := by simpa only [limitingFastField_two] using hasDerivAt_coord hγ 2
  have h3 := by simpa only [limitingFastField_three] using hasDerivAt_coord hγ 3
  refine ⟨by simpa only [limitingFastField_zero] using hasDerivAt_coord hγ 0,
    by simpa only [limitingFastField_one] using hasDerivAt_coord hγ 1, h2, h3, ?_⟩
  convert ((hasDerivAt_const ξ (1 : ℝ)).fun_sub (h2.const_mul d)).fun_sub
    (h3.const_mul (lam * d)) using 1; ring

/-! ### Linearization and normal hyperbolicity of the slow manifold -/

/-- Jacobian matrix of `limitingFastField z₁ z₂ lam Q d` at any equilibrium on
`slowManifold z₁ z₂ Q` with concentrations $(c_1, c_2)$ (since $u = 0$ on $\mathscr{Z}$). -/
def limitingFastJacobian (z₁ z₂ lam c₁ c₂ d : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => 1
    | 1, 2 => -z₁ | 1, 3 => -z₂
    | 2, 1 => -f1 z₁ z₂ lam c₁ c₂ d | 3, 1 => -f2 z₁ z₂ lam c₁ c₂ d
    | _, _ => 0

/-- Explicit action of `limitingFastJacobian` on a state vector in $\mathbb{R}^7$. -/
lemma limitingFastJacobian_mulVec (z₁ z₂ lam c₁ c₂ d : ℝ) (v : Fin 7 → ℝ) :
    (limitingFastJacobian z₁ z₂ lam c₁ c₂ d).mulVec v =
      stateVec (v 1) (-z₁ * v 2 - z₂ * v 3)
        (-f1 z₁ z₂ lam c₁ c₂ d * v 1) (-f2 z₁ z₂ lam c₁ c₂ d * v 1) 0 0 0 := by
  ext i
  fin_cases i <;>
    simp [limitingFastJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sub_eq_add_neg]

/-- Fréchet differentiability of `limitingFastField z₁ z₂ lam Q d` at any $p \in \mathscr{Z}$,
with derivative given by `limitingFastJacobian`. -/
theorem hasFDerivAt_limitingFastField_of_mem_slowManifold {z₁ z₂ lam Q d : ℝ} {p : Fin 7 → ℝ}
    (hp : p ∈ slowManifold z₁ z₂ Q) :
    HasFDerivAt (limitingFastField z₁ z₂ lam Q d)
      (Matrix.toLin' (limitingFastJacobian z₁ z₂ lam (p 2) (p 3) d)).toContinuousLinearMap p := by
  have hp1 : p 1 = 0 := (mem_slowManifold_iff.mp hp).1
  set L := (Matrix.toLin' (limitingFastJacobian z₁ z₂ lam (p 2) (p 3) d)).toContinuousLinearMap
  rw [show L = ContinuousLinearMap.pi fun i ↦ (ContinuousLinearMap.proj (R := ℝ) i).comp L by
    ext v i; rfl, hasFDerivAt_pi]
  intro i
  fin_cases i
  · exact (show HasFDerivAt (fun x ↦ limitingFastField z₁ z₂ lam Q d x 0) _ p by
      simpa only [limitingFastField_zero] using hasFDerivAt_coord (1 : Fin 7) p).congr_fderiv
        (by ext v; simp [L, limitingFastJacobian_mulVec])
  · exact (show HasFDerivAt (fun x ↦ limitingFastField z₁ z₂ lam Q d x 1) _ p by
      simpa only [limitingFastField_one] using
        (((hasFDerivAt_coord (2 : Fin 7) p).const_mul (-z₁)).fun_sub
          ((hasFDerivAt_coord (3 : Fin 7) p).const_mul z₂)).sub_const Q).congr_fderiv
        (by ext v; simp [L, limitingFastJacobian_mulVec])
  · have hf1 : DifferentiableAt ℝ (fun x : Fin 7 → ℝ ↦ -f1 z₁ z₂ lam (x 2) (x 3) d) p := by
      rw [show (fun x : Fin 7 → ℝ ↦ -f1 z₁ z₂ lam (x 2) (x 3) d) = fun x ↦ -(z₁ * x 2 -
        (2 * z₁ * x 2 + (1 + lam) * z₂ * x 3) * x 2 * d + (x 2 + lam ^ 2 * x 3) *
        (z₁ * x 2 + z₂ * x 3) * x 2 * d ^ 2) by ext x; rw [f1_def]]; fun_prop
    exact (show HasFDerivAt (fun x ↦ limitingFastField z₁ z₂ lam Q d x 2) _ p by
      simpa only [limitingFastField_two] using
        hf1.hasFDerivAt.fun_mul (hasFDerivAt_coord (1 : Fin 7) p)).congr_fderiv
        (by ext v; simp [L, limitingFastJacobian_mulVec, hp1])
  · have hf2 : DifferentiableAt ℝ (fun x : Fin 7 → ℝ ↦ -f2 z₁ z₂ lam (x 2) (x 3) d) p := by
      rw [show (fun x : Fin 7 → ℝ ↦ -f2 z₁ z₂ lam (x 2) (x 3) d) = fun x ↦ -(z₂ * x 3 -
        (2 * lam * z₂ * x 3 + (1 + lam) * z₁ * x 2) * x 3 * d + (x 2 + lam ^ 2 * x 3) *
        (z₁ * x 2 + z₂ * x 3) * x 3 * d ^ 2) by ext x; rw [f2_def]]; fun_prop
    exact (show HasFDerivAt (fun x ↦ limitingFastField z₁ z₂ lam Q d x 3) _ p by
      simpa only [limitingFastField_three] using
        hf2.hasFDerivAt.fun_mul (hasFDerivAt_coord (1 : Fin 7) p)).congr_fderiv
        (by ext v; simp [L, limitingFastJacobian_mulVec, hp1])
  · exact (show HasFDerivAt (fun x ↦ limitingFastField z₁ z₂ lam Q d x 4) 0 p by
      simpa only [limitingFastField_four] using hasFDerivAt_const (0 : ℝ) p).congr_fderiv
        (by ext v; simp [L, limitingFastJacobian_mulVec])
  · exact (show HasFDerivAt (fun x ↦ limitingFastField z₁ z₂ lam Q d x 5) 0 p by
      simpa only [limitingFastField_five] using hasFDerivAt_const (0 : ℝ) p).congr_fderiv
        (by ext v; simp [L, limitingFastJacobian_mulVec])
  · exact (show HasFDerivAt (fun x ↦ limitingFastField z₁ z₂ lam Q d x 6) 0 p by
      simpa only [limitingFastField_six] using hasFDerivAt_const (0 : ℝ) p).congr_fderiv
        (by ext v; simp [L, limitingFastJacobian_mulVec])

/-- Characteristic polynomial of `limitingFastJacobian`, equal to
$X^5 (X^2 - (z_1 f_1 + z_2 f_2))$. -/
theorem charpoly_limitingFastJacobian (z₁ z₂ lam c₁ c₂ d : ℝ) :
    (limitingFastJacobian z₁ z₂ lam c₁ c₂ d).charpoly =
      Polynomial.X ^ 5 *
        (Polynomial.X ^ 2 -
          Polynomial.C (z₁ * f1 z₁ z₂ lam c₁ c₂ d + z₂ * f2 z₁ z₂ lam c₁ c₂ d)) := by
  rw [Matrix.charpoly]
  set M := (limitingFastJacobian z₁ z₂ lam c₁ c₂ d).charmatrix with hM
  set M6 := M.submatrix Fin.castSucc Fin.castSucc with hM6
  set M5 := M6.submatrix Fin.castSucc Fin.castSucc with hM5
  set M4 := M5.submatrix Fin.castSucc Fin.castSucc with hM4
  have h6 : M.det = Polynomial.X * M6.det := by
    rw [det_of_last_row_diag M fun j ↦ by
      fin_cases j <;> simp [hM, Matrix.charmatrix_apply_ne, limitingFastJacobian],
      show M (Fin.last 6) (Fin.last 6) = Polynomial.X by simp [hM, limitingFastJacobian]]
  have h5 : M6.det = Polynomial.X * M5.det := by
    rw [det_of_last_row_diag M6 fun j ↦ by
      fin_cases j <;> simp [hM6, hM, Matrix.charmatrix_apply_ne, limitingFastJacobian],
      show M6 (Fin.last 5) (Fin.last 5) = Polynomial.X by simp [hM6, hM, limitingFastJacobian]]
  have h4 : M5.det = Polynomial.X * M4.det := by
    rw [det_of_last_row_diag M5 fun j ↦ by
      fin_cases j <;> simp [hM5, hM6, hM, Matrix.charmatrix_apply_ne, limitingFastJacobian],
      show M5 (Fin.last 4) (Fin.last 4) = Polynomial.X by simp [hM5, hM6, hM, limitingFastJacobian]]
  have h0 : M4.det = Polynomial.X * (M4.submatrix Fin.succ Fin.succ).det := by
    rw [det_of_zero_col_diag M4 fun i ↦ by
      fin_cases i <;> simp [hM4, hM5, hM6, hM, Matrix.charmatrix_apply_ne, limitingFastJacobian],
      show M4 0 0 = Polynomial.X by simp [hM4, hM5, hM6, hM, limitingFastJacobian]]
  have hM3 : M4.submatrix Fin.succ Fin.succ =
      Matrix.of fun i j : Fin 3 ↦ match i, j with
        | 0, 0 => Polynomial.X | 0, 1 => Polynomial.C z₁ | 0, 2 => Polynomial.C z₂
        | 1, 0 => Polynomial.C (f1 z₁ z₂ lam c₁ c₂ d) | 1, 1 => Polynomial.X
        | 2, 0 => Polynomial.C (f2 z₁ z₂ lam c₁ c₂ d) | 2, 2 => Polynomial.X | _, _ => 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hM4, hM5, hM6, hM, Matrix.charmatrix_apply_ne, limitingFastJacobian]
  rw [h6, h5, h4, h0, hM3, Matrix.det_fin_three]
  simp only [Matrix.of_apply, map_add, map_mul]
  ring

/-- Five-dimensional tangent space to $\mathscr{Z}$ in $\mathbb{R}^7$:
$\{v \mid v_1 = 0,\; z_1 v_2 + z_2 v_3 = 0\}$. -/
def slowManifoldTangent (z₁ z₂ : ℝ) : Submodule ℝ (Fin 7 → ℝ) where
  carrier := {v | v 1 = 0 ∧ z₁ * v 2 + z₂ * v 3 = 0}
  add_mem' := by
    rintro v w ⟨hv1, hv2⟩ ⟨hw1, hw2⟩
    exact ⟨by simp [hv1, hw1], by simp only [Pi.add_apply]; linear_combination hv2 + hw2⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro a v ⟨hv1, hv2⟩
    exact ⟨by simp [hv1], by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination a * hv2⟩

/-- Membership characterization for `slowManifoldTangent`. -/
@[simp] lemma mem_slowManifoldTangent_iff {z₁ z₂ : ℝ} {v : Fin 7 → ℝ} :
    v ∈ slowManifoldTangent z₁ z₂ ↔ v 1 = 0 ∧ z₁ * v 2 + z₂ * v 3 = 0 := by rfl

/-- Unstable eigenvector of `limitingFastJacobian` for eigenvalue $+\sqrt{z_1 f_1 + z_2 f_2}$. -/
noncomputable def fastUnstableVec (z₁ z₂ lam c₁ c₂ d : ℝ) : Fin 7 → ℝ :=
  stateVec 1 (Real.sqrt (z₁ * f1 z₁ z₂ lam c₁ c₂ d + z₂ * f2 z₁ z₂ lam c₁ c₂ d))
    (-f1 z₁ z₂ lam c₁ c₂ d) (-f2 z₁ z₂ lam c₁ c₂ d) 0 0 0

/-- Definitional equation for `fastUnstableVec`. -/
lemma fastUnstableVec_def (z₁ z₂ lam c₁ c₂ d : ℝ) :
    fastUnstableVec z₁ z₂ lam c₁ c₂ d =
      stateVec 1 (Real.sqrt (z₁ * f1 z₁ z₂ lam c₁ c₂ d + z₂ * f2 z₁ z₂ lam c₁ c₂ d))
        (-f1 z₁ z₂ lam c₁ c₂ d) (-f2 z₁ z₂ lam c₁ c₂ d) 0 0 0 := by rfl

/-- Stable eigenvector of `limitingFastJacobian` for eigenvalue $-\sqrt{z_1 f_1 + z_2 f_2}$. -/
noncomputable def fastStableVec (z₁ z₂ lam c₁ c₂ d : ℝ) : Fin 7 → ℝ :=
  stateVec 1 (-Real.sqrt (z₁ * f1 z₁ z₂ lam c₁ c₂ d + z₂ * f2 z₁ z₂ lam c₁ c₂ d))
    (-f1 z₁ z₂ lam c₁ c₂ d) (-f2 z₁ z₂ lam c₁ c₂ d) 0 0 0

/-- Definitional equation for `fastStableVec`. -/
lemma fastStableVec_def (z₁ z₂ lam c₁ c₂ d : ℝ) :
    fastStableVec z₁ z₂ lam c₁ c₂ d =
      stateVec 1 (-Real.sqrt (z₁ * f1 z₁ z₂ lam c₁ c₂ d + z₂ * f2 z₁ z₂ lam c₁ c₂ d))
        (-f1 z₁ z₂ lam c₁ c₂ d) (-f2 z₁ z₂ lam c₁ c₂ d) 0 0 0 := by rfl

/-- The kernel of `limitingFastJacobian` equals `slowManifoldTangent z₁ z₂`. -/
theorem ker_limitingFastJacobian (z₁ z₂ lam c₁ c₂ d : ℝ) :
    LinearMap.ker (Matrix.toLin' (limitingFastJacobian z₁ z₂ lam c₁ c₂ d)) =
      slowManifoldTangent z₁ z₂ := by
  ext v; simp only [LinearMap.mem_ker, Matrix.toLin'_apply, mem_slowManifoldTangent_iff]
  rw [limitingFastJacobian_mulVec]
  refine ⟨fun h ↦ ?_, fun ⟨hv1, hv23⟩ ↦ ?_⟩
  · have h0 := congrFun h 0; have h1 := congrFun h 1
    simp only [stateVec_zero, stateVec_one, Pi.zero_apply] at h0 h1; exact ⟨h0, by linarith⟩
  · ext i; fin_cases i <;> simp [hv1]; linarith

/-- Normal hyperbolicity of the slow manifold $\mathscr{Z}$ for any permanent charge
$Q \in \mathbb{R}$: at every equilibrium $p \in \mathscr{Z}$ with $c_1, c_2 > 0$,
$1 - d c_1 - \lambda d c_2 \neq 0$, and $(z_1, z_2) \neq (0, 0)$, the linearization of
`limitingFastField` has five-dimensional kernel `slowManifoldTangent z₁ z₂` and a transverse
two-dimensional complement spanned by eigenvectors with eigenvalues $\pm \omega$, $\omega > 0$. -/
theorem lemma_0nh_normalHyperbolicity {z₁ z₂ lam Q d : ℝ} {p : Fin 7 → ℝ}
    (hp : p ∈ slowManifold z₁ z₂ Q) (hc₁ : 0 < p 2) (hc₂ : 0 < p 3)
    (hD : 1 - d * p 2 - lam * d * p 3 ≠ 0) (hz : z₁ ≠ 0 ∨ z₂ ≠ 0) :
    let J := limitingFastJacobian z₁ z₂ lam (p 2) (p 3) d
    let ω := Real.sqrt (z₁ * f1 z₁ z₂ lam (p 2) (p 3) d + z₂ * f2 z₁ z₂ lam (p 2) (p 3) d)
    let vu := fastUnstableVec z₁ z₂ lam (p 2) (p 3) d
    let vs := fastStableVec z₁ z₂ lam (p 2) (p 3) d
    HasFDerivAt (limitingFastField z₁ z₂ lam Q d) (Matrix.toLin' J).toContinuousLinearMap p ∧
      0 < ω ∧ LinearMap.ker (Matrix.toLin' J) = slowManifoldTangent z₁ z₂ ∧
      Module.finrank ℝ (slowManifoldTangent z₁ z₂) = 5 ∧
      (J.mulVec vu = ω • vu ∧ vu ≠ 0) ∧ (J.mulVec vs = (-ω) • vs ∧ vs ≠ 0) ∧
      LinearIndependent ℝ ![vu, vs] ∧
      IsCompl (slowManifoldTangent z₁ z₂) (Submodule.span ℝ {vu, vs}) := by
  intro J ω vu vs
  set s := z₁ * f1 z₁ z₂ lam (p 2) (p 3) d + z₂ * f2 z₁ z₂ lam (p 2) (p 3) d with hs_def
  have hs_pos : 0 < s := z1_f1_add_z2_f2_pos hc₁ hc₂ hD hz
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hs_pos
  have hω_sq : ω * ω = s := Real.mul_self_sqrt hs_pos.le
  have heig : ∀ μ : ℝ, μ * μ = s →
      J.mulVec (stateVec 1 μ (-f1 z₁ z₂ lam (p 2) (p 3) d) (-f2 z₁ z₂ lam (p 2) (p 3) d) 0 0 0) =
        μ • stateVec 1 μ (-f1 z₁ z₂ lam (p 2) (p 3) d) (-f2 z₁ z₂ lam (p 2) (p 3) d) 0 0 0 := by
    intro μ hμ; rw [limitingFastJacobian_mulVec]; ext i; fin_cases i <;> simp [hμ, hs_def] <;> ring
  have hvu_eig : J.mulVec vu = ω • vu := by simpa only [vu, fastUnstableVec_def] using heig ω hω_sq
  have hvs_eig : J.mulVec vs = (-ω) • vs := by
    simpa only [vs, fastStableVec_def] using heig (-ω) (by linear_combination hω_sq)
  have hvu_ne : vu ≠ 0 := fun h ↦ by have := congrFun h 0; simp [vu, fastUnstableVec_def] at this
  have hvs_ne : vs ≠ 0 := fun h ↦ by have := congrFun h 0; simp [vs, fastStableVec_def] at this
  have hli : LinearIndependent ℝ ![vu, vs] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vu, vs, fastUnstableVec_def, fastStableVec_def,
      stateVec_zero, stateVec_one] at h0 h1
    have heq : c 0 = c 1 := sub_eq_zero.mp ((mul_eq_zero.mp
      (by change c 0 * ω + c 1 * -ω = 0 at h1; linarith : (c 0 - c 1) * ω = 0)).resolve_right
      hω_pos.ne')
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    fin_cases i <;> assumption
  have hcompl : IsCompl (slowManifoldTangent z₁ z₂) (Submodule.span ℝ {vu, vs}) := by
    rw [isCompl_iff]; refine ⟨?_, ?_⟩
    · rw [disjoint_iff]; ext v
      simp only [Submodule.mem_inf, mem_slowManifoldTangent_iff, Submodule.mem_bot]
      refine ⟨?_, by rintro rfl; exact ⟨⟨rfl, by simp⟩, Submodule.zero_mem _⟩⟩
      rintro ⟨⟨hv1, hv23⟩, hvspan⟩; obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hvspan
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vu, vs, fastUnstableVec_def,
        fastStableVec_def, stateVec_one, stateVec_two, stateVec_three] at hv1 hv23
      have hab_eq : a = b := sub_eq_zero.mp ((mul_eq_zero.mp
        (by change a * ω + b * -ω = 0 at hv1; linarith : (a - b) * ω = 0)).resolve_right hω_pos.ne')
      have hab_sum : a + b = 0 := by
        linarith [(mul_eq_zero.mp (by rw [hs_def]; linarith : -(a + b) * s = 0)).resolve_right
          hs_pos.ne']
      simp [show a = 0 by linarith, show b = 0 by linarith]
    · rw [codisjoint_iff, eq_top_iff]; intro w _; rw [Submodule.mem_sup]
      let a := (w 1 / ω - (z₁ * w 2 + z₂ * w 3) / s) / 2
      let b := (-w 1 / ω - (z₁ * w 2 + z₂ * w 3) / s) / 2
      refine ⟨w - (a • vu + b • vs), ?_, a • vu + b • vs,
        Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩, sub_add_cancel _ _⟩
      rw [mem_slowManifoldTangent_iff]; refine ⟨?_, ?_⟩
      · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vu, vs,
          fastUnstableVec_def, fastStableVec_def, stateVec_one]
        change w 1 - (a * ω + b * -ω) = 0; dsimp only [a, b]
        field_simp [hω_pos.ne', hs_pos.ne']; ring
      · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vu, vs,
          fastUnstableVec_def, fastStableVec_def, stateVec_two, stateVec_three]
        rw [show z₁ * (w 2 - (a * -f1 z₁ z₂ lam (p 2) (p 3) d + b * -f1 z₁ z₂ lam (p 2) (p 3) d)) +
            z₂ * (w 3 - (a * -f2 z₁ z₂ lam (p 2) (p 3) d + b * -f2 z₁ z₂ lam (p 2) (p 3) d)) =
            z₁ * w 2 + z₂ * w 3 + (a + b) * s by rw [hs_def]; ring]
        dsimp only [a, b]; field_simp [hs_pos.ne']; ring
  have hfinrank : Module.finrank ℝ (slowManifoldTangent z₁ z₂) = 5 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    have hspan_dim : Module.finrank ℝ (Submodule.span ℝ {vu, vs}) = 2 := by
      rw [show Submodule.span ℝ {vu, vs} = Submodule.span ℝ (Set.range ![vu, vs]) by
        congr 1; ext x; simp [or_comm], finrank_span_eq_card hli, Fintype.card_fin]
    have htotal : Module.finrank ℝ (Fin 7 → ℝ) = 7 := Module.finrank_fin_fun ℝ
    omega
  exact ⟨hasFDerivAt_limitingFastField_of_mem_slowManifold hp, hω_pos,
    ker_limitingFastJacobian z₁ z₂ lam (p 2) (p 3) d, hfinrank,
    ⟨hvu_eig, hvu_ne⟩, ⟨hvs_eig, hvs_ne⟩, hli, hcompl⟩

/-! ### Exact full-$d$ first integrals of the limiting fast system -/

/-- Conservation of the exact full-$d$ electrochemical potential $\Psi_1$ along `limitingFastField`
where $c_1 \neq 0$ and $1 - d c_1 - \lambda d c_2 \neq 0$. -/
theorem hasDerivAt_psi1Full_limitingFast {z₁ z₂ lam Q d ξ : ℝ} {γ : ℝ → Fin 7 → ℝ}
    (hγ : HasDerivAt γ (limitingFastField z₁ z₂ lam Q d (γ ξ)) ξ)
    (hc₁ : γ ξ 2 ≠ 0) (hD : 1 - d * γ ξ 2 - lam * d * γ ξ 3 ≠ 0) :
    HasDerivAt (fun s ↦ psi1Full z₁ lam d (γ s 0) (γ s 2) (γ s 3)) 0 ξ := by
  obtain ⟨h0, _, h2, h3, hD_deriv⟩ := hasDerivAt_limitingFast_coords hγ
  have htot := ((h0.const_mul z₁).fun_add (h2.log hc₁)).fun_add
    ((hD_deriv.log hD).fun_neg.fun_add (((h2.fun_add h3).const_mul d).fun_div hD_deriv hD))
  rw [show (fun s ↦ psi1Full z₁ lam d (γ s 0) (γ s 2) (γ s 3)) = fun s ↦ z₁ * γ s 0 +
    Real.log (γ s 2) + (-Real.log (1 - d * γ s 2 - lam * d * γ s 3) +
      d * (γ s 2 + γ s 3) / (1 - d * γ s 2 - lam * d * γ s 3)) by
    ext s; rw [psi1Full_def, muHS_def]]
  convert htot using 1; set D := 1 - d * γ ξ 2 - lam * d * γ ξ 3 with hD_def
  rw [f1_def, f2_def]; field_simp [hc₁, hD, pow_ne_zero 2 hD]; rw [hD_def]; ring

/-- Conservation of the exact full-$d$ electrochemical potential $\Psi_2$ along `limitingFastField`
where $c_2 \neq 0$ and $1 - d c_1 - \lambda d c_2 \neq 0$. -/
theorem hasDerivAt_psi2Full_limitingFast {z₁ z₂ lam Q d ξ : ℝ} {γ : ℝ → Fin 7 → ℝ}
    (hγ : HasDerivAt γ (limitingFastField z₁ z₂ lam Q d (γ ξ)) ξ)
    (hc₂ : γ ξ 3 ≠ 0) (hD : 1 - d * γ ξ 2 - lam * d * γ ξ 3 ≠ 0) :
    HasDerivAt (fun s ↦ psi2Full z₂ lam d (γ s 0) (γ s 2) (γ s 3)) 0 ξ := by
  obtain ⟨h0, _, h2, h3, hD_deriv⟩ := hasDerivAt_limitingFast_coords hγ
  have htot := ((h0.const_mul z₂).fun_add (h3.log hc₂)).fun_add
    ((hD_deriv.log hD).fun_neg.fun_add (((h2.fun_add h3).const_mul (lam * d)).fun_div hD_deriv hD))
  rw [show (fun s ↦ psi2Full z₂ lam d (γ s 0) (γ s 2) (γ s 3)) = fun s ↦ z₂ * γ s 0 +
    Real.log (γ s 3) + (-Real.log (1 - d * γ s 2 - lam * d * γ s 3) +
      lam * d * (γ s 2 + γ s 3) / (1 - d * γ s 2 - lam * d * γ s 3)) by
    ext s; rw [psi2Full_def, muHS_def]]
  convert htot using 1; set D := 1 - d * γ ξ 2 - lam * d * γ ξ 3 with hD_def
  rw [f1_def, f2_def]; field_simp [hc₂, hD, pow_ne_zero 2 hD]; rw [hD_def]; ring

/-- Conservation of the exact full-$d$ mechanical energy integral `energyFull` along
`limitingFastField` where $1 - d c_1 - \lambda d c_2 \neq 0$. -/
theorem hasDerivAt_energyFull_limitingFast {z₁ z₂ lam Q d ξ : ℝ} {γ : ℝ → Fin 7 → ℝ}
    (hγ : HasDerivAt γ (limitingFastField z₁ z₂ lam Q d (γ ξ)) ξ)
    (hD : 1 - d * γ ξ 2 - lam * d * γ ξ 3 ≠ 0) :
    HasDerivAt (fun s ↦ energyFull lam Q d (γ s 0) (γ s 1) (γ s 2) (γ s 3)) 0 ξ := by
  obtain ⟨h0, h1, h2, h3, hD_deriv⟩ := hasDerivAt_limitingFast_coords hγ
  have htot := (((h2.fun_add h3).fun_div hD_deriv hD).fun_sub
    ((h1.pow 2).div_const 2)).fun_sub (h0.const_mul Q)
  rw [show (fun s ↦ energyFull lam Q d (γ s 0) (γ s 1) (γ s 2) (γ s 3)) = fun s ↦
    (γ s 2 + γ s 3) / (1 - d * γ s 2 - lam * d * γ s 3) - γ s 1 ^ 2 / 2 - Q * γ s 0 by
    ext s; rw [energyFull_def]]
  convert htot using 1; set D := 1 - d * γ ξ 2 - lam * d * γ ξ 3 with hD_def
  rw [f1_def, f2_def]; field_simp [hD, pow_ne_zero 2 hD]; rw [hD_def]; ring

/-- Along any solution of `limitingFastField`, the flux coordinate $J_1$ has derivative $0$. -/
theorem hasDerivAt_J1_limitingFast {z₁ z₂ lam Q d ξ : ℝ} {γ : ℝ → Fin 7 → ℝ}
    (hγ : HasDerivAt γ (limitingFastField z₁ z₂ lam Q d (γ ξ)) ξ) :
    HasDerivAt (fun s ↦ γ s 4) 0 ξ := by
  simpa only [limitingFastField_four] using hasDerivAt_coord hγ 4

/-- Along any solution of `limitingFastField`, the flux coordinate $J_2$ has derivative $0$. -/
theorem hasDerivAt_J2_limitingFast {z₁ z₂ lam Q d ξ : ℝ} {γ : ℝ → Fin 7 → ℝ}
    (hγ : HasDerivAt γ (limitingFastField z₁ z₂ lam Q d (γ ξ)) ξ) :
    HasDerivAt (fun s ↦ γ s 5) 0 ξ := by
  simpa only [limitingFastField_five] using hasDerivAt_coord hγ 5

/-- Along any solution of `limitingFastField`, the slow coordinate $\tau$ has derivative $0$. -/
theorem hasDerivAt_tau_limitingFast {z₁ z₂ lam Q d ξ : ℝ} {γ : ℝ → Fin 7 → ℝ}
    (hγ : HasDerivAt γ (limitingFastField z₁ z₂ lam Q d (γ ξ)) ξ) :
    HasDerivAt (fun s ↦ γ s 6) 0 ξ := by
  simpa only [limitingFastField_six] using hasDerivAt_coord hγ 6

/-- All six full-$d$ first integrals of `limitingFastField` are constant on any convex
interval $s \subseteq \mathbb{R}$ where $c_1, c_2, 1 - d c_1 - \lambda d c_2$ do not vanish. -/
theorem limitingFast_firstIntegrals_constOn {z₁ z₂ lam Q d a b : ℝ} {s : Set ℝ}
    {γ : ℝ → Fin 7 → ℝ} (hs : Convex ℝ s)
    (hγ : ∀ ξ ∈ s, HasDerivAt γ (limitingFastField z₁ z₂ lam Q d (γ ξ)) ξ)
    (hc₁ : ∀ ξ ∈ s, γ ξ 2 ≠ 0) (hc₂ : ∀ ξ ∈ s, γ ξ 3 ≠ 0)
    (hD : ∀ ξ ∈ s, 1 - d * γ ξ 2 - lam * d * γ ξ 3 ≠ 0) (ha : a ∈ s) (hb : b ∈ s) :
    psi1Full z₁ lam d (γ a 0) (γ a 2) (γ a 3) = psi1Full z₁ lam d (γ b 0) (γ b 2) (γ b 3) ∧
      psi2Full z₂ lam d (γ a 0) (γ a 2) (γ a 3) = psi2Full z₂ lam d (γ b 0) (γ b 2) (γ b 3) ∧
      energyFull lam Q d (γ a 0) (γ a 1) (γ a 2) (γ a 3) =
        energyFull lam Q d (γ b 0) (γ b 1) (γ b 2) (γ b 3) ∧
      γ a 4 = γ b 4 ∧ γ a 5 = γ b 5 ∧ γ a 6 = γ b 6 :=
  ⟨eq_of_hasDerivAt_zero_on_convex hs
      (fun ξ hξ ↦ hasDerivAt_psi1Full_limitingFast (hγ ξ hξ) (hc₁ ξ hξ) (hD ξ hξ)) ha hb,
    eq_of_hasDerivAt_zero_on_convex hs
      (fun ξ hξ ↦ hasDerivAt_psi2Full_limitingFast (hγ ξ hξ) (hc₂ ξ hξ) (hD ξ hξ)) ha hb,
    eq_of_hasDerivAt_zero_on_convex hs
      (fun ξ hξ ↦ hasDerivAt_energyFull_limitingFast (hγ ξ hξ) (hD ξ hξ)) ha hb,
    eq_of_hasDerivAt_zero_on_convex hs (fun ξ hξ ↦ hasDerivAt_J1_limitingFast (hγ ξ hξ)) ha hb,
    eq_of_hasDerivAt_zero_on_convex hs (fun ξ hξ ↦ hasDerivAt_J2_limitingFast (hγ ξ hξ)) ha hb,
    eq_of_hasDerivAt_zero_on_convex hs (fun ξ hξ ↦ hasDerivAt_tau_limitingFast (hγ ξ hξ)) ha hb⟩

/-! ### Zeroth-order and first-order fast systems: first integrals and completeness -/

/-- The six functions $\mathcal{H}_{10}, \dots, \mathcal{H}_{60}$ have vanishing derivative
along any trajectory of `fastZeroOrderField z₁ z₂ Q` for arbitrary $Q \in \mathbb{R}$. -/
theorem fastZeroOrder_firstIntegrals {z₁ z₂ Q ξ : ℝ} {γ : ℝ → Fin 7 → ℝ}
    (hγ : HasDerivAt γ (fastZeroOrderField z₁ z₂ Q (γ ξ)) ξ) :
    HasDerivAt (H10 z₁ ∘ γ) 0 ξ ∧ HasDerivAt (H20 z₂ ∘ γ) 0 ξ ∧
      HasDerivAt (H30 ∘ γ) 0 ξ ∧ HasDerivAt (H40 ∘ γ) 0 ξ ∧
      HasDerivAt (H50 Q ∘ γ) 0 ξ ∧ HasDerivAt (H60 ∘ γ) 0 ξ := by
  have h0 := by simpa only [fastZeroOrderField_zero] using hasDerivAt_coord hγ 0
  have h1 := by simpa only [fastZeroOrderField_one] using hasDerivAt_coord hγ 1
  have h2 := by simpa only [fastZeroOrderField_two] using hasDerivAt_coord hγ 2
  have h3 := by simpa only [fastZeroOrderField_three] using hasDerivAt_coord hγ 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show H10 z₁ ∘ γ = fun s ↦ Real.exp (z₁ * γ s 0) * γ s 2 by ext s; simp]
    convert ((h0.const_mul z₁).exp).fun_mul h2 using 1; ring
  · rw [show H20 z₂ ∘ γ = fun s ↦ Real.exp (z₂ * γ s 0) * γ s 3 by ext s; simp]
    convert ((h0.const_mul z₂).exp).fun_mul h3 using 1; ring
  · simpa only [Function.comp_def, H30_apply, fastZeroOrderField_four] using hasDerivAt_coord hγ 4
  · simpa only [Function.comp_def, H40_apply, fastZeroOrderField_five] using hasDerivAt_coord hγ 5
  · rw [show H50 Q ∘ γ = fun s ↦ γ s 2 + γ s 3 - γ s 1 ^ 2 / 2 - Q * γ s 0 by ext s; simp]
    convert ((h2.fun_add h3).fun_sub ((h1.pow 2).div_const 2)).fun_sub (h0.const_mul Q) using 1
    ring
  · simpa only [Function.comp_def, H60_apply, fastZeroOrderField_six] using hasDerivAt_coord hγ 6

/-- Constancy of $\mathcal{H}_{10}, \dots, \mathcal{H}_{60}$ on any convex interval along a
solution of `fastZeroOrderField z₁ z₂ Q`. -/
theorem fastZeroOrder_firstIntegrals_constOn {z₁ z₂ Q a b : ℝ} {s : Set ℝ}
    {γ : ℝ → Fin 7 → ℝ} (hs : Convex ℝ s)
    (hγ : ∀ ξ ∈ s, HasDerivAt γ (fastZeroOrderField z₁ z₂ Q (γ ξ)) ξ)
    (ha : a ∈ s) (hb : b ∈ s) :
    H10 z₁ (γ a) = H10 z₁ (γ b) ∧ H20 z₂ (γ a) = H20 z₂ (γ b) ∧
      H30 (γ a) = H30 (γ b) ∧ H40 (γ a) = H40 (γ b) ∧
      H50 Q (γ a) = H50 Q (γ b) ∧ H60 (γ a) = H60 (γ b) := by
  have h := fun ξ hξ ↦ fastZeroOrder_firstIntegrals (hγ ξ hξ)
  exact ⟨eq_of_hasDerivAt_zero_on_convex hs (fun ξ hξ ↦ (h ξ hξ).1) ha hb,
    eq_of_hasDerivAt_zero_on_convex hs (fun ξ hξ ↦ (h ξ hξ).2.1) ha hb,
    eq_of_hasDerivAt_zero_on_convex hs (fun ξ hξ ↦ (h ξ hξ).2.2.1) ha hb,
    eq_of_hasDerivAt_zero_on_convex hs (fun ξ hξ ↦ (h ξ hξ).2.2.2.1) ha hb,
    eq_of_hasDerivAt_zero_on_convex hs (fun ξ hξ ↦ (h ξ hξ).2.2.2.2.1) ha hb,
    eq_of_hasDerivAt_zero_on_convex hs (fun ξ hξ ↦ (h ξ hξ).2.2.2.2.2) ha hb⟩

/-- Completeness of the six zeroth-order first integrals on $\mathbb{R}^7$: their Fréchet
derivatives are linearly independent at every state $x$ with $x_1 = u_0 \neq 0$. -/
theorem fastZeroOrder_firstIntegrals_complete {z₁ z₂ Q : ℝ} {x : Fin 7 → ℝ} (hx₁ : x 1 ≠ 0) :
    LinearIndependent ℝ
      ![fderiv ℝ (H10 z₁) x, fderiv ℝ (H20 z₂) x, fderiv ℝ H30 x,
        fderiv ℝ H40 x, fderiv ℝ (H50 Q) x, fderiv ℝ H60 x] := by
  let p : Fin 7 → (Fin 7 → ℝ) →L[ℝ] ℝ := fun k ↦ ContinuousLinearMap.proj (R := ℝ) k
  have hp := fun k : Fin 7 ↦ hasFDerivAt_coord k x
  let L0 := Real.exp (z₁ * x 0) • p 2 + x 2 • (Real.exp (z₁ * x 0) • (z₁ • p 0))
  let L1 := Real.exp (z₂ * x 0) • p 3 + x 3 • (Real.exp (z₂ * x 0) • (z₂ • p 0))
  let L4 := p 2 + p 3 - (1 / 2 : ℝ) • ((2 • x 1 ^ 1) • p 1) - Q • p 0
  have h10 : fderiv ℝ (H10 z₁) x = L0 := by
    rw [show H10 z₁ = fun y ↦ Real.exp (z₁ * y 0) * y 2 by ext y; exact H10_apply z₁ y]
    exact (((Real.hasDerivAt_exp (z₁ * x 0)).comp_hasFDerivAt x ((hp 0).const_mul z₁)).mul
      (hp 2)).fderiv
  have h20 : fderiv ℝ (H20 z₂) x = L1 := by
    rw [show H20 z₂ = fun y ↦ Real.exp (z₂ * y 0) * y 3 by ext y; exact H20_apply z₂ y]
    exact (((Real.hasDerivAt_exp (z₂ * x 0)).comp_hasFDerivAt x ((hp 0).const_mul z₂)).mul
      (hp 3)).fderiv
  have h30 : fderiv ℝ H30 x = p 4 := by
    rw [show H30 = fun y ↦ y 4 by ext y; exact H30_apply y]; exact (hp 4).fderiv
  have h40 : fderiv ℝ H40 x = p 5 := by
    rw [show H40 = fun y ↦ y 5 by ext y; exact H40_apply y]; exact (hp 5).fderiv
  have h50 : fderiv ℝ (H50 Q) x = L4 := by
    rw [show H50 Q = fun y ↦ y 2 + y 3 - (1 / 2 : ℝ) * y 1 ^ 2 - Q * y 0 by
      ext y; simp only [H50_apply]; ring]
    exact ((((hp 2).add (hp 3)).sub (((hp 1).pow 2).const_mul (1 / 2 : ℝ))).sub
      ((hp 0).const_mul Q)).fderiv
  have h60 : fderiv ℝ H60 x = p 6 := by
    rw [show H60 = fun y ↦ y 6 by ext y; exact H60_apply y]; exact (hp 6).fderiv
  rw [h10, h20, h30, h40, h50, h60, Fintype.linearIndependent_iff]; intro c hc
  have hpt : ∀ k : Fin 7,
      c 0 * L0 (Pi.single k 1) + c 1 * L1 (Pi.single k 1) + c 2 * p 4 (Pi.single k 1) +
        c 3 * p 5 (Pi.single k 1) + c 4 * L4 (Pi.single k 1) + c 5 * p 6 (Pi.single k 1) = 0 := by
    intro k
    simpa [Fin.sum_univ_six, add_assoc] using
      congrArg (fun f : (Fin 7 → ℝ) →L[ℝ] ℝ ↦ f (Pi.single k (1 : ℝ))) hc
  have hc4 : c 4 = 0 := by have h := hpt 1; simp [L0, L1, L4, p] at h; exact h.resolve_right hx₁
  have hc0 : c 0 = 0 := by have h := hpt 2; simpa [L0, L1, L4, p, hc4] using h
  have hc1 : c 1 = 0 := by have h := hpt 3; simpa [L0, L1, L4, p, hc4] using h
  have hc2 : c 2 = 0 := by have h := hpt 4; simpa [L0, L1, L4, p] using h
  have hc3 : c 3 = 0 := by have h := hpt 5; simpa [L0, L1, L4, p] using h
  have hc5 : c 5 = 0 := by have h := hpt 6; simpa [L0, L1, L4, p] using h
  intro i; fin_cases i <;> assumption

/-- The five functions $\mathcal{H}_{11}, \dots, \mathcal{H}_{51}$ have vanishing derivative
along any coupled solution $(\gamma_0, \gamma_1)$ of `fastZeroOrderField z₁ z₂ Q` and
`fastFirstOrderField z₁ z₂ lam` with $c_{10}(\xi) \neq 0$ and $c_{20}(\xi) \neq 0$. -/
theorem fastFirstOrder_firstIntegrals {z₁ z₂ lam Q ξ : ℝ}
    {γ₀ : ℝ → Fin 7 → ℝ} {γ₁ : ℝ → Fin 6 → ℝ}
    (hγ₀ : HasDerivAt γ₀ (fastZeroOrderField z₁ z₂ Q (γ₀ ξ)) ξ)
    (hγ₁ : HasDerivAt γ₁ (fastFirstOrderField z₁ z₂ lam (γ₀ ξ) (γ₁ ξ)) ξ)
    (hc₁₀ : γ₀ ξ 2 ≠ 0) (hc₂₀ : γ₀ ξ 3 ≠ 0) :
    HasDerivAt (fun s ↦ H11 z₁ lam (γ₀ s) (γ₁ s)) 0 ξ ∧
      HasDerivAt (fun s ↦ H21 z₂ lam (γ₀ s) (γ₁ s)) 0 ξ ∧
      HasDerivAt (fun s ↦ H31 lam Q (γ₀ s) (γ₁ s)) 0 ξ ∧
      HasDerivAt (H41 ∘ γ₁) 0 ξ ∧ HasDerivAt (H51 ∘ γ₁) 0 ξ := by
  have hu₀ := by simpa only [fastZeroOrderField_one] using hasDerivAt_coord hγ₀ 1
  have hc1₀ := by simpa only [fastZeroOrderField_two] using hasDerivAt_coord hγ₀ 2
  have hc2₀ := by simpa only [fastZeroOrderField_three] using hasDerivAt_coord hγ₀ 3
  have hφ₁ := by simpa only [fastFirstOrderField_zero] using hasDerivAt_coord hγ₁ 0
  have hu₁ := by simpa only [fastFirstOrderField_one] using hasDerivAt_coord hγ₁ 1
  have hc1₁ := by simpa only [fastFirstOrderField_two] using hasDerivAt_coord hγ₁ 2
  have hc2₁ := by simpa only [fastFirstOrderField_three] using hasDerivAt_coord hγ₁ 3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show (fun s ↦ H11 z₁ lam (γ₀ s) (γ₁ s)) = fun s ↦ z₁ * γ₁ s 0 + γ₁ s 2 / γ₀ s 2 +
      2 * γ₀ s 2 + (lam + 1) * γ₀ s 3 by ext s; simp]
    convert (((hφ₁.const_mul z₁).fun_add (hc1₁.fun_div hc1₀ hc₁₀)).fun_add
      (hc1₀.const_mul 2)).fun_add (hc2₀.const_mul (lam + 1)) using 1; field_simp [hc₁₀]; ring
  · rw [show (fun s ↦ H21 z₂ lam (γ₀ s) (γ₁ s)) = fun s ↦ z₂ * γ₁ s 0 + γ₁ s 3 / γ₀ s 3 +
      2 * lam * γ₀ s 3 + (lam + 1) * γ₀ s 2 by ext s; simp]
    convert (((hφ₁.const_mul z₂).fun_add (hc2₁.fun_div hc2₀ hc₂₀)).fun_add
      (hc2₀.const_mul (2 * lam))).fun_add (hc1₀.const_mul (lam + 1)) using 1
    field_simp [hc₂₀]; ring
  · rw [show (fun s ↦ H31 lam Q (γ₀ s) (γ₁ s)) = fun s ↦ γ₀ s 1 * γ₁ s 1 - γ₁ s 2 - γ₁ s 3 -
      (lam + 1) * γ₀ s 2 * γ₀ s 3 - γ₀ s 2 ^ 2 - lam * γ₀ s 3 ^ 2 + γ₁ s 0 * Q by ext s; simp]
    convert ((((((hu₀.fun_mul hu₁).fun_sub hc1₁).fun_sub hc2₁).fun_sub
      ((hc1₀.const_mul (lam + 1)).fun_mul hc2₀)).fun_sub (hc1₀.pow 2)).fun_sub
      ((hc2₀.pow 2).const_mul lam)).fun_add (hφ₁.mul_const Q) using 1; ring
  · simpa only [Function.comp_def, H41_apply, fastFirstOrderField_four] using hasDerivAt_coord hγ₁ 4
  · simpa only [Function.comp_def, H51_apply, fastFirstOrderField_five] using hasDerivAt_coord hγ₁ 5

/-- Constancy of $\mathcal{H}_{11}, \dots, \mathcal{H}_{51}$ on any convex interval along a
coupled solution of `fastZeroOrderField z₁ z₂ Q` and `fastFirstOrderField z₁ z₂ lam`. -/
theorem fastFirstOrder_firstIntegrals_constOn {z₁ z₂ lam Q a b : ℝ} {s : Set ℝ}
    {γ₀ : ℝ → Fin 7 → ℝ} {γ₁ : ℝ → Fin 6 → ℝ} (hs : Convex ℝ s)
    (hγ₀ : ∀ ξ ∈ s, HasDerivAt γ₀ (fastZeroOrderField z₁ z₂ Q (γ₀ ξ)) ξ)
    (hγ₁ : ∀ ξ ∈ s, HasDerivAt γ₁ (fastFirstOrderField z₁ z₂ lam (γ₀ ξ) (γ₁ ξ)) ξ)
    (hc₁₀ : ∀ ξ ∈ s, γ₀ ξ 2 ≠ 0) (hc₂₀ : ∀ ξ ∈ s, γ₀ ξ 3 ≠ 0) (ha : a ∈ s) (hb : b ∈ s) :
    H11 z₁ lam (γ₀ a) (γ₁ a) = H11 z₁ lam (γ₀ b) (γ₁ b) ∧
      H21 z₂ lam (γ₀ a) (γ₁ a) = H21 z₂ lam (γ₀ b) (γ₁ b) ∧
      H31 lam Q (γ₀ a) (γ₁ a) = H31 lam Q (γ₀ b) (γ₁ b) ∧
      H41 (γ₁ a) = H41 (γ₁ b) ∧ H51 (γ₁ a) = H51 (γ₁ b) := by
  have h := fun ξ hξ ↦ fastFirstOrder_firstIntegrals (hγ₀ ξ hξ) (hγ₁ ξ hξ) (hc₁₀ ξ hξ) (hc₂₀ ξ hξ)
  exact ⟨eq_of_hasDerivAt_zero_on_convex hs (fun ξ hξ ↦ (h ξ hξ).1) ha hb,
    eq_of_hasDerivAt_zero_on_convex hs (fun ξ hξ ↦ (h ξ hξ).2.1) ha hb,
    eq_of_hasDerivAt_zero_on_convex hs (fun ξ hξ ↦ (h ξ hξ).2.2.1) ha hb,
    eq_of_hasDerivAt_zero_on_convex hs (fun ξ hξ ↦ (h ξ hξ).2.2.2.1) ha hb,
    eq_of_hasDerivAt_zero_on_convex hs (fun ξ hξ ↦ (h ξ hξ).2.2.2.2) ha hb⟩

/-- Completeness of the five first-order first integrals with respect to $x_1 \in \mathbb{R}^6$:
their Fréchet derivatives in $x_1$ are linearly independent if $u_0, c_{10}, c_{20} \neq 0$. -/
theorem fastFirstOrder_firstIntegrals_complete {z₁ z₂ lam Q : ℝ}
    {x₀ : Fin 7 → ℝ} {x₁ : Fin 6 → ℝ}
    (hu : x₀ 1 ≠ 0) (hc₁ : x₀ 2 ≠ 0) (hc₂ : x₀ 3 ≠ 0) :
    LinearIndependent ℝ
      ![fderiv ℝ (H11 z₁ lam x₀) x₁, fderiv ℝ (H21 z₂ lam x₀) x₁,
        fderiv ℝ (H31 lam Q x₀) x₁, fderiv ℝ H41 x₁, fderiv ℝ H51 x₁] := by
  let p : Fin 6 → (Fin 6 → ℝ) →L[ℝ] ℝ := fun k ↦ ContinuousLinearMap.proj (R := ℝ) k
  have hp := fun k : Fin 6 ↦ hasFDerivAt_coord k x₁
  let L0 := z₁ • p 0 + (x₀ 2)⁻¹ • p 2
  let L1 := z₂ • p 0 + (x₀ 3)⁻¹ • p 3
  let L2 := x₀ 1 • p 1 - p 2 - p 3 + Q • p 0
  have h11 : fderiv ℝ (H11 z₁ lam x₀) x₁ = L0 := by
    rw [show H11 z₁ lam x₀ = fun y ↦ z₁ * y 0 + (x₀ 2)⁻¹ * y 2 + (2 * x₀ 2 + (lam + 1) * x₀ 3) by
      ext y; simp only [H11_apply, div_eq_inv_mul]; ring]
    exact ((((hp 0).const_mul z₁).add ((hp 2).const_mul (x₀ 2)⁻¹)).add_const _).fderiv
  have h21 : fderiv ℝ (H21 z₂ lam x₀) x₁ = L1 := by
    rw [show H21 z₂ lam x₀ = fun y ↦ z₂ * y 0 + (x₀ 3)⁻¹ * y 3 + (2 * lam * x₀ 3 + (lam + 1) * x₀ 2)
      by ext y; simp only [H21_apply, div_eq_inv_mul]; ring]
    exact ((((hp 0).const_mul z₂).add ((hp 3).const_mul (x₀ 3)⁻¹)).add_const _).fderiv
  have h31 : fderiv ℝ (H31 lam Q x₀) x₁ = L2 := by
    rw [show H31 lam Q x₀ = fun y ↦ x₀ 1 * y 1 - y 2 - y 3 + Q * y 0 +
      (-((lam + 1) * x₀ 2 * x₀ 3 + x₀ 2 ^ 2 + lam * x₀ 3 ^ 2)) by
      ext y; simp only [H31_apply]; ring]
    exact ((((((hp 1).const_mul (x₀ 1)).sub (hp 2)).sub (hp 3)).add
      ((hp 0).const_mul Q)).add_const _).fderiv
  have h41 : fderiv ℝ H41 x₁ = p 4 := by
    rw [show H41 = fun y ↦ y 4 by ext y; exact H41_apply y]; exact (hp 4).fderiv
  have h51 : fderiv ℝ H51 x₁ = p 5 := by
    rw [show H51 = fun y ↦ y 5 by ext y; exact H51_apply y]; exact (hp 5).fderiv
  rw [h11, h21, h31, h41, h51, Fintype.linearIndependent_iff]; intro c hc
  have hpt : ∀ k : Fin 6,
      c 0 * L0 (Pi.single k 1) + c 1 * L1 (Pi.single k 1) + c 2 * L2 (Pi.single k 1) +
        c 3 * p 4 (Pi.single k 1) + c 4 * p 5 (Pi.single k 1) = 0 := by
    intro k
    simpa [Fin.sum_univ_five, add_assoc] using
      congrArg (fun f : (Fin 6 → ℝ) →L[ℝ] ℝ ↦ f (Pi.single k (1 : ℝ))) hc
  have hc2_eq : c 2 = 0 := by have h := hpt 1; simp [L0, L1, L2, p] at h; exact h.resolve_right hu
  have hc0_eq : c 0 = 0 := by
    have h := hpt 2; simp [L0, L1, L2, p, hc2_eq] at h; exact h.resolve_right hc₁
  have hc1_eq : c 1 = 0 := by
    have h := hpt 3; simp [L0, L1, L2, p, hc2_eq] at h; exact h.resolve_right hc₂
  have hc3_eq : c 3 = 0 := by have h := hpt 4; simpa [L0, L1, L2, p] using h
  have hc4_eq : c 4 = 0 := by have h := hpt 5; simpa [L0, L1, L2, p] using h
  intro i; fin_cases i <;> assumption

/-! ### Zero-permanent-charge ($Q = 0$) specializations -/

/-- Specialization of `fastZeroOrder_firstIntegrals` to $Q = 0$. -/
theorem fastZeroOrder_Q0_firstIntegrals {z₁ z₂ ξ : ℝ} {γ : ℝ → Fin 7 → ℝ}
    (hγ : HasDerivAt γ (fastZeroOrderField z₁ z₂ 0 (γ ξ)) ξ) :
    HasDerivAt (H10 z₁ ∘ γ) 0 ξ ∧ HasDerivAt (H20 z₂ ∘ γ) 0 ξ ∧
      HasDerivAt (H30 ∘ γ) 0 ξ ∧ HasDerivAt (H40 ∘ γ) 0 ξ ∧
      HasDerivAt (H50 0 ∘ γ) 0 ξ ∧ HasDerivAt (H60 ∘ γ) 0 ξ :=
  fastZeroOrder_firstIntegrals hγ

/-- Completeness of the six zeroth-order first integrals at $Q = 0$ whenever $u_0 \neq 0$. -/
theorem fastZeroOrder_Q0_firstIntegrals_complete {z₁ z₂ : ℝ} {x : Fin 7 → ℝ} (hx₁ : x 1 ≠ 0) :
    LinearIndependent ℝ
      ![fderiv ℝ (H10 z₁) x, fderiv ℝ (H20 z₂) x, fderiv ℝ H30 x,
        fderiv ℝ H40 x, fderiv ℝ (H50 0) x, fderiv ℝ H60 x] :=
  fastZeroOrder_firstIntegrals_complete hx₁

/-- Specialization of `fastFirstOrder_firstIntegrals` to $Q = 0$. -/
theorem fastFirstOrder_Q0_firstIntegrals {z₁ z₂ lam ξ : ℝ}
    {γ₀ : ℝ → Fin 7 → ℝ} {γ₁ : ℝ → Fin 6 → ℝ}
    (hγ₀ : HasDerivAt γ₀ (fastZeroOrderField z₁ z₂ 0 (γ₀ ξ)) ξ)
    (hγ₁ : HasDerivAt γ₁ (fastFirstOrderField z₁ z₂ lam (γ₀ ξ) (γ₁ ξ)) ξ)
    (hc₁₀ : γ₀ ξ 2 ≠ 0) (hc₂₀ : γ₀ ξ 3 ≠ 0) :
    HasDerivAt (fun s ↦ H11 z₁ lam (γ₀ s) (γ₁ s)) 0 ξ ∧
      HasDerivAt (fun s ↦ H21 z₂ lam (γ₀ s) (γ₁ s)) 0 ξ ∧
      HasDerivAt (fun s ↦ H31 lam 0 (γ₀ s) (γ₁ s)) 0 ξ ∧
      HasDerivAt (H41 ∘ γ₁) 0 ξ ∧ HasDerivAt (H51 ∘ γ₁) 0 ξ :=
  fastFirstOrder_firstIntegrals hγ₀ hγ₁ hc₁₀ hc₂₀

/-- Completeness of the five first-order first integrals at $Q = 0$ whenever
$u_0, c_{10}, c_{20} \neq 0$. -/
theorem fastFirstOrder_Q0_firstIntegrals_complete {z₁ z₂ lam : ℝ}
    {x₀ : Fin 7 → ℝ} {x₁ : Fin 6 → ℝ}
    (hu : x₀ 1 ≠ 0) (hc₁ : x₀ 2 ≠ 0) (hc₂ : x₀ 3 ≠ 0) :
    LinearIndependent ℝ
      ![fderiv ℝ (H11 z₁ lam x₀) x₁, fderiv ℝ (H21 z₂ lam x₀) x₁,
        fderiv ℝ (H31 lam 0 x₀) x₁, fderiv ℝ H41 x₁, fderiv ℝ H51 x₁] :=
  fastFirstOrder_firstIntegrals_complete hu hc₁ hc₂

end Papers.arxiv_2203_09113
