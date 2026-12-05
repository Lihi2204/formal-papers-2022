module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zulkarnain, H. Susanto, C. G. Antonopoulos,
   "Energy-recurrence Breakdown and Chaos in Disordered Fermi-Pasta-Ulam-Tsingou Lattices",
   arXiv:2212.05644, https://arxiv.org/abs/2212.05644v1, DOI:
   https://doi.org/10.1016/j.chaos.2022.112850. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Real-Space FPUT-α Lattice Model and Energy Conservation

Formalization of the homogeneous Fermi–Pasta–Ulam–Tsingou `α`-lattice model in physical space,
its Dirichlet Laplacian quadratic form, Fréchet gradient structure, Hamiltonian and Newtonian
equations of motion, and exact energy conservation from Section 2 of Zulkarnain, H. Susanto, and
C. G. Antonopoulos, *Energy-recurrence Breakdown and Chaos in Disordered Fermi-Pasta-Ulam-Tsingou
Lattices* (`arXiv:2212.05644v1`).

## Main declarations

* `Papers.arxiv_2212_05644.padDisp`, `Papers.arxiv_2212_05644.bondStretch`,
  `Papers.arxiv_2212_05644.fputPotential`, `Papers.arxiv_2212_05644.fputNonlinearPotential`,
  `Papers.arxiv_2212_05644.fputHamiltonian`, `Papers.arxiv_2212_05644.fputForce`,
  `Papers.arxiv_2212_05644.fputNonlinearForce`: fixed-boundary FPUT-`α` lattice displacements,
  bond stretches, potential and total Hamiltonian energy, and forces.
* `Papers.arxiv_2212_05644.sum_sq_bondStretch_eq_dotProduct_poissonTridiag`,
  `Papers.arxiv_2212_05644.fputPotential_eq_quadratic_add_nonlinear`,
  `Papers.arxiv_2212_05644.fputForce_eq_neg_poissonTridiag_add_nonlinear`,
  `Papers.arxiv_2212_05644.hasFDerivAt_fputPotential`,
  `Papers.arxiv_2212_05644.neg_fderiv_fputPotential_single`,
  `Papers.arxiv_2212_05644.IsFputSol`, `Papers.arxiv_2212_05644.isFputSol_iff_second_order`,
  `Papers.arxiv_2212_05644.fputHamiltonian_const_of_isFputSol`: tridiagonal Dirichlet Laplacian
  quadratic energy identity, Fréchet gradient structure, Hamiltonian and Newtonian ODE equivalence,
  and exact conservation of total energy along solutions.
* `Papers.arxiv_2212_05644.isFputSol_zero`,
  `Papers.arxiv_2212_05644.fputNonlinearForce_fin_two_single_ne_zero`: equilibrium and
  non-degenerate nonlinear force witnesses.

## Source correspondence

* `fput_csf_arXiv.tex`, Section 2 (`\label{sec2}`, lines 94–106):
  * `\eqref{Hamilt}`: `padDisp`, `bondStretch`, `fputPotential`, `fputNonlinearPotential`,
    `fputHamiltonian`, `fputHamiltonian_const_of_isFputSol`.
  * `\eqref{eqnmotions}`: `fputForce`, `fputNonlinearForce`, `hasFDerivAt_fputPotential`,
    `neg_fderiv_fputPotential_single`, `IsFputSol`, `isFputSol_iff_second_order`.

## Formalization Notes

None for the real-space model definitions and equations of motion (`\eqref{Hamilt}`–
`\eqref{eqnmotions}`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2212_05644

/-! ### 1. Real-Space Displacements, Stretches, Potentials, and Forces -/

section RealSpace

/-- Zero-padded displacement `x_j` for `0 ≤ j ≤ N + 1` enforcing fixed boundary conditions
`x_0 = x_{N + 1} = 0` (`x_{j - 1}` for `1 ≤ j ≤ N` and `0` otherwise). -/
def padDisp {N : ℕ} (x : Fin N → ℝ) (j : ℕ) : ℝ :=
  if h : 1 ≤ j ∧ j ≤ N then x ⟨j - 1, by omega⟩ else 0

/-- Definitional unfolding of `padDisp`. -/
theorem padDisp_def {N : ℕ} (x : Fin N → ℝ) :
    padDisp x = fun j ↦ if h : 1 ≤ j ∧ j ≤ N then x ⟨j - 1, by omega⟩ else 0 :=
  rfl

/-- Pointwise evaluation formula for `padDisp`. -/
theorem padDisp_apply {N : ℕ} (x : Fin N → ℝ) (j : ℕ) :
    padDisp x j = if h : 1 ≤ j ∧ j ≤ N then x ⟨j - 1, by omega⟩ else 0 :=
  rfl

/-- Fixed left boundary condition `padDisp x 0 = 0`. -/
@[simp, grind =]
theorem padDisp_zero {N : ℕ} (x : Fin N → ℝ) : padDisp x 0 = 0 := by
  simp [padDisp_apply]

/-- Fixed right boundary condition `padDisp x (N + 1) = 0`. -/
@[simp, grind =]
theorem padDisp_succ_self {N : ℕ} (x : Fin N → ℝ) : padDisp x (N + 1) = 0 := by
  simp [padDisp_apply]

/-- Interior evaluation `padDisp x (j + 1) = x j` for `j : Fin N`. -/
@[simp, grind =]
theorem padDisp_succ_fin {N : ℕ} (x : Fin N → ℝ) (j : Fin N) :
    padDisp x (j.1 + 1) = x j := by
  simp [padDisp_apply, j.isLt]

/-- Out-of-range vanishing `padDisp x j = 0` when `N < j`. -/
theorem padDisp_of_gt {N j : ℕ} (x : Fin N → ℝ) (hj : N < j) : padDisp x j = 0 := by
  simp [padDisp_apply, hj.not_ge]

/-- Padded boundary evaluation of the zero displacement vector vanishes identically. -/
theorem padDisp_zero_vec {N : ℕ} (j : ℕ) : padDisp (0 : Fin N → ℝ) j = 0 := by
  rw [padDisp_apply]
  split_ifs <;> rfl

/-- Additivity of `padDisp` in the displacement vector. -/
theorem padDisp_add {N : ℕ} (x y : Fin N → ℝ) (j : ℕ) :
    padDisp (x + y) j = padDisp x j + padDisp y j := by
  simp only [padDisp_apply, Pi.add_apply]
  split_ifs <;> ring

/-- Scalar homogeneity of `padDisp` in the displacement vector. -/
theorem padDisp_smul {N : ℕ} (c : ℝ) (x : Fin N → ℝ) (j : ℕ) :
    padDisp (c • x) j = c * padDisp x j := by
  simp only [padDisp_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Nearest-neighbor bond stretch `x_{j + 1} - x_j` for `j : Fin (N + 1)`. -/
def bondStretch {N : ℕ} (x : Fin N → ℝ) (j : Fin (N + 1)) : ℝ :=
  padDisp x (j.1 + 1) - padDisp x j.1

/-- Definitional unfolding of `bondStretch`. -/
theorem bondStretch_def {N : ℕ} (x : Fin N → ℝ) :
    bondStretch x = fun j : Fin (N + 1) ↦ padDisp x (j.1 + 1) - padDisp x j.1 :=
  rfl

/-- Component formula for `bondStretch`. -/
@[simp, grind =]
theorem bondStretch_apply {N : ℕ} (x : Fin N → ℝ) (j : Fin (N + 1)) :
    bondStretch x j = padDisp x (j.1 + 1) - padDisp x j.1 :=
  rfl

/-- Additivity of `bondStretch` in the displacement vector. -/
theorem bondStretch_add {N : ℕ} (x y : Fin N → ℝ) (j : Fin (N + 1)) :
    bondStretch (x + y) j = bondStretch x j + bondStretch y j := by
  simp only [bondStretch_apply, padDisp_add]; ring

/-- Scalar homogeneity of `bondStretch` in the displacement vector. -/
theorem bondStretch_smul {N : ℕ} (c : ℝ) (x : Fin N → ℝ) (j : Fin (N + 1)) :
    bondStretch (c • x) j = c * bondStretch x j := by
  simp only [bondStretch_apply, padDisp_smul]; ring

/-- Bond stretches vanish on the zero displacement vector. -/
theorem bondStretch_zero_vec {N : ℕ} (j : Fin (N + 1)) :
    bondStretch (0 : Fin N → ℝ) j = 0 := by
  simp [bondStretch_apply, padDisp_zero_vec]

/-- Potential energy of the FPUT-`α` lattice with fixed endpoints:
`∑ j, ((1 / 2) * (x_{j + 1} - x_j)^2 + (α / 3) * (x_{j + 1} - x_j)^3)`. -/
noncomputable def fputPotential {N : ℕ} (α : ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ j : Fin (N + 1), ((1 / 2 : ℝ) * (bondStretch x j) ^ 2 + (α / 3) * (bondStretch x j) ^ 3)

/-- Definitional unfolding of `fputPotential`. -/
theorem fputPotential_def {N : ℕ} (α : ℝ) :
    fputPotential (N := N) α = fun x ↦
      ∑ j : Fin (N + 1),
        ((1 / 2 : ℝ) * (bondStretch x j) ^ 2 + (α / 3) * (bondStretch x j) ^ 3) :=
  rfl

/-- Evaluation formula for `fputPotential`. -/
@[simp, grind =]
theorem fputPotential_apply {N : ℕ} (α : ℝ) (x : Fin N → ℝ) :
    fputPotential α x =
      ∑ j : Fin (N + 1),
        ((1 / 2 : ℝ) * (bondStretch x j) ^ 2 + (α / 3) * (bondStretch x j) ^ 3) :=
  rfl

/-- Cubic nonlinear part of the FPUT-`α` potential energy:
`(α / 3) * ∑ j, (x_{j + 1} - x_j)^3`. -/
noncomputable def fputNonlinearPotential {N : ℕ} (α : ℝ) (x : Fin N → ℝ) : ℝ :=
  (α / 3) * ∑ j : Fin (N + 1), (bondStretch x j) ^ 3

/-- Definitional unfolding of `fputNonlinearPotential`. -/
theorem fputNonlinearPotential_def {N : ℕ} (α : ℝ) :
    fputNonlinearPotential (N := N) α =
      fun x ↦ (α / 3) * ∑ j : Fin (N + 1), (bondStretch x j) ^ 3 :=
  rfl

/-- Evaluation formula for `fputNonlinearPotential`. -/
@[simp, grind =]
theorem fputNonlinearPotential_apply {N : ℕ} (α : ℝ) (x : Fin N → ℝ) :
    fputNonlinearPotential α x = (α / 3) * ∑ j : Fin (N + 1), (bondStretch x j) ^ 3 :=
  rfl

/-- Total Hamiltonian `H(x, p) = (1 / 2) ∑ j, p_j^2 + V_α(x)` of the fixed-boundary FPUT-`α`
lattice. -/
noncomputable def fputHamiltonian {N : ℕ} (α : ℝ) (x p : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ j : Fin N, (p j) ^ 2) + fputPotential α x

/-- Definitional unfolding of `fputHamiltonian`. -/
theorem fputHamiltonian_def {N : ℕ} (α : ℝ) :
    fputHamiltonian (N := N) α =
      fun x p ↦ (1 / 2 : ℝ) * (∑ j : Fin N, (p j) ^ 2) + fputPotential α x :=
  rfl

/-- Evaluation formula for `fputHamiltonian`. -/
@[simp, grind =]
theorem fputHamiltonian_apply {N : ℕ} (α : ℝ) (x p : Fin N → ℝ) :
    fputHamiltonian α x p = (1 / 2 : ℝ) * (∑ j : Fin N, (p j) ^ 2) + fputPotential α x :=
  rfl

/-- Net FPUT-`α` force acting on particle `j : Fin N`. -/
def fputForce {N : ℕ} (α : ℝ) (x : Fin N → ℝ) (j : Fin N) : ℝ :=
  (bondStretch x j.succ) + α * (bondStretch x j.succ) ^ 2 -
    (bondStretch x j.castSucc) - α * (bondStretch x j.castSucc) ^ 2

/-- Definitional unfolding of `fputForce`. -/
theorem fputForce_def {N : ℕ} (α : ℝ) (x : Fin N → ℝ) :
    fputForce α x = fun j ↦
      (bondStretch x j.succ) + α * (bondStretch x j.succ) ^ 2 -
        (bondStretch x j.castSucc) - α * (bondStretch x j.castSucc) ^ 2 :=
  rfl

/-- Component formula for `fputForce`. -/
@[simp, grind =]
theorem fputForce_apply {N : ℕ} (α : ℝ) (x : Fin N → ℝ) (j : Fin N) :
    fputForce α x j =
      (bondStretch x j.succ) + α * (bondStretch x j.succ) ^ 2 -
        (bondStretch x j.castSucc) - α * (bondStretch x j.castSucc) ^ 2 :=
  rfl

/-- Quadratic nonlinear force `α * ((x_{j + 1} - x_j)^2 - (x_j - x_{j - 1})^2)` acting on
particle `j : Fin N`. -/
def fputNonlinearForce {N : ℕ} (α : ℝ) (x : Fin N → ℝ) (j : Fin N) : ℝ :=
  α * ((bondStretch x j.succ) ^ 2 - (bondStretch x j.castSucc) ^ 2)

/-- Definitional unfolding of `fputNonlinearForce`. -/
theorem fputNonlinearForce_def {N : ℕ} (α : ℝ) (x : Fin N → ℝ) :
    fputNonlinearForce α x =
      fun j ↦ α * ((bondStretch x j.succ) ^ 2 - (bondStretch x j.castSucc) ^ 2) :=
  rfl

/-- Component formula for `fputNonlinearForce`. -/
@[simp, grind =]
theorem fputNonlinearForce_apply {N : ℕ} (α : ℝ) (x : Fin N → ℝ) (j : Fin N) :
    fputNonlinearForce α x j =
      α * ((bondStretch x j.succ) ^ 2 - (bondStretch x j.castSucc) ^ 2) :=
  rfl

/-! ### 2. Dirichlet Laplacian Quadratic Form and Gradient Structure -/

/-- **Quadratic potential identity**: the sum of squared bond stretches equals the quadratic form of
the 1D Dirichlet Laplacian tridiagonal matrix `Matrix.poissonTridiag N`. -/
theorem sum_sq_bondStretch_eq_dotProduct_poissonTridiag {N : ℕ} (x : Fin N → ℝ) :
    ∑ j : Fin (N + 1), (bondStretch x j) ^ 2 = dotProduct x (Matrix.poissonTridiag N *ᵥ x) := by
  cases N with
  | zero =>
    simp [bondStretch_apply]
  | succ n =>
    rw [Matrix.dotProduct_mulVec_poissonTridiag_succ, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have h0 : bondStretch x 0 = x 0 := by
      rw [bondStretch_apply]
      have h1 : padDisp x 1 = x 0 := by
        simpa using padDisp_succ_fin x (0 : Fin (n + 1))
      simp [h1]
    have hlast : bondStretch x (Fin.last (n + 1)) = -x (Fin.last n) := by
      rw [bondStretch_apply, Fin.val_last, padDisp_succ_self, zero_sub]
      have hl : padDisp x (n + 1) = x (Fin.last n) := by
        simpa [Fin.val_last] using padDisp_succ_fin x (Fin.last n)
      rw [hl]
    have hmid : (∑ k : Fin n, (bondStretch x k.succ.castSucc) ^ 2) =
        ∑ k : Fin n, (x k.succ - x k.castSucc) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [bondStretch_apply, Fin.val_castSucc, Fin.val_succ]
      have h1 : padDisp x (k.1 + 1 + 1) = x k.succ := by
        simpa [Fin.val_succ] using padDisp_succ_fin x k.succ
      have h2 : padDisp x (k.1 + 1) = x k.castSucc := by
        simpa [Fin.val_castSucc] using padDisp_succ_fin x k.castSucc
      rw [h1, h2]
    rw [show (Fin.castSucc (0 : Fin (n + 1))) = 0 from rfl, h0, hlast, hmid]
    ring

/-- Decomposition of `fputPotential` into the tridiagonal Dirichlet Laplacian quadratic form and the
cubic nonlinear potential `fputNonlinearPotential`. -/
theorem fputPotential_eq_quadratic_add_nonlinear {N : ℕ} (α : ℝ) (x : Fin N → ℝ) :
    fputPotential α x =
      (1 / 2 : ℝ) * dotProduct x (Matrix.poissonTridiag N *ᵥ x) + fputNonlinearPotential α x := by
  rw [fputPotential_apply, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_sq_bondStretch_eq_dotProduct_poissonTridiag, fputNonlinearPotential_apply]

/-- Decomposition of `fputForce` into the linear restoring force `-(T_N *ᵥ x)` and the quadratic
nonlinear force `fputNonlinearForce`. -/
theorem fputForce_eq_neg_poissonTridiag_add_nonlinear {N : ℕ} (α : ℝ) (x : Fin N → ℝ)
    (j : Fin N) :
    fputForce α x j = -(Matrix.poissonTridiag N *ᵥ x) j + fputNonlinearForce α x j := by
  have hpt : ∀ l : Fin N, Matrix.poissonTridiag N j l * x l =
      (if l = j then 2 * x j else 0) + (if l.1 = j.1 + 1 then -x l else 0) +
        (if l.1 + 1 = j.1 then -x l else 0) := fun l ↦ by
    rw [Matrix.poissonTridiag_apply]
    rcases lt_trichotomy j.1 l.1 with hlt | heq | hgt
    · have hlne : l ≠ j := Fin.ne_of_val_ne hlt.ne'
      by_cases h2 : j.1 + 1 = l.1
      · simp only [eq_false hlt.ne, eq_true h2, eq_false hlne, eq_true h2.symm,
          eq_false (by omega : ¬ l.1 + 1 = j.1), true_or, ↓reduceIte]
        ring
      · simp only [eq_false hlt.ne, eq_false h2, eq_false (by omega : ¬ l.1 + 1 = j.1),
          eq_false hlne, eq_false (fun h : l.1 = j.1 + 1 ↦ h2 h.symm), or_self, ↓reduceIte]
        ring
    · have hlj : l = j := Fin.ext heq.symm
      simp only [eq_true heq, eq_true hlj, eq_false (by omega : ¬ l.1 = j.1 + 1),
        eq_false (by omega : ¬ l.1 + 1 = j.1), ↓reduceIte]
      rw [hlj]
      ring
    · have hlne : l ≠ j := Fin.ne_of_val_ne hgt.ne
      by_cases h3 : l.1 + 1 = j.1
      · simp only [eq_false hgt.ne', eq_true h3, eq_false hlne,
          eq_false (by omega : ¬ l.1 = j.1 + 1), or_true, ↓reduceIte]
        ring
      · simp only [eq_false hgt.ne', eq_false (by omega : ¬ j.1 + 1 = l.1), eq_false h3,
          eq_false hlne, eq_false (by omega : ¬ l.1 = j.1 + 1), or_self, ↓reduceIte]
        ring
  have hmul : (Matrix.poissonTridiag N *ᵥ x) j =
      2 * x j - padDisp x (j.1 + 2) - padDisp x j.1 := by
    simp only [Matrix.mulVec, dotProduct]
    simp_rw [hpt, Finset.sum_add_distrib]
    have ha : (∑ l : Fin N, if l = j then 2 * x j else 0) = 2 * x j := by simp
    have hb : (∑ l : Fin N, if l.1 = j.1 + 1 then -x l else 0) = -padDisp x (j.1 + 2) := by
      by_cases hj : j.1 + 1 < N
      · let l1 : Fin N := ⟨j.1 + 1, hj⟩
        have hsum : (∑ l : Fin N, if l.1 = j.1 + 1 then -x l else 0) = -x l1 := by
          rw [Finset.sum_eq_single l1]
          · simp [l1]
          · intro l _ hl
            have hne : l.1 ≠ j.1 + 1 := fun h ↦ hl (Fin.ext h)
            simp [hne]
          · intro abs; exact (abs (Finset.mem_univ l1)).elim
        rw [hsum, show j.1 + 2 = l1.1 + 1 from rfl, padDisp_succ_fin]
      · have hzero : ∀ l : Fin N, (if l.1 = j.1 + 1 then -x l else 0) = 0 := fun l ↦ by
          have : l.1 ≠ j.1 + 1 := by omega
          simp [this]
        simp_rw [hzero, Finset.sum_const_zero]
        rw [padDisp_of_gt x (by omega), neg_zero]
    have hc : (∑ l : Fin N, if l.1 + 1 = j.1 then -x l else 0) = -padDisp x j.1 := by
      by_cases hj : 0 < j.1
      · let l0 : Fin N := ⟨j.1 - 1, by omega⟩
        have hsum : (∑ l : Fin N, if l.1 + 1 = j.1 then -x l else 0) = -x l0 := by
          rw [Finset.sum_eq_single l0]
          · simp [l0, Nat.sub_add_cancel hj]
          · intro l _ hl
            have hne : l.1 + 1 ≠ j.1 := fun h ↦ hl (Fin.ext (by dsimp [l0]; omega))
            simp [hne]
          · intro abs; exact (abs (Finset.mem_univ l0)).elim
        rw [hsum, show j.1 = l0.1 + 1 by dsimp [l0]; omega, padDisp_succ_fin]
      · have hzero : ∀ l : Fin N, (if l.1 + 1 = j.1 then -x l else 0) = 0 := fun l ↦ by
          have : l.1 + 1 ≠ j.1 := by omega
          simp [this]
        simp_rw [hzero, Finset.sum_const_zero]
        have hj0 : j.1 = 0 := by omega
        rw [hj0, padDisp_zero, neg_zero]
    rw [ha, hb, hc]
    ring
  have hdiff : bondStretch x j.succ - bondStretch x j.castSucc =
      padDisp x (j.1 + 2) + padDisp x j.1 - 2 * x j := by
    simp only [bondStretch_apply, Fin.val_succ, Fin.val_castSucc]
    have hj1 : padDisp x (j.1 + 1) = x j := padDisp_succ_fin x j
    rw [hj1]
    ring
  rw [fputForce_apply, fputNonlinearForce_apply, hmul]
  linarith

/-- Discrete summation-by-parts identity against `bondStretch`:
`∑ j, g j * bondStretch h j = -∑ i, (g (i + 1) - g i) * h i`. -/
theorem sum_mul_bondStretch {N : ℕ} (g : Fin (N + 1) → ℝ) (h : Fin N → ℝ) :
    (∑ j : Fin (N + 1), g j * bondStretch h j) =
      -∑ i : Fin N, (g i.succ - g i.castSucc) * h i := by
  simp only [bondStretch_apply, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ j : Fin (N + 1), g j * padDisp h (j.1 + 1)) = ∑ i : Fin N, g i.castSucc * h i := by
    rw [Fin.sum_univ_castSucc]
    simp [Fin.val_last]
  have h2 : (∑ j : Fin (N + 1), g j * padDisp h j.1) = ∑ i : Fin N, g i.succ * h i := by
    rw [Fin.sum_univ_succ]
    simp [Fin.val_succ]
  rw [h1, h2, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Fréchet derivative of the FPUT-`α` potential**: the gradient of `fputPotential α` at `x`
is `-fputForce α x`. -/
theorem hasFDerivAt_fputPotential {N : ℕ} (α : ℝ) (x : Fin N → ℝ) :
    HasFDerivAt (fputPotential α)
      (∑ i : Fin N,
        (-fputForce α x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i) x := by
  let padCLM : ℕ → (Fin N → ℝ) →L[ℝ] ℝ := fun k ↦
    if h : 1 ≤ k ∧ k ≤ N then
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) ⟨k - 1, by omega⟩
    else 0
  let stretchCLM : Fin (N + 1) → (Fin N → ℝ) →L[ℝ] ℝ := fun j ↦
    padCLM (j.1 + 1) - padCLM j.1
  have hpad : ∀ k y, padCLM k y = padDisp y k := fun k y ↦ by
    dsimp [padCLM]
    rw [padDisp_apply]
    split_ifs <;> rfl
  have hstretch : ∀ j y, stretchCLM j y = bondStretch y j := fun j y ↦ by
    simp [stretchCLM, hpad, bondStretch_apply]
  have hterm : ∀ j : Fin (N + 1),
      HasFDerivAt (fun y : Fin N → ℝ ↦
        (1 / 2 : ℝ) * (bondStretch y j) ^ 2 + (α / 3) * (bondStretch y j) ^ 3)
        ((bondStretch x j + α * (bondStretch x j) ^ 2) • stretchCLM j) x := fun j ↦ by
    have hscalar : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2 + (α / 3) * u ^ 3)
        (bondStretch x j + α * (bondStretch x j) ^ 2) (bondStretch x j) := by
      have hd2 : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2) (bondStretch x j)
          (bondStretch x j) := by
        simpa using ((hasDerivAt_pow 2 (bondStretch x j)).const_mul (1 / 2 : ℝ))
      have hd3 : HasDerivAt (fun u : ℝ ↦ (α / 3) * u ^ 3) (α * (bondStretch x j) ^ 2)
          (bondStretch x j) := by
        convert ((hasDerivAt_pow 3 (bondStretch x j)).const_mul (α / 3)) using 1
        ring
      exact hd2.add hd3
    have hf : HasFDerivAt (fun y : Fin N → ℝ ↦ bondStretch y j) (stretchCLM j) x := by
      have heq : (fun y : Fin N → ℝ ↦ bondStretch y j) = stretchCLM j :=
        funext fun y ↦ (hstretch j y).symm
      rw [heq]
      exact (stretchCLM j).hasFDerivAt
    exact hscalar.comp_hasFDerivAt x hf
  have hsum : HasFDerivAt (fputPotential α)
      (∑ j : Fin (N + 1), (bondStretch x j + α * (bondStretch x j) ^ 2) • stretchCLM j) x := by
    rw [show fputPotential α = fun y : Fin N → ℝ ↦
        ∑ j : Fin (N + 1), ((1 / 2 : ℝ) * (bondStretch y j) ^ 2 + (α / 3) * (bondStretch y j) ^ 3)
        from funext (fputPotential_apply α)]
    exact HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
  refine hsum.congr_fderiv ?_
  ext h
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hstretch]
  rw [sum_mul_bondStretch (fun j ↦ bondStretch x j + α * (bondStretch x j) ^ 2) h,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fputForce_apply]
  ring

/-- **Hamiltonian force identity**: the negative partial derivative of `fputPotential α` along the
`j`-th coordinate basis vector equals `fputForce α x j`. -/
theorem neg_fderiv_fputPotential_single {N : ℕ} (α : ℝ) (x : Fin N → ℝ) (j : Fin N) :
    -fderiv ℝ (fputPotential α) x (Pi.single j 1) = fputForce α x j := by
  rw [(hasFDerivAt_fputPotential α x).fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · intro abs
    exact (abs (Finset.mem_univ j)).elim

/-! ### 3. Hamilton's Equations, Second-Order Equivalence, and Energy Conservation -/

/-- First-order Hamilton's equations for a trajectory `(x, p)` of the FPUT-`α` lattice:
`x'_j(t) = p_j(t)` and `p'_j(t) = fputForce α (x t) j` for all `t : ℝ` and `j : Fin N`. -/
def IsFputSol (N : ℕ) (α : ℝ) (x p : ℝ → Fin N → ℝ) : Prop :=
  ∀ t j, HasDerivAt (fun s ↦ x s j) (p t j) t ∧ HasDerivAt (fun s ↦ p s j) (fputForce α (x t) j) t

/-- Definitional equality for `IsFputSol`. -/
theorem isFputSol_def (N : ℕ) (α : ℝ) (x p : ℝ → Fin N → ℝ) :
    IsFputSol N α x p =
      ∀ t j, HasDerivAt (fun s ↦ x s j) (p t j) t ∧
        HasDerivAt (fun s ↦ p s j) (fputForce α (x t) j) t :=
  rfl

/-- Equivalence characterization of `IsFputSol`. -/
@[simp, grind =]
theorem isFputSol_iff {N : ℕ} {α : ℝ} {x p : ℝ → Fin N → ℝ} :
    IsFputSol N α x p ↔
      ∀ t j, HasDerivAt (fun s ↦ x s j) (p t j) t ∧
        HasDerivAt (fun s ↦ p s j) (fputForce α (x t) j) t :=
  Iff.rfl

private lemma hasDerivAt_second_order_iff {x p F : ℝ → ℝ} :
    (∀ t, HasDerivAt x (p t) t ∧ HasDerivAt p (F t) t) ↔
      (∀ t, HasDerivAt x (p t) t) ∧ (∀ t, HasDerivAt (deriv x) (F t) t) := by
  constructor
  · intro h
    refine ⟨fun t ↦ (h t).1, fun t ↦ ?_⟩
    have hderiv : deriv x = p := funext fun s ↦ (h s).1.deriv
    rw [hderiv]
    exact (h t).2
  · rintro ⟨hx, hxx⟩ t
    refine ⟨hx t, ?_⟩
    have hderiv : p = deriv x := funext fun s ↦ (hx s).deriv.symm
    rw [hderiv]
    exact hxx t

/-- Equivalence between Hamilton's first-order system `IsFputSol` and the second-order Newtonian
equations of motion `x''_j = fputForce α x j`. -/
theorem isFputSol_iff_second_order {N : ℕ} {α : ℝ} {x p : ℝ → Fin N → ℝ} :
    IsFputSol N α x p ↔
      (∀ t j, HasDerivAt (fun s ↦ x s j) (p t j) t) ∧
        (∀ t j, HasDerivAt (fun s ↦ deriv (fun u ↦ x u j) s) (fputForce α (x t) j) t) := by
  rw [isFputSol_iff, forall_comm]
  constructor
  · intro h
    refine ⟨fun t j ↦ (h j t).1, fun t j ↦ ((hasDerivAt_second_order_iff.mp (h j)).2 t)⟩
  · rintro ⟨h1, h2⟩ j
    exact hasDerivAt_second_order_iff.mpr ⟨fun t ↦ h1 t j, fun t ↦ h2 t j⟩

/-- Purely second-order characterization of `IsFputSol` for `p = x'` with differentiability
guard. -/
theorem isFputSol_deriv_iff {N : ℕ} {α : ℝ} {x : ℝ → Fin N → ℝ} :
    IsFputSol N α x (fun t j ↦ deriv (fun u ↦ x u j) t) ↔
      ∀ t j, DifferentiableAt ℝ (fun u ↦ x u j) t ∧
        HasDerivAt (fun s ↦ deriv (fun u ↦ x u j) s) (fputForce α (x t) j) t := by
  rw [isFputSol_iff_second_order]
  exact ⟨fun ⟨h1, h2⟩ t j ↦ ⟨(h1 t j).differentiableAt, h2 t j⟩,
    fun h ↦ ⟨fun t j ↦ (h t j).1.hasDerivAt, fun t j ↦ (h t j).2⟩⟩

/-- Along any solution `IsFputSol`, the time derivative of `fputHamiltonian` is zero. -/
theorem hasDerivAt_fputHamiltonian_of_isFputSol {N : ℕ} {α : ℝ} {x p : ℝ → Fin N → ℝ}
    (hsol : IsFputSol N α x p) (t : ℝ) :
    HasDerivAt (fun s ↦ fputHamiltonian α (x s) (p s)) 0 t := by
  have hkin : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ∑ j : Fin N, (p s j) ^ 2)
      (∑ j : Fin N, p t j * fputForce α (x t) j) t := by
    have hsq : ∀ j : Fin N, HasDerivAt (fun s ↦ (p s j) ^ 2)
        (2 * p t j * fputForce α (x t) j) t := fun j ↦ by
      convert ((hsol t j).2.pow 2) using 1
      ring
    have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hsq j).const_mul (1 / 2 : ℝ)
    convert hsum using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hpot : HasDerivAt (fun s ↦ fputPotential α (x s))
      (-∑ j : Fin N, fputForce α (x t) j * p t j) t := by
    have hx : HasDerivAt x (p t) t := hasDerivAt_pi.mpr fun j ↦ (hsol t j).1
    have hc := (hasFDerivAt_fputPotential α (x t)).comp_hasDerivAt t hx
    refine hc.congr_deriv ?_
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [show (fun s ↦ fputHamiltonian α (x s) (p s)) =
      fun s ↦ (1 / 2 : ℝ) * ∑ j : Fin N, (p s j) ^ 2 + fputPotential α (x s) from
    funext fun s ↦ fputHamiltonian_apply α (x s) (p s)]
  refine (hkin.add hpot).congr_deriv ?_
  have hcomm : (∑ j : Fin N, p t j * fputForce α (x t) j) =
      ∑ j : Fin N, fputForce α (x t) j * p t j :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  linarith

/-- **Conservation of Hamiltonian energy**: along any solution `IsFputSol`,
`fputHamiltonian α (x t) (p t) = fputHamiltonian α (x 0) (p 0)` for every `t : ℝ`. -/
theorem fputHamiltonian_const_of_isFputSol {N : ℕ} {α : ℝ} {x p : ℝ → Fin N → ℝ}
    (hsol : IsFputSol N α x p) (t : ℝ) :
    fputHamiltonian α (x t) (p t) = fputHamiltonian α (x 0) (p 0) := by
  have hd := hasDerivAt_fputHamiltonian_of_isFputSol hsol
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-! ### 4. Equilibrium and Nonlinear Force Witnesses -/

/-- Zero equilibrium solution witness `x(t) = 0, p(t) = 0` for arbitrary `N : ℕ` and `α : ℝ`. -/
theorem isFputSol_zero (N : ℕ) (α : ℝ) :
    IsFputSol N α (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  intro t j
  have hf0 : fputForce α (fun _ ↦ (0 : ℝ)) j = 0 := by
    simp [fputForce_apply, padDisp_apply]
  exact ⟨hasDerivAt_const t (0 : ℝ), by rw [hf0]; exact hasDerivAt_const t (0 : ℝ)⟩

/-- Explicit `Fin 2` nonlinear force evaluation on `Pi.single 0 1`: the second component equals
`-α`. -/
theorem fputNonlinearForce_fin_two_single_apply (α : ℝ) :
    fputNonlinearForce α (Pi.single 0 1 : Fin 2 → ℝ) 1 = -α := by
  rw [fputNonlinearForce_apply, bondStretch_apply, bondStretch_apply]
  have h1 : padDisp (Pi.single 0 1 : Fin 2 → ℝ) 3 = 0 :=
    padDisp_of_gt (Pi.single 0 1 : Fin 2 → ℝ) (by omega)
  have h2 : padDisp (Pi.single 0 1 : Fin 2 → ℝ) 2 = 0 := by
    simpa using padDisp_succ_fin (Pi.single 0 1 : Fin 2 → ℝ) 1
  have h3 : padDisp (Pi.single 0 1 : Fin 2 → ℝ) 1 = 1 := by
    simpa using padDisp_succ_fin (Pi.single 0 1 : Fin 2 → ℝ) 0
  simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_one]
  rw [h1, h2, h3]
  ring

/-- **Non-degenerate nonlinear witness (`N = 2`, `α ≠ 0`)**: `fputNonlinearForce` is nonzero on
`Pi.single 0 1 : Fin 2 → ℝ`. -/
theorem fputNonlinearForce_fin_two_single_ne_zero {α : ℝ} (hα : α ≠ 0) :
    fputNonlinearForce α (Pi.single 0 1 : Fin 2 → ℝ) ≠ 0 := by
  intro h0
  have h1 := congr_fun h0 1
  rw [fputNonlinearForce_fin_two_single_apply, Pi.zero_apply] at h1
  exact hα (neg_eq_zero.mp h1)

end RealSpace

end Papers.arxiv_2212_05644
