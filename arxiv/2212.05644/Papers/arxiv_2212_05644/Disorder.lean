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

public import Papers.arxiv_2212_05644.Lattice

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Symmetric Disordered FPUT-α Lattices and Tolerance Profiles

Formalization of tolerance intervals `v_j ∈ [1 - 0.01 τ, 1 + 0.01 τ]` and the symmetric
disordered Hamiltonian FPUT-`α` lattice from Section 3 of Zulkarnain, H. Susanto, and
C. G. Antonopoulos, *Energy-recurrence Breakdown and Chaos in Disordered Fermi-Pasta-Ulam-Tsingou
Lattices* (`arXiv:2212.05644v1`).

## Main declarations

* `Papers.arxiv_2212_05644.IsToleranceProfile`,
  `Papers.arxiv_2212_05644.IsToleranceProfile.pos`,
  `Papers.arxiv_2212_05644.IsToleranceProfile.ne_zero`,
  `Papers.arxiv_2212_05644.isToleranceProfile_one`,
  `Papers.arxiv_2212_05644.isToleranceProfile_zero_iff`,
  `Papers.arxiv_2212_05644.exists_isToleranceProfile_nonpos_of_ge_100`: tolerance interval
  predicate, sign/endpoint properties, and sharpness of `τ < 100`.
* `Papers.arxiv_2212_05644.symDisorderStretch`, `Papers.arxiv_2212_05644.symDisorderForce`,
  `Papers.arxiv_2212_05644.symDisorderPotential`,
  `Papers.arxiv_2212_05644.symDisorderHamiltonian`,
  `Papers.arxiv_2212_05644.hasFDerivAt_symDisorderPotential`,
  `Papers.arxiv_2212_05644.neg_fderiv_symDisorderPotential_single`,
  `Papers.arxiv_2212_05644.IsSymDisorderHamSol`,
  `Papers.arxiv_2212_05644.isSymDisorderHamSol_iff_second_order`,
  `Papers.arxiv_2212_05644.isSymDisorderHamSol_iff_second_order_of_tolerance`,
  `Papers.arxiv_2212_05644.symDisorderHamiltonian_const_of_isSymDisorderHamSol`,
  `Papers.arxiv_2212_05644.symDisorderHamiltonian_const_of_tolerance`,
  `Papers.arxiv_2212_05644.isSymDisorderHamSol_zero`: symmetric disordered Hamiltonian model,
  Fréchet gradient identity, second-order ODE equivalence, and exact energy conservation.

## Source correspondence

* `fput_csf_arXiv.tex`, Section 3 (`lines 190–201`):
  * Eqs. (9)–(10) (`lines 192–200`): `IsToleranceProfile`,
    `symDisorderStretch`, `symDisorderForce`, `symDisorderPotential`, `symDisorderHamiltonian`,
    `hasFDerivAt_symDisorderPotential`, `IsSymDisorderHamSol`,
    `isSymDisorderHamSol_iff_second_order`, `isSymDisorderHamSol_iff_second_order_of_tolerance`,
    `symDisorderHamiltonian_const_of_isSymDisorderHamSol`,
    `symDisorderHamiltonian_const_of_tolerance`.

## Formalization Notes

* Line 197 (Eq. (10)): the kinetic sum is indexed from `j = 0` to `N` while fixed
  boundary data `p_0 = 0` (from line 101) leaves only interior momenta `p_1, …, p_N` active and
  particle tolerances `v_1, …, v_N` must be nonzero (`p_j^2 / v_j`); Lean sums kinetic energy over
  `j : Fin N`, guards general profiles by `∀ j, v j ≠ 0`, and derives `∀ j, v j ≠ 0`
  automatically for any tolerance profile with `τ < 100` (`IsToleranceProfile.ne_zero`).
* Line 200 (Section 3): the prose states that Gaussian variabilities with standard deviation
  `σ = (1 / 3) * 0.01 τ` lie in `[1 - 0.01 τ, 1 + 0.01 τ]` (standard `3σ`-truncation convention);
  `IsToleranceProfile` formalizes this deterministic interval support directly, with `τ < 100`
  verified sharp for positivity and non-vanishing by `exists_isToleranceProfile_nonpos_of_ge_100`.
-/

public section

namespace Papers.arxiv_2212_05644

/-! ### 1. Tolerance Profile -/

section Tolerance

/-- Tolerance profile requiring every particle parameter `v j` to lie in
`[1 - 0.01 * τ, 1 + 0.01 * τ]`. -/
def IsToleranceProfile {N : ℕ} (τ : ℝ) (v : Fin N → ℝ) : Prop :=
  ∀ j : Fin N, v j ∈ Set.Icc (1 - (1 / 100 : ℝ) * τ) (1 + (1 / 100 : ℝ) * τ)

/-- Definitional unfolding of `IsToleranceProfile`. -/
theorem isToleranceProfile_def {N : ℕ} (τ : ℝ) (v : Fin N → ℝ) :
    IsToleranceProfile τ v =
      (∀ j : Fin N, v j ∈ Set.Icc (1 - (1 / 100 : ℝ) * τ) (1 + (1 / 100 : ℝ) * τ)) :=
  by rfl

/-- Characterization of `IsToleranceProfile`. -/
@[simp, grind =]
theorem isToleranceProfile_iff {N : ℕ} (τ : ℝ) (v : Fin N → ℝ) :
    IsToleranceProfile τ v ↔
      ∀ j : Fin N, v j ∈ Set.Icc (1 - (1 / 100 : ℝ) * τ) (1 + (1 / 100 : ℝ) * τ) :=
  Iff.rfl

/-- Strict positivity of every entry in a tolerance profile whenever `τ < 100`. -/
theorem IsToleranceProfile.pos {N : ℕ} {τ : ℝ} {v : Fin N → ℝ}
    (hv : IsToleranceProfile τ v) (hτ : τ < 100) (j : Fin N) : 0 < v j := by
  have hj := (hv j).1
  linarith

/-- Every entry in a tolerance profile is nonzero whenever `τ < 100`. -/
theorem IsToleranceProfile.ne_zero {N : ℕ} {τ : ℝ} {v : Fin N → ℝ}
    (hv : IsToleranceProfile τ v) (hτ : τ < 100) (j : Fin N) : v j ≠ 0 :=
  (hv.pos hτ j).ne'

/-- Sharpness of `τ < 100`: whenever `100 ≤ τ` and `0 < N`, there exists a valid tolerance profile
with a non-positive entry (`1 - 0.01 τ ≤ 0`). -/
theorem exists_isToleranceProfile_nonpos_of_ge_100 {N : ℕ} (hN : 0 < N) {τ : ℝ} (hτ : 100 ≤ τ) :
    ∃ v : Fin N → ℝ, IsToleranceProfile τ v ∧ ∃ j : Fin N, v j ≤ 0 := by
  let v : Fin N → ℝ := fun _ ↦ 1 - (1 / 100 : ℝ) * τ
  refine ⟨v, fun _ ↦ ?_, ⟨0, hN⟩, ?_⟩
  · dsimp only [v]
    exact ⟨le_rfl, by linarith⟩
  · dsimp only [v]
    linarith

/-- The homogeneous profile `fun _ ↦ 1` satisfies `IsToleranceProfile τ` when `0 ≤ τ`. -/
theorem isToleranceProfile_one {N : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) :
    IsToleranceProfile τ (fun _ : Fin N ↦ 1) :=
  fun _ ↦ ⟨by linarith, by linarith⟩

/-- Zero tolerance `τ = 0` holds if and only if every particle tolerance equals `1`. -/
theorem isToleranceProfile_zero_iff {N : ℕ} (v : Fin N → ℝ) :
    IsToleranceProfile 0 v ↔ ∀ j : Fin N, v j = 1 := by
  simp only [isToleranceProfile_iff, mul_zero, sub_zero, add_zero, Set.Icc_self,
    Set.mem_singleton_iff]

end Tolerance

/-! ### 2. Symmetric Disordered FPUT-α System -/

section SymmetricDisorder

private lemma padDisp_mul {N : ℕ} (v x : Fin N → ℝ) (k : ℕ) :
    padDisp (fun i ↦ v i * x i) k = padDisp v k * padDisp x k := by
  simp only [padDisp_apply]
  split_ifs <;> ring

/-- Weighted bond stretch `v_{j + 1} x_{j + 1} - v_j x_j` for `j : Fin (N + 1)` with fixed
boundary padding `x_0 = x_{N + 1} = 0`. -/
def symDisorderStretch {N : ℕ} (v x : Fin N → ℝ) (j : Fin (N + 1)) : ℝ :=
  bondStretch (fun i ↦ v i * x i) j

/-- Definitional unfolding of `symDisorderStretch`. -/
theorem symDisorderStretch_def {N : ℕ} (v x : Fin N → ℝ) :
    symDisorderStretch v x = fun j ↦ bondStretch (fun i ↦ v i * x i) j :=
  by rfl

/-- Component formula for `symDisorderStretch`. -/
@[simp, grind =]
theorem symDisorderStretch_apply {N : ℕ} (v x : Fin N → ℝ) (j : Fin (N + 1)) :
    symDisorderStretch v x j = bondStretch (fun i ↦ v i * x i) j :=
  by rfl

/-- Homogeneous specialization (`v = 1`) of `symDisorderStretch`. -/
theorem symDisorderStretch_one {N : ℕ} (x : Fin N → ℝ) (j : Fin (N + 1)) :
    symDisorderStretch 1 x j = bondStretch x j := by
  simp [symDisorderStretch_apply]

/-- Explicit padded boundary formula `v_{j + 1} x_{j + 1} - v_j x_j`. -/
theorem symDisorderStretch_eq_padDisp {N : ℕ} (v x : Fin N → ℝ) (j : Fin (N + 1)) :
    symDisorderStretch v x j =
      padDisp (fun i ↦ v i * x i) (j.1 + 1) - padDisp (fun i ↦ v i * x i) j.1 := by
  rw [symDisorderStretch_apply, bondStretch_apply]

/-- Factored padded formula `padDisp v (j + 1) * padDisp x (j + 1) - padDisp v j * padDisp x j`. -/
theorem symDisorderStretch_eq_padDisp_mul {N : ℕ} (v x : Fin N → ℝ) (j : Fin (N + 1)) :
    symDisorderStretch v x j =
      padDisp v (j.1 + 1) * padDisp x (j.1 + 1) - padDisp v j.1 * padDisp x j.1 := by
  rw [symDisorderStretch_eq_padDisp, padDisp_mul, padDisp_mul]

/-- Additivity of `symDisorderStretch` in the displacement vector. -/
theorem symDisorderStretch_add {N : ℕ} (v x y : Fin N → ℝ) (j : Fin (N + 1)) :
    symDisorderStretch v (x + y) j = symDisorderStretch v x j + symDisorderStretch v y j := by
  simp only [symDisorderStretch_eq_padDisp, padDisp_apply, Pi.add_apply]
  split_ifs <;> ring

/-- Scalar homogeneity of `symDisorderStretch` in the displacement vector. -/
theorem symDisorderStretch_smul {N : ℕ} (v : Fin N → ℝ) (c : ℝ) (x : Fin N → ℝ)
    (j : Fin (N + 1)) :
    symDisorderStretch v (c • x) j = c * symDisorderStretch v x j := by
  simp only [symDisorderStretch_eq_padDisp, padDisp_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Force acting on particle `j : Fin N` in the symmetric disordered FPUT-`α` system. -/
def symDisorderForce {N : ℕ} (α : ℝ) (v x : Fin N → ℝ) (j : Fin N) : ℝ :=
  fputForce α (fun i ↦ v i * x i) j

/-- Definitional unfolding of `symDisorderForce`. -/
theorem symDisorderForce_def {N : ℕ} (α : ℝ) (v x : Fin N → ℝ) :
    symDisorderForce α v x = fun j ↦ fputForce α (fun i ↦ v i * x i) j :=
  by rfl

/-- Component formula for `symDisorderForce`. -/
@[simp, grind =]
theorem symDisorderForce_apply {N : ℕ} (α : ℝ) (v x : Fin N → ℝ) (j : Fin N) :
    symDisorderForce α v x j = fputForce α (fun i ↦ v i * x i) j :=
  by rfl

/-- Homogeneous specialization (`v = 1`) of `symDisorderForce`. -/
theorem symDisorderForce_one {N : ℕ} (α : ℝ) (x : Fin N → ℝ) (j : Fin N) :
    symDisorderForce α 1 x j = fputForce α x j := by
  simp [symDisorderForce_apply]

/-- Expansion of `symDisorderForce` in terms of `symDisorderStretch`. -/
theorem symDisorderForce_eq_stretch {N : ℕ} (α : ℝ) (v x : Fin N → ℝ) (j : Fin N) :
    symDisorderForce α v x j =
      symDisorderStretch v x j.succ + α * (symDisorderStretch v x j.succ) ^ 2 -
        symDisorderStretch v x j.castSucc - α * (symDisorderStretch v x j.castSucc) ^ 2 := by
  rw [symDisorderForce_apply, fputForce_apply, symDisorderStretch_apply, symDisorderStretch_apply]

/-- Potential energy of the symmetric disordered FPUT-`α` lattice. -/
noncomputable def symDisorderPotential {N : ℕ} (α : ℝ) (v x : Fin N → ℝ) : ℝ :=
  fputPotential α (fun i ↦ v i * x i)

/-- Definitional unfolding of `symDisorderPotential`. -/
theorem symDisorderPotential_def {N : ℕ} (α : ℝ) (v : Fin N → ℝ) :
    symDisorderPotential α v = fun x ↦ fputPotential α (fun i ↦ v i * x i) :=
  by rfl

/-- Evaluation formula for `symDisorderPotential`. -/
@[simp, grind =]
theorem symDisorderPotential_apply {N : ℕ} (α : ℝ) (v x : Fin N → ℝ) :
    symDisorderPotential α v x = fputPotential α (fun i ↦ v i * x i) :=
  by rfl

/-- Homogeneous specialization (`v = 1`) of `symDisorderPotential`. -/
theorem symDisorderPotential_one {N : ℕ} (α : ℝ) (x : Fin N → ℝ) :
    symDisorderPotential α 1 x = fputPotential α x := by
  simp [symDisorderPotential_apply]

/-- Sum-of-stretches expression for `symDisorderPotential`. -/
theorem symDisorderPotential_eq_sum_stretch {N : ℕ} (α : ℝ) (v x : Fin N → ℝ) :
    symDisorderPotential α v x =
      ∑ j : Fin (N + 1),
        ((1 / 2 : ℝ) * (symDisorderStretch v x j) ^ 2 +
          (α / 3) * (symDisorderStretch v x j) ^ 3) := by
  simp [symDisorderPotential_apply, fputPotential_apply, symDisorderStretch_apply]

/-- Total Hamiltonian `H(x, p) = (1 / 2) ∑ j, p_j^2 / v_j + V_α(v * x)` of the symmetric
disordered FPUT-`α` lattice. -/
noncomputable def symDisorderHamiltonian {N : ℕ} (α : ℝ) (v x p : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ j : Fin N, (p j) ^ 2 / v j) + symDisorderPotential α v x

/-- Definitional unfolding of `symDisorderHamiltonian`. -/
theorem symDisorderHamiltonian_def {N : ℕ} (α : ℝ) (v : Fin N → ℝ) :
    symDisorderHamiltonian α v =
      fun x p ↦ (1 / 2 : ℝ) * (∑ j : Fin N, (p j) ^ 2 / v j) + symDisorderPotential α v x :=
  by rfl

/-- Evaluation formula for `symDisorderHamiltonian`. -/
@[simp, grind =]
theorem symDisorderHamiltonian_apply {N : ℕ} (α : ℝ) (v x p : Fin N → ℝ) :
    symDisorderHamiltonian α v x p =
      (1 / 2 : ℝ) * (∑ j : Fin N, (p j) ^ 2 / v j) + symDisorderPotential α v x :=
  by rfl

/-- Homogeneous specialization (`v = 1`) of `symDisorderHamiltonian`. -/
theorem symDisorderHamiltonian_one {N : ℕ} (α : ℝ) (x p : Fin N → ℝ) :
    symDisorderHamiltonian α 1 x p = fputHamiltonian α x p := by
  simp [symDisorderHamiltonian_apply, fputHamiltonian_apply]

/-- **Fréchet derivative of the symmetric disordered potential**: the `i`-th gradient component of
`symDisorderPotential α v` at `x` is `-v_i * symDisorderForce α v x i`. -/
theorem hasFDerivAt_symDisorderPotential {N : ℕ} (α : ℝ) (v x : Fin N → ℝ) :
    HasFDerivAt (symDisorderPotential α v)
      (∑ i : Fin N,
        (-v i * symDisorderForce α v x i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i) x := by
  let L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
    ∑ i : Fin N, (v i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).smulRight
      (Pi.single i (1 : ℝ))
  have hL : ∀ y i, L y i = v i * y i := fun y i ↦ by
    simp only [L, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk.symm]
    · intro abs; exact (abs (Finset.mem_univ i)).elim
  have hcomp : symDisorderPotential α v = fun y ↦ fputPotential α (L y) := by
    ext y; rw [symDisorderPotential_apply]; congr 1; ext i; exact (hL y i).symm
  have hpot := (hasFDerivAt_fputPotential α (L x)).comp x L.hasFDerivAt
  change HasFDerivAt (fun y ↦ fputPotential α (L y)) _ x at hpot
  rw [← hcomp] at hpot
  refine hpot.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hL h i, symDisorderForce_apply, show L x = fun j ↦ v j * x j from funext (hL x)]
  ring

/-- **Hamiltonian gradient identity for the symmetric disordered potential**: the negative partial
derivative of `symDisorderPotential α v` along the `j`-th coordinate vector equals
`v j * symDisorderForce α v x j`. -/
theorem neg_fderiv_symDisorderPotential_single {N : ℕ} (α : ℝ) (v x : Fin N → ℝ) (j : Fin N) :
    -fderiv ℝ (symDisorderPotential α v) x (Pi.single j 1) =
      v j * symDisorderForce α v x j := by
  rw [(hasFDerivAt_symDisorderPotential α v x).fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro abs; exact (abs (Finset.mem_univ j)).elim

/-- First-order Hamilton's equations for the symmetric disordered FPUT-`α` system:
`x'_j(t) = p_j(t) / v_j` and `p'_j(t) = v_j * symDisorderForce α v (x t) j`. -/
def IsSymDisorderHamSol (N : ℕ) (α : ℝ) (v : Fin N → ℝ) (x p : ℝ → Fin N → ℝ) : Prop :=
  ∀ t j, HasDerivAt (fun s ↦ x s j) (p t j / v j) t ∧
    HasDerivAt (fun s ↦ p s j) (v j * symDisorderForce α v (x t) j) t

/-- Definitional equality for `IsSymDisorderHamSol`. -/
theorem isSymDisorderHamSol_def (N : ℕ) (α : ℝ) (v : Fin N → ℝ) (x p : ℝ → Fin N → ℝ) :
    IsSymDisorderHamSol N α v x p =
      (∀ t j, HasDerivAt (fun s ↦ x s j) (p t j / v j) t ∧
        HasDerivAt (fun s ↦ p s j) (v j * symDisorderForce α v (x t) j) t) :=
  by rfl

/-- Characterization of `IsSymDisorderHamSol`. -/
@[simp, grind =]
theorem isSymDisorderHamSol_iff {N : ℕ} {α : ℝ} {v : Fin N → ℝ}
    {x p : ℝ → Fin N → ℝ} :
    IsSymDisorderHamSol N α v x p ↔
      ∀ t j, HasDerivAt (fun s ↦ x s j) (p t j / v j) t ∧
        HasDerivAt (fun s ↦ p s j) (v j * symDisorderForce α v (x t) j) t :=
  Iff.rfl

/-- Equivalence between Hamilton's equations `IsSymDisorderHamSol` and the second-order
equations of motion `x''_j = symDisorderForce α v x j`, guarded by `∀ j, v j ≠ 0`. -/
theorem isSymDisorderHamSol_iff_second_order {N : ℕ} {α : ℝ} {v : Fin N → ℝ}
    (hv : ∀ j, v j ≠ 0) {x p : ℝ → Fin N → ℝ} :
    IsSymDisorderHamSol N α v x p ↔
      ∀ t j, p t j = v j * deriv (fun u ↦ x u j) t ∧
        DifferentiableAt ℝ (fun u ↦ x u j) t ∧
        HasDerivAt (fun s ↦ deriv (fun u ↦ x u j) s) (symDisorderForce α v (x t) j) t := by
  constructor
  · intro hsol t j
    have hderiv : deriv (fun u ↦ x u j) = fun s ↦ p s j / v j :=
      funext fun s ↦ (hsol s j).1.deriv
    have hp : p t j = v j * deriv (fun u ↦ x u j) t := by
      have ht : deriv (fun u ↦ x u j) t = p t j / v j := (hsol t j).1.deriv
      field_simp [hv j] at ht ⊢; linarith
    have hdd : HasDerivAt (fun s ↦ deriv (fun u ↦ x u j) s) (symDisorderForce α v (x t) j) t := by
      rw [hderiv]
      refine ((hsol t j).2.div_const (v j)).congr_deriv ?_
      field_simp [hv j]
    exact ⟨hp, (hsol t j).1.differentiableAt, hdd⟩
  · intro h t j
    have hdx : HasDerivAt (fun s ↦ x s j) (p t j / v j) t := by
      rw [(h t j).1]; refine (h t j).2.1.hasDerivAt.congr_deriv ?_; field_simp [hv j]
    have hdp : HasDerivAt (fun s ↦ p s j) (v j * symDisorderForce α v (x t) j) t := by
      rw [show (fun s ↦ p s j) = fun s ↦ v j * deriv (fun u ↦ x u j) s from
        funext fun s ↦ (h s j).1]
      exact (h t j).2.2.const_mul (v j)
    exact ⟨hdx, hdp⟩

/-- When `v = fun _ ↦ 1`, `IsSymDisorderHamSol` coincides with `IsFputSol`. -/
theorem isSymDisorderHamSol_one_iff {N : ℕ} {α : ℝ} {x p : ℝ → Fin N → ℝ} :
    IsSymDisorderHamSol N α (fun _ ↦ 1) x p ↔ IsFputSol N α x p := by
  simp only [isSymDisorderHamSol_iff, isFputSol_iff, div_one, one_mul]
  rw [show (fun _ : Fin N ↦ (1 : ℝ)) = 1 from rfl]
  simp_rw [fun t j ↦ symDisorderForce_one α (x t) j]

/-- Along any solution `IsSymDisorderHamSol` with `∀ j, v j ≠ 0`, the time derivative of
`symDisorderHamiltonian` is zero. -/
theorem hasDerivAt_symDisorderHamiltonian_of_isSymDisorderHamSol {N : ℕ} {α : ℝ}
    {v : Fin N → ℝ} (hv : ∀ j, v j ≠ 0) {x p : ℝ → Fin N → ℝ}
    (hsol : IsSymDisorderHamSol N α v x p) (t : ℝ) :
    HasDerivAt (fun s ↦ symDisorderHamiltonian α v (x s) (p s)) 0 t := by
  have hkin : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ∑ j : Fin N, (p s j) ^ 2 / v j)
      (∑ j : Fin N, p t j * symDisorderForce α v (x t) j) t := by
    have hterm : ∀ j : Fin N, HasDerivAt (fun s ↦ (p s j) ^ 2 / v j)
        (2 * p t j * symDisorderForce α v (x t) j) t := fun j ↦ by
      refine (((hsol t j).2.pow 2).div_const (v j)).congr_deriv ?_
      field_simp [hv j]; ring
    refine ((HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j).const_mul
      (1 / 2 : ℝ)).congr_deriv ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hpot : HasDerivAt (fun s ↦ symDisorderPotential α v (x s))
      (-∑ j : Fin N, symDisorderForce α v (x t) j * p t j) t := by
    have hx : HasDerivAt x (fun j ↦ p t j / v j) t := hasDerivAt_pi.mpr fun j ↦ (hsol t j).1
    refine ((hasFDerivAt_symDisorderPotential α v (x t)).comp_hasDerivAt t hx).congr_deriv ?_
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hv j]
  rw [show (fun s ↦ symDisorderHamiltonian α v (x s) (p s)) =
      fun s ↦ (1 / 2 : ℝ) * ∑ j : Fin N, (p s j) ^ 2 / v j + symDisorderPotential α v (x s) from
    funext fun s ↦ symDisorderHamiltonian_apply α v (x s) (p s)]
  refine (hkin.add hpot).congr_deriv ?_
  have hcomm : (∑ j : Fin N, p t j * symDisorderForce α v (x t) j) =
      ∑ j : Fin N, symDisorderForce α v (x t) j * p t j :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  linarith

/-- **Conservation of Hamiltonian energy**: along any solution `IsSymDisorderHamSol` with
`∀ j, v j ≠ 0`, `symDisorderHamiltonian α v (x t) (p t)` is constant in `t`. -/
theorem symDisorderHamiltonian_const_of_isSymDisorderHamSol {N : ℕ} {α : ℝ}
    {v : Fin N → ℝ} (hv : ∀ j, v j ≠ 0) {x p : ℝ → Fin N → ℝ}
    (hsol : IsSymDisorderHamSol N α v x p) (t : ℝ) :
    symDisorderHamiltonian α v (x t) (p t) = symDisorderHamiltonian α v (x 0) (p 0) := by
  have hd := hasDerivAt_symDisorderHamiltonian_of_isSymDisorderHamSol hv hsol
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Second-order ODE equivalence for any `IsToleranceProfile τ v` with `τ < 100` (where
`IsToleranceProfile.ne_zero` automatically discharges `∀ j, v j ≠ 0`). -/
theorem isSymDisorderHamSol_iff_second_order_of_tolerance {N : ℕ} {α τ : ℝ} {v : Fin N → ℝ}
    (hv : IsToleranceProfile τ v) (hτ : τ < 100) {x p : ℝ → Fin N → ℝ} :
    IsSymDisorderHamSol N α v x p ↔
      ∀ t j, p t j = v j * deriv (fun u ↦ x u j) t ∧
        DifferentiableAt ℝ (fun u ↦ x u j) t ∧
        HasDerivAt (fun s ↦ deriv (fun u ↦ x u j) s) (symDisorderForce α v (x t) j) t :=
  isSymDisorderHamSol_iff_second_order (hv.ne_zero hτ)

/-- Conservation of Hamiltonian energy along any solution `IsSymDisorderHamSol` for a tolerance
profile `IsToleranceProfile τ v` with `τ < 100`. -/
theorem symDisorderHamiltonian_const_of_tolerance {N : ℕ} {α τ : ℝ} {v : Fin N → ℝ}
    (hv : IsToleranceProfile τ v) (hτ : τ < 100) {x p : ℝ → Fin N → ℝ}
    (hsol : IsSymDisorderHamSol N α v x p) (t : ℝ) :
    symDisorderHamiltonian α v (x t) (p t) = symDisorderHamiltonian α v (x 0) (p 0) :=
  symDisorderHamiltonian_const_of_isSymDisorderHamSol (hv.ne_zero hτ) hsol t

/-- Zero equilibrium solution witness for `IsSymDisorderHamSol`. -/
theorem isSymDisorderHamSol_zero (N : ℕ) (α : ℝ) (v : Fin N → ℝ) :
    IsSymDisorderHamSol N α v (fun _ _ ↦ 0) (fun _ _ ↦ 0) := fun t j ↦ by
  have hf0 : symDisorderForce α v (fun _ ↦ (0 : ℝ)) j = 0 := by
    simp [symDisorderForce_apply, fputForce_apply, padDisp_apply]
  exact ⟨by simpa using hasDerivAt_const t (0 : ℝ),
    by rw [hf0, mul_zero]; exact hasDerivAt_const t (0 : ℝ)⟩

end SymmetricDisorder

end Papers.arxiv_2212_05644
