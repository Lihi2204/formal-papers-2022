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

public import PaperLib.Analysis.ODE.HamiltonianRiccati
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.ODE.Floquet
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.Charpoly.Symplectic

/-!
# Spring-Mass Chains under Periodic Progressive Modulation

This module formalizes the mathematical foundations of one-dimensional periodic spring-mass chains
with time- and space-modulated properties from Sections 1 and 3.0--3.2 of Nassar, Norris, and
Huang (`arXiv:2211.06294`), proved under standard Lean axioms:

1. **Chain matrices and nodal ODEs (`eq:fundamental`, `eq:sys`)**:
   the periodic compatibility matrix `compatMatrix`, diagonal mass matrix `massMatrix`, symmetric
   positive-semidefinite stiffness matrix `stiffMatrix`, traceless Hamiltonian block generator
   `chainMatrix`, phase-space state vector `chainStateVec`, and equivalence between the nodal ODEs
   `IsChainSol` and the `2N × 2N` matrix system `chainStateVec' = chainMatrix *ᵥ chainStateVec`.
2. **Progressive sinusoidal modulation**:
   `progMod`, its time periodicity `2π / ν`, discrete space-time shift symmetry, and spatial
   unit-cell periodicity.
3. **Fundamental and monodromy matrices**:
   `chainFund` (via `TauCeti.dysonSeriesLeft`) and `chainMonodromy`, Floquet period-iteration
   propagation, Jacobi Wronskian constancy (`det = 1`), and membership in `Matrix.symplecticGroup`.
4. **Symplectic eigenvalue pairing and unit-circle stability**:
   reciprocal (`μ ↔ μ⁻¹`) and conjugate (`μ ↔ starRingEnd ℂ μ`) pairing of eigenvalues,
   self-reciprocity of the characteristic polynomial, and the unit-circle stability theorems
   showing that bounded powers or bounded chain trajectories force every monodromy eigenvalue onto
   the unit circle (`‖μ‖ = 1`), together with a concrete `N = 2` non-vacuity witness.

## Main declarations

* `Papers.arxiv_2211_06294.compatMatrix`, `Papers.arxiv_2211_06294.massMatrix`,
  `Papers.arxiv_2211_06294.stiffMatrix`, `Papers.arxiv_2211_06294.chainMatrix`,
  `Papers.arxiv_2211_06294.chainStateVec`, `Papers.arxiv_2211_06294.IsChainSol`,
  `Papers.arxiv_2211_06294.isChainSol_iff_hasDerivAt_chainStateVec`.
* `Papers.arxiv_2211_06294.progMod`, `Papers.arxiv_2211_06294.periodic_progMod`,
  `Papers.arxiv_2211_06294.progMod_shift`, `Papers.arxiv_2211_06294.progMod_add_unitCell`.
* `Papers.arxiv_2211_06294.chainFund`, `Papers.arxiv_2211_06294.chainMonodromy`,
  `Papers.arxiv_2211_06294.hasDerivAt_chainFund`, `Papers.arxiv_2211_06294.det_chainFund`,
  `Papers.arxiv_2211_06294.det_chainMonodromy`,
  `Papers.arxiv_2211_06294.chainFund_mem_symplecticGroup`,
  `Papers.arxiv_2211_06294.chainMonodromy_mem_symplecticGroup`.
* `Papers.arxiv_2211_06294.inv_mem_spectrum_map_ofReal_iff`,
  `Papers.arxiv_2211_06294.starRingEnd_mem_spectrum_map_ofReal_iff`,
  `Papers.arxiv_2211_06294.reflect_charpoly_map_ofReal`,
  `Papers.arxiv_2211_06294.norm_eq_one_of_mem_symplecticGroup_of_pow_bounded`,
  `Papers.arxiv_2211_06294.norm_eq_one_of_isChainSol_bounded`.
* `Papers.arxiv_2211_06294.witnessModMass`, `Papers.arxiv_2211_06294.witnessModStiff`,
  `Papers.arxiv_2211_06294.witnessMod_chainMonodromy_mem_symplecticGroup`,
  `Papers.arxiv_2211_06294.witnessMod_exists_isChainSol`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.06294`):

* Section 1 (, lines 87--115): `IsChainSol`, `compatMatrix`,
  `stiffMatrix`, `isChainSol_iff_hasDerivAt_chainStateVec`.
* Section 3 preamble (, lines 233--270): `massMatrix`, `stiffMatrix`,
  `compatMatrix`, `progMod`, `periodic_progMod`, `progMod_shift`, `progMod_add_unitCell`.
* Section 3.1 (, lines 274--310): `chainMatrix`, `chainFund`, `chainMonodromy`,
  `hasDerivAt_det_chainFund`, `det_chainFund`, `det_chainMonodromy`,
  `hasDerivAt_chainFund_symplectic`, `chainFund_mem_symplecticGroup`,
  `chainMonodromy_mem_symplecticGroup`.
* Section 3.2 (lines 311--315): symplectic spectral pairing, self-reciprocity, and unit-circle
  stability theorems (`inv_mem_spectrum_map_ofReal_iff`,
  `starRingEnd_mem_spectrum_map_ofReal_iff`, `reflect_charpoly_map_ofReal`,
  `norm_eq_one_of_mem_symplecticGroup_of_pow_bounded`, `norm_eq_one_of_isChainSol_bounded`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2211_06294

open Polynomial
open scoped Matrix Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### Spring-Mass Chain Matrices and Nodal ODEs -/

section ChainMatrices
variable {N : ℕ}

/-- Periodic compatibility (discrete forward-difference) matrix `A` of size `N × N` sending a
nodal displacement vector `u` to `(u (i + 1) - u i)_i`. -/
noncomputable def compatMatrix (N : ℕ) [NeZero N] : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (if j = i + 1 then 1 else 0) - (if j = i then 1 else 0)

theorem compatMatrix_def (N : ℕ) [NeZero N] :
    compatMatrix N =
      Matrix.of fun i j ↦ (if j = i + 1 then (1 : ℝ) else 0) - (if j = i then 1 else 0) := by rfl

@[simp, grind =] theorem compatMatrix_apply (N : ℕ) [NeZero N] (i j : Fin N) :
    compatMatrix N i j = (if j = i + 1 then (1 : ℝ) else 0) - (if j = i then 1 else 0) := by rfl

/-- Action of the periodic compatibility matrix on a displacement vector:
`(compatMatrix N *ᵥ u) i = u (i + 1) - u i`. -/
@[simp] theorem compatMatrix_mulVec_apply [NeZero N] (u : Fin N → ℝ) (i : Fin N) :
    (compatMatrix N *ᵥ u) i = u (i + 1) - u i := by
  simp only [Matrix.mulVec, dotProduct, compatMatrix_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Action of the transpose compatibility matrix on a vector:
`((compatMatrix N)ᵀ *ᵥ v) i = v (i - 1) - v i`. -/
theorem compatMatrix_transpose_mulVec_apply [NeZero N] (v : Fin N → ℝ) (i : Fin N) :
    ((compatMatrix N)ᵀ *ᵥ v) i = v (i - 1) - v i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, compatMatrix_apply, sub_mul,
    ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
  have hidx : ∀ j : Fin N, (i = j + 1) ↔ (j = i - 1) := fun _ ↦ by rw [eq_comm, eq_sub_iff_add_eq]
  simp [hidx]

/-- Diagonal mass matrix `M = diag(m)` of size `N × N`. -/
def massMatrix (m : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal m

theorem massMatrix_def (m : Fin N → ℝ) : massMatrix m = Matrix.diagonal m := by rfl

@[simp, grind =] theorem massMatrix_apply (m : Fin N → ℝ) (i j : Fin N) :
    massMatrix m i j = if i = j then m i else 0 := by simp [massMatrix_def, Matrix.diagonal_apply]

/-- The diagonal mass matrix is symmetric. -/
theorem isSymm_massMatrix (m : Fin N → ℝ) : (massMatrix m).IsSymm := by
  rw [massMatrix_def]; exact Matrix.diagonal_transpose m

/-- When all nodal masses are nonzero, `massMatrix m` is a unit. -/
theorem isUnit_massMatrix {m : Fin N → ℝ} (hm : ∀ i, m i ≠ 0) : IsUnit (massMatrix m) := by
  rw [massMatrix_def, Matrix.isUnit_diagonal]; exact Pi.isUnit_iff.2 fun i ↦ (hm i).isUnit

/-- When all nodal masses are nonzero, `(massMatrix m)⁻¹ = Matrix.diagonal (fun i ↦ (m i)⁻¹)`. -/
theorem massMatrix_inv_eq_diagonal {m : Fin N → ℝ} (hm : ∀ i, m i ≠ 0) :
    (massMatrix m)⁻¹ = Matrix.diagonal (fun i ↦ (m i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [massMatrix_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext fun i ↦ mul_inv_cancel₀ (hm i))

/-- Periodic stiffness matrix `K = Aᵀ C A` of size `N × N`, where `C = diag(k)` and
`A = compatMatrix N`. -/
noncomputable def stiffMatrix [NeZero N] (k : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (compatMatrix N)ᵀ * Matrix.diagonal k * compatMatrix N

theorem stiffMatrix_def [NeZero N] (k : Fin N → ℝ) :
    stiffMatrix k = (compatMatrix N)ᵀ * Matrix.diagonal k * compatMatrix N := by rfl

private lemma sum_ite_mul_ite {N : ℕ} (k : Fin N → ℝ) (a b : Fin N) :
    (∑ r : Fin N, (if r = a then (1 : ℝ) else 0) * (k r * if r = b then 1 else 0)) =
      if a = b then k b else 0 := by
  by_cases hab : a = b <;> simp [hab, eq_comm]

@[simp, grind =] theorem stiffMatrix_apply [NeZero N] (k : Fin N → ℝ) (i j : Fin N) :
    stiffMatrix k i j =
      (if i = j then k (i - 1) + k i else 0) - (if j = i + 1 then k i else 0) -
        (if i = j + 1 then k j else 0) := by
  rw [stiffMatrix_def, Matrix.mul_assoc, Matrix.mul_apply]
  have h1 : ∀ r : Fin N, ((compatMatrix N)ᵀ i r) * (Matrix.diagonal k * compatMatrix N) r j =
      ((if r = i - 1 then 1 else 0) - (if r = i then 1 else 0)) *
        (k r * ((if r = j - 1 then 1 else 0) - (if r = j then 1 else 0))) := fun r ↦ by
    have hi : i = r + 1 ↔ r = i - 1 := by rw [eq_comm, eq_sub_iff_add_eq]
    have hj : j = r + 1 ↔ r = j - 1 := by rw [eq_comm, eq_sub_iff_add_eq]
    simp only [Matrix.transpose_apply, compatMatrix_apply, Matrix.diagonal_mul, hi, hj,
      @eq_comm _ i r, @eq_comm _ j r]
  simp_rw [h1, mul_sub, sub_mul, Finset.sum_sub_distrib, sum_ite_mul_ite]
  have heq1 : (i - 1 = j - 1) ↔ (i = j) := sub_left_inj
  have heq2 : (i - 1 = j) ↔ (i = j + 1) := sub_eq_iff_eq_add
  have heq3 : (i = j - 1) ↔ (j = i + 1) := eq_sub_iff_add_eq.trans eq_comm
  simp only [heq1, heq2, heq3]
  by_cases hij : i = j
  · subst hij
    by_cases hN : N = 1
    · have him : i - 1 = i := by subst hN; exact Subsingleton.elim _ _
      simp [hN, him]
    · simp [hN]
  · by_cases h12 : j = i + 1
    · simp [ite_eq_right hij, ite_eq_left h12, show j - 1 = i by rw [h12, add_sub_cancel_right]]
    · simp [ite_eq_right hij, ite_eq_right h12]

/-- Action of the stiffness matrix on a displacement vector:
`(stiffMatrix k *ᵥ u) i = k (i - 1) * (u i - u (i - 1)) - k i * (u (i + 1) - u i)`. -/
theorem stiffMatrix_mulVec_apply [NeZero N] (k : Fin N → ℝ) (u : Fin N → ℝ) (i : Fin N) :
    (stiffMatrix k *ᵥ u) i =
      k (i - 1) * (u i - u (i - 1)) - k i * (u (i + 1) - u i) := by
  rw [stiffMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    compatMatrix_transpose_mulVec_apply]
  simp only [Matrix.mulVec_diagonal, compatMatrix_mulVec_apply, sub_add_cancel]

/-- Quadratic potential-energy form of the stiffness matrix:
`u ⬝ᵥ (stiffMatrix k *ᵥ u) = ∑ i, k i * (u (i + 1) - u i) ^ 2`. -/
theorem dotProduct_stiffMatrix_mulVec [NeZero N] (k : Fin N → ℝ) (u : Fin N → ℝ) :
    u ⬝ᵥ (stiffMatrix k *ᵥ u) = ∑ i : Fin N, k i * (u (i + 1) - u i) ^ 2 := by
  rw [stiffMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal, compatMatrix_mulVec_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The stiffness matrix `stiffMatrix k` is symmetric. -/
theorem isSymm_stiffMatrix [NeZero N] (k : Fin N → ℝ) : (stiffMatrix k).IsSymm := by
  rw [Matrix.IsSymm, stiffMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- When all spring stiffnesses are nonnegative, `stiffMatrix k` is positive semidefinite. -/
theorem posSemidef_stiffMatrix [NeZero N] {k : Fin N → ℝ} (hk : ∀ i, 0 ≤ k i) :
    (stiffMatrix k).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
             exact (isSymm_stiffMatrix k).eq, fun u ↦ ?_⟩
  simp only [star_trivial, dotProduct_stiffMatrix_mulVec]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hk i) (sq_nonneg _)

/-- The `2N × 2N` block Hamiltonian generator matrix
`A(t) = [[0, M⁻¹], [-K, 0]] = Matrix.hamiltonianBlock 0 (-(massMatrix m)⁻¹) (stiffMatrix k)`. -/
noncomputable def chainMatrix [NeZero N] (m k : Fin N → ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.hamiltonianBlock 0 (-(massMatrix m)⁻¹) (stiffMatrix k)

theorem chainMatrix_def [NeZero N] (m k : Fin N → ℝ) :
    chainMatrix m k = Matrix.hamiltonianBlock 0 (-(massMatrix m)⁻¹) (stiffMatrix k) := by rfl

@[simp, grind =] theorem chainMatrix_apply [NeZero N] (m k : Fin N → ℝ) (i j : Fin N ⊕ Fin N) :
    chainMatrix m k i j =
      Matrix.hamiltonianBlock 0 (-(massMatrix m)⁻¹) (stiffMatrix k) i j := by rfl

@[simp] theorem chainMatrix_toBlocks₁₁ [NeZero N] (m k : Fin N → ℝ) :
    (chainMatrix m k).toBlocks₁₁ = 0 := by rw [chainMatrix_def, Matrix.hamiltonianBlock_toBlocks₁₁]

@[simp] theorem chainMatrix_toBlocks₁₂ [NeZero N] (m k : Fin N → ℝ) :
    (chainMatrix m k).toBlocks₁₂ = (massMatrix m)⁻¹ := by
  rw [chainMatrix_def, Matrix.hamiltonianBlock_toBlocks₁₂, neg_neg]

/-- When all masses are nonzero, `(chainMatrix m k).toBlocks₁₂ = diag(m⁻¹)`. -/
theorem chainMatrix_toBlocks₁₂_eq_diagonal [NeZero N] {m : Fin N → ℝ} (hm : ∀ i, m i ≠ 0)
    (k : Fin N → ℝ) :
    (chainMatrix m k).toBlocks₁₂ = Matrix.diagonal (fun i ↦ (m i)⁻¹) := by
  rw [chainMatrix_toBlocks₁₂, massMatrix_inv_eq_diagonal hm]

@[simp] theorem chainMatrix_toBlocks₂₁ [NeZero N] (m k : Fin N → ℝ) :
    (chainMatrix m k).toBlocks₂₁ = -stiffMatrix k := by
  rw [chainMatrix_def, Matrix.hamiltonianBlock_toBlocks₂₁]

@[simp] theorem chainMatrix_toBlocks₂₂ [NeZero N] (m k : Fin N → ℝ) :
    (chainMatrix m k).toBlocks₂₂ = 0 := by
  rw [chainMatrix_def, Matrix.hamiltonianBlock_toBlocks₂₂, Matrix.transpose_zero, neg_zero]

/-- Block-matrix form `chainMatrix m k = Matrix.fromBlocks 0 (massMatrix m)⁻¹ (-stiffMatrix k) 0`.
-/
theorem chainMatrix_eq_fromBlocks [NeZero N] (m k : Fin N → ℝ) :
    chainMatrix m k = Matrix.fromBlocks 0 (massMatrix m)⁻¹ (-stiffMatrix k) 0 := by
  rw [← (chainMatrix m k).fromBlocks_toBlocks, chainMatrix_toBlocks₁₁, chainMatrix_toBlocks₁₂,
    chainMatrix_toBlocks₂₁, chainMatrix_toBlocks₂₂]

/-- Every chain generator matrix `chainMatrix m k` is traceless. -/
@[simp] theorem trace_chainMatrix [NeZero N] (m k : Fin N → ℝ) : (chainMatrix m k).trace = 0 := by
  rw [chainMatrix_def, Matrix.trace_hamiltonianBlock]

/-- Every chain generator matrix `chainMatrix m k` belongs to the symplectic Lie algebra
`sp(2N, ℝ)`. -/
theorem isHamiltonianGenerator_chainMatrix [NeZero N] (m k : Fin N → ℝ) :
    Matrix.IsHamiltonianGenerator (chainMatrix m k) := by
  rw [chainMatrix_def, Matrix.isHamiltonianGenerator_hamiltonianBlock_iff]
  refine ⟨?_, isSymm_stiffMatrix k⟩
  rw [Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_nonsing_inv, (isSymm_massMatrix m).eq]

/-- Combined phase-space state vector `φ(t) = [u(t); p(t)]` in `Fin N ⊕ Fin N → ℝ`. -/
def chainStateVec (u p : ℝ → Fin N → ℝ) (t : ℝ) : Fin N ⊕ Fin N → ℝ := Sum.elim (u t) (p t)

theorem chainStateVec_def (u p : ℝ → Fin N → ℝ) :
    chainStateVec u p = fun t ↦ Sum.elim (u t) (p t) := by rfl

@[simp, grind =] theorem chainStateVec_apply (u p : ℝ → Fin N → ℝ) (t : ℝ) :
    chainStateVec u p t = Sum.elim (u t) (p t) := by rfl

/-- Nodal ODE system (`eq:fundamental`):
`u̇ₙ(t) = pₙ(t) / mₙ(t)` and `ṗₙ(t) = kₙ(t)(u_{n+1}(t) - uₙ(t)) - k_{n-1}(t)(uₙ(t) - u_{n-1}(t))`.
-/
def IsChainSol [NeZero N] (m k u p : ℝ → Fin N → ℝ) : Prop :=
  ∀ t i,
    HasDerivAt (fun s ↦ u s i) (p t i / m t i) t ∧
    HasDerivAt (fun s ↦ p s i)
      (k t i * (u t (i + 1) - u t i) - k t (i - 1) * (u t i - u t (i - 1))) t

theorem isChainSol_def [NeZero N] (m k u p : ℝ → Fin N → ℝ) :
    IsChainSol m k u p =
      ∀ t i,
        HasDerivAt (fun s ↦ u s i) (p t i / m t i) t ∧
        HasDerivAt (fun s ↦ p s i)
          (k t i * (u t (i + 1) - u t i) - k t (i - 1) * (u t i - u t (i - 1))) t := by rfl

@[simp, grind =] theorem isChainSol_iff [NeZero N] (m k u p : ℝ → Fin N → ℝ) :
    IsChainSol m k u p ↔
      ∀ t i,
        HasDerivAt (fun s ↦ u s i) (p t i / m t i) t ∧
        HasDerivAt (fun s ↦ p s i)
          (k t i * (u t (i + 1) - u t i) - k t (i - 1) * (u t i - u t (i - 1))) t := by rfl

/-- **Matrix-system equivalence (`eq:fundamental` ↔ `eq:sys`)**: when `m t i ≠ 0` everywhere, a
pair `(u, p)` solves the nodal spring-mass ODEs if and only if the combined state vector
`φ = chainStateVec u p` solves `φ̇(t) = chainMatrix (m t) (k t) *ᵥ φ(t)`. -/
theorem isChainSol_iff_hasDerivAt_chainStateVec [NeZero N] {m k : ℝ → Fin N → ℝ}
    (hm : ∀ t i, m t i ≠ 0) (u p : ℝ → Fin N → ℝ) :
    IsChainSol m k u p ↔
      ∀ t, HasDerivAt (chainStateVec u p) (chainMatrix (m t) (k t) *ᵥ chainStateVec u p t) t := by
  have hmulVec : ∀ t : ℝ,
      chainMatrix (m t) (k t) *ᵥ chainStateVec u p t =
        Sum.elim (fun i ↦ p t i / m t i)
          (fun i ↦ k t i * (u t (i + 1) - u t i) - k t (i - 1) * (u t i - u t (i - 1))) := by
    intro t
    have hblocks : chainMatrix (m t) (k t) =
        Matrix.fromBlocks 0 (Matrix.diagonal fun i ↦ (m t i)⁻¹) (-stiffMatrix (k t)) 0 := by
      rw [chainMatrix_eq_fromBlocks, massMatrix_inv_eq_diagonal (hm t)]
    have helim1 : Sum.elim (u t) (p t) ∘ Sum.inl = u t := rfl
    have helim2 : Sum.elim (u t) (p t) ∘ Sum.inr = p t := rfl
    rw [chainStateVec_apply, hblocks, Matrix.fromBlocks_mulVec, helim1, helim2,
      Matrix.zero_mulVec, Matrix.zero_mulVec, zero_add, add_zero]
    congr 1
    · ext i; simp only [Matrix.mulVec_diagonal, div_eq_inv_mul]
    · ext i; rw [Matrix.neg_mulVec, Pi.neg_apply, stiffMatrix_mulVec_apply]; ring
  simp_rw [isChainSol_iff, hmulVec, hasDerivAt_pi, Sum.forall, chainStateVec_apply,
    Sum.elim_inl, Sum.elim_inr, forall_and]

end ChainMatrices

/-! ### Progressive Sinusoidal Modulation -/

section ProgressiveModulation

/-- Progressive sinusoidal modulation `a(t, n) = a₀ + δa * cos ((2π / Z) * n - ν * t)` on a
chain of `N = Z * c` nodes. -/
noncomputable def progMod {c : ℕ} (a₀ δa : ℝ) (Z : ℕ) (ν : ℝ) (t : ℝ) (n : Fin (Z * c)) : ℝ :=
  a₀ + δa * Real.cos (2 * Real.pi / Z * (n : ℕ) - ν * t)

theorem progMod_def {c : ℕ} (a₀ δa : ℝ) (Z : ℕ) (ν : ℝ) :
    progMod (c := c) a₀ δa Z ν =
      fun (t : ℝ) (n : Fin (Z * c)) ↦ a₀ + δa * Real.cos (2 * Real.pi / Z * (n : ℕ) - ν * t) := by
  rfl

@[simp, grind =] theorem progMod_apply {c : ℕ} (a₀ δa : ℝ) (Z : ℕ) (ν : ℝ) (t : ℝ)
    (n : Fin (Z * c)) :
    progMod a₀ δa Z ν t n = a₀ + δa * Real.cos (2 * Real.pi / Z * (n : ℕ) - ν * t) := by rfl

/-- Continuity in time of the progressive sinusoidal modulation `progMod`. -/
theorem continuous_progMod {c : ℕ} (a₀ δa : ℝ) (Z : ℕ) (ν : ℝ) :
    Continuous (progMod (c := c) a₀ δa Z ν) :=
  continuous_pi fun _ ↦ continuous_const.add <|
    continuous_const.mul <|
      Real.continuous_cos.comp (continuous_const.sub (continuous_const.mul continuous_id))

/-- **Time periodicity of `progMod`**: when `ν ≠ 0`, `progMod a₀ δa Z ν` has time period `2π / ν`.
-/
theorem periodic_progMod {c : ℕ} (a₀ δa : ℝ) (Z : ℕ) {ν : ℝ} (hν : ν ≠ 0) :
    Function.Periodic (progMod (c := c) a₀ δa Z ν) (2 * Real.pi / ν) := fun t ↦ by
  ext n; simp only [progMod_apply]
  have harg : 2 * Real.pi / (Z : ℝ) * (n : ℕ) - ν * (t + 2 * Real.pi / ν) =
      (2 * Real.pi / (Z : ℝ) * (n : ℕ) - ν * t) - 2 * Real.pi := by field_simp [hν]; ring
  rw [harg, Real.cos_sub_two_pi]

/-- **Discrete space-time shift symmetry of `progMod`**: advancing time by `2π / (ν * Z)` shifts
the spatial index by `-1` modulo `Z * c`. -/
theorem progMod_shift {c : ℕ} (a₀ δa : ℝ) (Z : ℕ) [NeZero Z] [NeZero c] {ν : ℝ} (hν : ν ≠ 0)
    (t : ℝ) (n : Fin (Z * c)) :
    progMod a₀ δa Z ν (t + 2 * Real.pi / (ν * Z)) n = progMod a₀ δa Z ν t (n - 1) := by
  simp only [progMod_apply]
  have hZ : (Z : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne Z)
  have hZc_pos : 0 < Z * c := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne Z))
    (Nat.pos_of_ne_zero (NeZero.ne c))
  by_cases hn : (n : ℕ) = 0
  · have hsub : ((n - 1 : Fin (Z * c)) : ℕ) = Z * c - 1 := by
      rw [Fin.val_sub, hn, add_zero]
      by_cases h1 : Z * c = 1
      · simp [h1]
      · have hgt : 1 < Z * c := lt_of_le_of_ne hZc_pos (Ne.symm h1)
        rw [show ((1 : Fin (Z * c)) : ℕ) = 1 by rw [Fin.val_one', Nat.mod_eq_of_lt hgt],
          Nat.mod_eq_of_lt (by omega)]
    have harg : 2 * Real.pi / (Z : ℝ) * (((n - 1 : Fin (Z * c)) : ℕ) : ℝ) - ν * t =
        (2 * Real.pi / (Z : ℝ) * ((n : ℕ) : ℝ) - ν * (t + 2 * Real.pi / (ν * (Z : ℝ)))) +
          (c : ℕ) * (2 * Real.pi) := by
      rw [hn, Nat.cast_zero, hsub, Nat.cast_sub hZc_pos, Nat.cast_mul, Nat.cast_one]
      field_simp [hZ, hν]; ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
  · have h_pos : 0 < (n : ℕ) := Nat.pos_of_ne_zero hn
    have hv1 : ((1 : Fin (Z * c)) : ℕ) = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (lt_of_le_of_lt h_pos n.isLt)]
    have hle : ((1 : Fin (Z * c)) : ℕ) ≤ (n : ℕ) := hv1 ▸ h_pos
    have hsub : ((n - 1 : Fin (Z * c)) : ℕ) = (n : ℕ) - 1 := by
      rw [Fin.coe_sub_iff_le.2 hle, hv1]
    have harg : 2 * Real.pi / (Z : ℝ) * ((n : ℕ) : ℝ) -
          ν * (t + 2 * Real.pi / (ν * (Z : ℝ))) =
        2 * Real.pi / (Z : ℝ) * (((n - 1 : Fin (Z * c)) : ℕ) : ℝ) - ν * t := by
      rw [hsub, Nat.cast_sub h_pos, Nat.cast_one]; field_simp [hZ, hν]; ring
    rw [harg]

/-- Canonical unit-cell index shift `Z mod (Z * c)` in `Fin (Z * c)`. -/
def unitCellOffset (Z c : ℕ) [NeZero Z] [NeZero c] : Fin (Z * c) :=
  ⟨Z % (Z * c), Nat.mod_lt Z
    (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne Z)) (Nat.pos_of_ne_zero (NeZero.ne c)))⟩

theorem unitCellOffset_def (Z c : ℕ) [NeZero Z] [NeZero c] :
    unitCellOffset Z c =
      ⟨Z % (Z * c), Nat.mod_lt Z
        (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne Z)) (Nat.pos_of_ne_zero (NeZero.ne c)))⟩ := by
  rfl

@[simp, grind =] theorem val_unitCellOffset (Z c : ℕ) [NeZero Z] [NeZero c] :
    (unitCellOffset Z c : ℕ) = Z % (Z * c) := by rfl

/-- **Spatial unit-cell periodicity of `progMod`**: shifting the node index by `unitCellOffset Z c`
leaves `progMod a₀ δa Z ν t` invariant. -/
theorem progMod_add_unitCell {c : ℕ} (a₀ δa : ℝ) (Z : ℕ) [NeZero Z] [NeZero c] (ν t : ℝ)
    (n : Fin (Z * c)) :
    progMod a₀ δa Z ν t (n + unitCellOffset Z c) = progMod a₀ δa Z ν t n := by
  simp only [progMod_apply]
  have hZ : (Z : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne Z)
  let q : ℕ := ((n : ℕ) + Z) / (Z * c)
  have hmod : (((n + unitCellOffset Z c : Fin (Z * c)) : ℕ) : ℝ) =
      (n : ℕ) + Z - (q : ℝ) * (Z * c : ℕ) := by
    have hval : ((n + unitCellOffset Z c : Fin (Z * c)) : ℕ) = ((n : ℕ) + Z) % (Z * c) := by
      rw [Fin.val_add, val_unitCellOffset, Nat.add_mod_mod]
    have hle : (Z * c) * q ≤ (n : ℕ) + Z := Nat.mul_div_le ((n : ℕ) + Z) (Z * c)
    have hsub : ((n : ℕ) + Z) % (Z * c) = (n : ℕ) + Z - (Z * c) * q :=
      Nat.mod_def ((n : ℕ) + Z) (Z * c)
    rw [hval, hsub, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul]; ring
  let k : ℤ := 1 - (q * c : ℕ)
  have harg :
      2 * Real.pi / (Z : ℝ) * (((n + unitCellOffset Z c : Fin (Z * c)) : ℕ) : ℝ) - ν * t =
        (2 * Real.pi / (Z : ℝ) * (n : ℕ) - ν * t) + (k : ℝ) * (2 * Real.pi) := by
    rw [hmod]; dsimp only [k]; push_cast; field_simp [hZ]; ring
  rw [harg, Real.cos_add_int_mul_two_pi]

/-- When `|δa| < a₀`, `progMod a₀ δa Z ν t n` is strictly positive everywhere. -/
theorem progMod_pos {c : ℕ} {a₀ δa : ℝ} (hδ : |δa| < a₀) (Z : ℕ) (ν t : ℝ)
    (n : Fin (Z * c)) : 0 < progMod a₀ δa Z ν t n := by
  rw [progMod_apply]
  have hbound : |δa * Real.cos (2 * Real.pi / Z * (n : ℕ) - ν * t)| ≤ |δa| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg δa) (Real.abs_cos_le_one _)
  linarith [(abs_le.1 hbound).1]

end ProgressiveModulation

/-! ### Fundamental Matrix, Monodromy Matrix, Wronskian, and Symplecticity -/

section ChainPropagator
variable {N : ℕ} [NeZero N]

/-- Fundamental transition matrix `Φ(t)` of the modulated spring-mass chain solving
`Φ̇(t) = chainMatrix (m t) (k t) * Φ(t)` with `Φ(0) = I`, defined via `TauCeti.dysonSeriesLeft`. -/
noncomputable def chainFund (m k : ℝ → Fin N → ℝ) (t : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  TauCeti.dysonSeriesLeft (fun s ↦ chainMatrix (m s) (k s)) t

theorem chainFund_def (m k : ℝ → Fin N → ℝ) (t : ℝ) :
    chainFund m k t = TauCeti.dysonSeriesLeft (fun s ↦ chainMatrix (m s) (k s)) t := by rfl

@[simp, grind =] theorem chainFund_apply (m k : ℝ → Fin N → ℝ) (t : ℝ) (i j : Fin N ⊕ Fin N) :
    chainFund m k t i j =
      TauCeti.dysonSeriesLeft (fun s ↦ chainMatrix (m s) (k s)) t i j := by rfl

/-- At `t = 0`, the fundamental matrix `chainFund m k 0` equals the identity matrix `1`. -/
@[simp] theorem chainFund_zero (m k : ℝ → Fin N → ℝ) : chainFund m k 0 = 1 := by
  rw [chainFund_def, TauCeti.dysonSeriesLeft_zero]

/-- Monodromy matrix `M = Φ(T)` of the modulated spring-mass chain over period `T`. -/
noncomputable def chainMonodromy (m k : ℝ → Fin N → ℝ) (T : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := chainFund m k T

theorem chainMonodromy_def (m k : ℝ → Fin N → ℝ) (T : ℝ) :
    chainMonodromy m k T = chainFund m k T := by rfl

@[simp, grind =] theorem chainMonodromy_apply (m k : ℝ → Fin N → ℝ) (T : ℝ)
    (i j : Fin N ⊕ Fin N) :
    chainMonodromy m k T i j = chainFund m k T i j := by rfl

/-- When `m` and `k` are continuous and `m` is nowhere vanishing, `t ↦ chainMatrix (m t) (k t)`
is continuous. -/
theorem continuous_chainMatrix {m k : ℝ → Fin N → ℝ} (hm : Continuous m) (hk : Continuous k)
    (hm0 : ∀ t i, m t i ≠ 0) :
    Continuous (fun t ↦ chainMatrix (m t) (k t)) := by
  refine continuous_matrix fun i j ↦ ?_
  have hmi : ∀ idx : Fin N, Continuous (fun t ↦ m t idx) := fun idx ↦ (continuous_apply idx).comp hm
  have hki : ∀ idx : Fin N, Continuous (fun t ↦ k t idx) := fun idx ↦ (continuous_apply idx).comp hk
  rcases i with i | i <;> rcases j with j | j
  · simp only [chainMatrix_apply, Matrix.hamiltonianBlock_def, Matrix.fromBlocks_apply₁₁,
      Matrix.zero_apply]; exact continuous_const
  · have h_eq : (fun t ↦ chainMatrix (m t) (k t) (Sum.inl i) (Sum.inr j)) =
        fun t ↦ if i = j then (m t i)⁻¹ else 0 := funext fun t ↦ by
      simpa [Matrix.toBlocks₁₂, Matrix.diagonal_apply] using
        congrFun (congrFun (chainMatrix_toBlocks₁₂_eq_diagonal (hm0 t) (k t)) i) j
    rw [h_eq]; split_ifs with hij
    · exact (hmi i).inv₀ fun t ↦ hm0 t i
    · exact continuous_const
  · have h_eq : (fun t ↦ chainMatrix (m t) (k t) (Sum.inr i) (Sum.inl j)) =
        fun t ↦ -(stiffMatrix (k t) i j) := funext fun t ↦ by
      simpa [Matrix.toBlocks₂₁] using
        congrFun (congrFun (chainMatrix_toBlocks₂₁ (m t) (k t)) i) j
    rw [h_eq]; simp only [stiffMatrix_apply]
    refine Continuous.neg (Continuous.sub (Continuous.sub ?_ ?_) ?_) <;> split_ifs
    · exact (hki (i - 1)).add (hki i)
    · exact continuous_const
    · exact hki i
    · exact continuous_const
    · exact hki j
    · exact continuous_const
  · simp only [chainMatrix_apply, Matrix.hamiltonianBlock_def, Matrix.fromBlocks_apply₂₂,
      Matrix.neg_apply, Matrix.transpose_apply, Matrix.zero_apply, neg_zero]
    exact continuous_const

/-- Periodicity of `m` and `k` transfers directly to `t ↦ chainMatrix (m t) (k t)`. -/
theorem periodic_chainMatrix {m k : ℝ → Fin N → ℝ} {T : ℝ} (hmper : Function.Periodic m T)
    (hkper : Function.Periodic k T) :
    Function.Periodic (fun t ↦ chainMatrix (m t) (k t)) T := fun t ↦ by
  dsimp only; rw [hmper t, hkper t]

/-- The fundamental matrix satisfies `HasDerivAt (chainFund m k) (chainMatrix (m t) (k t) *
chainFund m k t) t` at every `t : ℝ`. -/
theorem hasDerivAt_chainFund {m k : ℝ → Fin N → ℝ} (hm : Continuous m) (hk : Continuous k)
    (hm0 : ∀ t i, m t i ≠ 0) (t : ℝ) :
    HasDerivAt (chainFund m k) (chainMatrix (m t) (k t) * chainFund m k t) t := by
  rw [chainFund_def]
  exact TauCeti.hasDerivAt_dysonSeriesLeft (continuous_chainMatrix hm hk hm0) t

/-- Continuity of the fundamental matrix trajectory `chainFund m k`. -/
theorem continuous_chainFund {m k : ℝ → Fin N → ℝ} (hm : Continuous m) (hk : Continuous k)
    (hm0 : ∀ t i, m t i ≠ 0) :
    Continuous (chainFund m k) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_chainFund hm hk hm0 t).continuousAt

/-- Every chain ODE solution `(u, p)` is propagated from its initial state by `chainFund m k`. -/
theorem chainStateVec_eq_chainFund_mulVec {m k : ℝ → Fin N → ℝ} (hm : Continuous m)
    (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) {u p : ℝ → Fin N → ℝ}
    (hsol : IsChainSol m k u p) (t : ℝ) :
    chainStateVec u p t = chainFund m k t *ᵥ chainStateVec u p 0 := by
  rw [chainFund_def]
  exact TauCeti.eq_dysonSeriesLeft_mulVec (continuous_chainMatrix hm hk hm0)
    ((isChainSol_iff_hasDerivAt_chainStateVec hm0 u p).1 hsol) t

/-- Applying `chainFund m k t` to any initial phase vector `v₀` produces a global solution of the
nodal chain ODEs `IsChainSol m k`. -/
theorem isChainSol_chainFund_mulVec {m k : ℝ → Fin N → ℝ} (hm : Continuous m) (hk : Continuous k)
    (hm0 : ∀ t i, m t i ≠ 0) (v₀ : Fin N ⊕ Fin N → ℝ) :
    IsChainSol m k (fun t i ↦ (chainFund m k t *ᵥ v₀) (Sum.inl i))
      (fun t i ↦ (chainFund m k t *ᵥ v₀) (Sum.inr i)) := by
  rw [isChainSol_iff_hasDerivAt_chainStateVec hm0]
  have hvec : chainStateVec (fun t i ↦ (chainFund m k t *ᵥ v₀) (Sum.inl i))
      (fun t i ↦ (chainFund m k t *ᵥ v₀) (Sum.inr i)) = fun t ↦ chainFund m k t *ᵥ v₀ := by
    ext t x; rcases x with i | i <;> simp
  rw [hvec]; intro t; simp only [chainFund_def]
  exact TauCeti.hasDerivAt_dysonSeriesLeft_mulVec (continuous_chainMatrix hm hk hm0) v₀ t

/-- For `T`-periodic `m, k`, the fundamental matrix factors as
`chainFund m k (t + T) = chainFund m k t * chainMonodromy m k T`. -/
theorem chainFund_add_of_periodic {m k : ℝ → Fin N → ℝ} (hm : Continuous m) (hk : Continuous k)
    (hm0 : ∀ t i, m t i ≠ 0) {T : ℝ} (hmper : Function.Periodic m T)
    (hkper : Function.Periodic k T) (t : ℝ) :
    chainFund m k (t + T) = chainFund m k t * chainMonodromy m k T := by
  rw [chainFund_def, chainFund_def, chainMonodromy_def, chainFund_def]
  exact TauCeti.dysonSeriesLeft_add_of_periodic (continuous_chainMatrix hm hk hm0)
    (periodic_chainMatrix hmper hkper) t

/-- For `T`-periodic `m, k` and `n : ℕ`, `chainFund m k (n * T) = chainMonodromy m k T ^ n`. -/
theorem chainFund_natCast_mul_of_periodic {m k : ℝ → Fin N → ℝ} (hm : Continuous m)
    (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) {T : ℝ} (hmper : Function.Periodic m T)
    (hkper : Function.Periodic k T) (n : ℕ) :
    chainFund m k (n * T) = chainMonodromy m k T ^ n := by
  rw [chainFund_def, chainMonodromy_def, chainFund_def]
  exact TauCeti.dysonSeriesLeft_natCast_mul_of_periodic (continuous_chainMatrix hm hk hm0)
    (periodic_chainMatrix hmper hkper) n

/-- Period-shift propagation of chain solutions:
`chainStateVec u p (t + T) = chainFund m k t *ᵥ (chainMonodromy m k T *ᵥ chainStateVec u p 0)`. -/
theorem chainStateVec_add_period_eq {m k : ℝ → Fin N → ℝ} (hm : Continuous m) (hk : Continuous k)
    (hm0 : ∀ t i, m t i ≠ 0) {T : ℝ} (hmper : Function.Periodic m T)
    (hkper : Function.Periodic k T) {u p : ℝ → Fin N → ℝ} (hsol : IsChainSol m k u p) (t : ℝ) :
    chainStateVec u p (t + T) =
      chainFund m k t *ᵥ (chainMonodromy m k T *ᵥ chainStateVec u p 0) := by
  rw [chainStateVec_eq_chainFund_mulVec hm hk hm0 hsol (t + T),
    chainFund_add_of_periodic hm hk hm0 hmper hkper t, Matrix.mulVec_mulVec]

/-- Iterated-period propagation of chain solutions:
`chainStateVec u p (n * T) = (chainMonodromy m k T ^ n) *ᵥ chainStateVec u p 0`. -/
theorem chainStateVec_natCast_mul_period_eq {m k : ℝ → Fin N → ℝ} (hm : Continuous m)
    (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) {T : ℝ} (hmper : Function.Periodic m T)
    (hkper : Function.Periodic k T) {u p : ℝ → Fin N → ℝ} (hsol : IsChainSol m k u p) (n : ℕ) :
    chainStateVec u p (n * T) = (chainMonodromy m k T ^ n) *ᵥ chainStateVec u p 0 := by
  rw [chainStateVec_eq_chainFund_mulVec hm hk hm0 hsol (n * T),
    chainFund_natCast_mul_of_periodic hm hk hm0 hmper hkper n]

/-- **Jacobi Wronskian constancy**: `W(t) = det (chainFund m k t)` has zero derivative everywhere.
-/
theorem hasDerivAt_det_chainFund {m k : ℝ → Fin N → ℝ} (hm : Continuous m) (hk : Continuous k)
    (hm0 : ∀ t i, m t i ≠ 0) (t : ℝ) :
    HasDerivAt (fun s ↦ (chainFund m k s).det) 0 t := by
  have h := Matrix.hasDerivAt_det_of_mul_left (A := fun s ↦ chainMatrix (m s) (k s))
    (X := chainFund m k) (hasDerivAt_chainFund hm hk hm0 t)
  rwa [trace_chainMatrix, zero_mul] at h

/-- **Unimodularity of the fundamental matrix**: `(chainFund m k t).det = 1` for all `t : ℝ`. -/
theorem det_chainFund {m k : ℝ → Fin N → ℝ} (hm : Continuous m) (hk : Continuous k)
    (hm0 : ∀ t i, m t i ≠ 0) (t : ℝ) :
    (chainFund m k t).det = 1 := by
  have hd := fun s ↦ hasDerivAt_det_chainFund hm hk hm0 s
  simpa only [chainFund_zero, Matrix.det_one] using
    is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- **Unimodularity of the monodromy matrix**: `(chainMonodromy m k T).det = 1`. -/
theorem det_chainMonodromy {m k : ℝ → Fin N → ℝ} (hm : Continuous m) (hk : Continuous k)
    (hm0 : ∀ t i, m t i ≠ 0) (T : ℝ) :
    (chainMonodromy m k T).det = 1 := by
  rw [chainMonodromy_def]; exact det_chainFund hm hk hm0 T

private theorem hasDerivAt_chainFund_transpose {m k : ℝ → Fin N → ℝ} (hm : Continuous m)
    (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) (t : ℝ) :
    HasDerivAt (fun s ↦ (chainFund m k s)ᵀ) ((chainMatrix (m t) (k t) * chainFund m k t)ᵀ) t := by
  let L : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ →L[ℝ]
      Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
    ({ toFun := Matrix.transpose
       map_add' := Matrix.transpose_add
       map_smul' := fun c A ↦ Matrix.transpose_smul c A } :
        Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ →ₗ[ℝ]
          Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ).toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_chainFund hm hk hm0 t)

/-- **Symplectic invariance ODE**: the time derivative of `Φ(t)ᵀ * J * Φ(t)` vanishes identically.
-/
theorem hasDerivAt_chainFund_symplectic {m k : ℝ → Fin N → ℝ} (hm : Continuous m)
    (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) (t : ℝ) :
    HasDerivAt (fun s ↦ (chainFund m k s)ᵀ * Matrix.J (Fin N) ℝ * chainFund m k s) 0 t := by
  have hΦ := hasDerivAt_chainFund hm hk hm0 t
  have hΦT := hasDerivAt_chainFund_transpose hm hk hm0 t
  refine ((hΦT.mul_const (Matrix.J (Fin N) ℝ)).mul hΦ).congr_deriv ?_
  have hgen := (Matrix.isHamiltonianGenerator_iff _).1
    (isHamiltonianGenerator_chainMatrix (m t) (k t))
  calc (chainMatrix (m t) (k t) * chainFund m k t)ᵀ * Matrix.J (Fin N) ℝ * chainFund m k t +
        (chainFund m k t)ᵀ * Matrix.J (Fin N) ℝ * (chainMatrix (m t) (k t) * chainFund m k t)
      = (chainFund m k t)ᵀ *
          ((chainMatrix (m t) (k t))ᵀ * Matrix.J (Fin N) ℝ +
            Matrix.J (Fin N) ℝ * chainMatrix (m t) (k t)) *
          chainFund m k t := by
            rw [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hgen, Matrix.mul_zero, Matrix.zero_mul]

/-- **Symplectic identity for the fundamental matrix**: `Φ(t)ᵀ * J * Φ(t) = J` for all `t : ℝ`. -/
theorem chainFund_transpose_mul_J_mul {m k : ℝ → Fin N → ℝ} (hm : Continuous m)
    (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) (t : ℝ) :
    (chainFund m k t)ᵀ * Matrix.J (Fin N) ℝ * chainFund m k t = Matrix.J (Fin N) ℝ := by
  have hd := fun s ↦ hasDerivAt_chainFund_symplectic hm hk hm0 s
  simpa only [chainFund_zero, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] using
    is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Every value `chainFund m k t` of the fundamental matrix lies in `symplecticGroup (Fin N) ℝ`. -/
theorem chainFund_mem_symplecticGroup {m k : ℝ → Fin N → ℝ} (hm : Continuous m)
    (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) (t : ℝ) :
    chainFund m k t ∈ Matrix.symplecticGroup (Fin N) ℝ :=
  SymplecticGroup.mem_iff'.2 (chainFund_transpose_mul_J_mul hm hk hm0 t)

/-- The monodromy matrix `chainMonodromy m k T` belongs to `symplecticGroup (Fin N) ℝ`. -/
theorem chainMonodromy_mem_symplecticGroup {m k : ℝ → Fin N → ℝ} (hm : Continuous m)
    (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) (T : ℝ) :
    chainMonodromy m k T ∈ Matrix.symplecticGroup (Fin N) ℝ := by
  rw [chainMonodromy_def]; exact chainFund_mem_symplecticGroup hm hk hm0 T

end ChainPropagator

/-! ### Symplectic Eigenvalue Pairing and Unit-Circle Stability Theorem -/

section SymplecticSpectrum
variable {N : ℕ}

private theorem map_ofReal_mem_symplecticGroup {M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin N) ℝ) :
    M.map Complex.ofReal ∈ Matrix.symplecticGroup (Fin N) ℂ :=
  SymplecticGroup.map_mem hM Complex.ofRealHom

private theorem det_map_ofReal_eq_one {M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin N) ℝ) :
    (M.map Complex.ofReal).det = 1 :=
  SymplecticGroup.det_eq_one (map_ofReal_mem_symplecticGroup hM)

/-- Zero is never in the complex spectrum of a real symplectic matrix. -/
theorem zero_notMem_spectrum_map_ofReal {M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin N) ℝ) :
    (0 : ℂ) ∉ spectrum ℂ (M.map Complex.ofReal) := by
  rw [spectrum.zero_notMem_iff, Matrix.isUnit_iff_isUnit_det, det_map_ofReal_eq_one hM]
  exact isUnit_one

/-- **Reciprocal eigenvalue pairing**: for a real symplectic matrix `M`, `μ ∈ spectrum ℂ M_ℂ` if
and only if `μ ≠ 0` and `μ⁻¹ ∈ spectrum ℂ M_ℂ`. -/
theorem inv_mem_spectrum_map_ofReal_iff {M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin N) ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (M.map Complex.ofReal) ↔
      μ ≠ 0 ∧ μ⁻¹ ∈ spectrum ℂ (M.map Complex.ofReal) := by
  have hM_c := map_ofReal_mem_symplecticGroup hM
  have hu : IsUnit (M.map Complex.ofReal) :=
    Matrix.isUnit_iff_isUnit_det _ |>.2 (by rw [det_map_ofReal_eq_one hM]; exact isUnit_one)
  have hchar : (M.map Complex.ofReal)⁻¹.charpoly = (M.map Complex.ofReal).charpoly :=
    SymplecticGroup.charpoly_inv hM_c
  have hspec_inv (z : ℂ) :
      z ∈ spectrum ℂ (M.map Complex.ofReal)⁻¹ ↔ z ∈ spectrum ℂ (M.map Complex.ofReal) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly, hchar]
  have hu_inv : ((hu.unit⁻¹ : (Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)ˣ) :
      Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) = (M.map Complex.ofReal)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse]; conv_rhs => rw [← hu.unit_spec]
    rw [Ring.inverse_unit]
  constructor
  · intro hμ
    refine ⟨fun h ↦ zero_notMem_spectrum_map_ofReal hM (h ▸ hμ), ?_⟩
    rw [← hspec_inv, ← hu_inv]
    exact (spectrum.inv₀_mem_inv_iff (R := ℂ) (r := μ) (a := hu.unit)).2
      (by simpa only [hu.unit_spec] using hμ)
  · rintro ⟨_, hμinv⟩
    rw [← hspec_inv, ← hu_inv] at hμinv
    simpa only [hu.unit_spec] using
      (spectrum.inv₀_mem_inv_iff (R := ℂ) (r := μ) (a := hu.unit)).1 hμinv

/-- **Conjugate eigenvalue pairing**: for a real matrix `M`, `μ ∈ spectrum ℂ M_ℂ` if and only if
`starRingEnd ℂ μ ∈ spectrum ℂ M_ℂ`. -/
theorem starRingEnd_mem_spectrum_map_ofReal_iff {M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    (μ : ℂ) :
    μ ∈ spectrum ℂ (M.map Complex.ofReal) ↔
      starRingEnd ℂ μ ∈ spectrum ℂ (M.map Complex.ofReal) := by
  have hchar : (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map M Complex.ofRealHom
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly, hchar,
    Polynomial.IsRoot.def, Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval_map]
  have hstar : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
    ext x; simp [Complex.conj_ofReal]
  have hconj : Polynomial.eval₂ Complex.ofRealHom (starRingEnd ℂ μ) M.charpoly =
      starRingEnd ℂ (Polynomial.eval₂ Complex.ofRealHom μ M.charpoly) := by
    rw [Polynomial.hom_eval₂, hstar]
  rw [hconj, map_eq_zero]

/-- **Self-reciprocal characteristic polynomial**: for a real symplectic matrix `M`,
`(M_ℂ.charpoly).reflect (2 * N) = M_ℂ.charpoly`. -/
theorem reflect_charpoly_map_ofReal {M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin N) ℝ) :
    (M.map Complex.ofReal).charpoly.reflect (2 * N) = (M.map Complex.ofReal).charpoly := by
  have hM_c := map_ofReal_mem_symplecticGroup hM
  have href := SymplecticGroup.reflect_charpolyRev hM_c
  rwa [Fintype.card_fin, SymplecticGroup.charpolyRev_eq_charpoly hM_c] at href

private theorem norm_le_one_of_pow_bounded {M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {C : ℝ} (hbdd : ∀ n : ℕ, ‖M ^ n‖ ≤ C) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (M.map Complex.ofReal)) :
    ‖μ‖ ≤ 1 := by
  have hdet0 : (μ • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) - M.map Complex.ofReal).det =
      0 := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
      Matrix.eval_charpoly] at hμ
    simpa [Matrix.charmatrix_apply, Matrix.smul_one_eq_diagonal] using hμ
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
  have heig : M.map Complex.ofReal *ᵥ v = μ • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq
    exact hv_eq.symm
  have hpow (n : ℕ) : (M.map Complex.ofReal ^ n) *ᵥ v = (μ ^ n) • v := by
    induction n with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
  have h_norm_pow (n : ℕ) : ‖μ‖ ^ n ≤ C := by
    have hmap : M.map Complex.ofReal ^ n = (M ^ n).map Complex.ofReal :=
      (Matrix.map_pow M Complex.ofRealHom n).symm
    have hnorm_map : ‖(M ^ n).map Complex.ofReal‖ = ‖M ^ n‖ := by
      simp only [Matrix.linfty_opNorm_def, Matrix.map_apply, Complex.nnNorm_real]
    refine le_of_mul_le_mul_right ?_ hv_pos
    calc ‖μ‖ ^ n * ‖v‖ = ‖(μ ^ n) • v‖ := by rw [norm_smul, norm_pow]
      _ = ‖(M.map Complex.ofReal ^ n) *ᵥ v‖ := by rw [hpow n]
      _ ≤ ‖M.map Complex.ofReal ^ n‖ * ‖v‖ := Matrix.linfty_opNorm_mulVec _ v
      _ = ‖M ^ n‖ * ‖v‖ := by rw [hmap, hnorm_map]
      _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right (hbdd n) hv_pos.le
  by_contra hgt; push Not at hgt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hgt
  exact (hn.trans_le (h_norm_pow n)).false

/-- **Unit-circle stability theorem (power-bounded form)**: if `M ∈ symplecticGroup (Fin N) ℝ`
has uniformly bounded powers `‖M ^ n‖ ≤ C`, then every eigenvalue `μ ∈ spectrum ℂ (M.map
Complex.ofReal)` lies on the unit circle `‖μ‖ = 1`. -/
theorem norm_eq_one_of_mem_symplecticGroup_of_pow_bounded
    {M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin N) ℝ) (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖M ^ n‖ ≤ C)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (M.map Complex.ofReal)) :
    ‖μ‖ = 1 := by
  obtain ⟨C, hC⟩ := hbdd
  have hle : ‖μ‖ ≤ 1 := norm_le_one_of_pow_bounded hC hμ
  obtain ⟨hμ0, hμinv⟩ := (inv_mem_spectrum_map_ofReal_iff hM μ).1 hμ
  have hinv_le : ‖μ‖⁻¹ ≤ 1 := by simpa only [norm_inv] using norm_le_one_of_pow_bounded hC hμinv
  have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.2 hμ0
  exact le_antisymm hle (by simpa only [inv_mul_cancel₀ hμ_pos.ne', one_mul] using
    mul_le_mul_of_nonneg_right hinv_le hμ_pos.le)

end SymplecticSpectrum

section MonodromySpectrum
variable {N : ℕ} [NeZero N]

/-- Reciprocal eigenvalue pairing for the chain monodromy matrix. -/
theorem mem_spectrum_chainMonodromy_iff_inv {m k : ℝ → Fin N → ℝ} (hm : Continuous m)
    (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) (T : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ ((chainMonodromy m k T).map Complex.ofReal) ↔
      μ ≠ 0 ∧ μ⁻¹ ∈ spectrum ℂ ((chainMonodromy m k T).map Complex.ofReal) :=
  inv_mem_spectrum_map_ofReal_iff (chainMonodromy_mem_symplecticGroup hm hk hm0 T) μ

/-- Complex-conjugate eigenvalue pairing for the chain monodromy matrix. -/
theorem mem_spectrum_chainMonodromy_iff_conj (m k : ℝ → Fin N → ℝ) (T : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ ((chainMonodromy m k T).map Complex.ofReal) ↔
      starRingEnd ℂ μ ∈ spectrum ℂ ((chainMonodromy m k T).map Complex.ofReal) :=
  starRingEnd_mem_spectrum_map_ofReal_iff μ

/-- Self-reciprocity of the characteristic polynomial of the complexified chain monodromy matrix.
-/
theorem reflect_charpoly_chainMonodromy {m k : ℝ → Fin N → ℝ} (hm : Continuous m)
    (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) (T : ℝ) :
    ((chainMonodromy m k T).map Complex.ofReal).charpoly.reflect (2 * N) =
      ((chainMonodromy m k T).map Complex.ofReal).charpoly :=
  reflect_charpoly_map_ofReal (chainMonodromy_mem_symplecticGroup hm hk hm0 T)

/-- **Unit-circle stability theorem (ODE-boundedness form)**: if every global solution `(u, p)` of
the `T`-periodic chain ODEs `IsChainSol m k u p` is bounded on `ℝ`, then every eigenvalue `μ` of
`chainMonodromy m k T` satisfies `‖μ‖ = 1`. -/
theorem norm_eq_one_of_isChainSol_bounded {m k : ℝ → Fin N → ℝ} (hm : Continuous m)
    (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) {T : ℝ} (hmper : Function.Periodic m T)
    (hkper : Function.Periodic k T)
    (hbdd : ∀ u p : ℝ → Fin N → ℝ, IsChainSol m k u p →
      ∃ B : ℝ, ∀ t : ℝ, ‖u t‖ ≤ B ∧ ‖p t‖ ≤ B)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((chainMonodromy m k T).map Complex.ofReal)) :
    ‖μ‖ = 1 := by
  have hcol : ∀ j : Fin N ⊕ Fin N, ∃ Bj : NNReal,
      ∀ n : ℕ, ∀ i : Fin N ⊕ Fin N, ‖(chainMonodromy m k T ^ n) i j‖₊ ≤ Bj := by
    intro j
    let e : Fin N ⊕ Fin N → ℝ := Pi.single j (1 : ℝ)
    let u : ℝ → Fin N → ℝ := fun t i ↦ (chainFund m k t *ᵥ e) (Sum.inl i)
    let p : ℝ → Fin N → ℝ := fun t i ↦ (chainFund m k t *ᵥ e) (Sum.inr i)
    obtain ⟨B, hB⟩ := hbdd u p (isChainSol_chainFund_mulVec hm hk hm0 e)
    refine ⟨Real.toNNReal B, fun n i ↦ ?_⟩
    have hpow : (chainMonodromy m k T ^ n) i j = (chainFund m k (n * T) *ᵥ e) i := by
      rw [chainFund_natCast_mul_of_periodic hm hk hm0 hmper hkper n]
      simp [e, Matrix.mulVec_single]
    change (‖(chainMonodromy m k T ^ n) i j‖₊ : ℝ) ≤ (Real.toNNReal B : ℝ)
    rw [hpow, coe_nnNorm]
    refine le_trans ?_ (Real.le_coe_toNNReal B)
    rcases i with idx | idx
    · exact (norm_le_pi_norm (u (n * T)) idx).trans (hB (n * T)).1
    · exact (norm_le_pi_norm (p (n * T)) idx).trans (hB (n * T)).2
  choose B hB_bound using hcol
  let C : NNReal := ∑ j : Fin N ⊕ Fin N, B j
  have hpow_bdd : ∀ n : ℕ, ‖chainMonodromy m k T ^ n‖ ≤ (C : ℝ) := fun n ↦ by
    rw [← coe_nnNorm, Matrix.linfty_opNNNorm_def]
    exact_mod_cast Finset.sup_le fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hB_bound j n i
  exact norm_eq_one_of_mem_symplecticGroup_of_pow_bounded
    (chainMonodromy_mem_symplecticGroup hm hk hm0 T) ⟨(C : ℝ), hpow_bdd⟩ hμ

end MonodromySpectrum

/-! ### Concrete Non-Vacuity Witness (`N = 2 = 2 * 1`) -/

section Witness

/-- Concrete `2`-node progressive sinusoidal mass modulation (`m₀ = 2, δm = 1, Z = 2, c = 1,
ν = 1`). -/
noncomputable def witnessModMass : ℝ → Fin (2 * 1) → ℝ := progMod 2 1 2 1

theorem witnessModMass_def : witnessModMass = progMod (c := 1) 2 1 2 1 := by rfl

@[simp, grind =] theorem witnessModMass_apply (t : ℝ) (n : Fin (2 * 1)) :
    witnessModMass t n = 2 + 1 * Real.cos (2 * Real.pi / 2 * (n : ℕ) - 1 * t) := by rfl

/-- Concrete `2`-node progressive sinusoidal stiffness modulation (`k₀ = 2, δk = 1, Z = 2, c = 1,
ν = 1`). -/
noncomputable def witnessModStiff : ℝ → Fin (2 * 1) → ℝ := progMod 2 1 2 1

theorem witnessModStiff_def : witnessModStiff = progMod (c := 1) 2 1 2 1 := by rfl

@[simp, grind =] theorem witnessModStiff_apply (t : ℝ) (n : Fin (2 * 1)) :
    witnessModStiff t n = 2 + 1 * Real.cos (2 * Real.pi / 2 * (n : ℕ) - 1 * t) := by rfl

/-- **Non-vacuity witness on `N = 2 = 2 * 1`**: the monodromy matrix of `(witnessModMass,
witnessModStiff)` over period `2π` belongs to `symplecticGroup (Fin 2) ℝ`. -/
theorem witnessMod_chainMonodromy_mem_symplecticGroup :
    chainMonodromy witnessModMass witnessModStiff (2 * Real.pi) ∈
      Matrix.symplecticGroup (Fin 2) ℝ := by
  rw [witnessModMass_def, witnessModStiff_def]
  exact chainMonodromy_mem_symplecticGroup (continuous_progMod (c := 1) 2 1 2 1)
    (continuous_progMod (c := 1) 2 1 2 1)
    (fun t n ↦ (progMod_pos (c := 1) (by norm_num) 2 1 t n).ne') (2 * Real.pi)

/-- Non-vacuity of `IsChainSol` on the concrete `N = 2` modulated periodic chain for any initial
state `(u₀, p₀)`. -/
theorem witnessMod_exists_isChainSol (u₀ p₀ : Fin (2 * 1) → ℝ) :
    ∃ u p : ℝ → Fin (2 * 1) → ℝ, u 0 = u₀ ∧ p 0 = p₀ ∧
      IsChainSol witnessModMass witnessModStiff u p := by
  refine ⟨fun t i ↦ (chainFund witnessModMass witnessModStiff t *ᵥ Sum.elim u₀ p₀) (Sum.inl i),
    fun t i ↦ (chainFund witnessModMass witnessModStiff t *ᵥ Sum.elim u₀ p₀) (Sum.inr i),
    funext fun i ↦ by simp [chainFund_zero], funext fun i ↦ by simp [chainFund_zero], ?_⟩
  rw [witnessModMass_def, witnessModStiff_def]
  exact isChainSol_chainFund_mulVec (continuous_progMod (c := 1) 2 1 2 1)
    (continuous_progMod (c := 1) 2 1 2 1)
    (fun t n ↦ (progMod_pos (c := 1) (by norm_num) 2 1 t n).ne') (Sum.elim u₀ p₀)

end Witness

end Papers.arxiv_2211_06294
