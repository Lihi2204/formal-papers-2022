/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin J. Gander, Hui Zhang, "Schwarz
   methods by domain truncation", arXiv:2207.09791v1, https://arxiv.org/abs/2207.09791, DOI:
   https://doi.org/10.1017/s0962492922000034. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RobinTransmission
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubstructuredSchwarz
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.RCLike.Sqrt

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Many-Subdomain Strip Schwarz Matrices, Toeplitz Limiting Spectra, and PML Reflection

Substructured `(N - 1) × (N - 1)` strip Schwarz matrices, Nataf–Nier `[NN97]` algebra-norm
estimates, bi-infinite Toeplitz invariant subspaces and eigenvalues, repaired reflection
coefficients, diffusive/wave PML DtN symbols, and layered velocity models from Section 3 of
M. J. Gander and H. Zhang (2022), *Schwarz methods by domain truncation* (`arXiv:2207.09791v1`),
formalized under standard Lean axioms. Section 4 cross-point Schwarz methods and Appendix A block
LU sweeps are formalized in `Papers.arxiv_2207_09791.CrossPointSchwarz`.

## Main declarations

* Substructured `(N - 1) × (N - 1)` strip matrices, nilpotency, Neumann inverses, recurrences,
  cross-sweep spectral equivalence, `N = 2` reduction, optimal nilpotency, and Nataf–Nier bounds:
  `stripSubdiagA`, `stripDiagB`, `stripSuperdiagC`, `stripDiagD`, `stripSubdiagA_pow_eq_zero`,
  `stripSuperdiagC_pow_eq_zero`, `isUnit_one_sub_stripSubdiagA`, `isUnit_one_sub_stripSuperdiagC`,
  `inv_one_sub_stripSubdiagA`, `inv_one_sub_stripSuperdiagC`, `stripDoubleSweep_error_step`,
  `stripParallel_error_step`, `charpoly_stripCrossSweep_sq`, `spectrum_stripCrossSweep_sq`,
  `stripSubdiagA_stripSuperdiagC_two`, `stripDoubleSweep_two_apply`,
  `stripDoubleSweep_eq_zero_of_zero`, `stripParallel_pow_eq_zero`,
  `stripParallel_pow_two_mul_eq_zero`, `stripDoubleSweep_block_eq`,
  `norm_stripParallel_pow_le_nat`, `norm_stripParallel_pow_le_zpow`,
  `norm_stripDoubleSweep_pow_le_nn97`, `norm_stripDoubleSweep_pow_le_nn97_div`.
* Bi-infinite Toeplitz operator and limiting spectrum: `biInfiniteParallelSchwarz`,
  `splitFourierMode1`, `splitFourierMode2`, `biInfiniteParallelSchwarz_splitFourierMode1`,
  `biInfiniteParallelSchwarz_splitFourierMode2`, `toeplitzSymbolMatrix`,
  `biInfiniteParallelSchwarz_span`, `charpoly_toeplitzSymbolMatrix_symm`, `toeplitzEigenvaluePlus`,
  `toeplitzEigenvalueMinus`, `spectrum_toeplitzSymbolMatrix_symm`.
* Reflection coefficient, PML symbols/reflections, layered velocity models, and witnesses:
  `reflectionCoeff_rescaled`, `pmlDiffusionFactor`, `pmlWaveFactor`,
  `pmlDiffusionDirichlet_derivWithin_zero`, `pmlDiffusionNeumann_derivWithin_zero`,
  `pmlDiffusionDirichlet_reflection`, `pmlDiffusionNeumann_reflection`,
  `pmlWaveDirichlet_derivWithin_zero`, `pmlWaveNeumann_derivWithin_zero`,
  `pmlWaveDirichlet_reflection`, `pmlWaveNeumann_reflection`, `vel1`, `vel2`, `vell`, `layeredEta`,
  `vell_one_eq_vel1`, `exists_stripSchwarz_nontrivial_witness`,
  `exists_toeplitz_distinct_eigenvalues_witness`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2207.09791v1`), Section 3:
* Sec. 3, lines 1888–2058 (`\eqref{eq:gp}`, `\eqref{eq:bp}`, `\eqref{eq:gs}`, `\eqref{eq:Tdosm}`,
  `\eqref{eq:Tposm}`, `\eqref{eq:Tcosm}`, Remarks 3.2–3.3), lines 966–969, footnote `\ref{fnoteN}`
  (line 3607): `stripSubdiagA`–`stripDiagD`, nilpotency, Neumann inverses, recurrences, spectral
  equivalence, `N = 2` reduction, optimal nilpotency.
* Sec. 3, Theorem `[NN97]` (lines 2075–2094): `stripDoubleSweep_block_eq`, `norm_strip*`.
* Sec. 3, lines 2116–2156: `biInfiniteParallelSchwarz`, `splitFourierMode1`–`2`,
  `toeplitzSymbolMatrix`, `charpoly_toeplitzSymbolMatrix_symm`,
  `spectrum_toeplitzSymbolMatrix_symm`.
* Sec. 3, lines 2168–2271 (`\eqref{eqpml}`, `\eqref{eqsd}`, `\eqref{eqhats}`, `\eqref{eqsw}`),
  line 2677, lines 3983–3997: `reflectionCoeff_rescaled`, `pmlDiffusion*`, `pmlWave*`,
  `vel1`–`vell`.

## Formalization Notes

* Statement discrepancy 4 (`paper.tex` `arXiv:2207.09791v1`, line 2169): prints `-` instead of `+`
  in the denominator of the middle reflection fraction; `reflectionCoeff_rescaled` proves the
  repaired `+`-denominator identity (counterexample in `ErrataWitnesses.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2207_09791

open scoped Matrix

/-! ### 1. Many-Subdomain Substructured Strip Matrices and Nataf–Nier Bounds -/

section StripMatrices

open Matrix

variable {N : ℕ} {R : Type*}

/-- Subdiagonal `(N - 1) × (N - 1)` transmission matrix: `(i, j) ↦ a j` if `i.val = j.val + 1`. -/
def stripSubdiagA [Zero R] (a : Fin (N - 1) → R) : Matrix (Fin (N - 1)) (Fin (N - 1)) R :=
  Matrix.of fun i j ↦ if i.val = j.val + 1 then a j else 0
theorem stripSubdiagA_def [Zero R] (a : Fin (N - 1) → R) :
    stripSubdiagA a = Matrix.of fun i j ↦ if i.val = j.val + 1 then a j else 0 := rfl
@[simp, grind =] theorem stripSubdiagA_apply [Zero R] (a : Fin (N - 1) → R) (i j : Fin (N - 1)) :
    stripSubdiagA a i j = if i.val = j.val + 1 then a j else 0 := rfl

/-- Diagonal `(N - 1) × (N - 1)` right-to-left reflection block `B = diag(b)`. -/
def stripDiagB [Zero R] (b : Fin (N - 1) → R) : Matrix (Fin (N - 1)) (Fin (N - 1)) R :=
  Matrix.diagonal b
theorem stripDiagB_def [Zero R] (b : Fin (N - 1) → R) : stripDiagB b = Matrix.diagonal b := rfl
@[simp, grind =] theorem stripDiagB_apply [Zero R] (b : Fin (N - 1) → R) (i j : Fin (N - 1)) :
    stripDiagB b i j = if i = j then b i else 0 := by rw [stripDiagB_def, Matrix.diagonal_apply]
@[simp, grind =] theorem stripDiagB_zero [Zero R] :
    stripDiagB (N := N) (0 : Fin (N - 1) → R) = 0 := by ext i j; simp

/-- Superdiagonal `(N - 1) × (N - 1)` transmission matrix: `(i, j) ↦ c i` if `j.val = i.val + 1`. -/
def stripSuperdiagC [Zero R] (c : Fin (N - 1) → R) : Matrix (Fin (N - 1)) (Fin (N - 1)) R :=
  Matrix.of fun i j ↦ if j.val = i.val + 1 then c i else 0
theorem stripSuperdiagC_def [Zero R] (c : Fin (N - 1) → R) :
    stripSuperdiagC c = Matrix.of fun i j ↦ if j.val = i.val + 1 then c i else 0 := rfl
@[simp, grind =] theorem stripSuperdiagC_apply [Zero R] (c : Fin (N - 1) → R) (i j : Fin (N - 1)) :
    stripSuperdiagC c i j = if j.val = i.val + 1 then c i else 0 := rfl

/-- Diagonal `(N - 1) × (N - 1)` left-to-right reflection block `D = diag(d)`. -/
def stripDiagD [Zero R] (d : Fin (N - 1) → R) : Matrix (Fin (N - 1)) (Fin (N - 1)) R :=
  Matrix.diagonal d
theorem stripDiagD_def [Zero R] (d : Fin (N - 1) → R) : stripDiagD d = Matrix.diagonal d := rfl
@[simp, grind =] theorem stripDiagD_apply [Zero R] (d : Fin (N - 1) → R) (i j : Fin (N - 1)) :
    stripDiagD d i j = if i = j then d i else 0 := by rw [stripDiagD_def, Matrix.diagonal_apply]
@[simp, grind =] theorem stripDiagD_zero [Zero R] :
    stripDiagD (N := N) (0 : Fin (N - 1) → R) = 0 := by ext i j; simp

private lemma stripSubdiagA_pow_apply_eq_zero [Semiring R] (a : Fin (N - 1) → R) :
    ∀ (k : ℕ) (i j : Fin (N - 1)), i.val ≠ j.val + k → (stripSubdiagA a ^ k) i j = 0
  | 0, i, j, h => by
      have hij : i ≠ j := fun heq ↦ h (by simp [heq])
      simp [pow_zero, Matrix.one_apply_ne hij]
  | k + 1, i, j, h => by
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hm : m.val = j.val + 1
      · rw [stripSubdiagA_pow_apply_eq_zero a k i m (by omega), zero_mul]
      · simp [hm]

/-- Nilpotency of the `(N - 1) × (N - 1)` subdiagonal strip matrix: `A ^ (N - 1) = 0`. -/
theorem stripSubdiagA_pow_eq_zero [Semiring R] (a : Fin (N - 1) → R) :
    stripSubdiagA a ^ (N - 1) = 0 := by
  ext i j; exact stripSubdiagA_pow_apply_eq_zero a (N - 1) i j (by omega)

private lemma stripSuperdiagC_pow_apply_eq_zero [Semiring R] (c : Fin (N - 1) → R) :
    ∀ (k : ℕ) (i j : Fin (N - 1)), j.val ≠ i.val + k → (stripSuperdiagC c ^ k) i j = 0
  | 0, i, j, h => by
      have hij : i ≠ j := fun heq ↦ h (by simp [heq])
      simp [pow_zero, Matrix.one_apply_ne hij]
  | k + 1, i, j, h => by
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hm : j.val = m.val + 1
      · rw [stripSuperdiagC_pow_apply_eq_zero c k i m (by omega), zero_mul]
      · simp [hm]

/-- Nilpotency of the `(N - 1) × (N - 1)` superdiagonal strip matrix: `C ^ (N - 1) = 0`. -/
theorem stripSuperdiagC_pow_eq_zero [Semiring R] (c : Fin (N - 1) → R) :
    stripSuperdiagC c ^ (N - 1) = 0 := by
  ext i j; exact stripSuperdiagC_pow_apply_eq_zero c (N - 1) i j (by omega)

/-- Over any ring, `1 - stripSubdiagA a` is a unit with finite Neumann inverse
`∑_{k < N - 1} A^k`. -/
theorem isUnit_one_sub_stripSubdiagA [Ring R] (a : Fin (N - 1) → R) :
    IsUnit (1 - stripSubdiagA a) ∧
      (1 - stripSubdiagA a) * (∑ k ∈ Finset.range (N - 1), stripSubdiagA a ^ k) = 1 ∧
      (∑ k ∈ Finset.range (N - 1), stripSubdiagA a ^ k) * (1 - stripSubdiagA a) = 1 :=
  ⟨isUnit_one_sub_of_nilpotent_pow (stripSubdiagA_pow_eq_zero a),
    one_sub_mul_geom_sum_eq_one_of_pow_eq_zero (stripSubdiagA_pow_eq_zero a),
    geom_sum_mul_one_sub_eq_one_of_pow_eq_zero (stripSubdiagA_pow_eq_zero a)⟩

/-- Over any ring, `1 - stripSuperdiagC c` is a unit with finite Neumann inverse
`∑_{k < N - 1} C^k`. -/
theorem isUnit_one_sub_stripSuperdiagC [Ring R] (c : Fin (N - 1) → R) :
    IsUnit (1 - stripSuperdiagC c) ∧
      (1 - stripSuperdiagC c) * (∑ k ∈ Finset.range (N - 1), stripSuperdiagC c ^ k) = 1 ∧
      (∑ k ∈ Finset.range (N - 1), stripSuperdiagC c ^ k) * (1 - stripSuperdiagC c) = 1 :=
  ⟨isUnit_one_sub_of_nilpotent_pow (stripSuperdiagC_pow_eq_zero c),
    one_sub_mul_geom_sum_eq_one_of_pow_eq_zero (stripSuperdiagC_pow_eq_zero c),
    geom_sum_mul_one_sub_eq_one_of_pow_eq_zero (stripSuperdiagC_pow_eq_zero c)⟩

/-- Explicit finite Neumann inverse `(1 - A)⁻¹ = ∑_{k < N - 1} A^k` over any commutative ring. -/
theorem inv_one_sub_stripSubdiagA [CommRing R] (a : Fin (N - 1) → R) :
    (1 - stripSubdiagA a)⁻¹ = ∑ k ∈ Finset.range (N - 1), stripSubdiagA a ^ k :=
  inv_one_sub_eq_geom_sum_of_pow_eq_zero (stripSubdiagA_pow_eq_zero a)

/-- Explicit finite Neumann inverse `(1 - C)⁻¹ = ∑_{k < N - 1} C^k` over any commutative ring. -/
theorem inv_one_sub_stripSuperdiagC [CommRing R] (c : Fin (N - 1) → R) :
    (1 - stripSuperdiagC c)⁻¹ = ∑ k ∈ Finset.range (N - 1), stripSuperdiagC c ^ k :=
  inv_one_sub_eq_geom_sum_of_pow_eq_zero (stripSuperdiagC_pow_eq_zero c)

/-- Exact double-sweep Schwarz error recurrence on the `(N - 1)`-interface strip system. -/
theorem stripDoubleSweep_error_step [CommRing R] (a b c d : Fin (N - 1) → R)
    {gₗ gᵣ τₗ τᵣ gᵣCurr : Fin (N - 1) → R}
    (hsol : substructuredSystem (stripSubdiagA a) (stripDiagB b) (stripSuperdiagC c)
      (stripDiagD d) *ᵥ Sum.elim gₗ gᵣ = Sum.elim τₗ τᵣ) :
    gᵣ - (1 - stripSuperdiagC c)⁻¹ *ᵥ
        (τᵣ + stripDiagD d *ᵥ ((1 - stripSubdiagA a)⁻¹ *ᵥ (τₗ + stripDiagB b *ᵥ gᵣCurr))) =
      doubleSweepSchwarzMatrix (stripSubdiagA a) (stripDiagB b) (stripSuperdiagC c)
        (stripDiagD d) *ᵥ (gᵣ - gᵣCurr) := by
  have hinvA : (1 - stripSubdiagA a)⁻¹ * (1 - stripSubdiagA a) = 1 := by
    rw [inv_one_sub_stripSubdiagA]; exact (isUnit_one_sub_stripSubdiagA a).2.2
  have hinvC : (1 - stripSuperdiagC c)⁻¹ * (1 - stripSuperdiagC c) = 1 := by
    rw [inv_one_sub_stripSuperdiagC]; exact (isUnit_one_sub_stripSuperdiagC c).2.2
  rw [doubleSweepSchwarzMatrix_def, ← doubleSweepSchwarzOp_def]
  exact doubleSweepSchwarzOp_error_step hinvA hinvC hsol

/-- Exact parallel Schwarz error recurrence on the `(N - 1)`-interface strip system. -/
theorem stripParallel_error_step [Ring R] (a b c d : Fin (N - 1) → R)
    {g τ gCurr : Fin (N - 1) ⊕ Fin (N - 1) → R}
    (hsol : substructuredSystem (stripSubdiagA a) (stripDiagB b) (stripSuperdiagC c)
      (stripDiagD d) *ᵥ g = τ) :
    g - (τ + parallelSchwarzMatrix (stripSubdiagA a) (stripDiagB b) (stripSuperdiagC c)
      (stripDiagD d) *ᵥ gCurr) =
      parallelSchwarzMatrix (stripSubdiagA a) (stripDiagB b) (stripSuperdiagC c)
        (stripDiagD d) *ᵥ (g - gCurr) :=
  parallelSchwarzMatrix_error_step hsol

/-- Characteristic polynomial relation between `T_COSM ^ 2` and `T_DOSM` on the strip system. -/
theorem charpoly_stripCrossSweep_sq [CommRing R] (a b c d : Fin (N - 1) → R) :
    (crossSweepSchwarzMatrix (stripSubdiagA a) (stripDiagB b) (stripSuperdiagC c)
      (stripDiagD d) ^ 2).charpoly =
      (doubleSweepSchwarzMatrix (stripSubdiagA a) (stripDiagB b) (stripSuperdiagC c)
        (stripDiagD d)).charpoly ^ 2 :=
  charpoly_crossSweepSchwarzMatrix_sq _ _ _ _

/-- Exact spectral equality between `T_COSM ^ 2` and `T_DOSM` on the strip system over a field. -/
theorem spectrum_stripCrossSweep_sq {K : Type*} [Field K] (a b c d : Fin (N - 1) → K) :
    spectrum K (crossSweepSchwarzMatrix (stripSubdiagA a) (stripDiagB b)
        (stripSuperdiagC c) (stripDiagD d) ^ 2) =
      spectrum K (doubleSweepSchwarzMatrix (stripSubdiagA a) (stripDiagB b)
        (stripSuperdiagC c) (stripDiagD d)) :=
  spectrum_crossSweepSchwarzMatrix_sq _ _ _ _

/-- For `N = 2` subdomains, `stripSubdiagA = 0` and `stripSuperdiagC = 0`. -/
theorem stripSubdiagA_stripSuperdiagC_two [Zero R] (a c : Fin (2 - 1) → R) :
    stripSubdiagA (N := 2) a = 0 ∧ stripSuperdiagC (N := 2) c = 0 :=
  ⟨by ext i j; simp [stripSubdiagA_apply], by ext i j; simp [stripSuperdiagC_apply]⟩

/-- Two-subdomain reduction: for `N = 2`, the `(0, 0)` entry of `T_DOSM` equals `b 0 * d 0`. -/
theorem stripDoubleSweep_two_apply [CommRing R] (a b c d : Fin (2 - 1) → R) :
    doubleSweepSchwarzMatrix (stripSubdiagA (N := 2) a) (stripDiagB b)
      (stripSuperdiagC (N := 2) c) (stripDiagD d) 0 0 = b 0 * d 0 := by
  rw [doubleSweepSchwarzMatrix_def, inv_one_sub_stripSubdiagA, inv_one_sub_stripSuperdiagC]
  simp [Matrix.mul_apply, mul_comm]

/-- Optimal one-double-sweep nilpotency: if `b = 0` or `d = 0`, `T_DOSM = 0`. -/
theorem stripDoubleSweep_eq_zero_of_zero [CommRing R] (a b c d : Fin (N - 1) → R)
    (h : b = 0 ∨ d = 0) :
    doubleSweepSchwarzMatrix (stripSubdiagA a) (stripDiagB b) (stripSuperdiagC c)
      (stripDiagD d) = 0 := by
  rw [doubleSweepSchwarzMatrix_def, ← doubleSweepSchwarzOp_def]
  refine doubleSweepSchwarzOp_eq_zero_of_zero _ _ _ _ ?_
  rcases h with rfl | rfl
  · exact Or.inl stripDiagB_zero
  · exact Or.inr stripDiagD_zero

/-- Optimal parallel nilpotency under two-sided transparent conditions: `T_POSM ^ (N - 1) = 0`. -/
theorem stripParallel_pow_eq_zero [Semiring R] (a c : Fin (N - 1) → R) :
    parallelSchwarzMatrix (stripSubdiagA a) (stripDiagB (0 : Fin (N - 1) → R))
      (stripSuperdiagC c) (stripDiagD (0 : Fin (N - 1) → R)) ^ (N - 1) = 0 :=
  parallelSchwarzMatrix_pow_eq_zero (stripSubdiagA_pow_eq_zero a)
    (stripSuperdiagC_pow_eq_zero c) stripDiagB_zero stripDiagD_zero

/-- Optimal parallel nilpotency under one-sided transparent conditions:
`T_POSM ^ (2 * (N - 1)) = 0`. -/
theorem stripParallel_pow_two_mul_eq_zero [Semiring R] (a b c d : Fin (N - 1) → R)
    (h : b = 0 ∨ d = 0) :
    parallelSchwarzMatrix (stripSubdiagA a) (stripDiagB b) (stripSuperdiagC c)
      (stripDiagD d) ^ (2 * (N - 1)) = 0 := by
  refine parallelSchwarzMatrix_pow_two_mul_eq_zero (stripSubdiagA_pow_eq_zero a)
    (stripSuperdiagC_pow_eq_zero c) ?_
  rcases h with rfl | rfl
  · exact Or.inl stripDiagB_zero
  · exact Or.inr stripDiagD_zero

private lemma schwarzBlockA_pow_eq {I : Type*} [Fintype I] [DecidableEq I] [Semiring R]
    (A : Matrix I I R) {k : ℕ} (hk : 1 ≤ k) : schwarzBlockA A ^ k = schwarzBlockA (A ^ k) := by
  rw [schwarzBlockA_def, schwarzBlockA_def, fromBlocks_diagonal_pow, zero_pow (by omega)]

private lemma schwarzBlockC_pow_eq {I : Type*} [Fintype I] [DecidableEq I] [Semiring R]
    (C : Matrix I I R) {k : ℕ} (hk : 1 ≤ k) : schwarzBlockC C ^ k = schwarzBlockC (C ^ k) := by
  rw [schwarzBlockC_def, schwarzBlockC_def, fromBlocks_diagonal_pow, zero_pow (by omega)]

private lemma schwarzBlockA_strip_pow_zero [Semiring R] {N : ℕ} (hN : 2 ≤ N)
    (a : Fin (N - 1) → R) : schwarzBlockA (stripSubdiagA a) ^ (N - 1) = 0 := by
  rw [schwarzBlockA_pow_eq _ (by omega), stripSubdiagA_pow_eq_zero, schwarzBlockA_def,
    fromBlocks_zero]

private lemma schwarzBlockC_strip_pow_zero [Semiring R] {N : ℕ} (hN : 2 ≤ N)
    (c : Fin (N - 1) → R) : schwarzBlockC (stripSuperdiagC c) ^ (N - 1) = 0 := by
  rw [schwarzBlockC_pow_eq _ (by omega), stripSuperdiagC_pow_eq_zero, schwarzBlockC_def,
    fromBlocks_zero]

private lemma sum_schwarzBlockA_mul_B {I : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    {A B : Matrix I I R} {m : ℕ} (hm : 1 ≤ m) (hA : A ^ m = 0) :
    (∑ k ∈ Finset.range m, schwarzBlockA A ^ k) * schwarzBlockB B =
      schwarzBlockB ((1 - A)⁻¹ * B) := by
  have hsum : ∑ k ∈ Finset.range m, schwarzBlockA A ^ k =
      fromBlocks (∑ k ∈ Finset.range m, A ^ k) 0 0 1 := by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, pow_zero,
      show ∑ x ∈ Finset.range r, schwarzBlockA A ^ (x + 1) =
        fromBlocks (∑ x ∈ Finset.range r, A ^ (x + 1)) 0 0 0 by
        simp_rw [schwarzBlockA_pow_eq A (Nat.succ_pos _), schwarzBlockA_def]
        ext (i | i) (j | j) <;> simp [Matrix.sum_apply]]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [hsum, schwarzBlockB_def, schwarzBlockB_def, fromBlocks_multiply,
    inv_one_sub_eq_geom_sum_of_pow_eq_zero hA]; simp

private lemma sum_schwarzBlockC_mul_D {I : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    {C D : Matrix I I R} {m : ℕ} (hm : 1 ≤ m) (hC : C ^ m = 0) :
    (∑ k ∈ Finset.range m, schwarzBlockC C ^ k) * schwarzBlockD D =
      schwarzBlockD ((1 - C)⁻¹ * D) := by
  have hsum : ∑ k ∈ Finset.range m, schwarzBlockC C ^ k =
      fromBlocks 1 0 0 (∑ k ∈ Finset.range m, C ^ k) := by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, pow_zero,
      show ∑ x ∈ Finset.range r, schwarzBlockC C ^ (x + 1) =
        fromBlocks 0 0 0 (∑ x ∈ Finset.range r, C ^ (x + 1)) by
        simp_rw [schwarzBlockC_pow_eq C (Nat.succ_pos _), schwarzBlockC_def]
        ext (i | i) (j | j) <;> simp [Matrix.sum_apply]]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [hsum, schwarzBlockD_def, schwarzBlockD_def, fromBlocks_multiply,
    inv_one_sub_eq_geom_sum_of_pow_eq_zero hC]; simp

/-- Block-embedding identity linking the finite Neumann product of the four `2 × 2` block matrices
to the bottom-right embedding of the strip double-sweep operator. -/
theorem stripDoubleSweep_block_eq [CommRing R] {N : ℕ} (hN : 2 ≤ N)
    (a b c d : Fin (N - 1) → R) :
    (∑ k ∈ Finset.range (N - 1), schwarzBlockC (stripSuperdiagC c) ^ k) *
        schwarzBlockD (stripDiagD d) *
        (∑ k ∈ Finset.range (N - 1), schwarzBlockA (stripSubdiagA a) ^ k) *
        schwarzBlockB (stripDiagB b) =
      schwarzBlockC (doubleSweepSchwarzMatrix (stripSubdiagA a) (stripDiagB b)
        (stripSuperdiagC c) (stripDiagD d)) := by
  rw [sum_schwarzBlockC_mul_D (by omega) (stripSuperdiagC_pow_eq_zero c), Matrix.mul_assoc,
    sum_schwarzBlockA_mul_B (by omega) (stripSubdiagA_pow_eq_zero a), schwarzBlockD_def,
    schwarzBlockB_def, schwarzBlockC_def, fromBlocks_multiply, doubleSweepSchwarzMatrix_def]
  simp [Matrix.mul_assoc]

section NatafNierStrip

variable {N : ℕ}
  (ν : RingNorm (Matrix (Fin (N - 1) ⊕ Fin (N - 1)) (Fin (N - 1) ⊕ Fin (N - 1)) ℂ))

/-- Natural-power Nataf–Nier submultiplicative norm estimate for the strip parallel Schwarz
iteration matrix in any matrix algebra norm `ν` with `ν 1 = 1`. -/
theorem norm_stripParallel_pow_le_nat {n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) (hν1 : ν 1 = 1)
    (a b c d : Fin (N - 1) → ℂ)
    (hρ : @nn97Rho _ ν.toNormedRing N (schwarzBlockA (stripSubdiagA a))
      (schwarzBlockB (stripDiagB b)) (schwarzBlockC (stripSuperdiagC c))
      (schwarzBlockD (stripDiagD d)) < 1) :
    let 𝔄 := schwarzBlockA (stripSubdiagA a); let 𝔅 := schwarzBlockB (stripDiagB b)
    let ℭ := schwarzBlockC (stripSuperdiagC c); let 𝔇 := schwarzBlockD (stripDiagD d)
    ν (parallelSchwarzMatrix (stripSubdiagA a) (stripDiagB b) (stripSuperdiagC c)
        (stripDiagD d) ^ n) ≤
      @nn97Const _ ν.toNormedRing N 𝔄 𝔅 ℭ 𝔇 * (1 - @nn97Rho _ ν.toNormedRing N 𝔄 𝔅 ℭ 𝔇)⁻¹ *
        @nn97Rho _ ν.toNormedRing N 𝔄 𝔅 ℭ 𝔇 ^ (n / (2 * N - 2)) := by
  dsimp only; rw [← schwarzBlock_sum_eq_parallelSchwarzMatrix]
  exact @norm_parallelSchwarz_pow_le_nat _ ν.toNormedRing
    (@NormOneClass.mk _ ν.toNormedRing.toNorm _ hν1) N n hN hn _ _ _ _
    (isBlockSchwarzQuadruple_fromBlocks _ _ _ _)
    (schwarzBlockA_strip_pow_zero hN a) (schwarzBlockC_strip_pow_zero hN c) hρ

/-- Integer-floor Nataf–Nier submultiplicative norm estimate for the strip parallel Schwarz
iteration matrix in any matrix algebra norm `ν` with `ν 1 = 1`. -/
theorem norm_stripParallel_pow_le_zpow {n : ℕ} (hN : 2 ≤ N) (hn : 2 * N ≤ n) (hν1 : ν 1 = 1)
    (a b c d : Fin (N - 1) → ℂ)
    (hρpos : 0 < @nn97Rho _ ν.toNormedRing N (schwarzBlockA (stripSubdiagA a))
      (schwarzBlockB (stripDiagB b)) (schwarzBlockC (stripSuperdiagC c))
      (schwarzBlockD (stripDiagD d)))
    (hρ : @nn97Rho _ ν.toNormedRing N (schwarzBlockA (stripSubdiagA a))
      (schwarzBlockB (stripDiagB b)) (schwarzBlockC (stripSuperdiagC c))
      (schwarzBlockD (stripDiagD d)) < 1) :
    let 𝔄 := schwarzBlockA (stripSubdiagA a); let 𝔅 := schwarzBlockB (stripDiagB b)
    let ℭ := schwarzBlockC (stripSuperdiagC c); let 𝔇 := schwarzBlockD (stripDiagD d)
    ν (parallelSchwarzMatrix (stripSubdiagA a) (stripDiagB b) (stripSuperdiagC c)
        (stripDiagD d) ^ n) ≤
      @nn97Const _ ν.toNormedRing N 𝔄 𝔅 ℭ 𝔇 * (1 - @nn97Rho _ ν.toNormedRing N 𝔄 𝔅 ℭ 𝔇)⁻¹ *
        @nn97Rho _ ν.toNormedRing N 𝔄 𝔅 ℭ 𝔇 ^ ⌊(n : ℝ) / (2 * N - 2) - 3 / 2⌋ := by
  dsimp only; rw [← schwarzBlock_sum_eq_parallelSchwarzMatrix]
  exact @norm_parallelSchwarz_pow_le_zpow _ ν.toNormedRing
    (@NormOneClass.mk _ ν.toNormedRing.toNorm _ hν1) N n hN hn _ _ _ _
    (isBlockSchwarzQuadruple_fromBlocks _ _ _ _)
    (schwarzBlockA_strip_pow_zero hN a) (schwarzBlockC_strip_pow_zero hN c) hρpos hρ

/-- Nataf–Nier submultiplicative norm estimate for the embedded strip double-sweep operator in any
matrix algebra norm `ν` with `ν 1 = 1` (valid for all `n ≥ 1`). -/
theorem norm_stripDoubleSweep_pow_le_nn97 {n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) (hν1 : ν 1 = 1)
    (a b c d : Fin (N - 1) → ℂ) :
    let 𝔄 := schwarzBlockA (stripSubdiagA a); let 𝔅 := schwarzBlockB (stripDiagB b)
    let ℭ := schwarzBlockC (stripSuperdiagC c); let 𝔇 := schwarzBlockD (stripDiagD d)
    ν (schwarzBlockC (doubleSweepSchwarzMatrix (stripSubdiagA a) (stripDiagB b)
        (stripSuperdiagC c) (stripDiagD d) ^ n)) ≤
      @nn97Const _ ν.toNormedRing N 𝔄 𝔅 ℭ 𝔇 * (1 + @nn97Rho _ ν.toNormedRing N 𝔄 𝔅 ℭ 𝔇) *
        @nn97Rho _ ν.toNormedRing N 𝔄 𝔅 ℭ 𝔇 ^ (n - 1) := by
  dsimp only; rw [← schwarzBlockC_pow_eq _ hn, ← stripDoubleSweep_block_eq hN a b c d]
  exact @norm_doubleSweep_pow_le_nn97 _ ν.toNormedRing
    (@NormOneClass.mk _ ν.toNormedRing.toNorm _ hν1) N n hn _ _ _ _

/-- Quotient-constant Nataf–Nier double-sweep norm bound when `ν 𝔅 ≠ 0` and `ν 𝔇 ≠ 0`. -/
theorem norm_stripDoubleSweep_pow_le_nn97_div {n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) (hν1 : ν 1 = 1)
    (a b c d : Fin (N - 1) → ℂ)
    (hb : ν (schwarzBlockB (stripDiagB b)) ≠ 0) (hd : ν (schwarzBlockD (stripDiagD d)) ≠ 0) :
    let 𝔄 := schwarzBlockA (stripSubdiagA a); let 𝔅 := schwarzBlockB (stripDiagB b)
    let ℭ := schwarzBlockC (stripSuperdiagC c); let 𝔇 := schwarzBlockD (stripDiagD d)
    let ρ := @nn97Rho _ ν.toNormedRing N 𝔄 𝔅 ℭ 𝔇
    ν (schwarzBlockC (doubleSweepSchwarzMatrix (stripSubdiagA a) (stripDiagB b)
        (stripSuperdiagC c) (stripDiagD d) ^ n)) ≤
      (1 + ρ / ν 𝔅) * (1 + ρ / ν 𝔇 + ρ / (ν 𝔅 * ν 𝔇)) * (1 + ρ) * ρ ^ (n - 1) := by
  dsimp only
  have hdiv := @nn97Const_eq_div _ ν.toNormedRing N (schwarzBlockA (stripSubdiagA a))
    (schwarzBlockB (stripDiagB b)) (schwarzBlockC (stripSuperdiagC c))
    (schwarzBlockD (stripDiagD d)) hb hd
  exact (norm_stripDoubleSweep_pow_le_nn97 ν hN hn hν1 a b c d).trans_eq (by rw [hdiv]; rfl)

end NatafNierStrip

end StripMatrices

/-! ### 2. Bi-Infinite Toeplitz Fourier Symbol and Limiting Spectrum -/

section BiInfiniteToeplitz

/-- Bi-infinite parallel Schwarz operator on interleaved interface sequences `g : ℤ → ℂ`
(odd indices for left-interface data, even indices for right-interface data). -/
def biInfiniteParallelSchwarz (a b c d : ℂ) (g : ℤ → ℂ) (n : ℤ) : ℂ :=
  if n % 2 = 0 then d * g (n - 1) + c * g (n + 2) else a * g (n - 2) + b * g (n + 1)
theorem biInfiniteParallelSchwarz_def (a b c d : ℂ) (g : ℤ → ℂ) (n : ℤ) :
    biInfiniteParallelSchwarz a b c d g n =
      if n % 2 = 0 then d * g (n - 1) + c * g (n + 2) else a * g (n - 2) + b * g (n + 1) := rfl
@[simp, grind =] theorem biInfiniteParallelSchwarz_even {a b c d : ℂ} {g : ℤ → ℂ} {n : ℤ}
    (hn : n % 2 = 0) : biInfiniteParallelSchwarz a b c d g n = d * g (n - 1) + c * g (n + 2) := by
  simp [biInfiniteParallelSchwarz_def, hn]
@[simp, grind =] theorem biInfiniteParallelSchwarz_odd {a b c d : ℂ} {g : ℤ → ℂ} {n : ℤ}
    (hn : n % 2 ≠ 0) : biInfiniteParallelSchwarz a b c d g n = a * g (n - 2) + b * g (n + 1) := by
  simp [biInfiniteParallelSchwarz_def, hn]

/-- Additivity of `biInfiniteParallelSchwarz`. -/
theorem biInfiniteParallelSchwarz_add (a b c d : ℂ) (g₁ g₂ : ℤ → ℂ) :
    biInfiniteParallelSchwarz a b c d (g₁ + g₂) =
      biInfiniteParallelSchwarz a b c d g₁ + biInfiniteParallelSchwarz a b c d g₂ := by
  ext n; by_cases hn : n % 2 = 0 <;> simp [hn] <;> ring

/-- Complex scalar homogeneity of `biInfiniteParallelSchwarz`. -/
theorem biInfiniteParallelSchwarz_smul (a b c d α : ℂ) (g : ℤ → ℂ) :
    biInfiniteParallelSchwarz a b c d (α • g) = α • biInfiniteParallelSchwarz a b c d g := by
  ext n; by_cases hn : n % 2 = 0 <;> simp [hn] <;> ring

/-- First split Fourier sequence supported on odd indices (`n ↦ exp (I μ n)` on odd `n`). -/
noncomputable def splitFourierMode1 (μ : ℝ) (n : ℤ) : ℂ :=
  if n % 2 = 0 then 0 else Complex.exp (Complex.I * (μ : ℂ) * (n : ℂ))
theorem splitFourierMode1_def (μ : ℝ) (n : ℤ) :
    splitFourierMode1 μ n =
      if n % 2 = 0 then 0 else Complex.exp (Complex.I * (μ : ℂ) * (n : ℂ)) := rfl
@[simp, grind =] theorem splitFourierMode1_even {μ : ℝ} {n : ℤ} (hn : n % 2 = 0) :
    splitFourierMode1 μ n = 0 := by simp [splitFourierMode1_def, hn]
@[simp, grind =] theorem splitFourierMode1_odd {μ : ℝ} {n : ℤ} (hn : n % 2 ≠ 0) :
    splitFourierMode1 μ n = Complex.exp (Complex.I * (μ : ℂ) * (n : ℂ)) := by
  simp [splitFourierMode1_def, hn]

/-- Second split Fourier sequence supported on even indices (`n ↦ exp (I μ n)` on even `n`). -/
noncomputable def splitFourierMode2 (μ : ℝ) (n : ℤ) : ℂ :=
  if n % 2 = 0 then Complex.exp (Complex.I * (μ : ℂ) * (n : ℂ)) else 0
theorem splitFourierMode2_def (μ : ℝ) (n : ℤ) :
    splitFourierMode2 μ n =
      if n % 2 = 0 then Complex.exp (Complex.I * (μ : ℂ) * (n : ℂ)) else 0 := rfl
@[simp, grind =] theorem splitFourierMode2_even {μ : ℝ} {n : ℤ} (hn : n % 2 = 0) :
    splitFourierMode2 μ n = Complex.exp (Complex.I * (μ : ℂ) * (n : ℂ)) := by
  simp [splitFourierMode2_def, hn]
@[simp, grind =] theorem splitFourierMode2_odd {μ : ℝ} {n : ℤ} (hn : n % 2 ≠ 0) :
    splitFourierMode2 μ n = 0 := by simp [splitFourierMode2_def, hn]

/-- Exact action of `biInfiniteParallelSchwarz` on `splitFourierMode1 μ`. -/
theorem biInfiniteParallelSchwarz_splitFourierMode1 (a b c d : ℂ) (μ : ℝ) :
    biInfiniteParallelSchwarz a b c d (splitFourierMode1 μ) =
      (a * Complex.exp (-2 * Complex.I * (μ : ℂ))) • splitFourierMode1 μ +
        (d * Complex.exp (-Complex.I * (μ : ℂ))) • splitFourierMode2 μ := by
  ext n; by_cases hn : n % 2 = 0
  · simp only [biInfiniteParallelSchwarz_even hn,
      splitFourierMode1_odd (by omega : (n - 1) % 2 ≠ 0),
      splitFourierMode1_even (by omega : (n + 2) % 2 = 0), Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      splitFourierMode1_even hn, splitFourierMode2_even hn, mul_zero, add_zero, zero_add]
    rw [mul_assoc d, ← Complex.exp_add]; congr 2; push_cast; ring
  · simp only [biInfiniteParallelSchwarz_odd hn,
      splitFourierMode1_odd (by omega : (n - 2) % 2 ≠ 0),
      splitFourierMode1_even (by omega : (n + 1) % 2 = 0), Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      splitFourierMode1_odd hn, splitFourierMode2_odd hn, mul_zero, add_zero]
    rw [mul_assoc a, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Exact action of `biInfiniteParallelSchwarz` on `splitFourierMode2 μ`. -/
theorem biInfiniteParallelSchwarz_splitFourierMode2 (a b c d : ℂ) (μ : ℝ) :
    biInfiniteParallelSchwarz a b c d (splitFourierMode2 μ) =
      (b * Complex.exp (Complex.I * (μ : ℂ))) • splitFourierMode1 μ +
        (c * Complex.exp (2 * Complex.I * (μ : ℂ))) • splitFourierMode2 μ := by
  ext n; by_cases hn : n % 2 = 0
  · simp only [biInfiniteParallelSchwarz_even hn,
      splitFourierMode2_odd (by omega : (n - 1) % 2 ≠ 0),
      splitFourierMode2_even (by omega : (n + 2) % 2 = 0), Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      splitFourierMode1_even hn, splitFourierMode2_even hn, mul_zero, zero_add]
    rw [mul_assoc c, ← Complex.exp_add]; congr 2; push_cast; ring
  · simp only [biInfiniteParallelSchwarz_odd hn,
      splitFourierMode2_odd (by omega : (n - 2) % 2 ≠ 0),
      splitFourierMode2_even (by omega : (n + 1) % 2 = 0), Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      splitFourierMode1_odd hn, splitFourierMode2_odd hn, mul_zero, zero_add, add_zero]
    rw [mul_assoc b, ← Complex.exp_add]; congr 2; push_cast; ring

/-- The `2 × 2` Toeplitz Fourier symbol matrix representing `biInfiniteParallelSchwarz a b c d` on
`span {splitFourierMode1 μ, splitFourierMode2 μ}`. -/
noncomputable def toeplitzSymbolMatrix (a b c d : ℂ) (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a * Complex.exp (-2 * Complex.I * (μ : ℂ)) | 0, 1 => b * Complex.exp (Complex.I * μ)
    | 1, 0 => d * Complex.exp (-Complex.I * (μ : ℂ)) | 1, 1 => c * Complex.exp (2 * Complex.I * μ)
theorem toeplitzSymbolMatrix_def (a b c d : ℂ) (μ : ℝ) :
    toeplitzSymbolMatrix a b c d μ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a * Complex.exp (-2 * Complex.I * (μ : ℂ)) | 0, 1 => b * Complex.exp (Complex.I * μ)
      | 1, 0 => d * Complex.exp (-Complex.I * (μ : ℂ))
      | 1, 1 => c * Complex.exp (2 * Complex.I * μ) := rfl
@[simp, grind =] theorem toeplitzSymbolMatrix_00 (a b c d : ℂ) (μ : ℝ) :
    toeplitzSymbolMatrix a b c d μ 0 0 = a * Complex.exp (-2 * Complex.I * (μ : ℂ)) := rfl
@[simp, grind =] theorem toeplitzSymbolMatrix_01 (a b c d : ℂ) (μ : ℝ) :
    toeplitzSymbolMatrix a b c d μ 0 1 = b * Complex.exp (Complex.I * (μ : ℂ)) := rfl
@[simp, grind =] theorem toeplitzSymbolMatrix_10 (a b c d : ℂ) (μ : ℝ) :
    toeplitzSymbolMatrix a b c d μ 1 0 = d * Complex.exp (-Complex.I * (μ : ℂ)) := rfl
@[simp, grind =] theorem toeplitzSymbolMatrix_11 (a b c d : ℂ) (μ : ℝ) :
    toeplitzSymbolMatrix a b c d μ 1 1 = c * Complex.exp (2 * Complex.I * (μ : ℂ)) := rfl

/-- Matrix representation of `biInfiniteParallelSchwarz` on the 2-dimensional invariant subspace
spanned by `splitFourierMode1 μ` and `splitFourierMode2 μ`. -/
theorem biInfiniteParallelSchwarz_span (a b c d : ℂ) (μ : ℝ) (v : Fin 2 → ℂ) :
    biInfiniteParallelSchwarz a b c d (v 0 • splitFourierMode1 μ + v 1 • splitFourierMode2 μ) =
      (toeplitzSymbolMatrix a b c d μ *ᵥ v) 0 • splitFourierMode1 μ +
        (toeplitzSymbolMatrix a b c d μ *ᵥ v) 1 • splitFourierMode2 μ := by
  rw [biInfiniteParallelSchwarz_add, biInfiniteParallelSchwarz_smul, biInfiniteParallelSchwarz_smul,
    biInfiniteParallelSchwarz_splitFourierMode1, biInfiniteParallelSchwarz_splitFourierMode2]
  ext n; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, toeplitzSymbolMatrix_00, toeplitzSymbolMatrix_01, toeplitzSymbolMatrix_10,
    toeplitzSymbolMatrix_11]; ring

private lemma complex_sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [Complex.sqrt, sq, ← Complex.cpow_add _ _ hz, show (2⁻¹ : ℂ) + 2⁻¹ = 1 by norm_num,
      Complex.cpow_one]

/-- Characteristic polynomial of the symmetric (`a = c`) Toeplitz symbol matrix:
`X^2 - (2 a cos(2μ)) X + (a^2 - b d)`. -/
theorem charpoly_toeplitzSymbolMatrix_symm (a b d : ℂ) (μ : ℝ) :
    (toeplitzSymbolMatrix a b a d μ).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (2 * a * (Real.cos (2 * μ) : ℂ)) * Polynomial.X +
        Polynomial.C (a ^ 2 - b * d) := by
  rw [Matrix.charpoly_fin_two]
  have htr : (toeplitzSymbolMatrix a b a d μ).trace = 2 * a * (Real.cos (2 * μ) : ℂ) := by
    rw [Matrix.trace_fin_two, toeplitzSymbolMatrix_00, toeplitzSymbolMatrix_11, Complex.ofReal_cos,
      Complex.cos, show ((2 * μ : ℝ) : ℂ) * Complex.I = 2 * Complex.I * (μ : ℂ) by push_cast; ring,
      show -((2 * μ : ℝ) : ℂ) * Complex.I = -2 * Complex.I * (μ : ℂ) by push_cast; ring]; ring
  have hdet : (toeplitzSymbolMatrix a b a d μ).det = a ^ 2 - b * d := by
    rw [Matrix.det_fin_two, toeplitzSymbolMatrix_00, toeplitzSymbolMatrix_11,
      toeplitzSymbolMatrix_01, toeplitzSymbolMatrix_10]
    have h1 : Complex.exp (-2 * Complex.I * (μ : ℂ)) * Complex.exp (2 * Complex.I * (μ : ℂ)) = 1 :=
      by rw [← Complex.exp_add]; simp
    have h2 : Complex.exp (Complex.I * (μ : ℂ)) * Complex.exp (-Complex.I * (μ : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    linear_combination a ^ 2 * h1 - b * d * h2
  rw [htr, hdet]

/-- Plus branch of the limiting parallel Schwarz Toeplitz spectrum. -/
noncomputable def toeplitzEigenvaluePlus (a b d : ℂ) (μ : ℝ) : ℂ :=
  a * (Real.cos (2 * μ) : ℂ) + Complex.sqrt (b * d - a ^ 2 * ((Real.sin (2 * μ) : ℂ) ^ 2))
theorem toeplitzEigenvaluePlus_def (a b d : ℂ) (μ : ℝ) : toeplitzEigenvaluePlus a b d μ =
    a * (Real.cos (2 * μ) : ℂ) + Complex.sqrt (b * d - a ^ 2 * ((Real.sin (2 * μ) : ℂ) ^ 2)) := rfl

/-- Minus branch of the limiting parallel Schwarz Toeplitz spectrum. -/
noncomputable def toeplitzEigenvalueMinus (a b d : ℂ) (μ : ℝ) : ℂ :=
  a * (Real.cos (2 * μ) : ℂ) - Complex.sqrt (b * d - a ^ 2 * ((Real.sin (2 * μ) : ℂ) ^ 2))
theorem toeplitzEigenvalueMinus_def (a b d : ℂ) (μ : ℝ) : toeplitzEigenvalueMinus a b d μ =
    a * (Real.cos (2 * μ) : ℂ) - Complex.sqrt (b * d - a ^ 2 * ((Real.sin (2 * μ) : ℂ) ^ 2)) := rfl

/-- Exact spectrum of the symmetric (`a = c`) `2 × 2` Toeplitz symbol matrix. -/
theorem spectrum_toeplitzSymbolMatrix_symm (a b d : ℂ) (μ : ℝ) :
    spectrum ℂ (toeplitzSymbolMatrix a b a d μ) =
      {toeplitzEigenvaluePlus a b d μ, toeplitzEigenvalueMinus a b d μ} := by
  ext lam
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_toeplitzSymbolMatrix_symm]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Set.mem_insert_iff, Set.mem_singleton_iff]
  have htrig : ((Real.cos (2 * μ) : ℂ) ^ 2) + ((Real.sin (2 * μ) : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (2 * μ)
  have hsq := complex_sqrt_sq (b * d - a ^ 2 * ((Real.sin (2 * μ) : ℂ) ^ 2))
  have hfac : lam ^ 2 - 2 * a * (Real.cos (2 * μ) : ℂ) * lam + (a ^ 2 - b * d) =
      (lam - toeplitzEigenvaluePlus a b d μ) * (lam - toeplitzEigenvalueMinus a b d μ) := by
    rw [toeplitzEigenvaluePlus_def, toeplitzEigenvalueMinus_def]
    linear_combination hsq - a ^ 2 * htrig
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

end BiInfiniteToeplitz

/-! ### 3. Repaired Reflection Coefficient, PML Symbols, and Layered Velocity Models -/

section PMLAndLayered

open ODE

/-- Repaired rescaled zero-order Taylor reflection coefficient identity for `η > 0`. -/
theorem reflectionCoeff_rescaled {η ξ : ℝ} (hη : 0 < η) :
    (Real.sqrt η - Real.sqrt (ξ ^ 2 + η)) / (Real.sqrt η + Real.sqrt (ξ ^ 2 + η)) =
      (1 - Real.sqrt (ξ ^ 2 + η) / Real.sqrt η) / (1 + Real.sqrt (ξ ^ 2 + η) / Real.sqrt η) := by
  have hsη : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  have hsξ : 0 < Real.sqrt (ξ ^ 2 + η) := Real.sqrt_pos.mpr (by positivity)
  have hden1 : Real.sqrt η + Real.sqrt (ξ ^ 2 + η) ≠ 0 := by linarith
  have hden2 : 1 + Real.sqrt (ξ ^ 2 + η) / Real.sqrt η ≠ 0 := by positivity
  field_simp [hsη.ne', hden1, hden2]

/-- Diffusion PML exponential reflection factor `exp (-(2 + γ) D s)`. -/
noncomputable def pmlDiffusionFactor (D γ : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-(2 + (γ : ℂ)) * (D : ℂ) * s)
theorem pmlDiffusionFactor_def (D γ : ℝ) (s : ℂ) :
    pmlDiffusionFactor D γ s = Complex.exp (-(2 + (γ : ℂ)) * (D : ℂ) * s) := rfl
@[simp, grind =] theorem pmlDiffusionFactor_zero_width (γ : ℝ) (s : ℂ) :
    pmlDiffusionFactor 0 γ s = 1 := by simp [pmlDiffusionFactor_def]

/-- Free-space wave PML exponential reflection factor `exp (-(2 - I γ) D s)`. -/
noncomputable def pmlWaveFactor (D γ : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-(2 - Complex.I * (γ : ℂ)) * (D : ℂ) * s)
theorem pmlWaveFactor_def (D γ : ℝ) (s : ℂ) :
    pmlWaveFactor D γ s = Complex.exp (-(2 - Complex.I * (γ : ℂ)) * (D : ℂ) * s) := rfl
@[simp, grind =] theorem pmlWaveFactor_zero_width (γ : ℝ) (s : ℂ) :
    pmlWaveFactor 0 γ s = 1 := by simp [pmlWaveFactor_def]

/-- Stretched-coordinate diffusion PML exponential equals `pmlDiffusionFactor D γ s`. -/
theorem pmlDiffusion_exp_eq {D γ : ℝ} {s : ℂ} {σ_pml : ℝ → ℂ}
    (hint : ∫ t in (0 : ℝ)..D, σ_pml t = (D : ℂ) * (γ : ℂ) / 2) :
    Complex.exp (2 * s * pmlCoord 1 σ_pml (-D)) = pmlDiffusionFactor D γ s := by
  rw [pmlExp_eq_of_integral hint, pmlDiffusionFactor_def, one_mul]

/-- Stretched-coordinate free-space wave PML exponential equals `pmlWaveFactor D γ s`. -/
theorem pmlWave_exp_eq {D γ : ℝ} {s : ℂ} {σ_pml : ℝ → ℂ}
    (hint : ∫ t in (0 : ℝ)..D, σ_pml t = (D : ℂ) * (γ : ℂ) / 2) :
    Complex.exp (2 * s * pmlCoord (-Complex.I) σ_pml (-D)) = pmlWaveFactor D γ s := by
  rw [pmlExp_eq_of_integral hint, pmlWaveFactor_def]; congr 1; ring

private lemma pmlDiffusionFactor_eq_ofReal (D γ ξ η : ℝ) :
    pmlDiffusionFactor D γ (Real.sqrt (ξ ^ 2 + η) : ℂ) =
      (Real.exp (-(2 + γ) * D * Real.sqrt (ξ ^ 2 + η)) : ℂ) := by
  rw [pmlDiffusionFactor_def, Complex.ofReal_exp]; congr 1; push_cast; ring

private lemma one_sub_pmlDiffusionFactor_ne_zero {D γ ξ η : ℝ} (hD : 0 < D) (hγ : 0 < γ)
    (hη : 0 < η) : 1 - pmlDiffusionFactor D γ (Real.sqrt (ξ ^ 2 + η) : ℂ) ≠ 0 := by
  rw [pmlDiffusionFactor_eq_ofReal]; intro h0
  have hre := congr_arg Complex.re h0
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
  have hpos : 0 < (2 + γ) * D * Real.sqrt (ξ ^ 2 + η) := by positivity
  linarith [Real.exp_lt_one_iff.mpr (by linarith : -(2 + γ) * D * Real.sqrt (ξ ^ 2 + η) < 0)]

private lemma one_add_pmlDiffusionFactor_ne_zero (D γ ξ η : ℝ) :
    1 + pmlDiffusionFactor D γ (Real.sqrt (ξ ^ 2 + η) : ℂ) ≠ 0 := by
  rw [pmlDiffusionFactor_eq_ofReal]; intro h0
  have hre := congr_arg Complex.re h0
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
  linarith [Real.exp_pos (-(2 + γ) * D * Real.sqrt (ξ ^ 2 + η))]

/-- Strict norm decay of the diffusion PML factor for positive `D`, `γ`, and `η`. -/
theorem norm_pmlDiffusionFactor_lt_one {D γ ξ η : ℝ} (hD : 0 < D) (hγ : 0 < γ) (hη : 0 < η) :
    ‖pmlDiffusionFactor D γ (Real.sqrt (ξ ^ 2 + η) : ℂ)‖ < 1 := by
  rw [pmlDiffusionFactor_eq_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hpos : 0 < (2 + γ) * D * Real.sqrt (ξ ^ 2 + η) := by positivity
  exact Real.exp_lt_one_iff.mpr (by linarith)

/-- Dirichlet-terminated diffusion PML DtN map on `[-D, 0]`. -/
theorem pmlDiffusionDirichlet_derivWithin_zero {D γ ξ η : ℝ} {σ_pml : ℝ → ℂ} {A B g : ℂ}
    (hD : 0 < D) (hγ : 0 < γ) (hη : 0 < η) (hcont : ContinuousOn σ_pml (Set.Icc 0 D))
    (hσ0 : σ_pml 0 = 0) (hint : ∫ t in (0 : ℝ)..D, σ_pml t = (D : ℂ) * (γ : ℂ) / 2)
    (hv0 : pmlMode 1 σ_pml (Real.sqrt (ξ ^ 2 + η) : ℂ) A B 0 = g)
    (hvD : pmlMode 1 σ_pml (Real.sqrt (ξ ^ 2 + η) : ℂ) A B (-D) = 0) :
    derivWithin (pmlMode 1 σ_pml (Real.sqrt (ξ ^ 2 + η) : ℂ) A B) (Set.Icc (-D) 0) 0 =
      pmlDirichletDtNSymbol (Real.sqrt (ξ ^ 2 + η) : ℂ)
        (pmlDiffusionFactor D γ (Real.sqrt (ξ ^ 2 + η) : ℂ)) * g := by
  have hexp := pmlDiffusion_exp_eq (s := (Real.sqrt (ξ ^ 2 + η) : ℂ)) hint
  rw [← hexp]
  exact pmlDirichlet_derivWithin_zero hD hcont hσ0 hv0 hvD
    (hexp.symm ▸ one_sub_pmlDiffusionFactor_ne_zero hD hγ hη)

/-- Neumann-terminated diffusion PML DtN map on `[-D, 0]`. -/
theorem pmlDiffusionNeumann_derivWithin_zero {D γ ξ η : ℝ} {σ_pml : ℝ → ℂ} {A B g : ℂ}
    (hD : 0 < D) (hη : 0 < η) (hcont : ContinuousOn σ_pml (Set.Icc 0 D)) (hσ0 : σ_pml 0 = 0)
    (hσD : 1 + 1 * σ_pml D ≠ 0) (hint : ∫ t in (0 : ℝ)..D, σ_pml t = (D : ℂ) * (γ : ℂ) / 2)
    (hv0 : pmlMode 1 σ_pml (Real.sqrt (ξ ^ 2 + η) : ℂ) A B 0 = g)
    (hvD' : derivWithin (pmlMode 1 σ_pml (Real.sqrt (ξ ^ 2 + η) : ℂ) A B)
      (Set.Icc (-D) 0) (-D) = 0) :
    derivWithin (pmlMode 1 σ_pml (Real.sqrt (ξ ^ 2 + η) : ℂ) A B) (Set.Icc (-D) 0) 0 =
      pmlNeumannDtNSymbol (Real.sqrt (ξ ^ 2 + η) : ℂ)
        (pmlDiffusionFactor D γ (Real.sqrt (ξ ^ 2 + η) : ℂ)) * g := by
  have hs : ((Real.sqrt (ξ ^ 2 + η) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0 < ξ ^ 2 + η)).ne'
  have hexp := pmlDiffusion_exp_eq (s := (Real.sqrt (ξ ^ 2 + η) : ℂ)) hint
  rw [← hexp]
  exact pmlNeumann_derivWithin_zero hD hcont hσ0 hσD hs hv0 hvD'
    (hexp.symm ▸ one_add_pmlDiffusionFactor_ne_zero D γ ξ η)

/-- Exact reflection coefficient for the Dirichlet-terminated diffusion PML symbol (`R = +E`). -/
theorem pmlDiffusionDirichlet_reflection {D γ ξ η : ℝ} (hD : 0 < D) (hγ : 0 < γ) (hη : 0 < η) :
    let s : ℂ := (Real.sqrt (ξ ^ 2 + η) : ℂ); let E : ℂ := pmlDiffusionFactor D γ s
    (pmlDirichletDtNSymbol s E - s) / (pmlDirichletDtNSymbol s E + s) = E := by
  have hs : ((Real.sqrt (ξ ^ 2 + η) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0 < ξ ^ 2 + η)).ne'
  exact pmlDirichletDtNSymbol_reflection hs (one_sub_pmlDiffusionFactor_ne_zero hD hγ hη)

/-- Exact reflection coefficient for the Neumann-terminated diffusion PML symbol (`R = -E`). -/
theorem pmlDiffusionNeumann_reflection {D γ ξ η : ℝ} (hη : 0 < η) :
    let s : ℂ := (Real.sqrt (ξ ^ 2 + η) : ℂ); let E : ℂ := pmlDiffusionFactor D γ s
    (pmlNeumannDtNSymbol s E - s) / (pmlNeumannDtNSymbol s E + s) = -E := by
  have hs : ((Real.sqrt (ξ ^ 2 + η) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0 < ξ ^ 2 + η)).ne'
  exact pmlNeumannDtNSymbol_reflection hs (one_add_pmlDiffusionFactor_ne_zero D γ ξ η)

/-- Dirichlet-terminated free-space wave PML DtN map on `[-D, 0]`. -/
theorem pmlWaveDirichlet_derivWithin_zero {D γ : ℝ} {ξ η : ℂ} {σ_pml : ℝ → ℂ} {A B g : ℂ}
    (hD : 0 < D) (hcont : ContinuousOn σ_pml (Set.Icc 0 D)) (hσ0 : σ_pml 0 = 0)
    (hint : ∫ t in (0 : ℝ)..D, σ_pml t = (D : ℂ) * (γ : ℂ) / 2)
    (hv0 : pmlMode (-Complex.I) σ_pml (Complex.sqrt (ξ ^ 2 + η)) A B 0 = g)
    (hvD : pmlMode (-Complex.I) σ_pml (Complex.sqrt (ξ ^ 2 + η)) A B (-D) = 0)
    (hE : 1 - pmlWaveFactor D γ (Complex.sqrt (ξ ^ 2 + η)) ≠ 0) :
    derivWithin (pmlMode (-Complex.I) σ_pml (Complex.sqrt (ξ ^ 2 + η)) A B) (Set.Icc (-D) 0) 0 =
      pmlDirichletDtNSymbol (Complex.sqrt (ξ ^ 2 + η))
        (pmlWaveFactor D γ (Complex.sqrt (ξ ^ 2 + η))) * g := by
  have hexp := pmlWave_exp_eq (s := Complex.sqrt (ξ ^ 2 + η)) hint
  rw [← hexp] at hE ⊢; exact pmlDirichlet_derivWithin_zero hD hcont hσ0 hv0 hvD hE

/-- Neumann-terminated free-space wave PML DtN map on `[-D, 0]`. -/
theorem pmlWaveNeumann_derivWithin_zero {D γ : ℝ} {ξ η : ℂ} {σ_pml : ℝ → ℂ} {A B g : ℂ}
    (hD : 0 < D) (hcont : ContinuousOn σ_pml (Set.Icc 0 D)) (hσ0 : σ_pml 0 = 0)
    (hσD : 1 + -Complex.I * σ_pml D ≠ 0) (hs : Complex.sqrt (ξ ^ 2 + η) ≠ 0)
    (hint : ∫ t in (0 : ℝ)..D, σ_pml t = (D : ℂ) * (γ : ℂ) / 2)
    (hv0 : pmlMode (-Complex.I) σ_pml (Complex.sqrt (ξ ^ 2 + η)) A B 0 = g)
    (hvD' : derivWithin (pmlMode (-Complex.I) σ_pml (Complex.sqrt (ξ ^ 2 + η)) A B)
      (Set.Icc (-D) 0) (-D) = 0)
    (hE : 1 + pmlWaveFactor D γ (Complex.sqrt (ξ ^ 2 + η)) ≠ 0) :
    derivWithin (pmlMode (-Complex.I) σ_pml (Complex.sqrt (ξ ^ 2 + η)) A B) (Set.Icc (-D) 0) 0 =
      pmlNeumannDtNSymbol (Complex.sqrt (ξ ^ 2 + η))
        (pmlWaveFactor D γ (Complex.sqrt (ξ ^ 2 + η))) * g := by
  have hexp := pmlWave_exp_eq (s := Complex.sqrt (ξ ^ 2 + η)) hint
  rw [← hexp] at hE ⊢; exact pmlNeumann_derivWithin_zero hD hcont hσ0 hσD hs hv0 hvD' hE

/-- Exact reflection coefficient (`R = +E`) for the Dirichlet-terminated wave PML symbol. -/
theorem pmlWaveDirichlet_reflection {D γ : ℝ} {ξ η : ℂ} (hs : Complex.sqrt (ξ ^ 2 + η) ≠ 0)
    (hE : 1 - pmlWaveFactor D γ (Complex.sqrt (ξ ^ 2 + η)) ≠ 0) :
    let s := Complex.sqrt (ξ ^ 2 + η); let E := pmlWaveFactor D γ s
    (pmlDirichletDtNSymbol s E - s) / (pmlDirichletDtNSymbol s E + s) = E :=
  pmlDirichletDtNSymbol_reflection hs hE

/-- Exact reflection coefficient (`R = -E`) for the Neumann-terminated wave PML symbol. -/
theorem pmlWaveNeumann_reflection {D γ : ℝ} {ξ η : ℂ} (hs : Complex.sqrt (ξ ^ 2 + η) ≠ 0)
    (hE : 1 + pmlWaveFactor D γ (Complex.sqrt (ξ ^ 2 + η)) ≠ 0) :
    let s := Complex.sqrt (ξ ^ 2 + η); let E := pmlWaveFactor D γ s
    (pmlNeumannDtNSymbol s E - s) / (pmlNeumannDtNSymbol s E + s) = -E :=
  pmlNeumannDtNSymbol_reflection hs hE

/-- Single-inclusion layered velocity region `(X/3, 2X/3) × (0, 1)`. -/
noncomputable def vel1Region (X : ℝ) : Set (ℝ × ℝ) :=
  Set.Ioo (X / 3) (2 * X / 3) ×ˢ Set.Ioo (0 : ℝ) 1
theorem vel1Region_def (X : ℝ) :
    vel1Region X = Set.Ioo (X / 3) (2 * X / 3) ×ˢ Set.Ioo (0 : ℝ) 1 := rfl
@[simp, grind =] theorem mem_vel1Region_iff (X : ℝ) (p : ℝ × ℝ) :
    p ∈ vel1Region X ↔ (X / 3 < p.1 ∧ p.1 < 2 * X / 3) ∧ (0 < p.2 ∧ p.2 < 1) := Iff.rfl

/-- Two-inclusion layered velocity region `((X/6, X/3) ∪ (2X/3, 5X/6)) × (0, 1)`. -/
noncomputable def vel2Region (X : ℝ) : Set (ℝ × ℝ) :=
  (Set.Ioo (X / 6) (X / 3) ∪ Set.Ioo (2 * X / 3) (5 * X / 6)) ×ˢ Set.Ioo (0 : ℝ) 1
theorem vel2Region_def (X : ℝ) : vel2Region X =
    (Set.Ioo (X / 6) (X / 3) ∪ Set.Ioo (2 * X / 3) (5 * X / 6)) ×ˢ Set.Ioo (0 : ℝ) 1 := rfl
@[simp, grind =] theorem mem_vel2Region_iff (X : ℝ) (p : ℝ × ℝ) : p ∈ vel2Region X ↔
    ((X / 6 < p.1 ∧ p.1 < X / 3) ∨ (2 * X / 3 < p.1 ∧ p.1 < 5 * X / 6)) ∧
      (0 < p.2 ∧ p.2 < 1) := Iff.rfl

/-- General `l`-inclusion layered velocity region with strip width `W = X / (2l + 1)` occupying
`((2k - 1) W, 2k W) × (0, 1)` for `k = 1, ..., l`. -/
noncomputable def vellRegion (l : ℕ) (X : ℝ) : Set (ℝ × ℝ) :=
  (⋃ k ∈ Finset.Icc 1 l, Set.Ioo (((2 * k - 1 : ℕ) : ℝ) * (X / (2 * (l : ℝ) + 1)))
    (((2 * k : ℕ) : ℝ) * (X / (2 * (l : ℝ) + 1)))) ×ˢ Set.Ioo (0 : ℝ) 1
theorem vellRegion_def (l : ℕ) (X : ℝ) : vellRegion l X =
    (⋃ k ∈ Finset.Icc 1 l, Set.Ioo (((2 * k - 1 : ℕ) : ℝ) * (X / (2 * (l : ℝ) + 1)))
      (((2 * k : ℕ) : ℝ) * (X / (2 * (l : ℝ) + 1)))) ×ˢ Set.Ioo (0 : ℝ) 1 := rfl

/-- Single-inclusion layered wave velocity model (`v₁` on `vel1Region X`, `1` outside). -/
noncomputable def vel1 (X v₁ : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 + Set.indicator (vel1Region X) (fun _ ↦ v₁ - 1) p
theorem vel1_def (X v₁ : ℝ) (p : ℝ × ℝ) :
    vel1 X v₁ p = 1 + Set.indicator (vel1Region X) (fun _ ↦ v₁ - 1) p := rfl
@[simp, grind =] theorem vel1_of_mem {X v₁ : ℝ} {p : ℝ × ℝ} (hp : p ∈ vel1Region X) :
    vel1 X v₁ p = v₁ := by simp [vel1_def, Set.indicator_of_mem hp]
@[simp, grind =] theorem vel1_of_notMem {X v₁ : ℝ} {p : ℝ × ℝ} (hp : p ∉ vel1Region X) :
    vel1 X v₁ p = 1 := by simp [vel1_def, Set.indicator_of_notMem hp]

/-- Two-inclusion layered wave velocity model (`v₁` on `vel2Region X`, `1` outside). -/
noncomputable def vel2 (X v₁ : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 + Set.indicator (vel2Region X) (fun _ ↦ v₁ - 1) p
theorem vel2_def (X v₁ : ℝ) (p : ℝ × ℝ) :
    vel2 X v₁ p = 1 + Set.indicator (vel2Region X) (fun _ ↦ v₁ - 1) p := rfl
@[simp, grind =] theorem vel2_of_mem {X v₁ : ℝ} {p : ℝ × ℝ} (hp : p ∈ vel2Region X) :
    vel2 X v₁ p = v₁ := by simp [vel2_def, Set.indicator_of_mem hp]
@[simp, grind =] theorem vel2_of_notMem {X v₁ : ℝ} {p : ℝ × ℝ} (hp : p ∉ vel2Region X) :
    vel2 X v₁ p = 1 := by simp [vel2_def, Set.indicator_of_notMem hp]

/-- General `l`-inclusion layered wave velocity model (`v₁` on `vellRegion l X`, `1` outside). -/
noncomputable def vell (l : ℕ) (X v₁ : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 + Set.indicator (vellRegion l X) (fun _ ↦ v₁ - 1) p
theorem vell_def (l : ℕ) (X v₁ : ℝ) (p : ℝ × ℝ) :
    vell l X v₁ p = 1 + Set.indicator (vellRegion l X) (fun _ ↦ v₁ - 1) p := rfl
@[simp, grind =] theorem vell_of_mem {l : ℕ} {X v₁ : ℝ} {p : ℝ × ℝ} (hp : p ∈ vellRegion l X) :
    vell l X v₁ p = v₁ := by simp [vell_def, Set.indicator_of_mem hp]
@[simp, grind =] theorem vell_of_notMem {l : ℕ} {X v₁ : ℝ} {p : ℝ × ℝ} (hp : p ∉ vellRegion l X) :
    vell l X v₁ p = 1 := by simp [vell_def, Set.indicator_of_notMem hp]

/-- Layered-medium wave Helmholtz coefficient `η(p) = -ω^2 / v(p)^2`. -/
noncomputable def layeredEta (ω : ℝ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := -(ω ^ 2) / (v p) ^ 2
theorem layeredEta_def (ω : ℝ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    layeredEta ω v p = -(ω ^ 2) / (v p) ^ 2 := rfl

/-- The `l = 1` inclusion region coincides identically with `vel1Region`. -/
theorem vellRegion_one_eq_vel1Region (X : ℝ) : vellRegion 1 X = vel1Region X := by
  ext ⟨x, y⟩
  simp only [vellRegion_def, vel1Region_def, Set.mem_prod, Set.mem_iUnion, Finset.mem_Icc,
    Set.mem_Ioo]
  constructor
  · rintro ⟨⟨k, ⟨hk1, hk2⟩, hlo, hhi⟩, hy⟩
    have hk : k = 1 := le_antisymm hk2 hk1; subst hk; refine ⟨⟨?_, ?_⟩, hy⟩ <;> linarith
  · rintro ⟨⟨hlo, hhi⟩, hy⟩; refine ⟨⟨1, ⟨le_rfl, le_rfl⟩, ?_, ?_⟩, hy⟩ <;> linarith

/-- The `l = 1` general layered velocity model coincides identically with `vel1`. -/
theorem vell_one_eq_vel1 : vell 1 = vel1 := by
  ext X v₁ p; rw [vell_def, vel1_def, vellRegion_one_eq_vel1Region]

end PMLAndLayered

/-! ### 4. Concrete `[Nontrivial]` Positive Witnesses -/

section Witnesses

open scoped ComplexOrder Matrix.Norms.Operator

/-- Positive `[Nontrivial]` witness for `N = 3` (`Fin 2`) strip matrices over `ℚ` and for the
$L^\infty$ operator `RingNorm` satisfying `ν 1 = 1`. -/
theorem exists_stripSchwarz_nontrivial_witness :
    (∃ a b c d : Fin (3 - 1) → ℚ,
      stripSubdiagA a ≠ 0 ∧ stripSubdiagA a ^ 2 = 0 ∧
      (1 - stripSubdiagA a)⁻¹ = 1 + stripSubdiagA a ∧
      spectrum ℚ (Matrix.crossSweepSchwarzMatrix (stripSubdiagA a) (stripDiagB b)
        (stripSuperdiagC c) (stripDiagD d) ^ 2) =
      spectrum ℚ (Matrix.doubleSweepSchwarzMatrix (stripSubdiagA a) (stripDiagB b)
        (stripSuperdiagC c) (stripDiagD d))) ∧
    ∃ ν : RingNorm (Matrix (Fin (3 - 1) ⊕ Fin (3 - 1)) (Fin (3 - 1) ⊕ Fin (3 - 1)) ℂ),
      ν 1 = 1 := by
  refine ⟨?_, NormedRing.toRingNorm _, by simp⟩
  let a : Fin (3 - 1) → ℚ := fun _ ↦ 1 / 2; let b : Fin (3 - 1) → ℚ := fun _ ↦ 1 / 4
  refine ⟨a, b, a, b, ?_, stripSubdiagA_pow_eq_zero a, ?_, spectrum_stripCrossSweep_sq a b a b⟩
  · intro h0
    have h10 := congr_fun (congr_fun h0 ⟨1, by decide⟩) ⟨0, by decide⟩
    simp [stripSubdiagA_apply, a] at h10
  · simpa [Finset.sum_range_succ] using inv_one_sub_stripSubdiagA a

/-- Positive `[Nontrivial]` witness for the symmetric Toeplitz symbol matrix at `μ = 0` with
`a = 1/2`, `b = d = 1/4`, exhibiting two distinct eigenvalues `3/4` and `1/4`. -/
theorem exists_toeplitz_distinct_eigenvalues_witness :
    toeplitzEigenvaluePlus (1 / 2) (1 / 4) (1 / 4) 0 = (3 / 4 : ℂ) ∧
    toeplitzEigenvalueMinus (1 / 2) (1 / 4) (1 / 4) 0 = (1 / 4 : ℂ) ∧
    toeplitzEigenvaluePlus (1 / 2) (1 / 4) (1 / 4) 0 ≠
      toeplitzEigenvalueMinus (1 / 2) (1 / 4) (1 / 4) 0 := by
  have hsqrt : Complex.sqrt ((1 / 4 : ℂ) * (1 / 4 : ℂ)) = (1 / 4 : ℂ) := by
    have hnn : (0 : ℂ) ≤ ((1 / 16 : ℝ) : ℂ) := by exact_mod_cast (show (0 : ℝ) ≤ 1 / 16 by norm_num)
    rw [show (1 / 4 : ℂ) * (1 / 4 : ℂ) = ((1 / 16 : ℝ) : ℂ) by push_cast; norm_num,
      Complex.sqrt_of_nonneg hnn, Complex.ofReal_re,
      show Real.sqrt (1 / 16 : ℝ) = 1 / 4 by
        rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    push_cast; rfl
  have hp : toeplitzEigenvaluePlus (1 / 2) (1 / 4) (1 / 4) 0 = (3 / 4 : ℂ) := by
    rw [toeplitzEigenvaluePlus_def]
    simp only [mul_zero, Real.cos_zero, Complex.ofReal_one, mul_one, Real.sin_zero,
      Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, hsqrt]; norm_num
  have hm : toeplitzEigenvalueMinus (1 / 2) (1 / 4) (1 / 4) 0 = (1 / 4 : ℂ) := by
    rw [toeplitzEigenvalueMinus_def]
    simp only [mul_zero, Real.cos_zero, Complex.ofReal_one, mul_one, Real.sin_zero,
      Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, hsqrt]; norm_num
  exact ⟨hp, hm, by rw [hp, hm]; norm_num⟩


end Witnesses

end Papers.arxiv_2207_09791
