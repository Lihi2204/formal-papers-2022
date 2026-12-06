module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "The Muirhead-Rado
   inequality, 2: Symmetric means and inequalities", arXiv:2201.01270,
   https://arxiv.org/abs/2201.01270. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Symmetric Means of Functions of `n` Variables

This module formalizes the theory of symmetric means of real-valued functions of `n` variables,
monomial symmetric means over arbitrary subgroups of the symmetric group `S_n`, permutation
linear maps and permutation matrices `P_σ`, and the arithmetic-geometric mean specialization in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_01270.permActVec`, `Papers.arxiv_2201_01270.permActLinearMap`,
  `Papers.arxiv_2201_01270.permActMatrix`: left action `(σ x)_i = x_{σ⁻¹(i)}` of
  `Equiv.Perm (Fin n)` on `Fin n → ℝ`, its `ℝ`-linear map sending `e_j` to `e_{σ(j)}`, and its
  doubly stochastic permutation matrix `P_σ` with `(P_σ)_{i,j} = δ_{i, σ(j)}` and
  `P_σ P_τ = P_{σ τ}`.
* `Papers.arxiv_2201_01270.IsPermInvariant`, `Papers.arxiv_2201_01270.permActFunOn`,
  `Papers.arxiv_2201_01270.permActFun`: `S_n`-invariant domains `Ω ⊆ ℝ^n` and the induced left
  action `(σ f)(x) = f(σ⁻¹ x) = f(x ∘ σ)` on functions.
* `Papers.arxiv_2201_01270.symMeanOn`, `Papers.arxiv_2201_01270.symMean`,
  `Papers.arxiv_2201_01270.natCard_subgroup_pos`,
  `Papers.arxiv_2201_01270.symMeanOn_permActFunOn`,
  `Papers.arxiv_2201_01270.symMean_permActFun`: `G`-symmetric means `[f]_G` for arbitrary
  subgroups `G ≤ S_n` and `G`-invariance `[τ f]_G = [f]_G` for `τ ∈ G`.
* `Papers.arxiv_2201_01270.nonnegOctant`, `Papers.arxiv_2201_01270.posOctant`,
  `Papers.arxiv_2201_01270.IsNonconstantVec`, `Papers.arxiv_2201_01270.monomialFun`,
  `Papers.arxiv_2201_01270.symMeanMonomial`: nonnegative and positive octants, nonconstant
  vectors, monomial functions `x^a = ∏_i x_i^{a_i}`, and monomial `G`-symmetric means `[x^a]_G`
  together with variable-permuted and exponent-permuted sum representations and evaluation on
  constant positive vectors (`symMeanMonomial_const`).
* `Papers.arxiv_2201_01270.card_perm_apply_eq`,
  `Papers.arxiv_2201_01270.symMeanMonomial_top_single`,
  `Papers.arxiv_2201_01270.symMeanMonomial_top_uniform`,
  `Papers.arxiv_2201_01270.symMeanMonomial_geom_lt_arith`: permutation fiber count `(n - 1)!`,
  specialization of `[x^{e_i}]_{S_n}` to the arithmetic mean and `[x^{j_n}]_{S_n}` to the
  geometric mean, and the strict arithmetic-geometric mean inequality on nonconstant positive
  vectors.

## Source correspondence

Read against Melvyn B. Nathanson, *The Muirhead-Rado inequality, 2: Symmetric means and
inequalities*, `arXiv:2201.01270` (`main.tex`):

* Section 2 (`main.tex` lines 353–367) and Section 4 (`main.tex` lines 1269–1308):
  `permActVec`, `permActLinearMap`, `permActLinearMap_single`, `permActMatrix`,
  `permActMatrix_apply`, `permActMatrix_mul`, `permActMatrix_mulVec`,
  `permActMatrix_mem_doublyStochastic`, `permActVec_finRotate3`, `permActMatrix_finRotate3`.
* Section 2, Equation (4) (, `main.tex` lines 369–396):
  `IsPermInvariant`, `permActFunOn`, `permActFun`, `permActFun_apply_comp`,
  `permActFunOn_mul`, `permActFun_mul`.
* Section 2, `G`-symmetric means and Lemma 1 (,
  `main.tex` lines 398–438): `symMeanOn`, `symMean`, `natCard_subgroup_pos`,
  `symMean_eq_finsum_inv`, `symMean_eq_finsum_act`, `symMean_eq_finsum_comp`,
  `symMean_eq_sum_fintype`, `symMean_top_apply`, `symMeanOn_permActFunOn`, `symMean_permActFun`.
* Section 2, octants, monomials, Equation (5), examples, and
  arithmetic-geometric mean special cases (`main.tex` lines 444–604): `nonnegOctant`,
  `posOctant`, `IsNonconstantVec`, `monomialFun`, `symMeanMonomial`,
  `symMeanMonomial_eq_finsum`, `symMeanMonomial_eq_finsum_inv_exp`,
  `symMeanMonomial_eq_finsum_exp`, `symMeanMonomial_const`, `symMeanMonomial_fin2_top_apply`,
  `card_perm_apply_eq`, `symMeanMonomial_top_single`, `symMeanMonomial_top_uniform`,
  `symMeanMonomial_geom_lt_arith`.

## Formalization Notes

None.
-/

public section

open Finset Function
open scoped Matrix

namespace Papers.arxiv_2201_01270

/-! ### 1. Permutation action on vectors and permutation matrices -/

/-- The left action of a permutation `σ : Equiv.Perm (Fin n)` on a vector `x : Fin n → ℝ`,
given in coordinates by `(σ x)_i = x_{σ⁻¹(i)}`. -/
def permActVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ x (σ⁻¹ i)

/-- Unfolding equation for `permActVec`. -/
theorem permActVec_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    permActVec σ x = fun i ↦ x (σ⁻¹ i) := by
  rfl

/-- Coordinate evaluation of `permActVec`: `(permActVec σ x) i = x (σ⁻¹ i)`. -/
@[simp, grind =]
theorem permActVec_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    permActVec σ x i = x (σ⁻¹ i) := by
  rfl

/-- The identity permutation acts trivially on `Fin n → ℝ`. -/
@[simp]
theorem permActVec_one {n : ℕ} (x : Fin n → ℝ) : permActVec 1 x = x := by
  ext i
  simp

/-- Multiplication compatibility for `permActVec`: `(σ * τ) x = σ (τ x)`. -/
theorem permActVec_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    permActVec (σ * τ) x = permActVec σ (permActVec τ x) := by
  ext i
  simp [mul_inv_rev]

/-- Coordinate evaluation of `permActVec` at an inverse permutation `σ⁻¹`. -/
theorem permActVec_inv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    permActVec σ⁻¹ x i = x (σ i) := by
  simp

/-- Acting on `x` by `σ⁻¹` agrees with precomposition `x ∘ σ`. -/
theorem permActVec_inv_eq_comp {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    permActVec σ⁻¹ x = x ∘ σ := by
  ext i
  simp

/-- Acting on `x` by `σ` agrees with precomposition `x ∘ ⇑σ⁻¹`. -/
theorem permActVec_eq_comp_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    permActVec σ x = x ∘ ⇑(σ⁻¹) := by
  rfl

/-- Decreasing rearrangement `TauCeti.decSort` is invariant under `permActVec`. -/
@[simp]
theorem decSort_permActVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    TauCeti.decSort (permActVec σ x) = TauCeti.decSort x := by
  rw [permActVec_eq_comp_inv, TauCeti.decSort_comp_perm]

/-- Increasing rearrangement `TauCeti.incSort` is invariant under `permActVec`. -/
@[simp]
theorem incSort_permActVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    TauCeti.incSort (permActVec σ x) = TauCeti.incSort x := by
  rw [permActVec_eq_comp_inv, TauCeti.incSort_comp_perm]

/-- Summing the coordinates of `permActVec σ x` preserves the coordinate sum of `x`. -/
theorem sum_permActVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    ∑ i, permActVec σ x i = ∑ i, x i :=
  Equiv.sum_comp σ⁻¹ x

/-- Multiplying the coordinates of `permActVec σ x` preserves the coordinate product of `x`. -/
theorem prod_permActVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    ∏ i, permActVec σ x i = ∏ i, x i :=
  Equiv.prod_comp σ⁻¹ x

/-- The `ℝ`-linear endomorphism of `Fin n → ℝ` induced by `permActVec σ`. -/
def permActLinearMap {n : ℕ} (σ : Equiv.Perm (Fin n)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := permActVec σ
  map_add' x y := by
    ext i
    simp
  map_smul' c x := by
    ext i
    simp

/-- Evaluating `permActLinearMap σ` on a vector `x` equals `permActVec σ x`. -/
@[simp, grind =]
theorem permActLinearMap_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    permActLinearMap σ x = permActVec σ x := by
  rfl

/-- `permActLinearMap σ` sends the `j`-th standard basis vector `Pi.single j 1` to
`Pi.single (σ j) 1`. -/
theorem permActLinearMap_single {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    permActLinearMap σ (Pi.single j 1) = Pi.single (σ j) 1 := by
  ext i
  simp only [permActLinearMap_apply, permActVec_apply, Pi.single_apply, Equiv.Perm.inv_def,
    Equiv.symm_apply_eq]

/-- Composition of `permActLinearMap` respects permutation multiplication. -/
theorem permActLinearMap_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permActLinearMap σ ∘ₗ permActLinearMap τ = permActLinearMap (σ * τ) := by
  apply LinearMap.ext
  intro x
  simp [permActVec_mul]

/-- The permutation matrix `P_σ` representing `permActLinearMap σ` in the standard basis,
defined as `(σ⁻¹).permMatrix ℝ` so that `(P_σ)_{i, j} = δ_{i, σ(j)}`. -/
def permActMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (σ⁻¹).permMatrix ℝ

/-- Unfolding equation for `permActMatrix`. -/
theorem permActMatrix_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permActMatrix σ = (σ⁻¹).permMatrix ℝ := by
  rfl

/-- Entrywise Kronecker-delta formula for `permActMatrix`: `(P_σ)_{i, j} = 1` if `i = σ j` and `0`
otherwise. -/
theorem permActMatrix_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permActMatrix σ i j = if i = σ j then 1 else 0 := by
  simp [permActMatrix_def, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.Perm.inv_def,
    Equiv.symm_apply_eq]

/-- The permutation matrix of the identity permutation is the identity matrix. -/
@[simp]
theorem permActMatrix_one {n : ℕ} : permActMatrix (1 : Equiv.Perm (Fin n)) = 1 := by
  simp [permActMatrix_def]

/-- Matrix multiplication of `permActMatrix` is covariant: `P_σ * P_τ = P_{σ * τ}`. -/
theorem permActMatrix_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permActMatrix σ * permActMatrix τ = permActMatrix (σ * τ) := by
  rw [permActMatrix_def, permActMatrix_def, permActMatrix_def, mul_inv_rev, Matrix.permMatrix_mul]

/-- Matrix-vector multiplication by `permActMatrix σ` agrees with `permActVec σ`. -/
@[simp]
theorem permActMatrix_mulVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    permActMatrix σ *ᵥ x = permActVec σ x := by
  rw [permActMatrix_def, Matrix.permMatrix_mulVec, permActVec_eq_comp_inv]

/-- Every permutation matrix `permActMatrix σ` is doubly stochastic. -/
theorem permActMatrix_mem_doublyStochastic {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permActMatrix σ ∈ doublyStochastic ℝ (Fin n) := by
  rw [permActMatrix_def]
  exact permMatrix_mem_doublyStochastic

/-- Action of the `3`-cycle `finRotate 3` (`0 ↦ 1 ↦ 2 ↦ 0`) on `![x₁, x₂, x₃]`, yielding
`![x₃, x₁, x₂]`. -/
theorem permActVec_finRotate3 (x₁ x₂ x₃ : ℝ) :
    permActVec (finRotate 3) ![x₁, x₂, x₃] = ![x₃, x₁, x₂] := by
  ext i
  fin_cases i <;> decide_cbv

/-- Explicit `3 × 3` matrix of the `3`-cycle `finRotate 3` (`0 ↦ 1 ↦ 2 ↦ 0`). -/
theorem permActMatrix_finRotate3 :
    permActMatrix (finRotate 3) = Matrix.of ![![(0 : ℝ), 0, 1], ![1, 0, 0], ![0, 1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [permActMatrix_apply, finRotate_apply]

/-! ### 2. Permutation-invariant domains and left action on functions -/

/-- A subset `Ω ⊆ Fin n → ℝ` is closed under the action of `Equiv.Perm (Fin n)` if
`x ∈ Ω` implies `permActVec σ x ∈ Ω` for every permutation `σ`. -/
@[expose]
def IsPermInvariant {n : ℕ} (Ω : Set (Fin n → ℝ)) : Prop :=
  ∀ ⦃x⦄, x ∈ Ω → ∀ σ : Equiv.Perm (Fin n), permActVec σ x ∈ Ω

/-- Unfolding equation for `IsPermInvariant`. -/
theorem isPermInvariant_def {n : ℕ} (Ω : Set (Fin n → ℝ)) :
    IsPermInvariant Ω = ∀ ⦃x⦄, x ∈ Ω → ∀ σ : Equiv.Perm (Fin n), permActVec σ x ∈ Ω := by
  rfl

/-- Membership characterization of `IsPermInvariant`. -/
@[simp, grind =]
theorem isPermInvariant_iff {n : ℕ} {Ω : Set (Fin n → ℝ)} :
    IsPermInvariant Ω ↔ ∀ ⦃x⦄, x ∈ Ω → ∀ σ : Equiv.Perm (Fin n), permActVec σ x ∈ Ω := by
  rfl

/-- Left action `(σ f)(x) = f(σ⁻¹ x)` of `Equiv.Perm (Fin n)` on real-valued functions defined on a
permutation-invariant domain `Ω ⊆ Fin n → ℝ`. -/
def permActFunOn {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : IsPermInvariant Ω)
    (σ : Equiv.Perm (Fin n)) (f : Ω → ℝ) : Ω → ℝ :=
  fun x ↦ f ⟨permActVec σ⁻¹ x.1, hΩ x.2 σ⁻¹⟩

/-- Left action `(σ f)(x) = f(σ⁻¹ x)` of `Equiv.Perm (Fin n)` on functions `(Fin n → ℝ) → ℝ`. -/
def permActFun {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  fun x ↦ f (permActVec σ⁻¹ x)

/-- Unfolding equation for `permActFunOn`. -/
theorem permActFunOn_def {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : IsPermInvariant Ω)
    (σ : Equiv.Perm (Fin n)) (f : Ω → ℝ) :
    permActFunOn hΩ σ f = fun x ↦ f ⟨permActVec σ⁻¹ x.1, hΩ x.2 σ⁻¹⟩ := by
  rfl

/-- Unfolding equation for `permActFun`. -/
theorem permActFun_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : (Fin n → ℝ) → ℝ) :
    permActFun σ f = fun x ↦ f (permActVec σ⁻¹ x) := by
  rfl

/-- Pointwise evaluation of `permActFunOn`. -/
@[simp, grind =]
theorem permActFunOn_apply {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : IsPermInvariant Ω)
    (σ : Equiv.Perm (Fin n)) (f : Ω → ℝ) (x : Ω) :
    permActFunOn hΩ σ f x = f ⟨permActVec σ⁻¹ x.1, hΩ x.2 σ⁻¹⟩ := by
  rfl

/-- Pointwise evaluation of `permActFun`. -/
@[simp, grind =]
theorem permActFun_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : permActFun σ f x = f (permActVec σ⁻¹ x) := by
  rfl

/-- Coordinatewise composition formula `(σ f)(x) = f(x ∘ σ)` for `permActFun`. -/
theorem permActFun_apply_comp {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : permActFun σ f x = f (x ∘ σ) := by
  rw [permActFun_apply, permActVec_inv_eq_comp]

/-- The identity permutation acts trivially via `permActFunOn`. -/
@[simp]
theorem permActFunOn_one {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : IsPermInvariant Ω) (f : Ω → ℝ) :
    permActFunOn hΩ 1 f = f := by
  ext x
  simp

/-- The identity permutation acts trivially via `permActFun`. -/
@[simp]
theorem permActFun_one {n : ℕ} (f : (Fin n → ℝ) → ℝ) : permActFun 1 f = f := by
  ext x
  simp

/-- Group-action associativity `(τ * σ) f = τ (σ f)` for `permActFunOn` on `Ω → ℝ`. -/
theorem permActFunOn_mul {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : IsPermInvariant Ω)
    (τ σ : Equiv.Perm (Fin n)) (f : Ω → ℝ) :
    permActFunOn hΩ (τ * σ) f = permActFunOn hΩ τ (permActFunOn hΩ σ f) := by
  ext x
  simp only [permActFunOn_apply]
  congr 1

/-- Group-action associativity `(τ * σ) f = τ (σ f)` for `permActFun` on `(Fin n → ℝ) → ℝ`. -/
theorem permActFun_mul {n : ℕ} (τ σ : Equiv.Perm (Fin n)) (f : (Fin n → ℝ) → ℝ) :
    permActFun (τ * σ) f = permActFun τ (permActFun σ f) := by
  ext x
  simp [mul_inv_rev, ← permActVec_mul]

/-! ### 3. `G`-symmetric means and subgroup invariance -/

/-- The `G`-symmetric mean `[f]_G` of a function `f : Ω → ℝ` on a permutation-invariant domain `Ω`
with respect to a subgroup `G` of `Equiv.Perm (Fin n)`. -/
noncomputable def symMeanOn {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : IsPermInvariant Ω)
    (G : Subgroup (Equiv.Perm (Fin n))) (f : Ω → ℝ) : Ω → ℝ :=
  fun x ↦ (Nat.card G : ℝ)⁻¹ * ∑ᶠ σ : G, permActFunOn hΩ (σ : Equiv.Perm (Fin n)) f x

/-- The `G`-symmetric mean `[f]_G` of a function `f : (Fin n → ℝ) → ℝ` with respect to a subgroup
`G` of `Equiv.Perm (Fin n)`. -/
noncomputable def symMean {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (f : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  fun x ↦ (Nat.card G : ℝ)⁻¹ * ∑ᶠ σ : G, permActFun (σ : Equiv.Perm (Fin n)) f x

/-- Every subgroup `G` of `Equiv.Perm (Fin n)` has strictly positive real cardinality `|G| > 0`. -/
theorem natCard_subgroup_pos {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) :
    0 < (Nat.card G : ℝ) :=
  Nat.cast_pos.mpr Nat.card_pos

/-- Unfolding equation for `symMeanOn`. -/
theorem symMeanOn_def {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : IsPermInvariant Ω)
    (G : Subgroup (Equiv.Perm (Fin n))) (f : Ω → ℝ) :
    symMeanOn hΩ G f =
      fun x ↦ (Nat.card G : ℝ)⁻¹ * ∑ᶠ σ : G, permActFunOn hΩ (σ : Equiv.Perm (Fin n)) f x := by
  rfl

/-- Unfolding equation for `symMean`. -/
theorem symMean_def {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (f : (Fin n → ℝ) → ℝ) :
    symMean G f =
      fun x ↦ (Nat.card G : ℝ)⁻¹ * ∑ᶠ σ : G, permActFun (σ : Equiv.Perm (Fin n)) f x := by
  rfl

/-- Pointwise evaluation of `symMeanOn`. -/
@[simp, grind =]
theorem symMeanOn_apply {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : IsPermInvariant Ω)
    (G : Subgroup (Equiv.Perm (Fin n))) (f : Ω → ℝ) (x : Ω) :
    symMeanOn hΩ G f x =
      (Nat.card G : ℝ)⁻¹ * ∑ᶠ σ : G, permActFunOn hΩ (σ : Equiv.Perm (Fin n)) f x := by
  rfl

/-- Pointwise evaluation of `symMean`. -/
@[simp, grind =]
theorem symMean_apply {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    symMean G f x =
      (Nat.card G : ℝ)⁻¹ * ∑ᶠ σ : G, permActFun (σ : Equiv.Perm (Fin n)) f x := by
  rfl

/-- Restricting `symMean G f` to an invariant domain `Ω` agrees with `symMeanOn hΩ G`. -/
theorem symMeanOn_comp_coe {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : IsPermInvariant Ω)
    (G : Subgroup (Equiv.Perm (Fin n))) (f : (Fin n → ℝ) → ℝ) (x : Ω) :
    symMeanOn hΩ G (fun y : Ω ↦ f y.1) x = symMean G f x.1 := by
  rfl

/-- Representation of `symMean G f x` as the average of `f (permActVec σ⁻¹ x)` over `σ ∈ G`. -/
theorem symMean_eq_finsum_inv {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    symMean G f x =
      (Nat.card G : ℝ)⁻¹ * ∑ᶠ σ : G, f (permActVec (σ : Equiv.Perm (Fin n))⁻¹ x) := by
  rfl

/-- Representation of `symMean G f x` as the average of `f (permActVec σ x)` over `σ ∈ G`, obtained
via the inversion bijection `σ ↦ σ⁻¹` on `G`. -/
theorem symMean_eq_finsum_act {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    symMean G f x =
      (Nat.card G : ℝ)⁻¹ * ∑ᶠ σ : G, f (permActVec (σ : Equiv.Perm (Fin n)) x) := by
  rw [symMean_eq_finsum_inv]
  congr 1
  rw [← finsum_comp_equiv (Equiv.inv G)]
  exact finsum_congr fun σ ↦ by simp

/-- Coordinatewise composition representation `[f]_G(x) = |G|⁻¹ ∑_{σ ∈ G} f(x ∘ σ)`. -/
theorem symMean_eq_finsum_comp {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    symMean G f x =
      (Nat.card G : ℝ)⁻¹ * ∑ᶠ σ : G, f (x ∘ (σ : Equiv.Perm (Fin n))) := by
  simp_rw [symMean_eq_finsum_inv, permActVec_inv_eq_comp]

/-- Finite-sum formula for `symMean G f x` when `G` carries a `Fintype` instance. -/
theorem symMean_eq_sum_fintype {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) [Fintype G]
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    symMean G f x =
      (Fintype.card G : ℝ)⁻¹ * ∑ σ : G, f (x ∘ (σ : Equiv.Perm (Fin n))) := by
  rw [symMean_eq_finsum_comp, Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]

/-- Finite-sum formula for `symMeanOn hΩ G f x` when `G` carries a `Fintype` instance. -/
theorem symMeanOn_eq_sum_fintype {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : IsPermInvariant Ω)
    (G : Subgroup (Equiv.Perm (Fin n))) [Fintype G] (f : Ω → ℝ) (x : Ω) :
    symMeanOn hΩ G f x =
      (Fintype.card G : ℝ)⁻¹ * ∑ σ : G, permActFunOn hΩ (σ : Equiv.Perm (Fin n)) f x := by
  rw [symMeanOn_apply, Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]

/-- Formula for the full `S_n`-symmetric mean `symMean ⊤ f x` as `(n!)⁻¹ ∑_{σ ∈ S_n} f(x ∘ σ)`. -/
theorem symMean_top_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    symMean ⊤ f x = (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), f (x ∘ σ) := by
  rw [symMean_eq_finsum_comp]
  have hcard : Nat.card (⊤ : Subgroup (Equiv.Perm (Fin n))) = n.factorial := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_fin]
  rw [hcard, ← finsum_comp_equiv Subgroup.topEquiv.symm.toEquiv, finsum_eq_sum_of_fintype]
  rfl

/-- Right-translation invariance `[τ f]_G = [f]_G` of `symMeanOn` for every `τ ∈ G` and every
function `f : Ω → ℝ` on a permutation-invariant domain `Ω`. -/
theorem symMeanOn_permActFunOn {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ : IsPermInvariant Ω)
    (G : Subgroup (Equiv.Perm (Fin n))) {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ G) (f : Ω → ℝ) :
    symMeanOn hΩ G (permActFunOn hΩ τ f) = symMeanOn hΩ G f := by
  ext x
  simp only [symMeanOn_apply]
  congr 1
  let τG : G := ⟨τ, hτ⟩
  have hstep : ∀ σ : G,
      permActFunOn hΩ (σ : Equiv.Perm (Fin n)) (permActFunOn hΩ τ f) x =
        permActFunOn hΩ ((Equiv.mulRight τG σ : G) : Equiv.Perm (Fin n)) f x := by
    intro σ
    change _ = permActFunOn hΩ ((σ * τG : G) : Equiv.Perm (Fin n)) f x
    rw [Subgroup.coe_mul, permActFunOn_mul]
  simp_rw [hstep]
  exact finsum_comp_equiv (Equiv.mulRight τG)
    (f := fun σ : G ↦ permActFunOn hΩ (σ : Equiv.Perm (Fin n)) f x)

/-- Right-translation invariance `[τ f]_G = [f]_G` of `symMean` for every `τ ∈ G` and every
function `f : (Fin n → ℝ) → ℝ`. -/
theorem symMean_permActFun {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ G) (f : (Fin n → ℝ) → ℝ) :
    symMean G (permActFun τ f) = symMean G f := by
  ext x
  rw [symMean_def, symMean_def]
  dsimp only
  congr 1
  let τG : G := ⟨τ, hτ⟩
  have hstep : ∀ σ : G,
      permActFun (σ : Equiv.Perm (Fin n)) (permActFun τ f) x =
        permActFun ((Equiv.mulRight τG σ : G) : Equiv.Perm (Fin n)) f x := by
    intro σ
    change _ = permActFun ((σ * τG : G) : Equiv.Perm (Fin n)) f x
    rw [Subgroup.coe_mul, permActFun_mul]
  simp_rw [hstep]
  exact finsum_comp_equiv (Equiv.mulRight τG)
    (f := fun σ : G ↦ permActFun (σ : Equiv.Perm (Fin n)) f x)

/-- Left `G`-invariance `τ ([f]_G) = [f]_G` of the `G`-symmetric mean for every `τ ∈ G`. -/
theorem permActFun_symMean {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ G) (f : (Fin n → ℝ) → ℝ) :
    permActFun τ (symMean G f) = symMean G f := by
  ext x
  rw [permActFun_apply, symMean_def]
  dsimp only
  congr 1
  let τG : G := ⟨τ, hτ⟩
  have hstep : ∀ σ : G,
      permActFun (σ : Equiv.Perm (Fin n)) f (permActVec τ⁻¹ x) =
        permActFun ((Equiv.mulLeft τG σ : G) : Equiv.Perm (Fin n)) f x := by
    intro σ
    change _ = permActFun ((τG * σ : G) : Equiv.Perm (Fin n)) f x
    simp [Subgroup.coe_mul, ← permActVec_mul, τG]
  simp_rw [hstep]
  exact finsum_comp_equiv (Equiv.mulLeft τG)
    (f := fun σ : G ↦ permActFun (σ : Equiv.Perm (Fin n)) f x)

/-! ### 4. Octants, nonconstant vectors, monomials, and monomial symmetric means -/

/-- The nonnegative octant `ℝ^n_{≥ 0} = {a : Fin n → ℝ | ∀ i, 0 ≤ a i}`. -/
def nonnegOctant (n : ℕ) : Set (Fin n → ℝ) :=
  {a | ∀ i, 0 ≤ a i}

/-- Unfolding equation for `nonnegOctant`. -/
theorem nonnegOctant_def (n : ℕ) : nonnegOctant n = {a | ∀ i, 0 ≤ a i} := by
  rfl

/-- Membership characterization for `nonnegOctant`. -/
@[simp, grind =]
theorem mem_nonnegOctant_iff {n : ℕ} {a : Fin n → ℝ} :
    a ∈ nonnegOctant n ↔ ∀ i, 0 ≤ a i := by
  rfl

/-- The nonnegative octant `nonnegOctant n` is closed under `permActVec`. -/
theorem isPermInvariant_nonnegOctant (n : ℕ) : IsPermInvariant (nonnegOctant n) :=
  fun _ ha σ i ↦ ha (σ⁻¹ i)

/-- The positive octant `ℝ^n_{> 0} = {x : Fin n → ℝ | ∀ i, 0 < x i}`. -/
def posOctant (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, 0 < x i}

/-- Unfolding equation for `posOctant`. -/
theorem posOctant_def (n : ℕ) : posOctant n = {x | ∀ i, 0 < x i} := by
  rfl

/-- Membership characterization for `posOctant`. -/
@[simp, grind =]
theorem mem_posOctant_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ posOctant n ↔ ∀ i, 0 < x i := by
  rfl

/-- The positive octant `posOctant n` is closed under `permActVec`. -/
theorem isPermInvariant_posOctant (n : ℕ) : IsPermInvariant (posOctant n) :=
  fun _ hx σ i ↦ hx (σ⁻¹ i)

/-- Every vector in the positive octant belongs to the nonnegative octant. -/
theorem posOctant_subset_nonnegOctant (n : ℕ) : posOctant n ⊆ nonnegOctant n :=
  fun _ hx i ↦ (hx i).le

/-- A vector `x : Fin n → ℝ` is nonconstant if it has two coordinates with distinct values. -/
def IsNonconstantVec {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∃ i j : Fin n, x i ≠ x j

/-- Unfolding equation for `IsNonconstantVec`. -/
theorem isNonconstantVec_def {n : ℕ} (x : Fin n → ℝ) :
    IsNonconstantVec x = ∃ i j : Fin n, x i ≠ x j := by
  rfl

/-- Logical characterization of `IsNonconstantVec`. -/
@[simp, grind =]
theorem isNonconstantVec_iff {n : ℕ} {x : Fin n → ℝ} :
    IsNonconstantVec x ↔ ∃ i j : Fin n, x i ≠ x j := by
  rfl

/-- The monomial function `x^a = ∏_{i = 1}^n x_i^{a_i}` associated to an exponent vector `a` and
argument vector `x` in `Fin n → ℝ`. -/
noncomputable def monomialFun {n : ℕ} (a x : Fin n → ℝ) : ℝ :=
  ∏ i, x i ^ a i

/-- Unfolding equation for `monomialFun`. -/
theorem monomialFun_def {n : ℕ} (a x : Fin n → ℝ) : monomialFun a x = ∏ i, x i ^ a i := by
  rfl

/-- Evaluation formula for `monomialFun`. -/
@[simp, grind =]
theorem monomialFun_apply {n : ℕ} (a x : Fin n → ℝ) : monomialFun a x = ∏ i, x i ^ a i := by
  rfl

/-- On the positive octant `posOctant n`, every monomial `monomialFun a x` is strictly positive. -/
theorem monomialFun_pos_of_mem_posOctant {n : ℕ} (a : Fin n → ℝ) {x : Fin n → ℝ}
    (hx : x ∈ posOctant n) : 0 < monomialFun a x := by
  rw [monomialFun_apply]
  exact Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) (a i)

/-- The `G`-symmetric mean `[x^a]_G` of the monomial `monomialFun a` evaluated at `x`. -/
noncomputable def symMeanMonomial {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (a x : Fin n → ℝ) : ℝ :=
  symMean G (monomialFun a) x

/-- Unfolding equation for `symMeanMonomial`. -/
theorem symMeanMonomial_def {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (a x : Fin n → ℝ) :
    symMeanMonomial G a x = symMean G (monomialFun a) x := by
  rfl

/-- On the positive octant `posOctant n`, every monomial `G`-symmetric mean `[x^a]_G` is strictly
positive. -/
theorem symMeanMonomial_pos_of_mem_posOctant {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (a : Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∈ posOctant n) : 0 < symMeanMonomial G a x := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [symMeanMonomial_def, symMean_eq_sum_fintype]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) ?_
  exact Finset.sum_pos
    (fun σ _ ↦ monomialFun_pos_of_mem_posOctant a fun i ↦ hx ((σ : Equiv.Perm (Fin n)) i))
    Finset.univ_nonempty

/-- Variable-permuted `finsum` formula `[x^a]_G = |G|⁻¹ ∑_{σ ∈ G} ∏_i x_{σ(i)}^{a_i}`. -/
theorem symMeanMonomial_eq_finsum {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (a x : Fin n → ℝ) :
    symMeanMonomial G a x =
      (Nat.card G : ℝ)⁻¹ * ∑ᶠ σ : G, ∏ i, x ((σ : Equiv.Perm (Fin n)) i) ^ a i := by
  rw [symMeanMonomial_def, symMean_eq_finsum_comp]
  simp only [monomialFun_apply, Function.comp_apply]

/-- Inverse-exponent `finsum` formula `[x^a]_G = |G|⁻¹ ∑_{σ ∈ G} ∏_i x_i^{a_{σ⁻¹(i)}}`. -/
theorem symMeanMonomial_eq_finsum_inv_exp {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (a x : Fin n → ℝ) :
    symMeanMonomial G a x =
      (Nat.card G : ℝ)⁻¹ * ∑ᶠ σ : G, ∏ i, x i ^ a ((σ : Equiv.Perm (Fin n))⁻¹ i) := by
  rw [symMeanMonomial_eq_finsum]
  congr 1
  refine finsum_congr fun σ ↦ ?_
  let π : Equiv.Perm (Fin n) := σ
  simpa using (Equiv.prod_comp π fun j ↦ x j ^ a (π⁻¹ j))

/-- Permuted-exponent `finsum` formula `[x^a]_G = |G|⁻¹ ∑_{σ ∈ G} ∏_i x_i^{a_{σ(i)}}`. -/
theorem symMeanMonomial_eq_finsum_exp {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (a x : Fin n → ℝ) :
    symMeanMonomial G a x =
      (Nat.card G : ℝ)⁻¹ * ∑ᶠ σ : G, ∏ i, x i ^ a ((σ : Equiv.Perm (Fin n)) i) := by
  rw [symMeanMonomial_eq_finsum_inv_exp]
  congr 1
  rw [← finsum_comp_equiv (Equiv.inv G)]
  exact finsum_congr fun σ ↦ by simp

/-- Finite-sum formula for `symMeanMonomial G a x` when `G` carries a `Fintype` instance. -/
theorem symMeanMonomial_eq_sum_fintype {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) [Fintype G]
    (a x : Fin n → ℝ) :
    symMeanMonomial G a x =
      (Fintype.card G : ℝ)⁻¹ * ∑ σ : G, ∏ i, x ((σ : Equiv.Perm (Fin n)) i) ^ a i := by
  rw [symMeanMonomial_eq_finsum, Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]

/-- Formula for the full `S_n`-symmetric monomial mean `[x^a]_{S_n}` as
`(n!)⁻¹ ∑_{σ ∈ S_n} ∏_i x_{σ(i)}^{a_i}`. -/
theorem symMeanMonomial_top_apply {n : ℕ} (a x : Fin n → ℝ) :
    symMeanMonomial ⊤ a x =
      (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), ∏ i, x (σ i) ^ a i := by
  rw [symMeanMonomial_def, symMean_top_apply]
  simp only [monomialFun_apply, Function.comp_apply]

/-- Permuted-exponent formula for the full `S_n`-symmetric monomial mean `[x^a]_{S_n}` as
`(n!)⁻¹ ∑_{σ ∈ S_n} ∏_i x_i^{a_{σ(i)}}`. -/
theorem symMeanMonomial_top_eq_sum_exp {n : ℕ} (a x : Fin n → ℝ) :
    symMeanMonomial ⊤ a x =
      (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), ∏ i, x i ^ a (σ i) := by
  rw [symMeanMonomial_eq_finsum_exp]
  have hcard : Nat.card (⊤ : Subgroup (Equiv.Perm (Fin n))) = n.factorial := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_fin]
  rw [hcard, ← finsum_comp_equiv Subgroup.topEquiv.symm.toEquiv, finsum_eq_sum_of_fintype]
  rfl

/-- Evaluating `[x^a]_G` at a constant positive vector `(x₀, …, x₀)` yields `x₀^{∑_i a_i}`. -/
theorem symMeanMonomial_const {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (a : Fin n → ℝ)
    {x₀ : ℝ} (hx₀ : 0 < x₀) :
    symMeanMonomial G a (fun _ ↦ x₀) = x₀ ^ (∑ i, a i) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [symMeanMonomial_eq_sum_fintype]
  have hprod : ∏ i : Fin n, x₀ ^ a i = x₀ ^ (∑ i, a i) := by
    simp_rw [Real.rpow_def_of_pos hx₀, ← Real.exp_sum, ← Finset.mul_sum]
  simp only [hprod, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_ne : (Fintype.card G : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]

/-- Explicit two-variable expansion of the `S_2`-symmetric monomial mean:
`[x^a]_{S_2} = (x_0^{a_0} x_1^{a_1} + x_0^{a_1} x_1^{a_0}) / 2`. -/
theorem symMeanMonomial_fin2_top_apply (a x : Fin 2 → ℝ) :
    symMeanMonomial ⊤ a x = (x 0 ^ a 0 * x 1 ^ a 1 + x 0 ^ a 1 * x 1 ^ a 0) / 2 := by
  rw [symMeanMonomial_top_eq_sum_exp, Nat.factorial_two]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    fin_cases σ <;> decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [huniv, Finset.sum_pair hne]
  simp only [Fin.prod_univ_two, Fin.isValue, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Nat.cast_ofNat]
  ring

/-! ### 5. Classical special cases: arithmetic mean, geometric mean, and strict AM-GM -/

/-- For any coordinates `i, j : Fin n` (with `n ≠ 0`), exactly `(n - 1)!` permutations
`σ : Equiv.Perm (Fin n)` satisfy `σ i = j`. -/
theorem card_perm_apply_eq {n : ℕ} [NeZero n] (i j : Fin n) :
    #{σ : Equiv.Perm (Fin n) | σ i = j} = (n - 1).factorial := by
  have hconst : ∀ k : Fin n,
      #{σ : Equiv.Perm (Fin n) | σ i = k} = #{σ : Equiv.Perm (Fin n) | σ i = j} := by
    intro k
    refine Finset.card_bij (fun σ _ ↦ Equiv.swap k j * σ) (fun σ hσ ↦ ?_)
      (fun σ₁ _ σ₂ _ h ↦ mul_left_cancel h) (fun τ hτ ↦ ⟨Equiv.swap k j * τ, ?_, ?_⟩)
    · simp only [mem_filter, mem_univ, true_and, Equiv.Perm.coe_mul, Function.comp_apply] at hσ ⊢
      rw [hσ, Equiv.swap_apply_left]
    · simp only [mem_filter, mem_univ, true_and, Equiv.Perm.coe_mul, Function.comp_apply] at hτ ⊢
      rw [hτ, Equiv.swap_apply_right]
    · ext m
      simp
  have htotal : ∑ k : Fin n, #{σ : Equiv.Perm (Fin n) | σ i = k} = n.factorial := by
    have hpart := Finset.card_eq_sum_card_image (fun σ : Equiv.Perm (Fin n) ↦ σ i) Finset.univ
    have himg : Finset.univ.image (fun σ : Equiv.Perm (Fin n) ↦ σ i) = Finset.univ := by
      ext k
      simp only [mem_image, mem_univ, true_and, iff_true]
      exact ⟨Equiv.swap i k, Equiv.swap_apply_left i k⟩
    rw [himg, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hpart
    exact hpart.symm
  simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htotal
  have hfac : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred (NeZero.ne n)
  exact Nat.mul_left_cancel (NeZero.pos n) (htotal.trans hfac.symm)

/-- The monomial associated to the `i`-th standard basis vector `Pi.single i 1` evaluates to the
`i`-th coordinate `x i`. -/
theorem monomialFun_single {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    monomialFun (Pi.single i 1) x = x i := by
  rw [monomialFun_apply, Finset.prod_eq_single i]
  · simp
  · intro k _ hki
    simp [Pi.single_eq_of_ne hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The `S_n`-symmetric monomial mean associated to `Pi.single i 1` is the arithmetic mean
`(∑_j x_j) / n`. -/
theorem symMeanMonomial_top_single {n : ℕ} [NeZero n] (i : Fin n) (x : Fin n → ℝ) :
    symMeanMonomial ⊤ (Pi.single i 1) x = (∑ j, x j) / (n : ℝ) := by
  rw [symMeanMonomial_def, symMean_top_apply]
  simp_rw [monomialFun_single, Function.comp_apply]
  have hfib : ∑ σ : Equiv.Perm (Fin n), x (σ i) =
      ((n - 1).factorial : ℝ) * ∑ j : Fin n, x j := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun σ : Equiv.Perm (Fin n) ↦ σ i) (fun _ _ ↦ Finset.mem_univ _)]
    have hterm : ∀ j : Fin n,
        ∑ σ : Equiv.Perm (Fin n) with σ i = j, x (σ i) = ((n - 1).factorial : ℝ) * x j := by
      intro j
      calc
        ∑ σ : Equiv.Perm (Fin n) with σ i = j, x (σ i)
            = ∑ _σ : Equiv.Perm (Fin n) with _σ i = j, x j :=
          Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
        _ = (#{σ : Equiv.Perm (Fin n) | σ i = j} : ℝ) * x j := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ = ((n - 1).factorial : ℝ) * x j := by rw [card_perm_apply_eq]
    simp_rw [hterm, ← Finset.mul_sum]
  rw [hfib, ← Nat.mul_factorial_pred (NeZero.ne n), Nat.cast_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hfac_ne : ((n - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  field_simp [hn_ne, hfac_ne]

/-- The `S_n`-symmetric monomial mean associated to the uniform exponent vector `(1 / n, …, 1 / n)`
on the positive octant is the geometric mean `(∏_j x_j)^{1 / n}`. -/
theorem symMeanMonomial_top_uniform {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : x ∈ posOctant n) :
    symMeanMonomial ⊤ (fun _ ↦ (1 : ℝ) / n) x = (∏ j, x j) ^ ((1 : ℝ) / n) := by
  rw [symMeanMonomial_top_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ∏ i, x (σ i) ^ ((1 : ℝ) / n) = (∏ j, x j) ^ ((1 : ℝ) / n) := by
    intro σ
    have hpos : ∀ i : Fin n, 0 < x (σ i) := fun i ↦ hx (σ i)
    have hprod_pos : 0 < ∏ i : Fin n, x (σ i) := Finset.prod_pos fun i _ ↦ hpos i
    calc
      ∏ i, x (σ i) ^ ((1 : ℝ) / n)
          = ∏ i, Real.exp (Real.log (x (σ i)) * ((1 : ℝ) / n)) :=
        Finset.prod_congr rfl fun i _ ↦ Real.rpow_def_of_pos (hpos i) _
      _ = Real.exp (∑ i, Real.log (x (σ i)) * ((1 : ℝ) / n)) := (Real.exp_sum _ _).symm
      _ = Real.exp ((∑ i, Real.log (x (σ i))) * ((1 : ℝ) / n)) := by rw [Finset.sum_mul]
      _ = Real.exp (Real.log (∏ i, x (σ i)) * ((1 : ℝ) / n)) := by
        rw [Real.log_prod fun i _ ↦ (hpos i).ne']
      _ = (∏ i, x (σ i)) ^ ((1 : ℝ) / n) := (Real.rpow_def_of_pos hprod_pos _).symm
      _ = (∏ j, x j) ^ ((1 : ℝ) / n) := by rw [Equiv.prod_comp σ x]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (NeZero.pos n) (Nat.self_le_factorial n)))
  rw [← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul]

/-- Strict arithmetic-geometric mean inequality in symmetric-mean form: for every nonconstant
positive vector `x ∈ posOctant n`, `[x^{(1/n, …, 1/n)}]_{S_n} < [x^{e_0}]_{S_n}`. -/
theorem symMeanMonomial_geom_lt_arith {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : x ∈ posOctant n) (hnc : IsNonconstantVec x) :
    symMeanMonomial ⊤ (fun _ ↦ (1 : ℝ) / n) x < symMeanMonomial ⊤ (Pi.single 0 1) x := by
  rw [symMeanMonomial_top_uniform hx, symMeanMonomial_top_single 0 x]
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hw_pos : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 < (1 : ℝ) / n :=
    fun _ _ ↦ div_pos one_pos hn_pos
  have hw_sum : ∑ _j ∈ (Finset.univ : Finset (Fin n)), (1 : ℝ) / n = 1 := by
    simp [hn_pos.ne']
  obtain ⟨j, k, hjk⟩ := hnc
  have hlog_ne : ∃ j ∈ (Finset.univ : Finset (Fin n)),
      ∃ k ∈ (Finset.univ : Finset (Fin n)), Real.log (x j) ≠ Real.log (x k) := by
    refine ⟨j, Finset.mem_univ j, k, Finset.mem_univ k, fun hlog ↦ hjk ?_⟩
    rw [← Real.exp_log (hx j), ← Real.exp_log (hx k), hlog]
  have hjensen :=
    strictConvexOn_exp.map_sum_lt hw_pos hw_sum (fun _ _ ↦ Set.mem_univ _) hlog_ne
  have hlhs : Real.exp (∑ i : Fin n, ((1 : ℝ) / n) • Real.log (x i)) =
      (∏ i : Fin n, x i) ^ ((1 : ℝ) / n) := by
    have hprod_pos : 0 < ∏ i : Fin n, x i := Finset.prod_pos fun i _ ↦ hx i
    rw [Real.rpow_def_of_pos hprod_pos, Real.log_prod fun i _ ↦ (hx i).ne']
    congr 1
    simp_rw [smul_eq_mul, mul_comm ((1 : ℝ) / n), ← Finset.sum_mul]
  have hrhs : ∑ i : Fin n, ((1 : ℝ) / n) • Real.exp (Real.log (x i)) =
      (∑ i : Fin n, x i) / (n : ℝ) := by
    have hexp : ∀ i : Fin n, ((1 : ℝ) / n) • Real.exp (Real.log (x i)) = ((1 : ℝ) / n) * x i :=
      fun i ↦ by rw [smul_eq_mul, Real.exp_log (hx i)]
    simp_rw [hexp, ← Finset.mul_sum, one_div_mul_eq_div]
  rwa [hlhs, hrhs] at hjensen

end Papers.arxiv_2201_01270
