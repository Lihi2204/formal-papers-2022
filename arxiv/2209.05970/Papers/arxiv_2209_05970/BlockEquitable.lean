module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung T. Nguyen, Roberto C. Budzinski,
   Federico W. Pasini, Robin Delabays, Ján Mináč, Lyle E. Muller, "Broadcasting solutions on
   networked systems of phase oscillators", arXiv:2209.05970 (v2),
   https://arxiv.org/abs/2209.05970, DOI: https://doi.org/10.1016/j.chaos.2023.113166. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.Algebra.Lie.Generation
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Projection

/-!
# Equitable Partitions and Block-Subspace Characteristic Polynomials

Dependent sigma-block matrix assembly, equitable partitions with vector-lifting intertwiners,
complementary block-constant and block-zero-sum subspaces, and invariant-subspace characteristic
polynomial factorizations for `arXiv:2209.05970v2`, all under standard Lean axioms.

## Main declarations (`Papers.«arxiv-2209.05970»`)

- `fromSigmaBlocks`, `fromSigmaBlocks_def`, `fromSigmaBlocks_apply`.
- `IsEquitablePartition`, `isEquitablePartition_def`, `isEquitablePartition_iff`,
  `isEquitablePartition_fromSigmaBlocks`, `IsEquitablePartition.mulVec_comp`.
- `blockConstSubspace`, `mem_blockConstSubspace_iff`, `blockZeroSumSubspace`,
  `mem_blockZeroSumSubspace_iff`, `isCompl_blockConstSubspace_blockZeroSumSubspace`.
- `blockConstEquiv`, `blockConstEquiv_apply`, `blockConstEquiv_symm_apply`.
- `blockZeroSumEquiv`, `blockZeroSumEquiv_apply_zero`,
  `blockZeroSumEquiv_apply_of_ne_zero`, `blockZeroSumEquiv_symm_apply`.
- `charpoly_eq_mul_of_isCompl_invariant`, `charpoly_smul_onesSubOne_fin3`.
-/

public section

namespace Papers.arxiv_2209_05970

open scoped Matrix Polynomial

section FromSigmaBlocks

variable {k R : Type*} {β : k → Type*}

/-- Assemble blocks `B i j : Matrix (β i) (β j) R` into a matrix on `Σ i : k, β i`. -/
def fromSigmaBlocks (B : ∀ i j : k, Matrix (β i) (β j) R) :
    Matrix (Σ i : k, β i) (Σ i : k, β i) R :=
  Matrix.of fun u v ↦ B u.1 v.1 u.2 v.2

/-- Definitional unfolding of `fromSigmaBlocks`. -/
theorem fromSigmaBlocks_def (B : ∀ i j : k, Matrix (β i) (β j) R) :
    fromSigmaBlocks B = Matrix.of fun u v ↦ B u.1 v.1 u.2 v.2 := by rfl

/-- Entrywise evaluation of `fromSigmaBlocks`. -/
@[simp, grind =]
theorem fromSigmaBlocks_apply (B : ∀ i j : k, Matrix (β i) (β j) R) (i j : k)
    (x : β i) (y : β j) : fromSigmaBlocks B ⟨i, x⟩ ⟨j, y⟩ = B i j x y := by rfl

end FromSigmaBlocks

section EquitablePartition

/-- A partition `π : n → k` is **equitable** for `A : Matrix n n R` with quotient `M` if for
every row `i : n` and cell `b : k`, `∑ j with π j = b, A i j = M (π i) b`. -/
def IsEquitablePartition {n k R : Type*} [Fintype n] [DecidableEq k] [AddCommMonoid R]
    (π : n → k) (M : Matrix k k R) (A : Matrix n n R) : Prop :=
  ∀ (i : n) (b : k), ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), A i j = M (π i) b

/-- Definitional unfolding of `IsEquitablePartition`. -/
theorem isEquitablePartition_def {n k R : Type*} [Fintype n] [DecidableEq k] [AddCommMonoid R]
    (π : n → k) (M : Matrix k k R) (A : Matrix n n R) :
    IsEquitablePartition π M A = ∀ (i : n) (b : k),
      ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), A i j = M (π i) b := by rfl

/-- Characterization of `IsEquitablePartition` by cell row sums. -/
@[simp, grind =]
theorem isEquitablePartition_iff {n k R : Type*} [Fintype n] [DecidableEq k] [AddCommMonoid R]
    (π : n → k) (M : Matrix k k R) (A : Matrix n n R) :
    IsEquitablePartition π M A ↔ ∀ (i : n) (b : k),
      ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), A i j = M (π i) b := by exact Iff.rfl

/-- If every block `B i j` of `fromSigmaBlocks B` has constant row sum `M i j`, then `Sigma.fst`
is an equitable partition of `fromSigmaBlocks B` with quotient matrix `M`. -/
theorem isEquitablePartition_fromSigmaBlocks {k R : Type*} {β : k → Type*}
    [Fintype k] [DecidableEq k] [∀ i, Fintype (β i)] [AddCommMonoid R]
    {B : ∀ i j : k, Matrix (β i) (β j) R} {M : Matrix k k R}
    (hrow : ∀ (i : k) (x : β i) (j : k), ∑ y : β j, B i j x y = M i j) :
    IsEquitablePartition Sigma.fst M (fromSigmaBlocks B) := by
  intro ⟨i, x⟩ b; rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single b]
  · simp [hrow i x b]
  · intro j _ hjb; simp [hjb]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- Lifting a vector `v : k → R` along an equitable partition `π` intertwines `M` and `A`. -/
theorem IsEquitablePartition.mulVec_comp {n k R : Type*}
    [Fintype n] [Fintype k] [DecidableEq k] [Semiring R]
    {π : n → k} {M : Matrix k k R} {A : Matrix n n R}
    (h : IsEquitablePartition π M A) (v : k → R) : A *ᵥ (v ∘ π) = (M *ᵥ v) ∘ π := by
  ext i; simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
  calc ∑ j : n, A i j * v (π j)
      = ∑ b : k, ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), A i j * v (π j) :=
        (Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset k))
          (fun j _ ↦ Finset.mem_univ (π j)) _).symm
    _ = ∑ b : k, (∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), A i j) * v b :=
        Finset.sum_congr rfl fun b _ ↦ by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    _ = ∑ b : k, M (π i) b * v b := Finset.sum_congr rfl fun b _ ↦ by rw [h i b]

end EquitablePartition

section BlockSubspaces

variable {ι : Type*}

/-- The subspace of vectors on `Σ i : ι, Fin (p i)` that are constant on every block `i`. -/
def blockConstSubspace (p : ι → ℕ) : Submodule ℝ ((Σ i : ι, Fin (p i)) → ℝ) where
  carrier := {x | ∀ i (a a' : Fin (p i)), x ⟨i, a⟩ = x ⟨i, a'⟩}
  add_mem' hx hy i a a' := by simp [hx i a a', hy i a a']
  zero_mem' _ _ _ := rfl
  smul_mem' r x hx i a a' := by simp [hx i a a']

/-- Membership characterization for `blockConstSubspace`. -/
@[simp, grind =]
theorem mem_blockConstSubspace_iff (p : ι → ℕ) (x : (Σ i : ι, Fin (p i)) → ℝ) :
    x ∈ blockConstSubspace p ↔ ∀ i (a a' : Fin (p i)), x ⟨i, a⟩ = x ⟨i, a'⟩ := by exact Iff.rfl

/-- The subspace of vectors on `Σ i : ι, Fin (p i)` summing to `0` on every block `i`. -/
def blockZeroSumSubspace (p : ι → ℕ) : Submodule ℝ ((Σ i : ι, Fin (p i)) → ℝ) where
  carrier := {x | ∀ i, ∑ a : Fin (p i), x ⟨i, a⟩ = 0}
  add_mem' hx hy i := by simp [Finset.sum_add_distrib, hx i, hy i]
  zero_mem' _ := by simp
  smul_mem' r x hx i := by simp [← Finset.mul_sum, hx i]

/-- Membership characterization for `blockZeroSumSubspace`. -/
@[simp, grind =]
theorem mem_blockZeroSumSubspace_iff (p : ι → ℕ) (x : (Σ i : ι, Fin (p i)) → ℝ) :
    x ∈ blockZeroSumSubspace p ↔ ∀ i, ∑ a : Fin (p i), x ⟨i, a⟩ = 0 := by exact Iff.rfl

/-- When `∀ i, 1 ≤ p i`, `blockConstSubspace p` and `blockZeroSumSubspace p` are
complementary subspaces of `(Σ i : ι, Fin (p i)) → ℝ`. -/
theorem isCompl_blockConstSubspace_blockZeroSumSubspace (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) :
    IsCompl (blockConstSubspace p) (blockZeroSumSubspace p) := by
  constructor
  · rw [Submodule.disjoint_def]; intro x hxConst hxZero; ext ⟨i, a⟩
    have hsum : ∑ a' : Fin (p i), x ⟨i, a'⟩ = (p i : ℝ) * x ⟨i, a⟩ := by
      have hc : ∑ a' : Fin (p i), x ⟨i, a'⟩ = ∑ _a' : Fin (p i), x ⟨i, a⟩ :=
        Finset.sum_congr rfl fun a' _ ↦ hxConst i a' a
      rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h0 : (p i : ℝ) * x ⟨i, a⟩ = 0 := by rw [← hsum, hxZero i]
    exact (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast Nat.ne_of_gt (hp i))
  · rw [codisjoint_iff, eq_top_iff]; intro x _
    let y : (Σ i : ι, Fin (p i)) → ℝ :=
      fun u ↦ (∑ a' : Fin (p u.1), x ⟨u.1, a'⟩) / (p u.1 : ℝ)
    let z : (Σ i : ι, Fin (p i)) → ℝ := x - y
    have hy : y ∈ blockConstSubspace p := fun _ _ _ ↦ rfl
    have hz : z ∈ blockZeroSumSubspace p := by
      intro i; have hp_ne : (p i : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hp i)
      simp only [z, Pi.sub_apply, Finset.sum_sub_distrib, y]
      have hc : ∑ _a : Fin (p i), (∑ a' : Fin (p i), x ⟨i, a'⟩) / (p i : ℝ) =
          ∑ a' : Fin (p i), x ⟨i, a'⟩ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ hp_ne]
      rw [hc, sub_self]
    rw [show x = y + z by simp [z]]; exact Submodule.add_mem_sup hy hz

/-- The canonical linear equivalence between `ι → ℝ` and `blockConstSubspace p`. -/
def blockConstEquiv (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) :
    (ι → ℝ) ≃ₗ[ℝ] blockConstSubspace p where
  toFun y := ⟨fun u ↦ y u.1, fun _ _ _ ↦ rfl⟩
  invFun x i := x.1 ⟨i, ⟨0, hp i⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv x := Subtype.ext <| funext fun ⟨i, a⟩ ↦ x.2 i ⟨0, hp i⟩ a

/-- Forward evaluation of `blockConstEquiv`. -/
@[simp]
theorem blockConstEquiv_apply (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) (y : ι → ℝ)
    (u : Σ i : ι, Fin (p i)) :
    (blockConstEquiv p hp y : (Σ i : ι, Fin (p i)) → ℝ) u = y u.1 := by rfl

/-- Inverse evaluation of `blockConstEquiv`. -/
@[simp]
theorem blockConstEquiv_symm_apply (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i)
    (x : blockConstSubspace p) (i : ι) :
    (blockConstEquiv p hp).symm x i = (x : (Σ j : ι, Fin (p j)) → ℝ) ⟨i, ⟨0, hp i⟩⟩ := by rfl

private lemma sum_fin_eq_zero_add_succ {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    ∑ a : Fin n, f a = f ⟨0, hn⟩ + ∑ k : Fin (n - 1), f ⟨k.1 + 1, by omega⟩ := by
  have heq : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [← (finCongr heq).sum_comp, Fin.sum_univ_succ]; congr 1

/-- The canonical linear equivalence between `((Σ i : ι, Fin (p i - 1)) → ℝ)` and
`blockZeroSumSubspace p`, placing the negated block sum in coordinate `0` of each block. -/
def blockZeroSumEquiv (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) :
    ((Σ i : ι, Fin (p i - 1)) → ℝ) ≃ₗ[ℝ] blockZeroSumSubspace p where
  toFun y :=
    ⟨fun u ↦ if h : u.2.1 = 0 then -(∑ k : Fin (p u.1 - 1), y ⟨u.1, k⟩)
      else y ⟨u.1, ⟨u.2.1 - 1, by have := u.2.2; omega⟩⟩, by
      intro i; rw [sum_fin_eq_zero_add_succ (hp i)]; simp⟩
  invFun x u := x.1 ⟨u.1, ⟨u.2.1 + 1, by have := u.2.2; have := hp u.1; omega⟩⟩
  map_add' y₁ y₂ := by
    apply Subtype.ext; funext ⟨i, a⟩; by_cases h : a.1 = 0
    · simp only [h, ↓reduceDIte, Pi.add_apply, Submodule.coe_add, Finset.sum_add_distrib]; ring
    · simp [h]
  map_smul' r y := by
    apply Subtype.ext; funext ⟨i, a⟩; by_cases h : a.1 = 0
    · simp [h, Finset.mul_sum]
    · simp [h]
  left_inv y := by funext ⟨i, k⟩; simp
  right_inv x := by
    apply Subtype.ext; funext ⟨i, a⟩; by_cases h : a.1 = 0
    · have ha : a = ⟨0, hp i⟩ := Fin.ext h
      have hsum := x.2 i; rw [sum_fin_eq_zero_add_succ (hp i)] at hsum
      simp only [h, ↓reduceDIte]; rw [ha]; exact (eq_neg_of_add_eq_zero_left hsum).symm
    · simp only [h, ↓reduceDIte]
      rw [show (⟨a.1 - 1 + 1, by have := a.2; omega⟩ : Fin (p i)) = a from
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h))]

/-- Forward evaluation of `blockZeroSumEquiv` at the zero coordinate of block `i`. -/
@[simp]
theorem blockZeroSumEquiv_apply_zero (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i)
    (y : (Σ i : ι, Fin (p i - 1)) → ℝ) (i : ι) :
    (blockZeroSumEquiv p hp y : (Σ j : ι, Fin (p j)) → ℝ) ⟨i, ⟨0, hp i⟩⟩ =
      -(∑ k : Fin (p i - 1), y ⟨i, k⟩) := by rfl

/-- Forward evaluation of `blockZeroSumEquiv` at a nonzero coordinate `a` of block `i`. -/
@[simp]
theorem blockZeroSumEquiv_apply_of_ne_zero (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i)
    (y : (Σ i : ι, Fin (p i - 1)) → ℝ) (i : ι) {a : Fin (p i)} (ha : a.1 ≠ 0) :
    (blockZeroSumEquiv p hp y : (Σ j : ι, Fin (p j)) → ℝ) ⟨i, a⟩ =
      y ⟨i, ⟨a.1 - 1, by have := a.2; omega⟩⟩ := by simp [blockZeroSumEquiv, ha]

/-- Inverse evaluation of `blockZeroSumEquiv`. -/
@[simp]
theorem blockZeroSumEquiv_symm_apply (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i)
    (x : blockZeroSumSubspace p) (i : ι) (k : Fin (p i - 1)) :
    (blockZeroSumEquiv p hp).symm x ⟨i, k⟩ =
      (x : (Σ j : ι, Fin (p j)) → ℝ)
        ⟨i, ⟨k.1 + 1, by have := k.2; have := hp i; omega⟩⟩ := by rfl

end BlockSubspaces

section CharpolyFactorization

/-- If `S` and `T` are complementary `f`-invariant submodules (both finite free over `R`), then
the characteristic polynomial of `f` factors as
`(f.restrict hS).charpoly * (f.restrict hT).charpoly`. -/
theorem charpoly_eq_mul_of_isCompl_invariant {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (f : Module.End R M) {S T : Submodule R M}
    [Module.Free R S] [Module.Finite R S] [Module.Free R T] [Module.Finite R T]
    (hST : IsCompl S T) (hS : ∀ x ∈ S, f x ∈ S) (hT : ∀ x ∈ T, f x ∈ T) :
    f.charpoly = (f.restrict hS).charpoly * (f.restrict hT).charpoly := by
  let e : (S × T) ≃ₗ[R] M := Submodule.prodEquivOfIsCompl S T hST
  have hconj : e.conj ((f.restrict hS).prodMap (f.restrict hT)) = f := by
    apply LinearMap.ext; intro x
    have hcomp : e (((f.restrict hS).prodMap (f.restrict hT)) (e.symm x)) = f x := by
      rw [Submodule.coe_prodEquivOfIsCompl']
      simp only [LinearMap.prodMap_apply, LinearMap.restrict_apply, ← map_add]
      exact congrArg f (e.apply_symm_apply x)
    simpa [LinearEquiv.conj_apply] using hcomp
  conv_lhs => rw [← hconj]
  rw [LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap]

/-- For `c : ℝ`, the characteristic polynomial of `c • Matrix.onesSubOne (Fin 3) ℝ` equals
`(X - C (2 * c)) * (X + C c) ^ 2`. -/
theorem charpoly_smul_onesSubOne_fin3 (c : ℝ) :
    (c • Matrix.onesSubOne (Fin 3) ℝ).charpoly =
      (Polynomial.X - Polynomial.C (2 * c)) * (Polynomial.X + Polynomial.C c) ^ 2 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.smul_apply, Matrix.onesSubOne_apply, smul_eq_mul,
    Fin.isValue]
  norm_num; simp only [map_ofNat]; ring

end CharpolyFactorization

end Papers.arxiv_2209_05970
