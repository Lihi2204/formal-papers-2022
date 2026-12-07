module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Braunstein, Louise Budzynski,
   Stefano Crotti, Federico Ricci-Tersenghi, "The closest vector problem and the
   zero-temperature p-spin landscape for lossy compression", arXiv:2207.00504 (v2),
   https://arxiv.org/abs/2207.00504, DOI: https://doi.org/10.1103/PhysRevE.106.054101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.TannerGraph.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2207_00504.SparseBasisEquiv
public import Papers.arxiv_2207_00504.SparseBasisMP
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.LinearAlgebra.Matrix.Triangular

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Hamming
import TauCeti.LinearAlgebra.Matrix.ColumnRowPartitioned

/-!
# Depth-Ordered Leaf Removal Sparse Bases

This module formalizes the depth-ordered Leaf Removal basis construction, row-operation tree
characterization, symmetric-difference support formula, Montanari–Semerjian weight upper bound,
and the 16-variable, 9-factor example from Appendix C (`images/tree_B4.pdf`, `images/paths.pdf`)
of Braunstein–Budzynski–Crotti–Ricci-Tersenghi (`arXiv:2207.00504v2`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2207_00504.LeafRemovalOrder`: Leaf Removal decomposition `(T | U)` with `T`
  upper unitriangular (`isUpperUnitriangular_depMatrix`) and induced `Module.Basis` for
  `G.toBinaryMatrix.checkedBy` (`LeafRemovalOrder.basis`).
* `Papers.arxiv_2207_00504.LeafRemovalOrder.treeOpSet`,
  `Papers.arxiv_2207_00504.LeafRemovalOrder.inv_depMatrix_apply_eq_one_iff`: row-operation
  tree characterization of `T⁻¹` when `∀ v, G.vnDegree v ≤ 2`.
* `Papers.arxiv_2207_00504.LeafRemovalOrder.IsDepthOrdered`,
  `Papers.arxiv_2207_00504.LeafRemovalOrder.support_basisVector_eq_symmDiff_shortest`,
  `Papers.arxiv_2207_00504.LeafRemovalOrder.hammingNorm_basisVector_le_msRearrangeTotal`,
  `Papers.arxiv_2207_00504.LeafRemovalOrder.isPathConnectedCode_checkedBy_of_msRearrangeTotal_le`:
  symmetric-difference basis support and Montanari–Semerjian basis-weight / path-connectedness
  bounds.
* `Papers.arxiv_2207_00504.figGraph`, `Papers.arxiv_2207_00504.figLR`,
  `Papers.arxiv_2207_00504.figLR_treeOpSet_three`,
  `Papers.arxiv_2207_00504.figLR_support_w2`,
  `Papers.arxiv_2207_00504.figLR_support_w5`,
  `Papers.arxiv_2207_00504.figLR_support_w7`: verification on the 16-variable, 9-factor graph.
-/

public section

namespace Papers.arxiv_2207_00504

open CodingTheory Finset Matrix TauCeti

/-! ### 1. Leaf Removal Ordering and Upper-Triangular Basis Decomposition -/

section LeafRemovalDecomposition

/-- A Leaf Removal ordering partitions `V` into `m` dependent variables and `k` independent
variables, and orders `F` so that `v_t` is adjacent to `a_t` and not to any `a_s` (`t < s`). -/
structure LeafRemovalOrder {V F : Type*} [Fintype V] [Fintype F]
    (G : TannerGraph V F) (m k : ℕ) where
  /-- Variable partition into `m` dependent variables and `k` independent variables. -/
  varEquiv : Fin m ⊕ Fin k ≃ V
  /-- Check-node ordering equivalence. -/
  checkEquiv : Fin m ≃ F
  adj_diag : ∀ t : Fin m, G.adj (varEquiv (.inl t)) (checkEquiv t)
  not_adj_gt : ∀ s t : Fin m, t < s → ¬ G.adj (varEquiv (.inl t)) (checkEquiv s)

namespace LeafRemovalOrder

variable {V F : Type*} [Fintype V] [Fintype F] {G : TannerGraph V F} {m k : ℕ}
  (L : LeafRemovalOrder G m k)

/-- `t`-th dependent variable `v_t` removed by `L`. -/
def depVar (t : Fin m) : V := L.varEquiv (.inl t)

/-- `i`-th independent variable `w_i` remaining after `L`. -/
def indepVar (i : Fin k) : V := L.varEquiv (.inr i)

/-- `s`-th factor node `a_s` removed at step `s`. -/
def check (s : Fin m) : F := L.checkEquiv s

/-- Definitional unfolding of `depVar`. -/
theorem depVar_def (t : Fin m) : L.depVar t = L.varEquiv (.inl t) := by rfl

/-- Definitional unfolding of `indepVar`. -/
theorem indepVar_def (i : Fin k) : L.indepVar i = L.varEquiv (.inr i) := by rfl

/-- Definitional unfolding of `check`. -/
theorem check_def (s : Fin m) : L.check s = L.checkEquiv s := by rfl

/-- `L.depVar` is injective. -/
theorem depVar_injective : Function.Injective L.depVar :=
  L.varEquiv.injective.comp Sum.inl_injective

/-- `L.indepVar` is injective. -/
theorem indepVar_injective : Function.Injective L.indepVar :=
  L.varEquiv.injective.comp Sum.inr_injective

/-- `L.check` is injective. -/
theorem check_injective : Function.Injective L.check := L.checkEquiv.injective

/-- Diagonal adjacency `G.adj (L.depVar t) (L.check t)` expressed via `depVar` and `check`. -/
theorem adj_depVar_check (t : Fin m) : G.adj (L.depVar t) (L.check t) := L.adj_diag t

/-- Dependent and independent variables are disjoint. -/
theorem depVar_ne_indepVar (t : Fin m) (i : Fin k) : L.depVar t ≠ L.indepVar i := by
  intro h; cases L.varEquiv.injective h

/-- Upper-unitriangular `m × m` block `T` of the reordered parity-check matrix. -/
def depMatrix : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun s t ↦ G.toBinaryMatrix (L.check s) (L.depVar t)

/-- Definitional unfolding of `depMatrix`. -/
theorem depMatrix_def :
    L.depMatrix = Matrix.of fun s t ↦ G.toBinaryMatrix (L.check s) (L.depVar t) := by rfl

/-- Entrywise evaluation of `depMatrix`. -/
@[simp]
theorem depMatrix_apply (s t : Fin m) :
    L.depMatrix s t = G.toBinaryMatrix (L.check s) (L.depVar t) := by rfl

/-- `m × k` block `U` corresponding to the independent variables. -/
def indepMatrix : Matrix (Fin m) (Fin k) (ZMod 2) :=
  Matrix.of fun s i ↦ G.toBinaryMatrix (L.check s) (L.indepVar i)

/-- Definitional unfolding of `indepMatrix`. -/
theorem indepMatrix_def :
    L.indepMatrix = Matrix.of fun s i ↦ G.toBinaryMatrix (L.check s) (L.indepVar i) := by rfl

/-- Entrywise evaluation of `indepMatrix`. -/
@[simp]
theorem indepMatrix_apply (s : Fin m) (i : Fin k) :
    L.indepMatrix s i = G.toBinaryMatrix (L.check s) (L.indepVar i) := by rfl

/-- Reordered parity-check matrix `(T | U)`. -/
def permCheckMatrix : Matrix (Fin m) (Fin m ⊕ Fin k) (ZMod 2) :=
  G.toBinaryMatrix.submatrix L.checkEquiv L.varEquiv

/-- Definitional unfolding of `permCheckMatrix`. -/
theorem permCheckMatrix_def :
    L.permCheckMatrix = G.toBinaryMatrix.submatrix L.checkEquiv L.varEquiv := by rfl

/-- Eliminated matrix `U' = T⁻¹ * U`. -/
noncomputable def elimMatrix : Matrix (Fin m) (Fin k) (ZMod 2) := L.depMatrix⁻¹ * L.indepMatrix

/-- Definitional unfolding of `elimMatrix`. -/
theorem elimMatrix_def : L.elimMatrix = L.depMatrix⁻¹ * L.indepMatrix := by rfl

/-- Systematic generator matrix `[ -U'ᵀ | I_k ]` in the original variable coordinates `V`. -/
noncomputable def genMatrix : Matrix (Fin k) V (ZMod 2) :=
  (Matrix.fromCols (-L.elimMatrixᵀ) (1 : Matrix (Fin k) (Fin k) (ZMod 2))).submatrix
    id L.varEquiv.symm

/-- Definitional unfolding of `genMatrix`. -/
theorem genMatrix_def :
    L.genMatrix =
      (Matrix.fromCols (-L.elimMatrixᵀ) (1 : Matrix (Fin k) (Fin k) (ZMod 2))).submatrix
        id L.varEquiv.symm := by rfl

/-- Basis vector `b_{w_i}` corresponding to the `i`-th column of `(-U')` stacked on `I_k`. -/
noncomputable def basisVector (i : Fin k) : V → ZMod 2 := L.genMatrix.row i

/-- Definitional unfolding of `basisVector`. -/
theorem basisVector_def (i : Fin k) : L.basisVector i = L.genMatrix.row i := by rfl

private lemma zmod_two_neg_eq_self (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

/-- Value of `L.basisVector i` on a dependent variable `L.depVar t` equals `U' t i`. -/
@[simp]
theorem basisVector_depVar (i : Fin k) (t : Fin m) :
    L.basisVector i (L.depVar t) = L.elimMatrix t i := by
  simp only [basisVector_def, genMatrix_def, Matrix.row_apply, Matrix.submatrix_apply, id_eq,
    depVar_def, Equiv.symm_apply_apply, Matrix.fromCols_apply_inl, Matrix.neg_apply,
    Matrix.transpose_apply]
  exact zmod_two_neg_eq_self _

/-- Value of `L.basisVector i` on an independent variable `L.indepVar j`. -/
@[simp]
theorem basisVector_indepVar (i j : Fin k) :
    L.basisVector i (L.indepVar j) = if i = j then 1 else 0 := by
  simp [basisVector_def, genMatrix_def, indepVar_def, Matrix.one_apply]

/-- `T = L.depMatrix` is upper unitriangular. -/
theorem isUpperUnitriangular_depMatrix : L.depMatrix.IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun s t hts ↦ ?_, fun t ↦ ?_⟩
  · rw [depMatrix_apply, TannerGraph.toBinaryMatrix_apply]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (L.not_adj_gt s t hts)
  · rw [depMatrix_apply, TannerGraph.toBinaryMatrix_apply]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (L.adj_diag t) h

/-- `T = L.depMatrix` is a unit in `Matrix (Fin m) (Fin m) (ZMod 2)`. -/
theorem isUnit_depMatrix : IsUnit L.depMatrix :=
  (Matrix.isUnit_iff_isUnit_det L.depMatrix).mpr L.isUpperUnitriangular_depMatrix.isUnit_det

/-- `T⁻¹` is upper unitriangular. -/
theorem isUpperUnitriangular_inv_depMatrix : L.depMatrix⁻¹.IsUpperUnitriangular :=
  L.isUpperUnitriangular_depMatrix.inv

/-- `T⁻¹` is a unit in `Matrix (Fin m) (Fin m) (ZMod 2)`. -/
theorem isUnit_inv_depMatrix : IsUnit L.depMatrix⁻¹ :=
  (Matrix.isUnit_iff_isUnit_det L.depMatrix⁻¹).mpr L.isUpperUnitriangular_inv_depMatrix.isUnit_det

/-- `L.permCheckMatrix` equals `(T | U)`. -/
theorem permCheckMatrix_eq_fromCols :
    L.permCheckMatrix = Matrix.fromCols L.depMatrix L.indepMatrix := by
  ext s (t | i)
  · simp [permCheckMatrix_def, depMatrix_apply, check_def, depVar_def]
  · simp [permCheckMatrix_def, indepMatrix_apply, check_def, indepVar_def]

/-- Multiplying `(T | U)` on the left by `T⁻¹` yields `(I_m | U')`. -/
theorem inv_depMatrix_mul_permCheckMatrix :
    L.depMatrix⁻¹ * L.permCheckMatrix =
      Matrix.fromCols (1 : Matrix (Fin m) (Fin m) (ZMod 2)) L.elimMatrix := by
  rw [L.permCheckMatrix_eq_fromCols]
  ext s (t | i)
  · simp only [Matrix.mul_apply, Matrix.fromCols_apply_inl]
    have hinv : L.depMatrix⁻¹ * L.depMatrix = 1 :=
      Matrix.nonsing_inv_mul _ L.isUpperUnitriangular_depMatrix.isUnit_det
    exact congrFun (congrFun hinv s) t
  · simp only [Matrix.mul_apply, Matrix.fromCols_apply_inr, elimMatrix_def]

/-- Row elimination preserves the checked code: `(T | U).checkedBy = [-U'ᵀ | I_k].generatedBy`. -/
theorem checkedBy_permCheckMatrix_eq_generatedBy :
    L.permCheckMatrix.checkedBy =
      (Matrix.fromCols (-L.elimMatrixᵀ) (1 : Matrix (Fin k) (Fin k) (ZMod 2))).generatedBy := by
  rw [← Matrix.checkedBy_mul_of_isUnit L.isUnit_inv_depMatrix L.permCheckMatrix,
    L.inv_depMatrix_mul_permCheckMatrix]
  ext x
  simp only [Matrix.mem_checkedBy_iff, Matrix.mem_generatedBy_iff, Matrix.fromCols_mulVec,
    Matrix.one_mulVec, Matrix.vecMul_fromCols, Matrix.vecMul_one, Matrix.vecMul_neg,
    Matrix.vecMul_transpose]
  constructor
  · intro hx
    refine ⟨x ∘ Sum.inr, ?_⟩
    ext (t | i)
    · have h1 := congrFun hx t
      simp only [Pi.add_apply, Pi.zero_apply, Function.comp_apply] at h1
      simpa [Function.comp_apply, zmod_two_neg_eq_self] using
        (eq_neg_of_add_eq_zero_left h1).symm
    · rfl
  · rintro ⟨a, rfl⟩
    ext t
    simp only [Pi.add_apply, Pi.zero_apply, Function.comp_apply]
    exact neg_add_cancel _

/-- `L.genMatrix` is a full-rank generator matrix of `G.toBinaryMatrix.checkedBy`. -/
theorem isGeneratorMatrix_genMatrix :
    G.toBinaryMatrix.checkedBy.IsGeneratorMatrix L.genMatrix := by
  rw [LinearCode.isGeneratorMatrix_def, genMatrix_def, Matrix.generatedBy_submatrix_equiv,
    ← L.checkedBy_permCheckMatrix_eq_generatedBy, permCheckMatrix_def]
  ext x
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply,
    Matrix.mem_checkedBy_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    ext c
    have h1 := congrFun hy (L.checkEquiv.symm c)
    rw [Matrix.mulVec, dotProduct] at h1 ⊢
    rw [← Equiv.sum_comp L.varEquiv]
    simpa using h1
  · intro hx
    refine ⟨x ∘ L.varEquiv, ?_, by ext v; simp⟩
    ext s
    have h1 := congrFun hx (L.checkEquiv s)
    rw [Matrix.mulVec, dotProduct] at h1 ⊢
    rw [← Equiv.sum_comp L.varEquiv] at h1
    exact h1

/-- The rows `L.basisVector` of `L.genMatrix` are linearly independent. -/
theorem linearIndependent_basisVector :
    LinearIndependent (ZMod 2) L.basisVector := by
  have hli := Matrix.linearIndependent_row_fromCols_one (-L.elimMatrixᵀ)
  let e : (Fin m ⊕ Fin k → ZMod 2) ≃ₗ[ZMod 2] (V → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) L.varEquiv.symm
  have hli' := hli.map' e.toLinearMap (LinearEquiv.ker _)
  convert hli' using 1
  ext i v
  rfl

/-- Every `L.basisVector i` belongs to the binary code `G.toBinaryMatrix.checkedBy`. -/
theorem basisVector_mem_checkedBy (i : Fin k) :
    L.basisVector i ∈ G.toBinaryMatrix.checkedBy := by
  rw [← (LinearCode.isGeneratorMatrix_def _ _).mp L.isGeneratorMatrix_genMatrix]
  exact Matrix.row_mem_generatedBy L.genMatrix i

/-- Explicit `Module.Basis (Fin k) (ZMod 2)` for `G.toBinaryMatrix.checkedBy` produced by `L`. -/
noncomputable def basis : Module.Basis (Fin k) (ZMod 2) G.toBinaryMatrix.checkedBy :=
  L.isGeneratorMatrix_genMatrix.basis L.linearIndependent_basisVector

/-- The `i`-th basis element coerces to `L.basisVector i`. -/
@[simp]
theorem coe_basis_apply (i : Fin k) :
    (L.basis i : V → ZMod 2) = L.basisVector i :=
  L.isGeneratorMatrix_genMatrix.coe_basis_apply L.linearIndependent_basisVector i

/-- Dimension of `G.toBinaryMatrix.checkedBy` equals the number `k` of independent variables. -/
theorem finrank_checkedBy_eq (L : LeafRemovalOrder G m k) :
    Module.finrank (ZMod 2) G.toBinaryMatrix.checkedBy = k := by
  simpa using Module.finrank_eq_card_basis L.basis

end LeafRemovalOrder

end LeafRemovalDecomposition

/-! ### 2. Row-Operation Trees `B_t` under `vnDegree ≤ 2` -/

section RowOperationTrees

namespace LeafRemovalOrder

section ParentAndAncestors

variable {V F : Type*} [Fintype V] [Fintype F] {G : TannerGraph V F} {m k : ℕ}

/-- Unique earlier check index `t < s` adjacent to `L.depVar s`, if one exists. -/
def parent? (L : LeafRemovalOrder G m k) (s : Fin m) : Option (Fin m) :=
  (List.finRange m).find? fun t ↦ decide (t < s ∧ G.adj (L.depVar s) (L.check t))

/-- Definitional unfolding of `parent?`. -/
theorem parent?_def (L : LeafRemovalOrder G m k) (s : Fin m) :
    L.parent? s =
      (List.finRange m).find? fun t ↦ decide (t < s ∧ G.adj (L.depVar s) (L.check t)) := by
  rfl

/-- If `L.parent? s = some p`, then `p < s`. -/
theorem parent?_lt (L : LeafRemovalOrder G m k) {s p : Fin m} (h : L.parent? s = some p) :
    p < s := by
  have hf := List.find?_some h; simp only [decide_eq_true_eq] at hf; exact hf.1

/-- If `L.parent? s = some p`, then `G.adj (L.depVar s) (L.check p)`. -/
theorem parent?_adj (L : LeafRemovalOrder G m k) {s p : Fin m} (h : L.parent? s = some p) :
    G.adj (L.depVar s) (L.check p) := by
  have hf := List.find?_some h; simp only [decide_eq_true_eq] at hf; exact hf.2

/-- When all variables have degree `≤ 2`, `L.parent? s = some t` iff `t < s` and
`G.adj (L.depVar s) (L.check t)`. -/
theorem parent?_eq_some_iff (L : LeafRemovalOrder G m k) (hdeg : ∀ v : V, G.vnDegree v ≤ 2)
    {s t : Fin m} :
    L.parent? s = some t ↔ t < s ∧ G.adj (L.depVar s) (L.check t) := by
  constructor
  · intro h; exact ⟨L.parent?_lt h, L.parent?_adj h⟩
  · rintro ⟨hts, hadj⟩
    have hsome : (L.parent? s).isSome :=
      List.find?_isSome.mpr ⟨t, List.mem_finRange t, by simp [hts, hadj]⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsome
    by_cases hpt : p = t
    · simpa [hpt] using hp
    · classical
      have hps : p < s := L.parent?_lt hp
      have hadjp : G.adj (L.depVar s) (L.check p) := L.parent?_adj hp
      have hsub : {L.check p, L.check t, L.check s} ⊆ G.checkNeighbors (L.depVar s) := by
        intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · exact (G.mem_checkNeighbors _ _).mpr hadjp
        · exact (G.mem_checkNeighbors _ _).mpr hadj
        · exact (G.mem_checkNeighbors _ _).mpr (L.adj_diag s)
      have hne1 : L.check p ≠ L.check t := fun h ↦ hpt (L.checkEquiv.injective h)
      have hne2 : L.check p ≠ L.check s := fun h ↦ (ne_of_lt hps) (L.checkEquiv.injective h)
      have hne3 : L.check t ≠ L.check s := fun h ↦ (ne_of_lt hts) (L.checkEquiv.injective h)
      have hcard3 : ({L.check p, L.check t, L.check s} : Finset F).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
      have hle : 3 ≤ G.vnDegree (L.depVar s) := by
        rw [G.vnDegree_def, ← hcard3]; exact Finset.card_le_card hsub
      exact absurd (hle.trans (hdeg (L.depVar s))) (by decide)

/-- Ancestor relation in the parent forest: `t` is an ancestor of `s` iff `t = s` or `t` is an
ancestor of `L.parent? s`. -/
def isAncestor (L : LeafRemovalOrder G m k) (t s : Fin m) : Bool :=
  if t == s then true
  else
    match h : L.parent? s with
    | none => false
    | some p => by
      have hlt : p.1 < s.1 := L.parent?_lt h
      exact L.isAncestor t p
termination_by s.1

/-- Reflexivity of `isAncestor`. -/
@[simp]
theorem isAncestor_self (L : LeafRemovalOrder G m k) (s : Fin m) :
    L.isAncestor s s = true := by rw [isAncestor]; simp

/-- If `L.parent? s = none`, only `s` is an ancestor of `s`. -/
theorem isAncestor_eq_false_of_parent_none (L : LeafRemovalOrder G m k) {t s : Fin m}
    (hp : L.parent? s = none) (hne : t ≠ s) : L.isAncestor t s = false := by
  rw [isAncestor]; simp only [beq_iff_eq, hne, ↓reduceIte]
  split
  · rfl
  · rename_i hp'; rw [hp] at hp'; contradiction

/-- Unfolding `isAncestor t s` along `L.parent? s = some p` when `t ≠ s`. -/
theorem isAncestor_of_parent_some (L : LeafRemovalOrder G m k) {t s p : Fin m}
    (hp : L.parent? s = some p) (hne : t ≠ s) :
    L.isAncestor t s = L.isAncestor t p := by
  rw [isAncestor]; simp only [beq_iff_eq, hne, ↓reduceIte]
  split
  · rename_i hp'; rw [hp] at hp'; contradiction
  · rename_i p' hp'; rw [hp] at hp'; cases hp'; rfl

/-- Ancestor index is at most descendant index. -/
theorem le_of_isAncestor (L : LeafRemovalOrder G m k) :
    ∀ {t s : Fin m}, L.isAncestor t s = true → t ≤ s
  | t, s, h => by
    by_cases hts : t = s
    · subst hts; exact le_rfl
    · rw [isAncestor] at h; simp only [beq_iff_eq, hts, ↓reduceIte] at h
      split at h
      · contradiction
      · rename_i p hp; have hlt : p.1 < s.1 := L.parent?_lt hp
        exact (L.le_of_isAncestor h).trans (le_of_lt (L.parent?_lt hp))
termination_by _ s _ => s.1

/-- Transitivity of `isAncestor`. -/
theorem isAncestor_trans (L : LeafRemovalOrder G m k) :
    ∀ {r t s : Fin m}, L.isAncestor r t = true → L.isAncestor t s = true →
      L.isAncestor r s = true
  | r, t, s, h1, h2 => by
    by_cases hts : t = s
    · subst hts; exact h1
    · rw [isAncestor] at h2; simp only [beq_iff_eq, hts, ↓reduceIte] at h2
      split at h2
      · contradiction
      · rename_i p hp; have hlt : p.1 < s.1 := L.parent?_lt hp
        have hrp := L.isAncestor_trans h1 h2
        by_cases hrs : r = s
        · subst hrs; exact L.isAncestor_self r
        · rw [L.isAncestor_of_parent_some hp hrs]; exact hrp
termination_by _ _ s _ _ => s.1

/-- Two ancestors of a common node `s` are comparable. -/
theorem isAncestor_or_isAncestor_of_isAncestor (L : LeafRemovalOrder G m k) :
    ∀ {t₁ t₂ s : Fin m}, L.isAncestor t₁ s = true → L.isAncestor t₂ s = true →
      L.isAncestor t₁ t₂ = true ∨ L.isAncestor t₂ t₁ = true
  | t₁, t₂, s, h1, h2 => by
    by_cases hs1 : t₁ = s
    · subst hs1; exact Or.inr h2
    · by_cases hs2 : t₂ = s
      · subst hs2; exact Or.inl h1
      · cases hp : L.parent? s with
        | none => rw [L.isAncestor_eq_false_of_parent_none hp hs1] at h1; contradiction
        | some p =>
          have hlt : p.1 < s.1 := L.parent?_lt hp
          rw [L.isAncestor_of_parent_some hp hs1] at h1
          rw [L.isAncestor_of_parent_some hp hs2] at h2
          exact L.isAncestor_or_isAncestor_of_isAncestor h1 h2
termination_by _ _ s _ _ => s.1

end ParentAndAncestors

variable {V F : Type*} [Fintype V] [Fintype F] {G : TannerGraph V F} {m k : ℕ}
  (L : LeafRemovalOrder G m k)

/-- Row-operation tree `B_t` (`{s : Fin m | t < s ∧ L.isAncestor t s}`). -/
def treeOpSet (t : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun s ↦ t < s ∧ L.isAncestor t s = true

/-- Definitional unfolding of `treeOpSet`. -/
theorem treeOpSet_def (t : Fin m) :
    L.treeOpSet t = Finset.univ.filter fun s ↦ t < s ∧ L.isAncestor t s = true := by rfl

/-- Membership in `L.treeOpSet t`. -/
@[simp]
theorem mem_treeOpSet (t s : Fin m) :
    s ∈ L.treeOpSet t ↔ t < s ∧ L.isAncestor t s = true := by simp [treeOpSet_def]

/-- Ancestor check indices along the path from the root to `s` (inclusive). -/
def ancestorChecks (s : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun r ↦ L.isAncestor r s = true

/-- Definitional unfolding of `ancestorChecks`. -/
theorem ancestorChecks_def (s : Fin m) :
    L.ancestorChecks s = Finset.univ.filter fun r ↦ L.isAncestor r s = true := by rfl

/-- Membership in `L.ancestorChecks s`. -/
@[simp]
theorem mem_ancestorChecks (r s : Fin m) :
    r ∈ L.ancestorChecks s ↔ L.isAncestor r s = true := by simp [ancestorChecks_def]

/-- `s` always belongs to `L.ancestorChecks s`. -/
theorem self_mem_ancestorChecks (s : Fin m) : s ∈ L.ancestorChecks s := by
  simp [mem_ancestorChecks]

/-- When `L.parent? s = none`, `L.ancestorChecks s = {s}`. -/
theorem ancestorChecks_eq_singleton_of_parent_none {s : Fin m} (hp : L.parent? s = none) :
    L.ancestorChecks s = {s} := by
  ext r; simp only [mem_ancestorChecks, Finset.mem_singleton]
  refine ⟨fun hr ↦ ?_, fun h ↦ h ▸ L.isAncestor_self _⟩
  by_contra hne; rw [L.isAncestor_eq_false_of_parent_none hp hne] at hr; contradiction

/-- When `L.parent? s = some p`, `L.ancestorChecks s = insert s (L.ancestorChecks p)`. -/
theorem ancestorChecks_eq_insert_of_parent_some {s p : Fin m} (hp : L.parent? s = some p) :
    L.ancestorChecks s = insert s (L.ancestorChecks p) := by
  ext r; simp only [mem_ancestorChecks, Finset.mem_insert]
  by_cases hrs : r = s
  · subst hrs; simp
  · simp [hrs, L.isAncestor_of_parent_some hp hrs]

/-- Dependent variables along the ancestor path ending at `s`. -/
def ancestorVars [DecidableEq V] (s : Fin m) : Finset V :=
  (L.ancestorChecks s).image L.depVar

/-- Definitional unfolding of `ancestorVars`. -/
theorem ancestorVars_def [DecidableEq V] (s : Fin m) :
    L.ancestorVars s = (L.ancestorChecks s).image L.depVar := by rfl

private lemma depMatrix_eq_zero_of_ne_parent (hdeg : ∀ v : V, G.vnDegree v ≤ 2)
    {r b : Fin m} (hrb : r ≠ b) (hnot : ∀ p, L.parent? b = some p → r ≠ p) :
    L.depMatrix r b = 0 := by
  rw [depMatrix_apply, TannerGraph.toBinaryMatrix_apply]
  refine ite_eq_right_iff.mpr fun hadj ↦ False.elim ?_
  rcases lt_trichotomy r b with hlt | rfl | hgt
  · exact absurd rfl (hnot r ((L.parent?_eq_some_iff hdeg).mpr ⟨hlt, hadj⟩))
  · exact absurd rfl hrb
  · exact L.not_adj_gt r b hgt hadj

private lemma depMatrix_eq_one_of_adj {r b : Fin m} (hadj : G.adj (L.depVar b) (L.check r)) :
    L.depMatrix r b = 1 := by
  rw [depMatrix_apply, TannerGraph.toBinaryMatrix_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hadj h

/-- When all variables have degree `≤ 2`, `(T⁻¹) t s = 1` iff `L.isAncestor t s`. -/
theorem inv_depMatrix_apply (hdeg : ∀ v : V, G.vnDegree v ≤ 2) (t s : Fin m) :
    L.depMatrix⁻¹ t s = if L.isAncestor t s = true then 1 else 0 := by
  let M : Matrix (Fin m) (Fin m) (ZMod 2) :=
    Matrix.of fun a b ↦ if L.isAncestor a b = true then 1 else 0
  have hmul : M * L.depMatrix = 1 := by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
    cases hp : L.parent? b with
    | none =>
      have hsum : (∑ r : Fin m, M a r * L.depMatrix r b) = M a b * L.depMatrix b b := by
        refine Finset.sum_eq_single b (fun r _ hrb ↦ ?_) (fun hb ↦ absurd (Finset.mem_univ b) hb)
        rw [L.depMatrix_eq_zero_of_ne_parent hdeg hrb
          (fun p hp' ↦ by rw [hp] at hp'; cases hp'), mul_zero]
      rw [hsum, L.depMatrix_eq_one_of_adj (L.adj_diag b), mul_one]
      dsimp only [M, Matrix.of_apply]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, L.isAncestor_eq_false_of_parent_none hp hab]
    | some p =>
      have hps : p < b := L.parent?_lt hp
      have hsum : (∑ r : Fin m, M a r * L.depMatrix r b) =
          M a p * L.depMatrix p b + M a b * L.depMatrix b b := by
        have hsub : ∀ r ∈ Finset.univ, r ∉ ({p, b} : Finset (Fin m)) →
            M a r * L.depMatrix r b = 0 := by
          intro r _ hr; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          rw [L.depMatrix_eq_zero_of_ne_parent hdeg hr.2
            (fun p' hp' ↦ by rw [hp] at hp'; cases hp'; exact hr.1), mul_zero]
        rw [← Finset.sum_subset (Finset.subset_univ ({p, b} : Finset (Fin m))) hsub,
          Finset.sum_pair (ne_of_lt hps)]
      rw [hsum, L.depMatrix_eq_one_of_adj (L.parent?_adj hp),
        L.depMatrix_eq_one_of_adj (L.adj_diag b), mul_one, mul_one]
      dsimp only [M, Matrix.of_apply]
      by_cases hab : a = b
      · subst hab
        have hfalse : L.isAncestor a p = false := by
          by_contra htrue
          exact absurd (L.le_of_isAncestor (Bool.eq_true_of_not_eq_false htrue)) (not_le_of_gt hps)
        simp [hfalse]
      · simp only [hab, ↓reduceIte, L.isAncestor_of_parent_some hp hab]
        cases L.isAncestor a p <;> decide
  have hinv_eq : L.depMatrix⁻¹ = M := by
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ L.isUpperUnitriangular_depMatrix.isUnit_det]
      using (congrArg (· * L.depMatrix⁻¹) hmul).symm
  rw [hinv_eq]; rfl

/-- `(T⁻¹) t s = 1` iff `s = t` or `s ∈ L.treeOpSet t` (`B_t`). -/
theorem inv_depMatrix_apply_eq_one_iff (hdeg : ∀ v : V, G.vnDegree v ≤ 2) (t s : Fin m) :
    L.depMatrix⁻¹ t s = 1 ↔ s = t ∨ s ∈ L.treeOpSet t := by
  rw [L.inv_depMatrix_apply hdeg t s]
  constructor
  · intro h
    have hanc : L.isAncestor t s = true := by
      by_contra hfalse; simp [Bool.eq_false_of_not_eq_true hfalse] at h
    rcases eq_or_lt_of_le (L.le_of_isAncestor hanc) with hts | hlt
    · exact Or.inl hts.symm
    · exact Or.inr ((L.mem_treeOpSet t s).mpr ⟨hlt, hanc⟩)
  · rintro (rfl | hs)
    · simp
    · obtain ⟨_, hanc⟩ := (L.mem_treeOpSet t s).mp hs; simp [hanc]

/-- Row operation formula: `L_t + ∑_{s ∈ B_t} L_s = e_t`. -/
theorem depMatrix_row_add_sum_treeOpSet (hdeg : ∀ v : V, G.vnDegree v ≤ 2) (t : Fin m) :
    L.depMatrix.row t + ∑ s ∈ L.treeOpSet t, L.depMatrix.row s = Pi.single t (1 : ZMod 2) := by
  ext j; simp only [Pi.add_apply, Finset.sum_apply, Matrix.row_apply]
  have hid : (L.depMatrix⁻¹ * L.depMatrix) t j =
      (Pi.single t (1 : ZMod 2) : Fin m → ZMod 2) j := by
    rw [Matrix.nonsing_inv_mul _ L.isUpperUnitriangular_depMatrix.isUnit_det, Matrix.one_apply]
    by_cases htj : t = j <;> simp [htj, Ne.symm]
  rw [← hid, Matrix.mul_apply]
  have hsub : ∀ s ∈ Finset.univ, s ∉ insert t (L.treeOpSet t) →
      L.depMatrix⁻¹ t s * L.depMatrix s j = 0 := by
    intro s _ hs; rw [Finset.mem_insert, not_or] at hs
    have hne1 : L.depMatrix⁻¹ t s ≠ 1 := by
      rw [Ne, L.inv_depMatrix_apply_eq_one_iff hdeg, not_or]; exact hs
    have hzero : L.depMatrix⁻¹ t s = 0 := by
      generalize L.depMatrix⁻¹ t s = x at hne1
      fin_cases x <;> first | rfl | exact absurd rfl hne1
    simp [hzero]
  rw [← Finset.sum_subset (Finset.subset_univ (insert t (L.treeOpSet t))) hsub,
    Finset.sum_insert (by simp : t ∉ L.treeOpSet t),
    (L.inv_depMatrix_apply_eq_one_iff hdeg t t).mpr (Or.inl rfl), one_mul]
  congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [(L.inv_depMatrix_apply_eq_one_iff hdeg t s).mpr (Or.inr hs), one_mul]

/-- Recursive tree characterization of the row-operation tree `B_t`. -/
theorem mem_treeOpSet_iff_parent {t s : Fin m} :
    s ∈ L.treeOpSet t ↔ ∃ p, L.parent? s = some p ∧ (p = t ∨ p ∈ L.treeOpSet t) := by
  constructor
  · intro hs; obtain ⟨hlt, hanc⟩ := (L.mem_treeOpSet t s).mp hs; have hne : t ≠ s := ne_of_lt hlt
    by_cases hp : L.parent? s = none
    · rw [L.isAncestor_eq_false_of_parent_none hp hne] at hanc; contradiction
    · obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hp
      rw [L.isAncestor_of_parent_some hp hne] at hanc
      rcases eq_or_lt_of_le (L.le_of_isAncestor hanc) with htp | hlt'
      · exact ⟨p, hp, Or.inl htp.symm⟩
      · exact ⟨p, hp, Or.inr ((L.mem_treeOpSet t p).mpr ⟨hlt', hanc⟩)⟩
  · rintro ⟨p, hp, rfl | hmem⟩
    · refine (L.mem_treeOpSet p s).mpr ⟨L.parent?_lt hp, ?_⟩
      rw [L.isAncestor_of_parent_some hp (ne_of_lt (L.parent?_lt hp))]; exact L.isAncestor_self p
    · obtain ⟨hlt, hanc⟩ := (L.mem_treeOpSet t p).mp hmem
      refine (L.mem_treeOpSet t s).mpr ⟨hlt.trans (L.parent?_lt hp), ?_⟩
      rw [L.isAncestor_of_parent_some hp (ne_of_lt (hlt.trans (L.parent?_lt hp)))]; exact hanc

/-- Row-operation trees rooted at incomparable nodes (e.g., distinct initial leaves) are
disjoint. -/
theorem disjoint_treeOpSet_of_incomp {t₁ t₂ : Fin m}
    (h12 : L.isAncestor t₁ t₂ = false) (h21 : L.isAncestor t₂ t₁ = false) :
    Disjoint (L.treeOpSet t₁) (L.treeOpSet t₂) := by
  rw [Finset.disjoint_left]; intro s hs1 hs2
  obtain ⟨_, ha1⟩ := (L.mem_treeOpSet t₁ s).mp hs1
  obtain ⟨_, ha2⟩ := (L.mem_treeOpSet t₂ s).mp hs2
  rcases L.isAncestor_or_isAncestor_of_isAncestor ha1 ha2 with h | h
  · rw [h] at h12; contradiction
  · rw [h] at h21; contradiction

/-- Shared prefix of two ancestor chains: any common ancestor `r` carries its full ancestor chain
inside the intersection. -/
theorem ancestorChecks_subset_inter {r s t : Fin m}
    (hr : r ∈ L.ancestorChecks s ∩ L.ancestorChecks t) :
    L.ancestorChecks r ⊆ L.ancestorChecks s ∩ L.ancestorChecks t := by
  intro u hu; rw [Finset.mem_inter, mem_ancestorChecks, mem_ancestorChecks] at hr ⊢
  rw [mem_ancestorChecks] at hu; exact ⟨L.isAncestor_trans hu hr.1, L.isAncestor_trans hu hr.2⟩

end LeafRemovalOrder

end RowOperationTrees

/-! ### 3. Basis Support `symmDiff`, Depth-Ordered LR, and Weight Bound -/

section DepthOrderedWeightBound

namespace LeafRemovalOrder

variable {V F : Type*} [Fintype V] [Fintype F] {G : TannerGraph V F} {m k : ℕ}

section WithL

variable (L : LeafRemovalOrder G m k)

private lemma hammingNorm_eq_card_filter (x : V → ZMod 2) :
    hammingNorm x = (Finset.univ.filter fun v ↦ x v ≠ 0).card := by
  classical
  rw [TauCeti.hammingNorm_eq_card_toFinset_support]; congr 1; ext v; simp

private lemma elimMatrix_apply_eq_sum_filter (r : Fin m) (i : Fin k) :
    L.elimMatrix r i =
      ∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ G.adj (L.indepVar i) (L.check s)),
        L.depMatrix⁻¹ r s := by
  classical
  rw [elimMatrix_def, Matrix.mul_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hadj : G.adj (L.indepVar i) (L.check s) <;>
    simp [indepMatrix_apply, TannerGraph.toBinaryMatrix_apply, hadj]

private lemma indepVar_not_mem_ancestorVars [DecidableEq V] (j : Fin k) (s : Fin m) :
    L.indepVar j ∉ L.ancestorVars s := by
  simp only [ancestorVars_def, Finset.mem_image, not_exists, not_and]
  exact fun u _ ↦ L.depVar_ne_indepVar u j

/-- Support of `L.basisVector i` when `L.indepVar i` has degree `0`. -/
theorem support_basisVector_of_vnDegree_eq_zero {i : Fin k}
    (hdeg0 : G.vnDegree (L.indepVar i) = 0) :
    (Finset.univ.filter fun v ↦ L.basisVector i v ≠ 0) = {L.indepVar i} := by
  classical
  have hfilt : Finset.univ.filter (fun s : Fin m ↦ G.adj (L.indepVar i) (L.check s)) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun s _ hadj ↦ ?_
    have hc : 0 < G.vnDegree (L.indepVar i) := by
      rw [G.vnDegree_def]; exact Finset.card_pos.mpr ⟨_, (G.mem_checkNeighbors _ _).mpr hadj⟩
    omega
  ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  obtain ⟨z, rfl⟩ := L.varEquiv.surjective v
  rcases z with r | j
  · rw [← L.depVar_def r, L.basisVector_depVar, L.elimMatrix_apply_eq_sum_filter, hfilt]
    simp [L.depVar_ne_indepVar r i]
  · rw [← L.indepVar_def j, L.basisVector_indepVar, L.indepVar_injective.eq_iff]
    by_cases hij : i = j <;> simp [hij, Ne.symm]

/-- Support of `L.basisVector i` when `L.indepVar i` has degree `1`. -/
theorem support_basisVector_of_vnDegree_eq_one [DecidableEq V] (hdeg : ∀ v : V, G.vnDegree v ≤ 2)
    {i : Fin k} (hdeg1 : G.vnDegree (L.indepVar i) = 1) {t : Fin m}
    (hadj : G.adj (L.indepVar i) (L.check t)) :
    (Finset.univ.filter fun v ↦ L.basisVector i v ≠ 0) =
      insert (L.indepVar i) (L.ancestorVars t) := by
  classical
  have hpair : G.checkNeighbors (L.indepVar i) = {L.check t} := by
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (by rw [← G.vnDegree_def, hdeg1])
    have htc := (G.mem_checkNeighbors _ _).mpr hadj
    rw [hc, Finset.mem_singleton] at htc; rwa [htc]
  have hfilt : Finset.univ.filter (fun s : Fin m ↦ G.adj (L.indepVar i) (L.check s)) = {t} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [← G.mem_checkNeighbors, hpair, Finset.mem_singleton, L.check_injective.eq_iff]
  ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  obtain ⟨z, rfl⟩ := L.varEquiv.surjective v
  rcases z with r | j
  · rw [← L.depVar_def r, L.basisVector_depVar, L.elimMatrix_apply_eq_sum_filter, hfilt,
      Finset.sum_singleton, L.inv_depMatrix_apply hdeg r t]
    have hanc : L.depVar r ∈ L.ancestorVars t ↔ L.isAncestor r t = true := by
      simp [ancestorVars_def, L.depVar_injective.eq_iff]
    by_cases hrt : L.isAncestor r t = true <;> simp [hrt, hanc, L.depVar_ne_indepVar r i]
  · rw [← L.indepVar_def j, L.basisVector_indepVar]
    by_cases hij : i = j <;>
      simp [hij, L.indepVar_not_mem_ancestorVars j t, L.indepVar_injective.eq_iff, Ne.symm]

/-- Unconditional symmetric-difference support formula for `L.basisVector i` when `w_i` has
degree `2`. -/
theorem support_basisVector_of_vnDegree_eq_two [DecidableEq V] (hdeg : ∀ v : V, G.vnDegree v ≤ 2)
    {i : Fin k} (hdeg2 : G.vnDegree (L.indepVar i) = 2) {s t : Fin m}
    (hadjs : G.adj (L.indepVar i) (L.check s)) (hadjt : G.adj (L.indepVar i) (L.check t))
    (hne : s ≠ t) :
    (Finset.univ.filter fun v ↦ L.basisVector i v ≠ 0) =
      insert (L.indepVar i) (symmDiff (L.ancestorVars s) (L.ancestorVars t)) := by
  classical
  have hpair : G.checkNeighbors (L.indepVar i) = {L.check s, L.check t} := by
    refine (Finset.eq_of_subset_of_card_le (fun c hc ↦ ?_) ?_).symm
    · rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact (G.mem_checkNeighbors _ _).mpr hadjs
      · rw [Finset.mem_singleton.mp hc']; exact (G.mem_checkNeighbors _ _).mpr hadjt
    · rw [Finset.card_pair (L.check_injective.ne hne), ← G.vnDegree_def, hdeg2]
  have hfilt :
      Finset.univ.filter (fun u : Fin m ↦ G.adj (L.indepVar i) (L.check u)) = {s, t} := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [← G.mem_checkNeighbors, hpair, Finset.mem_insert, Finset.mem_singleton,
      L.check_injective.eq_iff, L.check_injective.eq_iff]
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_symmDiff]
  obtain ⟨z, rfl⟩ := L.varEquiv.surjective v
  rcases z with r | j
  · rw [← L.depVar_def r, L.basisVector_depVar, L.elimMatrix_apply_eq_sum_filter, hfilt,
      Finset.sum_pair hne, L.inv_depMatrix_apply hdeg r s, L.inv_depMatrix_apply hdeg r t]
    have hmem_s : L.depVar r ∈ L.ancestorVars s ↔ L.isAncestor r s = true := by
      simp [ancestorVars_def, L.depVar_injective.eq_iff]
    have hmem_t : L.depVar r ∈ L.ancestorVars t ↔ L.isAncestor r t = true := by
      simp [ancestorVars_def, L.depVar_injective.eq_iff]
    simp only [L.depVar_ne_indepVar r i, false_or, hmem_s, hmem_t]
    cases L.isAncestor r s <;> cases L.isAncestor r t <;> decide
  · rw [← L.indepVar_def j, L.basisVector_indepVar]
    by_cases hij : i = j <;> simp [hij, L.indepVar_not_mem_ancestorVars j s,
      L.indepVar_not_mem_ancestorVars j t, L.indepVar_injective.eq_iff, Ne.symm]

private lemma depVar_vnDegree_eq_one_of_parent_none (hdeg : ∀ v : V, G.vnDegree v ≤ 2)
    {s : Fin m} (hp : L.parent? s = none) : G.vnDegree (L.depVar s) = 1 := by
  classical
  have hc : G.checkNeighbors (L.depVar s) = {L.check s} := by
    ext c; simp only [G.mem_checkNeighbors, Finset.mem_singleton]
    refine ⟨fun hadj ↦ ?_, fun h ↦ h ▸ L.adj_diag s⟩
    obtain ⟨r, rfl⟩ := L.checkEquiv.surjective c; rw [← L.check_def r] at hadj ⊢
    rcases lt_trichotomy r s with hlt | rfl | hgt
    · have hsome := (L.parent?_eq_some_iff hdeg).mpr ⟨hlt, hadj⟩
      rw [hp] at hsome; contradiction
    · rfl
    · exact absurd hadj (L.not_adj_gt r s hgt)
  rw [G.vnDegree_def, hc, Finset.card_singleton]

private lemma checkNeighbors_depVar_of_parent_some [DecidableEq F]
    (hdeg : ∀ v : V, G.vnDegree v ≤ 2) {s p : Fin m} (hp : L.parent? s = some p) :
    G.checkNeighbors (L.depVar s) = {L.check p, L.check s} := by
  have hne : L.check p ≠ L.check s := L.check_injective.ne (ne_of_lt (L.parent?_lt hp))
  refine (Finset.eq_of_subset_of_card_le (fun c hc ↦ ?_) ?_).symm
  · rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact (G.mem_checkNeighbors _ _).mpr (L.parent?_adj hp)
    · rw [Finset.mem_singleton.mp hc']; exact (G.mem_checkNeighbors _ _).mpr (L.adj_diag s)
  · rw [Finset.card_pair hne, ← G.vnDegree_def]; exact hdeg (L.depVar s)

/-- Depth-ordered Leaf Removal condition: at every step `t`, the chosen leaf `v_t = L.depVar t`
minimizes `leafDepth G` among all remaining degree-`1` variables. -/
def IsDepthOrdered : Prop :=
  ∀ (t : Fin m) (x : V),
    (∀ r : Fin m, r < t → x ≠ L.depVar r) →
    ((G.checkNeighbors x).filter (fun c ↦ t ≤ L.checkEquiv.symm c)).card = 1 →
    leafDepth G (L.depVar t) ≤ leafDepth G x

/-- Definitional unfolding of `IsDepthOrdered`. -/
theorem isDepthOrdered_def :
    L.IsDepthOrdered ↔
      ∀ (t : Fin m) (x : V),
        (∀ r : Fin m, r < t → x ≠ L.depVar r) →
        ((G.checkNeighbors x).filter (fun c ↦ t ≤ L.checkEquiv.symm c)).card = 1 →
        leafDepth G (L.depVar t) ≤ leafDepth G x := by rfl

private lemma leafDepth_depVar_le_of_not_removed (hord : L.IsDepthOrdered)
    (hdeg : ∀ v : V, G.vnDegree v ≤ 2) (t : Fin m) :
    ∀ {y : V} (p : VarLeafWalk G y),
      (∀ r : Fin m, r < t → y ≠ L.depVar r) →
      1 ≤ ((G.checkNeighbors y).filter (fun c ↦ t ≤ L.checkEquiv.symm c)).card →
      leafDepth G (L.depVar t) ≤ p.len
  | y, .leaf hleaf, hy_unrem, _ => by
    have hle : ((G.checkNeighbors y).filter (fun c ↦ t ≤ L.checkEquiv.symm c)).card ≤ 1 := by
      have := Finset.card_filter_le (G.checkNeighbors y) (fun c ↦ t ≤ L.checkEquiv.symm c)
      rwa [← G.vnDegree_def, hleaf] at this
    exact (hord t y hy_unrem (by omega)).trans
      (by simp [(leafDepth_eq_zero_iff G y).mpr hleaf])
  | y, .step (u := u) q c hadju hadjy, hy_unrem, _ => by
    have hle_deg : ((G.checkNeighbors y).filter (fun d ↦ t ≤ L.checkEquiv.symm d)).card ≤ 2 :=
      (Finset.card_filter_le _ _).trans (by rw [← G.vnDegree_def]; exact hdeg y)
    rcases Nat.eq_or_lt_of_le hle_deg with h2 | hlt2
    · have hsub_eq : (G.checkNeighbors y).filter (fun d ↦ t ≤ L.checkEquiv.symm d) =
          G.checkNeighbors y :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (by rw [h2, ← G.vnDegree_def]; exact hdeg y)
      have hcmem : c ∈ (G.checkNeighbors y).filter (fun d ↦ t ≤ L.checkEquiv.symm d) := by
        rw [hsub_eq]; exact (G.mem_checkNeighbors y c).mpr hadjy
      have htc : t ≤ L.checkEquiv.symm c := (Finset.mem_filter.mp hcmem).2
      have hu_unrem : ∀ r : Fin m, r < t → u ≠ L.depVar r := by
        rintro r hrt rfl
        have hbad := L.not_adj_gt (L.checkEquiv.symm c) r (hrt.trans_le htc)
        simp only [Equiv.apply_symm_apply] at hbad
        exact hbad hadju
      have hu_res :
          1 ≤ ((G.checkNeighbors u).filter (fun d ↦ t ≤ L.checkEquiv.symm d)).card :=
        Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨(G.mem_checkNeighbors u c).mpr hadju, htc⟩⟩
      exact (leafDepth_depVar_le_of_not_removed hord hdeg t q hu_unrem hu_res).trans
        (Nat.cast_le.mpr (by simp))
    · exact (hord t y hy_unrem (by omega)).trans (leafDepth_le (.step q c hadju hadjy))

/-- At step `s`, any variable `x` still adjacent to `L.check s` has
`leafDepth G (L.depVar s) ≤ leafDepth G x`. -/
theorem leafDepth_depVar_le_of_adj_check (hord : L.IsDepthOrdered)
    (hdeg : ∀ v : V, G.vnDegree v ≤ 2) {s : Fin m} {x : V} (hadj : G.adj x (L.check s)) :
    leafDepth G (L.depVar s) ≤ leafDepth G x := by
  classical
  have hx_unrem : ∀ r : Fin m, r < s → x ≠ L.depVar r := by
    rintro r hrs rfl
    exact L.not_adj_gt s r hrs hadj
  have hx_res : 1 ≤ ((G.checkNeighbors x).filter (fun c ↦ s ≤ L.checkEquiv.symm c)).card :=
    Finset.card_pos.mpr ⟨L.check s, Finset.mem_filter.mpr
      ⟨(G.mem_checkNeighbors x _).mpr hadj, by simp [check_def]⟩⟩
  by_cases htop : leafDepth G x = ⊤
  · simp [htop]
  · obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp htop
    have hd' := hd
    rw [leafDepth_def] at hd'
    obtain ⟨p, hp⟩ := eq_of_iInf_natCast_eq_coe hd'.symm
    exact (L.leafDepth_depVar_le_of_not_removed hord hdeg s p hx_unrem hx_res).trans
      (le_of_eq (by rw [hp, ← hd]; rfl))

end WithL

section RecursiveWalksAndDepth

private def walkToLeafOfCheck (L : LeafRemovalOrder G m k)
    (hdeg : ∀ v : V, G.vnDegree v ≤ 2) :
    ∀ {x : V} (s : Fin m), G.adj x (L.check s) → x ≠ L.depVar s →
      VarToLeafWalk G x (L.check s)
  | x, s, hadj, hne =>
    match hp : L.parent? s with
    | none =>
      .single hadj (L.adj_depVar_check s) hne (L.depVar_vnDegree_eq_one_of_parent_none hdeg hp)
    | some p =>
      have hne_dep : L.depVar s ≠ L.depVar p :=
        L.depVar_injective.ne (ne_of_gt (L.parent?_lt hp))
      have hne_chk : L.check s ≠ L.check p :=
        L.check_injective.ne (ne_of_gt (L.parent?_lt hp))
      .cons hadj (L.adj_depVar_check s) hne hne_chk
        (walkToLeafOfCheck L hdeg p (L.parent?_adj hp) hne_dep)
termination_by _ s _ _ => s.1
decreasing_by exact L.parent?_lt hp

private lemma vars_walkToLeafOfCheck (L : LeafRemovalOrder G m k) [DecidableEq V]
    (hdeg : ∀ v : V, G.vnDegree v ≤ 2) :
    ∀ {x : V} (s : Fin m) (hadj : G.adj x (L.check s)) (hne : x ≠ L.depVar s),
      (L.walkToLeafOfCheck hdeg s hadj hne).vars = insert x (L.ancestorVars s)
  | x, s, hadj, hne => by
    rw [walkToLeafOfCheck]
    split
    · rename_i hp
      rw [VarToLeafWalk.vars_single, L.ancestorVars_def,
        L.ancestorChecks_eq_singleton_of_parent_none hp, Finset.image_singleton]
    · rename_i p hp
      have hlt : p.1 < s.1 := L.parent?_lt hp
      have ih := L.vars_walkToLeafOfCheck hdeg p (L.parent?_adj hp)
        (L.depVar_injective.ne (ne_of_gt (L.parent?_lt hp)))
      rw [VarToLeafWalk.vars_cons, ih, L.ancestorVars_def p, L.ancestorVars_def s,
        L.ancestorChecks_eq_insert_of_parent_some hp, Finset.image_insert]
termination_by _ s _ _ => s.1

private lemma weight_walkToLeafOfCheck (L : LeafRemovalOrder G m k)
    (hdeg : ∀ v : V, G.vnDegree v ≤ 2) :
    ∀ {x : V} (s : Fin m) (hadj : G.adj x (L.check s)) (hne : x ≠ L.depVar s),
      (L.walkToLeafOfCheck hdeg s hadj hne).weight = (L.ancestorChecks s).card + 1
  | x, s, hadj, hne => by
    rw [walkToLeafOfCheck]
    split
    · rename_i hp
      rw [VarToLeafWalk.weight_single, L.ancestorChecks_eq_singleton_of_parent_none hp,
        Finset.card_singleton]
    · rename_i p hp
      have hlt : p.1 < s.1 := L.parent?_lt hp
      have ih := L.weight_walkToLeafOfCheck hdeg p (L.parent?_adj hp)
        (L.depVar_injective.ne (ne_of_gt (L.parent?_lt hp)))
      have hs_not : s ∉ L.ancestorChecks p := fun hmem ↦
        absurd (L.le_of_isAncestor ((L.mem_ancestorChecks s p).mp hmem))
          (not_le_of_gt (L.parent?_lt hp))
      rw [VarToLeafWalk.weight_cons, ih, L.ancestorChecks_eq_insert_of_parent_some hp,
        Finset.card_insert_of_notMem hs_not]
termination_by _ s _ _ => s.1

/-- Under depth-ordered LR, `leafDepth G (L.depVar s)` equals `(L.ancestorChecks s).card - 1`
(depth `0` on roots and incrementing by `1` per generation). -/
theorem leafDepth_depVar_eq_card_ancestorChecks_sub_one (L : LeafRemovalOrder G m k)
    (hord : L.IsDepthOrdered) (hdeg : ∀ v : V, G.vnDegree v ≤ 2) :
    ∀ s : Fin m, leafDepth G (L.depVar s) = (((L.ancestorChecks s).card - 1 : ℕ) : ℕ∞)
  | s => by
    match hp : L.parent? s with
    | none =>
      have hz := (leafDepth_eq_zero_iff G (L.depVar s)).mpr
        (L.depVar_vnDegree_eq_one_of_parent_none hdeg hp)
      rw [L.ancestorChecks_eq_singleton_of_parent_none hp, Finset.card_singleton]
      simpa using hz
    | some p =>
      classical
      have hlt : p.1 < s.1 := L.parent?_lt hp
      have hih := L.leafDepth_depVar_eq_card_ancestorChecks_sub_one hord hdeg p
      have hs_not : s ∉ L.ancestorChecks p := fun hmem ↦
        absurd (L.le_of_isAncestor ((L.mem_ancestorChecks s p).mp hmem))
          (not_le_of_gt (L.parent?_lt hp))
      have hcard_eq : (L.ancestorChecks s).card - 1 = (L.ancestorChecks p).card := by
        rw [L.ancestorChecks_eq_insert_of_parent_some hp, Finset.card_insert_of_notMem hs_not]
        omega
      have hp_pos : 1 ≤ (L.ancestorChecks p).card :=
        Finset.card_pos.mpr ⟨p, L.self_mem_ancestorChecks p⟩
      have hupper : leafDepth G (L.depVar s) ≤ leafDepth G (L.depVar p) + 1 :=
        leafDepth_le_add_one (L.adj_diag p) (L.parent?_adj hp)
      have hfin : leafDepth G (L.depVar s) ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [hih]; simp) hupper
      obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hfin
      have hd' := hd
      rw [leafDepth_def] at hd'
      obtain ⟨q, hq⟩ := eq_of_iInf_natCast_eq_coe hd'.symm
      have hlower : leafDepth G (L.depVar p) + 1 ≤ leafDepth G (L.depVar s) := by
        cases q with
        | leaf hleaf =>
          have hne_c := L.check_injective.ne (ne_of_lt (L.parent?_lt hp))
          rw [G.vnDegree_def, L.checkNeighbors_depVar_of_parent_some hdeg hp,
            Finset.card_pair hne_c] at hleaf
          omega
        | step q' c hadju hadjs =>
          have hc_eq : c = L.check p ∨ c = L.check s := by
            simpa [L.checkNeighbors_depVar_of_parent_some hdeg hp] using
              (G.mem_checkNeighbors (L.depVar s) c).mpr hadjs
          rcases hc_eq with rfl | rfl
          · have hle_u := (L.leafDepth_depVar_le_of_adj_check hord hdeg hadju).trans
              (leafDepth_le q')
            rw [← hd, ← hq, VarLeafWalk.len_step]
            push_cast
            exact add_le_add hle_u le_rfl
          · have hbad : leafDepth G (L.depVar s) ≤ q'.len :=
              (L.leafDepth_depVar_le_of_adj_check hord hdeg hadju).trans (leafDepth_le q')
            rw [← hd] at hbad
            have hq' : d ≤ q'.len := Nat.cast_le.mp hbad
            simp at hq
            omega
      rw [le_antisymm hupper hlower, hih, hcard_eq]
      norm_cast
      omega
termination_by s => s.1

end RecursiveWalksAndDepth

section WithL2

variable (L : LeafRemovalOrder G m k)

/-- Under depth-ordered LR, `shortestVarToLeafWeight G (L.indepVar i) (L.check s)` equals
`(L.ancestorChecks s).card + 1`. -/
theorem shortestVarToLeafWeight_eq_card_ancestorChecks_add_one (hord : L.IsDepthOrdered)
    (hdeg : ∀ v : V, G.vnDegree v ≤ 2) {i : Fin k} {s : Fin m}
    (hadj : G.adj (L.indepVar i) (L.check s)) :
    shortestVarToLeafWeight G (L.indepVar i) (L.check s) =
      (((L.ancestorChecks s).card + 1 : ℕ) : ℕ∞) := by
  have hne : L.indepVar i ≠ L.depVar s := (L.depVar_ne_indepVar s i).symm
  let q := L.walkToLeafOfCheck hdeg s hadj hne
  refine le_antisymm
    ((shortestVarToLeafWeight_le q).trans (by rw [L.weight_walkToLeafOfCheck hdeg s hadj hne])) ?_
  rw [shortestVarToLeafWeight_def]
  refine le_iInf fun p ↦ ?_
  obtain ⟨y, hadjy, _, hy⟩ := exists_tail_leafDepth_of_varToLeafWalk p
  have hdy := L.leafDepth_depVar_le_of_adj_check hord hdeg hadjy
  have hds := L.leafDepth_depVar_eq_card_ancestorChecks_sub_one hord hdeg s
  have hpos : 1 ≤ (L.ancestorChecks s).card :=
    Finset.card_pos.mpr ⟨s, L.self_mem_ancestorChecks s⟩
  have h1 : (((L.ancestorChecks s).card + 1 : ℕ) : ℕ∞) = leafDepth G (L.depVar s) + 2 := by
    rw [hds]; norm_cast; omega
  rw [h1]
  exact (add_le_add hdy le_rfl).trans hy

/-- Realizes `p*_{w_i → a_s}` with exact variable set
`insert (L.indepVar i) (L.ancestorVars s)`. -/
theorem exists_shortestVarToLeafWalk_of_isDepthOrdered (hord : L.IsDepthOrdered)
    (hdeg : ∀ v : V, G.vnDegree v ≤ 2) {i : Fin k} {s : Fin m}
    (hadj : G.adj (L.indepVar i) (L.check s)) :
    ∃ p : VarToLeafWalk G (L.indepVar i) (L.check s),
      (p.weight : ℕ∞) = shortestVarToLeafWeight G (L.indepVar i) (L.check s) ∧
        ∀ [DecidableEq V], p.vars = insert (L.indepVar i) (L.ancestorVars s) := by
  have hne := (L.depVar_ne_indepVar s i).symm
  refine ⟨L.walkToLeafOfCheck hdeg s hadj hne, ?_,
    fun {_} ↦ L.vars_walkToLeafOfCheck hdeg s hadj hne⟩
  rw [L.shortestVarToLeafWeight_eq_card_ancestorChecks_add_one hord hdeg hadj,
    L.weight_walkToLeafOfCheck hdeg s hadj hne]

/-- Exact basis-vector support theorem: for a degree-`2` independent variable `w_i` with
neighbors `{a, b}`, the support of `L.basisVector i` equals
`{w_i} ∪ (pa.vars ∆ pb.vars)` for shortest walks `pa, pb`. -/
theorem support_basisVector_eq_symmDiff_shortest [DecidableEq V] (hord : L.IsDepthOrdered)
    (hdeg : ∀ v : V, G.vnDegree v ≤ 2) {i : Fin k}
    (hdeg2 : G.vnDegree (L.indepVar i) = 2) {a b : F}
    (hadja : G.adj (L.indepVar i) a) (hadjb : G.adj (L.indepVar i) b) (hne : a ≠ b) :
    ∃ (pa : VarToLeafWalk G (L.indepVar i) a) (pb : VarToLeafWalk G (L.indepVar i) b),
      (pa.weight : ℕ∞) = shortestVarToLeafWeight G (L.indepVar i) a ∧
      (pb.weight : ℕ∞) = shortestVarToLeafWeight G (L.indepVar i) b ∧
      (Finset.univ.filter fun v ↦ L.basisVector i v ≠ 0) =
        insert (L.indepVar i) (symmDiff pa.vars pb.vars) := by
  obtain ⟨s, ha⟩ := L.checkEquiv.surjective a
  obtain ⟨t, hb⟩ := L.checkEquiv.surjective b
  rw [← check_def] at ha hb
  subst ha hb
  have hst : s ≠ t := fun h ↦ hne (congrArg L.check h)
  obtain ⟨pa, hpa_w, hpa_v⟩ := L.exists_shortestVarToLeafWalk_of_isDepthOrdered hord hdeg hadja
  obtain ⟨pb, hpb_w, hpb_v⟩ := L.exists_shortestVarToLeafWalk_of_isDepthOrdered hord hdeg hadjb
  have hsymm : symmDiff (insert (L.indepVar i) (L.ancestorVars s))
      (insert (L.indepVar i) (L.ancestorVars t)) =
      symmDiff (L.ancestorVars s) (L.ancestorVars t) := by
    ext v; simp only [Finset.mem_symmDiff, Finset.mem_insert]
    by_cases hv : v = L.indepVar i <;>
      simp [hv, L.indepVar_not_mem_ancestorVars i s, L.indepVar_not_mem_ancestorVars i t]
  refine ⟨pa, pb, hpa_w, hpb_w, ?_⟩
  rw [L.support_basisVector_of_vnDegree_eq_two hdeg hdeg2 hadja hadjb hst, hpa_v, hpb_v, hsymm]

/-- Degree-`1` independent variable support theorem: under depth-ordered LR, if `w_i` has
degree `1` with unique neighbor `a_t`, then `v_t` is also an initial leaf and `b_{w_i}` has
support `{w_i, v_t}` and Hamming weight `2`. -/
theorem support_basisVector_of_indep_vnDegree_eq_one [DecidableEq V] (hord : L.IsDepthOrdered)
    (hdeg : ∀ v : V, G.vnDegree v ≤ 2) {i : Fin k}
    (hdeg1 : G.vnDegree (L.indepVar i) = 1) {t : Fin m}
    (hadj : G.adj (L.indepVar i) (L.check t)) :
    leafDepth G (L.depVar t) = 0 ∧ G.vnDegree (L.depVar t) = 1 ∧
      (Finset.univ.filter fun v ↦ L.basisVector i v ≠ 0) = {L.indepVar i, L.depVar t} ∧
      hammingNorm (L.basisVector i) = 2 := by
  classical
  have hw0 : leafDepth G (L.indepVar i) = 0 := (leafDepth_eq_zero_iff G (L.indepVar i)).mpr hdeg1
  have hdt : leafDepth G (L.depVar t) = 0 :=
    le_antisymm ((L.leafDepth_depVar_le_of_adj_check hord hdeg hadj).trans hw0.le) bot_le
  have hvt1 : G.vnDegree (L.depVar t) = 1 := (leafDepth_eq_zero_iff G (L.depVar t)).mp hdt
  have hp_none : L.parent? t = none := by
    by_contra hne
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hne
    have hne_c := L.check_injective.ne (ne_of_lt (L.parent?_lt hp))
    rw [G.vnDegree_def, L.checkNeighbors_depVar_of_parent_some hdeg hp,
      Finset.card_pair hne_c] at hvt1; omega
  have hanc : L.ancestorVars t = {L.depVar t} := by
    rw [L.ancestorVars_def, L.ancestorChecks_eq_singleton_of_parent_none hp_none,
      Finset.image_singleton]
  have hsupp := L.support_basisVector_of_vnDegree_eq_one hdeg hdeg1 hadj
  rw [hanc] at hsupp
  refine ⟨hdt, hvt1, hsupp, ?_⟩
  rw [hammingNorm_eq_card_filter, hsupp, Finset.card_pair (L.depVar_ne_indepVar t i).symm]

/-- Hamming weight upper bound: for a degree-`2` independent variable `w_i` with neighbors
`{a, b}`, `hammingNorm (L.basisVector i)` is at most
`shortestVarToLeafWeight G (L.indepVar i) a + shortestVarToLeafWeight G (L.indepVar i) b`. -/
theorem hammingNorm_basisVector_le_of_isDepthOrdered (hord : L.IsDepthOrdered)
    (hdeg : ∀ v : V, G.vnDegree v ≤ 2) {i : Fin k}
    (hdeg2 : G.vnDegree (L.indepVar i) = 2) {a b : F}
    (hadja : G.adj (L.indepVar i) a) (hadjb : G.adj (L.indepVar i) b) (hne : a ≠ b) :
    (hammingNorm (L.basisVector i) : ℕ∞) ≤
      shortestVarToLeafWeight G (L.indepVar i) a +
        shortestVarToLeafWeight G (L.indepVar i) b := by
  classical
  obtain ⟨pa, pb, hpa_w, hpb_w, hsupp⟩ :=
    L.support_basisVector_eq_symmDiff_shortest hord hdeg hdeg2 hadja hadjb hne
  have hnorm : hammingNorm (L.basisVector i) ≤ pa.weight + pb.weight := by
    rw [hammingNorm_eq_card_filter, hsupp]
    have h1 := Finset.card_insert_le (L.indepVar i) (symmDiff pa.vars pb.vars)
    have hsub : symmDiff pa.vars pb.vars ⊆
        (pa.vars.erase (L.indepVar i)) ∪ (pb.vars.erase (L.indepVar i)) := by
      intro v hv
      rw [Finset.mem_symmDiff] at hv
      rw [Finset.mem_union, Finset.mem_erase, Finset.mem_erase]
      rcases hv with ⟨hva, hvb⟩ | ⟨hvb, hva⟩
      · exact Or.inl ⟨fun h ↦ hvb (h ▸ pb.mem_vars_self), hva⟩
      · exact Or.inr ⟨fun h ↦ hva (h ▸ pa.mem_vars_self), hvb⟩
    have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_erase_of_mem pa.mem_vars_self,
      Finset.card_erase_of_mem pb.mem_vars_self] at hcard_le
    have h3 := pa.card_vars_le_weight; have h4 := pb.card_vars_le_weight
    have ha2 := pa.two_le_weight; have hb2 := pb.two_le_weight; omega
  rw [← hpa_w, ← hpb_w]
  exact_mod_cast hnorm

/-- Unified Montanari–Semerjian upper bound: under depth-ordered LR with `∀ v, G.vnDegree v ≤ 2`,
for any `t ≥ G.edgeFinset.card`, every basis vector `L.basisVector i` has Hamming weight at most
the converged Montanari–Semerjian rearrangement bound. -/
theorem hammingNorm_basisVector_le_msRearrangeTotal [DecidableEq V] [DecidableEq F]
    (hord : L.IsDepthOrdered) (hdeg : ∀ v : V, G.vnDegree v ≤ 2)
    {t : ℕ} (ht : G.edgeFinset.card ≤ t) (i : Fin k) :
    (hammingNorm (L.basisVector i) : ℕ∞) ≤
      msRearrangeTotal G (msRearrangeIter G t) (L.indepVar i) := by
  have hcongr : msRearrangeTotal G (msRearrangeIter G t) (L.indepVar i) =
      1 + ∑ c ∈ G.checkNeighbors (L.indepVar i),
        ((G.vnNeighbors c).erase (L.indepVar i)).inf
          (fun j ↦ shortestNonBacktrackWeight G j c) := by
    rw [msRearrangeTotal_apply]; congr 1
    refine Finset.sum_congr rfl fun c _ ↦ Finset.inf_congr rfl fun j hj ↦ ?_
    exact msRearrangeIter_eq_shortestNonBacktrackWeight_of_le hdeg ht
      ((G.mem_vnNeighbors c j).mp (Finset.mem_erase.mp hj).2)
  rw [hcongr]
  have hinf_ge : ∀ (s : Fin m), G.adj (L.indepVar i) (L.check s) →
      ((L.ancestorChecks s).card : ℕ∞) ≤
        ((G.vnNeighbors (L.check s)).erase (L.indepVar i)).inf
          (fun j ↦ shortestNonBacktrackWeight G j (L.check s)) := by
    intro s hadj; refine Finset.le_inf fun j hj ↦ ?_; rw [shortestNonBacktrackWeight_def]
    refine le_iInf fun q ↦ ?_
    obtain ⟨q', hq'w⟩ := leafNBWalkToVarToLeaf q hadj (Finset.mem_erase.mp hj).1.symm
    have hle : (((L.ancestorChecks s).card + 1 : ℕ) : ℕ∞) ≤ q'.weight := by
      rw [← L.shortestVarToLeafWeight_eq_card_ancestorChecks_add_one hord hdeg hadj]
      exact shortestVarToLeafWeight_le q'
    rw [hq'w] at hle; exact_mod_cast (Nat.succ_le_succ_iff.mp (Nat.cast_le.mp hle))
  have hle2 : G.vnDegree (L.indepVar i) ≤ 2 := hdeg (L.indepVar i)
  rcases Nat.lt_trichotomy (G.vnDegree (L.indepVar i)) 1 with h0 | h1 | hgt1
  · have hd0 : G.vnDegree (L.indepVar i) = 0 := by omega
    rw [hammingNorm_eq_card_filter, L.support_basisVector_of_vnDegree_eq_zero hd0,
      Finset.card_singleton]
    have hempty : G.checkNeighbors (L.indepVar i) = ∅ := by
      rwa [← Finset.card_eq_zero, ← G.vnDegree_def]
    simp [hempty]
  · obtain ⟨c, hpair⟩ := Finset.card_eq_one.mp (by rw [← G.vnDegree_def, h1])
    obtain ⟨s, hs⟩ := L.checkEquiv.surjective c; rw [← check_def] at hs; subst hs
    have hadj : G.adj (L.indepVar i) (L.check s) :=
      (G.mem_checkNeighbors _ _).mp (by simp [hpair])
    have ⟨_, _, _, hnorm⟩ := L.support_basisVector_of_indep_vnDegree_eq_one hord hdeg h1 hadj
    rw [hnorm, hpair, Finset.sum_singleton]
    have hpos : 1 ≤ (L.ancestorChecks s).card :=
      Finset.card_pos.mpr ⟨s, L.self_mem_ancestorChecks s⟩
    have h2 : ((2 : ℕ) : ℕ∞) = 1 + 1 := by norm_cast
    rw [h2]; exact add_le_add le_rfl ((Nat.cast_le.mpr hpos).trans (hinf_ge s hadj))
  · have hd2 : G.vnDegree (L.indepVar i) = 2 := by omega
    obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by rw [← G.vnDegree_def, hd2]; omega :
      0 < (G.checkNeighbors (L.indepVar i)).card)
    have hadj₁ : G.adj (L.indepVar i) c₁ := (G.mem_checkNeighbors _ _).mp hc₁
    obtain ⟨c₂, hne_c, hadj₂, her⟩ := erase_eq_singleton_of_vnDegree_eq_two hd2 hadj₁
    obtain ⟨s, hs⟩ := L.checkEquiv.surjective c₁
    obtain ⟨t', ht'⟩ := L.checkEquiv.surjective c₂
    rw [← check_def] at hs ht'; subst hs ht'
    have hst : s ≠ t' := fun h ↦ hne_c (congrArg L.check h).symm
    have hpair : G.checkNeighbors (L.indepVar i) = {L.check s, L.check t'} := by
      rw [← Finset.insert_erase hc₁, her]
    have hsupp := L.support_basisVector_of_vnDegree_eq_two hdeg hd2 hadj₁ hadj₂ hst
    have hnorm : hammingNorm (L.basisVector i) ≤
        1 + (L.ancestorChecks s).card + (L.ancestorChecks t').card := by
      rw [hammingNorm_eq_card_filter, hsupp]
      have h1 := Finset.card_insert_le (L.indepVar i)
        (symmDiff (L.ancestorVars s) (L.ancestorVars t'))
      have h2 := (Finset.card_le_card
        (Finset.symmDiff_subset_union (s := L.ancestorVars s) (t := L.ancestorVars t'))).trans
        (Finset.card_union_le _ _)
      have h3 : (L.ancestorVars s).card ≤ (L.ancestorChecks s).card := Finset.card_image_le
      have h4 : (L.ancestorVars t').card ≤ (L.ancestorChecks t').card := Finset.card_image_le
      omega
    rw [hpair, Finset.sum_pair hne_c.symm]
    refine (Nat.cast_le.mpr hnorm).trans ?_
    have hcast : ((1 + (L.ancestorChecks s).card + (L.ancestorChecks t').card : ℕ) : ℕ∞) =
        1 + (((L.ancestorChecks s).card : ℕ∞) + ((L.ancestorChecks t').card : ℕ∞)) := by
      push_cast; ring
    rw [hcast]; exact add_le_add le_rfl (add_le_add (hinf_ge s hadj₁) (hinf_ge t' hadj₂))

/-- Path-connectedness of `G.toBinaryMatrix.checkedBy` from a uniform `LeafRemovalOrder` basis
weight bound. -/
theorem isPathConnectedCode_checkedBy_of_basisWeight {K : ℕ}
    (hbw : basisWeight L.basisVector ≤ K) :
    IsPathConnectedCode G.toBinaryMatrix.checkedBy K := by
  refine (exists_basis_weight_le_iff_isPathConnectedCode G.toBinaryMatrix.checkedBy K).mp
    ⟨Fin k, inferInstance, L.basis, ?_⟩
  simpa [L.coe_basis_apply] using hbw

/-- Path-connectedness of `G.toBinaryMatrix.checkedBy` from a uniform Montanari–Semerjian upper
bound at convergence `t ≥ |E|`. -/
theorem isPathConnectedCode_checkedBy_of_msRearrangeTotal_le [DecidableEq V] [DecidableEq F]
    (hord : L.IsDepthOrdered) (hdeg : ∀ v : V, G.vnDegree v ≤ 2)
    {t K : ℕ} (ht : G.edgeFinset.card ≤ t)
    (hms : ∀ i : Fin k, msRearrangeTotal G (msRearrangeIter G t) (L.indepVar i) ≤ K) :
    IsPathConnectedCode G.toBinaryMatrix.checkedBy K := by
  refine L.isPathConnectedCode_checkedBy_of_basisWeight ?_
  rw [basisWeight_le_iff]
  intro i
  exact Nat.cast_le.mp
    ((L.hammingNorm_basisVector_le_msRearrangeTotal hord hdeg ht i).trans (hms i))

end WithL2

end LeafRemovalOrder

end DepthOrderedWeightBound

/-! ### 4. Concrete 16-Variable, 9-Factor Example (`images/tree_B4.pdf` & `images/paths.pdf`) -/

section FigureExample

/-- Variable type for the 16-variable example: `Fin 9` (`v_1..v_9`) ⊕ `Fin 7` (`w_1..w_7`). -/
abbrev FigVar := Fin 9 ⊕ Fin 7

/-- Factor type for the 9-factor example: `Fin 9` (`f_1..f_9`). -/
abbrev FigFactor := Fin 9

/-- Adjacency predicate matching `images/tree_B4.pdf` and `images/paths.pdf`. -/
def figAdj (v : FigVar) (f : FigFactor) : Bool :=
  match f.1 with
  | 0 => v == .inl 0 || v == .inr 0 || v == .inl 6
  | 1 => v == .inl 1 || v == .inr 0 || v == .inl 5
  | 2 => v == .inr 1 || v == .inl 2 || v == .inl 4
  | 3 => v == .inl 3 || v == .inl 7 || v == .inl 8
  | 4 => v == .inr 2 || v == .inl 4 || v == .inr 5
  | 5 => v == .inl 5 || v == .inr 3 || v == .inr 4
  | 6 => v == .inl 6 || v == .inr 2 || v == .inr 3
  | 7 => v == .inr 4 || v == .inr 6 || v == .inl 7
  | _ => v == .inr 6 || v == .inr 5 || v == .inl 8

/-- Tanner graph of `images/tree_B4.pdf` and `images/paths.pdf`. -/
def figGraph : TannerGraph FigVar FigFactor where
  adj v f := figAdj v f = true

/-- All variables in `figGraph` have degree at most `2`. -/
theorem figGraph_vnDegree_le_two : ∀ v : FigVar, figGraph.vnDegree v ≤ 2 := by
  decide

/-- Leaf Removal ordering `v_1..v_9, w_1..w_7` and `f_1..f_9` on `figGraph`. -/
def figLR : LeafRemovalOrder figGraph 9 7 where
  varEquiv := Equiv.refl _
  checkEquiv := Equiv.refl _
  adj_diag := by decide
  not_adj_gt := by decide

private def figDepthVal : FigVar → ℕ
  | .inl 0 => 0 | .inl 1 => 0 | .inl 2 => 0 | .inl 3 => 0
  | .inr 1 => 0
  | .inl 4 => 1 | .inl 5 => 1 | .inl 6 => 1 | .inl 7 => 1 | .inl 8 => 1
  | .inr 0 => 1
  | _ => 2

private lemma figDepthVal_le_len :
    ∀ {v : FigVar} (p : VarLeafWalk figGraph v), figDepthVal v ≤ p.len
  | v, .leaf hleaf => by
    have h0 : ∀ x : FigVar, figGraph.vnDegree x = 1 → figDepthVal x = 0 := by decide
    simp [h0 v hleaf]
  | v, .step q c hadju hadjv => by
    have hstep : ∀ u x : FigVar, ∀ a : FigFactor,
        figGraph.adj u a → figGraph.adj x a → figDepthVal x ≤ figDepthVal u + 1 := by decide
    have ih := figDepthVal_le_len q
    rw [VarLeafWalk.len_step]
    exact (hstep _ v c hadju hadjv).trans (Nat.succ_le_succ ih)

private lemma figGraph_leafDepth_depVar_le (t : Fin 9) :
    leafDepth figGraph (figLR.depVar t) ≤ figDepthVal (figLR.depVar t) := by
  have hL (t' : Fin 9) (h1 : figGraph.vnDegree (figLR.depVar t') = 1)
      (h0 : figDepthVal (figLR.depVar t') = 0) :
      leafDepth figGraph (figLR.depVar t') ≤ figDepthVal (figLR.depVar t') := by
    rw [h0]; simpa using leafDepth_le (.leaf h1)
  have hS (a t' c : Fin 9) (h1 : figGraph.vnDegree (.inl a) = 1)
      (hc1 : figGraph.adj (.inl a) c) (hc2 : figGraph.adj (figLR.depVar t') c)
      (hdv : figDepthVal (figLR.depVar t') = 1) :
      leafDepth figGraph (figLR.depVar t') ≤ figDepthVal (figLR.depVar t') := by
    rw [hdv]; simpa using leafDepth_le (.step (.leaf h1) c hc1 hc2)
  fin_cases t <;> first
    | exact hL _ (by decide) (by decide)
    | exact hS 0 _ 0 (by decide) (by decide) (by decide) (by decide)
    | exact hS 1 _ 1 (by decide) (by decide) (by decide) (by decide)
    | exact hS 2 _ 2 (by decide) (by decide) (by decide) (by decide)
    | exact hS 3 _ 3 (by decide) (by decide) (by decide) (by decide)

/-- `figLR` is a depth-ordered Leaf Removal ordering. -/
theorem figLR_isDepthOrdered : figLR.IsDepthOrdered := by
  rw [LeafRemovalOrder.isDepthOrdered_def]
  intro t x hx1 hx2
  have hval : ∀ (t' : Fin 9) (x' : FigVar),
      (∀ r : Fin 9, r < t' → x' ≠ figLR.depVar r) →
      ((figGraph.checkNeighbors x').filter (fun c ↦ t' ≤ figLR.checkEquiv.symm c)).card = 1 →
      figDepthVal (figLR.depVar t') ≤ figDepthVal x' := by decide
  have hle_val : (figDepthVal (figLR.depVar t) : ℕ∞) ≤ leafDepth figGraph x := by
    rw [leafDepth_def]
    exact le_iInf fun p ↦ Nat.cast_le.mpr ((hval t x hx1 hx2).trans (figDepthVal_le_len p))
  exact (figGraph_leafDepth_depVar_le t).trans hle_val

private lemma figLR_parent_eq (s : Fin 9) :
    figLR.parent? s =
      match s.1 with
      | 4 => some 2 | 5 => some 1 | 6 => some 0 | 7 => some 3 | 8 => some 3 | _ => none := by
  fin_cases s <;> decide

/-- Tree `B_4 = {v_8, v_9}` (`Fin 9` index `3 ↦ {7, 8}`) from `images/tree_B4.pdf`. -/
theorem figLR_treeOpSet_three : figLR.treeOpSet 3 = {7, 8} := by
  ext s
  rw [figLR.mem_treeOpSet]
  fin_cases s <;>
    simp [figLR.isAncestor_of_parent_some, figLR.isAncestor_eq_false_of_parent_none,
      figLR_parent_eq]

private lemma figLR_anc_pair {s p : Fin 9} (hp : figLR.parent? s = some p)
    (hp0 : figLR.parent? p = none) : figLR.ancestorVars s = {.inl s, .inl p} := by
  rw [LeafRemovalOrder.ancestorVars_def, figLR.ancestorChecks_eq_insert_of_parent_some hp,
    figLR.ancestorChecks_eq_singleton_of_parent_none hp0,
    Finset.image_insert, Finset.image_singleton]
  rfl

/-- Support of `b_{w_2}` is `{w_2, v_3}` (Hamming weight `2`). -/
theorem figLR_support_w2 :
    (Finset.univ.filter fun v ↦ figLR.basisVector 1 v ≠ 0) = {.inr 1, .inl 2} ∧
      hammingNorm (figLR.basisVector 1) = 2 := by
  have hs := figLR.support_basisVector_of_vnDegree_eq_one figGraph_vnDegree_le_two
    (by decide : figGraph.vnDegree (figLR.indepVar 1) = 1)
    (by decide : figGraph.adj (figLR.indepVar 1) (figLR.check 2))
  have hanc2 : figLR.ancestorVars 2 = {.inl 2} := by
    rw [LeafRemovalOrder.ancestorVars_def,
      figLR.ancestorChecks_eq_singleton_of_parent_none (figLR_parent_eq 2),
      Finset.image_singleton]; rfl
  have hsupp : (Finset.univ.filter fun v ↦ figLR.basisVector 1 v ≠ 0) = {.inr 1, .inl 2} := by
    rw [hanc2] at hs; simpa [figLR, LeafRemovalOrder.indepVar] using hs
  refine ⟨hsupp, ?_⟩
  rw [LeafRemovalOrder.hammingNorm_eq_card_filter, hsupp]; decide

/-- Support of `b_{w_5}` is `{w_5, v_2, v_4, v_6, v_8}` (Hamming weight `5`). -/
theorem figLR_support_w5 :
    (Finset.univ.filter fun v ↦ figLR.basisVector 4 v ≠ 0) =
      {.inr 4, .inl 1, .inl 3, .inl 5, .inl 7} ∧
      hammingNorm (figLR.basisVector 4) = 5 := by
  have hs := figLR.support_basisVector_of_vnDegree_eq_two figGraph_vnDegree_le_two
    (by decide : figGraph.vnDegree (figLR.indepVar 4) = 2)
    (by decide : figGraph.adj (figLR.indepVar 4) (figLR.check 5))
    (by decide : figGraph.adj (figLR.indepVar 4) (figLR.check 7)) (by decide)
  rw [figLR_anc_pair (figLR_parent_eq 5) (figLR_parent_eq 1),
    figLR_anc_pair (figLR_parent_eq 7) (figLR_parent_eq 3)] at hs
  have hset : insert (figLR.indepVar 4)
      (symmDiff ({.inl 5, .inl 1} : Finset FigVar) {.inl 7, .inl 3}) =
      {.inr 4, .inl 1, .inl 3, .inl 5, .inl 7} := by decide
  rw [hset] at hs
  refine ⟨hs, ?_⟩
  rw [LeafRemovalOrder.hammingNorm_eq_card_filter, hs]; decide

/-- Support of `b_{w_7}` is `{w_7, v_8, v_9}` (Hamming weight `3`). -/
theorem figLR_support_w7 :
    (Finset.univ.filter fun v ↦ figLR.basisVector 6 v ≠ 0) = {.inr 6, .inl 7, .inl 8} ∧
      hammingNorm (figLR.basisVector 6) = 3 := by
  have hs := figLR.support_basisVector_of_vnDegree_eq_two figGraph_vnDegree_le_two
    (by decide : figGraph.vnDegree (figLR.indepVar 6) = 2)
    (by decide : figGraph.adj (figLR.indepVar 6) (figLR.check 7))
    (by decide : figGraph.adj (figLR.indepVar 6) (figLR.check 8)) (by decide)
  rw [figLR_anc_pair (figLR_parent_eq 7) (figLR_parent_eq 3),
    figLR_anc_pair (figLR_parent_eq 8) (figLR_parent_eq 3)] at hs
  have hset : insert (figLR.indepVar 6)
      (symmDiff ({.inl 7, .inl 3} : Finset FigVar) {.inl 8, .inl 3}) =
      {.inr 6, .inl 7, .inl 8} := by decide
  rw [hset] at hs
  refine ⟨hs, ?_⟩
  rw [LeafRemovalOrder.hammingNorm_eq_card_filter, hs]; decide

end FigureExample

end Papers.arxiv_2207_00504
