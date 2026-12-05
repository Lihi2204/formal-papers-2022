/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerad Ipsen, Sudipta Mallik, "Incidence and
   Laplacian matrices of wheel graphs and their inverses", arXiv:2201.02579,
   https://arxiv.org/abs/2201.02579. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2201_02579.Circulant

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wheel Graph Incidence, Oriented Incidence, Signless Laplacian, and Laplacian Matrices

This module connects the canonical wheel graph `SimpleGraph.wheelGraph m` on `Option (Fin m)`
(`m + 1` vertices, i.e. `W_n` with `m = n - 1 ≥ 3`) to the block incidence matrix `M`, signless
Laplacian matrix `Q`, oriented incidence matrix `N`, and Laplacian matrix `L` of Ipsen–Mallik
(`arXiv:2201.02579`).

We prove:
- `wheelIncMatrix_eq_reindex_incMatrix`: `M` is the reindexed `SimpleGraph.incMatrix ℝ` of
  `SimpleGraph.wheelGraph m` under the canonical vertex and edge enumerations.
- `wheelSignlessLaplacian_eq_reindex`: `Q = M * Mᵀ` equals the reindexed signless Laplacian
  `(wheelGraph m).degMatrix ℝ + (wheelGraph m).adjMatrix ℝ`.
- `wheelLaplacian_eq_reindex_lapMatrix`: `L = N * Nᵀ` equals the reindexed canonical
  `SimpleGraph.lapMatrix ℝ (wheelGraph m)`.
- Block circulant identities `C * Cᵀ + I = circ(3, ±1, 0, ..., 0, ±1)` and row-sum identities.
-/

public section

namespace Papers.arxiv_2201_02579

open Matrix SimpleGraph BigOperators

/-! ### Canonical vertex and edge equivalences for `SimpleGraph.wheelGraph m` -/

/-- Canonical vertex equivalence identifying `Option (Fin m)` (hub `none`, rim `some i`) with
the block index type `Unit ⊕ Fin m`. -/
def wheelVertexEquiv (m : ℕ) : Option (Fin m) ≃ Unit ⊕ Fin m where
  toFun
    | none => Sum.inl ()
    | some i => Sum.inr i
  invFun
    | Sum.inl () => none
    | Sum.inr i => some i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | i <;> rfl

@[simp]
theorem wheelVertexEquiv_none (m : ℕ) : wheelVertexEquiv m none = Sum.inl () := by
  unfold wheelVertexEquiv; rfl

@[simp]
theorem wheelVertexEquiv_some (m : ℕ) (i : Fin m) : wheelVertexEquiv m (some i) = Sum.inr i := by
  unfold wheelVertexEquiv; rfl

@[simp]
theorem wheelVertexEquiv_symm_inl (m : ℕ) : (wheelVertexEquiv m).symm (Sum.inl ()) = none := by
  unfold wheelVertexEquiv; rfl

@[simp]
theorem wheelVertexEquiv_symm_inr (m : ℕ) (i : Fin m) :
    (wheelVertexEquiv m).symm (Sum.inr i) = some i := by
  unfold wheelVertexEquiv; rfl

private lemma cycleGraph_adj_self_add_one {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (cycleGraph m).Adj i (i + ⟨1, by omega⟩) := by
  rw [SimpleGraph.cycleGraph_adj']
  right
  have hsub : (i + ⟨1, by omega⟩) - i = ⟨1, by omega⟩ := by
    have : NeZero m := ⟨by omega⟩
    abel
  rw [hsub]

private lemma rim_edge_inj {m : ℕ} (hm : 3 ≤ m) {i j : Fin m}
    (h : s(some i, some (i + ⟨1, by omega⟩)) = s(some j, some (j + ⟨1, by omega⟩))) :
    i = j := by
  have : NeZero m := ⟨by omega⟩
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Option.some.inj h1
  · have hi : i = j + ⟨1, by omega⟩ := Option.some.inj h1
    have hj : j = i + ⟨1, by omega⟩ := (Option.some.inj h2).symm
    have hsum : i + (⟨1, by omega⟩ + ⟨1, by omega⟩) = i := by
      calc i + (⟨1, by omega⟩ + ⟨1, by omega⟩)
          = (i + ⟨1, by omega⟩) + ⟨1, by omega⟩ := (add_assoc _ _ _).symm
        _ = j + ⟨1, by omega⟩ := by rw [← hj]
        _ = i := hi.symm
    have h2eq : (⟨1, by omega⟩ : Fin m) + ⟨1, by omega⟩ = 0 := by
      simpa using congrArg (fun x ↦ x - i) hsum
    have hval := congrArg Fin.val h2eq
    change (1 + 1) % m = 0 at hval
    rw [Nat.mod_eq_of_lt (by omega)] at hval
    omega

/-- Canonical edge enumeration `Fin m ⊕ Fin m ≃ (SimpleGraph.wheelGraph m).edgeSet`:
`Sum.inl i` is the spoke `{none, some i}`, and `Sum.inr i` is the rim edge
`{some i, some (i + 1)}`. -/
noncomputable def wheelEdgeEquiv (m : ℕ) (hm : 3 ≤ m) :
    Fin m ⊕ Fin m ≃ (wheelGraph m).edgeSet := by
  refine Equiv.ofBijective
    (fun e ↦ match e with
      | Sum.inl i => ⟨s(none, some i), wheelGraph_adj_none_some m i⟩
      | Sum.inr i => ⟨s(some i, some (i + (⟨1, by omega⟩ : Fin m))),
          by simpa using cycleGraph_adj_self_add_one hm i⟩)
    ⟨?_, ?_⟩
  · intro e1 e2 h
    have hval := congrArg Subtype.val h
    rcases e1 with i | i <;> rcases e2 with j | j
    · dsimp only at hval
      rw [Sym2.eq_iff] at hval
      rcases hval with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact congrArg Sum.inl (Option.some.inj h2)
      · exact nomatch h1
    · dsimp only at hval
      rw [Sym2.eq_iff] at hval
      rcases hval with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact nomatch h1
    · dsimp only at hval
      rw [Sym2.eq_iff] at hval
      rcases hval with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact nomatch h1; exact nomatch h2]
    · dsimp only at hval
      exact congrArg Sum.inr (rim_edge_inj hm hval)
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      cases u with
      | none =>
        cases v with
        | none => exact (wheelGraph_adj_none_none m he).elim
        | some j => exact ⟨Sum.inl j, Subtype.ext rfl⟩
      | some i =>
        cases v with
        | none => exact ⟨Sum.inl i, Subtype.ext (Sym2.eq_swap)⟩
        | some j =>
          have hcyc : (cycleGraph m).Adj i j := he
          rw [SimpleGraph.cycleGraph_adj'] at hcyc
          have : NeZero m := ⟨by omega⟩
          rcases hcyc with h1 | h2
          · have hij : i = j + ⟨1, by omega⟩ := by
              have hsub : i - j = ⟨1, by omega⟩ := Fin.ext h1
              calc i = (i - j) + j := (sub_add_cancel i j).symm
                _ = j + (i - j) := add_comm _ _
                _ = j + ⟨1, by omega⟩ := by rw [hsub]
            refine ⟨Sum.inr j, Subtype.ext ?_⟩
            dsimp only
            rw [hij, Sym2.eq_swap]
          · have hji : j = i + ⟨1, by omega⟩ := by
              have hsub : j - i = ⟨1, by omega⟩ := Fin.ext h2
              calc j = (j - i) + i := (sub_add_cancel j i).symm
                _ = i + (j - i) := add_comm _ _
                _ = i + ⟨1, by omega⟩ := by rw [hsub]
            refine ⟨Sum.inr i, Subtype.ext ?_⟩
            dsimp only
            rw [hji]

theorem wheelEdgeEquiv_inl (m : ℕ) (hm : 3 ≤ m) (i : Fin m) :
    (wheelEdgeEquiv m hm (Sum.inl i) : Sym2 (Option (Fin m))) = s(none, some i) := by
  unfold wheelEdgeEquiv; rfl

theorem wheelEdgeEquiv_inr (m : ℕ) (hm : 3 ≤ m) (i : Fin m) :
    (wheelEdgeEquiv m hm (Sum.inr i) : Sym2 (Option (Fin m))) =
      s(some i, some (i + ⟨1, by omega⟩)) := by
  unfold wheelEdgeEquiv; rfl

/-! ### Unoriented incidence matrix `M` and signless Laplacian `Q` of `W_{m+1}` -/

/-- First-row generator of the cycle incidence matrix `C = circ(1, 0, ..., 0, 1)` of order `m`. -/
def wheelCycleIncVec (m : ℕ) : Fin m → ℝ :=
  fun k ↦ if k.1 = 0 ∨ k.1 = m - 1 then 1 else 0

/-- Definitional unfolding of `wheelCycleIncVec`. -/
theorem wheelCycleIncVec_def (m : ℕ) :
    wheelCycleIncVec m = fun k ↦ if k.1 = 0 ∨ k.1 = m - 1 then 1 else 0 := by
  unfold wheelCycleIncVec; rfl

@[simp]
theorem wheelCycleIncVec_apply (m : ℕ) (k : Fin m) :
    wheelCycleIncVec m k = if k.1 = 0 ∨ k.1 = m - 1 then 1 else 0 := by
  unfold wheelCycleIncVec; rfl

/-- The cycle incidence block `C = circ(1, 0, ..., 0, 1)` of order `m`. -/
def wheelCycleInc (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  rowCirculant (wheelCycleIncVec m)

/-- Definitional unfolding of `wheelCycleInc`. -/
theorem wheelCycleInc_def (m : ℕ) :
    wheelCycleInc m = rowCirculant (wheelCycleIncVec m) := by
  unfold wheelCycleInc; rfl

theorem isRowCirculant_wheelCycleInc (m : ℕ) : IsRowCirculant (wheelCycleInc m) := by
  rw [wheelCycleInc_def]; exact isRowCirculant_rowCirculant _

/-- The vertex-edge incidence matrix `M = [[𝟏ᵀ, 0], [I_m, C]]` of the wheel graph `W_{m+1}`
(Theorem 2.1). -/
def wheelIncMatrix (m : ℕ) : Matrix (Unit ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (onesRow m ℝ) 0 1 (wheelCycleInc m)

/-- Definitional unfolding of `wheelIncMatrix`. -/
theorem wheelIncMatrix_def (m : ℕ) :
    wheelIncMatrix m = Matrix.fromBlocks (onesRow m ℝ) 0 1 (wheelCycleInc m) := by
  unfold wheelIncMatrix; rfl

/-- The signless Laplacian matrix `Q = [[m, 𝟏ᵀ], [𝟏, circ(3, 1, 0, ..., 0, 1)]]` of `W_{m+1}`
(Theorem 2.8). -/
def wheelSignlessLaplacian (m : ℕ) : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ (m : ℝ)) (onesRow m ℝ) (onesCol m ℝ)
    (circTridiag m (3 : ℝ) 1 1)

/-- Definitional unfolding of `wheelSignlessLaplacian`. -/
theorem wheelSignlessLaplacian_def (m : ℕ) :
    wheelSignlessLaplacian m =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ (m : ℝ)) (onesRow m ℝ) (onesCol m ℝ)
        (circTridiag m (3 : ℝ) 1 1) := by
  unfold wheelSignlessLaplacian; rfl

private lemma fin_sub_eq_zero_or_last_iff {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    ((j - i).1 = 0 ∨ (j - i).1 = m - 1) ↔ (i = j ∨ i = j + ⟨1, by omega⟩) := by
  have : NeZero m := ⟨by omega⟩
  constructor
  · rintro (h0 | hl)
    · left
      have hji : j - i = 0 := Fin.ext h0
      exact (sub_eq_zero.mp hji).symm
    · right
      have hji : j - i = ⟨m - 1, by omega⟩ := Fin.ext hl
      have h1 : (⟨m - 1, by omega⟩ : Fin m) + ⟨1, by omega⟩ = 0 := by
        apply Fin.ext
        change (m - 1 + 1) % m = 0
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      have hneg : (⟨m - 1, by omega⟩ : Fin m) = -⟨1, by omega⟩ :=
        eq_neg_of_add_eq_zero_left h1
      rw [hneg] at hji
      calc i = j - (j - i) := (sub_sub_cancel j i).symm
        _ = j - (-⟨1, by omega⟩) := by rw [hji]
        _ = j + ⟨1, by omega⟩ := sub_neg_eq_add _ _
  · rintro (rfl | rfl)
    · left; simp
    · right
      have hsub : j - (j + ⟨1, by omega⟩) = -⟨1, by omega⟩ := by abel
      rw [hsub, Fin.val_neg']
      change (m - 1) % m = m - 1
      exact Nat.mod_eq_of_lt (by omega)

/-- Exact correspondence between `wheelIncMatrix m` and Mathlib's `SimpleGraph.incMatrix ℝ` of
`SimpleGraph.wheelGraph m` restricted to `(wheelGraph m).edgeSet`. -/
theorem wheelIncMatrix_eq_reindex_incMatrix {m : ℕ} (hm : 3 ≤ m)
    (v : Unit ⊕ Fin m) (e : Fin m ⊕ Fin m) :
    wheelIncMatrix m v e =
      (wheelGraph m).incMatrix ℝ ((wheelVertexEquiv m).symm v) (wheelEdgeEquiv m hm e) := by
  rw [SimpleGraph.incMatrix_apply']
  rcases v with u | i <;> rcases e with j | j
  · cases u
    rw [wheelIncMatrix_def, Matrix.fromBlocks_apply₁₁, onesRow_apply,
      wheelVertexEquiv_symm_inl, wheelEdgeEquiv_inl]
    have hmem : s(none, some j) ∈ (wheelGraph m).incidenceSet none :=
      ⟨wheelGraph_adj_none_some m j, Sym2.mem_mk_left none (some j)⟩
    simp [hmem]
  · cases u
    rw [wheelIncMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
      wheelVertexEquiv_symm_inl, wheelEdgeEquiv_inr]
    have hnmem : s(some j, some (j + ⟨1, by omega⟩)) ∉ (wheelGraph m).incidenceSet none := by
      intro h
      rcases Sym2.mem_iff.mp h.2 with h1 | h1 <;> exact nomatch h1
    simp [hnmem]
  · rw [wheelIncMatrix_def, Matrix.fromBlocks_apply₂₁, wheelVertexEquiv_symm_inr,
      wheelEdgeEquiv_inl]
    have hiff : s(none, some j) ∈ (wheelGraph m).incidenceSet (some i) ↔ i = j := by
      constructor
      · intro h
        rcases Sym2.mem_iff.mp h.2 with h1 | h2
        · exact nomatch h1
        · exact Option.some.inj h2
      · rintro rfl
        exact ⟨wheelGraph_adj_none_some m i, Sym2.mem_mk_right none (some i)⟩
    by_cases hij : i = j
    · subst hij; simp [hiff.mpr rfl]
    · simp [Matrix.one_apply_ne hij, show ¬ (s(none, some j) ∈
        (wheelGraph m).incidenceSet (some i)) from fun h ↦ hij (hiff.mp h)]
  · rw [wheelIncMatrix_def, Matrix.fromBlocks_apply₂₂, wheelCycleInc_def, rowCirculant_apply,
      wheelCycleIncVec_apply, wheelVertexEquiv_symm_inr, wheelEdgeEquiv_inr]
    have hiff : s(some j, some (j + ⟨1, by omega⟩)) ∈ (wheelGraph m).incidenceSet (some i) ↔
        (i = j ∨ i = j + ⟨1, by omega⟩) := by
      constructor
      · intro h
        rcases Sym2.mem_iff.mp h.2 with h1 | h2
        · exact Or.inl (Option.some.inj h1)
        · exact Or.inr (Option.some.inj h2)
      · rintro (rfl | rfl)
        · exact ⟨cycleGraph_adj_self_add_one hm i, Sym2.mem_mk_left _ _⟩
        · exact ⟨cycleGraph_adj_self_add_one hm j, Sym2.mem_mk_right _ _⟩
    simp only [fin_sub_eq_zero_or_last_iff hm i j, hiff]

/-- Row sum of `wheelCycleInc m` is `2` for `m ≥ 3`. -/
theorem rowSum_wheelCycleInc {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    ∑ j : Fin m, wheelCycleInc m i j = 2 := by
  rw [wheelCycleInc_def, rowSum_rowCirculant]
  let k0 : Fin m := ⟨0, by omega⟩
  let km : Fin m := ⟨m - 1, by omega⟩
  have h0m : k0 ≠ km := Fin.ne_of_val_ne (by dsimp [k0, km]; omega)
  have hsupp : ∀ k : Fin m, k ∉ ({k0, km} : Finset (Fin m)) → wheelCycleIncVec m k = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hne0 : k.1 ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
    have hnem : k.1 ≠ m - 1 := fun h ↦ hk.2 (Fin.ext h)
    simp [wheelCycleIncVec_apply, hne0, hnem]
  rw [← Finset.sum_subset (Finset.subset_univ {k0, km}) (fun k _ hk ↦ hsupp k hk)]
  rw [Finset.sum_insert (by simp [h0m]), Finset.sum_singleton]
  simp [k0, km, wheelCycleIncVec_apply]
  norm_num

theorem wheelCycleInc_mul_onesCol {m : ℕ} (hm : 3 ≤ m) :
    wheelCycleInc m * onesCol m ℝ = (2 : ℝ) • onesCol m ℝ :=
  mul_onesCol_of_isRowCirculant (isRowCirculant_wheelCycleInc m) (rowSum_wheelCycleInc hm)

theorem wheelCycleInc_mul_allOnes {m : ℕ} (hm : 3 ≤ m) :
    wheelCycleInc m * allOnes m ℝ = (2 : ℝ) • allOnes m ℝ :=
  mul_allOnes_of_isRowCirculant (isRowCirculant_wheelCycleInc m) (rowSum_wheelCycleInc hm)

theorem allOnes_mul_wheelCycleInc {m : ℕ} (hm : 3 ≤ m) :
    allOnes m ℝ * wheelCycleInc m = (2 : ℝ) • allOnes m ℝ := by
  have : NeZero m := ⟨by omega⟩
  exact allOnes_mul_of_isRowCirculant (isRowCirculant_wheelCycleInc m) (rowSum_wheelCycleInc hm)

theorem onesRow_mul_wheelCycleInc_transpose {m : ℕ} (hm : 3 ≤ m) :
    onesRow m ℝ * (wheelCycleInc m)ᵀ = (2 : ℝ) • onesRow m ℝ := by
  calc onesRow m ℝ * (wheelCycleInc m)ᵀ
      = (wheelCycleInc m * onesCol m ℝ)ᵀ := by simp [Matrix.transpose_mul]
    _ = ((2 : ℝ) • onesCol m ℝ)ᵀ := by rw [wheelCycleInc_mul_onesCol hm]
    _ = (2 : ℝ) • onesRow m ℝ := by simp

/-- `C * Cᵀ = circ(2, 1, 0, ..., 0, 1)` for `C = circ(1, 0, ..., 0, 1)` and `m ≥ 3`. -/
theorem wheelCycleInc_mul_transpose {m : ℕ} (hm : 3 ≤ m) :
    wheelCycleInc m * (wheelCycleInc m)ᵀ = circTridiag m (2 : ℝ) 1 1 := by
  have : NeZero m := ⟨by omega⟩
  have hcirc : IsRowCirculant (wheelCycleInc m * (wheelCycleInc m)ᵀ) :=
    (isRowCirculant_wheelCycleInc m).mul (isRowCirculant_wheelCycleInc m).transpose
  apply eq_of_isRowCirculant_of_row_zero_eq hcirc (isRowCirculant_circTridiag m 2 1 1)
  ext j
  rw [Matrix.mul_apply, circTridiag_def, rowCirculant_apply, sub_zero, circTridiagVec_apply]
  let k0 : Fin m := ⟨0, by omega⟩
  let km : Fin m := ⟨m - 1, by omega⟩
  have h0m : k0 ≠ km := Fin.ne_of_val_ne (by dsimp [k0, km]; omega)
  have hsupp : ∀ k : Fin m, k ∉ ({k0, km} : Finset (Fin m)) →
      wheelCycleInc m 0 k * (wheelCycleInc m)ᵀ k j = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hne0 : k.1 ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
    have hnem : k.1 ≠ m - 1 := fun h ↦ hk.2 (Fin.ext h)
    simp [wheelCycleInc_def, rowCirculant_apply, wheelCycleIncVec_apply, hne0, hnem]
  rw [← Finset.sum_subset (Finset.subset_univ {k0, km}) (fun k _ hk ↦ hsupp k hk)]
  rw [Finset.sum_insert (by simp [h0m]), Finset.sum_singleton]
  have h00 : wheelCycleInc m 0 k0 = 1 := by
    simp [wheelCycleInc_def, rowCirculant_apply, wheelCycleIncVec_apply, k0]
  have h0m_val : wheelCycleInc m 0 km = 1 := by
    simp [wheelCycleInc_def, rowCirculant_apply, wheelCycleIncVec_apply, km]
  rw [h00, h0m_val, one_mul, one_mul]
  simp only [Matrix.transpose_apply, wheelCycleInc_def, rowCirculant_apply, wheelCycleIncVec_apply]
  have hk0_eq : (k0 - j).1 = (-j).1 := by simp [k0]
  have hkm_eq : km - j = -(j + ⟨1, by omega⟩) := by
    have h1 : km + ⟨1, by omega⟩ = 0 := by
      apply Fin.ext
      change (m - 1 + 1) % m = 0
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have hneg : km = -⟨1, by omega⟩ := eq_neg_of_add_eq_zero_left h1
    rw [hneg]; abel
  by_cases hj0 : j.1 = 0
  · have hj : j = 0 := Fin.ext hj0
    subst hj
    have hk0 : k0 = 0 := rfl
    simp [hk0, km]
    norm_num
  · by_cases hj1 : j.1 = 1
    · have h1 : (k0 - j).1 = m - 1 := by
        rw [hk0_eq, Fin.val_neg', hj1]
        exact Nat.mod_eq_of_lt (by omega)
      have h2 : (km - j).1 = m - 2 := by
        rw [hkm_eq, Fin.val_neg']
        have hval : (j + ⟨1, by omega⟩).1 = 2 := by
          rw [Fin.val_add, hj1]; dsimp only; exact Nat.mod_eq_of_lt (by omega)
        rw [hval]
        exact Nat.mod_eq_of_lt (by omega)
      simp [hj1, h1, h2, show m - 2 ≠ 0 by omega, show m - 2 ≠ m - 1 by omega]
    · by_cases hjm : j.1 = m - 1
      · have h1 : (k0 - j).1 = 1 := by
          rw [hk0_eq, Fin.val_neg', hjm]
          have : m - (m - 1) = 1 := by omega
          rw [this]; exact Nat.mod_eq_of_lt (by omega)
        have h2 : (km - j).1 = 0 := by
          have : km = j := Fin.ext hjm.symm
          rw [this, sub_self]; rfl
        simp [hjm, h1, h2, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega,
          show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ m - 1 by omega]
      · have h1 : (k0 - j).1 = m - j.1 := by
          rw [hk0_eq, Fin.val_neg']
          exact Nat.mod_eq_of_lt (by omega)
        have h2 : (km - j).1 = m - 1 - j.1 := by
          rw [hkm_eq, Fin.val_neg']
          have hval : (j + ⟨1, by omega⟩).1 = j.1 + 1 := by
            rw [Fin.val_add]; dsimp only; exact Nat.mod_eq_of_lt (by omega)
          rw [hval]
          have : m - (j.1 + 1) = m - 1 - j.1 := by omega
          rw [this]; exact Nat.mod_eq_of_lt (by omega)
        simp [hj0, hj1, hjm, h1, h2, show m - j.1 ≠ 0 by omega, show m - j.1 ≠ m - 1 by omega,
          show m - 1 - j.1 ≠ 0 by omega, show m - 1 - j.1 ≠ m - 1 by omega]

/-- `C * Cᵀ + I_m = circ(3, 1, 0, ..., 0, 1)` for `C = circ(1, 0, ..., 0, 1)` and `m ≥ 3`. -/
theorem wheelCycleInc_mul_transpose_add_one {m : ℕ} (hm : 3 ≤ m) :
    wheelCycleInc m * (wheelCycleInc m)ᵀ + 1 = circTridiag m (3 : ℝ) 1 1 := by
  have : NeZero m := ⟨by omega⟩
  rw [wheelCycleInc_mul_transpose hm, circTridiag_def, circTridiag_def,
    ← rowCirculant_single_one, ← rowCirculant_add]
  congr 1
  ext k
  simp only [Pi.add_apply, circTridiagVec_apply, Pi.single_apply]
  by_cases h0 : k.1 = 0
  · have hk : k = 0 := Fin.ext h0
    simp [hk]; norm_num
  · have hk : k ≠ 0 := fun h ↦ h0 (congrArg Fin.val h)
    simp [h0, hk]

/-- Row sum of `circ(3, 1, 0, ..., 0, 1)` is `5` for `m ≥ 3`. -/
theorem rowSum_circTridiag_three_one_one {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    ∑ j : Fin m, circTridiag m (3 : ℝ) 1 1 i j = 5 := by
  rw [circTridiag_def, rowSum_rowCirculant]
  let k0 : Fin m := ⟨0, by omega⟩
  let k1 : Fin m := ⟨1, by omega⟩
  let km : Fin m := ⟨m - 1, by omega⟩
  have h01 : k0 ≠ k1 := Fin.ne_of_val_ne (by dsimp [k0, k1]; omega)
  have h0m : k0 ≠ km := Fin.ne_of_val_ne (by dsimp [k0, km]; omega)
  have h1m : k1 ≠ km := Fin.ne_of_val_ne (by dsimp [k1, km]; omega)
  have hsupp : ∀ k : Fin m, k ∉ ({k0, k1, km} : Finset (Fin m)) →
      circTridiagVec m (3 : ℝ) 1 1 k = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hne0 : k.1 ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
    have hne1 : k.1 ≠ 1 := fun h ↦ hk.2.1 (Fin.ext h)
    have hnem : k.1 ≠ m - 1 := fun h ↦ hk.2.2 (Fin.ext h)
    simp [circTridiagVec_apply, hne0, hne1, hnem]
  rw [← Finset.sum_subset (Finset.subset_univ {k0, k1, km}) (fun k _ hk ↦ hsupp k hk)]
  rw [Finset.sum_insert (by simp [h01, h0m]), Finset.sum_insert (by simp [h1m]),
    Finset.sum_singleton]
  simp [k0, k1, km, circTridiagVec_apply, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega]
  norm_num

/-- `Q = M * Mᵀ` for the wheel graph `W_{m+1}` (`m ≥ 3`). -/
theorem wheelIncMatrix_mul_transpose {m : ℕ} (hm : 3 ≤ m) :
    wheelIncMatrix m * (wheelIncMatrix m)ᵀ = wheelSignlessLaplacian m := by
  rw [wheelIncMatrix_def, wheelSignlessLaplacian_def, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.transpose_one, onesRow_transpose, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, Matrix.mul_one, Matrix.one_mul,
    onesRow_mul_onesCol, add_comm (1 : Matrix (Fin m) (Fin m) ℝ)]
  rw [wheelCycleInc_mul_transpose_add_one hm]

/-! ### Oriented incidence matrix `N` and Laplacian `L` of `W_{m+1}` -/

/-- First-row generator of the oriented cycle incidence block `C = circ(1, 0, ..., 0, -1)`. -/
def wheelCycleOrientIncVec (m : ℕ) : Fin m → ℝ :=
  fun k ↦ if k.1 = 0 then 1 else if k.1 = m - 1 then -1 else 0

/-- Definitional unfolding of `wheelCycleOrientIncVec`. -/
theorem wheelCycleOrientIncVec_def (m : ℕ) :
    wheelCycleOrientIncVec m =
      fun k ↦ if k.1 = 0 then 1 else if k.1 = m - 1 then -1 else 0 := by
  unfold wheelCycleOrientIncVec; rfl

@[simp]
theorem wheelCycleOrientIncVec_apply (m : ℕ) (k : Fin m) :
    wheelCycleOrientIncVec m k =
      if k.1 = 0 then 1 else if k.1 = m - 1 then -1 else 0 := by
  unfold wheelCycleOrientIncVec; rfl

/-- The oriented cycle incidence block `C = circ(1, 0, ..., 0, -1)` of order `m`. -/
def wheelCycleOrientInc (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  rowCirculant (wheelCycleOrientIncVec m)

/-- Definitional unfolding of `wheelCycleOrientInc`. -/
theorem wheelCycleOrientInc_def (m : ℕ) :
    wheelCycleOrientInc m = rowCirculant (wheelCycleOrientIncVec m) := by
  unfold wheelCycleOrientInc; rfl

theorem isRowCirculant_wheelCycleOrientInc (m : ℕ) : IsRowCirculant (wheelCycleOrientInc m) := by
  rw [wheelCycleOrientInc_def]; exact isRowCirculant_rowCirculant _

/-- The oriented incidence matrix `N = [[𝟏ᵀ, 0], [-I_m, C]]` of the wheel graph `W_{m+1}`
(Theorem 3.1). -/
def wheelOrientIncMatrix (m : ℕ) : Matrix (Unit ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (onesRow m ℝ) 0 (-1) (wheelCycleOrientInc m)

/-- Definitional unfolding of `wheelOrientIncMatrix`. -/
theorem wheelOrientIncMatrix_def (m : ℕ) :
    wheelOrientIncMatrix m = Matrix.fromBlocks (onesRow m ℝ) 0 (-1) (wheelCycleOrientInc m) := by
  unfold wheelOrientIncMatrix; rfl

/-- The Laplacian matrix `L = [[m, -𝟏ᵀ], [-𝟏, circ(3, -1, 0, ..., 0, -1)]]` of `W_{m+1}`
(Theorem 3.6). -/
def wheelLaplacian (m : ℕ) : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ (m : ℝ)) (-onesRow m ℝ) (-onesCol m ℝ)
    (circTridiag m (3 : ℝ) (-1) (-1))

/-- Definitional unfolding of `wheelLaplacian`. -/
theorem wheelLaplacian_def (m : ℕ) :
    wheelLaplacian m =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ (m : ℝ)) (-onesRow m ℝ) (-onesCol m ℝ)
        (circTridiag m (3 : ℝ) (-1) (-1)) := by
  unfold wheelLaplacian; rfl

/-- Row sum of `wheelCycleOrientInc m` is `0` for `m ≥ 3`. -/
theorem rowSum_wheelCycleOrientInc {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    ∑ j : Fin m, wheelCycleOrientInc m i j = 0 := by
  rw [wheelCycleOrientInc_def, rowSum_rowCirculant]
  let k0 : Fin m := ⟨0, by omega⟩
  let km : Fin m := ⟨m - 1, by omega⟩
  have h0m : k0 ≠ km := Fin.ne_of_val_ne (by dsimp [k0, km]; omega)
  have hsupp : ∀ k : Fin m, k ∉ ({k0, km} : Finset (Fin m)) →
      wheelCycleOrientIncVec m k = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hne0 : k.1 ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
    have hnem : k.1 ≠ m - 1 := fun h ↦ hk.2 (Fin.ext h)
    simp [wheelCycleOrientIncVec_apply, hne0, hnem]
  rw [← Finset.sum_subset (Finset.subset_univ {k0, km}) (fun k _ hk ↦ hsupp k hk)]
  rw [Finset.sum_insert (by simp [h0m]), Finset.sum_singleton]
  simp [k0, km, wheelCycleOrientIncVec_apply, show m - 1 ≠ 0 by omega]

theorem wheelCycleOrientInc_transpose_mul_allOnes {m : ℕ} (hm : 3 ≤ m) :
    (wheelCycleOrientInc m)ᵀ * allOnes m ℝ = 0 := by
  have : NeZero m := ⟨by omega⟩
  calc (wheelCycleOrientInc m)ᵀ * allOnes m ℝ
      = (allOnes m ℝ * wheelCycleOrientInc m)ᵀ := by simp [Matrix.transpose_mul]
    _ = ((0 : ℝ) • allOnes m ℝ)ᵀ := by
        rw [allOnes_mul_of_isRowCirculant (isRowCirculant_wheelCycleOrientInc m)
          (rowSum_wheelCycleOrientInc hm)]
    _ = 0 := by simp

/-- Column sum of `N = wheelOrientIncMatrix m` is `0` (`J_{m+1} * N = 0`). -/
theorem allOnes_block_mul_wheelOrientIncMatrix {m : ℕ} (hm : 3 ≤ m) :
    Matrix.fromBlocks (Matrix.of fun _ _ ↦ (1 : ℝ)) (onesRow m ℝ)
        (onesCol m ℝ) (allOnes m ℝ) * wheelOrientIncMatrix m = 0 := by
  have : NeZero m := ⟨by omega⟩
  rw [wheelOrientIncMatrix_def, Matrix.fromBlocks_multiply]
  have h11 : (Matrix.of fun _ _ : Unit ↦ (1 : ℝ)) * onesRow m ℝ +
      onesRow m ℝ * (-1 : Matrix (Fin m) (Fin m) ℝ) = 0 := by
    ext ⟨⟩ j; simp [Matrix.mul_apply]
  have h12 : (Matrix.of fun _ _ : Unit ↦ (1 : ℝ)) * (0 : Matrix Unit (Fin m) ℝ) +
      onesRow m ℝ * wheelCycleOrientInc m = 0 := by
    rw [Matrix.mul_zero, zero_add,
      onesRow_mul_of_isRowCirculant (isRowCirculant_wheelCycleOrientInc m)
        (rowSum_wheelCycleOrientInc hm), zero_smul]
  have h21 : onesCol m ℝ * onesRow m ℝ +
      allOnes m ℝ * (-1 : Matrix (Fin m) (Fin m) ℝ) = 0 := by
    rw [onesCol_mul_onesRow, Matrix.mul_neg, Matrix.mul_one, add_neg_cancel]
  have h22 : onesCol m ℝ * (0 : Matrix Unit (Fin m) ℝ) +
      allOnes m ℝ * wheelCycleOrientInc m = 0 := by
    rw [Matrix.mul_zero, zero_add,
      allOnes_mul_of_isRowCirculant (isRowCirculant_wheelCycleOrientInc m)
        (rowSum_wheelCycleOrientInc hm), zero_smul]
  rw [h11, h12, h21, h22]
  exact Matrix.fromBlocks_zero

/-- `C * Cᵀ = circ(2, -1, 0, ..., 0, -1)` for `C = circ(1, 0, ..., 0, -1)` and `m ≥ 3`. -/
theorem wheelCycleOrientInc_mul_transpose {m : ℕ} (hm : 3 ≤ m) :
    wheelCycleOrientInc m * (wheelCycleOrientInc m)ᵀ = circTridiag m (2 : ℝ) (-1) (-1) := by
  have : NeZero m := ⟨by omega⟩
  have hcirc : IsRowCirculant (wheelCycleOrientInc m * (wheelCycleOrientInc m)ᵀ) :=
    (isRowCirculant_wheelCycleOrientInc m).mul (isRowCirculant_wheelCycleOrientInc m).transpose
  apply eq_of_isRowCirculant_of_row_zero_eq hcirc (isRowCirculant_circTridiag m 2 (-1) (-1))
  ext j
  rw [Matrix.mul_apply, circTridiag_def, rowCirculant_apply, sub_zero, circTridiagVec_apply]
  let k0 : Fin m := ⟨0, by omega⟩
  let km : Fin m := ⟨m - 1, by omega⟩
  have h0m : k0 ≠ km := Fin.ne_of_val_ne (by dsimp [k0, km]; omega)
  have hsupp : ∀ k : Fin m, k ∉ ({k0, km} : Finset (Fin m)) →
      wheelCycleOrientInc m 0 k * (wheelCycleOrientInc m)ᵀ k j = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hne0 : k.1 ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
    have hnem : k.1 ≠ m - 1 := fun h ↦ hk.2 (Fin.ext h)
    simp [wheelCycleOrientInc_def, rowCirculant_apply, wheelCycleOrientIncVec_apply, hne0, hnem]
  rw [← Finset.sum_subset (Finset.subset_univ {k0, km}) (fun k _ hk ↦ hsupp k hk)]
  rw [Finset.sum_insert (by simp [h0m]), Finset.sum_singleton]
  have h00 : wheelCycleOrientInc m 0 k0 = 1 := by
    simp [wheelCycleOrientInc_def, rowCirculant_apply, wheelCycleOrientIncVec_apply, k0]
  have h0m_val : wheelCycleOrientInc m 0 km = -1 := by
    simp [wheelCycleOrientInc_def, rowCirculant_apply, wheelCycleOrientIncVec_apply, km,
      show m - 1 ≠ 0 by omega]
  rw [h00, h0m_val, one_mul, neg_one_mul]
  simp only [Matrix.transpose_apply, wheelCycleOrientInc_def, rowCirculant_apply,
    wheelCycleOrientIncVec_apply]
  have hk0_eq : (k0 - j).1 = (-j).1 := by simp [k0]
  have hkm_eq : km - j = -(j + ⟨1, by omega⟩) := by
    have h1 : km + ⟨1, by omega⟩ = 0 := by
      apply Fin.ext
      change (m - 1 + 1) % m = 0
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have hneg : km = -⟨1, by omega⟩ := eq_neg_of_add_eq_zero_left h1
    rw [hneg]; abel
  by_cases hj0 : j.1 = 0
  · have hj : j = 0 := Fin.ext hj0
    subst hj
    have hk0 : k0 = 0 := rfl
    simp [hk0, km, show m - 1 ≠ 0 by omega]
    norm_num
  · by_cases hj1 : j.1 = 1
    · have h1 : (k0 - j).1 = m - 1 := by
        rw [hk0_eq, Fin.val_neg', hj1]
        exact Nat.mod_eq_of_lt (by omega)
      have h2 : (km - j).1 = m - 2 := by
        rw [hkm_eq, Fin.val_neg']
        have hval : (j + ⟨1, by omega⟩).1 = 2 := by
          rw [Fin.val_add, hj1]; dsimp only; exact Nat.mod_eq_of_lt (by omega)
        rw [hval]
        exact Nat.mod_eq_of_lt (by omega)
      simp [hj1, h1, h2, show m - 1 ≠ 0 by omega,
        show m - 2 ≠ 0 by omega, show m - 2 ≠ m - 1 by omega]
    · by_cases hjm : j.1 = m - 1
      · have h1 : (k0 - j).1 = 1 := by
          rw [hk0_eq, Fin.val_neg', hjm]
          have : m - (m - 1) = 1 := by omega
          rw [this]; exact Nat.mod_eq_of_lt (by omega)
        have h2 : (km - j).1 = 0 := by
          have : km = j := Fin.ext hjm.symm
          rw [this, sub_self]; rfl
        simp [hjm, h1, h2, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega,
          show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ m - 1 by omega]
      · have h1 : (k0 - j).1 = m - j.1 := by
          rw [hk0_eq, Fin.val_neg']
          exact Nat.mod_eq_of_lt (by omega)
        have h2 : (km - j).1 = m - 1 - j.1 := by
          rw [hkm_eq, Fin.val_neg']
          have hval : (j + ⟨1, by omega⟩).1 = j.1 + 1 := by
            rw [Fin.val_add]; dsimp only; exact Nat.mod_eq_of_lt (by omega)
          rw [hval]
          have : m - (j.1 + 1) = m - 1 - j.1 := by omega
          rw [this]; exact Nat.mod_eq_of_lt (by omega)
        simp [hj0, hj1, hjm, h1, h2, show m - j.1 ≠ 0 by omega, show m - j.1 ≠ m - 1 by omega,
          show m - 1 - j.1 ≠ 0 by omega, show m - 1 - j.1 ≠ m - 1 by omega]

/-- `C * Cᵀ + I_m = circ(3, -1, 0, ..., 0, -1)` for `C = circ(1, 0, ..., 0, -1)` and `m ≥ 3`. -/
theorem wheelCycleOrientInc_mul_transpose_add_one {m : ℕ} (hm : 3 ≤ m) :
    wheelCycleOrientInc m * (wheelCycleOrientInc m)ᵀ + 1 = circTridiag m (3 : ℝ) (-1) (-1) := by
  have : NeZero m := ⟨by omega⟩
  rw [wheelCycleOrientInc_mul_transpose hm, circTridiag_def, circTridiag_def,
    ← rowCirculant_single_one, ← rowCirculant_add]
  congr 1
  ext k
  simp only [Pi.add_apply, circTridiagVec_apply, Pi.single_apply]
  by_cases h0 : k.1 = 0
  · have hk : k = 0 := Fin.ext h0
    simp [hk]; norm_num
  · have hk : k ≠ 0 := fun h ↦ h0 (congrArg Fin.val h)
    simp [h0, hk]

/-- Row sum of `circ(3, -1, 0, ..., 0, -1)` is `1` for `m ≥ 3`. -/
theorem rowSum_circTridiag_three_neg_one {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    ∑ j : Fin m, circTridiag m (3 : ℝ) (-1) (-1) i j = 1 := by
  rw [circTridiag_def, rowSum_rowCirculant]
  let k0 : Fin m := ⟨0, by omega⟩
  let k1 : Fin m := ⟨1, by omega⟩
  let km : Fin m := ⟨m - 1, by omega⟩
  have h01 : k0 ≠ k1 := Fin.ne_of_val_ne (by dsimp [k0, k1]; omega)
  have h0m : k0 ≠ km := Fin.ne_of_val_ne (by dsimp [k0, km]; omega)
  have h1m : k1 ≠ km := Fin.ne_of_val_ne (by dsimp [k1, km]; omega)
  have hsupp : ∀ k : Fin m, k ∉ ({k0, k1, km} : Finset (Fin m)) →
      circTridiagVec m (3 : ℝ) (-1) (-1) k = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hne0 : k.1 ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
    have hne1 : k.1 ≠ 1 := fun h ↦ hk.2.1 (Fin.ext h)
    have hnem : k.1 ≠ m - 1 := fun h ↦ hk.2.2 (Fin.ext h)
    simp [circTridiagVec_apply, hne0, hne1, hnem]
  rw [← Finset.sum_subset (Finset.subset_univ {k0, k1, km}) (fun k _ hk ↦ hsupp k hk)]
  rw [Finset.sum_insert (by simp [h01, h0m]), Finset.sum_insert (by simp [h1m]),
    Finset.sum_singleton]
  simp [k0, k1, km, circTridiagVec_apply, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega]
  norm_num

/-- `L = N * Nᵀ` for the wheel graph `W_{m+1}` (`m ≥ 3`). -/
theorem wheelOrientIncMatrix_mul_transpose {m : ℕ} (hm : 3 ≤ m) :
    wheelOrientIncMatrix m * (wheelOrientIncMatrix m)ᵀ = wheelLaplacian m := by
  rw [wheelOrientIncMatrix_def, wheelLaplacian_def, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.transpose_neg, Matrix.transpose_one, onesRow_transpose,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_one, Matrix.one_mul, neg_neg, onesRow_mul_onesCol,
    add_comm (1 : Matrix (Fin m) (Fin m) ℝ)]
  rw [wheelCycleOrientInc_mul_transpose_add_one hm]

/-! ### Exact identification with `SimpleGraph.wheelGraph m` degree, adjacency, and Laplacian -/

private lemma degree_wheelGraph_none {m : ℕ} :
    (wheelGraph m).degree none = m := by
  have hset : (wheelGraph m).neighborFinset none = Finset.univ.image Option.some := by
    ext x
    cases x with
    | none => simp [SimpleGraph.mem_neighborFinset]
    | some i => simp [SimpleGraph.mem_neighborFinset]
  rw [SimpleGraph.degree, hset, Finset.card_image_of_injective _ (Option.some_injective _),
    Finset.card_univ, Fintype.card_fin]

private lemma degree_wheelGraph_some {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (wheelGraph m).degree (some i) = 3 := by
  have : NeZero m := ⟨by omega⟩
  let u1 : Option (Fin m) := none
  let u2 : Option (Fin m) := some (i + ⟨1, by omega⟩)
  let u3 : Option (Fin m) := some (i - ⟨1, by omega⟩)
  have h12 : u1 ≠ u2 := by simp [u1, u2]
  have h13 : u1 ≠ u3 := by simp [u1, u3]
  have h23 : u2 ≠ u3 := by
    intro h
    have heq : i + ⟨1, by omega⟩ = i - ⟨1, by omega⟩ := Option.some.inj h
    have hsum : i + (⟨1, by omega⟩ + ⟨1, by omega⟩) = i := by
      calc i + (⟨1, by omega⟩ + ⟨1, by omega⟩)
          = (i + ⟨1, by omega⟩) + ⟨1, by omega⟩ := (add_assoc _ _ _).symm
        _ = (i - ⟨1, by omega⟩) + ⟨1, by omega⟩ := by rw [heq]
        _ = i := sub_add_cancel _ _
    have h2 : (⟨1, by omega⟩ : Fin m) + ⟨1, by omega⟩ = 0 := by
      simpa using congrArg (fun x ↦ x - i) hsum
    have hval := congrArg Fin.val h2
    change (1 + 1) % m = 0 at hval
    rw [Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have hset : (wheelGraph m).neighborFinset (some i) = {u1, u2, u3} := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    cases x with
    | none => simp [u1]
    | some j =>
      simp only [wheelGraph_adj_some_some, SimpleGraph.cycleGraph_adj', u1, u2, u3,
        Option.some.injEq, false_or, reduceCtorEq]
      constructor
      · rintro (h | h)
        · right
          have hsub : i - j = ⟨1, by omega⟩ := Fin.ext h
          calc j = i - (i - j) := (sub_sub_cancel i j).symm
            _ = i - ⟨1, by omega⟩ := by rw [hsub]
        · left
          have hsub : j - i = ⟨1, by omega⟩ := Fin.ext h
          calc j = (j - i) + i := (sub_add_cancel j i).symm
            _ = i + (j - i) := add_comm _ _
            _ = i + ⟨1, by omega⟩ := by rw [hsub]
      · rintro (rfl | rfl)
        · right
          have hsub : i + ⟨1, by omega⟩ - i = ⟨1, by omega⟩ := by abel
          exact congrArg Fin.val hsub
        · left
          have hsub : i - (i - ⟨1, by omega⟩) = ⟨1, by omega⟩ := by abel
          exact congrArg Fin.val hsub
  rw [SimpleGraph.degree, hset, Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

private lemma cycleGraph_adj_iff_sub_one_or_last {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    (cycleGraph m).Adj i j ↔ (j - i).1 = 1 ∨ (j - i).1 = m - 1 := by
  have : NeZero m := ⟨by omega⟩
  rw [SimpleGraph.cycleGraph_adj']
  constructor
  · rintro (h | h)
    · right
      have hsub : j - i = -(i - j) := by abel
      rw [hsub, Fin.val_neg', h]
      exact Nat.mod_eq_of_lt (by omega)
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr h
    · left
      have hsub : i - j = -(j - i) := by abel
      rw [hsub, Fin.val_neg', h]
      have : m - (m - 1) = 1 := by omega
      rw [this]
      exact Nat.mod_eq_of_lt (by omega)

/-- Exact identification: `wheelSignlessLaplacian m` equals the reindexed signless Laplacian
`(wheelGraph m).degMatrix ℝ + (wheelGraph m).adjMatrix ℝ` of `SimpleGraph.wheelGraph m`. -/
theorem wheelSignlessLaplacian_eq_reindex {m : ℕ} (hm : 3 ≤ m) :
    wheelSignlessLaplacian m =
      Matrix.reindex (wheelVertexEquiv m) (wheelVertexEquiv m)
        ((wheelGraph m).degMatrix ℝ + (wheelGraph m).adjMatrix ℝ) := by
  ext u v
  rcases u with u | i <;> rcases v with v | j
  · cases u; cases v
    simp [wheelSignlessLaplacian_def, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
      degree_wheelGraph_none]
  · cases u
    simp [wheelSignlessLaplacian_def, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
  · cases v
    simp [wheelSignlessLaplacian_def, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
  · simp only [wheelSignlessLaplacian_def, Matrix.fromBlocks_apply₂₂, circTridiag_def,
      rowCirculant_apply, circTridiagVec_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      wheelVertexEquiv_symm_inr, Matrix.add_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
      SimpleGraph.adjMatrix_apply, wheelGraph_adj_some_some, Option.some.injEq]
    by_cases hij : i = j
    · subst hij
      have h0 : (i - i).1 = 0 := by
        have : NeZero m := ⟨by omega⟩
        simp
      simp [h0, degree_wheelGraph_some hm i]
    · have hsub0 : (j - i).1 ≠ 0 := by
        intro h0
        have : NeZero m := ⟨by omega⟩
        exact hij (sub_eq_zero.mp (Fin.ext h0)).symm
      simp only [hsub0, hij, ↓reduceIte, zero_add, cycleGraph_adj_iff_sub_one_or_last hm i j]
      by_cases h1 : (j - i).1 = 1
      · simp [h1]
      · by_cases hm1 : (j - i).1 = m - 1
        · simp [hm1]
        · simp [h1, hm1]

/-- Exact identification: `wheelLaplacian m` equals the reindexed canonical Mathlib Laplacian
`(wheelGraph m).lapMatrix ℝ` of `SimpleGraph.wheelGraph m`. -/
theorem wheelLaplacian_eq_reindex_lapMatrix {m : ℕ} (hm : 3 ≤ m) :
    wheelLaplacian m =
      Matrix.reindex (wheelVertexEquiv m) (wheelVertexEquiv m) ((wheelGraph m).lapMatrix ℝ) := by
  ext u v
  rcases u with u | i <;> rcases v with v | j
  · cases u; cases v
    simp [wheelLaplacian_def, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix, degree_wheelGraph_none]
  · cases u
    simp [wheelLaplacian_def, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix]
  · cases v
    simp [wheelLaplacian_def, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix]
  · simp only [wheelLaplacian_def, Matrix.fromBlocks_apply₂₂, circTridiag_def,
      rowCirculant_apply, circTridiagVec_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      wheelVertexEquiv_symm_inr, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, wheelGraph_adj_some_some,
      Option.some.injEq]
    by_cases hij : i = j
    · subst hij
      have h0 : (i - i).1 = 0 := by
        have : NeZero m := ⟨by omega⟩
        simp
      simp [h0, degree_wheelGraph_some hm i]
    · have hsub0 : (j - i).1 ≠ 0 := by
        intro h0
        have : NeZero m := ⟨by omega⟩
        exact hij (sub_eq_zero.mp (Fin.ext h0)).symm
      simp only [hsub0, hij, ↓reduceIte, zero_sub, cycleGraph_adj_iff_sub_one_or_last hm i j]
      by_cases h1 : (j - i).1 = 1
      · simp [h1]
      · by_cases hm1 : (j - i).1 = m - 1
        · simp [hm1]
        · simp [h1, hm1]

end Papers.arxiv_2201_02579
