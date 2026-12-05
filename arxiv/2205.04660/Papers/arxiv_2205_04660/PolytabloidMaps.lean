/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua E. Ducey, Colby J. Sherwood, "A
   representation-theoretic computation of the rank of $1$-intersection incidence matrices:
   $2$-subsets vs. $n$-subsets", arXiv:2205.04660, https://arxiv.org/abs/2205.04660, DOI:
   https://doi.org/10.1080/00927872.2025.2539431. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.Basic
public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.StandardBasis
public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.SpechtSeries
public import Papers.arxiv_2205_04660.IncidenceMatrix

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Polytabloid Evaluations and General Intersection Maps

This module formalizes transported two-row polytabloids and Section 5 of Ducey and Sherwood
(arXiv:2205.04660):

1. Transported two-row $j$-polytabloids `twoRowPrefixPolytabloid` and full polytabloids
   `twoRowPolytabloid` in `M^{(m-n, n)}`, together with their filtration membership and
   compatibility with `twoRowInclusionHom`.
2. **Lemma 5.1**: for `0 ≤ i ≤ k ≤ n`, `2 * n ≤ m`, and `j ≤ k`,
   `subsetIntersectionHom` maps any $j$-polytabloid `e_t^j` into the span of $j$-polytabloids
   (and into `twoRowSpechtFiltration F hk j` over any field `F`), and composing with
   `twoRowInclusionHom R hk hj` produces
   `(polytabloidCoeff m k n i j : R) • twoRowPolytabloid R hj (twoRowTruncate _ t)`.
3. **Corollary 5.2** and the Section 5 inclusion remark: over any field `F`, whenever
   `CharZero F` or `p ∤ Nat.choose k i`, the rank of `W_{k,n}^i(m)` is at least
   `Nat.choose m k - Nat.choose m (k - 1)`.

All results are proved under standard Lean axioms.

## Source correspondence

Formalizes `\label{lem:maps3}`, Corollary 5.2, and the Section 5 inclusion remark from
`main.tex` (arXiv:2205.04660).
-/

public section

namespace Papers.arxiv_2205_04660

open TauCeti SymmetricGroup
open scoped SymmetricGroup BigOperators

/-! ### Two-row tableau helpers and transported $j$-polytabloids -/

section Polytabloids

/-- Entry of a two-row `(m - k, k)`-tableau `t` in row `0`, column `c < m - k`, in `Fin m`. -/
noncomputable def twoRowRowZeroEntry {m k : ℕ} (hk : 2 * k ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk)))
    (c : ℕ) (hc : c < m - k) : Fin m :=
  finCongr (YoungDiagram.card_ofPartition (Nat.Partition.twoRow m k hk))
    (t ⟨(0, c), (YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_iff_lt_rowLen.mpr
        (by rw [YoungDiagram.rowLen_ofPartition_twoRow_zero]; exact hc))⟩)

/-- Unfolding identity for `twoRowRowZeroEntry`. -/
theorem twoRowRowZeroEntry_def {m k : ℕ} (hk : 2 * k ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk)))
    (c : ℕ) (hc : c < m - k) :
    twoRowRowZeroEntry hk t c hc =
      finCongr (YoungDiagram.card_ofPartition (Nat.Partition.twoRow m k hk))
        (t ⟨(0, c), (YoungDiagram.mem_cells _).mpr
          (YoungDiagram.mem_iff_lt_rowLen.mpr
            (by rw [YoungDiagram.rowLen_ofPartition_twoRow_zero]; exact hc))⟩) := by
  rfl

/-- Entry of a two-row `(m - k, k)`-tableau `t` in row `1`, column `c < k`, in `Fin m`. -/
noncomputable def twoRowRowOneEntry {m k : ℕ} (hk : 2 * k ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk)))
    (c : ℕ) (hc : c < k) : Fin m :=
  finCongr (YoungDiagram.card_ofPartition (Nat.Partition.twoRow m k hk))
    (t ⟨(1, c), (YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_iff_lt_rowLen.mpr
        (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; exact hc))⟩)

/-- Unfolding identity for `twoRowRowOneEntry`. -/
theorem twoRowRowOneEntry_def {m k : ℕ} (hk : 2 * k ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk)))
    (c : ℕ) (hc : c < k) :
    twoRowRowOneEntry hk t c hc =
      finCongr (YoungDiagram.card_ofPartition (Nat.Partition.twoRow m k hk))
        (t ⟨(1, c), (YoungDiagram.mem_cells _).mpr
          (YoungDiagram.mem_iff_lt_rowLen.mpr
            (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; exact hc))⟩) := by
  rfl

/-- The `k`-element subset of `Fin m` formed by the second-row entries of `t`. -/
noncomputable def twoRowSecondRow {m k : ℕ} (hk : 2 * k ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk))) :
    {S : Finset (Fin m) // S.card = k} :=
  let e := finCongr (YoungDiagram.card_ofPartition (Nat.Partition.twoRow m k hk))
  ⟨Finset.univ.filter fun x : Fin m ↦ YoungTableau.rowIndex t (e.symm x) = 1, by
    have hcard := YoungTableau.card_filter_rowIndex_eq t 1
    rw [YoungDiagram.rowLen_ofPartition_twoRow_one] at hcard
    exact (Finset.card_equiv e.symm fun x ↦ by simp).trans hcard⟩

/-- Unfolding identity for `twoRowSecondRow`. -/
theorem twoRowSecondRow_val {m k : ℕ} (hk : 2 * k ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk))) :
    (twoRowSecondRow hk t).1 =
      Finset.univ.filter fun x : Fin m ↦
        YoungTableau.rowIndex t
          ((finCongr (YoungDiagram.card_ofPartition (Nat.Partition.twoRow m k hk))).symm x) =
          1 := by
  rfl

/-- Membership characterization for the second row of a two-row tableau. -/
@[simp]
theorem mem_twoRowSecondRow_iff {m k : ℕ} (hk : 2 * k ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk))) (x : Fin m) :
    x ∈ (twoRowSecondRow hk t).1 ↔
      YoungTableau.rowIndex t
        ((finCongr (YoungDiagram.card_ofPartition (Nat.Partition.twoRow m k hk))).symm x) = 1 := by
  rw [twoRowSecondRow_val, Finset.mem_filter]
  simp

/-- Row-0 entries of a two-row tableau do not belong to its second row. -/
theorem twoRowRowZeroEntry_not_mem_secondRow {m k : ℕ} (hk : 2 * k ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk)))
    (c : ℕ) (hc : c < m - k) :
    twoRowRowZeroEntry hk t c hc ∉ (twoRowSecondRow hk t).1 := by
  rw [mem_twoRowSecondRow_iff, twoRowRowZeroEntry_def, Equiv.symm_apply_apply,
    YoungTableau.rowIndex_apply]
  exact Nat.zero_ne_one

/-- Row-1 entries of a two-row tableau belong to its second row. -/
theorem twoRowRowOneEntry_mem_secondRow {m k : ℕ} (hk : 2 * k ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk)))
    (c : ℕ) (hc : c < k) :
    twoRowRowOneEntry hk t c hc ∈ (twoRowSecondRow hk t).1 := by
  rw [mem_twoRowSecondRow_iff, twoRowRowOneEntry_def, Equiv.symm_apply_apply,
    YoungTableau.rowIndex_apply]

/-- The first `j ≤ k` row-0 entries of a two-row tableau are pairwise distinct. -/
theorem twoRowRowZeroEntry_injective {m k : ℕ} (hk : 2 * k ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk))) {j : ℕ}
    (hj : j ≤ k) :
    Function.Injective (fun r : Fin j ↦ twoRowRowZeroEntry hk t r.1 (by omega)) := by
  intro r₁ r₂ h
  dsimp only at h
  rw [twoRowRowZeroEntry_def, twoRowRowZeroEntry_def] at h
  exact Fin.ext (congrArg (fun x : ℕ × ℕ ↦ x.2)
    (congrArg Subtype.val (t.injective ((finCongr _).injective h))))

/-- The first `j ≤ k` row-1 entries of a two-row tableau are pairwise distinct. -/
theorem twoRowRowOneEntry_injective {m k : ℕ} (hk : 2 * k ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk))) {j : ℕ}
    (hj : j ≤ k) :
    Function.Injective (fun r : Fin j ↦ twoRowRowOneEntry hk t r.1 (by omega)) := by
  intro r₁ r₂ h
  dsimp only at h
  rw [twoRowRowOneEntry_def, twoRowRowOneEntry_def] at h
  exact Fin.ext (congrArg (fun x : ℕ × ℕ ↦ x.2)
    (congrArg Subtype.val (t.injective ((finCongr _).injective h))))

/-- Every row-0 entry of a two-row tableau is distinct from every row-1 entry. -/
theorem twoRowRowZeroEntry_ne_rowOneEntry {m k : ℕ} (hk : 2 * k ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk)))
    {c₁ c₂ : ℕ} (hc₁ : c₁ < m - k) (hc₂ : c₂ < k) :
    twoRowRowZeroEntry hk t c₁ hc₁ ≠ twoRowRowOneEntry hk t c₂ hc₂ := fun h ↦
  twoRowRowZeroEntry_not_mem_secondRow hk t c₁ hc₁ (h ▸ twoRowRowOneEntry_mem_secondRow hk t c₂ hc₂)

/-- The transported $j$-polytabloid $e_t^j$ in `M^{(m - n, n)}`, obtained by applying
`permutationModuleShapePartitionEquiv` to `YoungTableau.prefixPolytabloid R t j`. -/
noncomputable def twoRowPrefixPolytabloid (R : Type*) [CommRing R] {m n : ℕ}
    (hn : 2 * n ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m n hn))) (j : ℕ) :
    (permutationModule (R := R) (Nat.Partition.twoRow m n hn)).V :=
  (permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m n hn)).toLinearEquiv
    (YoungTableau.prefixPolytabloid R t j)

/-- Unfolding identity for `twoRowPrefixPolytabloid`. -/
theorem twoRowPrefixPolytabloid_def (R : Type*) [CommRing R] {m n : ℕ} (hn : 2 * n ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m n hn))) (j : ℕ) :
    twoRowPrefixPolytabloid R hn t j =
      (permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m n hn)).toLinearEquiv
        (YoungTableau.prefixPolytabloid R t j) := by
  rfl

/-- The transported full polytabloid $e_t$ in `M^{(m - n, n)}`, obtained by applying
`permutationModuleShapePartitionEquiv` to `YoungTableau.polytabloid t`. -/
noncomputable def twoRowPolytabloid (R : Type*) [CommRing R] {m n : ℕ} (hn : 2 * n ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m n hn))) :
    (permutationModule (R := R) (Nat.Partition.twoRow m n hn)).V :=
  (permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m n hn)).toLinearEquiv
    (YoungTableau.polytabloid (R := R) t)

/-- Unfolding identity for `twoRowPolytabloid`. -/
theorem twoRowPolytabloid_def (R : Type*) [CommRing R] {m n : ℕ} (hn : 2 * n ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m n hn))) :
    twoRowPolytabloid R hn t =
      (permutationModuleShapePartitionEquiv R (Nat.Partition.twoRow m n hn)).toLinearEquiv
        (YoungTableau.polytabloid (R := R) t) := by
  rfl

/-- At `j = 0`, `twoRowPrefixPolytabloid R hn t 0` is the tabloid basis vector corresponding to
the `n`-subset `twoRowSecondRow hn t`. -/
theorem twoRowPrefixPolytabloid_zero (R : Type*) [CommRing R] {m n : ℕ} (hn : 2 * n ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m n hn))) :
    twoRowPrefixPolytabloid R hn t 0 =
      (twoRowPermutationModuleEquiv R m n hn).toLinearEquiv.symm
        (MonoidAlgebra.single (twoRowSecondRow hn t) (1 : R)) := by
  apply (twoRowPermutationModuleEquiv R m n hn).injective
  change twoRowPermutationModuleEquiv R m n hn (twoRowPrefixPolytabloid R hn t 0) =
    (twoRowPermutationModuleEquiv R m n hn).toLinearEquiv
      ((twoRowPermutationModuleEquiv R m n hn).toLinearEquiv.symm _)
  rw [LinearEquiv.apply_symm_apply, twoRowPrefixPolytabloid_def,
    YoungTableau.prefixPolytabloid_zero]
  exact SymmetricGroup.twoRowEquiv_shapePartitionEquiv_tabloid R hn t

/-- At `j = n`, `twoRowPrefixPolytabloid R hn t n` coincides with `twoRowPolytabloid R hn t`. -/
theorem twoRowPrefixPolytabloid_self (R : Type*) [CommRing R] {m n : ℕ} (hn : 2 * n ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m n hn))) :
    twoRowPrefixPolytabloid R hn t n = twoRowPolytabloid R hn t := by
  rw [twoRowPrefixPolytabloid_def, twoRowPolytabloid_def,
    YoungTableau.prefixPolytabloid_eq_polytabloid_of_rowLen_one_le R t
      (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one])]

/-- Transported form of `SymmetricGroup.twoRowInclusionHom_prefixPolytabloid`. -/
theorem twoRowInclusionHom_twoRowPrefixPolytabloid (R : Type*) [CommRing R] {m k j : ℕ}
    (hk : 2 * k ≤ m) (hjk : j ≤ k)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk))) :
    twoRowInclusionHom R hk (by omega : 2 * j ≤ m) (twoRowPrefixPolytabloid R hk t j) =
      twoRowPolytabloid R (by omega : 2 * j ≤ m) (YoungTableau.twoRowTruncate hjk t) :=
  SymmetricGroup.twoRowInclusionHom_prefixPolytabloid R hk hjk t

/-- For `j = k`, the downward inclusion map `twoRowInclusionHom R hk hk` is the identity. -/
theorem twoRowInclusionHom_self (R : Type*) [CommRing R] {m k : ℕ} (hk : 2 * k ≤ m)
    (v : (permutationModule (R := R) (Nat.Partition.twoRow m k hk)).V) :
    twoRowInclusionHom R hk hk v = v := by
  apply (twoRowPermutationModuleEquiv R m k hk).injective
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single q r =>
    rw [← mul_one r, ← smul_eq_mul, ← MonoidAlgebra.smul_single]
    simp only [map_smul]
    congr 1
    change twoRowPermutationModuleEquiv R m k hk _ = twoRowPermutationModuleEquiv R m k hk _
    rw [twoRowInclusionHom_single, twoRowPermutationModuleEquiv_single,
      Finset.sum_eq_single (twoRowTabloidEquivFinset m k hk q)]
    · exact ite_eq_left_iff.mpr fun h ↦ absurd Finset.Subset.rfl h
    · intro T _ hne
      refine ite_eq_right_iff.mpr fun hsub ↦ absurd ?_ hne
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub
        (by rw [T.2, (twoRowTabloidEquivFinset m k hk q).2]))
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- Over any field `F`, every transported $j$-polytabloid (`j ≤ k`) lies in
`twoRowSpechtFiltration F hk j`. -/
theorem twoRowPrefixPolytabloid_mem_twoRowSpechtFiltration (F : Type*) [Field F] {m k : ℕ}
    (hk : 2 * k ≤ m) :
    ∀ {j : ℕ}, j ≤ k →
      ∀ t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk)),
        twoRowPrefixPolytabloid F hk t j ∈ twoRowSpechtFiltration F hk j
  | 0, _, _ => by
    rw [twoRowSpechtFiltration_zero]
    trivial
  | j + 1, hj, t => by
    rw [← ker_twoRowInclusionHom_inf_spechtFiltration F hk hj]
    refine ⟨twoRowInclusionHom_prefixPolytabloid_succ_eq_zero F hk hj t, ?_⟩
    have hmap : twoRowPrefixPolytabloid F hk t (j + 1) ∈
        (Submodule.span F (Set.range fun u : YoungTableau _ ↦
          YoungTableau.prefixPolytabloid F u j)).map
          (permutationModuleShapePartitionEquiv F (Nat.Partition.twoRow m k hk)).toLinearMap :=
      Submodule.mem_map_of_mem (YoungTableau.prefixPolytabloid_mem_span_of_le F t (Nat.le_succ j))
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    have hle : Submodule.span F (Set.range fun u ↦ twoRowPrefixPolytabloid F hk u j) ≤
        (twoRowSpechtFiltration F hk j).toSubmodule := by
      rw [Submodule.span_le]
      rintro _ ⟨u, rfl⟩
      exact twoRowPrefixPolytabloid_mem_twoRowSpechtFiltration F hk (Nat.le_of_succ_le hj) u
    exact hle hmap

/-- Over any field `F`, every transported full polytabloid lies in `twoRowSpechtSubrep F hj`. -/
theorem twoRowPolytabloid_mem_twoRowSpechtSubrep (F : Type*) [Field F] {m j : ℕ} (hj : 2 * j ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m j hj))) :
    twoRowPolytabloid F hj t ∈ twoRowSpechtSubrep F hj := by
  rw [twoRowSpechtSubrep_def, ← twoRowPrefixPolytabloid_self F hj t]
  exact twoRowPrefixPolytabloid_mem_twoRowSpechtFiltration F hj le_rfl t

/-- Over any field `F`, `(twoRowSpechtSubrep F hj).toSubmodule` is spanned by all
`twoRowPolytabloid F hj t`. -/
theorem twoRowSpechtSubrep_toSubmodule_eq_span (F : Type*) [Field F] {m j : ℕ} (hj : 2 * j ≤ m) :
    (twoRowSpechtSubrep F hj).toSubmodule =
      Submodule.span F (Set.range fun t : YoungTableau
        (YoungDiagram.ofPartition (Nat.Partition.twoRow m j hj)) ↦ twoRowPolytabloid F hj t) := by
  have hle : Submodule.span F (Set.range fun t ↦ twoRowPolytabloid F hj t) ≤
      (twoRowSpechtSubrep F hj).toSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact twoRowPolytabloid_mem_twoRowSpechtSubrep F hj t
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hspan_eq : Submodule.span F (Set.range fun t ↦ twoRowPolytabloid F hj t) =
      (spechtSubrepresentation (R := F)
        (YoungDiagram.ofPartition (Nat.Partition.twoRow m j hj))).toSubmodule.map
        (permutationModuleShapePartitionEquiv F (Nat.Partition.twoRow m j hj)).toLinearMap := by
    rw [spechtSubrepresentation_toSubmodule, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hspan_eq, LinearEquiv.finrank_map_eq
      (permutationModuleShapePartitionEquiv F (Nat.Partition.twoRow m j hj)).toLinearEquiv,
    finrank_spechtSubrepresentation_twoRow F hj, finrank_twoRowSpechtSubrep F hj]

end Polytabloids

/-! ### Private algebraic helpers for antisymmetrizer products and tableau construction -/

section PrivateHelpers

private theorem asAlgebraHom_intertwining {R G V₁ V₂ : Type*} [CommRing R] [Group G]
    [AddCommMonoid V₁] [AddCommMonoid V₂] [Module R V₁] [Module R V₂]
    {ρ₁ : Representation R G V₁} {ρ₂ : Representation R G V₂}
    (f : Representation.IntertwiningMap ρ₁ ρ₂) (x : MonoidAlgebra R G) (v : V₁) :
    f (ρ₁.asAlgebraHom x v) = ρ₂.asAlgebraHom x (f v) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | single σ r =>
    rw [← mul_one r, ← smul_eq_mul, ← MonoidAlgebra.smul_single, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      Representation.asAlgebraHom_single_one, Representation.asAlgebraHom_single_one,
      f.isIntertwining]

private theorem asAlgebraHom_shapeEquiv (R : Type*) [CommRing R] {m : ℕ} (ν : m.Partition)
    (x : MonoidAlgebra R (Equiv.Perm (Fin m)))
    (v : (permutationModule (R := R) (shapePartition (YoungDiagram.ofPartition ν))).V) :
    let e := finCongr (YoungDiagram.card_ofPartition ν)
    permutationModuleShapePartitionEquiv R ν
      ((permutationModule (R := R) (shapePartition (YoungDiagram.ofPartition ν))).ρ.asAlgebraHom
        (MonoidAlgebra.mapDomain e.symm.permCongr x) v) =
      (permutationModule (R := R) ν).ρ.asAlgebraHom x
        (permutationModuleShapePartitionEquiv R ν v) := by
  intro e
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    rw [MonoidAlgebra.mapDomain_zero, map_zero, LinearMap.zero_apply, map_zero, map_zero,
      LinearMap.zero_apply]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [MonoidAlgebra.mapDomain_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      map_add, hx₁, hx₂]
  | single σ r =>
    rw [MonoidAlgebra.mapDomain_single, ← mul_one r, ← smul_eq_mul,
      ← MonoidAlgebra.smul_single, ← MonoidAlgebra.smul_single, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      Representation.asAlgebraHom_single_one, Representation.asAlgebraHom_single_one]
    congr 1
    exact LinearMap.congr_fun ((permutationModuleShapePartitionEquiv R ν).isIntertwining' σ) v

private theorem permCongr_swap_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (x y : β) :
    e.symm.permCongr (Equiv.swap x y) = Equiv.swap (e.symm x) (e.symm y) := by
  ext z
  rw [Equiv.permCongr_apply, Equiv.symm_symm]
  by_cases h1 : e z = x
  · rw [h1, Equiv.swap_apply_left, (Equiv.eq_symm_apply e).mpr h1, Equiv.swap_apply_left]
  · by_cases h2 : e z = y
    · rw [h2, Equiv.swap_apply_right, (Equiv.eq_symm_apply e).mpr h2, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.symm_apply_apply,
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (by rw [h, Equiv.apply_symm_apply]))
          (fun h ↦ h2 (by rw [h, Equiv.apply_symm_apply]))]

private noncomputable def swapAntisymProd (R : Type*) [CommRing R] {m j : ℕ}
    (a b : Fin j → Fin m) : MonoidAlgebra R (Equiv.Perm (Fin m)) :=
  ((List.finRange j).map fun r ↦ 1 - MonoidAlgebra.single (Equiv.swap (a r) (b r)) (1 : R)).prod

private theorem twoRowPrefixPolytabloid_eq_asAlgebraHom (R : Type*) [CommRing R] {m k j : ℕ}
    (hk : 2 * k ≤ m) (hjk : j ≤ k)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk))) :
    twoRowPrefixPolytabloid R hk t j =
      (permutationModule (R := R) (Nat.Partition.twoRow m k hk)).ρ.asAlgebraHom
        (swapAntisymProd R (fun r : Fin j ↦ twoRowRowZeroEntry hk t r.1 (by omega))
          (fun r : Fin j ↦ twoRowRowOneEntry hk t r.1 (by omega)))
        (twoRowPrefixPolytabloid R hk t 0) := by
  let e := finCongr (YoungDiagram.card_ofPartition (Nat.Partition.twoRow m k hk))
  let a : Fin j → Fin m := fun r ↦ twoRowRowZeroEntry hk t r.1 (by omega)
  let b : Fin j → Fin m := fun r ↦ twoRowRowOneEntry hk t r.1 (by omega)
  rw [twoRowPrefixPolytabloid_def, twoRowPrefixPolytabloid_def,
    YoungTableau.prefixPolytabloid_zero, YoungTableau.prefixPolytabloid_def,
    YoungTableau.prefixColAntisymmetrizer_eq_prod_of_twoRow R
      (YoungDiagram.rowLen_ofPartition_twoRow_of_two_le hk le_rfl) t
      (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; exact hjk)]
  have hmap : MonoidAlgebra.mapDomain e.symm.permCongr (swapAntisymProd R a b) =
      ((List.finRange j).map fun r ↦
        1 - MonoidAlgebra.single
          (Equiv.swap
            (t ⟨(0, r.1), (YoungDiagram.mem_cells _).mpr
              (YoungDiagram.mem_iff_lt_rowLen.mpr
                ((r.2.trans_le
                    (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; exact hjk)).trans_le
                  ((YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk)).rowLen_anti 0 1
                    (Nat.zero_le 1))))⟩)
            (t ⟨(1, r.1), (YoungDiagram.mem_cells _).mpr
              (YoungDiagram.mem_iff_lt_rowLen.mpr
                (r.2.trans_le (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; exact hjk)))⟩))
          (1 : R)).prod := by
    change MonoidAlgebra.mapDomainAlgHom R R e.symm.permCongrHom.toMonoidHom
      (swapAntisymProd R a b) = _
    dsimp only [swapAntisymProd]
    rw [map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun r _ ↦ ?_
    simp only [Function.comp_apply, map_sub, map_one, MonoidAlgebra.mapDomainAlgHom_apply,
      MonoidAlgebra.mapDomain_single]
    have hsw : e.symm.permCongrHom.toMonoidHom (Equiv.swap (a r) (b r)) =
        Equiv.swap (e.symm (a r)) (e.symm (b r)) := permCongr_swap_eq e (a r) (b r)
    rw [hsw]
    simp [a, b, e, twoRowRowZeroEntry_def, twoRowRowOneEntry_def]
  rw [← hmap]
  exact asAlgebraHom_shapeEquiv R (Nat.Partition.twoRow m k hk) (swapAntisymProd R a b) _

private theorem twoRowEquiv_twoRowPrefixPolytabloid (R : Type*) [CommRing R] {m k j : ℕ}
    (hk : 2 * k ≤ m) (hjk : j ≤ k)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk))) :
    twoRowPermutationModuleEquiv R m k hk (twoRowPrefixPolytabloid R hk t j) =
      (Representation.ofMulAction R (Equiv.Perm (Fin m))
        {S : Finset (Fin m) // S.card = k}).asAlgebraHom
        (swapAntisymProd R (fun r : Fin j ↦ twoRowRowZeroEntry hk t r.1 (by omega))
          (fun r : Fin j ↦ twoRowRowOneEntry hk t r.1 (by omega)))
        (MonoidAlgebra.single (twoRowSecondRow hk t) (1 : R)) := by
  rw [twoRowPrefixPolytabloid_eq_asAlgebraHom R hk hjk t]
  change (twoRowPermutationModuleEquiv R m k hk).toIntertwiningMap _ = _
  rw [asAlgebraHom_intertwining, twoRowPrefixPolytabloid_zero]
  change (Representation.ofMulAction R (Equiv.Perm (Fin m))
      {S : Finset (Fin m) // S.card = k}).asAlgebraHom _
      ((twoRowPermutationModuleEquiv R m k hk).toLinearEquiv
        ((twoRowPermutationModuleEquiv R m k hk).toLinearEquiv.symm _)) = _
  rw [LinearEquiv.apply_symm_apply]

/-- Transported expansion of a `1`-polytabloid `e_t^1` in `M^{(m - k, k)}` as the difference of
the tabloid of `t` and the tabloid obtained by swapping its `(0, 0)` and `(1, 0)` entries. -/
theorem twoRowEquiv_twoRowPrefixPolytabloid_one (R : Type*) [CommRing R] {m k : ℕ}
    (hk : 2 * k ≤ m) (hk1 : 1 ≤ k)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk))) :
    twoRowPermutationModuleEquiv R m k hk (twoRowPrefixPolytabloid R hk t 1) =
      MonoidAlgebra.single (twoRowSecondRow hk t) (1 : R) -
        MonoidAlgebra.single
          (mapKSubset (Equiv.swap (twoRowRowZeroEntry hk t 0 (by omega))
            (twoRowRowOneEntry hk t 0 (by omega))) (twoRowSecondRow hk t)) (1 : R) := by
  rw [twoRowEquiv_twoRowPrefixPolytabloid R hk hk1 t]
  simp only [swapAntisymProd, List.finRange_succ, List.finRange_zero, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_sub, map_one, LinearMap.sub_apply,
    one_apply_eq_self, Representation.asAlgebraHom_single_one, Representation.ofMulAction_single,
    ← mapKSubset_def]
  rfl

private theorem swapAntisymProd_split (R : Type*) [CommRing R] {m j : ℕ} (a b : Fin j → Fin m)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_disj : ∀ r s, a r ≠ b s) (r : Fin j) :
    ∃ L : MonoidAlgebra R (Equiv.Perm (Fin m)),
      swapAntisymProd R a b =
        L * (1 - MonoidAlgebra.single (Equiv.swap (a r) (b r)) (1 : R)) := by
  let g : Fin j → MonoidAlgebra R (Equiv.Perm (Fin m)) :=
    fun s ↦ 1 - MonoidAlgebra.single (Equiv.swap (a s) (b s)) (1 : R)
  have hcomm : ∀ s : Fin j, Commute (g s) (g r) := by
    intro s
    rcases eq_or_ne s r with rfl | hsr
    · exact Commute.refl _
    · have hdisj : Equiv.Perm.Disjoint (Equiv.swap (a s) (b s)) (Equiv.swap (a r) (b r)) := by
        intro x
        by_cases h1 : x = a r ∨ x = b r
        · left
          rcases h1 with rfl | rfl
          · exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hsr (ha_inj h.symm)) (hab_disj r s)
          · exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hab_disj s r h.symm)
              (fun h ↦ hsr (hb_inj h.symm))
        · right
          push Not at h1
          exact Equiv.swap_apply_of_ne_of_ne h1.1 h1.2
      refine Commute.sub_left (Commute.one_left _) (Commute.sub_right (Commute.one_right _) ?_)
      change MonoidAlgebra.single _ (1 : R) * MonoidAlgebra.single _ (1 : R) =
        MonoidAlgebra.single _ (1 : R) * MonoidAlgebra.single _ (1 : R)
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, hdisj.commute.eq]
  refine ⟨(((List.finRange j).take r.1).map g).prod *
      (((List.finRange j).drop (r.1 + 1)).map g).prod, ?_⟩
  have hdrop : (List.finRange j).drop r.1 = r :: (List.finRange j).drop (r.1 + 1) := by
    simpa using (List.getElem_cons_drop (as := List.finRange j) (i := r.1)
      (by rw [List.length_finRange]; exact r.2)).symm
  have htake : List.finRange j = (List.finRange j).take r.1 ++ (List.finRange j).drop r.1 :=
    (List.take_append_drop r.1 (List.finRange j)).symm
  change ((List.finRange j).map g).prod = _
  calc ((List.finRange j).map g).prod
      = (((List.finRange j).take r.1).map g).prod *
          (((List.finRange j).drop r.1).map g).prod := by
            conv_lhs => rw [htake, List.map_append, List.prod_append]
    _ = (((List.finRange j).take r.1).map g).prod *
          (g r * (((List.finRange j).drop (r.1 + 1)).map g).prod) := by
            rw [hdrop, List.map_cons, List.prod_cons]
    _ = (((List.finRange j).take r.1).map g).prod *
          ((((List.finRange j).drop (r.1 + 1)).map g).prod * g r) := by
            congr 1
            exact (Commute.list_prod_right _ _ fun y hy ↦ by
              obtain ⟨s, _, rfl⟩ := List.mem_map.mp hy
              exact (hcomm s).symm).eq
    _ = ((((List.finRange j).take r.1).map g).prod *
          (((List.finRange j).drop (r.1 + 1)).map g).prod) * g r := (mul_assoc _ _ _).symm

private theorem swapAntisymProd_mul_single_swap (R : Type*) [CommRing R] {m j : ℕ}
    (a b : Fin j → Fin m) (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_disj : ∀ r s, a r ≠ b s) (r : Fin j) :
    swapAntisymProd R a b * MonoidAlgebra.single (Equiv.swap (a r) (b r)) (1 : R) =
      -swapAntisymProd R a b := by
  obtain ⟨L, hL⟩ := swapAntisymProd_split R a b ha_inj hb_inj hab_disj r
  rw [hL, mul_assoc]
  have hg : (1 - MonoidAlgebra.single (Equiv.swap (a r) (b r)) (1 : R)) *
      MonoidAlgebra.single (Equiv.swap (a r) (b r)) (1 : R) =
      -(1 - MonoidAlgebra.single (Equiv.swap (a r) (b r)) (1 : R)) := by
    rw [sub_mul, one_mul, MonoidAlgebra.single_mul_single, Equiv.swap_mul_self, mul_one,
      ← MonoidAlgebra.one_def, neg_sub]
  rw [hg, mul_neg]

private theorem swapAntisymProd_apply_single_eq_zero_of_fix (R : Type*) [CommRing R] {m k j : ℕ}
    (a b : Fin j → Fin m) (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_disj : ∀ r s, a r ≠ b s) (S : {S : Finset (Fin m) // S.card = k})
    (r : Fin j) (hfix : Equiv.swap (a r) (b r) • S = S) :
    (Representation.ofMulAction R (Equiv.Perm (Fin m))
      {S : Finset (Fin m) // S.card = k}).asAlgebraHom
      (swapAntisymProd R a b) (MonoidAlgebra.single S (1 : R)) = 0 := by
  obtain ⟨L, hL⟩ := swapAntisymProd_split R a b ha_inj hb_inj hab_disj r
  rw [hL, map_mul, mul_apply_eq_comp]
  have hkill : (Representation.ofMulAction R (Equiv.Perm (Fin m))
      {S : Finset (Fin m) // S.card = k}).asAlgebraHom
      (1 - MonoidAlgebra.single (Equiv.swap (a r) (b r)) (1 : R))
      (MonoidAlgebra.single S (1 : R)) = 0 := by
    rw [map_sub, map_one, LinearMap.sub_apply, one_apply_eq_self,
      Representation.asAlgebraHom_single_one, Representation.ofMulAction_single, hfix, sub_self]
  rw [hkill, map_zero]

private theorem swap_smul_subset_eq_self_of_both_or_neither {m k : ℕ}
    (S : {S : Finset (Fin m) // S.card = k}) {x y : Fin m}
    (h : (x ∈ S.1 ∧ y ∈ S.1) ∨ (x ∉ S.1 ∧ y ∉ S.1)) :
    Equiv.swap x y • S = S := by
  have hmem : ∀ w ∈ S.1, Equiv.swap x y w ∈ S.1 := by
    intro w hw
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · by_cases hwx : w = x
      · rwa [hwx, Equiv.swap_apply_left]
      · by_cases hwy : w = y
        · rwa [hwy, Equiv.swap_apply_right]
        · rwa [Equiv.swap_apply_of_ne_of_ne hwx hwy]
    · rwa [Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hw hx) (ne_of_mem_of_not_mem hw hy)]
  apply Subtype.ext
  ext z
  simp only [← mapKSubset_def, mapKSubset_val, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨w, hw, hzw⟩ ↦ hzw ▸ hmem w hw,
    fun hz ↦ ⟨Equiv.swap x y z, hmem z hz, Equiv.swap_apply_self x y z⟩⟩

private def swapList {m j : ℕ} (a b : Fin j → Fin m) (L : List (Fin j)) : Equiv.Perm (Fin m) :=
  (L.map fun r ↦ Equiv.swap (a r) (b r)).prod

private theorem swapAntisymProd_mul_single_swapList (R : Type*) [CommRing R] {m j : ℕ}
    (a b : Fin j → Fin m) (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_disj : ∀ r s, a r ≠ b s) (L : List (Fin j)) :
    swapAntisymProd R a b * MonoidAlgebra.single (swapList a b L) (1 : R) =
      (-1 : R) ^ L.length • swapAntisymProd R a b := by
  induction L with
  | nil => simp [swapList, ← MonoidAlgebra.one_def]
  | cons r L' ih =>
    have hprod : MonoidAlgebra.single (swapList a b (r :: L')) (1 : R) =
        MonoidAlgebra.single (Equiv.swap (a r) (b r)) (1 : R) *
          MonoidAlgebra.single (swapList a b L') (1 : R) := by
      rw [MonoidAlgebra.single_mul_single, mul_one]
      rfl
    rw [hprod, ← mul_assoc, swapAntisymProd_mul_single_swap R a b ha_inj hb_inj hab_disj r,
      neg_mul, ih, List.length_cons, pow_succ, mul_neg_one, neg_smul]

private theorem swapList_apply_rowOne {m j : ℕ} (a b : Fin j → Fin m)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_disj : ∀ r s, a r ≠ b s) {L : List (Fin j)} (hnd : L.Nodup) (c : Fin j) :
    swapList a b L (b c) = if c ∈ L then a c else b c := by
  induction L with
  | nil => simp [swapList]
  | cons r L' ih =>
    rw [List.nodup_cons] at hnd
    have hprod : swapList a b (r :: L') (b c) =
        Equiv.swap (a r) (b r) (swapList a b L' (b c)) := by simp [swapList]
    rw [hprod, ih hnd.2]
    by_cases hcr : c = r
    · subst hcr
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnd.1), Equiv.swap_apply_right,
        ite_eq_left_iff.mpr (fun h ↦ absurd List.mem_cons_self h)]
    · by_cases hcL : c ∈ L'
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcL h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (List.mem_cons_of_mem r hcL) h)]
        exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hcr (ha_inj h)) (hab_disj c r)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcL),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp [hcr, hcL]))]
        exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hab_disj r c h.symm) (fun h ↦ hcr (hb_inj h))

/-- Extend an injection `u : Fin j → A` into a `k`-element subset `A ⊆ Fin m` to a bijection
`Fin k ≃ {x // x ∈ A}`. -/
private noncomputable def extendFinEquiv {m j k : ℕ} (A : Finset (Fin m)) (hjk : j ≤ k)
    (hA : A.card = k) (u : Fin j → Fin m) (hu_mem : ∀ c, u c ∈ A) (hu_inj : Function.Injective u) :
    Fin k ≃ {x : Fin m // x ∈ A} := by
  classical
  let I : Finset (Fin m) := Finset.univ.image u
  have hI_sub : I ⊆ A := fun x hx ↦ by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx; exact hu_mem c
  have hcard : (A \ I).card = k - j := by
    rw [Finset.card_sdiff_of_subset hI_sub, hA, Finset.card_image_of_injective _ hu_inj,
      Finset.card_univ, Fintype.card_fin]
  let eRest : {x : Fin m // x ∈ A \ I} ≃ Fin (k - j) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])
  let g : Fin k → {x : Fin m // x ∈ A} := fun c ↦
    if h : c.1 < j then ⟨u ⟨c.1, h⟩, hu_mem _⟩
    else ⟨(eRest.symm ⟨c.1 - j, by omega⟩).1, (Finset.mem_sdiff.mp (eRest.symm _).2).1⟩
  have hg_inj : Function.Injective g := by
    intro c₁ c₂ heq
    have hval := congrArg Subtype.val heq
    dsimp only [g] at hval
    split_ifs at hval with h1 h2 h2 <;> dsimp only at hval
    · exact Fin.ext (congrArg (Fin.val : Fin j → ℕ) (hu_inj hval))
    · exfalso
      exact (Finset.mem_sdiff.mp (eRest.symm ⟨c₂.1 - j, by omega⟩).2).2
        (Finset.mem_image.mpr ⟨(⟨c₁.1, h1⟩ : Fin j), Finset.mem_univ _, hval⟩)
    · exfalso
      exact (Finset.mem_sdiff.mp (eRest.symm ⟨c₁.1 - j, by omega⟩).2).2
        (Finset.mem_image.mpr ⟨(⟨c₂.1, h2⟩ : Fin j), Finset.mem_univ _, hval.symm⟩)
    · have hv := congrArg Fin.val (eRest.symm.injective (Subtype.ext hval))
      dsimp only at hv
      exact Fin.ext (by omega)
  exact Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg_inj, by rw [Fintype.card_fin, Fintype.card_coe, hA]⟩)

private theorem extendFinEquiv_lt {m j k : ℕ} (A : Finset (Fin m)) (hjk : j ≤ k)
    (hA : A.card = k) (u : Fin j → Fin m) (hu_mem : ∀ c, u c ∈ A) (hu_inj : Function.Injective u)
    (c : Fin j) :
    (extendFinEquiv A hjk hA u hu_mem hu_inj ⟨c.1, by omega⟩).1 = u c := by
  simp [extendFinEquiv, c.2]

/-- Construct an `(m - k, k)`-tableau whose second row is `S` and whose first `j` columns are
`(u₀ c, u₁ c)` where `{u₀ c, u₁ c} = {a c, b c}` with `u₁ c ∈ S` and `u₀ c ∉ S`. -/
noncomputable def buildTwoRowTableau {m k j : ℕ} (hk : 2 * k ≤ m) (hjk : j ≤ k)
    (a b : Fin j → Fin m) (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_disj : ∀ r s, a r ≠ b s) (S : {S : Finset (Fin m) // S.card = k})
    (hpicks : ∀ r : Fin j, a r ∈ S.1 ↔ b r ∉ S.1) :
    YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk)) := by
  classical
  let μ := YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk)
  let ek := finCongr (YoungDiagram.card_ofPartition (Nat.Partition.twoRow m k hk))
  let u₁ : Fin j → Fin m := fun c ↦ if b c ∈ S.1 then b c else a c
  let u₀ : Fin j → Fin m := fun c ↦ if b c ∈ S.1 then a c else b c
  have hu₁_mem : ∀ c, u₁ c ∈ S.1 := fun c ↦ by
    dsimp only [u₁]
    split_ifs with h
    · exact h
    · exact (hpicks c).mpr h
  have hu₀_mem : ∀ c, u₀ c ∈ S.1ᶜ := fun c ↦ by
    rw [Finset.mem_compl]; dsimp only [u₀]; split_ifs with h
    · exact fun ha ↦ (hpicks c).mp ha h
    · exact h
  have hu₁_inj : Function.Injective u₁ := fun c₁ c₂ h ↦ by
    dsimp only [u₁] at h; split_ifs at h
    · exact hb_inj h
    · exact absurd h.symm (hab_disj c₂ c₁)
    · exact absurd h (hab_disj c₁ c₂)
    · exact ha_inj h
  have hu₀_inj : Function.Injective u₀ := fun c₁ c₂ h ↦ by
    dsimp only [u₀] at h; split_ifs at h
    · exact ha_inj h
    · exact absurd h (hab_disj c₁ c₂)
    · exact absurd h.symm (hab_disj c₂ c₁)
    · exact hb_inj h
  let e₀ := extendFinEquiv S.1ᶜ (by omega : j ≤ m - k)
    (by rw [Finset.card_compl, Fintype.card_fin, S.2]) u₀ hu₀_mem hu₀_inj
  let e₁ := extendFinEquiv S.1 hjk S.2 u₁ hu₁_mem hu₁_inj
  have hrow_lt : ∀ cell : ↥μ.cells, cell.1.1 = 0 ∨ cell.1.1 = 1 := fun cell ↦ by
    have hmem := YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp cell.2)
    by_contra hne; push Not at hne
    have h0 := YoungDiagram.rowLen_ofPartition_twoRow_of_two_le hk (by omega : 2 ≤ cell.1.1)
    change cell.1.2 < _ at hmem; rw [h0] at hmem; omega
  let f : ↥μ.cells → Fin μ.card := fun cell ↦
    ek.symm <|
      if hr : cell.1.1 = 0 then
        (e₀ ⟨cell.1.2, by
          have hmem := YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp cell.2)
          rw [hr, YoungDiagram.rowLen_ofPartition_twoRow_zero] at hmem; exact hmem⟩).1
      else
        (e₁ ⟨cell.1.2, by
          have hmem := YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp cell.2)
          have hr1 : cell.1.1 = 1 := (hrow_lt cell).resolve_left hr
          rw [hr1, YoungDiagram.rowLen_ofPartition_twoRow_one] at hmem; exact hmem⟩).1
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ heq
    have hval := ek.symm.injective heq
    split_ifs at hval with h1 h2 h2
    · exact Subtype.ext (Prod.ext (by omega)
        (congrArg Fin.val (e₀.injective (Subtype.ext hval))))
    · exfalso
      exact Finset.mem_compl.mp (e₀ _).2 (hval ▸ (e₁ _).2)
    · exfalso
      exact Finset.mem_compl.mp (e₀ _).2 (hval.symm ▸ (e₁ _).2)
    · exact Subtype.ext (Prod.ext (by
        rw [(hrow_lt c₁).resolve_left h1, (hrow_lt c₂).resolve_left h2])
        (congrArg Fin.val (e₁.injective (Subtype.ext hval))))
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by rw [Fintype.card_coe, Fintype.card_fin]⟩)

/-- Row-0 entry in column `c < j` of `buildTwoRowTableau`. -/
theorem buildTwoRowTableau_rowZero {m k j : ℕ} (hk : 2 * k ≤ m) (hjk : j ≤ k)
    (a b : Fin j → Fin m) (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_disj : ∀ r s, a r ≠ b s) (S : {S : Finset (Fin m) // S.card = k})
    (hpicks : ∀ r : Fin j, a r ∈ S.1 ↔ b r ∉ S.1) (c : Fin j) :
    twoRowRowZeroEntry hk (buildTwoRowTableau hk hjk a b ha_inj hb_inj hab_disj S hpicks) c.1
        (by omega) =
      if b c ∈ S.1 then a c else b c := by
  rw [twoRowRowZeroEntry_def]
  simp only [buildTwoRowTableau, Equiv.ofBijective_apply, Equiv.apply_symm_apply, ↓reduceDIte]
  exact extendFinEquiv_lt S.1ᶜ (by omega) _ _ _ _ c

/-- Row-1 entry in column `c < j` of `buildTwoRowTableau`. -/
theorem buildTwoRowTableau_rowOne {m k j : ℕ} (hk : 2 * k ≤ m) (hjk : j ≤ k)
    (a b : Fin j → Fin m) (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_disj : ∀ r s, a r ≠ b s) (S : {S : Finset (Fin m) // S.card = k})
    (hpicks : ∀ r : Fin j, a r ∈ S.1 ↔ b r ∉ S.1) (c : Fin j) :
    twoRowRowOneEntry hk (buildTwoRowTableau hk hjk a b ha_inj hb_inj hab_disj S hpicks) c.1
        (by omega) =
      if b c ∈ S.1 then b c else a c := by
  rw [twoRowRowOneEntry_def]
  simp only [buildTwoRowTableau, Equiv.ofBijective_apply, Equiv.apply_symm_apply, one_ne_zero,
    ↓reduceDIte]
  exact extendFinEquiv_lt S.1 hjk _ _ _ _ c

/-- The second row of `buildTwoRowTableau` equals `S`. -/
theorem buildTwoRowTableau_secondRow {m k j : ℕ} (hk : 2 * k ≤ m) (hjk : j ≤ k)
    (a b : Fin j → Fin m) (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_disj : ∀ r s, a r ≠ b s) (S : {S : Finset (Fin m) // S.card = k})
    (hpicks : ∀ r : Fin j, a r ∈ S.1 ↔ b r ∉ S.1) :
    twoRowSecondRow hk (buildTwoRowTableau hk hjk a b ha_inj hb_inj hab_disj S hpicks) = S := by
  let r := buildTwoRowTableau hk hjk a b ha_inj hb_inj hab_disj S hpicks
  let ek := finCongr (YoungDiagram.card_ofPartition (Nat.Partition.twoRow m k hk))
  apply Subtype.ext
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [(twoRowSecondRow hk r).2, S.2])
  intro x hx
  rw [mem_twoRowSecondRow_iff] at hx
  have hcol : YoungTableau.colIndex r (ek.symm x) < k := by
    have hlt := YoungTableau.colIndex_lt_rowLen r (ek.symm x)
    rwa [hx, YoungDiagram.rowLen_ofPartition_twoRow_one] at hlt
  have hcell : r.symm (ek.symm x) =
      ⟨(1, YoungTableau.colIndex r (ek.symm x)), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_iff_lt_rowLen.mpr
          (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; exact hcol))⟩ :=
    Subtype.ext (Prod.ext ((YoungTableau.rowIndex_def _ _).symm.trans hx)
      (YoungTableau.colIndex_def _ _).symm)
  have hx_eq : x = twoRowRowOneEntry hk r (YoungTableau.colIndex r (ek.symm x)) hcol := by
    rw [twoRowRowOneEntry_def, ← hcell, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [hx_eq, twoRowRowOneEntry_def]
  simp only [r, buildTwoRowTableau, Equiv.ofBijective_apply, Equiv.apply_symm_apply, one_ne_zero,
    ↓reduceDIte]
  exact Subtype.prop _

private theorem swapAntisymProd_buildTwoRowTableau (R : Type*) [CommRing R] {m k j : ℕ}
    (hk : 2 * k ≤ m) (hjk : j ≤ k)
    (a b : Fin j → Fin m) (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_disj : ∀ r s, a r ≠ b s) (S : {S : Finset (Fin m) // S.card = k})
    (hpicks : ∀ r : Fin j, a r ∈ S.1 ↔ b r ∉ S.1) :
    let r := buildTwoRowTableau hk hjk a b ha_inj hb_inj hab_disj S hpicks
    swapAntisymProd R (fun c : Fin j ↦ twoRowRowZeroEntry hk r c.1 (by omega))
        (fun c : Fin j ↦ twoRowRowOneEntry hk r c.1 (by omega)) =
      swapAntisymProd R a b := by
  intro r
  dsimp only [swapAntisymProd]
  congr 1
  refine List.map_congr_left fun c _ ↦ ?_
  rw [buildTwoRowTableau_rowZero hk hjk a b ha_inj hb_inj hab_disj S hpicks c,
    buildTwoRowTableau_rowOne hk hjk a b ha_inj hb_inj hab_disj S hpicks c]
  split_ifs
  · rfl
  · rw [Equiv.swap_comm]

private theorem twoRowPolytabloid_twoRowTruncate_buildTwoRowTableau (R : Type*) [CommRing R]
    {m k n j : ℕ} (hjk : j ≤ k) (hkn : k ≤ n) (hn : 2 * n ≤ m)
    (hk : 2 * k ≤ m) (hj : 2 * j ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m n hn)))
    (S : {S : Finset (Fin m) // S.card = k})
    (hpicks : ∀ r : Fin j,
      twoRowRowZeroEntry hn t r.1 (by omega) ∈ S.1 ↔
        twoRowRowOneEntry hn t r.1 (by omega) ∉ S.1) :
    let a : Fin j → Fin m := fun r ↦ twoRowRowZeroEntry hn t r.1 (by omega)
    let b : Fin j → Fin m := fun r ↦ twoRowRowOneEntry hn t r.1 (by omega)
    let rS := buildTwoRowTableau hk hjk a b
      (twoRowRowZeroEntry_injective hn t (by omega))
      (twoRowRowOneEntry_injective hn t (by omega))
      (fun r s ↦ twoRowRowZeroEntry_ne_rowOneEntry hn t _ _) S hpicks
    let ℓ := (Finset.univ.filter fun c : Fin j ↦ b c ∈ S.1).card
    twoRowPolytabloid R hj (YoungTableau.twoRowTruncate hjk rS) =
      (-1 : R) ^ (j - ℓ) • twoRowPolytabloid R hj (YoungTableau.twoRowTruncate (by omega : j ≤ n) t)
    := by
  classical
  intro a b rS ℓ
  have ha_inj := twoRowRowZeroEntry_injective hn t (by omega : j ≤ n)
  have hb_inj := twoRowRowOneEntry_injective hn t (by omega : j ≤ n)
  have hab_disj : ∀ r s, a r ≠ b s := fun r s ↦ twoRowRowZeroEntry_ne_rowOneEntry hn t _ _
  apply (twoRowPermutationModuleEquiv R m j hj).injective
  rw [map_smul, ← twoRowPrefixPolytabloid_self R hj, ← twoRowPrefixPolytabloid_self R hj]
  change twoRowPermutationModuleEquiv R m j hj _ =
    (-1 : R) ^ (j - ℓ) • twoRowPermutationModuleEquiv R m j hj _
  rw [twoRowEquiv_twoRowPrefixPolytabloid R hj le_rfl,
    twoRowEquiv_twoRowPrefixPolytabloid R hj le_rfl]
  have htr_zero : ∀ {p : ℕ} (hp : 2 * p ≤ m) (hjp : j ≤ p)
      (u : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m p hp))) (c : Fin j),
      twoRowRowZeroEntry hj (YoungTableau.twoRowTruncate hjp u) c.1 (by omega) =
        twoRowRowZeroEntry hp u c.1 (by omega) := fun _ hjp u c ↦
    Fin.ext (by
      simpa [twoRowRowZeroEntry_def] using YoungTableau.twoRowTruncate_apply_row_zero_lt hjp u c.2)
  have htr_one : ∀ {p : ℕ} (hp : 2 * p ≤ m) (hjp : j ≤ p)
      (u : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m p hp))) (c : Fin j),
      twoRowRowOneEntry hj (YoungTableau.twoRowTruncate hjp u) c.1 (by omega) =
        twoRowRowOneEntry hp u c.1 (by omega) := fun _ hjp u c ↦
    Fin.ext (by
      simpa [twoRowRowOneEntry_def] using YoungTableau.twoRowTruncate_apply_row_one hjp u c.2)
  have hB_t : swapAntisymProd R
      (fun c : Fin j ↦ twoRowRowZeroEntry hj (YoungTableau.twoRowTruncate (by omega : j ≤ n) t)
        c.1 (by omega))
      (fun c : Fin j ↦ twoRowRowOneEntry hj (YoungTableau.twoRowTruncate (by omega : j ≤ n) t)
        c.1 (by omega)) = swapAntisymProd R a b := by
    simp_rw [htr_zero, htr_one]; rfl
  have hB_r : swapAntisymProd R
      (fun c : Fin j ↦ twoRowRowZeroEntry hj (YoungTableau.twoRowTruncate hjk rS) c.1 (by omega))
      (fun c : Fin j ↦ twoRowRowOneEntry hj (YoungTableau.twoRowTruncate hjk rS) c.1 (by omega)) =
      swapAntisymProd R a b := by
    simp_rw [htr_zero, htr_one]
    exact swapAntisymProd_buildTwoRowTableau R hk hjk a b ha_inj hb_inj hab_disj S hpicks
  rw [hB_t, hB_r]
  let A : Finset (Fin j) := Finset.univ.filter fun c : Fin j ↦ b c ∉ S.1
  let L : List (Fin j) := A.toList
  have hlen : L.length = j - ℓ := by
    rw [Finset.length_toList]
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin j))) (p := fun c : Fin j ↦ b c ∈ S.1)
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    change (Finset.univ.filter fun c : Fin j ↦ b c ∉ S.1).card = j - ℓ
    omega
  have hrow1_eq : ∀ u : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m j hj)),
      (twoRowSecondRow hj u).1 =
        Finset.univ.image (fun c : Fin j ↦ twoRowRowOneEntry hj u c.1 c.2) :=
    fun u ↦ (Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
        exact twoRowRowOneEntry_mem_secondRow hj u c.1 c.2)
      (by
        rw [(twoRowSecondRow hj u).2,
          Finset.card_image_of_injective _ (twoRowRowOneEntry_injective hj u le_rfl),
          Finset.card_univ, Fintype.card_fin])).symm
  have hrS_one : ∀ c : Fin j,
      twoRowRowOneEntry hk rS c.1 (by omega) = if b c ∈ S.1 then b c else a c :=
    fun c ↦ buildTwoRowTableau_rowOne hk hjk a b ha_inj hb_inj hab_disj S hpicks c
  have hS_trunc : twoRowSecondRow hj (YoungTableau.twoRowTruncate hjk rS) =
      swapList a b L • twoRowSecondRow hj (YoungTableau.twoRowTruncate (by omega : j ≤ n) t) := by
    apply Subtype.ext
    rw [← mapKSubset_def, mapKSubset_val, hrow1_eq, hrow1_eq]
    simp_rw [htr_one, hrS_one]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨b c, ⟨c, rfl⟩, ?_⟩
      rw [swapList_apply_rowOne a b ha_inj hb_inj hab_disj (Finset.nodup_toList A) c]
      simp only [Finset.mem_toList, A, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> simp_all
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      refine ⟨c, ?_⟩
      rw [swapList_apply_rowOne a b ha_inj hb_inj hab_disj (Finset.nodup_toList A) c]
      simp only [Finset.mem_toList, A, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> simp_all
  rw [hS_trunc, ← Representation.ofMulAction_single, ← Representation.asAlgebraHom_single_one,
    ← mul_apply_eq_comp, ← map_mul,
    swapAntisymProd_mul_single_swapList R a b ha_inj hb_inj hab_disj L, hlen, map_smul,
    LinearMap.smul_apply]

end PrivateHelpers

/-! ### Lemma 5.1 -/

section LemmaMaps3

private theorem card_surviving_subsets_fiber {m k n i j ℓ : ℕ}
    (T : {T : Finset (Fin m) // T.card = n}) (a b : Fin j → Fin m)
    (ha_not : ∀ r, a r ∉ T.1) (hb_mem : ∀ r, b r ∈ T.1)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hℓj : ℓ ≤ j) :
    ((Finset.univ.filter fun S : {S : Finset (Fin m) // S.card = k} ↦
      (S.1 ∩ T.1).card = i ∧ (∀ r : Fin j, a r ∈ S.1 ↔ b r ∉ S.1) ∧
      (Finset.univ.filter fun c : Fin j ↦ b c ∈ S.1).card = ℓ)).card =
      if ℓ ≤ i ∧ i + j ≤ k + ℓ then
        Nat.choose j ℓ * Nat.choose (n - j) (i - ℓ) *
          Nat.choose (m - n - j) (k + ℓ - (i + j))
      else 0 := by
  classical
  let C₁ : Finset (Fin m) := Finset.univ.image b
  let C₀ : Finset (Fin m) := Finset.univ.image a
  let R₁ : Finset (Fin m) := T.1 \ C₁
  let R₀ : Finset (Fin m) := T.1ᶜ \ C₀
  have hC₁_sub : C₁ ⊆ T.1 := fun x hx ↦ by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx; exact hb_mem c
  have hC₀_sub : C₀ ⊆ T.1ᶜ := fun x hx ↦ by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_compl.mpr (ha_not c)
  have hR₁_card : R₁.card = n - j := by
    rw [Finset.card_sdiff_of_subset hC₁_sub, T.2, Finset.card_image_of_injective _ hb_inj,
      Finset.card_univ, Fintype.card_fin]
  have hR₀_card : R₀.card = m - n - j := by
    rw [Finset.card_sdiff_of_subset hC₀_sub, Finset.card_compl, Fintype.card_fin, T.2,
      Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin]
  have hd_TTc : Disjoint T.1 T.1ᶜ := disjoint_compl_right
  have hd_C₁R₁ : Disjoint C₁ R₁ := Finset.disjoint_sdiff
  have hd_C₀R₀ : Disjoint C₀ R₀ := Finset.disjoint_sdiff
  have hmk : ∀ (A : Finset (Fin j)) (U₁ U₀ : Finset (Fin m)), U₁ ⊆ R₁ → U₀ ⊆ R₀ →
      let S := (A.image b ∪ Aᶜ.image a) ∪ (U₁ ∪ U₀)
      (S ∩ C₁ = A.image b) ∧ (S ∩ C₀ = Aᶜ.image a) ∧ (S ∩ R₁ = U₁) ∧ (S ∩ R₀ = U₀) ∧
      (S ∩ T.1 = A.image b ∪ U₁) ∧ (S.card = j + U₁.card + U₀.card) := by
    intro A U₁ U₀ hU₁ hU₀ S
    have hAb : A.image b ⊆ C₁ := Finset.image_subset_image (Finset.subset_univ A)
    have hAa : Aᶜ.image a ⊆ C₀ := Finset.image_subset_image (Finset.subset_univ Aᶜ)
    have hT₁ : A.image b ∪ U₁ ⊆ T.1 := Finset.union_subset (hAb.trans hC₁_sub)
      (hU₁.trans Finset.sdiff_subset)
    have hT₀ : Aᶜ.image a ∪ U₀ ⊆ T.1ᶜ := Finset.union_subset (hAa.trans hC₀_sub)
      (hU₀.trans Finset.sdiff_subset)
    have hd_ab : Disjoint (A.image b) (Aᶜ.image a) :=
      hd_TTc.mono (hAb.trans hC₁_sub) (hAa.trans hC₀_sub)
    have hd_bU₁ : Disjoint (A.image b) U₁ := hd_C₁R₁.mono hAb hU₁
    have hd_aU₀ : Disjoint (Aᶜ.image a) U₀ := hd_C₀R₀.mono hAa hU₀
    have hd_U₁U₀ : Disjoint U₁ U₀ :=
      hd_TTc.mono (hU₁.trans Finset.sdiff_subset) (hU₀.trans Finset.sdiff_subset)
    have hd_CU : Disjoint (A.image b ∪ Aᶜ.image a) (U₁ ∪ U₀) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨hd_bU₁, hd_TTc.mono (hAb.trans hC₁_sub) (hU₀.trans Finset.sdiff_subset)⟩,
        ⟨hd_TTc.symm.mono (hAa.trans hC₀_sub) (hU₁.trans Finset.sdiff_subset), hd_aU₀⟩⟩
    have hST : S ∩ T.1 = A.image b ∪ U₁ := by
      have hS' : S = (A.image b ∪ U₁) ∪ (Aᶜ.image a ∪ U₀) := by
        simp only [S]; ac_rfl
      rw [hS', Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hT₁,
        Finset.disjoint_iff_inter_eq_empty.mp (hd_TTc.symm.mono_left hT₀), Finset.union_empty]
    refine ⟨?_, ?_, ?_, ?_, hST, ?_⟩
    · rw [show S ∩ C₁ = (S ∩ T.1) ∩ C₁ from by
            rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hC₁_sub],
        hST, Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hAb,
        Finset.disjoint_iff_inter_eq_empty.mp (hd_C₁R₁.symm.mono_left hU₁), Finset.union_empty]
    · have hSTc : S ∩ T.1ᶜ = Aᶜ.image a ∪ U₀ := by
        have hS' : S = (A.image b ∪ U₁) ∪ (Aᶜ.image a ∪ U₀) := by simp only [S]; ac_rfl
        rw [hS', Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hT₀,
          Finset.disjoint_iff_inter_eq_empty.mp (hd_TTc.mono_left hT₁), Finset.empty_union]
      rw [show S ∩ C₀ = (S ∩ T.1ᶜ) ∩ C₀ from by
            rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hC₀_sub],
        hSTc, Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hAa,
        Finset.disjoint_iff_inter_eq_empty.mp (hd_C₀R₀.symm.mono_left hU₀), Finset.union_empty]
    · rw [show S ∩ R₁ = (S ∩ T.1) ∩ R₁ from by
            rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.sdiff_subset],
        hST, Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hU₁,
        Finset.disjoint_iff_inter_eq_empty.mp (hd_C₁R₁.mono_left hAb), Finset.empty_union]
    · have hSTc : S ∩ T.1ᶜ = Aᶜ.image a ∪ U₀ := by
        have hS' : S = (A.image b ∪ U₁) ∪ (Aᶜ.image a ∪ U₀) := by simp only [S]; ac_rfl
        rw [hS', Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hT₀,
          Finset.disjoint_iff_inter_eq_empty.mp (hd_TTc.mono_left hT₁), Finset.empty_union]
      rw [show S ∩ R₀ = (S ∩ T.1ᶜ) ∩ R₀ from by
            rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.sdiff_subset],
        hSTc, Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hU₀,
        Finset.disjoint_iff_inter_eq_empty.mp (hd_C₀R₀.mono_left hAa), Finset.empty_union]
    · dsimp only [S]
      rw [Finset.card_union_of_disjoint hd_CU, Finset.card_union_of_disjoint hd_ab,
        Finset.card_union_of_disjoint hd_U₁U₀, Finset.card_image_of_injective _ hb_inj,
        Finset.card_image_of_injective _ ha_inj, Finset.card_compl, Fintype.card_fin]
      have hle : A.card ≤ j := (Finset.card_le_univ A).trans_eq (Fintype.card_fin j)
      omega
  split_ifs with hcond
  · rcases hcond with ⟨hℓi, hij⟩
    have hprod_card :
        ((Finset.powersetCard ℓ (Finset.univ : Finset (Fin j))) ×ˢ
          ((Finset.powersetCard (i - ℓ) R₁) ×ˢ
            (Finset.powersetCard (k + ℓ - (i + j)) R₀))).card =
        Nat.choose j ℓ * Nat.choose (n - j) (i - ℓ) *
          Nat.choose (m - n - j) (k + ℓ - (i + j)) := by
      rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard,
        Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        hR₁_card, hR₀_card, mul_assoc]
    rw [← hprod_card]
    symm
    refine Finset.card_bij
      (fun (p : Finset (Fin j) × (Finset (Fin m) × Finset (Fin m))) hp ↦
        (⟨(p.1.image b ∪ p.1ᶜ.image a) ∪ (p.2.1 ∪ p.2.2), by
          simp only [Finset.mem_product, Finset.mem_powersetCard] at hp
          rw [(hmk p.1 p.2.1 p.2.2 hp.2.1.1 hp.2.2.1).2.2.2.2.2, hp.2.1.2, hp.2.2.2]
          omega⟩ : {S : Finset (Fin m) // S.card = k})) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_powersetCard] at hp
      obtain ⟨hC₁, hC₀, _, _, hT, _⟩ := hmk p.1 p.2.1 p.2.2 hp.2.1.1 hp.2.2.1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hd_bU₁ : Disjoint (p.1.image b) p.2.1 :=
        hd_C₁R₁.mono (Finset.image_subset_image (Finset.subset_univ _)) hp.2.1.1
      have hcard_int : (((p.1.image b ∪ p.1ᶜ.image a) ∪ (p.2.1 ∪ p.2.2)) ∩ T.1).card = i := by
        rw [hT, Finset.card_union_of_disjoint hd_bU₁, Finset.card_image_of_injective _ hb_inj,
          hp.1.2, hp.2.1.2]
        omega
      have hb_iff : ∀ r : Fin j,
          b r ∈ (p.1.image b ∪ p.1ᶜ.image a) ∪ (p.2.1 ∪ p.2.2) ↔ r ∈ p.1 := by
        intro r
        have hmemC₁ : b r ∈ C₁ := Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
        have hinter : b r ∈ (p.1.image b ∪ p.1ᶜ.image a) ∪ (p.2.1 ∪ p.2.2) ↔
            b r ∈ ((p.1.image b ∪ p.1ᶜ.image a) ∪ (p.2.1 ∪ p.2.2)) ∩ C₁ := by
          simp [Finset.mem_inter, hmemC₁]
        rw [hinter, hC₁, Finset.mem_image]
        exact ⟨fun ⟨c, hc, h⟩ ↦ hb_inj h ▸ hc, fun hr ↦ ⟨r, hr, rfl⟩⟩
      have ha_iff : ∀ r : Fin j,
          a r ∈ (p.1.image b ∪ p.1ᶜ.image a) ∪ (p.2.1 ∪ p.2.2) ↔ r ∉ p.1 := by
        intro r
        have hmemC₀ : a r ∈ C₀ := Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
        have hinter : a r ∈ (p.1.image b ∪ p.1ᶜ.image a) ∪ (p.2.1 ∪ p.2.2) ↔
            a r ∈ ((p.1.image b ∪ p.1ᶜ.image a) ∪ (p.2.1 ∪ p.2.2)) ∩ C₀ := by
          simp [Finset.mem_inter, hmemC₀]
        rw [hinter, hC₀, Finset.mem_image]
        exact ⟨fun ⟨c, hc, h⟩ ↦ ha_inj h ▸ Finset.mem_compl.mp hc,
          fun hr ↦ ⟨r, Finset.mem_compl.mpr hr, rfl⟩⟩
      refine ⟨hcard_int, fun r ↦ by rw [ha_iff r, hb_iff r], ?_⟩
      have hfilt : (Finset.univ.filter fun c : Fin j ↦
          b c ∈ (p.1.image b ∪ p.1ᶜ.image a) ∪ (p.2.1 ∪ p.2.2)) = p.1 := by
        ext c
        rw [Finset.mem_filter]
        exact ⟨fun h ↦ (hb_iff c).mp h.2, fun h ↦ ⟨Finset.mem_univ c, (hb_iff c).mpr h⟩⟩
      rw [hfilt, hp.1.2]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_product, Finset.mem_powersetCard] at hp₁ hp₂
      have hset := congrArg Subtype.val heq
      dsimp only at hset
      obtain ⟨hC₁1, _, hR₁1, hR₀1, _, _⟩ := hmk p₁.1 p₁.2.1 p₁.2.2 hp₁.2.1.1 hp₁.2.2.1
      obtain ⟨hC₁2, _, hR₁2, hR₀2, _, _⟩ := hmk p₂.1 p₂.2.1 p₂.2.2 hp₂.2.1.1 hp₂.2.2.1
      have hA : p₁.1 = p₂.1 := Finset.image_injective hb_inj (by rw [← hC₁1, hset, hC₁2])
      have hU₁ : p₁.2.1 = p₂.2.1 := by rw [← hR₁1, hset, hR₁2]
      have hU₀ : p₁.2.2 = p₂.2.2 := by rw [← hR₀1, hset, hR₀2]
      exact Prod.ext hA (Prod.ext hU₁ hU₀)
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rcases hS with ⟨hcard_int, hpicks, hℓ_eq⟩
      let A : Finset (Fin j) := Finset.univ.filter fun c : Fin j ↦ b c ∈ S.1
      let U₁ : Finset (Fin m) := S.1 ∩ R₁
      let U₀ : Finset (Fin m) := S.1 ∩ R₀
      have hS_eq : (A.image b ∪ Aᶜ.image a) ∪ (U₁ ∪ U₀) = S.1 := by
        ext x
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_compl, Finset.mem_inter,
          A, U₁, U₀, R₁, R₀, C₁, C₀, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ((⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) | (⟨hxS, _⟩ | ⟨hxS, _⟩))
          · exact hc
          · exact (hpicks c).mpr hc
          · exact hxS
          · exact hxS
        · intro hxS
          by_cases hxT : x ∈ T.1
          · by_cases hxC₁ : ∃ c : Fin j, b c = x
            · obtain ⟨c, rfl⟩ := hxC₁; exact Or.inl (Or.inl ⟨c, hxS, rfl⟩)
            · exact Or.inr (Or.inl ⟨hxS, hxT, hxC₁⟩)
          · by_cases hxC₀ : ∃ c : Fin j, a c = x
            · obtain ⟨c, rfl⟩ := hxC₀; exact Or.inl (Or.inr ⟨c, (hpicks c).mp hxS, rfl⟩)
            · exact Or.inr (Or.inr ⟨hxS, hxT, hxC₀⟩)
      obtain ⟨_, _, _, _, hST, hScard⟩ :=
        hmk A U₁ U₀ Finset.inter_subset_right Finset.inter_subset_right
      rw [hS_eq] at hST hScard
      have hd_bU₁ : Disjoint (A.image b) U₁ :=
        hd_C₁R₁.mono (Finset.image_subset_image (Finset.subset_univ _)) Finset.inter_subset_right
      have hU₁_card : U₁.card = i - ℓ := by
        have hsum : (A.image b).card + U₁.card = i := by
          rw [← Finset.card_union_of_disjoint hd_bU₁, ← hST, hcard_int]
        rw [Finset.card_image_of_injective _ hb_inj, hℓ_eq] at hsum; omega
      have hU₀_card : U₀.card = k + ℓ - (i + j) := by
        rw [S.2, hU₁_card] at hScard; omega
      refine ⟨(A, (U₁, U₀)), ?_, Subtype.ext hS_eq⟩
      simp only [Finset.mem_product, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ A, hℓ_eq⟩, ⟨Finset.inter_subset_right, hU₁_card⟩,
        ⟨Finset.inter_subset_right, hU₀_card⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _ ⟨hcard_int, hpicks, hℓ_eq⟩
    apply hcond
    let A : Finset (Fin j) := Finset.univ.filter fun c : Fin j ↦ b c ∈ S.1
    have hℓi : ℓ ≤ i := by
      have hsub : A.image b ⊆ S.1 ∩ T.1 := fun x hx ↦ by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hc).2, hb_mem c⟩
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hb_inj, hℓ_eq, hcard_int] at hle
    have hij : i + j ≤ k + ℓ := by
      have hsub : Aᶜ.image a ⊆ S.1 \ T.1 := fun x hx ↦ by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
        simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact Finset.mem_sdiff.mpr ⟨(hpicks c).mpr hc, ha_not c⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ ha_inj, Finset.card_compl, Fintype.card_fin,
        hℓ_eq] at hle
      have hsum := Finset.card_inter_add_card_sdiff S.1 T.1
      rw [hcard_int, S.2] at hsum; omega
    exact ⟨hℓi, hij⟩

/-- Expansion of `subsetIntersectionHom R hn hk i (twoRowPrefixPolytabloid R hn t j)` as a sum
of transported `j`-polytabloids over surviving `k`-subsets sharing `i` elements with the second
row of `t` and separating the first `j` columns of `t`. -/
theorem subsetIntersectionHom_twoRowPrefixPolytabloid_eq_sum (R : Type*) [CommRing R]
    {m k n i j : ℕ} (hjk : j ≤ k) (hkn : k ≤ n) (hn : 2 * n ≤ m) (hk : 2 * k ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m n hn))) :
    let a : Fin j → Fin m := fun r ↦ twoRowRowZeroEntry hn t r.1 (by omega)
    let b : Fin j → Fin m := fun r ↦ twoRowRowOneEntry hn t r.1 (by omega)
    let Surv : Finset {S : Finset (Fin m) // S.card = k} :=
      Finset.univ.filter fun S ↦
        (S.1 ∩ (twoRowSecondRow hn t).1).card = i ∧ (∀ r : Fin j, a r ∈ S.1 ↔ b r ∉ S.1)
    subsetIntersectionHom R hn hk i (twoRowPrefixPolytabloid R hn t j) =
      ∑ S ∈ Surv,
        if hp : ∀ r : Fin j, a r ∈ S.1 ↔ b r ∉ S.1 then
          twoRowPrefixPolytabloid R hk
            (buildTwoRowTableau hk hjk a b
              (twoRowRowZeroEntry_injective hn t (by omega))
              (twoRowRowOneEntry_injective hn t (by omega))
              (fun r s ↦ twoRowRowZeroEntry_ne_rowOneEntry hn t _ _) S hp) j
        else 0 := by
  classical
  intro a b Surv
  have ha_inj := twoRowRowZeroEntry_injective hn t (by omega : j ≤ n)
  have hb_inj := twoRowRowOneEntry_injective hn t (by omega : j ≤ n)
  have hab_disj : ∀ r s, a r ≠ b s := fun r s ↦ twoRowRowZeroEntry_ne_rowOneEntry hn t _ _
  apply (twoRowPermutationModuleEquiv R m k hk).injective
  rw [twoRowPrefixPolytabloid_eq_asAlgebraHom R hn (by omega : j ≤ n) t,
    asAlgebraHom_intertwining, twoRowPrefixPolytabloid_zero]
  change (twoRowPermutationModuleEquiv R m k hk).toIntertwiningMap _ = _
  rw [asAlgebraHom_intertwining, map_sum]
  change (Representation.ofMulAction R (Equiv.Perm (Fin m))
      {S : Finset (Fin m) // S.card = k}).asAlgebraHom (swapAntisymProd R a b)
      (twoRowPermutationModuleEquiv R m k hk
        (subsetIntersectionHom R hn hk i
          ((twoRowPermutationModuleEquiv R m n hn).toLinearEquiv.symm
            (MonoidAlgebra.single (twoRowSecondRow hn t) (1 : R))))) = _
  rw [subsetIntersectionHom_apply_single, map_sum]
  have hsub : Surv ⊆ Finset.univ.filter (fun S : {S : Finset (Fin m) // S.card = k} ↦
      (S.1 ∩ (twoRowSecondRow hn t).1).card = i) := fun S hS ↦ by
    simp only [Surv, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact hS.1
  have hkill : ∀ S ∈ Finset.univ.filter (fun S : {S : Finset (Fin m) // S.card = k} ↦
      (S.1 ∩ (twoRowSecondRow hn t).1).card = i), S ∉ Surv →
      (Representation.ofMulAction R (Equiv.Perm (Fin m))
        {S : Finset (Fin m) // S.card = k}).asAlgebraHom (swapAntisymProd R a b)
        (MonoidAlgebra.single S (1 : R)) = 0 := by
    intro S hS hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Surv] at hS hnot
    have hnotp : ¬ ∀ r : Fin j, a r ∈ S.1 ↔ b r ∉ S.1 := fun hp ↦ hnot ⟨hS, hp⟩
    push Not at hnotp
    obtain ⟨r, hr⟩ := hnotp
    have hboth : (a r ∈ S.1 ∧ b r ∈ S.1) ∨ (a r ∉ S.1 ∧ b r ∉ S.1) := by
      by_cases ha : a r ∈ S.1 <;> by_cases hb : b r ∈ S.1 <;> simp_all
    exact swapAntisymProd_apply_single_eq_zero_of_fix R a b ha_inj hb_inj hab_disj S r
      (swap_smul_subset_eq_self_of_both_or_neither S hboth)
  rw [← Finset.sum_subset hsub hkill]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hp : ∀ r : Fin j, a r ∈ S.1 ↔ b r ∉ S.1 := (Finset.mem_filter.mp hS).2.2
  split_ifs
  change _ = twoRowPermutationModuleEquiv R m k hk (twoRowPrefixPolytabloid R hk _ j)
  rw [twoRowEquiv_twoRowPrefixPolytabloid R hk hjk,
    swapAntisymProd_buildTwoRowTableau R hk hjk a b ha_inj hb_inj hab_disj S hp,
    buildTwoRowTableau_secondRow hk hjk a b ha_inj hb_inj hab_disj S hp]

/-- **Lemma 5.1, Part 1** (commutative-ring span form): over any
commutative ring `R`, $\tau_{n,k}^i(e_t^j)$ lies in the $R$-span of all $j$-polytabloids in
$M^{(m-k, k)}$. -/
theorem lem_maps3_mem_span (R : Type*) [CommRing R] {m k n i j : ℕ}
    (hjk : j ≤ k) (hkn : k ≤ n) (hn : 2 * n ≤ m) (hk : 2 * k ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m n hn))) :
    subsetIntersectionHom R hn hk i (twoRowPrefixPolytabloid R hn t j) ∈
      Submodule.span R (Set.range fun r : YoungTableau
        (YoungDiagram.ofPartition (Nat.Partition.twoRow m k hk)) ↦
          twoRowPrefixPolytabloid R hk r j) := by
  classical
  rw [subsetIntersectionHom_twoRowPrefixPolytabloid_eq_sum R hjk hkn hn hk t]
  refine Submodule.sum_mem _ fun S _ ↦ ?_
  split_ifs
  · exact Submodule.subset_span ⟨_, rfl⟩
  · exact Submodule.zero_mem _

/-- **Lemma 5.1, Part 1**: over any field `F`, for `j ≤ k ≤ n` with
`2 * n ≤ m`, $\tau_{n,k}^i$ maps every $j$-polytabloid $e_t^j \in M^{(m-n,n)}$ into
`twoRowSpechtFiltration F hk j`. -/
theorem lem_maps3_mem_spechtFiltration (F : Type*) [Field F] {m k n i j : ℕ}
    (hjk : j ≤ k) (hkn : k ≤ n) (hn : 2 * n ≤ m) (hk : 2 * k ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m n hn))) :
    subsetIntersectionHom F hn hk i (twoRowPrefixPolytabloid F hn t j) ∈
      twoRowSpechtFiltration F hk j := by
  have hle : Submodule.span F (Set.range fun r ↦ twoRowPrefixPolytabloid F hk r j) ≤
      (twoRowSpechtFiltration F hk j).toSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    exact twoRowPrefixPolytabloid_mem_twoRowSpechtFiltration F hk hjk r
  exact hle (lem_maps3_mem_span F hjk hkn hn hk t)

/-- **Lemma 5.1, Part 2**: for `0 ≤ i ≤ k ≤ n`, `2 * n ≤ m`, and `j ≤ k`,
applying $\psi_{k,j} \circ \tau_{n,k}^i$ to a $j$-polytabloid $e_t^j$ yields
`polytabloidCoeff m k n i j` times the full polytabloid of the truncated tableau
`YoungTableau.twoRowTruncate _ t`. -/
theorem lem_maps3_inclusion (R : Type*) [CommRing R] {m k n i j : ℕ}
    (hjk : j ≤ k) (hkn : k ≤ n) (hn : 2 * n ≤ m)
    (hk : 2 * k ≤ m) (hj : 2 * j ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m n hn))) :
    twoRowInclusionHom R hk hj
        (subsetIntersectionHom R hn hk i (twoRowPrefixPolytabloid R hn t j)) =
      (polytabloidCoeff m k n i j : R) •
        twoRowPolytabloid R hj (YoungTableau.twoRowTruncate (by omega : j ≤ n) t) := by
  classical
  let a : Fin j → Fin m := fun r ↦ twoRowRowZeroEntry hn t r.1 (by omega)
  let b : Fin j → Fin m := fun r ↦ twoRowRowOneEntry hn t r.1 (by omega)
  let eTrunc := twoRowPolytabloid R hj (YoungTableau.twoRowTruncate (by omega : j ≤ n) t)
  let Surv : Finset {S : Finset (Fin m) // S.card = k} :=
    Finset.univ.filter fun S ↦
      (S.1 ∩ (twoRowSecondRow hn t).1).card = i ∧ (∀ r : Fin j, a r ∈ S.1 ↔ b r ∉ S.1)
  rw [subsetIntersectionHom_twoRowPrefixPolytabloid_eq_sum R hjk hkn hn hk t, map_sum]
  have hterm : ∀ S ∈ Surv,
      twoRowInclusionHom R hk hj
        (if hp : ∀ r : Fin j, a r ∈ S.1 ↔ b r ∉ S.1 then
          twoRowPrefixPolytabloid R hk
            (buildTwoRowTableau hk hjk a b
              (twoRowRowZeroEntry_injective hn t (by omega))
              (twoRowRowOneEntry_injective hn t (by omega))
              (fun r s ↦ twoRowRowZeroEntry_ne_rowOneEntry hn t _ _) S hp) j
        else 0) =
      (-1 : R) ^ (j - (Finset.univ.filter fun c : Fin j ↦ b c ∈ S.1).card) • eTrunc := by
    intro S hS
    have hp : ∀ r : Fin j, a r ∈ S.1 ↔ b r ∉ S.1 := (Finset.mem_filter.mp hS).2.2
    split_ifs
    rw [twoRowInclusionHom_twoRowPrefixPolytabloid R hk hjk]
    exact twoRowPolytabloid_twoRowTruncate_buildTwoRowTableau R hjk hkn hn hk hj t S hp
  rw [Finset.sum_congr rfl hterm]
  let fℓ : {S : Finset (Fin m) // S.card = k} → ℕ :=
    fun S ↦ (Finset.univ.filter fun c : Fin j ↦ b c ∈ S.1).card
  have hmaps : ∀ S ∈ Surv, fℓ S ∈ Finset.range (j + 1) := fun S _ ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ ℓ ∈ Finset.range (j + 1),
      (∑ S ∈ Surv.filter (fun S ↦ fℓ S = ℓ), (-1 : R) ^ (j - fℓ S) • eTrunc) =
        ((if ℓ ≤ i ∧ i + j ≤ k + ℓ then
            (-1 : R) ^ (j - ℓ) *
              ((Nat.choose j ℓ * Nat.choose (n - j) (i - ℓ) *
                Nat.choose (m - n - j) (k + ℓ - (i + j)) : ℕ) : R)
          else 0) • eTrunc) := by
    intro ℓ hℓ
    have hℓj : ℓ ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    have hcongr : (∑ S ∈ Surv.filter (fun S ↦ fℓ S = ℓ), (-1 : R) ^ (j - fℓ S) • eTrunc) =
        ((Surv.filter (fun S ↦ fℓ S = ℓ)).card : R) • ((-1 : R) ^ (j - ℓ) • eTrunc) := by
      rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2],
        Finset.sum_const, ← Nat.cast_smul_eq_nsmul R]
    rw [hcongr, smul_smul, mul_comm]
    have hfilt_eq : Surv.filter (fun S ↦ fℓ S = ℓ) =
        Finset.univ.filter fun S : {S : Finset (Fin m) // S.card = k} ↦
          (S.1 ∩ (twoRowSecondRow hn t).1).card = i ∧
          (∀ r : Fin j, a r ∈ S.1 ↔ b r ∉ S.1) ∧ fℓ S = ℓ := by
      ext S; simp [Surv, and_assoc]
    rw [hfilt_eq, card_surviving_subsets_fiber (twoRowSecondRow hn t) a b
      (fun r ↦ twoRowRowZeroEntry_not_mem_secondRow hn t r.1 (by omega))
      (fun r ↦ twoRowRowOneEntry_mem_secondRow hn t r.1 (by omega))
      (twoRowRowZeroEntry_injective hn t (by omega))
      (twoRowRowOneEntry_injective hn t (by omega)) hℓj]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hfib, ← Finset.sum_smul, ← Finset.sum_filter, polytabloidCoeff_def]
  congr 1
  rw [Int.cast_sum]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by simp

end LemmaMaps3

/-! ### Corollary 5.2 and Section 5 inclusion remark -/

section Corollary52

/-- **Corollary 5.2** (ring-cast form): over any field `F`, for `0 ≤ i ≤ k ≤ n` with `2 * n ≤ m`,
if `(Nat.choose k i : F) ≠ 0`, then the rank of `W_{k,n}^i(m)` is at least
`Nat.choose m k - (if k = 0 then 0 else Nat.choose m (k - 1))`. -/
theorem corollary_5_2_of_cast_ne_zero (F : Type*) [Field F] {m k n i : ℕ}
    (hi : i ≤ k) (hkn : k ≤ n) (hn : 2 * n ≤ m) (hcast : (Nat.choose k i : F) ≠ 0) :
    Nat.choose m k - (if k = 0 then 0 else Nat.choose m (k - 1)) ≤
      (subsetIntersectionMatrix F m k n i).rank := by
  have hk : 2 * k ≤ m := by omega
  rw [rank_subsetIntersectionMatrix_eq_finrank_range_hom F hn hk i,
    ← finrank_twoRowSpechtSubrep F hk]
  refine Submodule.finrank_mono ?_
  rw [twoRowSpechtSubrep_toSubmodule_eq_span F hk, Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  obtain ⟨t, rfl⟩ := YoungTableau.twoRowTruncate_surjective (hk := hn) hkn s
  have himg := lem_maps3_inclusion F (i := i) le_rfl hkn hn hk hk t
  rw [twoRowInclusionHom_self F hk, polytabloidCoeff_self m k n i hi, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast] at himg
  set c : F := (-1 : F) ^ (k - i) * (Nat.choose k i : F)
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hcast
  refine ⟨c⁻¹ • twoRowPrefixPolytabloid F hn t k, ?_⟩
  change subsetIntersectionHom F hn hk i (c⁻¹ • twoRowPrefixPolytabloid F hn t k) = _
  rw [map_smul, himg, inv_smul_smul₀ hc]

/-- **Corollary 5.2** (explicit characteristic form): over any field `F`, for `0 ≤ i ≤ k ≤ n`
with `2 * n ≤ m`, if `CharZero F` or `∃ p, CharP F p ∧ ¬ p ∣ Nat.choose k i`, then
`W_{k,n}^i(m)` has rank at least `Nat.choose m k - (if k = 0 then 0 else Nat.choose m (k - 1))`. -/
theorem corollary_5_2 (F : Type*) [Field F] {m k n i : ℕ}
    (hi : i ≤ k) (hkn : k ≤ n) (hn : 2 * n ≤ m)
    (hchar : CharZero F ∨ ∃ p : ℕ, CharP F p ∧ ¬ p ∣ Nat.choose k i) :
    Nat.choose m k - (if k = 0 then 0 else Nat.choose m (k - 1)) ≤
      (subsetIntersectionMatrix F m k n i).rank := by
  refine corollary_5_2_of_cast_ne_zero F hi hkn hn ?_
  rcases hchar with h0 | ⟨p, hp, hndvd⟩
  · exact Nat.cast_ne_zero.mpr (Nat.choose_pos hi).ne'
  · exact mt (CharP.cast_eq_zero_iff F p (Nat.choose k i)).mp hndvd

/-- **Corollary 5.2** (`ringChar` form): over any field `F`, for `0 ≤ i ≤ k ≤ n` with
`2 * n ≤ m`, if `CharZero F ∨ ¬ ringChar F ∣ Nat.choose k i`, then `W_{k,n}^i(m)` has rank at
least `Nat.choose m k - (if k = 0 then 0 else Nat.choose m (k - 1))`. -/
theorem corollary_5_2_ringChar (F : Type*) [Field F] {m k n i : ℕ}
    (hi : i ≤ k) (hkn : k ≤ n) (hn : 2 * n ≤ m)
    (hchar : CharZero F ∨ ¬ ringChar F ∣ Nat.choose k i) :
    Nat.choose m k - (if k = 0 then 0 else Nat.choose m (k - 1)) ≤
      (subsetIntersectionMatrix F m k n i).rank := by
  refine corollary_5_2 F hi hkn hn ?_
  rcases hchar with h0 | hndvd
  · exact Or.inl h0
  · exact Or.inr ⟨ringChar F, ringChar.charP F, hndvd⟩

/-- Section 5 inclusion remark (`i = k` specialization of Lemma 5.1): for `j ≤ k ≤ n` with
`2 * n ≤ m`, `ψ_{k,j} (ψ_{n,k} (e_t^j)) = Nat.choose (n - j) (k - j) • e_{twoRowTruncate t}`. -/
theorem twoRowInclusionHom_comp_twoRowPrefixPolytabloid (R : Type*) [CommRing R]
    {m k n j : ℕ} (hjk : j ≤ k) (hkn : k ≤ n) (hn : 2 * n ≤ m)
    (hk : 2 * k ≤ m) (hj : 2 * j ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m n hn))) :
    twoRowInclusionHom R hk hj (twoRowInclusionHom R hn hk (twoRowPrefixPolytabloid R hn t j)) =
      (Nat.choose (n - j) (k - j) : R) •
        twoRowPolytabloid R hj (YoungTableau.twoRowTruncate (by omega : j ≤ n) t) := by
  rw [← subsetIntersectionHom_eq_twoRowInclusionHom R hn hk,
    lem_maps3_inclusion R hjk hkn hn hk hj t, polytabloidCoeff_inclusion m k n j hjk,
    Int.cast_natCast]

end Corollary52

end Papers.arxiv_2205_04660
