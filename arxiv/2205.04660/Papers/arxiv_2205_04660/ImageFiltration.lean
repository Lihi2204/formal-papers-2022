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
public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.SimpleHead
public import Papers.arxiv_2205_04660.IncidenceMatrix
public import Papers.arxiv_2205_04660.PolytabloidMaps

import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Polytabloid Evaluations for $\rho_{n,2}$, Hook Formula, and Specht Filtration

This module formalizes the Section 3 results of Ducey and Sherwood (arXiv:2205.04660):

1. **Lemma 3.1** and the errata counterexample for Part (2): explicit
   evaluations of `ρ_{n,2}` on `0`-, `1`-, and `2`-polytabloids, together with a counterexample
   on `m = 5, n = 2, F = ℚ` showing that omitting the `1`-intersection filter from the index
   sets `\mathcal{A}` and `\mathcal{B}` causes the intermediate sum in Part (2) to vanish.
2. **Theorem 3.3**: the hook-length dimension formula for two-row Specht
   modules over any field.
3. **Specht filtration `P^j` and `L^j` of `im(ρ_{n,2})`**: `imageFiltration`,
   `imageQuotientSubrep`, the additive dimension decomposition
   `finrank_range_oneIntersectionHom_eq_sum`, and the criteria identifying `L^j`.

All results are proved under standard Lean axioms.

## Source correspondence

Formalizes `\label{lem:maps1}`, and the Specht filtration `P^j`/`L^j` of
`\mathrm{im}(\rho_{n,2})` (Section 3) from `main.tex`
(arXiv:2205.04660).

## Formalization Notes

In `\label{lem:maps1}`, Part (2) (`main.tex`, line 223), the index sets `\mathcal{A}` and
`\mathcal{B}` are defined without the intersection condition `|\{s\} \cap \{t\}| = 1`, which
causes the sum to vanish identically; `lem_maps1_part2_unrestricted_counterexample` records
a counterexample for `m = 5, n = 2, F = ℚ`, while `lem_maps1_part2_sum` and `lem_maps1_part2`
establish the repaired identity.
-/

public section

namespace Papers.arxiv_2205_04660

open TauCeti SymmetricGroup
open scoped SymmetricGroup BigOperators

/-! ### Lemma 3.1 and Part (2) errata counterexample -/

section LemmaMaps1

/-- **Lemma 3.1, Part (1)** (subset expansion): `ρ_{n,2}(e_t^0)` is the sum of all $2$-subsets
sharing exactly one element with the second row of `t`. -/
theorem lem_maps1_part1_image (R : Type*) [CommRing R] {m n : ℕ}
    (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m n hn))) :
    oneIntersectionHom R hn hm2 (twoRowPrefixPolytabloid R hn t 0) =
      (twoRowPermutationModuleEquiv R m 2 hm2).toLinearEquiv.symm
        (∑ S ∈ Finset.univ.filter (fun S : {S : Finset (Fin m) // S.card = 2} ↦
            (S.1 ∩ (twoRowSecondRow hn t).1).card = 1),
          MonoidAlgebra.single S (1 : R)) := by
  apply (twoRowPermutationModuleEquiv R m 2 hm2).injective
  change twoRowPermutationModuleEquiv R m 2 hm2 _ =
    (twoRowPermutationModuleEquiv R m 2 hm2).toLinearEquiv
      ((twoRowPermutationModuleEquiv R m 2 hm2).toLinearEquiv.symm _)
  rw [LinearEquiv.apply_symm_apply, twoRowPrefixPolytabloid_zero, oneIntersectionHom_def,
    subsetIntersectionHom_apply_single]

/-- **Lemma 3.1, Part (1)**: applying $\psi_{2,0} \circ \rho_{n,2}$ to
$e_t^0$ yields $n(m - n) \cdot \mathbf{1}_0$. -/
theorem lem_maps1_part1 (R : Type*) [CommRing R] {m n : ℕ}
    (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) (hm0 : 2 * 0 ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m n hn))) :
    twoRowInclusionHom R hm2 hm0 (oneIntersectionHom R hn hm2 (twoRowPrefixPolytabloid R hn t 0)) =
      ((n * (m - n) : ℕ) : R) • allOnesPermVec R hm0 := by
  rw [twoRowPrefixPolytabloid_zero]
  exact lem_maps2_part1 R hn hm2 hm0 (twoRowSecondRow hn t)

/-- **Lemma 3.1, Part (2)** (repaired intermediate sum): with
`𝒜_t = {S | |S ∩ T_t| = 1 ∧ a ∈ S ∧ b ∉ S}` and `ℬ_t = {S' | |S' ∩ T_t| = 1 ∧ b ∈ S' ∧ a ∉ S'}`,
for any representing `(m - 2, 2)`-tableaux `s S` (with `b` at `(0, 0)`, `a` at `(1, 0)`) and
`s' S'` (with `a` at `(0, 0)`, `b` at `(1, 0)`),
`ρ_{n,2}(e_t^1) = ∑ S ∈ 𝒜_t, e_{s S}^1 + ∑ S' ∈ ℬ_t, e_{s' S'}^1`. -/
theorem lem_maps1_part2_sum (R : Type*) [CommRing R] {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m n hn)))
    (s s' : {S : Finset (Fin m) // S.card = 2} →
      YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m 2 hm2)))
    (hs : ∀ S : {S : Finset (Fin m) // S.card = 2},
      (S.1 ∩ (twoRowSecondRow hn t).1).card = 1 →
      twoRowRowOneEntry hn t 0 (by omega) ∈ S.1 →
      twoRowRowZeroEntry hn t 0 (by omega) ∉ S.1 →
      twoRowSecondRow hm2 (s S) = S ∧
      twoRowRowZeroEntry hm2 (s S) 0 (by omega) = twoRowRowZeroEntry hn t 0 (by omega) ∧
      twoRowRowOneEntry hm2 (s S) 0 (by omega) = twoRowRowOneEntry hn t 0 (by omega))
    (hs' : ∀ S' : {S : Finset (Fin m) // S.card = 2},
      (S'.1 ∩ (twoRowSecondRow hn t).1).card = 1 →
      twoRowRowZeroEntry hn t 0 (by omega) ∈ S'.1 →
      twoRowRowOneEntry hn t 0 (by omega) ∉ S'.1 →
      twoRowSecondRow hm2 (s' S') = S' ∧
      twoRowRowZeroEntry hm2 (s' S') 0 (by omega) = twoRowRowOneEntry hn t 0 (by omega) ∧
      twoRowRowOneEntry hm2 (s' S') 0 (by omega) = twoRowRowZeroEntry hn t 0 (by omega)) :
    let b := twoRowRowZeroEntry hn t 0 (by omega)
    let a := twoRowRowOneEntry hn t 0 (by omega)
    let 𝒜_t : Finset {S : Finset (Fin m) // S.card = 2} :=
      Finset.univ.filter fun S ↦ (S.1 ∩ (twoRowSecondRow hn t).1).card = 1 ∧ a ∈ S.1 ∧ b ∉ S.1
    let ℬ_t : Finset {S : Finset (Fin m) // S.card = 2} :=
      Finset.univ.filter fun S ↦ (S.1 ∩ (twoRowSecondRow hn t).1).card = 1 ∧ b ∈ S.1 ∧ a ∉ S.1
    oneIntersectionHom R hn hm2 (twoRowPrefixPolytabloid R hn t 1) =
      ∑ S ∈ 𝒜_t, twoRowPrefixPolytabloid R hm2 (s S) 1 +
        ∑ S' ∈ ℬ_t, twoRowPrefixPolytabloid R hm2 (s' S') 1 := by
  classical
  intro b a 𝒜_t ℬ_t
  apply (twoRowPermutationModuleEquiv R m 2 hm2).injective
  rw [oneIntersectionHom_def,
    subsetIntersectionHom_twoRowPrefixPolytabloid_eq_sum R (by omega : 1 ≤ 2) hn2 hn hm2 t,
    map_add, map_sum, map_sum, map_sum]
  let Surv : Finset {S : Finset (Fin m) // S.card = 2} :=
    Finset.univ.filter fun S ↦
      (S.1 ∩ (twoRowSecondRow hn t).1).card = 1 ∧
        ∀ r : Fin 1, twoRowRowZeroEntry hn t r.1 (by omega) ∈ S.1 ↔
          twoRowRowOneEntry hn t r.1 (by omega) ∉ S.1
  have hdisj : Disjoint 𝒜_t ℬ_t := Finset.disjoint_left.mpr fun S hA hB ↦
    (Finset.mem_filter.mp hA).2.2.2 (Finset.mem_filter.mp hB).2.2.1
  have hunion : Surv = 𝒜_t ∪ ℬ_t := by
    ext S
    simp only [Surv, 𝒜_t, ℬ_t, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hi, hp⟩
      have hp0 : b ∈ S.1 ↔ a ∉ S.1 := hp ⟨0, by omega⟩
      by_cases hb : b ∈ S.1
      · exact Or.inr ⟨hi, hb, hp0.mp hb⟩
      · exact Or.inl ⟨hi, not_not.mp (mt hp0.mpr hb), hb⟩
    · rintro (⟨hi, ha, hb⟩ | ⟨hi, hb, ha⟩) <;>
        exact ⟨hi, fun r ↦ by fin_cases r; change b ∈ S.1 ↔ a ∉ S.1; simp [ha, hb]⟩
  change ∑ S ∈ Surv, _ = _
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_congr rfl fun S hS ↦ ?_
    simp only [𝒜_t, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hp : ∀ r : Fin 1, twoRowRowZeroEntry hn t r.1 (by omega) ∈ S.1 ↔
        twoRowRowOneEntry hn t r.1 (by omega) ∉ S.1 := fun r ↦ by
      fin_cases r; change b ∈ S.1 ↔ a ∉ S.1; simp [hS.2.1, hS.2.2]
    dsimp only
    split_ifs with hp'
    · change twoRowPermutationModuleEquiv R m 2 hm2 (twoRowPrefixPolytabloid R hm2 _ 1) =
        twoRowPermutationModuleEquiv R m 2 hm2 (twoRowPrefixPolytabloid R hm2 (s S) 1)
      rw [twoRowEquiv_twoRowPrefixPolytabloid_one R hm2 (by omega),
        twoRowEquiv_twoRowPrefixPolytabloid_one R hm2 (by omega),
        buildTwoRowTableau_secondRow,
        buildTwoRowTableau_rowZero hm2 (by omega : 1 ≤ 2) _ _ _ _ _ S hp' ⟨0, by omega⟩,
        buildTwoRowTableau_rowOne hm2 (by omega : 1 ≤ 2) _ _ _ _ _ S hp' ⟨0, by omega⟩]
      obtain ⟨hS_row, hS_0, hS_1⟩ := hs S hS.1 hS.2.1 hS.2.2
      have ha : twoRowRowOneEntry hn t 0 (by omega) ∈ S.1 := hS.2.1
      rw [hS_row, hS_0, hS_1]
      simp only [ha, ↓reduceIte]
    · exact absurd hp hp'
  · refine Finset.sum_congr rfl fun S' hS' ↦ ?_
    simp only [ℬ_t, Finset.mem_filter, Finset.mem_univ, true_and] at hS'
    have hp : ∀ r : Fin 1, twoRowRowZeroEntry hn t r.1 (by omega) ∈ S'.1 ↔
        twoRowRowOneEntry hn t r.1 (by omega) ∉ S'.1 := fun r ↦ by
      fin_cases r; change b ∈ S'.1 ↔ a ∉ S'.1; simp [hS'.2.1, hS'.2.2]
    dsimp only
    split_ifs with hp'
    · change twoRowPermutationModuleEquiv R m 2 hm2 (twoRowPrefixPolytabloid R hm2 _ 1) =
        twoRowPermutationModuleEquiv R m 2 hm2 (twoRowPrefixPolytabloid R hm2 (s' S') 1)
      rw [twoRowEquiv_twoRowPrefixPolytabloid_one R hm2 (by omega),
        twoRowEquiv_twoRowPrefixPolytabloid_one R hm2 (by omega),
        buildTwoRowTableau_secondRow,
        buildTwoRowTableau_rowZero hm2 (by omega : 1 ≤ 2) _ _ _ _ _ S' hp' ⟨0, by omega⟩,
        buildTwoRowTableau_rowOne hm2 (by omega : 1 ≤ 2) _ _ _ _ _ S' hp' ⟨0, by omega⟩]
      obtain ⟨hS'_row, hS'_0, hS'_1⟩ := hs' S' hS'.1 hS'.2.1 hS'.2.2
      have ha : twoRowRowOneEntry hn t 0 (by omega) ∉ S'.1 := hS'.2.2
      rw [hS'_row, hS'_0, hS'_1]
      simp only [ha, ↓reduceIte]
    · exact absurd hp hp'

/-- **Lemma 3.1, Part (2)**: applying $\psi_{2,1} \circ \rho_{n,2}$ to
$e_t^1$ yields $(m - 2n) \cdot e_{\mathrm{trunc}_1(t)}$. -/
theorem lem_maps1_part2 (R : Type*) [CommRing R] {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) (hm1 : 2 * 1 ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m n hn))) :
    twoRowInclusionHom R hm2 hm1 (oneIntersectionHom R hn hm2 (twoRowPrefixPolytabloid R hn t 1)) =
      ((m : R) - 2 * (n : R)) •
        twoRowPolytabloid R hm1 (YoungTableau.twoRowTruncate (by omega : 1 ≤ n) t) := by
  rw [oneIntersectionHom_def,
    lem_maps3_inclusion R (by omega : 1 ≤ 2) hn2 hn hm2 hm1 t,
    polytabloidCoeff_two_one_one (by omega : 1 ≤ n) (by omega : n + 1 ≤ m)]
  simp

/-- **Errata counterexample for Lemma 3.1, Part (2)**: for `m = 5`, `n = 2`, `F = ℚ`, using the
literal unrestricted sets `𝒜_unres = {S | a ∈ S ∧ b ∉ S}` and `ℬ_unres = {S' | b ∈ S' ∧ a ∉ S'}`
from `main.tex` (line 223) produces a sum that vanishes identically,
whereas `ρ_{2,2}(e_t^1) ≠ 0`. -/
theorem lem_maps1_part2_unrestricted_counterexample :
    let hn : 2 * 2 ≤ 5 := by decide
    let hm2 : 2 * 2 ≤ 5 := by decide
    ∃ (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow 5 2 hn))),
      let b : Fin 5 := twoRowRowZeroEntry hn t 0 (by decide)
      let a : Fin 5 := twoRowRowOneEntry hn t 0 (by decide)
      let 𝒜_unres : Finset {S : Finset (Fin 5) // S.card = 2} :=
        Finset.univ.filter fun S ↦ a ∈ S.1 ∧ b ∉ S.1
      let ℬ_unres : Finset {S : Finset (Fin 5) // S.card = 2} :=
        Finset.univ.filter fun S ↦ b ∈ S.1 ∧ a ∉ S.1
      ∃ (s s' : {S : Finset (Fin 5) // S.card = 2} →
          YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow 5 2 hm2))),
        (∀ S ∈ 𝒜_unres,
          twoRowSecondRow hm2 (s S) = S ∧
          twoRowRowZeroEntry hm2 (s S) 0 (by decide) = b ∧
          twoRowRowOneEntry hm2 (s S) 0 (by decide) = a) ∧
        (∀ S' ∈ ℬ_unres,
          twoRowSecondRow hm2 (s' S') = S' ∧
          twoRowRowZeroEntry hm2 (s' S') 0 (by decide) = a ∧
          twoRowRowOneEntry hm2 (s' S') 0 (by decide) = b) ∧
        (∑ S ∈ 𝒜_unres, twoRowPrefixPolytabloid ℚ hm2 (s S) 1 +
          ∑ S' ∈ ℬ_unres, twoRowPrefixPolytabloid ℚ hm2 (s' S') 1 = 0) ∧
        oneIntersectionHom ℚ hn hm2 (twoRowPrefixPolytabloid ℚ hn t 1) ≠ 0 := by
  classical
  intro hn hm2
  obtain ⟨t⟩ := YoungTableau.nonempty (YoungDiagram.ofPartition (Nat.Partition.twoRow 5 2 hn))
  let b : Fin 5 := twoRowRowZeroEntry hn t 0 (by decide)
  let a : Fin 5 := twoRowRowOneEntry hn t 0 (by decide)
  let 𝒜_unres : Finset {S : Finset (Fin 5) // S.card = 2} :=
    Finset.univ.filter fun S ↦ a ∈ S.1 ∧ b ∉ S.1
  let ℬ_unres : Finset {S : Finset (Fin 5) // S.card = 2} :=
    Finset.univ.filter fun S ↦ b ∈ S.1 ∧ a ∉ S.1
  let fa : Fin 1 → Fin 5 := fun _ ↦ b
  let fb : Fin 1 → Fin 5 := fun _ ↦ a
  have hba : b ≠ a := twoRowRowZeroEntry_ne_rowOneEntry hn t _ _
  have hfa_inj : Function.Injective fa := fun r₁ r₂ _ ↦ Subsingleton.elim r₁ r₂
  have hfb_inj : Function.Injective fb := fun r₁ r₂ _ ↦ Subsingleton.elim r₁ r₂
  have hfab : ∀ r s : Fin 1, fa r ≠ fb s := fun _ _ ↦ hba
  let s : {S : Finset (Fin 5) // S.card = 2} →
      YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow 5 2 hm2)) :=
    fun S ↦
      if hp : ∀ r : Fin 1, fa r ∈ S.1 ↔ fb r ∉ S.1 then
        buildTwoRowTableau hm2 (by decide : 1 ≤ 2) fa fb hfa_inj hfb_inj hfab S hp
      else t
  have hsA : ∀ S ∈ 𝒜_unres,
      twoRowSecondRow hm2 (s S) = S ∧
      twoRowRowZeroEntry hm2 (s S) 0 (by decide) = b ∧
      twoRowRowOneEntry hm2 (s S) 0 (by decide) = a := by
    intro S hS
    simp only [𝒜_unres, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hp : ∀ r : Fin 1, fa r ∈ S.1 ↔ fb r ∉ S.1 := fun _ ↦ by
      change b ∈ S.1 ↔ a ∉ S.1; exact ⟨fun hb ↦ absurd hb hS.2, fun ha ↦ absurd hS.1 ha⟩
    dsimp only [s]
    split_ifs
    rw [buildTwoRowTableau_secondRow,
      buildTwoRowTableau_rowZero hm2 (by decide : 1 ≤ 2) fa fb hfa_inj hfb_inj hfab S hp
        ⟨0, by decide⟩,
      buildTwoRowTableau_rowOne hm2 (by decide : 1 ≤ 2) fa fb hfa_inj hfb_inj hfab S hp
        ⟨0, by decide⟩]
    refine ⟨rfl, ?_, ?_⟩
    · exact ite_eq_left_iff.mpr fun h ↦ absurd hS.1 h
    · exact ite_eq_left_iff.mpr fun h ↦ absurd hS.1 h
  have hsB : ∀ S' ∈ ℬ_unres,
      twoRowSecondRow hm2 (s S') = S' ∧
      twoRowRowZeroEntry hm2 (s S') 0 (by decide) = a ∧
      twoRowRowOneEntry hm2 (s S') 0 (by decide) = b := by
    intro S' hS'
    simp only [ℬ_unres, Finset.mem_filter, Finset.mem_univ, true_and] at hS'
    have hp : ∀ r : Fin 1, fa r ∈ S'.1 ↔ fb r ∉ S'.1 := fun _ ↦ by
      change b ∈ S'.1 ↔ a ∉ S'.1; exact ⟨fun _ ↦ hS'.2, fun _ ↦ hS'.1⟩
    dsimp only [s]
    split_ifs
    rw [buildTwoRowTableau_secondRow,
      buildTwoRowTableau_rowZero hm2 (by decide : 1 ≤ 2) fa fb hfa_inj hfb_inj hfab S' hp
        ⟨0, by decide⟩,
      buildTwoRowTableau_rowOne hm2 (by decide : 1 ≤ 2) fa fb hfa_inj hfb_inj hfab S' hp
        ⟨0, by decide⟩]
    refine ⟨rfl, ?_, ?_⟩
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h hS'.2
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h hS'.2
  refine ⟨t, s, s, hsA, hsB, ?_, ?_⟩
  · apply (twoRowPermutationModuleEquiv ℚ 5 2 hm2).injective
    rw [map_zero, map_add, map_sum, map_sum]
    let σ : Equiv.Perm (Fin 5) := Equiv.swap b a
    have hbij : ∑ S' ∈ ℬ_unres,
        twoRowPermutationModuleEquiv ℚ 5 2 hm2 (twoRowPrefixPolytabloid ℚ hm2 (s S') 1) =
        ∑ S ∈ 𝒜_unres,
          -(twoRowPermutationModuleEquiv ℚ 5 2 hm2 (twoRowPrefixPolytabloid ℚ hm2 (s S) 1)) := by
      refine Finset.sum_bij (fun S' _ ↦ mapKSubset σ S') ?_ ?_ ?_ ?_
      · intro S' hS'
        simp only [ℬ_unres, 𝒜_unres, Finset.mem_filter, Finset.mem_univ, true_and,
          mapKSubset_val, Finset.mem_map, Equiv.coe_toEmbedding] at hS' ⊢
        refine ⟨⟨b, hS'.1, Equiv.swap_apply_left b a⟩, fun ⟨x, hx, hxb⟩ ↦ hS'.2 ?_⟩
        have hxa : x = a := by simpa [σ] using congrArg σ hxb
        exact hxa ▸ hx
      · intro S₁ _ S₂ _ h
        exact (mapKSubsetEquiv σ).injective (by simpa [mapKSubsetEquiv_apply] using h)
      · intro S hS
        simp only [𝒜_unres, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        refine ⟨mapKSubset σ S, ?_, ?_⟩
        · simp only [ℬ_unres, Finset.mem_filter, Finset.mem_univ, true_and,
            mapKSubset_val, Finset.mem_map, Equiv.coe_toEmbedding]
          refine ⟨⟨a, hS.1, Equiv.swap_apply_right b a⟩, fun ⟨x, hx, hxa⟩ ↦ hS.2 ?_⟩
          have hxb : x = b := by simpa [σ] using congrArg σ hxa
          exact hxb ▸ hx
        · rw [← mapKSubset_mul, show σ * σ = 1 from Equiv.swap_mul_self b a, mapKSubset_one]
      · intro S' hS'
        have hmemA : mapKSubset σ S' ∈ 𝒜_unres := by
          simp only [ℬ_unres, 𝒜_unres, Finset.mem_filter, Finset.mem_univ, true_and,
            mapKSubset_val, Finset.mem_map, Equiv.coe_toEmbedding] at hS' ⊢
          refine ⟨⟨b, hS'.1, Equiv.swap_apply_left b a⟩, fun ⟨x, hx, hxb⟩ ↦ hS'.2 ?_⟩
          have hxa : x = a := by simpa [σ] using congrArg σ hxb
          exact hxa ▸ hx
        obtain ⟨hB_row, hB_0, hB_1⟩ := hsB S' hS'
        obtain ⟨hA_row, hA_0, hA_1⟩ := hsA (mapKSubset σ S') hmemA
        rw [twoRowEquiv_twoRowPrefixPolytabloid_one ℚ hm2 (by decide),
          twoRowEquiv_twoRowPrefixPolytabloid_one ℚ hm2 (by decide),
          hB_row, hB_0, hB_1, hA_row, hA_0, hA_1, Equiv.swap_comm a b,
          ← mapKSubset_mul, show Equiv.swap b a * σ = 1 from Equiv.swap_mul_self b a,
          mapKSubset_one, neg_sub]
    change ∑ S ∈ 𝒜_unres, twoRowPermutationModuleEquiv ℚ 5 2 hm2 _ +
      ∑ S' ∈ ℬ_unres, twoRowPermutationModuleEquiv ℚ 5 2 hm2 _ = 0
    rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]
  · intro hzero
    have hm1 : 2 * 1 ≤ 5 := by decide
    have hinc := lem_maps1_part2 ℚ (by decide : 2 ≤ 2) hn hm2 hm1 t
    rw [hzero, map_zero] at hinc
    have hcoeff : ((5 : ℕ) : ℚ) - 2 * ((2 : ℕ) : ℚ) = 1 := by norm_num
    rw [hcoeff, one_smul] at hinc
    have hvec : twoRowPermutationModuleEquiv ℚ 5 1 hm1
        (twoRowPolytabloid ℚ hm1 (YoungTableau.twoRowTruncate (by decide : 1 ≤ 2) t)) = 0 := by
      rw [← hinc, map_zero]
    rw [← twoRowPrefixPolytabloid_self ℚ hm1,
      twoRowEquiv_twoRowPrefixPolytabloid_one ℚ hm1 le_rfl] at hvec
    set u := YoungTableau.twoRowTruncate (by decide : 1 ≤ 2) t
    have h0 : twoRowRowZeroEntry hm1 u 0 (by decide) = b :=
      Fin.ext (by simpa [twoRowRowZeroEntry_def, b, u] using
        YoungTableau.twoRowTruncate_apply_row_zero_lt (by decide : 1 ≤ 2) t (by decide : 0 < 1))
    have h1 : twoRowRowOneEntry hm1 u 0 (by decide) = a :=
      Fin.ext (by simpa [twoRowRowOneEntry_def, a, u] using
        YoungTableau.twoRowTruncate_apply_row_one (by decide : 1 ≤ 2) t (by decide : 0 < 1))
    have hS : twoRowSecondRow hm1 u = ⟨{a}, Finset.card_singleton a⟩ := Subtype.ext
      (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr (h1 ▸ twoRowRowOneEntry_mem_secondRow hm1 u 0 (by decide)))
        (by rw [(twoRowSecondRow hm1 u).2, Finset.card_singleton])).symm
    rw [h0, h1, hS] at hvec
    have hcoeff_a := congrArg (fun v ↦ v.coeff (⟨{a}, Finset.card_singleton a⟩ :
      {S : Finset (Fin 5) // S.card = 1})) hvec
    simp only [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_zero,
      Finsupp.sub_apply, Finsupp.single_apply, Finsupp.zero_apply] at hcoeff_a
    have hne : mapKSubset (Equiv.swap b a) ⟨{a}, Finset.card_singleton a⟩ ≠
        ⟨{a}, Finset.card_singleton a⟩ := by
      intro heq
      have hval : (mapKSubset (Equiv.swap b a) ⟨{a}, Finset.card_singleton a⟩).1 = {a} :=
        congrArg Subtype.val heq
      have hb_in : b ∈ ({a} : Finset (Fin 5)) := by
        rw [← hval, mapKSubset_val]
        exact Finset.mem_map.mpr ⟨a, Finset.mem_singleton_self a, Equiv.swap_apply_right b a⟩
      exact hba (Finset.mem_singleton.mp hb_in)
    simp only [↓reduceIte, hne, sub_zero] at hcoeff_a
    exact one_ne_zero hcoeff_a

/-- **Lemma 3.1, Part (3)**: applying $\rho_{n,2}$ to $e_t^2$ yields
$2 \cdot e_{u'}$, where $u'$ is obtained from `twoRowTruncate _ t` by transposing the two
entries of its second column (column `1`). -/
theorem lem_maps1_part3 (R : Type*) [CommRing R] {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m n hn))) :
    let u := YoungTableau.twoRowTruncate (by omega : 2 ≤ n) t
    let d := u ⟨(0, 1), (YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_iff_lt_rowLen.mpr
        (by rw [YoungDiagram.rowLen_ofPartition_twoRow_zero]; omega))⟩
    let c := u ⟨(1, 1), (YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_iff_lt_rowLen.mpr
        (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; omega))⟩
    oneIntersectionHom R hn hm2 (twoRowPrefixPolytabloid R hn t 2) =
      (2 : R) • twoRowPolytabloid R hm2 (YoungTableau.relabel (Equiv.swap c d) u) := by
  intro u d c
  have h51 := lem_maps3_inclusion R (i := 1) le_rfl hn2 hn hm2 hm2 t
  rw [twoRowInclusionHom_self R hm2, ← oneIntersectionHom_def, polytabloidCoeff_two_one_two] at h51
  have hmem : Equiv.swap c d ∈ YoungTableau.prefixColSubgroup u 2 := by
    rw [YoungTableau.mem_prefixColSubgroup]
    intro k
    have hcd_col : YoungTableau.colIndex u c = 1 ∧ YoungTableau.colIndex u d = 1 :=
      ⟨YoungTableau.colIndex_apply u _, YoungTableau.colIndex_apply u _⟩
    constructor
    · intro _
      by_cases hkc : k = c
      · rw [hkc, Equiv.swap_apply_left, hcd_col.1, hcd_col.2]
      · by_cases hkd : k = d
        · rw [hkd, Equiv.swap_apply_right, hcd_col.1, hcd_col.2]
        · rw [Equiv.swap_apply_of_ne_of_ne hkc hkd]
    · intro hk
      exact Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ by rw [h, hcd_col.1] at hk; omega) (fun h ↦ by rw [h, hcd_col.2] at hk; omega)
  have hne : c ≠ d := fun h ↦
    one_ne_zero (congrArg (fun x : ℕ × ℕ ↦ x.1) (congrArg Subtype.val (u.injective h)))
  have hsign : twoRowPolytabloid R hm2 (YoungTableau.relabel (Equiv.swap c d) u) =
      -twoRowPolytabloid R hm2 u := by
    rw [← twoRowPrefixPolytabloid_self R hm2, ← twoRowPrefixPolytabloid_self R hm2,
      twoRowPrefixPolytabloid_def, twoRowPrefixPolytabloid_def,
      YoungTableau.prefixPolytabloid_relabel_of_mem R hmem, Equiv.Perm.sign_swap hne]
    simp
  rw [h51, hsign, smul_neg, ← neg_smul]
  simp [u]

end LemmaMaps1

/-! ### Theorem 3.3 -/

section HookFormula

/-- **Theorem 3.3**: over any field `F`, the dimension of the two-row Specht
module $S^{(m-j, j)}$ is $\binom{m}{j} - \binom{m}{j-1}$ (with $\binom{m}{-1} = 0$). -/
theorem theorem_3_3_hook (F : Type*) [Field F] {m j : ℕ} (hj : 2 * j ≤ m) :
    Module.finrank F (spechtModule (R := F) (Nat.Partition.twoRow m j hj)) =
      Nat.choose m j - (if j = 0 then 0 else Nat.choose m (j - 1)) :=
  SymmetricGroup.finrank_spechtModule_twoRow F hj

end HookFormula

/-! ### Specht filtration $P^j$ and $L^j$ of $\mathrm{im}(\rho_{n,2})$ -/

section ImageFiltration

/-- The descending Specht filtration $P^j := \mathrm{im}(\rho_{n,2}) \cap S^{(m-2,2), j}$ of the
image of $\rho_{n,2}$ inside $M^{(m-2, 2)}$. -/
noncomputable def imageFiltration (F : Type*) [Field F] {m n : ℕ}
    (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) (j : ℕ) :
    Subrepresentation (permutationModule (R := F) (Nat.Partition.twoRow m 2 hm2)).ρ :=
  (oneIntersectionHom F hn hm2).range ⊓ twoRowSpechtFiltration F hm2 j

/-- Unfolding identity for `imageFiltration`. -/
theorem imageFiltration_def (F : Type*) [Field F] {m n : ℕ}
    (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) (j : ℕ) :
    imageFiltration F hn hm2 j =
      (oneIntersectionHom F hn hm2).range ⊓ twoRowSpechtFiltration F hm2 j := by
  rfl

/-- The subrepresentation $L^j \cong P^j / P^{j+1}$ inside $S^{(m-j, j)} \le M^{(m-j, j)}$,
realized canonically as the image of $P^j$ under $\psi_{2,j}$. -/
noncomputable def imageQuotientSubrep (F : Type*) [Field F] {m n : ℕ}
    (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) {j : ℕ} (hj : j ≤ 2) :
    Subrepresentation
      (permutationModule (R := F) (Nat.Partition.twoRow m j (by omega))).ρ where
  toSubmodule :=
    (imageFiltration F hn hm2 j).toSubmodule.map
      (twoRowInclusionHom F hm2 (by omega : 2 * j ≤ m)).toLinearMap
  apply_mem_toSubmodule σ _ hv := by
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    refine Submodule.mem_map.mpr
      ⟨(permutationModule (R := F) (Nat.Partition.twoRow m 2 hm2)).ρ σ w,
        (imageFiltration F hn hm2 j).apply_mem_toSubmodule σ hw, ?_⟩
    exact LinearMap.congr_fun
      ((twoRowInclusionHom F hm2 (by omega : 2 * j ≤ m)).isIntertwining' σ) w

/-- Unfolding identity for the underlying submodule of `imageQuotientSubrep`. -/
theorem imageQuotientSubrep_toSubmodule (F : Type*) [Field F] {m n : ℕ}
    (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) {j : ℕ} (hj : j ≤ 2) :
    (imageQuotientSubrep F hn hm2 hj).toSubmodule =
      (imageFiltration F hn hm2 j).toSubmodule.map
        (twoRowInclusionHom F hm2 (by omega : 2 * j ≤ m)).toLinearMap := by
  rfl

/-- For `j ≤ 2`, $L^j$ is a subrepresentation of the Specht module $S^{(m-j, j)}$. -/
theorem imageQuotientSubrep_le_specht (F : Type*) [Field F] {m n : ℕ}
    (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) {j : ℕ} (hj : j ≤ 2) :
    imageQuotientSubrep F hn hm2 hj ≤ twoRowSpechtSubrep F (by omega : 2 * j ≤ m) := by
  change (imageQuotientSubrep F hn hm2 hj).toSubmodule ≤
    (twoRowSpechtSubrep F (by omega : 2 * j ≤ m)).toSubmodule
  rw [imageQuotientSubrep_toSubmodule, ← map_spechtFiltration_twoRowInclusionHom F hm2 hj]
  exact Submodule.map_mono (inf_le_right : imageFiltration F hn hm2 j ≤
    twoRowSpechtFiltration F hm2 j)

/-- At `j = 2`, $L^2 = P^2$. -/
theorem imageQuotientSubrep_two_eq (F : Type*) [Field F] {m n : ℕ}
    (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) :
    imageQuotientSubrep F hn hm2 (le_refl 2) = imageFiltration F hn hm2 2 := by
  apply Subrepresentation.toSubmodule_injective
  rw [imageQuotientSubrep_toSubmodule]
  have hid : (twoRowInclusionHom F hm2 hm2).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact twoRowInclusionHom_self F hm2 v
  rw [hid, Submodule.map_id]

/-- Rank-nullity step for the filtration $P^0 \supseteq P^1 \supseteq P^2$: for `j < 2`,
$\dim_F P^j = \dim_F L^j + \dim_F P^{j+1}$. -/
theorem finrank_imageFiltration_eq_add (F : Type*) [Field F] {m n : ℕ}
    (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) {j : ℕ} (hj : j < 2) :
    Module.finrank F (imageFiltration F hn hm2 j).toSubmodule =
      Module.finrank F (imageQuotientSubrep F hn hm2 (by omega : j ≤ 2)).toSubmodule +
        Module.finrank F (imageFiltration F hn hm2 (j + 1)).toSubmodule := by
  let f := (twoRowInclusionHom F hm2 (by omega : 2 * j ≤ m)).toLinearMap.domRestrict
    (imageFiltration F hn hm2 j).toSubmodule
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hrange : LinearMap.range f =
      (imageQuotientSubrep F hn hm2 (by omega : j ≤ 2)).toSubmodule := by
    rw [imageQuotientSubrep_toSubmodule, LinearMap.range_domRestrict]
  have hker_eq : (LinearMap.ker f).map (imageFiltration F hn hm2 j).toSubmodule.subtype =
      (imageFiltration F hn hm2 (j + 1)).toSubmodule := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Subtype.exists,
      exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨hxP, hxker⟩
      have hxS : x ∈ ((twoRowInclusionHom F hm2 (by omega : 2 * j ≤ m)).ker ⊓
          twoRowSpechtFiltration F hm2 j) := ⟨hxker, hxP.2⟩
      rw [ker_twoRowInclusionHom_inf_spechtFiltration F hm2 (by omega : j + 1 ≤ 2)] at hxS
      exact ⟨hxP.1, hxS⟩
    · intro hxP1
      have hsub : twoRowSpechtFiltration F hm2 (j + 1) ≤
          (twoRowInclusionHom F hm2 (by omega : 2 * j ≤ m)).ker ⊓
            twoRowSpechtFiltration F hm2 j := by
        rw [ker_twoRowInclusionHom_inf_spechtFiltration F hm2 (by omega : j + 1 ≤ 2)]
      have hx' := hsub hxP1.2
      exact ⟨⟨hxP1.1, hx'.2⟩, hx'.1⟩
  rw [hrange, ← Submodule.finrank_map_subtype_eq (imageFiltration F hn hm2 j).toSubmodule
    (LinearMap.ker f), hker_eq] at hrn
  exact hrn.symm

/-- Dimension decomposition of $\mathrm{im}(\rho_{n,2})$:
$\dim_F \mathrm{im}(\rho_{n,2}) = \dim_F L^0 + \dim_F L^1 + \dim_F L^2$. -/
theorem finrank_range_oneIntersectionHom_eq_sum (F : Type*) [Field F] {m n : ℕ}
    (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) :
    Module.finrank F (LinearMap.range (oneIntersectionHom F hn hm2).toLinearMap) =
      Module.finrank F (imageQuotientSubrep F hn hm2 (by omega : 0 ≤ 2)).toSubmodule +
        Module.finrank F (imageQuotientSubrep F hn hm2 (by omega : 1 ≤ 2)).toSubmodule +
        Module.finrank F (imageQuotientSubrep F hn hm2 (by omega : 2 ≤ 2)).toSubmodule := by
  have hP0 : (imageFiltration F hn hm2 0).toSubmodule =
      LinearMap.range (oneIntersectionHom F hn hm2).toLinearMap := by
    rw [imageFiltration_def, twoRowSpechtFiltration_zero, inf_top_eq]
    rfl
  rw [← hP0, finrank_imageFiltration_eq_add F hn hm2 (by decide : 0 < 2),
    finrank_imageFiltration_eq_add F hn hm2 (by decide : 1 < 2),
    imageQuotientSubrep_two_eq F hn hm2, add_assoc]

/-- Nonvanishing criterion for $L^j$: if `2 ≤ n` and `(polytabloidCoeff m 2 n 1 j : F) ≠ 0`,
then $L^j = S^{(m-j, j)}$. -/
theorem imageQuotientSubrep_eq_specht_of_coeff_ne_zero (F : Type*) [Field F] {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) {j : ℕ} (hj : j ≤ 2)
    (hcoeff : (polytabloidCoeff m 2 n 1 j : F) ≠ 0) :
    imageQuotientSubrep F hn hm2 hj = twoRowSpechtSubrep F (by omega : 2 * j ≤ m) := by
  have hjm : 2 * j ≤ m := by omega
  apply le_antisymm (imageQuotientSubrep_le_specht F hn hm2 hj)
  change (twoRowSpechtSubrep F hjm).toSubmodule ≤ (imageQuotientSubrep F hn hm2 hj).toSubmodule
  rw [twoRowSpechtSubrep_toSubmodule_eq_span F hjm, Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  obtain ⟨t, rfl⟩ := YoungTableau.twoRowTruncate_surjective (hk := hn) (by omega : j ≤ n) s
  have hmemS : oneIntersectionHom F hn hm2 (twoRowPrefixPolytabloid F hn t j) ∈
      twoRowSpechtFiltration F hm2 j := by
    rw [oneIntersectionHom_def]
    exact lem_maps3_mem_spechtFiltration F hj hn2 hn hm2 t
  have hmemP : oneIntersectionHom F hn hm2 (twoRowPrefixPolytabloid F hn t j) ∈
      imageFiltration F hn hm2 j := ⟨⟨twoRowPrefixPolytabloid F hn t j, rfl⟩, hmemS⟩
  have himg : twoRowInclusionHom F hm2 hjm
      (oneIntersectionHom F hn hm2 (twoRowPrefixPolytabloid F hn t j)) =
      (polytabloidCoeff m 2 n 1 j : F) •
        twoRowPolytabloid F hjm (YoungTableau.twoRowTruncate (by omega : j ≤ n) t) := by
    rw [oneIntersectionHom_def]
    exact lem_maps3_inclusion F hj hn2 hn hm2 hjm t
  have hmemL : (polytabloidCoeff m 2 n 1 j : F) •
      twoRowPolytabloid F hjm (YoungTableau.twoRowTruncate (by omega : j ≤ n) t) ∈
      (imageQuotientSubrep F hn hm2 hj).toSubmodule := by
    rw [imageQuotientSubrep_toSubmodule]
    exact ⟨_, hmemP, himg⟩
  have hsmul := (imageQuotientSubrep F hn hm2 hj).toSubmodule.smul_mem
    (polytabloidCoeff m 2 n 1 j : F)⁻¹ hmemL
  rwa [inv_smul_smul₀ hcoeff] at hsmul

/-- Vanishing criterion for $L^0$: if `((n * (m - n) : ℕ) : F) = 0`, then $L^0 = \bot$. -/
theorem imageQuotientSubrep_zero_eq_bot_of_coeff_eq_zero (F : Type*) [Field F] {m n : ℕ}
    (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) (hcoeff : ((n * (m - n) : ℕ) : F) = 0) :
    imageQuotientSubrep F hn hm2 (by omega : 0 ≤ 2) = ⊥ := by
  have hm0 : 2 * 0 ≤ m := by omega
  have hzero : ∀ v : (permutationModule (R := F) (Nat.Partition.twoRow m n hn)).V,
      twoRowInclusionHom F hm2 hm0 (oneIntersectionHom F hn hm2 v) = 0 := by
    intro v
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | single q r =>
      rw [← mul_one r, ← smul_eq_mul, ← MonoidAlgebra.smul_single, map_smul, map_smul]
      set T := twoRowTabloidEquivFinset m n hn q
      have hq : MonoidAlgebra.single q (1 : F) =
          (twoRowPermutationModuleEquiv F m n hn).toLinearEquiv.symm
            (MonoidAlgebra.single T (1 : F)) := by
        change MonoidAlgebra.single q (1 : F) =
          (twoRowPermutationModuleEquiv F m n hn).symm (MonoidAlgebra.single T (1 : F))
        rw [twoRowPermutationModuleEquiv_symm_single, Equiv.symm_apply_apply]
      rw [hq, lem_maps2_part1 F hn hm2 hm0 T, hcoeff, zero_smul, smul_zero]
  apply Subrepresentation.toSubmodule_injective
  rw [imageQuotientSubrep_toSubmodule, Subrepresentation.toSubmodule_bot, eq_bot_iff]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨v, rfl⟩ := hw.1
  rw [Submodule.mem_bot]
  exact hzero v

/-- Containment criterion for $L^1$: if `((m - 2 * n : ℕ) : F) = 0`, then
$L^1 \le \langle \mathbf{1} \rangle$. -/
theorem imageQuotientSubrep_one_le_allOnes_of_eq (F : Type*) [Field F] {m n : ℕ}
    (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) (hmn : ((m - 2 * n : ℕ) : F) = 0) :
    imageQuotientSubrep F hn hm2 (by omega : 1 ≤ 2) ≤ allOnesSubrep F (by omega : 2 * 1 ≤ m) := by
  change (imageQuotientSubrep F hn hm2 (by omega : 1 ≤ 2)).toSubmodule ≤
    (allOnesSubrep F (by omega : 2 * 1 ≤ m)).toSubmodule
  rw [imageQuotientSubrep_toSubmodule]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨v, rfl⟩ := hw.1
  exact twoRowInclusionHom_two_one_oneIntersectionHom_mem_allOnes_of_eq F hn hm2 (by omega) hmn v

/-- Vanishing criterion for $L^1$: if `(m : F) = 0` and `(n : F) = 0`, then $L^1 = \bot$. -/
theorem imageQuotientSubrep_one_eq_bot_of_dvd (F : Type*) [Field F] {m n : ℕ}
    (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) (hm : (m : F) = 0) (hn0 : (n : F) = 0) :
    imageQuotientSubrep F hn hm2 (by omega : 1 ≤ 2) = ⊥ := by
  apply Subrepresentation.toSubmodule_injective
  rw [imageQuotientSubrep_toSubmodule, Subrepresentation.toSubmodule_bot, eq_bot_iff]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨v, rfl⟩ := hw.1
  rw [Submodule.mem_bot]
  exact twoRowInclusionHom_two_one_oneIntersectionHom_eq_zero_of_dvd F hn hm2 (by omega) hm hn0 v

end ImageFiltration

end Papers.arxiv_2205_04660
