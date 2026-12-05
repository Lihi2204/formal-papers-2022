module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chungan Ji, Dasheng Wei, "On the number of
   certain Galois extensions of local fields", arXiv:2207.06575,
   https://arxiv.org/abs/2207.06575. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Mathlib.GroupTheory.Subgroup.Center
public import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Basic
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Order.Fin.SuccAboveOrderIso
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.GroupTheory.Perm.FinFour.Alternating
import TauCeti.GroupTheory.Perm.FinFour.Matching
import TauCeti.GroupTheory.Perm.FinThree.Alternating
import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.GroupTheory.Perm.FinThree.Subgroup
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Classification
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Cyclic
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Dihedral
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.KleinFour
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Order
import TauCeti.GroupTheory.SpecificGroups.KleinFour

/-!
# Finite group and subgroup structure for Galois extensions of local fields

This module develops the finite group theory needed for the enumeration of `S₃`-, `A₄`-, and
`S₄`-extensions of `p`-adic local fields:

* non-solvability of `Aₙ` and `Sₙ` for `n ≥ 5`,
* counts and characterizations of index-`n` subgroups with trivial normal core in abelian groups
  of order `n`, `S₃`, `D₈` (`DihedralGroup 4`), `A₄`, and `S₄`,
* identifications of the degree-`3` and degree-`4` transitive permutation reference groups
  `3T1`–`3T2` and `4T1`–`4T5` and pairwise non-isomorphism of the resulting Galois group classes,
* structural lemmas on normal `p`-subgroups, derived subgroups, normal order-`2` and order-`4`
  subgroups, index-`2` and index-`3` subgroups, and quotients of `S₃`, `D₈`, `A₄`, and `S₄`.

## Main declarations

* `Papers.«arxiv-2207.06575».not_isSolvable_alternatingGroup_fin_of_five_le`,
  `Papers.«arxiv-2207.06575».not_isSolvable_perm_fin_of_five_le`: non-solvability for `n ≥ 5`.
* `Papers.«arxiv-2207.06575».coreFreeSubgroupsOfIndex`: the set of index-`n` subgroups with
  trivial normal core, with exact cardinality formulas for order-`n` groups (`1`), `S₃` (`3`),
  `D₈` (`4`), `A₄` (`4`), and `S₄` (`4`), and transport along group isomorphisms.
* `Papers.«arxiv-2207.06575».referenceSubgroup_three_zero_mulEquiv_zmod`,
  `Papers.«arxiv-2207.06575».referenceSubgroup_three_one_mulEquiv`,
  `Papers.«arxiv-2207.06575».referenceSubgroup_four_two_mulEquiv_dihedralFour`,
  `Papers.«arxiv-2207.06575».not_isMulCommutative_dihedralFour`,
  `Papers.«arxiv-2207.06575».transitive_perm_three_cases`,
  `Papers.«arxiv-2207.06575».transitive_perm_four_cases`: transitive group identifications and
  disjoint class decompositions.
* `Papers.«arxiv-2207.06575».eq_bot_of_normal_isPGroup_permFour`,
  `Papers.«arxiv-2207.06575».eq_bot_of_normal_isPGroup_alternatingFour`,
  `Papers.«arxiv-2207.06575».not_exists_normal_isCyclic_isMulCommutative_quotient_permFour`,
  `Papers.«arxiv-2207.06575».not_exists_normal_isCyclic_isMulCommutative_quotient_alternatingFour`:
  non-existence of `S₄`- and `A₄`-quotients of tame local Galois groups when `p ≥ 3`.
* `Papers.«arxiv-2207.06575».existsUnique_index_eq_three_alternatingFour`,
  `Papers.«arxiv-2207.06575».existsUnique_normal_card_eq_four_permFour`,
  `Papers.«arxiv-2207.06575».permFourQuotientKleinFourMulEquivPermThree`,
  `Papers.«arxiv-2207.06575».ne_card_two_of_normal_permThree`: structural lemmas for `A₄`, `S₄`,
  and `S₃`.
* `Papers.«arxiv-2207.06575».center_dihedralFour_eq_zpowers`,
  `Papers.«arxiv-2207.06575».existsUnique_normal_card_eq_two_dihedralFour`,
  `Papers.«arxiv-2207.06575».existsUnique_isCyclic_card_eq_four_dihedralFour`,
  `Papers.«arxiv-2207.06575».ncard_index_eq_two_subgroups_dihedralFour`,
  `Papers.«arxiv-2207.06575».isKleinFour_dihedralFour_quotient_center`: subgroup and quotient
  structure of `D₈`.

## Source correspondence

Supports Lemma 1 (non-solvability for `n ≥ 5`), Lemma 3 (degree-`3` and degree-`4` Galois
closure fibers via `coreFreeSubgroupsOfIndex` and `TransitiveGroupLabel`), Section 3, and the
pure finite-group inputs of Section 4 (Propositions 4.1, 4.2, 4.3, and the Remark after
Proposition 4.3) in `main.tex` (`arXiv:2207.06575v1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_06575

open Equiv Equiv.Perm
open scoped commutatorElement

/-! ### Shared private helpers -/

private theorem exists_zpowers_eq_of_card_eq_prime {G : Type*} [Group G] {H : Subgroup G}
    {p : ℕ} (hp : p.Prime) (hH : Nat.card H = p) :
    ∃ g : G, g ≠ 1 ∧ orderOf g = p ∧ g ^ p = 1 ∧ Subgroup.zpowers g = H := by
  have _ : Finite H := Nat.finite_of_card_ne_zero (hH ▸ hp.ne_zero)
  have hne : H ≠ ⊥ := fun hbot => by rw [hbot, Subgroup.card_bot] at hH; exact hp.ne_one hH.symm
  obtain ⟨⟨g, hgH⟩, hg1⟩ := (Subgroup.ne_bot_iff_exists_ne_one (H := H)).mp hne
  have hg1' : g ≠ 1 := fun h => hg1 (Subtype.ext h)
  have hord : orderOf g = p := by
    have hdvd := Subgroup.orderOf_dvd_natCard H hgH
    rw [hH] at hdvd
    exact (Nat.dvd_prime hp).mp hdvd |>.resolve_left (orderOf_eq_one_iff.not.mpr hg1')
  have hpow : g ^ p = 1 := by rw [← hord, pow_orderOf_eq_one]
  exact ⟨g, hg1', hord, hpow, Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hgH)
    (by rw [Nat.card_zpowers, hord, hH])⟩

private theorem normal_card_two_le_center {G : Type*} [Group G] (N : Subgroup G)
    [hnorm : N.Normal] (hN : Nat.card N = 2) : N ≤ Subgroup.center G := by
  have _ : Finite N := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype N := Fintype.ofFinite N
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro g
  by_cases hx1 : x = 1
  · simp [hx1]
  have hinv : g * x * g⁻¹ ∈ N := hnorm.conj_mem x hx g
  have hne : g * x * g⁻¹ ≠ 1 := fun heq => hx1 <| by
    simpa [mul_assoc] using congrArg (fun z => g⁻¹ * z * g) heq
  have hmem2 : ∀ y ∈ N, y = 1 ∨ y = x := by
    intro y hy
    by_contra hnot
    push Not at hnot
    have hcard3 : 3 ≤ Nat.card N := by
      have hinj : Function.Injective (fun t : Fin 3 =>
          match t with
          | 0 => (1 : N)
          | 1 => ⟨x, hx⟩
          | 2 => ⟨y, hy⟩) := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [Subtype.ext_iff]
      simpa [Nat.card_fin] using Fintype.card_le_of_injective _ hinj
    omega
  rcases hmem2 (g * x * g⁻¹) hinv with h1 | h2
  · exact absurd h1 hne
  · calc g * x = g * x * g⁻¹ * g := by simp [mul_assoc]
      _ = x * g := by rw [h2]

private theorem mem_zpowers_orderOf_three_cases {G : Type*} [Group G] {g y : G}
    (hord : orderOf g = 3) (hy : y ∈ Subgroup.zpowers g) : y = 1 ∨ y = g ∨ y = g ^ 2 := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy
  have hz : g ^ k = g ^ (k % 3 : ℤ) := by
    rw [zpow_eq_zpow_iff_modEq, hord]
    exact (Int.mod_modEq k 3).symm
  rw [← hk, hz]
  have hmod : (k % 3 : ℤ) = 0 ∨ (k % 3 : ℤ) = 1 ∨ (k % 3 : ℤ) = 2 := by omega
  rcases hmod with hm | hm | hm
  · left; rw [hm, zpow_zero]
  · right; left; rw [hm, zpow_one]
  · right; right; rw [hm, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]

/-! ### Non-solvability of `Aₙ` and `Sₙ` for `n ≥ 5` -/

/-- For `n ≥ 5`, the alternating group on `n` letters is not solvable. -/
theorem not_isSolvable_alternatingGroup_fin_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    ¬ Group.IsSolvable (alternatingGroup (Fin n)) := by
  have hn' : 5 ≤ Nat.card (Fin n) := by simpa using hn
  have _ : IsSimpleGroup (alternatingGroup (Fin n)) := alternatingGroup.isSimpleGroup hn'
  intro hsolv
  have hcomm : IsMulCommutative (alternatingGroup (Fin n)) :=
    ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hsolv⟩⟩
  have hle : Nat.card (Fin n) ≤ 3 := alternatingGroup.isMulCommutative_iff_card_le_three.mp hcomm
  omega

/-- For `n ≥ 5`, the symmetric group on `n` letters is not solvable. -/
theorem not_isSolvable_perm_fin_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    ¬ Group.IsSolvable (Equiv.Perm (Fin n)) := fun _ =>
  not_isSolvable_alternatingGroup_fin_of_five_le hn
    (Group.isSolvable_of_isSolvable_injective (alternatingGroup (Fin n)).subtype_injective)

/-! ### Core-free subgroups of prescribed index -/

/-- The set of index-`n` subgroups of `G` whose normal core is trivial. Under the Galois
correspondence for a finite Galois extension `K / F` with group `G`, these correspond to
degree-`n` intermediate extensions `L / F` whose Galois closure is `K`. -/
@[expose] def coreFreeSubgroupsOfIndex (G : Type*) [Group G] (n : ℕ) : Set (Subgroup G) :=
  {H : Subgroup G | H.index = n ∧ H.normalCore = ⊥}

/-- Definitional unfolding of `coreFreeSubgroupsOfIndex`. -/
theorem coreFreeSubgroupsOfIndex_def (G : Type*) [Group G] (n : ℕ) :
    coreFreeSubgroupsOfIndex G n = {H : Subgroup G | H.index = n ∧ H.normalCore = ⊥} :=
  rfl

/-- Membership in `coreFreeSubgroupsOfIndex`. -/
@[simp]
theorem mem_coreFreeSubgroupsOfIndex_iff {G : Type*} [Group G] {n : ℕ} {H : Subgroup G} :
    H ∈ coreFreeSubgroupsOfIndex G n ↔ H.index = n ∧ H.normalCore = ⊥ :=
  Iff.rfl

/-- If `Nat.card G ≠ n`, every subgroup in `coreFreeSubgroupsOfIndex G n` is non-normal. -/
theorem not_normal_of_mem_coreFreeSubgroupsOfIndex {G : Type*} [Group G] {n : ℕ} {H : Subgroup G}
    (hH : H ∈ coreFreeSubgroupsOfIndex G n) (hne : Nat.card G ≠ n) : ¬ H.Normal := by
  intro _
  have hbot : H = ⊥ := by rw [← Subgroup.normalCore_eq_self H]; exact hH.2
  have hcard : Nat.card G = n := by rw [← Subgroup.index_bot (G := G), ← hbot, hH.1]
  exact hne hcard

/-- The normal core of the image of a subgroup under a group isomorphism is the image of its
normal core. -/
@[scoped simp]
theorem normalCore_map_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (K : Subgroup G) :
    (K.map (e : G →* H)).normalCore = K.normalCore.map (e : G →* H) := by
  ext x
  simp only [Subgroup.normalCore_eq_iInf_comap_conj, Subgroup.mem_iInf, Subgroup.mem_comap,
    Subgroup.mem_map]
  constructor
  · intro hx
    refine ⟨e.symm x, fun b => ?_, e.apply_symm_apply x⟩
    obtain ⟨w, hw, hwe⟩ := hx (e b)
    change (e : G →* H) w = MulAut.conj (e b) x at hwe
    change MulAut.conj b (e.symm x) ∈ K
    have hconj : e (MulAut.conj b (e.symm x)) = e w := by
      simpa [MulAut.conj_apply, map_mul, map_inv] using hwe.symm
    rwa [e.injective hconj]
  · rintro ⟨a, ha, rfl⟩ y
    refine ⟨MulAut.conj (e.symm y) a, ha (e.symm y), ?_⟩
    simp [MulAut.conj_apply, map_mul, map_inv]

/-- Transport of `coreFreeSubgroupsOfIndex` along a group isomorphism preserves set
cardinality. -/
theorem ncard_coreFreeSubgroupsOfIndex_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (n : ℕ) : (coreFreeSubgroupsOfIndex G n).ncard = (coreFreeSubgroupsOfIndex H n).ncard := by
  refine Set.ncard_congr (fun K _ => K.map (e : G →* H)) ?_ ?_ ?_
  · rintro K ⟨hidx, hcore⟩
    exact ⟨by rw [Subgroup.index_map_equiv, hidx],
      by rw [normalCore_map_equiv, hcore, Subgroup.map_bot]⟩
  · intro K₁ K₂ _ _ hmap
    have h := congrArg (Subgroup.map (e.symm : H →* G)) hmap
    simpa [Subgroup.map_map, ← MulEquiv.toMonoidHom_trans] using h
  · rintro L ⟨hidx, hcore⟩
    refine ⟨L.map (e.symm : H →* G), ⟨?_, ?_⟩, ?_⟩
    · rw [Subgroup.index_map_equiv, hidx]
    · rw [normalCore_map_equiv, hcore, Subgroup.map_bot]
    · simp [Subgroup.map_map, ← MulEquiv.toMonoidHom_trans]

/-- In a finite group of order `n`, the trivial subgroup is the unique member of
`coreFreeSubgroupsOfIndex G n`. -/
theorem coreFreeSubgroupsOfIndex_of_card_eq {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hG : Nat.card G = n) : coreFreeSubgroupsOfIndex G n = {⊥} := by
  ext H
  simp only [mem_coreFreeSubgroupsOfIndex_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hidx, _⟩
    have hmul := H.index_mul_card
    rw [hidx, hG] at hmul
    have hpos : 0 < n := hG ▸ Nat.card_pos
    exact Subgroup.card_eq_one.mp (by nlinarith)
  · rintro rfl
    exact ⟨Subgroup.index_bot.trans hG, Subgroup.normalCore_eq_self ⊥⟩

/-- In a finite group of order `n`, `coreFreeSubgroupsOfIndex G n` has cardinality `1`. -/
theorem ncard_coreFreeSubgroupsOfIndex_of_card_eq {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hG : Nat.card G = n) : (coreFreeSubgroupsOfIndex G n).ncard = 1 := by
  rw [coreFreeSubgroupsOfIndex_of_card_eq hG, Set.ncard_singleton]

/-- In a finite commutative group, `coreFreeSubgroupsOfIndex G n` is `{⊥}` if `Nat.card G = n`
and empty otherwise. -/
theorem coreFreeSubgroupsOfIndex_of_isMulCommutative {G : Type*} [Group G] [IsMulCommutative G]
    [Finite G] (n : ℕ) :
    coreFreeSubgroupsOfIndex G n = if Nat.card G = n then {⊥} else ∅ := by
  split_ifs with h
  · exact coreFreeSubgroupsOfIndex_of_card_eq h
  · ext H
    simp only [mem_coreFreeSubgroupsOfIndex_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hidx hcore
    have _ : H.Normal := Subgroup.normal_of_isMulCommutative H
    rw [Subgroup.normalCore_eq_self] at hcore
    rw [hcore, Subgroup.index_bot] at hidx
    exact h hidx

/-- In a finite commutative group, `coreFreeSubgroupsOfIndex G n` has cardinality `1` if
`Nat.card G = n` and `0` otherwise. -/
theorem ncard_coreFreeSubgroupsOfIndex_of_isMulCommutative {G : Type*} [Group G]
    [IsMulCommutative G] [Finite G] (n : ℕ) :
    (coreFreeSubgroupsOfIndex G n).ncard = if Nat.card G = n then 1 else 0 := by
  rw [coreFreeSubgroupsOfIndex_of_isMulCommutative]
  split_ifs <;> simp

/-- In `alternatingGroup (Fin 3)`, the unique subgroup of index `3` with trivial normal core is
`⊥`. -/
theorem coreFreeSubgroupsOfIndex_alternatingGroup_three :
    coreFreeSubgroupsOfIndex (alternatingGroup (Fin 3)) 3 = {⊥} :=
  coreFreeSubgroupsOfIndex_of_card_eq TauCeti.card_alternatingGroup_fin_three

/-- In `alternatingGroup (Fin 3)`, `coreFreeSubgroupsOfIndex (alternatingGroup (Fin 3)) 3` has
cardinality `1`. -/
theorem ncard_coreFreeSubgroupsOfIndex_alternatingGroup_three :
    (coreFreeSubgroupsOfIndex (alternatingGroup (Fin 3)) 3).ncard = 1 :=
  ncard_coreFreeSubgroupsOfIndex_of_card_eq TauCeti.card_alternatingGroup_fin_three

/-! #### Core-free index-3 subgroups of `S₃` -/

private theorem card_perm_three : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Nat.card_perm, Nat.card_fin]; rfl

private theorem normalCore_stabilizer_perm_three (a : Fin 3) :
    (MulAction.stabilizer (Equiv.Perm (Fin 3)) a).normalCore = ⊥ := by
  rw [eq_bot_iff]
  intro σ hσ
  have hle := Subgroup.normalCore_le (MulAction.stabilizer (Equiv.Perm (Fin 3)) a)
  have hcard_dvd := Subgroup.card_dvd_of_le hle
  rw [TauCeti.card_stabilizer_perm_fin_three] at hcard_dvd
  rcases (Nat.dvd_prime Nat.prime_two).mp hcard_dvd with h1 | h2
  · rw [Subgroup.card_eq_one.mp h1] at hσ; exact hσ
  · exact (TauCeti.not_normal_stabilizer_perm_fin_three a ((Subgroup.eq_of_le_of_card_ge hle
      (by rw [h2, TauCeti.card_stabilizer_perm_fin_three])) ▸
        Subgroup.normalCore_normal _)).elim

private theorem index_stabilizer_perm_three (a : Fin 3) :
    (MulAction.stabilizer (Equiv.Perm (Fin 3)) a).index = 3 := by
  have h := (MulAction.stabilizer (Equiv.Perm (Fin 3)) a).index_mul_card
  rw [TauCeti.card_stabilizer_perm_fin_three, card_perm_three] at h
  omega

private theorem stabilizer_perm_three_injective :
    Function.Injective (fun a : Fin 3 => MulAction.stabilizer (Equiv.Perm (Fin 3)) a) := by
  intro a b hab
  dsimp only at hab
  have hmem : Equiv.swap (a + 1) (a + 2) ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) b := by
    rw [← hab, TauCeti.mem_stabilizer_perm_fin_three_iff]; exact Or.inr rfl
  rw [TauCeti.mem_stabilizer_perm_fin_three_iff] at hmem
  have hkey : ∀ x y : Fin 3, (Equiv.swap (x + 1) (x + 2) = 1 ∨
      Equiv.swap (x + 1) (x + 2) = Equiv.swap (y + 1) (y + 2)) → x = y := by decide
  exact hkey a b hmem

/-- The index-`3` subgroups of `Equiv.Perm (Fin 3)` with trivial normal core are precisely the
three point stabilizers. -/
theorem coreFreeSubgroupsOfIndex_perm_three :
    coreFreeSubgroupsOfIndex (Equiv.Perm (Fin 3)) 3 =
      Set.range (fun a : Fin 3 => MulAction.stabilizer (Equiv.Perm (Fin 3)) a) := by
  ext H
  simp only [mem_coreFreeSubgroupsOfIndex_iff, Set.mem_range]
  constructor
  · rintro ⟨hidx, _⟩
    rcases Subgroup.fin_three_cases H with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Subgroup.index_bot, card_perm_three] at hidx; omega
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · simp only [alternatingGroup.index_eq_two] at hidx; omega
    · simp only [Subgroup.index_top] at hidx; omega
  · rintro ⟨a, rfl⟩
    exact ⟨index_stabilizer_perm_three a, normalCore_stabilizer_perm_three a⟩

/-- `Equiv.Perm (Fin 3)` has exactly `3` subgroups in `coreFreeSubgroupsOfIndex _ 3`. -/
theorem ncard_coreFreeSubgroupsOfIndex_perm_three :
    (coreFreeSubgroupsOfIndex (Equiv.Perm (Fin 3)) 3).ncard = 3 := by
  rw [coreFreeSubgroupsOfIndex_perm_three,
    Set.ncard_range_of_injective stabilizer_perm_three_injective]
  simp

/-- Any subgroup of `Equiv.Perm (Fin 3)` in `coreFreeSubgroupsOfIndex _ 3` has order `2` and is
non-normal. -/
theorem card_eq_two_and_not_normal_of_mem_coreFreeSubgroupsOfIndex_perm_three
    {H : Subgroup (Equiv.Perm (Fin 3))}
    (hH : H ∈ coreFreeSubgroupsOfIndex (Equiv.Perm (Fin 3)) 3) :
    Nat.card H = 2 ∧ ¬ H.Normal := by
  have hmul := H.index_mul_card
  rw [hH.1, card_perm_three] at hmul
  exact ⟨by omega, not_normal_of_mem_coreFreeSubgroupsOfIndex hH (by rw [card_perm_three]; decide)⟩

/-- Any group isomorphic to `Equiv.Perm (Fin 3)` has `3` core-free subgroups of index `3`. -/
theorem ncard_coreFreeSubgroupsOfIndex_of_mulEquiv_perm_three {G : Type*} [Group G]
    (e : G ≃* Equiv.Perm (Fin 3)) : (coreFreeSubgroupsOfIndex G 3).ncard = 3 := by
  rw [ncard_coreFreeSubgroupsOfIndex_congr e 3, ncard_coreFreeSubgroupsOfIndex_perm_three]

/-! #### Core-free index-4 subgroups of `D₈` (`DihedralGroup 4`) -/

private theorem involutions_dihedralFour (g : DihedralGroup 4) (hg1 : g ≠ 1) (hg2 : g ^ 2 = 1) :
    g = DihedralGroup.r 2 ∨ ∃ i : ZMod 4, g = DihedralGroup.sr i := by
  cases g with
  | r j =>
    left
    have hkey : ∀ x : ZMod 4, DihedralGroup.r x ≠ 1 → DihedralGroup.r x ^ 2 = 1 → x = 2 := by
      decide
    exact congrArg DihedralGroup.r (hkey j hg1 hg2)
  | sr i => exact Or.inr ⟨i, rfl⟩

private theorem zpowers_sr_ne_normal (i : ZMod 4) :
    ¬ (Subgroup.zpowers (DihedralGroup.sr i)).Normal := by
  intro hnorm
  have hmem := hnorm.conj_mem (DihedralGroup.sr i) (Subgroup.mem_zpowers _) (DihedralGroup.r 1)
  rw [TauCeti.mem_zpowers_dihedralSr_iff] at hmem
  have hcalc : DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr i *
      (DihedralGroup.r (1 : ZMod 4))⁻¹ = DihedralGroup.sr (i - 2) := by
    simp only [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
    exact congrArg DihedralGroup.sr (by ring)
  rw [hcalc] at hmem
  rcases hmem with h1 | h2
  · exact TauCeti.dihedralSr_ne_one (i - 2) h1
  · have hkey : ∀ x : ZMod 4, x - 2 = x → False := by decide
    exact hkey i (DihedralGroup.sr.inj h2)

private theorem normalCore_zpowers_sr (i : ZMod 4) :
    (Subgroup.zpowers (DihedralGroup.sr i)).normalCore = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  have hmem := Subgroup.normalCore_le _ hg
  rw [TauCeti.mem_zpowers_dihedralSr_iff] at hmem
  rcases hmem with rfl | rfl
  · exact Subgroup.one_mem _
  · exfalso
    have hle : Subgroup.zpowers (DihedralGroup.sr i) ≤
        (Subgroup.zpowers (DihedralGroup.sr i)).normalCore := Subgroup.zpowers_le.mpr hg
    exact zpowers_sr_ne_normal i
      (le_antisymm (Subgroup.normalCore_le _) hle ▸ Subgroup.normalCore_normal _)

private theorem index_zpowers_sr (i : ZMod 4) :
    (Subgroup.zpowers (DihedralGroup.sr i)).index = 4 := by
  have h := (Subgroup.zpowers (DihedralGroup.sr i)).index_mul_card
  rw [Nat.card_zpowers, DihedralGroup.orderOf_sr, DihedralGroup.nat_card] at h
  omega

private theorem zpowers_sr_injective :
    Function.Injective (fun i : ZMod 4 => Subgroup.zpowers (DihedralGroup.sr i)) := by
  intro i j hij
  dsimp only at hij
  have hmem : DihedralGroup.sr i ∈ Subgroup.zpowers (DihedralGroup.sr j) := by
    rw [← hij]; exact Subgroup.mem_zpowers _
  rw [TauCeti.mem_zpowers_dihedralSr_iff] at hmem
  rcases hmem with h1 | h2
  · exact absurd h1 (TauCeti.dihedralSr_ne_one i)
  · exact DihedralGroup.sr.inj h2

/-- The index-`4` subgroups of `DihedralGroup 4` with trivial normal core are precisely the four
reflection subgroups `⟨sr i⟩`. -/
theorem coreFreeSubgroupsOfIndex_dihedralFour :
    coreFreeSubgroupsOfIndex (DihedralGroup 4) 4 =
      Set.range (fun i : ZMod 4 => Subgroup.zpowers (DihedralGroup.sr i)) := by
  ext H
  simp only [mem_coreFreeSubgroupsOfIndex_iff, Set.mem_range]
  constructor
  · rintro ⟨hidx, hcore⟩
    have hmul := H.index_mul_card
    rw [hidx, DihedralGroup.nat_card] at hmul
    have hcard : Nat.card H = 2 := by omega
    obtain ⟨g, hg1, _, hsq, hHz⟩ := exists_zpowers_eq_of_card_eq_prime Nat.prime_two hcard
    rcases involutions_dihedralFour g hg1 hsq with rfl | ⟨i, rfl⟩
    · exfalso
      have hr2_center : DihedralGroup.r (2 : ZMod 4) ∈ Subgroup.center (DihedralGroup 4) := by
        rw [DihedralGroup.center_eq_closure_of_even_ne_two (by decide) (by decide)]
        exact Subgroup.mem_zpowers _
      have _ : H.Normal := by
        rw [← hHz]; exact Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hr2_center)
      rw [Subgroup.normalCore_eq_self] at hcore
      rw [hcore, Subgroup.card_bot] at hcard; omega
    · exact ⟨i, hHz⟩
  · rintro ⟨i, rfl⟩
    exact ⟨index_zpowers_sr i, normalCore_zpowers_sr i⟩

/-- `DihedralGroup 4` has exactly `4` subgroups in `coreFreeSubgroupsOfIndex _ 4`. -/
theorem ncard_coreFreeSubgroupsOfIndex_dihedralFour :
    (coreFreeSubgroupsOfIndex (DihedralGroup 4) 4).ncard = 4 := by
  rw [coreFreeSubgroupsOfIndex_dihedralFour, Set.ncard_range_of_injective zpowers_sr_injective]
  simp

/-- Any subgroup of `DihedralGroup 4` in `coreFreeSubgroupsOfIndex _ 4` has order `2` and is
non-normal. -/
theorem card_eq_two_and_not_normal_of_mem_coreFreeSubgroupsOfIndex_dihedralFour
    {H : Subgroup (DihedralGroup 4)}
    (hH : H ∈ coreFreeSubgroupsOfIndex (DihedralGroup 4) 4) :
    Nat.card H = 2 ∧ ¬ H.Normal := by
  have hmul := H.index_mul_card
  rw [hH.1, DihedralGroup.nat_card] at hmul
  exact ⟨by omega,
    not_normal_of_mem_coreFreeSubgroupsOfIndex hH (by rw [DihedralGroup.nat_card]; decide)⟩

/-- Any group isomorphic to `DihedralGroup 4` has `4` core-free subgroups of index `4`. -/
theorem ncard_coreFreeSubgroupsOfIndex_of_mulEquiv_dihedralFour {G : Type*} [Group G]
    (e : G ≃* DihedralGroup 4) : (coreFreeSubgroupsOfIndex G 4).ncard = 4 := by
  rw [ncard_coreFreeSubgroupsOfIndex_congr e 4, ncard_coreFreeSubgroupsOfIndex_dihedralFour]

/-! #### Core-free index-4 subgroups of `A₄` (`alternatingGroup (Fin 4)`) -/

private theorem card_alternatingFour : Nat.card (alternatingGroup (Fin 4)) = 12 :=
  alternatingGroup.card_of_card_eq_four (by simp)

private theorem index_stabilizer_alternatingFour (a : Fin 4) :
    (MulAction.stabilizer (alternatingGroup (Fin 4)) a).index = 4 := by
  have _ : MulAction.IsPretransitive (alternatingGroup (Fin 4)) (Fin 4) :=
    alternatingGroup.isPretransitive_of_three_le_card (Fin 4) (by simp)
  rw [MulAction.index_stabilizer_of_transitive]
  simp

private theorem card_stabilizer_alternatingFour (a : Fin 4) :
    Nat.card (MulAction.stabilizer (alternatingGroup (Fin 4)) a) = 3 := by
  have h := (MulAction.stabilizer (alternatingGroup (Fin 4)) a).index_mul_card
  rw [index_stabilizer_alternatingFour a, card_alternatingFour] at h
  omega

private theorem normalCore_stabilizer_eq_bot_of_isPretransitive {G α : Type*} [Group G]
    [MulAction G α] [FaithfulSMul G α] [MulAction.IsPretransitive G α] (a : α) :
    (MulAction.stabilizer G a).normalCore = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  apply eq_of_smul_eq_smul (α := α)
  intro x
  obtain ⟨t, ht⟩ := MulAction.exists_smul_eq G a x
  rw [Subgroup.normalCore_eq_iInf_comap_conj, Subgroup.mem_iInf] at hg
  have hmem := hg t⁻¹
  change (MulAut.conj t⁻¹ g) • a = a at hmem
  rw [MulAut.conj_apply, inv_inv] at hmem
  calc g • x = g • (t • a) := by rw [ht]
    _ = t • ((t⁻¹ * g * t) • a) := by simp [mul_smul]
    _ = t • a := congrArg (t • ·) hmem
    _ = x := ht
    _ = 1 • x := (one_smul G x).symm

private theorem stabilizer_alternatingFour_injective :
    Function.Injective
      (fun a : Fin 4 => MulAction.stabilizer (alternatingGroup (Fin 4)) a) := by
  intro a b hab
  dsimp only at hab
  by_contra hne
  have hex : ∀ x y : Fin 4, x ≠ y →
      ∃ g : alternatingGroup (Fin 4), g • x = x ∧ g • y ≠ y := by decide
  obtain ⟨g, hga, hgb⟩ := hex a b hne
  exact hgb (MulAction.mem_stabilizer_iff.mp (hab ▸ MulAction.mem_stabilizer_iff.mpr hga))

/-- The index-`4` subgroups of `alternatingGroup (Fin 4)` with trivial normal core are precisely
the four point stabilizers. -/
theorem coreFreeSubgroupsOfIndex_alternatingFour :
    coreFreeSubgroupsOfIndex (alternatingGroup (Fin 4)) 4 =
      Set.range (fun a : Fin 4 => MulAction.stabilizer (alternatingGroup (Fin 4)) a) := by
  have _ : MulAction.IsPretransitive (alternatingGroup (Fin 4)) (Fin 4) :=
    alternatingGroup.isPretransitive_of_three_le_card (Fin 4) (by simp)
  ext H
  simp only [mem_coreFreeSubgroupsOfIndex_iff, Set.mem_range]
  constructor
  · rintro ⟨hidx, _⟩
    have hmul := H.index_mul_card
    rw [hidx, card_alternatingFour] at hmul
    have hcard : Nat.card H = 3 := by omega
    obtain ⟨g, hg1, _, hcube, hHz⟩ := exists_zpowers_eq_of_card_eq_prime Nat.prime_three hcard
    have hfix : ∀ x : alternatingGroup (Fin 4), x ≠ 1 → x ^ 3 = 1 →
        ∃ a : Fin 4, x • a = a := by decide
    obtain ⟨a, ha⟩ := hfix g hg1 hcube
    have hle : H ≤ MulAction.stabilizer (alternatingGroup (Fin 4)) a := by
      rw [← hHz, Subgroup.zpowers_le]; exact MulAction.mem_stabilizer_iff.mpr ha
    exact ⟨a, (Subgroup.eq_of_le_of_card_ge hle
      (by rw [hcard, card_stabilizer_alternatingFour])).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨index_stabilizer_alternatingFour a,
      normalCore_stabilizer_eq_bot_of_isPretransitive a⟩

/-- `alternatingGroup (Fin 4)` has exactly `4` subgroups in `coreFreeSubgroupsOfIndex _ 4`. -/
theorem ncard_coreFreeSubgroupsOfIndex_alternatingFour :
    (coreFreeSubgroupsOfIndex (alternatingGroup (Fin 4)) 4).ncard = 4 := by
  rw [coreFreeSubgroupsOfIndex_alternatingFour,
    Set.ncard_range_of_injective stabilizer_alternatingFour_injective]
  simp

/-- Any subgroup of `alternatingGroup (Fin 4)` in `coreFreeSubgroupsOfIndex _ 4` has order `3`
and is non-normal. -/
theorem card_eq_three_and_not_normal_of_mem_coreFreeSubgroupsOfIndex_alternatingFour
    {H : Subgroup (alternatingGroup (Fin 4))}
    (hH : H ∈ coreFreeSubgroupsOfIndex (alternatingGroup (Fin 4)) 4) :
    Nat.card H = 3 ∧ ¬ H.Normal := by
  have hmul := H.index_mul_card
  rw [hH.1, card_alternatingFour] at hmul
  exact ⟨by omega,
    not_normal_of_mem_coreFreeSubgroupsOfIndex hH (by rw [card_alternatingFour]; decide)⟩

/-- Any group isomorphic to `alternatingGroup (Fin 4)` has `4` core-free subgroups of
index `4`. -/
theorem ncard_coreFreeSubgroupsOfIndex_of_mulEquiv_alternatingFour {G : Type*} [Group G]
    (e : G ≃* alternatingGroup (Fin 4)) : (coreFreeSubgroupsOfIndex G 4).ncard = 4 := by
  rw [ncard_coreFreeSubgroupsOfIndex_congr e 4, ncard_coreFreeSubgroupsOfIndex_alternatingFour]

/-! #### Core-free index-4 subgroups of `S₄` (`Equiv.Perm (Fin 4)`) -/

private theorem card_perm_four : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
  rw [Nat.card_perm, Nat.card_fin]; rfl

private theorem range_ofSubtype_compl_singleton (a : Fin 4) :
    (Equiv.Perm.ofSubtype (p := (· ∈ ({a}ᶜ : Finset (Fin 4))))).range =
      MulAction.stabilizer (Equiv.Perm (Fin 4)) a := by
  ext σ
  rw [Equiv.Perm.mem_range_ofSubtype_iff, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def,
    Set.subset_def]
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Equiv.Perm.mem_support, Finset.mem_compl,
    Finset.mem_singleton]
  exact ⟨fun h => by by_contra hne; exact h a hne rfl,
    fun h x hx hxa => by subst hxa; exact hx h⟩

/-- Each point stabilizer in `Equiv.Perm (Fin 4)` is isomorphic to `Equiv.Perm (Fin 3)`. -/
noncomputable def stabilizerPermFourMulEquivPermThree (a : Fin 4) :
    MulAction.stabilizer (Equiv.Perm (Fin 4)) a ≃* Equiv.Perm (Fin 3) :=
  let e₁ : Equiv.Perm (Fin 3) ≃* Equiv.Perm ({a}ᶜ : Finset (Fin 4)) :=
    (Fin.succAboveOrderIso a).toEquiv.permCongrHom
  let e₂ : Equiv.Perm ({a}ᶜ : Finset (Fin 4)) ≃*
      ↥(Equiv.Perm.ofSubtype (p := (· ∈ ({a}ᶜ : Finset (Fin 4))))).range :=
    MonoidHom.ofInjective Equiv.Perm.ofSubtype_injective
  let e₃ := MulEquiv.subgroupCongr (range_ofSubtype_compl_singleton a)
  (e₁.trans (e₂.trans e₃)).symm

private theorem index_stabilizer_permFour (a : Fin 4) :
    (MulAction.stabilizer (Equiv.Perm (Fin 4)) a).index = 4 := by
  rw [MulAction.index_stabilizer_of_transitive]; simp

private theorem card_stabilizer_permFour (a : Fin 4) :
    Nat.card (MulAction.stabilizer (Equiv.Perm (Fin 4)) a) = 6 := by
  have h := (MulAction.stabilizer (Equiv.Perm (Fin 4)) a).index_mul_card
  rw [index_stabilizer_permFour a, card_perm_four] at h
  omega

private theorem stabilizer_permFour_injective :
    Function.Injective (fun a : Fin 4 => MulAction.stabilizer (Equiv.Perm (Fin 4)) a) := by
  intro a b hab
  dsimp only at hab
  by_contra hne
  have hex : ∀ x y : Fin 4, x ≠ y → ∃ g : Equiv.Perm (Fin 4), g x = x ∧ g y ≠ y := by decide
  obtain ⟨g, hga, hgb⟩ := hex a b hne
  exact hgb (MulAction.mem_stabilizer_iff.mp (hab ▸ MulAction.mem_stabilizer_iff.mpr hga))

private theorem eq_stabilizer_of_card_eq_six_permFour (H : Subgroup (Equiv.Perm (Fin 4)))
    (hcard : Nat.card H = 6) : ∃ a : Fin 4, H = MulAction.stabilizer (Equiv.Perm (Fin 4)) a := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : Fintype H := Fintype.ofFinite H
  obtain ⟨⟨g, hgH⟩, hord'⟩ :=
    exists_prime_orderOf_dvd_card (G := H) 3 (by rw [← Nat.card_eq_fintype_card, hcard]; decide)
  have hord : orderOf g = 3 := by simpa [Subgroup.orderOf_mk] using hord'
  have hg1 : g ≠ 1 := orderOf_eq_one_iff.not.mp (by rw [hord]; decide)
  have hcube : g ^ 3 = 1 := by rw [← hord, pow_orderOf_eq_one]
  let P : Subgroup H := (Subgroup.zpowers g).subgroupOf H
  have hPcard : Nat.card P = 3 := by
    rw [← hord, ← Nat.card_zpowers]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.zpowers_le.mpr hgH)).toEquiv
  have hPidx : P.index = 2 := by
    have hmul := P.index_mul_card
    rw [hPcard, hcard] at hmul; omega
  have hPnorm : P.Normal := Subgroup.normal_of_index_eq_two hPidx
  have hfix : ∀ x : Equiv.Perm (Fin 4), x ≠ 1 → x ^ 3 = 1 →
      ∃ a : Fin 4, (∀ y : Fin 4, x y = y ↔ y = a) ∧ (∀ y : Fin 4, (x ^ 2) y = y ↔ y = a) := by
    decide
  obtain ⟨a, ha1, _⟩ := hfix g hg1 hcube
  refine ⟨a, Subgroup.eq_of_le_of_card_ge (fun h hh => ?_)
    (by rw [hcard, card_stabilizer_permFour])⟩
  have hconjP : ⟨h⁻¹, H.inv_mem hh⟩ * ⟨g, hgH⟩ * (⟨h⁻¹, H.inv_mem hh⟩)⁻¹ ∈ P :=
    hPnorm.conj_mem ⟨g, hgH⟩ (Subgroup.mem_zpowers_iff.mpr ⟨1, by simp⟩) ⟨h⁻¹, H.inv_mem hh⟩
  have hconj : h⁻¹ * g * h ∈ Subgroup.zpowers g := by
    simpa [P, Subgroup.mem_subgroupOf] using hconjP
  have hga : g (h a) = h a := by
    rcases mem_zpowers_orderOf_three_cases hord hconj with heq | heq | heq
    · exfalso; apply hg1
      simpa [mul_assoc] using congrArg (fun z => h * z * h⁻¹) heq
    · calc g (h a) = (h * (h⁻¹ * g * h)) a := by simp [mul_assoc]
        _ = (h * g) a := by rw [heq]
        _ = h ((g : Equiv.Perm (Fin 4)) a) := rfl
        _ = h a := by rw [(ha1 a).mpr rfl]
    · calc g (h a) = (h * (h⁻¹ * g * h)) a := by simp [mul_assoc]
        _ = (h * g ^ 2) a := by rw [heq]
        _ = h ((g ^ 2) a) := rfl
        _ = h a := by rw [pow_two, Equiv.Perm.coe_mul, Function.comp_apply, (ha1 a).mpr rfl,
          (ha1 a).mpr rfl]
  exact (ha1 (h a)).mp hga

/-- The index-`4` subgroups of `Equiv.Perm (Fin 4)` with trivial normal core are precisely the
four point stabilizers. -/
theorem coreFreeSubgroupsOfIndex_permFour :
    coreFreeSubgroupsOfIndex (Equiv.Perm (Fin 4)) 4 =
      Set.range (fun a : Fin 4 => MulAction.stabilizer (Equiv.Perm (Fin 4)) a) := by
  ext H
  simp only [mem_coreFreeSubgroupsOfIndex_iff, Set.mem_range]
  constructor
  · rintro ⟨hidx, _⟩
    have hmul := H.index_mul_card
    rw [hidx, card_perm_four] at hmul
    obtain ⟨a, ha⟩ := eq_stabilizer_of_card_eq_six_permFour H (by omega)
    exact ⟨a, ha.symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨index_stabilizer_permFour a, normalCore_stabilizer_eq_bot_of_isPretransitive a⟩

/-- `Equiv.Perm (Fin 4)` has exactly `4` subgroups in `coreFreeSubgroupsOfIndex _ 4`. -/
theorem ncard_coreFreeSubgroupsOfIndex_permFour :
    (coreFreeSubgroupsOfIndex (Equiv.Perm (Fin 4)) 4).ncard = 4 := by
  rw [coreFreeSubgroupsOfIndex_permFour,
    Set.ncard_range_of_injective stabilizer_permFour_injective]
  simp

/-- Any subgroup of `Equiv.Perm (Fin 4)` in `coreFreeSubgroupsOfIndex _ 4` has order `6`, is
non-normal, and is isomorphic to `Equiv.Perm (Fin 3)`. -/
theorem card_eq_six_and_not_normal_of_mem_coreFreeSubgroupsOfIndex_permFour
    {H : Subgroup (Equiv.Perm (Fin 4))}
    (hH : H ∈ coreFreeSubgroupsOfIndex (Equiv.Perm (Fin 4)) 4) :
    Nat.card H = 6 ∧ ¬ H.Normal ∧ Nonempty (H ≃* Equiv.Perm (Fin 3)) := by
  have hmul := H.index_mul_card
  rw [hH.1, card_perm_four] at hmul
  have hmem : H ∈ Set.range (fun a : Fin 4 => MulAction.stabilizer (Equiv.Perm (Fin 4)) a) :=
    coreFreeSubgroupsOfIndex_permFour ▸ hH
  obtain ⟨a, ha⟩ := hmem
  subst ha
  exact ⟨by omega,
    not_normal_of_mem_coreFreeSubgroupsOfIndex hH (by rw [card_perm_four]; decide),
    ⟨stabilizerPermFourMulEquivPermThree a⟩⟩

/-- Any group isomorphic to `Equiv.Perm (Fin 4)` has `4` core-free subgroups of index `4`. -/
theorem ncard_coreFreeSubgroupsOfIndex_of_mulEquiv_permFour {G : Type*} [Group G]
    (e : G ≃* Equiv.Perm (Fin 4)) : (coreFreeSubgroupsOfIndex G 4).ncard = 4 := by
  rw [ncard_coreFreeSubgroupsOfIndex_congr e 4, ncard_coreFreeSubgroupsOfIndex_permFour]

/-! ### Transitive group classification links and class disjointness -/

/-- The `3T1` reference subgroup is isomorphic to `Multiplicative (ZMod 3)`. -/
noncomputable def referenceSubgroup_three_zero_mulEquiv_zmod :
    TauCeti.referenceSubgroup 3 ⟨0, by simp⟩ ≃* Multiplicative (ZMod 3) :=
  TauCeti.referenceSubgroupIndexZeroMulEquivZMod (by simp)

/-- The `3T1` reference subgroup is isomorphic to `alternatingGroup (Fin 3)`. -/
noncomputable def referenceSubgroup_three_zero_mulEquiv_alternating :
    TauCeti.referenceSubgroup 3 ⟨0, by simp⟩ ≃* alternatingGroup (Fin 3) :=
  MulEquiv.subgroupCongr
    (TauCeti.referenceSubgroup_three_zero.trans TauCeti.closure_finRotate_three_eq_alternatingGroup)

/-- The `3T2` reference subgroup is isomorphic to `Equiv.Perm (Fin 3)`. -/
def referenceSubgroup_three_one_mulEquiv :
    TauCeti.referenceSubgroup 3 ⟨1, by simp⟩ ≃* Equiv.Perm (Fin 3) :=
  (MulEquiv.subgroupCongr TauCeti.referenceSubgroup_three_one).trans Subgroup.topEquiv

/-- The `4T1` reference subgroup is isomorphic to `Multiplicative (ZMod 4)`. -/
noncomputable def referenceSubgroup_four_zero_mulEquiv_zmod :
    TauCeti.referenceSubgroup 4 ⟨0, by simp⟩ ≃* Multiplicative (ZMod 4) :=
  TauCeti.referenceSubgroupIndexZeroMulEquivZMod (by simp)

/-- The `4T3` reference subgroup is isomorphic to `DihedralGroup 4`. -/
noncomputable def referenceSubgroup_four_two_mulEquiv_dihedralFour :
    TauCeti.referenceSubgroup 4 ⟨2, by simp⟩ ≃* DihedralGroup 4 :=
  TauCeti.referenceSubgroupFourTwoMulEquivDihedralGroup

/-- The `4T4` reference subgroup is isomorphic to `alternatingGroup (Fin 4)`. -/
def referenceSubgroup_four_three_mulEquiv_alternatingFour :
    TauCeti.referenceSubgroup 4 ⟨3, by simp⟩ ≃* alternatingGroup (Fin 4) :=
  MulEquiv.subgroupCongr TauCeti.referenceSubgroup_four_three

/-- The `4T5` reference subgroup is isomorphic to `Equiv.Perm (Fin 4)`. -/
def referenceSubgroup_four_four_mulEquiv_permFour :
    TauCeti.referenceSubgroup 4 ⟨4, by simp⟩ ≃* Equiv.Perm (Fin 4) :=
  (MulEquiv.subgroupCongr TauCeti.referenceSubgroup_four_four).trans Subgroup.topEquiv

/-- The `3T1` reference subgroup is commutative. -/
theorem isMulCommutative_referenceSubgroup_three_zero :
    IsMulCommutative (TauCeti.referenceSubgroup 3 ⟨0, by simp⟩) :=
  (TauCeti.isCyclic_referenceSubgroup_index_zero (n := 3) (by simp)).isMulCommutative

/-- The `4T1` reference subgroup is commutative. -/
theorem isMulCommutative_referenceSubgroup_four_zero :
    IsMulCommutative (TauCeti.referenceSubgroup 4 ⟨0, by simp⟩) :=
  (TauCeti.isCyclic_referenceSubgroup_index_zero (n := 4) (by simp)).isMulCommutative

/-- The `4T2` reference subgroup is commutative. -/
theorem isMulCommutative_referenceSubgroup_four_one :
    IsMulCommutative (TauCeti.referenceSubgroup 4 ⟨1, by simp⟩) :=
  IsKleinFour.isMulCommutative

/-- `Equiv.Perm (Fin 3)` is non-commutative. -/
theorem not_isMulCommutative_permThree : ¬ IsMulCommutative (Equiv.Perm (Fin 3)) := by
  intro h
  have hcomm : swap (0 : Fin 3) 1 * swap 1 2 = swap 1 2 * swap 0 1 := h.is_comm.comm _ _
  revert hcomm; decide

/-- `DihedralGroup 4` is not commutative. -/
theorem not_isMulCommutative_dihedralFour : ¬ IsMulCommutative (DihedralGroup 4) :=
  DihedralGroup.not_commutative (by decide) (by decide)

/-- `alternatingGroup (Fin 4)` is not commutative. -/
theorem not_isMulCommutative_alternatingFour : ¬ IsMulCommutative (alternatingGroup (Fin 4)) := by
  intro h
  have hle : Nat.card (Fin 4) ≤ 3 := alternatingGroup.isMulCommutative_iff_card_le_three.mp h
  simp at hle

/-- `Equiv.Perm (Fin 4)` is not commutative. -/
theorem not_isMulCommutative_permFour : ¬ IsMulCommutative (Equiv.Perm (Fin 4)) := by
  intro h
  have _ : IsMulCommutative (alternatingGroup (Fin 4)) :=
    ⟨⟨fun a b => Subtype.ext (h.is_comm.comm (a : Equiv.Perm (Fin 4)) b)⟩⟩
  exact not_isMulCommutative_alternatingFour inferInstance

private theorem not_isMulCommutative_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (hG : ¬ IsMulCommutative G) (e : H ≃* G) : ¬ IsMulCommutative H :=
  fun hH => hG ⟨⟨fun a b => by
    simpa [map_mul] using congrArg e (hH.is_comm.comm (e.symm a) (e.symm b))⟩⟩

private theorem isMulCommutative_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (hH : IsMulCommutative H) (e : G ≃* H) : IsMulCommutative G :=
  ⟨⟨fun x y => e.injective (by simpa [map_mul] using hH.is_comm.comm (e x) (e y))⟩⟩

private theorem not_nonempty_mulEquiv_of_card_ne {G H : Type*} [Group G] [Group H]
    (h : Nat.card G ≠ Nat.card H) : ¬ Nonempty (G ≃* H) :=
  fun ⟨e⟩ => h (Nat.card_congr e.toEquiv)

/-- A commutative group is not isomorphic to `Equiv.Perm (Fin 3)`. -/
theorem not_nonempty_mulEquiv_permThree_of_isMulCommutative {G : Type*} [Group G]
    [hG : IsMulCommutative G] : ¬ Nonempty (G ≃* Equiv.Perm (Fin 3)) :=
  fun ⟨e⟩ => not_isMulCommutative_of_mulEquiv not_isMulCommutative_permThree e hG

/-- A commutative group is not isomorphic to `DihedralGroup 4`. -/
theorem not_nonempty_mulEquiv_dihedralFour_of_isMulCommutative {G : Type*} [Group G]
    [hG : IsMulCommutative G] : ¬ Nonempty (G ≃* DihedralGroup 4) :=
  fun ⟨e⟩ => not_isMulCommutative_of_mulEquiv not_isMulCommutative_dihedralFour e hG

/-- A commutative group is not isomorphic to `alternatingGroup (Fin 4)`. -/
theorem not_nonempty_mulEquiv_alternatingFour_of_isMulCommutative {G : Type*} [Group G]
    [hG : IsMulCommutative G] : ¬ Nonempty (G ≃* alternatingGroup (Fin 4)) :=
  fun ⟨e⟩ => not_isMulCommutative_of_mulEquiv not_isMulCommutative_alternatingFour e hG

/-- A commutative group is not isomorphic to `Equiv.Perm (Fin 4)`. -/
theorem not_nonempty_mulEquiv_permFour_of_isMulCommutative {G : Type*} [Group G]
    [hG : IsMulCommutative G] : ¬ Nonempty (G ≃* Equiv.Perm (Fin 4)) :=
  fun ⟨e⟩ => not_isMulCommutative_of_mulEquiv not_isMulCommutative_permFour e hG

/-- `DihedralGroup 4` is not isomorphic to `alternatingGroup (Fin 4)`. -/
theorem not_nonempty_mulEquiv_dihedralFour_alternatingFour :
    ¬ Nonempty (DihedralGroup 4 ≃* alternatingGroup (Fin 4)) :=
  not_nonempty_mulEquiv_of_card_ne (by rw [DihedralGroup.nat_card, card_alternatingFour]; decide)

/-- `DihedralGroup 4` is not isomorphic to `Equiv.Perm (Fin 4)`. -/
theorem not_nonempty_mulEquiv_dihedralFour_permFour :
    ¬ Nonempty (DihedralGroup 4 ≃* Equiv.Perm (Fin 4)) :=
  not_nonempty_mulEquiv_of_card_ne (by rw [DihedralGroup.nat_card, card_perm_four]; decide)

/-- `alternatingGroup (Fin 4)` is not isomorphic to `Equiv.Perm (Fin 4)`. -/
theorem not_nonempty_mulEquiv_alternatingFour_permFour :
    ¬ Nonempty (alternatingGroup (Fin 4) ≃* Equiv.Perm (Fin 4)) :=
  not_nonempty_mulEquiv_of_card_ne (by rw [card_alternatingFour, card_perm_four]; decide)

/-- Every transitive subgroup of `Equiv.Perm (Fin 3)` is either commutative of order `3` (with
`1` core-free index-`3` subgroup) or isomorphic to `Equiv.Perm (Fin 3)` (with `3` core-free
index-`3` subgroups). -/
theorem transitive_perm_three_cases (G : Subgroup (Equiv.Perm (Fin 3)))
    [MulAction.IsPretransitive G (Fin 3)] :
    (IsMulCommutative G ∧ Nat.card G = 3 ∧ (coreFreeSubgroupsOfIndex G 3).ncard = 1) ∨
      (Nonempty (G ≃* Equiv.Perm (Fin 3)) ∧ (coreFreeSubgroupsOfIndex G 3).ncard = 3) := by
  obtain ⟨j, hj, -⟩ := TauCeti.existsUnique_transitiveGroupLabel_three G
  obtain ⟨e⟩ := hj.nonempty_mulEquiv_referenceSubgroup
  obtain ⟨a, ha⟩ := j
  rw [TauCeti.numTransitiveGroups_three] at ha
  interval_cases a
  · left
    have hcard : Nat.card G = 3 := by
      rw [hj.natCard_eq, TauCeti.natCard_referenceSubgroup_three_zero]
    exact ⟨isMulCommutative_of_mulEquiv isMulCommutative_referenceSubgroup_three_zero e,
      hcard, ncard_coreFreeSubgroupsOfIndex_of_card_eq hcard⟩
  · right
    have e' : G ≃* Equiv.Perm (Fin 3) := e.trans referenceSubgroup_three_one_mulEquiv
    exact ⟨⟨e'⟩, ncard_coreFreeSubgroupsOfIndex_of_mulEquiv_perm_three e'⟩

/-- Every transitive subgroup of `Equiv.Perm (Fin 4)` is either commutative of order `4` (with
`1` core-free index-`4` subgroup), or isomorphic to `DihedralGroup 4`, `alternatingGroup (Fin 4)`,
or `Equiv.Perm (Fin 4)` (each with `4` core-free index-`4` subgroups). -/
theorem transitive_perm_four_cases (G : Subgroup (Equiv.Perm (Fin 4)))
    [MulAction.IsPretransitive G (Fin 4)] :
    (IsMulCommutative G ∧ Nat.card G = 4 ∧ (coreFreeSubgroupsOfIndex G 4).ncard = 1) ∨
      (Nonempty (G ≃* DihedralGroup 4) ∧ (coreFreeSubgroupsOfIndex G 4).ncard = 4) ∨
      (Nonempty (G ≃* alternatingGroup (Fin 4)) ∧ (coreFreeSubgroupsOfIndex G 4).ncard = 4) ∨
      (Nonempty (G ≃* Equiv.Perm (Fin 4)) ∧ (coreFreeSubgroupsOfIndex G 4).ncard = 4) := by
  obtain ⟨j, hj, -⟩ := TauCeti.existsUnique_transitiveGroupLabel_four G
  obtain ⟨e⟩ := hj.nonempty_mulEquiv_referenceSubgroup
  obtain ⟨a, ha⟩ := j
  rw [TauCeti.numTransitiveGroups_four] at ha
  interval_cases a
  · left
    have hcard : Nat.card G = 4 := by
      rw [hj.natCard_eq, TauCeti.natCard_referenceSubgroup_four_zero]
    exact ⟨isMulCommutative_of_mulEquiv isMulCommutative_referenceSubgroup_four_zero e,
      hcard, ncard_coreFreeSubgroupsOfIndex_of_card_eq hcard⟩
  · left
    have hcard : Nat.card G = 4 := by
      rw [hj.natCard_eq, TauCeti.natCard_referenceSubgroup_four_one]
    exact ⟨isMulCommutative_of_mulEquiv isMulCommutative_referenceSubgroup_four_one e,
      hcard, ncard_coreFreeSubgroupsOfIndex_of_card_eq hcard⟩
  · right; left
    have e' : G ≃* DihedralGroup 4 := e.trans referenceSubgroup_four_two_mulEquiv_dihedralFour
    exact ⟨⟨e'⟩, ncard_coreFreeSubgroupsOfIndex_of_mulEquiv_dihedralFour e'⟩
  · right; right; left
    have e' : G ≃* alternatingGroup (Fin 4) :=
      e.trans referenceSubgroup_four_three_mulEquiv_alternatingFour
    exact ⟨⟨e'⟩, ncard_coreFreeSubgroupsOfIndex_of_mulEquiv_alternatingFour e'⟩
  · right; right; right
    have e' : G ≃* Equiv.Perm (Fin 4) := e.trans referenceSubgroup_four_four_mulEquiv_permFour
    exact ⟨⟨e'⟩, ncard_coreFreeSubgroupsOfIndex_of_mulEquiv_permFour e'⟩

/-! ### Group-theoretic lemmas for `p ≥ 3` (Proposition 4.1) -/

private theorem eq_three_and_one_of_prime_pow_dvd_24 {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hkpos : 0 < k) (hdvd : p ^ k ∣ 24) : p = 3 ∧ k = 1 := by
  have hpdvd : p ∣ 24 := (dvd_pow_self p hkpos.ne').trans hdvd
  have hple : p ≤ 24 := Nat.le_of_dvd (by decide) hpdvd
  have hp3eq : p = 3 := by
    interval_cases p <;>
      first | rfl | exact absurd hp (by decide) | exact absurd hpdvd (by decide)
  subst hp3eq
  have hk_le : k ≤ 3 := by
    by_contra h4
    have hpow : 3 ^ 4 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h24 := Nat.le_of_dvd (by decide) hdvd; omega
  have hk1 : k = 1 := by interval_cases k <;> first | rfl | omega
  exact ⟨rfl, hk1⟩

/-- For any prime `p ≥ 3`, every normal `p`-subgroup of `Equiv.Perm (Fin 4)` is trivial. -/
theorem eq_bot_of_normal_isPGroup_permFour {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (P : Subgroup (Equiv.Perm (Fin 4))) [hPnorm : P.Normal] (hP : IsPGroup p P) : P = ⊥ := by
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [pow_zero] at hk; exact Subgroup.card_eq_one.mp hk
  · exfalso
    obtain ⟨rfl, rfl⟩ := eq_three_and_one_of_prime_pow_dvd_24 hp hp3 hkpos
      (hk ▸ card_perm_four ▸ Subgroup.card_subgroup_dvd_card P)
    rw [pow_one] at hk
    obtain ⟨g, hg1, hord, hcube, hPz⟩ := exists_zpowers_eq_of_card_eq_prime Nat.prime_three hk
    let v : Equiv.Perm (Fin 4) := swap 0 1 * swap 2 3
    have hconj := hPnorm.conj_mem g (hPz ▸ Subgroup.mem_zpowers g) v
    rw [← hPz] at hconj
    have hcheck : ∀ σ : Equiv.Perm (Fin 4), σ ≠ 1 → σ ^ 3 = 1 →
        v * σ * v⁻¹ ≠ 1 ∧ v * σ * v⁻¹ ≠ σ ∧ v * σ * v⁻¹ ≠ σ ^ 2 := by decide
    obtain ⟨h0, h1, h2⟩ := hcheck g hg1 hcube
    rcases mem_zpowers_orderOf_three_cases hord hconj with hm | hm | hm
    exacts [h0 hm, h1 hm, h2 hm]

/-- For any prime `p ≥ 3`, every normal `p`-subgroup of `alternatingGroup (Fin 4)` is trivial. -/
theorem eq_bot_of_normal_isPGroup_alternatingFour {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (P : Subgroup (alternatingGroup (Fin 4))) [hPnorm : P.Normal] (hP : IsPGroup p P) :
    P = ⊥ := by
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [pow_zero] at hk; exact Subgroup.card_eq_one.mp hk
  · exfalso
    have hdvd12 : p ^ k ∣ 12 := hk ▸ (card_alternatingFour ▸ Subgroup.card_subgroup_dvd_card P)
    obtain ⟨rfl, rfl⟩ :=
      eq_three_and_one_of_prime_pow_dvd_24 hp hp3 hkpos (hdvd12.trans (by decide))
    rw [pow_one] at hk
    obtain ⟨g, hg1, hord, hcube, hPz⟩ := exists_zpowers_eq_of_card_eq_prime Nat.prime_three hk
    let v : alternatingGroup (Fin 4) :=
      ⟨swap 0 1 * swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
    have hconj := hPnorm.conj_mem g (hPz ▸ Subgroup.mem_zpowers g) v
    rw [← hPz] at hconj
    have hcheck : ∀ σ : alternatingGroup (Fin 4), σ ≠ 1 → σ ^ 3 = 1 →
        let w : alternatingGroup (Fin 4) :=
          ⟨swap 0 1 * swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
        w * σ * w⁻¹ ≠ 1 ∧ w * σ * w⁻¹ ≠ σ ∧ w * σ * w⁻¹ ≠ σ ^ 2 := by decide
    obtain ⟨h0, h1, h2⟩ := hcheck g hg1 hcube
    rcases mem_zpowers_orderOf_three_cases hord hconj with hm | hm | hm
    exacts [h0 hm, h1 hm, h2 hm]

/-- The commutator subgroup of `Equiv.Perm (Fin 4)` is `alternatingGroup (Fin 4)`. -/
theorem commutator_permFour_eq_alternatingGroup :
    commutator (Equiv.Perm (Fin 4)) = alternatingGroup (Fin 4) := by
  refine le_antisymm alternatingGroup.commutator_perm_le ?_
  have hk4 : (alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype ≤
      commutator (Equiv.Perm (Fin 4)) := by
    rw [alternatingGroup.kleinFour_eq_commutator (by simp), Subgroup.map_subtype_commutator]
    exact Subgroup.commutator_mono le_top le_top
  have h4 : 4 ∣ Nat.card (commutator (Equiv.Perm (Fin 4))) := by
    have hd := Subgroup.card_dvd_of_le hk4
    rwa [Subgroup.card_map_of_injective (alternatingGroup (Fin 4)).subtype_injective,
      alternatingGroup.kleinFour_card_of_card_eq_four (by simp)] at hd
  have h3cycle : ([0, 1, 2].formPerm : Equiv.Perm (Fin 4)) ∈ commutator (Equiv.Perm (Fin 4)) := by
    have heq : ⁅swap (0 : Fin 4) 1, swap (0 : Fin 4) 2⁆ =
        ([0, 1, 2].formPerm : Equiv.Perm (Fin 4)) := by decide
    rw [← heq]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have h3 : 3 ∣ Nat.card (commutator (Equiv.Perm (Fin 4))) := by
    rw [← orderOf_eq_prime (p := 3) (by decide) (by decide)
      (x := ([0, 1, 2].formPerm : Equiv.Perm (Fin 4)))]
    exact Subgroup.orderOf_dvd_natCard _ h3cycle
  have hle : 12 ≤ Nat.card (commutator (Equiv.Perm (Fin 4))) :=
    Nat.le_of_dvd Nat.card_pos (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h4 h3)
  exact (Subgroup.eq_of_le_of_card_ge alternatingGroup.commutator_perm_le
    (by rw [card_alternatingFour]; exact hle)).ge

/-- `alternatingGroup (Fin 4)` has no cyclic normal subgroup with commutative quotient. -/
theorem not_exists_normal_isCyclic_isMulCommutative_quotient_alternatingFour :
    ¬ ∃ (N : Subgroup (alternatingGroup (Fin 4))) (_ : N.Normal),
      IsCyclic N ∧ IsMulCommutative (alternatingGroup (Fin 4) ⧸ N) := by
  rintro ⟨N, _, _, hcomm⟩
  have hklein : alternatingGroup.kleinFour (Fin 4) ≤ N := by
    rw [alternatingGroup.kleinFour_eq_commutator (by simp)]
    exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hcomm
  have hsub : IsCyclic (alternatingGroup.kleinFour (Fin 4)) :=
    isCyclic_of_injective (Subgroup.inclusion hklein) (Subgroup.inclusion_injective hklein)
  have _ : IsKleinFour (alternatingGroup.kleinFour (Fin 4)) :=
    alternatingGroup.kleinFour_isKleinFour (by simp)
  exact IsKleinFour.not_isCyclic hsub

/-- `alternatingGroup (Fin 4)` has no cyclic normal subgroup with cyclic quotient. -/
theorem not_exists_normal_isCyclic_isCyclic_quotient_alternatingFour :
    ¬ ∃ (N : Subgroup (alternatingGroup (Fin 4))) (_ : N.Normal),
      IsCyclic N ∧ IsCyclic (alternatingGroup (Fin 4) ⧸ N) := by
  rintro ⟨N, hnorm, hcyc, hqcyc⟩
  exact not_exists_normal_isCyclic_isMulCommutative_quotient_alternatingFour
    ⟨N, hnorm, hcyc, hqcyc.isMulCommutative⟩

/-- `Equiv.Perm (Fin 4)` has no cyclic normal subgroup with commutative quotient. -/
theorem not_exists_normal_isCyclic_isMulCommutative_quotient_permFour :
    ¬ ∃ (N : Subgroup (Equiv.Perm (Fin 4))) (_ : N.Normal),
      IsCyclic N ∧ IsMulCommutative (Equiv.Perm (Fin 4) ⧸ N) := by
  rintro ⟨N, _, _, hcomm⟩
  have halt : alternatingGroup (Fin 4) ≤ N := by
    rw [← commutator_permFour_eq_alternatingGroup]
    exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hcomm
  have hsub : IsCyclic (alternatingGroup (Fin 4)) :=
    isCyclic_of_injective (Subgroup.inclusion halt) (Subgroup.inclusion_injective halt)
  exact not_isMulCommutative_alternatingFour hsub.isMulCommutative

/-- `Equiv.Perm (Fin 4)` has no cyclic normal subgroup with cyclic quotient. -/
theorem not_exists_normal_isCyclic_isCyclic_quotient_permFour :
    ¬ ∃ (N : Subgroup (Equiv.Perm (Fin 4))) (_ : N.Normal),
      IsCyclic N ∧ IsCyclic (Equiv.Perm (Fin 4) ⧸ N) := by
  rintro ⟨N, hnorm, hcyc, hqcyc⟩
  exact not_exists_normal_isCyclic_isMulCommutative_quotient_permFour
    ⟨N, hnorm, hcyc, hqcyc.isMulCommutative⟩

/-! ### Subgroup structure of `A₄`, `S₄`, and `S₃` (Proposition 4.2 and Remark) -/

/-- Normality of `alternatingGroup.kleinFour (Fin 4)`. -/
scoped instance normal_kleinFour_alternatingFour : (alternatingGroup.kleinFour (Fin 4)).Normal :=
  alternatingGroup.normal_kleinFour (by simp)

/-- Every index-`3` subgroup of `alternatingGroup (Fin 4)` equals the Klein four-subgroup. -/
theorem eq_kleinFour_of_index_eq_three_alternatingFour
    {N : Subgroup (alternatingGroup (Fin 4))} (hN : N.index = 3) :
    N = alternatingGroup.kleinFour (Fin 4) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmul := N.index_mul_card
  rw [hN, card_alternatingFour] at hmul
  have hcard : Nat.card N = 4 := by omega
  let S : Sylow 2 (alternatingGroup (Fin 4)) :=
    (IsPGroup.of_card (n := 2) hcard).toSylow (by rw [hN]; decide)
  exact alternatingGroup.two_sylow_eq_kleinFour_of_card_eq_four (by simp) S

/-- `alternatingGroup (Fin 4)` has a unique subgroup of index `3`, namely its Klein
four-subgroup (which is normal). -/
theorem existsUnique_index_eq_three_alternatingFour :
    ∃! N : Subgroup (alternatingGroup (Fin 4)), N.index = 3 := by
  refine ⟨alternatingGroup.kleinFour (Fin 4), ?_, fun N hN =>
    eq_kleinFour_of_index_eq_three_alternatingFour hN⟩
  have h := (alternatingGroup.kleinFour (Fin 4)).index_mul_card
  rw [alternatingGroup.kleinFour_card_of_card_eq_four (by simp), card_alternatingFour] at h
  omega

/-- `alternatingGroup (Fin 4)` has a unique subgroup of order `4`, namely its Klein
four-subgroup. -/
theorem existsUnique_card_eq_four_alternatingFour :
    ∃! N : Subgroup (alternatingGroup (Fin 4)), Nat.card N = 4 := by
  refine ⟨alternatingGroup.kleinFour (Fin 4),
    alternatingGroup.kleinFour_card_of_card_eq_four (by simp), fun N hN => ?_⟩
  have h := N.index_mul_card
  rw [hN, card_alternatingFour] at h
  exact eq_kleinFour_of_index_eq_three_alternatingFour (by omega)

/-- The quotient of `alternatingGroup (Fin 4)` by its Klein four-subgroup is isomorphic to
`Multiplicative (ZMod 3)`. -/
noncomputable def alternatingFourQuotientKleinFourMulEquivZMod :
    alternatingGroup (Fin 4) ⧸ alternatingGroup.kleinFour (Fin 4) ≃* Multiplicative (ZMod 3) :=
  (QuotientGroup.congr _ _ (MulEquiv.refl _)
    (by simpa [Subgroup.map_id] using TauCeti.ker_alternatingGroupFourZModThreeHom.symm)).trans
    (QuotientGroup.quotientKerEquivOfSurjective _
      TauCeti.alternatingGroupFourZModThreeHom_surjective)

/-- `Equiv.Perm (Fin 3)` has no normal subgroup of order `2`. -/
theorem ne_card_two_of_normal_permThree (N : Subgroup (Equiv.Perm (Fin 3))) [N.Normal] :
    Nat.card N ≠ 2 := by
  intro hN
  rcases Subgroup.fin_three_cases N with rfl | rfl | rfl | rfl | rfl | rfl
  · simp at hN
  · exact TauCeti.not_normal_stabilizer_perm_fin_three 0 inferInstance
  · exact TauCeti.not_normal_stabilizer_perm_fin_three 1 inferInstance
  · exact TauCeti.not_normal_stabilizer_perm_fin_three 2 inferInstance
  · rw [TauCeti.card_alternatingGroup_fin_three] at hN; omega
  · rw [Subgroup.card_top, card_perm_three] at hN; omega

/-- Any group of order `6` possessing a normal subgroup of order `2` is cyclic. -/
theorem isCyclic_of_card_eq_six_of_normal_card_eq_two {G : Type*} [Group G] (hG : Nat.card G = 6)
    (N : Subgroup G) [N.Normal] (hN : Nat.card N = 2) : IsCyclic G := by
  have _ : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype G := Fintype.ofFinite G
  have hle : N ≤ Subgroup.center G := normal_card_two_le_center N hN
  have hdiv : 2 ∣ Nat.card (Subgroup.center G) := hN ▸ Subgroup.card_dvd_of_le hle
  have hqdiv : Nat.card (G ⧸ Subgroup.center G) ∣ 3 := by
    have hmul := (Subgroup.center G).card_mul_index
    rw [hG] at hmul
    obtain ⟨k, hk⟩ := hdiv
    rw [hk] at hmul
    change (2 * k) * Nat.card (G ⧸ Subgroup.center G) = 6 at hmul
    exact ⟨k, by linarith⟩
  have hqcyc : IsCyclic (G ⧸ Subgroup.center G) := by
    have hqle : Nat.card (G ⧸ Subgroup.center G) ≤ 3 := Nat.le_of_dvd (by decide) hqdiv
    have hqpos : 0 < Nat.card (G ⧸ Subgroup.center G) := Nat.card_pos
    interval_cases hqc : Nat.card (G ⧸ Subgroup.center G)
    · have : Subsingleton (G ⧸ Subgroup.center G) := (Nat.card_eq_one_iff_unique.mp hqc).1
      infer_instance
    · exact isCyclic_of_prime_card (p := 2) hqc
    · exact isCyclic_of_prime_card (p := 3) hqc
  have hcomm : IsMulCommutative G := isMulCommutative_of_isCyclic_quotient_center_self G
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨a, ha⟩ :=
    exists_prime_orderOf_dvd_card (G := G) 2 (by rw [← Nat.card_eq_fintype_card, hG]; decide)
  obtain ⟨b, hb⟩ :=
    exists_prime_orderOf_dvd_card (G := G) 3 (by rw [← Nat.card_eq_fintype_card, hG]; decide)
  have hcop : Nat.Coprime (orderOf a) (orderOf b) := by rw [ha, hb]; decide
  have hord : orderOf (a * b) = 6 := by
    rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime (hcomm.is_comm.comm a b) hcop, ha, hb]
  exact isCyclic_of_orderOf_eq_card (a * b) (by rw [hord, hG])

/-- The Klein four-subgroup `V₄` inside `Equiv.Perm (Fin 4)`. -/
@[expose] def kleinFourPermFour : Subgroup (Equiv.Perm (Fin 4)) :=
  (alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype

/-- `kleinFourPermFour` is a normal subgroup of `Equiv.Perm (Fin 4)`. -/
scoped instance kleinFourPermFour_normal : kleinFourPermFour.Normal := by
  rw [kleinFourPermFour, ← TauCeti.ker_symmetricGroupFourMatchingHom]
  exact MonoidHom.normal_ker _

/-- `kleinFourPermFour` has cardinality `4`. -/
theorem card_kleinFourPermFour : Nat.card kleinFourPermFour = 4 := by
  rw [kleinFourPermFour,
    Subgroup.card_map_of_injective (alternatingGroup (Fin 4)).subtype_injective,
    alternatingGroup.kleinFour_card_of_card_eq_four (by simp)]

/-- `kleinFourPermFour` is a Klein four-group. -/
theorem isKleinFour_kleinFourPermFour : IsKleinFour kleinFourPermFour := by
  have _ := alternatingGroup.kleinFour_isKleinFour (α := Fin 4) (by simp)
  exact ((alternatingGroup.kleinFour (Fin 4)).equivMapOfInjective
    (alternatingGroup (Fin 4)).subtype (alternatingGroup (Fin 4)).subtype_injective).isKleinFour

private theorem no_normal_card_two_permFour (M : Subgroup (Equiv.Perm (Fin 4)))
    [hMnorm : M.Normal] : Nat.card M ≠ 2 := by
  intro hM
  obtain ⟨m, hm1, hord, hsq, hMz⟩ := exists_zpowers_eq_of_card_eq_prime Nat.prime_two hM
  have hmem2 : ∀ t : Equiv.Perm (Fin 4), t * m * t⁻¹ = 1 ∨ t * m * t⁻¹ = m := fun t => by
    have hc := hMnorm.conj_mem m (hMz ▸ Subgroup.mem_zpowers m) t
    rwa [← hMz, Subgroup.mem_zpowers_iff_of_orderOf_eq_two hord] at hc
  have hcheck : ∀ x : Equiv.Perm (Fin 4), x ≠ 1 → x ^ 2 = 1 →
      (swap 0 1 * x * (swap 0 1)⁻¹ ≠ 1 ∧ swap 0 1 * x * (swap 0 1)⁻¹ ≠ x) ∨
      (swap 0 2 * x * (swap 0 2)⁻¹ ≠ 1 ∧ swap 0 2 * x * (swap 0 2)⁻¹ ≠ x) := by decide
  rcases hcheck m hm1 hsq with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rcases hmem2 (swap 0 1) with h | h <;> contradiction
  · rcases hmem2 (swap 0 2) with h | h <;> contradiction

/-- Any normal subgroup of `Equiv.Perm (Fin 4)` of order `4` equals `kleinFourPermFour`. -/
theorem eq_kleinFourPermFour_of_normal_card_eq_four {N : Subgroup (Equiv.Perm (Fin 4))}
    [N.Normal] (hN : Nat.card N = 4) : N = kleinFourPermFour := by
  have hle_alt : N ≤ alternatingGroup (Fin 4) := by
    by_contra hnot
    let M : Subgroup (Equiv.Perm (Fin 4)) := N ⊓ alternatingGroup (Fin 4)
    have _ : M.Normal := Subgroup.normal_inf_normal N (alternatingGroup (Fin 4))
    have hrel_ne1 : M.relIndex N ≠ 1 := by
      rw [ne_eq, Subgroup.relIndex_eq_one]; exact fun h => hnot (h.trans inf_le_right)
    have hrel_dvd2 : M.relIndex N ∣ 2 := by
      have hd := Subgroup.relIndex_dvd_index_of_normal (H := alternatingGroup (Fin 4)) (K := N)
      rw [← Subgroup.inf_relIndex_left (H := N) (K := alternatingGroup (Fin 4)),
        alternatingGroup.index_eq_two] at hd
      exact hd
    have hrel2 : M.relIndex N = 2 :=
      (Nat.dvd_prime Nat.prime_two).mp hrel_dvd2 |>.resolve_left hrel_ne1
    have hmul' := (M.subgroupOf N).index_mul_card
    have hcardM : Nat.card (M.subgroupOf N) = Nat.card M :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
    change M.relIndex N * Nat.card (M.subgroupOf N) = Nat.card N at hmul'
    rw [hrel2, hcardM, hN] at hmul'
    exact no_normal_card_two_permFour M (by omega)
  let N' : Subgroup (alternatingGroup (Fin 4)) := N.subgroupOf (alternatingGroup (Fin 4))
  have hN'_card : Nat.card N' = 4 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle_alt).toEquiv, hN]
  have hN'_eq : N' = alternatingGroup.kleinFour (Fin 4) := by
    obtain ⟨_, _, huniq⟩ := existsUnique_card_eq_four_alternatingFour
    exact (huniq N' hN'_card).trans (huniq _ (alternatingGroup.kleinFour_card_of_card_eq_four
      (by simp))).symm
  rw [kleinFourPermFour, ← hN'_eq, Subgroup.map_subgroupOf_eq_of_le hle_alt]

/-- `Equiv.Perm (Fin 4)` has a unique normal subgroup of order `4`, namely `kleinFourPermFour`. -/
theorem existsUnique_normal_card_eq_four_permFour :
    ∃! N : Subgroup (Equiv.Perm (Fin 4)), N.Normal ∧ Nat.card N = 4 :=
  ⟨kleinFourPermFour, ⟨kleinFourPermFour_normal, card_kleinFourPermFour⟩,
    fun _ ⟨hnorm, hcard⟩ => @eq_kleinFourPermFour_of_normal_card_eq_four _ hnorm hcard⟩

/-- The quotient `Equiv.Perm (Fin 4) ⧸ kleinFourPermFour` is isomorphic to
`Equiv.Perm (Fin 3)`. -/
noncomputable def permFourQuotientKleinFourMulEquivPermThree :
    Equiv.Perm (Fin 4) ⧸ kleinFourPermFour ≃* Equiv.Perm (Fin 3) :=
  (QuotientGroup.congr _ _ (MulEquiv.refl _) (by
    simpa [MulEquiv.toMonoidHom_refl, Subgroup.map_id, kleinFourPermFour] using
      TauCeti.ker_symmetricGroupFourMatchingHom.symm)).trans
    TauCeti.symmetricGroupFourQuotientMatchingEquiv

/-! ### Subgroup and quotient structure of `D₈` (Proposition 4.3) -/

/-- The center of `DihedralGroup 4` is the cyclic subgroup generated by `r 2`. -/
theorem center_dihedralFour_eq_zpowers :
    Subgroup.center (DihedralGroup 4) = Subgroup.zpowers (DihedralGroup.r (2 : ZMod 4)) := by
  rw [DihedralGroup.center_eq_closure_of_even_ne_two (by decide) (by decide)]; rfl

/-- The center of `DihedralGroup 4` has cardinality `2`. -/
theorem card_center_dihedralFour : Nat.card (Subgroup.center (DihedralGroup 4)) = 2 := by
  have hord : orderOf (DihedralGroup.r (2 : ZMod 4)) = 2 :=
    orderOf_eq_prime (p := 2) (by decide) (by decide)
  rw [center_dihedralFour_eq_zpowers, Nat.card_zpowers, hord]

/-- Every normal subgroup of order `2` in `DihedralGroup 4` equals the center. -/
theorem eq_center_of_normal_card_eq_two_dihedralFour {N : Subgroup (DihedralGroup 4)}
    [N.Normal] (hN : Nat.card N = 2) : N = Subgroup.center (DihedralGroup 4) :=
  Subgroup.eq_of_le_of_card_ge (normal_card_two_le_center N hN)
    (by rw [card_center_dihedralFour, hN])

/-- `DihedralGroup 4` has a unique normal subgroup of order `2`, namely its center. -/
theorem existsUnique_normal_card_eq_two_dihedralFour :
    ∃! N : Subgroup (DihedralGroup 4), N.Normal ∧ Nat.card N = 2 :=
  ⟨Subgroup.center (DihedralGroup 4), ⟨inferInstance, card_center_dihedralFour⟩,
    fun _ ⟨hnorm, hcard⟩ => @eq_center_of_normal_card_eq_two_dihedralFour _ hnorm hcard⟩

/-- The rotation subgroup of `DihedralGroup 4` equals `⟨r 1⟩`. -/
theorem dihedralRotations_four_eq_zpowers :
    TauCeti.dihedralRotations 4 = Subgroup.zpowers (DihedralGroup.r (1 : ZMod 4)) := by
  refine (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr
    (TauCeti.r_mem_dihedralRotations 1)) ?_).symm
  rw [TauCeti.card_dihedralRotations, Nat.card_zpowers, DihedralGroup.orderOf_r_one]

/-- Every cyclic subgroup of order `4` in `DihedralGroup 4` equals `⟨r 1⟩`. -/
theorem eq_zpowers_r_one_of_isCyclic_card_eq_four_dihedralFour
    {H : Subgroup (DihedralGroup 4)} (hcyc : IsCyclic H) (hcard : Nat.card H = 4) :
    H = Subgroup.zpowers (DihedralGroup.r (1 : ZMod 4)) := by
  obtain ⟨⟨g, hgH⟩, hgen⟩ := IsCyclic.exists_generator (α := H)
  have hord : orderOf g = 4 := by
    have h1 := orderOf_eq_card_of_forall_mem_zpowers hgen
    rw [hcard, Subgroup.orderOf_mk] at h1; exact h1
  have hpow4 : g ^ 4 = 1 := by rw [← pow_orderOf_eq_one g, hord]
  have hsq : g ^ 2 ≠ 1 := fun h2 => by
    have hle := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h2); omega
  have hcases : ∀ x : DihedralGroup 4, x ^ 4 = 1 → x ^ 2 ≠ 1 →
      x = DihedralGroup.r 1 ∨ x = DihedralGroup.r 3 := by decide
  have hHz : Subgroup.zpowers g = H :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hgH)
      (by rw [Nat.card_zpowers, hord, hcard])
  rw [← hHz]
  rcases hcases g hpow4 hsq with rfl | rfl
  · rfl
  · have hinv : DihedralGroup.r (3 : ZMod 4) = (DihedralGroup.r (1 : ZMod 4))⁻¹ := by decide
    rw [hinv, Subgroup.zpowers_inv]

/-- `DihedralGroup 4` has a unique cyclic subgroup of order `4`, namely `⟨r 1⟩` (which is normal
of index `2`). -/
theorem existsUnique_isCyclic_card_eq_four_dihedralFour :
    ∃! H : Subgroup (DihedralGroup 4), IsCyclic H ∧ Nat.card H = 4 := by
  refine ⟨Subgroup.zpowers (DihedralGroup.r (1 : ZMod 4)), ⟨inferInstance, ?_⟩,
    fun H ⟨hcyc, hcard⟩ => eq_zpowers_r_one_of_isCyclic_card_eq_four_dihedralFour hcyc hcard⟩
  rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]

private theorem coe_closure_r_two_sr (j : ZMod 4) :
    (Subgroup.closure ({DihedralGroup.r 2, DihedralGroup.sr j} : Set (DihedralGroup 4)) :
      Set (DihedralGroup 4)) =
      {DihedralGroup.r 0, DihedralGroup.r 2, DihedralGroup.sr j, DihedralGroup.sr (j + 2)} := by
  let C : Set (DihedralGroup 4) :=
    {DihedralGroup.r 0, DihedralGroup.r 2, DihedralGroup.sr j, DihedralGroup.sr (j + 2)}
  have hmul : ∀ {a b : DihedralGroup 4}, a ∈ C → b ∈ C → a * b ∈ C := by
    dsimp [C]; fin_cases j <;> decide
  have hinv : ∀ {a : DihedralGroup 4}, a ∈ C → a⁻¹ ∈ C := by
    dsimp [C]; fin_cases j <;> decide
  have hset : Subgroup.closure ({DihedralGroup.r 2, DihedralGroup.sr j} : Set (DihedralGroup 4)) =
      { carrier := C, one_mem' := Or.inl rfl, mul_mem' := hmul, inv_mem' := hinv } := by
    refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_
    · rintro x (rfl | rfl) <;> simp [C]
    · rintro x (rfl | rfl | rfl | rfl)
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
      · have heq : DihedralGroup.sr (j + 2) = DihedralGroup.r 2 * DihedralGroup.sr j := by
          fin_cases j <;> decide
        rw [heq]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))
  simpa [C] using congrArg SetLike.coe hset

private theorem card_closure_r_two_sr (j : ZMod 4) :
    Nat.card (Subgroup.closure ({DihedralGroup.r 2, DihedralGroup.sr j} :
      Set (DihedralGroup 4))) = 4 := by
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, coe_closure_r_two_sr j]
  have h1 : DihedralGroup.r (0 : ZMod 4) ∉
      ({DihedralGroup.r 2, DihedralGroup.sr j, DihedralGroup.sr (j + 2)} :
        Set (DihedralGroup 4)) := by fin_cases j <;> decide
  have h2 : DihedralGroup.r (2 : ZMod 4) ∉
      ({DihedralGroup.sr j, DihedralGroup.sr (j + 2)} : Set (DihedralGroup 4)) := by
    fin_cases j <;> decide
  have h3 : DihedralGroup.sr j ≠ DihedralGroup.sr (j + 2) := by fin_cases j <;> decide
  rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2, Set.ncard_pair h3]

private theorem isKleinFour_closure_r_two_sr (j : ZMod 4) :
    IsKleinFour (Subgroup.closure ({DihedralGroup.r 2, DihedralGroup.sr j} :
      Set (DihedralGroup 4))) where
  card_four := card_closure_r_two_sr j
  exponent_two := by
    have hdvd : Monoid.exponent (Subgroup.closure ({DihedralGroup.r 2, DihedralGroup.sr j} :
        Set (DihedralGroup 4))) ∣ 2 := by
      rw [Monoid.exponent_dvd]
      intro ⟨x, hx⟩
      simp only [orderOf_dvd_iff_pow_eq_one, Subtype.ext_iff, Subgroup.coe_pow,
        OneMemClass.coe_one]
      have hx' : x ∈ ({DihedralGroup.r 0, DihedralGroup.r 2,
          DihedralGroup.sr j, DihedralGroup.sr (j + 2)} : Set (DihedralGroup 4)) := by
        rwa [← coe_closure_r_two_sr j]
      clear hx
      fin_cases j <;> rcases hx' with rfl | rfl | rfl | rfl <;> decide
    refine (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left fun h1 => ?_
    rw [Monoid.exp_eq_one_iff, ← Finite.card_le_one_iff_subsingleton, card_closure_r_two_sr j]
      at h1
    omega

/-- The first Klein four-subgroup of `DihedralGroup 4`, generated by `r 2` and `sr 0`. -/
def dihedralFourKleinA : Subgroup (DihedralGroup 4) :=
  Subgroup.closure {DihedralGroup.r 2, DihedralGroup.sr 0}

/-- The second Klein four-subgroup of `DihedralGroup 4`, generated by `r 2` and `sr 1`. -/
def dihedralFourKleinB : Subgroup (DihedralGroup 4) :=
  Subgroup.closure {DihedralGroup.r 2, DihedralGroup.sr 1}

/-- Carrier set of `dihedralFourKleinA`: `{1, r 2, sr 0, sr 2}`. -/
theorem coe_dihedralFourKleinA :
    (dihedralFourKleinA : Set (DihedralGroup 4)) =
      {DihedralGroup.r 0, DihedralGroup.r 2, DihedralGroup.sr 0, DihedralGroup.sr 2} :=
  coe_closure_r_two_sr 0

/-- Carrier set of `dihedralFourKleinB`: `{1, r 2, sr 1, sr 3}`. -/
theorem coe_dihedralFourKleinB :
    (dihedralFourKleinB : Set (DihedralGroup 4)) =
      {DihedralGroup.r 0, DihedralGroup.r 2, DihedralGroup.sr 1, DihedralGroup.sr 3} :=
  coe_closure_r_two_sr 1

/-- `dihedralFourKleinA` has cardinality `4`. -/
theorem card_dihedralFourKleinA : Nat.card dihedralFourKleinA = 4 := card_closure_r_two_sr 0

/-- `dihedralFourKleinB` has cardinality `4`. -/
theorem card_dihedralFourKleinB : Nat.card dihedralFourKleinB = 4 := card_closure_r_two_sr 1

/-- `dihedralFourKleinA` is a Klein four-group. -/
theorem isKleinFour_dihedralFourKleinA : IsKleinFour dihedralFourKleinA :=
  isKleinFour_closure_r_two_sr 0

/-- `dihedralFourKleinB` is a Klein four-group. -/
theorem isKleinFour_dihedralFourKleinB : IsKleinFour dihedralFourKleinB :=
  isKleinFour_closure_r_two_sr 1

/-- `DihedralGroup 4` has exactly `3` subgroups of index `2`: the cyclic rotation subgroup
`⟨r 1⟩` and the two Klein four-subgroups `⟨r 2, sr 0⟩` and `⟨r 2, sr 1⟩`. -/
theorem index_eq_two_subgroups_dihedralFour :
    {H : Subgroup (DihedralGroup 4) | H.index = 2} =
      {Subgroup.zpowers (DihedralGroup.r 1), dihedralFourKleinA, dihedralFourKleinB} := by
  ext H
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hidx
    have hmul := H.index_mul_card
    rw [hidx, DihedralGroup.nat_card] at hmul
    have hcard : Nat.card H = 4 := by omega
    have hr2 : DihedralGroup.r (2 : ZMod 4) ∈ H := by
      have hsq : DihedralGroup.r (1 : ZMod 4) ^ 2 ∈ H := Subgroup.sq_mem_of_index_two hidx _
      simpa [DihedralGroup.r_pow] using hsq
    by_cases hr1 : DihedralGroup.r (1 : ZMod 4) ∈ H
    · left
      exact (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hr1)
        (by rw [hcard, Nat.card_zpowers, DihedralGroup.orderOf_r_one])).symm
    · have hr3 : DihedralGroup.r (3 : ZMod 4) ∉ H := fun h => hr1 <| by
        have hinv := H.inv_mem h
        have heq : (DihedralGroup.r (3 : ZMod 4))⁻¹ = DihedralGroup.r 1 := by decide
        rwa [heq] at hinv
      have hnotR : ∃ i : ZMod 4, DihedralGroup.sr i ∈ H := by
        by_contra hno
        push Not at hno
        have hsub : (H : Set (DihedralGroup 4)) ⊆ {DihedralGroup.r 0, DihedralGroup.r 2} := by
          rintro (j | i) hg
          · fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hg hr1 |
              exact absurd hg hr3
          · exact absurd hg (hno i)
        have hle2 : Nat.card H ≤ 2 := by
          rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq]
          exact (Set.ncard_le_ncard hsub).trans (Set.ncard_pair (by decide)).le
        omega
      obtain ⟨i, hi⟩ := hnotR
      have eqA (hsr0 : DihedralGroup.sr 0 ∈ H) : H = dihedralFourKleinA :=
        (Subgroup.eq_of_le_of_card_ge (H := dihedralFourKleinA) ((Subgroup.closure_le _).mpr <| by
          rintro x (rfl | rfl) <;> assumption) (by rw [hcard, card_dihedralFourKleinA])).symm
      have eqB (hsr1 : DihedralGroup.sr 1 ∈ H) : H = dihedralFourKleinB :=
        (Subgroup.eq_of_le_of_card_ge (H := dihedralFourKleinB) ((Subgroup.closure_le _).mpr <| by
          rintro x (rfl | rfl) <;> assumption) (by rw [hcard, card_dihedralFourKleinB])).symm
      fin_cases i
      · exact Or.inr (Or.inl (eqA hi))
      · exact Or.inr (Or.inr (eqB hi))
      · refine Or.inr (Or.inl (eqA ?_))
        have heq : DihedralGroup.sr (0 : ZMod 4) = DihedralGroup.r 2 * DihedralGroup.sr 2 := by
          decide
        rw [heq]; exact H.mul_mem hr2 hi
      · refine Or.inr (Or.inr (eqB ?_))
        have heq : DihedralGroup.sr (1 : ZMod 4) = DihedralGroup.r 2 * DihedralGroup.sr 3 := by
          decide
        rw [heq]; exact H.mul_mem hr2 hi
  · rintro (rfl | rfl | rfl)
    · rw [← dihedralRotations_four_eq_zpowers, TauCeti.index_dihedralRotations]
    · have h := dihedralFourKleinA.index_mul_card
      rw [card_dihedralFourKleinA, DihedralGroup.nat_card] at h; omega
    · have h := dihedralFourKleinB.index_mul_card
      rw [card_dihedralFourKleinB, DihedralGroup.nat_card] at h; omega

/-- `DihedralGroup 4` has exactly `3` subgroups of index `2`. -/
theorem ncard_index_eq_two_subgroups_dihedralFour :
    ({H : Subgroup (DihedralGroup 4) | H.index = 2}).ncard = 3 := by
  rw [index_eq_two_subgroups_dihedralFour]
  have h1 : Subgroup.zpowers (DihedralGroup.r (1 : ZMod 4)) ∉
      ({dihedralFourKleinA, dihedralFourKleinB} : Set (Subgroup (DihedralGroup 4))) := by
    rintro (h | h)
    · have hm : DihedralGroup.r (1 : ZMod 4) ∈ (dihedralFourKleinA : Set (DihedralGroup 4)) :=
        h ▸ Subgroup.mem_zpowers _
      rw [coe_dihedralFourKleinA] at hm; revert hm; decide
    · have hm : DihedralGroup.r (1 : ZMod 4) ∈ (dihedralFourKleinB : Set (DihedralGroup 4)) :=
        h ▸ Subgroup.mem_zpowers _
      rw [coe_dihedralFourKleinB] at hm; revert hm; decide
  have h2 : dihedralFourKleinA ≠ dihedralFourKleinB := by
    intro h
    have hm : DihedralGroup.sr (0 : ZMod 4) ∈ (dihedralFourKleinB : Set (DihedralGroup 4)) := by
      rw [← h]; exact Subgroup.subset_closure (by simp)
    rw [coe_dihedralFourKleinB] at hm; revert hm; decide
  rw [Set.ncard_insert_of_notMem h1, Set.ncard_pair h2]

private theorem card_dihedralFour_quotient_center :
    Nat.card (DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) = 4 := by
  have h := (Subgroup.center (DihedralGroup 4)).card_mul_index
  rw [card_center_dihedralFour, DihedralGroup.nat_card] at h
  change 2 * Nat.card (DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) = 8 at h
  omega

/-- The quotient `DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)` is a Klein four-group
(elementary abelian of order `4` and exponent `2`). -/
theorem isKleinFour_dihedralFour_quotient_center :
    IsKleinFour (DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) where
  card_four := card_dihedralFour_quotient_center
  exponent_two := by
    have hdvd : Monoid.exponent (DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) ∣ 2 := by
      apply Monoid.exponent_dvd_of_forall_pow_eq_one
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, center_dihedralFour_eq_zpowers]
      have hsq : ∀ x : DihedralGroup 4, x ^ 2 = 1 ∨ x ^ 2 = DihedralGroup.r 2 := by decide
      rcases hsq g with h | h
      · rw [h]; exact Subgroup.one_mem _
      · rw [h]; exact Subgroup.mem_zpowers _
    refine (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left fun h1 => ?_
    rw [Monoid.exp_eq_one_iff, ← Finite.card_le_one_iff_subsingleton,
      card_dihedralFour_quotient_center] at h1
    omega

/-- The quotient `DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)` is isomorphic to
`Multiplicative (ZMod 2 × ZMod 2)`. -/
theorem nonempty_mulEquiv_dihedralFour_quotient_center_zmodTwoProd :
    Nonempty ((DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) ≃*
      Multiplicative (ZMod 2 × ZMod 2)) :=
  let _ := isKleinFour_dihedralFour_quotient_center
  IsKleinFour.nonempty_mulEquiv

end Papers.arxiv_2207_06575
