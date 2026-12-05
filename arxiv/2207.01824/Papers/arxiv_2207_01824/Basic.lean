module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoghan McDowell, "Large $p$-core
   $p'$-partitions and walks on the additive residue graph", arXiv:2207.01824,
   https://arxiv.org/abs/2207.01824. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.CorePartition
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $p'$-Partitions, $p$-Abacus Bead Multiplicities, and Size Formula

This module formalizes Section 1 and Section 2.1 of Eoghan McDowell,
*Large $p$-core $p'$-partitions and walks on the additive residue graph* (`arXiv:2207.01824`),
representing $p$-abaci with a gap in position $0$ directly via the first-column hook $\beta$-set
`YoungDiagram.betaSet` of a partition `Nat.Partition n`.

## Main declarations

- `Papers.«arxiv-2207.01824».IsPPrimePartition`: predicate that no part of a partition is
  divisible by $p$.
- `Papers.«arxiv-2207.01824».IsPCorePPrime`: combined predicate for $p$-core $p'$-partitions.
- `Papers.«arxiv-2207.01824».beadMult`: $i$-th bead multiplicity on the $p$-abacus with a gap at
  position $0$ (Definition 2.1).
- `Papers.«arxiv-2207.01824».abacusBetaSet`, `Papers.«arxiv-2207.01824».ofBeadMult`:
  reconstruction of a $p$-core partition from its bead multiplicities $(b_1, \dots, b_{p-1})$.
- `Papers.«arxiv-2207.01824».card_parts_eq_sum_beadMult`,
  `Papers.«arxiv-2207.01824».two_mul_card_eq_of_isCore`,
  `Papers.«arxiv-2207.01824».card_rat_eq_of_isCore`: length and size formulas for a $p$-core
  partition in terms of its bead multiplicities (Lemma 2.2).

## Source correspondence

Source file: `p-core_pprime-partitions_arxiv2.tex`
(`arXiv:2207.01824v2`):

- Section 1: `IsPPrimePartition`, `IsPCorePPrime`.
- `\label{def:bead_multiplicities}`: `beadMult`, `beadMult_def`.
- `\label{lemma:size_formula}`: `card_parts_eq_sum_beadMult`, `two_mul_card_eq_of_isCore`,
  `card_rat_eq_of_isCore`.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2207_01824

/-! ### $p'$-partitions and $p$-core $p'$-partitions -/

/-- A partition `μ : Nat.Partition n` is a **$p'$-partition** if none of its parts is divisible by
`p`. -/
def IsPPrimePartition (p : ℕ) {n : ℕ} (μ : Nat.Partition n) : Prop :=
  ∀ a ∈ μ.parts, ¬ (p ∣ a)

/-- Characterization of `IsPPrimePartition`: no part of `μ` is divisible by `p`. -/
@[simp]
theorem isPPrimePartition_iff {p n : ℕ} {μ : Nat.Partition n} :
    IsPPrimePartition p μ ↔ ∀ a ∈ μ.parts, ¬ (p ∣ a) :=
  Iff.rfl

/-- Decidability of `IsPPrimePartition`. -/
instance instDecidableIsPPrimePartition (p : ℕ) {n : ℕ} (μ : Nat.Partition n) :
    Decidable (IsPPrimePartition p μ) :=
  Multiset.decidableForallMultiset

/-- Every partition of `0` is a $p'$-partition. -/
theorem isPPrimePartition_zero (p : ℕ) (μ : Nat.Partition 0) : IsPPrimePartition p μ := by
  intro a ha
  rw [Nat.Partition.partition_zero_parts] at ha
  exact False.elim (Multiset.notMem_zero a ha)

/-- For `n < p`, every partition of `n` is a $p'$-partition. -/
theorem isPPrimePartition_of_lt {n p : ℕ} (hnp : n < p) (μ : Nat.Partition n) :
    IsPPrimePartition p μ := by
  intro a ha hdvd
  have hpos : 0 < a := μ.parts_pos ha
  have hle : a ≤ n := μ.le_of_mem_parts ha
  have hp_le : p ≤ a := Nat.le_of_dvd hpos hdvd
  omega

/-- A partition `μ : Nat.Partition n` is a **$p$-core $p'$-partition** if it is both a $p$-core
(`Nat.Partition.IsCore`) and a $p'$-partition (`IsPPrimePartition`). -/
def IsPCorePPrime (p : ℕ) {n : ℕ} (μ : Nat.Partition n) : Prop :=
  μ.IsCore p ∧ IsPPrimePartition p μ

/-- Characterization of `IsPCorePPrime`. -/
@[simp]
theorem isPCorePPrime_iff {p n : ℕ} {μ : Nat.Partition n} :
    IsPCorePPrime p μ ↔ μ.IsCore p ∧ IsPPrimePartition p μ :=
  Iff.rfl

/-- Decidability of `IsPCorePPrime`. -/
instance instDecidableIsPCorePPrime (p : ℕ) {n : ℕ} (μ : Nat.Partition n) :
    Decidable (IsPCorePPrime p μ) :=
  instDecidableAnd

/-- The empty partition of `0` is a $p$-core $p'$-partition for every `p`. -/
theorem isPCorePPrime_zero (p : ℕ) (μ : Nat.Partition 0) : IsPCorePPrime p μ :=
  ⟨Nat.Partition.isCore_of_zero p μ, isPPrimePartition_zero p μ⟩

/-! ### Bead multiplicities on the $p$-abacus with a gap at $0$ -/

/-- The **$i$-th bead multiplicity** `beadMult p μ i` of a partition `μ` on the $p$-abacus with a
gap at position `0`, defined as the number of first-column hook $\beta$-numbers $h \in \beta(\mu)$
satisfying $h \bmod p = i$. -/
def beadMult (p : ℕ) {n : ℕ} (μ : Nat.Partition n) (i : ℕ) : ℕ :=
  #{h ∈ μ.betaSet | h % p = i}

/-- Definitional formula for `beadMult`. -/
theorem beadMult_def (p : ℕ) {n : ℕ} (μ : Nat.Partition n) (i : ℕ) :
    beadMult p μ i = #{h ∈ μ.betaSet | h % p = i} :=
  rfl

/-- For `1 ≤ p`, a $p$-core partition has zero beads on runner `0` of the $p$-abacus with a gap at
position `0`. -/
theorem beadMult_zero_eq_zero {p n : ℕ} (hp : 1 ≤ p) {μ : Nat.Partition n} (hcore : μ.IsCore p) :
    beadMult p μ 0 = 0 := by
  rw [beadMult_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro h hh hmod
  have hchar := (YoungDiagram.isCore_iff_betaSet hp).mp hcore
  exact hchar.1 h hh (Nat.dvd_of_mod_eq_zero hmod)

private theorem sub_mul_mem_betaSet_of_isCore {p n i : ℕ} (hp : 1 ≤ p) (hi : 0 < i)
    {μ : Nat.Partition n} (hcore : μ.IsCore p) :
    ∀ (d j : ℕ), (j + d) * p + i ∈ μ.betaSet → j * p + i ∈ μ.betaSet
  | 0, j, h => by simpa using h
  | d + 1, j, h => by
    have hchar := (YoungDiagram.isCore_iff_betaSet hp).mp hcore
    have heq_add : (j + (d + 1)) * p + i = ((j + d) * p + i) + p := by ring
    have hgt : p < (j + (d + 1)) * p + i := by omega
    have hsub := hchar.2 ((j + (d + 1)) * p + i) h hgt
    have heq : (j + (d + 1)) * p + i - p = (j + d) * p + i := by
      rw [heq_add]
      exact Nat.add_sub_cancel _ _
    exact sub_mul_mem_betaSet_of_isCore hp hi hcore d j (heq ▸ hsub)

private theorem div_mul_add_mod_eq (m p : ℕ) : (m / p) * p + m % p = m := by
  rw [Nat.mul_comm]
  exact Nat.div_add_mod m p

private theorem mul_add_mem_betaSet_of_lt_beadMult {p n i k : ℕ} (hp : 1 ≤ p) (hi : 0 < i)
    {μ : Nat.Partition n} (hcore : μ.IsCore p) (hk : k < beadMult p μ i) :
    k * p + i ∈ μ.betaSet := by
  set S := {h ∈ μ.betaSet | h % p = i}
  have hdown : ∀ m ∈ S, ∀ j : ℕ, j ≤ m / p → j * p + i ∈ μ.betaSet := by
    intro m hm j hj
    simp only [S, Finset.mem_filter] at hm
    obtain ⟨hmβ, hmod⟩ := hm
    have hdiv : (m / p) * p + i = m := hmod ▸ div_mul_add_mod_eq m p
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    exact sub_mul_mem_betaSet_of_isCore hp hi hcore d j (by rw [← hd, hdiv]; exact hmβ)
  by_contra hnot
  have hsub : S ⊆ (Finset.range k).image (fun j ↦ j * p + i) := by
    intro m hm
    rw [Finset.mem_image]
    have hm' := Finset.mem_filter.mp hm
    have hdiv : (m / p) * p + i = m := hm'.2 ▸ div_mul_add_mod_eq m p
    refine ⟨m / p, Finset.mem_range.mpr ?_, hdiv⟩
    by_contra hge
    exact hnot (hdown m hm k (by omega))
  have hcard : S.card ≤ k :=
    (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
  have hk' : k < S.card := hk
  omega

/-- For `1 ≤ p`, an element `h` belongs to `μ.betaSet` of a $p$-core partition `μ` if and only if
`h = k * p + i` for some `i ∈ Finset.Ico 1 p` and `k < beadMult p μ i`. -/
theorem mem_betaSet_iff_of_isCore {p n h : ℕ} (hp : 1 ≤ p) {μ : Nat.Partition n}
    (hcore : μ.IsCore p) :
    h ∈ μ.betaSet ↔ ∃ i ∈ Finset.Ico 1 p, ∃ k < beadMult p μ i, h = k * p + i := by
  have hchar := (YoungDiagram.isCore_iff_betaSet hp).mp hcore
  constructor
  · intro hh
    have hndvd := hchar.1 h hh
    have hmod_ne : h % p ≠ 0 := fun hz ↦ hndvd (Nat.dvd_of_mod_eq_zero hz)
    have hmod_lt : h % p < p := Nat.mod_lt h hp
    have hi : h % p ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, hmod_lt⟩
    set i := h % p
    set S := {x ∈ μ.betaSet | x % p = i}
    have hdiv : (h / p) * p + i = h := div_mul_add_mod_eq h p
    have hinj : Set.InjOn (fun j : ℕ ↦ j * p + i) ↑(Finset.range (h / p + 1)) := by
      intro a _ b _ hab
      nlinarith
    have hsub : (Finset.range (h / p + 1)).image (fun j ↦ j * p + i) ⊆ S := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [S, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hj)
        exact sub_mul_mem_betaSet_of_isCore hp (by omega) hcore d j (by rw [← hd, hdiv]; exact hh)
      · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hmod_lt]
    have hcard : h / p + 1 ≤ S.card := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at this
    have hS : S.card = beadMult p μ i := rfl
    exact ⟨i, hi, h / p, by omega, hdiv.symm⟩
  · rintro ⟨i, hi, k, hk, rfl⟩
    have hi1 : 0 < i := by
      have := (Finset.mem_Ico.mp hi).1
      omega
    exact mul_add_mem_betaSet_of_lt_beadMult hp hi1 hcore hk

/-- The $\beta$-set reconstructed from a bead-multiplicity function `b : ℕ → ℕ` on `1 ≤ i < p`. -/
def abacusBetaSet (p : ℕ) (b : ℕ → ℕ) : Finset ℕ :=
  (Finset.Ico 1 p).biUnion fun i ↦ (Finset.range (b i)).image fun k ↦ k * p + i

/-- Definitional formula for `abacusBetaSet`. -/
theorem abacusBetaSet_def (p : ℕ) (b : ℕ → ℕ) :
    abacusBetaSet p b =
      (Finset.Ico 1 p).biUnion fun i ↦ (Finset.range (b i)).image fun k ↦ k * p + i :=
  rfl

/-- Membership characterization for `abacusBetaSet`. -/
@[simp]
theorem mem_abacusBetaSet_iff {p h : ℕ} {b : ℕ → ℕ} :
    h ∈ abacusBetaSet p b ↔ ∃ i ∈ Finset.Ico 1 p, ∃ k < b i, h = k * p + i := by
  simp [abacusBetaSet_def, eq_comm]

/-- For `1 ≤ p`, every element of `abacusBetaSet p b` is strictly positive. -/
theorem pos_of_mem_abacusBetaSet {p h : ℕ} {b : ℕ → ℕ} (hh : h ∈ abacusBetaSet p b) : 0 < h := by
  obtain ⟨i, hi, k, _, rfl⟩ := mem_abacusBetaSet_iff.mp hh
  have hi1 := (Finset.mem_Ico.mp hi).1
  omega

/-- For `1 ≤ p`, the Young diagram reconstructed from `abacusBetaSet p b` is a $p$-core. -/
theorem isCore_ofBetaSet_abacusBetaSet {p : ℕ} (hp : 1 ≤ p) (b : ℕ → ℕ) :
    (YoungDiagram.ofBetaSet (abacusBetaSet p b)).IsCore p := by
  rw [YoungDiagram.isCore_iff_betaSet hp,
    YoungDiagram.betaSet_ofBetaSet (fun _ hx ↦ pos_of_mem_abacusBetaSet hx)]
  refine ⟨?_, ?_⟩
  · intro h hh hdvd
    obtain ⟨i, hi, k, _, rfl⟩ := mem_abacusBetaSet_iff.mp hh
    obtain ⟨hi1, hip⟩ := Finset.mem_Ico.mp hi
    have hmod : (k * p + i) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hip] at hmod
    omega
  · intro h hh hlt
    obtain ⟨i, hi, k, hk, rfl⟩ := mem_abacusBetaSet_iff.mp hh
    obtain ⟨hi1, hip⟩ := Finset.mem_Ico.mp hi
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      omega
    refine mem_abacusBetaSet_iff.mpr ⟨i, hi, k - 1, by omega, ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk_pos
    have heq_add : (1 + m) * p + i = (m * p + i) + p := by ring
    rw [heq_add, Nat.add_sub_cancel, Nat.add_sub_cancel_left]

/-- The $p$-core partition (paired with its size) reconstructed from bead multiplicities
`b : ℕ → ℕ`. -/
def ofBeadMult (p : ℕ) (b : ℕ → ℕ) : Σ n : ℕ, Nat.Partition n :=
  ⟨(YoungDiagram.ofBetaSet (abacusBetaSet p b)).card,
    YoungDiagram.toPartition (YoungDiagram.ofBetaSet (abacusBetaSet p b)) rfl⟩

/-- Definitional formula for `ofBeadMult`. -/
theorem ofBeadMult_def (p : ℕ) (b : ℕ → ℕ) :
    ofBeadMult p b = ⟨(YoungDiagram.ofBetaSet (abacusBetaSet p b)).card,
      YoungDiagram.toPartition (YoungDiagram.ofBetaSet (abacusBetaSet p b)) rfl⟩ :=
  rfl

/-- For `1 ≤ p`, `ofBeadMult p b` is always a $p$-core partition. -/
theorem isCore_ofBeadMult {p : ℕ} (hp : 1 ≤ p) (b : ℕ → ℕ) : (ofBeadMult p b).2.IsCore p := by
  rw [Nat.Partition.isCore_iff, ofBeadMult_def, YoungDiagram.ofPartition_toPartition]
  exact isCore_ofBetaSet_abacusBetaSet hp b

/-- For `1 ≤ p` and `i ∈ Finset.Ico 1 p`, the $i$-th bead multiplicity of `ofBeadMult p b` equals
`b i`. -/
theorem beadMult_ofBeadMult {p i : ℕ} (hi : i ∈ Finset.Ico 1 p) (b : ℕ → ℕ) :
    beadMult p (ofBeadMult p b).2 i = b i := by
  have hβ : (ofBeadMult p b).2.betaSet = abacusBetaSet p b := by
    rw [Nat.Partition.betaSet_def, ofBeadMult_def, YoungDiagram.ofPartition_toPartition,
      YoungDiagram.betaSet_ofBetaSet (fun _ hx ↦ pos_of_mem_abacusBetaSet hx)]
  rw [beadMult_def, hβ]
  obtain ⟨hi1, hip⟩ := Finset.mem_Ico.mp hi
  have heq : {h ∈ abacusBetaSet p b | h % p = i} =
      (Finset.range (b i)).image (fun k ↦ k * p + i) := by
    ext h
    simp only [Finset.mem_filter, mem_abacusBetaSet_iff, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨j, hj, k, hk, rfl⟩, hmod⟩
      obtain ⟨_, hjp⟩ := Finset.mem_Ico.mp hj
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hjp] at hmod
      subst hmod
      exact ⟨k, hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨⟨i, hi, k, hk, rfl⟩, ?_⟩
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hip]
  rw [heq, Finset.card_image_of_injective _ (fun a c hac ↦ by nlinarith), Finset.card_range]

/-- For `1 ≤ p`, any $p$-core partition `μ` is recovered by `ofBeadMult p (beadMult p μ)`. -/
theorem ofBeadMult_beadMult {p n : ℕ} (hp : 1 ≤ p) {μ : Nat.Partition n} (hcore : μ.IsCore p) :
    ofBeadMult p (beadMult p μ) = ⟨n, μ⟩ := by
  have hβ : abacusBetaSet p (beadMult p μ) = μ.betaSet := by
    ext h
    rw [mem_abacusBetaSet_iff, mem_betaSet_iff_of_isCore hp hcore]
  have hdiag : YoungDiagram.ofBetaSet (abacusBetaSet p (beadMult p μ)) =
      YoungDiagram.ofPartition μ := by
    rw [hβ, Nat.Partition.betaSet_def, YoungDiagram.ofBetaSet_betaSet]
  have hcard : (YoungDiagram.ofBetaSet (abacusBetaSet p (beadMult p μ))).card = n := by
    rw [hdiag, YoungDiagram.card_ofPartition]
  rw [ofBeadMult_def]
  revert hdiag hcard
  generalize YoungDiagram.ofBetaSet (abacusBetaSet p (beadMult p μ)) = D
  rintro hdiag rfl
  refine Sigma.ext rfl (heq_of_eq (Nat.Partition.ext ?_))
  change (D.toPartition rfl).parts = μ.parts
  have hrow : (D.rowLens : Multiset ℕ) =
      ((YoungDiagram.ofPartition μ).rowLens : Multiset ℕ) :=
    congrArg (fun E : YoungDiagram ↦ (E.rowLens : Multiset ℕ)) hdiag
  rw [YoungDiagram.toPartition_parts, hrow, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    Multiset.sort_eq]

/-! ### Lemma 2.2: Length and size of a $p$-core partition from bead multiplicities -/

private theorem betaSet_eq_biUnion_of_isCore {p n : ℕ} (hp : 1 ≤ p) {μ : Nat.Partition n}
    (hcore : μ.IsCore p) :
    μ.betaSet = (Finset.Ico 1 p).biUnion
      fun i ↦ (Finset.range (beadMult p μ i)).image fun k ↦ k * p + i := by
  ext h
  rw [mem_betaSet_iff_of_isCore hp hcore, Finset.mem_biUnion]
  simp [eq_comm]

private theorem pairwiseDisjoint_runner_images (p : ℕ) (b : ℕ → ℕ) :
    ((Finset.Ico 1 p : Set ℕ)).PairwiseDisjoint
      fun i ↦ (Finset.range (b i)).image fun k ↦ k * p + i := by
  intro i hi j hj hij
  rw [Function.onFun, Finset.disjoint_left]
  intro x hxi hxj
  simp only [Finset.mem_coe, Finset.mem_Ico] at hi hj
  simp only [Finset.mem_image, Finset.mem_range] at hxi hxj
  obtain ⟨k₁, _, rfl⟩ := hxi
  obtain ⟨k₂, _, heq⟩ := hxj
  have hmod := congrArg (· % p) heq
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj.2,
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi.2] at hmod
  exact hij hmod.symm

/-- **Lemma 2.2 (part 1)**: For `1 ≤ p`, the number of parts $\ell(\lambda)$ of a $p$-core
partition $\lambda$ equals the sum $\sum_{i=1}^{p-1} b_i$ of its bead multiplicities. -/
theorem card_parts_eq_sum_beadMult {p n : ℕ} (hp : 1 ≤ p) {μ : Nat.Partition n}
    (hcore : μ.IsCore p) :
    μ.parts.card = ∑ i ∈ Finset.Ico 1 p, beadMult p μ i := by
  have hcard : μ.parts.card = μ.betaSet.card := by
    rw [Nat.Partition.betaSet_def, YoungDiagram.card_betaSet, YoungDiagram.colLen_zero_ofPartition]
  rw [hcard, betaSet_eq_biUnion_of_isCore hp hcore,
    Finset.card_biUnion (pairwiseDisjoint_runner_images p (beadMult p μ))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.card_image_of_injective _ (fun a c hac ↦ by nlinarith), Finset.card_range]

private theorem two_mul_sum_runner_int (p b i : ℕ) :
    2 * ((∑ k ∈ Finset.range b, (k * p + i) : ℕ) : ℤ) =
      (p : ℤ) * (b : ℤ) ^ 2 - (p : ℤ) * (b : ℤ) + 2 * (i : ℤ) * (b : ℤ) := by
  have hnat : ∑ k ∈ Finset.range b, (k * p + i) =
      (∑ k ∈ Finset.range b, k) * p + b * i := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
      smul_eq_mul]
  have hrange : 2 * ∑ k ∈ Finset.range b, k = b * (b - 1) := by
    have := Finset.sum_range_id_mul_two b
    omega
  have h2nat : 2 * ∑ k ∈ Finset.range b, (k * p + i) = b * (b - 1) * p + 2 * b * i := by
    calc 2 * ∑ k ∈ Finset.range b, (k * p + i)
      _ = (2 * ∑ k ∈ Finset.range b, k) * p + 2 * b * i := by rw [hnat]; ring
      _ = b * (b - 1) * p + 2 * b * i := by rw [hrange]
  have hcast : ((2 * ∑ k ∈ Finset.range b, (k * p + i) : ℕ) : ℤ) =
      ((b * (b - 1) * p + 2 * b * i : ℕ) : ℤ) := by
    exact_mod_cast h2nat
  rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
  push_cast at hcast
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rw [Nat.cast_sub hb] at hcast
    push_cast at hcast ⊢
    linarith

/-- **Lemma 2.2 (integer cleared-denominator form)**: For `1 ≤ p` and a $p$-core partition
`μ : Nat.Partition n` with $\ell = \ell(\mu)$ and bead multiplicities
$b_i = \mathrm{beadMult}\,p\,\mu\,i$,
$$2n = \ell(1 - \ell - p) + p \sum_{i=1}^{p-1} b_i^2 + 2 \sum_{i=1}^{p-1} i b_i.$$ -/
theorem two_mul_card_eq_of_isCore {p n : ℕ} (hp : 1 ≤ p) {μ : Nat.Partition n}
    (hcore : μ.IsCore p) :
    2 * (n : ℤ) =
      (μ.parts.card : ℤ) * (1 - (μ.parts.card : ℤ) - (p : ℤ)) +
        (p : ℤ) * ∑ i ∈ Finset.Ico 1 p, (beadMult p μ i : ℤ) ^ 2 +
        2 * ∑ i ∈ Finset.Ico 1 p, (i : ℤ) * (beadMult p μ i : ℤ) := by
  have hβ_sum := YoungDiagram.card_add_choose_two_betaSet (YoungDiagram.ofPartition μ)
  rw [YoungDiagram.card_ofPartition, YoungDiagram.card_betaSet,
    YoungDiagram.colLen_zero_ofPartition] at hβ_sum
  have hsum_nat : ∑ h ∈ μ.betaSet, h =
      ∑ i ∈ Finset.Ico 1 p, ∑ k ∈ Finset.range (beadMult p μ i), (k * p + i) := by
    rw [betaSet_eq_biUnion_of_isCore hp hcore,
      Finset.sum_biUnion (pairwiseDisjoint_runner_images p (beadMult p μ))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_image (fun a _ c _ hac ↦ by nlinarith)]
  have h2_sum : 2 * (∑ h ∈ μ.betaSet, (h : ℤ)) =
      (p : ℤ) * ∑ i ∈ Finset.Ico 1 p, (beadMult p μ i : ℤ) ^ 2 -
        (p : ℤ) * (μ.parts.card : ℤ) +
        2 * ∑ i ∈ Finset.Ico 1 p, (i : ℤ) * (beadMult p μ i : ℤ) := by
    rw [← Nat.cast_sum, hsum_nat, Nat.cast_sum, Finset.mul_sum]
    simp_rw [two_mul_sum_runner_int]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      card_parts_eq_sum_beadMult hp hcore, Nat.cast_sum]
    have hmul : ∑ i ∈ Finset.Ico 1 p, 2 * (i : ℤ) * (beadMult p μ i : ℤ) =
        2 * ∑ i ∈ Finset.Ico 1 p, (i : ℤ) * (beadMult p μ i : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hchoose : 2 * (Nat.choose μ.parts.card 2 : ℤ) =
      (μ.parts.card : ℤ) * ((μ.parts.card : ℤ) - 1) := by
    have hnat : 2 * Nat.choose μ.parts.card 2 = μ.parts.card * (μ.parts.card - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self μ.parts.card).two_dvd
    have hcast : ((2 * Nat.choose μ.parts.card 2 : ℕ) : ℤ) =
        ((μ.parts.card * (μ.parts.card - 1) : ℕ) : ℤ) := by exact_mod_cast hnat
    push_cast at hcast
    rcases Nat.eq_zero_or_pos μ.parts.card with h0 | hpos
    · simp [h0]
    · rw [Nat.cast_sub hpos] at hcast
      push_cast at hcast
      linarith
  have hβ_int : 2 * (n : ℤ) + 2 * (Nat.choose μ.parts.card 2 : ℤ) =
      2 * ∑ h ∈ μ.betaSet, (h : ℤ) := by
    have hnat2 : 2 * n + 2 * Nat.choose μ.parts.card 2 = 2 * ∑ h ∈ μ.betaSet, h := by
      calc 2 * n + 2 * Nat.choose μ.parts.card 2
        _ = 2 * (n + Nat.choose μ.parts.card 2) := by ring
        _ = 2 * ∑ h ∈ μ.betaSet, h := by rw [hβ_sum]; rfl
    have hcast2 : ((2 * n + 2 * Nat.choose μ.parts.card 2 : ℕ) : ℤ) =
        ((2 * ∑ h ∈ μ.betaSet, h : ℕ) : ℤ) := by exact_mod_cast hnat2
    push_cast at hcast2
    exact hcast2
  linarith

/-- **Lemma 2.2 (rational formula)**: For `1 ≤ p` and a $p$-core partition `μ : Nat.Partition n`
with $\ell = \ell(\mu)$ and bead multiplicities $b_i = \mathrm{beadMult}\,p\,\mu\,i$,
$$|\mu| = \frac{1}{2}\ell(1 - \ell - p) + \frac{p}{2}\sum_{i=1}^{p-1} b_i^2 +
  \sum_{i=1}^{p-1} i b_i.$$ -/
theorem card_rat_eq_of_isCore {p n : ℕ} (hp : 1 ≤ p) {μ : Nat.Partition n}
    (hcore : μ.IsCore p) :
    (n : ℚ) =
      (1 / 2 : ℚ) * (μ.parts.card : ℚ) * (1 - (μ.parts.card : ℚ) - (p : ℚ)) +
        ((p : ℚ) / 2) * ∑ i ∈ Finset.Ico 1 p, (beadMult p μ i : ℚ) ^ 2 +
        ∑ i ∈ Finset.Ico 1 p, (i : ℚ) * (beadMult p μ i : ℚ) := by
  have h2 : (2 * (n : ℤ) : ℚ) =
      ((μ.parts.card : ℤ) * (1 - (μ.parts.card : ℤ) - (p : ℤ)) +
        (p : ℤ) * ∑ i ∈ Finset.Ico 1 p, (beadMult p μ i : ℤ) ^ 2 +
        2 * ∑ i ∈ Finset.Ico 1 p, (i : ℤ) * (beadMult p μ i : ℤ) : ℚ) := by
    exact_mod_cast two_mul_card_eq_of_isCore hp hcore
  push_cast at h2
  linarith

end Papers.arxiv_2207_01824
