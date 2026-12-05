module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Price, Kasper Peeters, Marija
   Zamaklar, "Hiding canonicalisation in tensor computer algebra", arXiv:2208.11946,
   https://arxiv.org/abs/2208.11946. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Papers.arxiv_2208_11946.Defs
public import TauCeti.RepresentationTheory.Symmetric.Symmetrizer

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adjacency Contraction Storage and Symmetrization Optimisations

This module formalizes the dummy-index-agnostic adjacency storage format and symmetrization
optimisations from Sections 2.7.1, 2.7.2, 2.7.4, and 2.8 of Dominic Price, Kasper Peeters, and
Marija Zamaklar, *"Hiding canonicalisation in tensor computer algebra"* (`arXiv:2208.11946`):

* **Dummy-index relabelling invariance** (Section 2.7.1, `main.tex:879-909`, `1209-1211`):
  `SlotAssignment`, `SlotAssignment.toAdjacency`, and `toAdjacency_relabelDummy`.
* **Worked `R_{a b c d} F_{c d}` symmetrization** (Section 2.7.2, `main.tex:889-987`):
  `adj_R_abcd_F_cd` and exact verification of the 2-, 4-, 8-, and 16-term projections.
* **Symmetrization of `S_{a b a b}`** (Section 2.8, `main.tex:1182-1184`):
  `symmetrizer_S_abab_eq_three_terms`, verifying the exact three-contraction orbit decomposition
  `(1/3)(S_{aabb} + S_{abab} + S_{abba})` (formalization note for `main.tex:1184`).
* **Symmetrization optimisations** (Section 2.7.4, `main.tex:1094-1150`):
  * Disjoint commutation (`commute_symmetrizerOn_of_disjoint`,
    `commute_antisymmetrizerOn_of_disjoint`, `commute_symmetrizerOn_antisymmetrizerOn_of_disjoint`).
  * Contracted-block cancellation (`antisymmetrizerOn_contracted_cancel`,
    `symmetrizerOn_contracted_cancel`, `symmetrizerOn_antisymmetrizerOn_contracted_eq_zero`).
  * Isolated free-index block sorting and dropping (`antisymmetrizerOn_sort_free_block`,
    `symmetrizerOn_sort_free_block`, `isolated_free_block_drop_antisym_iff`,
    `isolated_free_block_drop_sym_iff`).
  * Concrete application to `R^μ_{νρλ} F_μ^ν ε^{ijlk}` (`example_RF_eps_optimisation`).
-/

public section

namespace Papers.arxiv_2208_11946

open scoped BigOperators
open TauCeti

/-! ### Dummy-Index Relabelling Invariance (Section 2.7.1) -/

/-- A concrete index assignment of `m` tensor slots to free indices `F` and paired dummy index names
`D`: every dummy index occurring in the monomial appears in exactly two distinct slots
(Section 2.7.1 of `arXiv:2208.11946`). -/
@[ext]
structure SlotAssignment (m : ℕ) (F D : Type*) where
  /-- The free or dummy index placed in each slot. -/
  index : Fin m → F ⊕ D
  /-- Every dummy index occurring in slot `i` has a unique partner slot `j ≠ i` with the same name.
  -/
  dummy_unique_partner : ∀ i d, index i = Sum.inr d → ∃! j : Fin m, j ≠ i ∧ index j = Sum.inr d

namespace SlotAssignment

variable {m : ℕ} {F D D' : Type*}

private noncomputable def slotOfIndex (s : SlotAssignment m F D) (i : Fin m) : F ⊕ Fin m :=
  match h : s.index i with
  | Sum.inl f => Sum.inl f
  | Sum.inr d => Sum.inr (Classical.choose (s.dummy_unique_partner i d h))

private theorem slotOfIndex_inl {s : SlotAssignment m F D} {i : Fin m} {f : F}
    (h : s.index i = Sum.inl f) : slotOfIndex s i = Sum.inl f := by
  unfold slotOfIndex
  split <;> simp_all

private theorem slotOfIndex_inr {s : SlotAssignment m F D} {i : Fin m} {d : D}
    (h : s.index i = Sum.inr d) :
    slotOfIndex s i = Sum.inr (Classical.choose (s.dummy_unique_partner i d h)) := by
  unfold slotOfIndex
  split
  · simp_all
  · rename_i d' heq
    have hd : d = d' := Sum.inr.inj (h.symm.trans heq)
    subst hd
    rfl

/-- Converts a named `SlotAssignment` into the dummy-agnostic `Adjacency` representation by
replacing each dummy index name with a pointer to its unique partner slot. -/
noncomputable def toAdjacency (s : SlotAssignment m F D) : Adjacency m F where
  slot := slotOfIndex s
  ne_self i j hj := by
    cases hi : s.index i with
    | inl f =>
      rw [slotOfIndex_inl hi] at hj
      cases hj
    | inr d =>
      rw [slotOfIndex_inr hi] at hj
      cases hj
      exact (Classical.choose_spec (s.dummy_unique_partner i d hi)).1.1
  invol i j hj := by
    cases hi : s.index i with
    | inl f =>
      rw [slotOfIndex_inl hi] at hj
      cases hj
    | inr d =>
      rw [slotOfIndex_inr hi] at hj
      cases hj
      have hspec := Classical.choose_spec (s.dummy_unique_partner i d hi)
      set j := Classical.choose (s.dummy_unique_partner i d hi)
      have hj_idx : s.index j = Sum.inr d := hspec.1.2
      rw [slotOfIndex_inr hj_idx]
      congr 1
      have hspec_j := Classical.choose_spec (s.dummy_unique_partner j d hj_idx)
      exact (hspec_j.2 i ⟨hspec.1.1.symm, hi⟩).symm

/-- Relabels all dummy index names in a `SlotAssignment` by a bijection `e : D ≃ D'`. -/
def relabelDummy (e : D ≃ D') (s : SlotAssignment m F D) : SlotAssignment m F D' where
  index i := Sum.map id e (s.index i)
  dummy_unique_partner i d' hd' := by
    cases hi : s.index i with
    | inl f => simp [hi] at hd'
    | inr d =>
      simp only [hi, Sum.map_inr, Sum.inr.injEq] at hd'
      subst hd'
      obtain ⟨j, ⟨hne, hj⟩, huniq⟩ := s.dummy_unique_partner i d hi
      refine ⟨j, ⟨hne, by simp [hj]⟩, fun k ⟨hkne, hkj⟩ ↦ ?_⟩
      cases hk : s.index k with
      | inl f => simp [hk] at hkj
      | inr dk =>
        simp only [hk, Sum.map_inr, Sum.inr.injEq] at hkj
        exact huniq k ⟨hkne, by rw [hk, e.injective hkj]⟩

/-- **Dummy-index relabelling invariance** (Section 2.7.1, `main.tex:879-881`, `1209-1211`):
relabelling dummy indices by any bijection `e : D ≃ D'` produces the exact same `Adjacency`
representation. -/
theorem toAdjacency_relabelDummy (e : D ≃ D') (s : SlotAssignment m F D) :
    (s.relabelDummy e).toAdjacency = s.toAdjacency := by
  ext i
  change slotOfIndex (s.relabelDummy e) i = slotOfIndex s i
  cases hi : s.index i with
  | inl f =>
    have hi' : (s.relabelDummy e).index i = Sum.inl f := by simp [relabelDummy, hi]
    rw [slotOfIndex_inl hi', slotOfIndex_inl hi]
  | inr d =>
    have hi' : (s.relabelDummy e).index i = Sum.inr (e d) := by simp [relabelDummy, hi]
    rw [slotOfIndex_inr hi', slotOfIndex_inr hi]
    congr 1
    have hspec := Classical.choose_spec (s.dummy_unique_partner i d hi)
    have hspec' := Classical.choose_spec ((s.relabelDummy e).dummy_unique_partner i (e d) hi')
    set j := Classical.choose (s.dummy_unique_partner i d hi)
    have hidx : s.index j = Sum.inr d := hspec.1.2
    exact (hspec'.2 j ⟨hspec.1.1, by simp [relabelDummy, hidx]⟩).symm

end SlotAssignment

/-! ### Disjoint Commutation of Slot (Anti)Symmetrizers (Section 2.7.4) -/

section DisjointCommutation

variable {R : Type*} [CommRing R] {α : Type*}

/-- Two permutations supported on disjoint finite sets commute. -/
theorem commute_perm_of_disjoint {X Y : Finset α} (hXY : Disjoint X Y)
    {σ τ : Equiv.Perm α} (hσ : ∀ k ∉ X, σ k = k) (hτ : ∀ k ∉ Y, τ k = k) :
    σ * τ = τ * σ := by
  classical
  ext k
  simp only [Equiv.Perm.mul_apply]
  by_cases hkX : k ∈ X
  · have hkY : k ∉ Y := Finset.disjoint_left.mp hXY hkX
    have hσkX : σ k ∈ X := by
      by_contra hnot
      have hfix := hσ (σ k) hnot
      have heq := σ.injective hfix
      rw [heq] at hnot
      exact hnot hkX
    have hσkY : σ k ∉ Y := Finset.disjoint_left.mp hXY hσkX
    rw [hτ k hkY, hτ (σ k) hσkY]
  · rw [hσ k hkX]
    by_cases hkY : k ∈ Y
    · have hτkY : τ k ∈ Y := by
        by_contra hnot
        have hfix := hτ (τ k) hnot
        have heq := τ.injective hfix
        rw [heq] at hnot
        exact hnot hkY
      have hτkX : τ k ∉ X := Finset.disjoint_right.mp hXY hτkY
      rw [hσ (τ k) hτkX]
    · rw [hτ k hkY, hσ k hkX]

/-- Helper: two elements of `MonoidAlgebra R (Equiv.Perm α)` supported on permutations fixing the
complements of disjoint sets `X` and `Y` commute. -/
theorem commute_of_disjoint_support {X Y : Finset α} (hXY : Disjoint X Y)
    {a b : MonoidAlgebra R (Equiv.Perm α)}
    (ha : ∀ σ ∈ a.coeff.support, ∀ k ∉ X, σ k = k)
    (hb : ∀ τ ∈ b.coeff.support, ∀ k ∉ Y, τ k = k) :
    Commute a b := by
  classical
  rw [Commute, SemiconjBy]
  ext π
  rw [MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ hτ ↦ Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [commute_perm_of_disjoint hXY (ha σ hσ) (hb τ hτ), mul_comm (a.coeff σ)]

variable [DecidableEq α] [Fintype α]

/-- **Disjoint symmetrizers commute** (Section 2.7.4, `main.tex:1116`). -/
theorem commute_symmetrizerOn_of_disjoint {X Y : Finset α} (hXY : Disjoint X Y) :
    Commute (symmetrizerOn R X) (symmetrizerOn R Y) := by
  refine commute_of_disjoint_support hXY ?_ ?_
  · intro σ hσ
    rw [Finsupp.mem_support_iff, symmetrizerOn_coeff] at hσ
    by_contra h
    exact hσ (by simp [h])
  · intro τ hτ
    rw [Finsupp.mem_support_iff, symmetrizerOn_coeff] at hτ
    by_contra h
    exact hτ (by simp [h])

/-- **Disjoint antisymmetrizers commute** (Section 2.7.4, `main.tex:1116`). -/
theorem commute_antisymmetrizerOn_of_disjoint {X Y : Finset α} (hXY : Disjoint X Y) :
    Commute (antisymmetrizerOn R X) (antisymmetrizerOn R Y) := by
  refine commute_of_disjoint_support hXY ?_ ?_
  · intro σ hσ
    rw [Finsupp.mem_support_iff, antisymmetrizerOn_coeff] at hσ
    by_contra h
    exact hσ (by simp [h])
  · intro τ hτ
    rw [Finsupp.mem_support_iff, antisymmetrizerOn_coeff] at hτ
    by_contra h
    exact hτ (by simp [h])

/-- **Disjoint symmetrizer and antisymmetrizer commute** (Section 2.7.4, `main.tex:1116`). -/
theorem commute_symmetrizerOn_antisymmetrizerOn_of_disjoint {X Y : Finset α} (hXY : Disjoint X Y) :
    Commute (symmetrizerOn R X) (antisymmetrizerOn R Y) := by
  refine commute_of_disjoint_support hXY ?_ ?_
  · intro σ hσ
    rw [Finsupp.mem_support_iff, symmetrizerOn_coeff] at hσ
    by_contra h
    exact hσ (by simp [h])
  · intro τ hτ
    rw [Finsupp.mem_support_iff, antisymmetrizerOn_coeff] at hτ
    by_contra h
    exact hτ (by simp [h])

end DisjointCommutation

/-! ### Contracted-Block Cancellation (Section 2.7.4, `main.tex:1117-1128`) -/

section ContractedCancellation

variable {R : Type*} [CommRing R] {m : ℕ} {F : Type*}

/-- Predicate stating that an adjacency representation `a` pairs two disjoint slot sets `A` and `B`
bijectively with each other via contractions (Section 2.7.4, `main.tex:1117-1128`). -/
def IsContractedPair (a : Adjacency m F) (A B : Finset (Fin m)) : Prop :=
  Disjoint A B ∧
    (∀ i ∈ A, ∃ j ∈ B, a.slot i = Sum.inr j) ∧
    (∀ j ∈ B, ∃ i ∈ A, a.slot j = Sum.inr i)

/-- Helper: the underlying involutive slot-swapping function exchanging `A` and `B`. -/
private def contractedSwapFun (a : Adjacency m F) (A B : Finset (Fin m))
    (u : Fin m) : Fin m :=
  if u ∈ A ∪ B then
    match a.slot u with
    | Sum.inl _ => u
    | Sum.inr v => v
  else u

private theorem contractedSwapFun_invol {a : Adjacency m F} {A B : Finset (Fin m)}
    (hAB : IsContractedPair a A B) : Function.Involutive (contractedSwapFun a A B) := by
  intro u
  by_cases hu : u ∈ A ∪ B
  · rcases Finset.mem_union.mp hu with huA | huB
    · obtain ⟨v, hvB, huv⟩ := hAB.2.1 u huA
      have hvAB : v ∈ A ∪ B := Finset.mem_union_right A hvB
      have hvu : a.slot v = Sum.inr u := a.invol u v huv
      simp only [contractedSwapFun, hu, hvAB, huv, hvu, ↓reduceIte]
    · obtain ⟨v, hvA, huv⟩ := hAB.2.2 u huB
      have hvAB : v ∈ A ∪ B := Finset.mem_union_left B hvA
      have hvu : a.slot v = Sum.inr u := a.invol u v huv
      simp only [contractedSwapFun, hu, hvAB, huv, hvu, ↓reduceIte]
  · simp only [contractedSwapFun, hu, ↓reduceIte]

/-- Helper: build the involutive slot-swapping permutation `φ ∈ S_m` exchanging `A` and `B` along
their contraction pointers in `a` and fixing `(A ∪ B)ᶜ`. -/
private noncomputable def contractedSwapPerm {a : Adjacency m F} {A B : Finset (Fin m)}
    (hAB : IsContractedPair a A B) : Equiv.Perm (Fin m) :=
  (contractedSwapFun_invol hAB).toPerm (contractedSwapFun a A B)

private theorem contractedSwapPerm_apply_of_mem_A {a : Adjacency m F} {A B : Finset (Fin m)}
    (hAB : IsContractedPair a A B) {i : Fin m} (hi : i ∈ A) :
    contractedSwapPerm hAB i ∈ B ∧ a.slot i = Sum.inr (contractedSwapPerm hAB i) := by
  obtain ⟨j, hjB, hij⟩ := hAB.2.1 i hi
  have hmem : i ∈ A ∪ B := Finset.mem_union_left B hi
  have heq : contractedSwapPerm hAB i = j := by
    simp only [contractedSwapPerm, Function.Involutive.coe_toPerm, contractedSwapFun, hmem, hij,
      ↓reduceIte]
  exact ⟨heq ▸ hjB, heq ▸ hij⟩

private theorem contractedSwapPerm_apply_of_mem_B {a : Adjacency m F} {A B : Finset (Fin m)}
    (hAB : IsContractedPair a A B) {j : Fin m} (hj : j ∈ B) :
    contractedSwapPerm hAB j ∈ A ∧ a.slot j = Sum.inr (contractedSwapPerm hAB j) := by
  obtain ⟨i, hiA, hji⟩ := hAB.2.2 j hj
  have hmem : j ∈ A ∪ B := Finset.mem_union_right A hj
  have heq : contractedSwapPerm hAB j = i := by
    simp only [contractedSwapPerm, Function.Involutive.coe_toPerm, contractedSwapFun, hmem, hji,
      ↓reduceIte]
  exact ⟨heq ▸ hiA, heq ▸ hji⟩

private theorem contractedSwapPerm_apply_of_notMem {a : Adjacency m F} {A B : Finset (Fin m)}
    (hAB : IsContractedPair a A B) {u : Fin m} (hu : u ∉ A ∪ B) :
    contractedSwapPerm hAB u = u := by
  simp only [contractedSwapPerm, Function.Involutive.coe_toPerm, contractedSwapFun, hu, ↓reduceIte]

private theorem contractedSwapPerm_invol {a : Adjacency m F} {A B : Finset (Fin m)}
    (hAB : IsContractedPair a A B) (u : Fin m) :
    contractedSwapPerm hAB (contractedSwapPerm hAB u) = u := by
  change contractedSwapFun a A B (contractedSwapFun a A B u) = u
  exact contractedSwapFun_invol hAB u

/-- **Key permutation transfer across a contracted block**: if `a` contracts `A` bijectively with
`B`, then for every permutation `τ` supported in `B`, the conjugate permutation
`π = φ * τ⁻¹ * φ` is supported in `A`, has the same sign as `τ`, and satisfies `τ • a = π • a`. -/
theorem contractedPair_perm_transfer {a : Adjacency m F} {A B : Finset (Fin m)}
    (hAB : IsContractedPair a A B) {τ : Equiv.Perm (Fin m)} (hτ : ∀ k ∉ B, τ k = k) :
    ∃ π : Equiv.Perm (Fin m),
      (∀ k ∉ A, π k = k) ∧ Equiv.Perm.sign π = Equiv.Perm.sign τ ∧ τ • a = π • a := by
  set φ := contractedSwapPerm hAB
  have hφ_invol : ∀ u, φ (φ u) = u := contractedSwapPerm_invol hAB
  have hφ_symm : φ.symm = φ := Equiv.ext fun u ↦ φ.symm_apply_eq.mpr (hφ_invol u).symm
  have hφ_inv : φ⁻¹ = φ := hφ_symm
  set π : Equiv.Perm (Fin m) := φ * τ⁻¹ * φ
  have hπ_symm : π.symm = φ * τ * φ := by
    refine Equiv.ext fun u ↦ ?_
    change π⁻¹ u = (φ * τ * φ) u
    simp [π, hφ_inv, mul_assoc]
  have hτ_mem_B : ∀ j ∈ B, τ j ∈ B := by
    intro j hj
    by_contra hnot
    have heq := τ.injective (hτ (τ j) hnot)
    rw [heq] at hnot
    exact hnot hj
  have hτinv_mem_B : ∀ j ∈ B, τ.symm j ∈ B := by
    intro j hj
    by_contra hnot
    have hfix : τ (τ.symm j) = τ.symm j := hτ (τ.symm j) hnot
    rw [Equiv.apply_symm_apply] at hfix
    rw [← hfix] at hnot
    exact hnot hj
  have hτinv_fix : ∀ k ∉ B, τ.symm k = k := by
    intro k hk
    exact τ.symm_apply_eq.mpr (hτ k hk).symm
  refine ⟨π, ?_, ?_, ?_⟩
  · intro k hkA
    by_cases hkB : k ∈ B
    · have hφkA : φ k ∈ A := (contractedSwapPerm_apply_of_mem_B hAB hkB).1
      have hφkB : φ k ∉ B := Finset.disjoint_left.mp hAB.1 hφkA
      simp only [π, Equiv.Perm.mul_apply]
      change φ (τ.symm (φ k)) = k
      rw [hτinv_fix (φ k) hφkB, hφ_invol k]
    · have hkAB : k ∉ A ∪ B := by simp [hkA, hkB]
      simp only [π, Equiv.Perm.mul_apply]
      change φ (τ.symm (φ k)) = k
      rw [contractedSwapPerm_apply_of_notMem hAB hkAB, hτinv_fix k hkB,
        contractedSwapPerm_apply_of_notMem hAB hkAB]
  · simp [π, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, mul_comm, mul_left_comm]
  · ext u
    simp only [Adjacency.smul_slot]
    by_cases huA : u ∈ A
    · have huB : u ∉ B := Finset.disjoint_left.mp hAB.1 huA
      have hφu : φ u ∈ B ∧ a.slot u = Sum.inr (φ u) := contractedSwapPerm_apply_of_mem_A hAB huA
      have hτφuB : τ (φ u) ∈ B := hτ_mem_B (φ u) hφu.1
      have hπu_mem : π.symm u ∈ A := by
        rw [hπ_symm]
        exact (contractedSwapPerm_apply_of_mem_B hAB hτφuB).1
      have hπu_slot : a.slot (π.symm u) = Sum.inr (τ (φ u)) := by
        have h1 : φ (τ (φ u)) = π.symm u := by rw [hπ_symm]; rfl
        have h2 : φ (π.symm u) = τ (φ u) := by rw [← h1, hφ_invol]
        have h3 : a.slot (π.symm u) = Sum.inr (φ (π.symm u)) :=
          (contractedSwapPerm_apply_of_mem_A hAB hπu_mem).2
        rw [h2] at h3
        exact h3
      have hπ_fix_τφu : π (τ (φ u)) = τ (φ u) := by
        have hφ_in_A : φ (τ (φ u)) ∈ A := (contractedSwapPerm_apply_of_mem_B hAB hτφuB).1
        have hφ_notB : φ (τ (φ u)) ∉ B := Finset.disjoint_left.mp hAB.1 hφ_in_A
        simp only [π, Equiv.Perm.mul_apply]
        change φ (τ.symm (φ (τ (φ u)))) = τ (φ u)
        rw [hτinv_fix _ hφ_notB, hφ_invol]
      rw [hτinv_fix u huB, hφu.2, hπu_slot]
      simp [hπ_fix_τφu]
    · by_cases huB : u ∈ B
      · have hτuB : τ.symm u ∈ B := hτinv_mem_B u huB
        have h1 : φ (τ.symm u) ∈ A ∧ a.slot (τ.symm u) = Sum.inr (φ (τ.symm u)) :=
          contractedSwapPerm_apply_of_mem_B hAB hτuB
        have h2 : φ u ∈ A ∧ a.slot u = Sum.inr (φ u) :=
          contractedSwapPerm_apply_of_mem_B hAB huB
        have hπsymm_u : π.symm u = u := by
          rw [hπ_symm]
          simp only [Equiv.Perm.mul_apply]
          have hφuB : φ u ∉ B := Finset.disjoint_left.mp hAB.1 h2.1
          rw [hτ _ hφuB, hφ_invol]
        have hτfix : τ (φ (τ.symm u)) = φ (τ.symm u) :=
          hτ _ (Finset.disjoint_left.mp hAB.1 h1.1)
        have hπφu : π (φ u) = φ (τ.symm u) := by
          simp only [π, Equiv.Perm.mul_apply]
          change φ (τ.symm (φ (φ u))) = φ (τ.symm u)
          rw [hφ_invol]
        rw [h1.2, hπsymm_u, h2.2]
        simp [hτfix, hπφu]
      · have huAB : u ∉ A ∪ B := by simp [huA, huB]
        have hπsymm_u : π.symm u = u := by
          rw [hπ_symm]
          simp only [Equiv.Perm.mul_apply]
          rw [contractedSwapPerm_apply_of_notMem hAB huAB, hτ u huB,
            contractedSwapPerm_apply_of_notMem hAB huAB]
        rw [hτinv_fix u huB, hπsymm_u]
        cases hslot : a.slot u with
        | inl f => simp
        | inr v =>
          have hvA : v ∉ A := by
            intro hvA
            have hvu := a.invol u v hslot
            obtain ⟨w, hwB, hvw⟩ := hAB.2.1 v hvA
            rw [hvu] at hvw
            have heq := Sum.inr.inj hvw
            rw [← heq] at hwB
            exact huB hwB
          have hvB : v ∉ B := by
            intro hvB
            have hvu := a.invol u v hslot
            obtain ⟨w, hwA, hvw⟩ := hAB.2.2 v hvB
            rw [hvu] at hvw
            have heq := Sum.inr.inj hvw
            rw [← heq] at hwA
            exact huA hwA
          have hvAB : v ∉ A ∪ B := by simp [hvA, hvB]
          have hπv : π v = v := by
            simp only [π, Equiv.Perm.mul_apply]
            change φ (τ.symm (φ v)) = v
            rw [contractedSwapPerm_apply_of_notMem hAB hvAB, hτinv_fix v hvB,
              contractedSwapPerm_apply_of_notMem hAB hvAB]
          simp [hτ v hvB, hπv]

/-- Cardinality of the subgroup of permutations fixing everything outside `X` equals `X.card!`. -/
private theorem card_filter_supported (X : Finset (Fin m))
    [DecidablePred fun σ : Equiv.Perm (Fin m) ↦ ∀ k ∉ X, σ k = k] :
    ({σ : Equiv.Perm (Fin m) | ∀ k ∉ X, σ k = k} : Finset (Equiv.Perm (Fin m))).card =
      X.card.factorial := by
  classical
  let e : {σ : Equiv.Perm (Fin m) // ∀ k ∉ X, σ k = k} ≃ Equiv.Perm ↥X :=
    { toFun := fun ⟨σ, hσ⟩ ↦ Equiv.Perm.subtypePerm σ (fun x ↦ by
        constructor
        · intro hσx
          by_contra hnot
          rw [hσ x hnot] at hσx
          exact hnot hσx
        · intro hx
          by_contra hnot
          have heq := σ.injective (hσ (σ x) hnot)
          rw [heq] at hnot
          exact hnot hx)
      invFun := fun τ ↦
        ⟨Equiv.Perm.ofSubtype τ, fun k hk ↦ Equiv.Perm.ofSubtype_apply_of_not_mem τ hk⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ by
        ext k
        by_cases hk : k ∈ X
        · simp [Equiv.Perm.ofSubtype_apply_of_mem _ hk]
        · simp [Equiv.Perm.ofSubtype_apply_of_not_mem _ hk, hσ k hk]
      right_inv := fun τ ↦ by
        ext ⟨k, hk⟩
        simp }
  have hcard : ({σ : Equiv.Perm (Fin m) | ∀ k ∉ X, σ k = k} : Finset _).card =
      Fintype.card {σ : Equiv.Perm (Fin m) // ∀ k ∉ X, σ k = k} := by
    rw [Fintype.card_subtype]
  rw [hcard, Fintype.card_congr e, Fintype.card_perm, Fintype.card_coe]

/-- **Contracted antisymmetrizer cancellation** (Section 2.7.4, `main.tex:1117-1128`): when `a`
contracts disjoint slot sets `A` and `B` bijectively, applying `A(B)` followed by `A(A)` equals
`|B|! • A(A)` on `a`, so cancelling `A(B)` only introduces a nonzero global scalar factor. -/
theorem antisymmetrizerOn_contracted_cancel {a : Adjacency m F} {A B : Finset (Fin m)}
    (hAB : IsContractedPair a A B) :
    (Adjacency.adjacencyRep R m F).asAlgebraHom
        (antisymmetrizerOn R A * antisymmetrizerOn R B) (MonoidAlgebra.single a 1) =
      (B.card.factorial : R) •
        (Adjacency.adjacencyRep R m F).asAlgebraHom (antisymmetrizerOn R A)
          (MonoidAlgebra.single a 1) := by
  classical
  rw [map_mul, mul_apply_eq_comp, asAlgebraHom_antisymmetrizerOn_apply (X := B), map_sum]
  have hterm : ∀ τ ∈ ({σ : Equiv.Perm (Fin m) | ∀ k ∉ B, σ k = k} : Finset _),
      (Adjacency.adjacencyRep R m F).asAlgebraHom (antisymmetrizerOn R A)
        (((Equiv.Perm.sign τ : ℤ) : R) •
          Adjacency.adjacencyRep R m F τ (MonoidAlgebra.single a 1)) =
      (Adjacency.adjacencyRep R m F).asAlgebraHom (antisymmetrizerOn R A)
        (MonoidAlgebra.single a 1) := by
    intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    obtain ⟨π, hπA, hsign, hact⟩ := contractedPair_perm_transfer hAB hτ
    rw [map_smul, Representation.ofMulAction_single, hact,
      ← Representation.ofMulAction_single (k := R) (G := Equiv.Perm (Fin m)) π a 1,
      ← Representation.asAlgebraHom_single_one, ← mul_apply_eq_comp, ← map_mul,
      antisymmetrizerOn_mul_single hπA, map_smul, LinearMap.smul_apply, smul_smul, hsign]
    have hsq : ((Equiv.Perm.sign τ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    rw [hsq, one_smul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_filter_supported B,
    ← Nat.cast_smul_eq_nsmul R]

/-- **Contracted symmetrizer cancellation** (Section 2.7.4, `main.tex:1117-1128`): when `a`
contracts disjoint slot sets `A` and `B` bijectively, applying `S(B)` followed by `S(A)` equals
`|B|! • S(A)` on `a`. -/
theorem symmetrizerOn_contracted_cancel {a : Adjacency m F} {A B : Finset (Fin m)}
    (hAB : IsContractedPair a A B) :
    (Adjacency.adjacencyRep R m F).asAlgebraHom
        (symmetrizerOn R A * symmetrizerOn R B) (MonoidAlgebra.single a 1) =
      (B.card.factorial : R) •
        (Adjacency.adjacencyRep R m F).asAlgebraHom (symmetrizerOn R A)
          (MonoidAlgebra.single a 1) := by
  classical
  rw [map_mul, mul_apply_eq_comp, asAlgebraHom_symmetrizerOn_apply (X := B), map_sum]
  have hterm : ∀ τ ∈ ({σ : Equiv.Perm (Fin m) | ∀ k ∉ B, σ k = k} : Finset _),
      (Adjacency.adjacencyRep R m F).asAlgebraHom (symmetrizerOn R A)
        (Adjacency.adjacencyRep R m F τ (MonoidAlgebra.single a 1)) =
      (Adjacency.adjacencyRep R m F).asAlgebraHom (symmetrizerOn R A)
        (MonoidAlgebra.single a 1) := by
    intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    obtain ⟨π, hπA, _, hact⟩ := contractedPair_perm_transfer hAB hτ
    rw [Representation.ofMulAction_single, hact,
      ← Representation.ofMulAction_single (k := R) (G := Equiv.Perm (Fin m)) π a 1,
      ← Representation.asAlgebraHom_single_one, ← mul_apply_eq_comp, ← map_mul,
      symmetrizerOn_mul_single hπA]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_filter_supported B,
    ← Nat.cast_smul_eq_nsmul R]

/-- **Opposite-symmetry contraction vanishing**: if a contracted pair `(A, B)` has `|B| ≥ 2` and
one block is symmetrized while the other is antisymmetrized, the contraction vanishes identically.
-/
theorem symmetrizerOn_antisymmetrizerOn_contracted_eq_zero {a : Adjacency m F}
    {A B : Finset (Fin m)} (hAB : IsContractedPair a A B) (hcard : 2 ≤ B.card) :
    (Adjacency.adjacencyRep ℚ m F).asAlgebraHom
      (symmetrizerOn ℚ A * antisymmetrizerOn ℚ B) (MonoidAlgebra.single a 1) = 0 := by
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
  set τ : Equiv.Perm (Fin m) := Equiv.swap j₁ j₂
  have hτB : ∀ k ∉ B, τ k = k := fun k hk ↦
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hk (h ▸ hj₁)) (fun h ↦ hk (h ▸ hj₂))
  obtain ⟨π, hπA, _, hact⟩ := contractedPair_perm_transfer hAB hτB
  have hτ_sign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hne
  have hneg : (Adjacency.adjacencyRep ℚ m F).asAlgebraHom
        (symmetrizerOn ℚ A * antisymmetrizerOn ℚ B) (MonoidAlgebra.single a 1) =
      -((Adjacency.adjacencyRep ℚ m F).asAlgebraHom
        (symmetrizerOn ℚ A * antisymmetrizerOn ℚ B) (MonoidAlgebra.single a 1)) := by
    have hmul : symmetrizerOn ℚ A * antisymmetrizerOn ℚ B * MonoidAlgebra.single τ 1 =
        -(symmetrizerOn ℚ A * antisymmetrizerOn ℚ B) := by
      rw [mul_assoc, antisymmetrizerOn_mul_single hτB, hτ_sign]
      simp
    have hmul2 : symmetrizerOn ℚ A * antisymmetrizerOn ℚ B * MonoidAlgebra.single π 1 =
        symmetrizerOn ℚ A * antisymmetrizerOn ℚ B := by
      have hcomm := commute_of_disjoint_support (R := ℚ) hAB.1
        (a := MonoidAlgebra.single π 1) (b := antisymmetrizerOn ℚ B)
        (fun σ hσ ↦ by
          rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hσ
          split_ifs at hσ with h
          · exact h ▸ hπA
          · exact absurd rfl hσ)
        (fun σ hσ ↦ by
          rw [Finsupp.mem_support_iff, antisymmetrizerOn_coeff] at hσ
          by_contra hc; exact hσ (by simp [hc]))
      rw [mul_assoc, ← hcomm.eq, ← mul_assoc, symmetrizerOn_mul_single hπA]
    have h1 := congrArg (fun x ↦ (Adjacency.adjacencyRep ℚ m F).asAlgebraHom x
      (MonoidAlgebra.single a 1)) hmul
    have h2 := congrArg (fun x ↦ (Adjacency.adjacencyRep ℚ m F).asAlgebraHom x
      (MonoidAlgebra.single a 1)) hmul2
    rw [map_mul, mul_apply_eq_comp, Representation.asAlgebraHom_single_one,
      Representation.ofMulAction_single, map_neg, LinearMap.neg_apply] at h1
    rw [map_mul, mul_apply_eq_comp, Representation.asAlgebraHom_single_one,
      Representation.ofMulAction_single] at h2
    rw [hact] at h1
    exact h2.symm.trans h1
  have h2zero : (2 : ℚ) • (Adjacency.adjacencyRep ℚ m F).asAlgebraHom
      (symmetrizerOn ℚ A * antisymmetrizerOn ℚ B) (MonoidAlgebra.single a 1) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hneg
  exact (smul_eq_zero.mp h2zero).resolve_left (by norm_num)

end ContractedCancellation

/-! ### Isolated Free-Index Block Sorting and Dropping (Section 2.7.4, `main.tex:1130-1144`) -/

section IsolatedFreeBlock

variable {m : ℕ} {F : Type*}

/-- **Sorting an isolated antisymmetric free block** (Section 2.7.4, `main.tex:1130-1140`):
applying any permutation `τ` supported on `C` to `a` inside `Q * A(C)` pulls out the scalar factor
`sgn(τ)`. -/
theorem antisymmetrizerOn_sort_free_block (Q : MonoidAlgebra ℚ (Equiv.Perm (Fin m)))
    (C : Finset (Fin m)) (a : Adjacency m F) {τ : Equiv.Perm (Fin m)} (hτ : ∀ k ∉ C, τ k = k) :
    (Adjacency.adjacencyRep ℚ m F).asAlgebraHom (Q * antisymmetrizerOn ℚ C)
        (MonoidAlgebra.single a 1) =
      ((Equiv.Perm.sign τ : ℤ) : ℚ) •
        (Adjacency.adjacencyRep ℚ m F).asAlgebraHom (Q * antisymmetrizerOn ℚ C)
          (MonoidAlgebra.single (τ • a) 1) := by
  have hmul : Q * antisymmetrizerOn ℚ C * MonoidAlgebra.single τ 1 =
      ((Equiv.Perm.sign τ : ℤ) : ℚ) • (Q * antisymmetrizerOn ℚ C) := by
    rw [mul_assoc, antisymmetrizerOn_mul_single hτ, mul_smul_comm]
  have h := congrArg (fun x ↦ (Adjacency.adjacencyRep ℚ m F).asAlgebraHom x
      (MonoidAlgebra.single a 1)) hmul
  rw [map_mul, mul_apply_eq_comp, Representation.asAlgebraHom_single_one,
    Representation.ofMulAction_single, map_smul, LinearMap.smul_apply] at h
  have hsq : ((Equiv.Perm.sign τ : ℤ) : ℚ) * ((Equiv.Perm.sign τ : ℤ) : ℚ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
  calc (Adjacency.adjacencyRep ℚ m F).asAlgebraHom (Q * antisymmetrizerOn ℚ C)
          (MonoidAlgebra.single a 1)
      = ((Equiv.Perm.sign τ : ℤ) : ℚ) •
          (((Equiv.Perm.sign τ : ℤ) : ℚ) •
            (Adjacency.adjacencyRep ℚ m F).asAlgebraHom (Q * antisymmetrizerOn ℚ C)
              (MonoidAlgebra.single a 1)) := by rw [smul_smul, hsq, one_smul]
    _ = ((Equiv.Perm.sign τ : ℤ) : ℚ) •
          (Adjacency.adjacencyRep ℚ m F).asAlgebraHom (Q * antisymmetrizerOn ℚ C)
            (MonoidAlgebra.single (τ • a) 1) := by rw [← h]

/-- **Sorting an isolated symmetric free block** (Section 2.7.4, `main.tex:1130-1140`):
applying any permutation `τ` supported on `C` to `a` inside `Q * S(C)` leaves the projection
unchanged. -/
theorem symmetrizerOn_sort_free_block (Q : MonoidAlgebra ℚ (Equiv.Perm (Fin m)))
    (C : Finset (Fin m)) (a : Adjacency m F) {τ : Equiv.Perm (Fin m)} (hτ : ∀ k ∉ C, τ k = k) :
    (Adjacency.adjacencyRep ℚ m F).asAlgebraHom (Q * symmetrizerOn ℚ C)
        (MonoidAlgebra.single a 1) =
      (Adjacency.adjacencyRep ℚ m F).asAlgebraHom (Q * symmetrizerOn ℚ C)
        (MonoidAlgebra.single (τ • a) 1) := by
  have hmul : Q * symmetrizerOn ℚ C * MonoidAlgebra.single τ 1 = Q * symmetrizerOn ℚ C := by
    rw [mul_assoc, symmetrizerOn_mul_single hτ]
  have h := congrArg (fun x ↦ (Adjacency.adjacencyRep ℚ m F).asAlgebraHom x
      (MonoidAlgebra.single a 1)) hmul
  rw [map_mul, mul_apply_eq_comp, Representation.asAlgebraHom_single_one,
    Representation.ofMulAction_single] at h
  exact h.symm

/-- Helper: expand `Q : MonoidAlgebra ℚ (Equiv.Perm (Fin m))` as a finite sum of singletons. -/
private theorem monoidAlgebra_eq_sum_single {G : Type*} (x : MonoidAlgebra ℚ G) :
    x = ∑ g ∈ x.coeff.support, x.coeff g • MonoidAlgebra.single g (1 : ℚ) := by
  classical
  ext g
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  by_cases h : g ∈ x.coeff.support
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact Finsupp.notMem_support_iff.mp h

/-- Helper: action of a group element `σ` on `x` shifts coefficients by `σ⁻¹`. -/
private theorem adjacencyRep_coeff (σ : Equiv.Perm (Fin m))
    (x : MonoidAlgebra ℚ (Adjacency m F)) (b : Adjacency m F) :
    (Adjacency.adjacencyRep ℚ m F σ x).coeff b = x.coeff (σ⁻¹ • b) := by
  classical
  conv_lhs => rw [monoidAlgebra_eq_sum_single x]
  simp only [map_sum, map_smul, Representation.ofMulAction_single, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, MonoidAlgebra.coeff_single, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  by_cases h : σ⁻¹ • b ∈ x.coeff.support
  · rw [Finset.sum_eq_single (σ⁻¹ • b)]
    · simp
    · intro a _ hne
      have hne' : σ • a ≠ b := fun heq ↦ hne (by rw [← heq, inv_smul_smul])
      simp [hne']
    · intro hnot; exact absurd h hnot
  · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp h]
    intro a ha
    have hne' : σ • a ≠ b := fun heq ↦ h (by rw [← heq, inv_smul_smul]; exact ha)
    simp [hne']

/-- Helper: if `x` is supported only on adjacency states agreeing with a fixed injective free-index
assignment `f₀` on `C`, and `Q` fixes `C`, then `Q · x` still has every supported state agreeing
with `f₀` on `C`. -/
private theorem coeff_eq_zero_of_not_agrees_on_block
    (Q : MonoidAlgebra ℚ (Equiv.Perm (Fin m))) (C : Finset (Fin m))
    (hQ : ∀ σ ∈ Q.coeff.support, ∀ u ∈ C, σ u = u)
    (f₀ : Fin m → F) (x : MonoidAlgebra ℚ (Adjacency m F))
    (hx : ∀ a ∈ x.coeff.support, ∀ u ∈ C, a.slot u = Sum.inl (f₀ u))
    (b : Adjacency m F) (hb : ¬ ∀ u ∈ C, b.slot u = Sum.inl (f₀ u)) :
    ((Adjacency.adjacencyRep ℚ m F).asAlgebraHom Q x).coeff b = 0 := by
  classical
  conv_lhs => rw [monoidAlgebra_eq_sum_single Q]
  simp only [map_sum, map_smul, Representation.asAlgebraHom_single_one, LinearMap.sum_apply,
    LinearMap.smul_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun σ hσ ↦ ?_
  rw [adjacencyRep_coeff]
  have hnot : σ⁻¹ • b ∉ x.coeff.support := by
    intro hmem
    apply hb
    intro u hu
    have h1 := hx (σ⁻¹ • b) hmem u hu
    rw [Adjacency.smul_slot] at h1
    have hσu : σ u = u := hQ σ hσ u hu
    change Sum.map id (⇑σ⁻¹) (b.slot (σ u)) = Sum.inl (f₀ u) at h1
    rw [hσu] at h1
    cases hbu : b.slot u with
    | inl f =>
      rw [hbu, Sum.map_inl, id_eq] at h1
      exact h1
    | inr v =>
      rw [hbu, Sum.map_inr] at h1
      cases h1
  rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]

/-- **Soundness of dropping an isolated antisymmetric free block** (Section 2.7.4,
`main.tex:1130-1144`): if `Q` fixes every slot in `C` and every term in `x` carries the same
injective free-index tuple `f₀` on `C` (after sorting `C`), then `Q * A(C)` annihilates `x` if and
only if `Q` alone annihilates `x`. Thus dropping `A(C)` preserves all linear-dependence relations
and `meld` outputs without the `|C|!` blowup. -/
theorem isolated_free_block_drop_antisym_iff
    (Q : MonoidAlgebra ℚ (Equiv.Perm (Fin m))) (C : Finset (Fin m))
    (hQ : ∀ σ ∈ Q.coeff.support, ∀ u ∈ C, σ u = u)
    (f₀ : Fin m → F) (hf₀ : Set.InjOn f₀ (C : Set (Fin m)))
    (x : MonoidAlgebra ℚ (Adjacency m F))
    (hx : ∀ a ∈ x.coeff.support, ∀ u ∈ C, a.slot u = Sum.inl (f₀ u)) :
    (Adjacency.adjacencyRep ℚ m F).asAlgebraHom (Q * antisymmetrizerOn ℚ C) x = 0 ↔
      (Adjacency.adjacencyRep ℚ m F).asAlgebraHom Q x = 0 := by
  classical
  have hcomm : Commute Q (antisymmetrizerOn ℚ C) := by
    refine commute_of_disjoint_support (X := Cᶜ) (Y := C) disjoint_compl_left ?_ ?_
    · intro σ hσ k hk
      exact hQ σ hσ k (by simpa using hk)
    · intro τ hτ
      rw [Finsupp.mem_support_iff, antisymmetrizerOn_coeff] at hτ
      by_contra h
      exact hτ (by simp [h])
  constructor
  · intro hzero
    rw [hcomm.eq, map_mul, mul_apply_eq_comp] at hzero
    ext b
    simp only [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hb : ∀ u ∈ C, b.slot u = Sum.inl (f₀ u)
    · have hcb : ((Adjacency.adjacencyRep ℚ m F).asAlgebraHom (antisymmetrizerOn ℚ C)
          ((Adjacency.adjacencyRep ℚ m F).asAlgebraHom Q x)).coeff b = 0 := by
        rw [hzero, MonoidAlgebra.coeff_zero]; rfl
      rw [asAlgebraHom_antisymmetrizerOn_apply, MonoidAlgebra.coeff_sum,
        Finsupp.finsetSum_apply] at hcb
      have hsingle : ∑ π ∈ ({σ : Equiv.Perm (Fin m) | ∀ k ∉ C, σ k = k} : Finset _),
          (((Equiv.Perm.sign π : ℤ) : ℚ) •
            Adjacency.adjacencyRep ℚ m F π ((Adjacency.adjacencyRep ℚ m F).asAlgebraHom Q x)).coeff
            b =
          ((Adjacency.adjacencyRep ℚ m F).asAlgebraHom Q x).coeff b := by
        rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
        · simp
        · intro π hπ hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
          rw [MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            adjacencyRep_coeff]
          have h0 : ((Adjacency.adjacencyRep ℚ m F).asAlgebraHom Q x).coeff (π⁻¹ • b) = 0 := by
            refine coeff_eq_zero_of_not_agrees_on_block Q C hQ f₀ x hx (π⁻¹ • b) ?_
            intro hagree
            apply hne
            refine Equiv.ext fun u ↦ ?_
            by_cases hu : u ∈ C
            · have h1 := hagree u hu
              rw [Adjacency.smul_slot] at h1
              have hπuC : π u ∈ C := by
                by_contra hnot
                have heq := π.injective (hπ (π u) hnot)
                rw [heq] at hnot
                exact hnot hu
              have h2 := hb (π u) hπuC
              change Sum.map id (⇑π⁻¹) (b.slot (π u)) = Sum.inl (f₀ u) at h1
              rw [h2] at h1
              simp only [Sum.map_inl, id_eq, Sum.inl.injEq] at h1
              exact hf₀ hπuC hu h1
            · exact hπ u hu
          rw [h0, mul_zero]
        · intro h1
          exfalso
          exact h1 (by simp)
      rw [hsingle] at hcb
      exact hcb
    · exact coeff_eq_zero_of_not_agrees_on_block Q C hQ f₀ x hx b hb
  · intro hQx
    rw [hcomm.eq, map_mul, mul_apply_eq_comp, hQx, map_zero]

/-- **Soundness of dropping an isolated symmetric free block** (Section 2.7.4,
`main.tex:1130-1144`): analogous to `isolated_free_block_drop_antisym_iff` for `symmetrizerOn ℚ C`.
-/
theorem isolated_free_block_drop_sym_iff
    (Q : MonoidAlgebra ℚ (Equiv.Perm (Fin m))) (C : Finset (Fin m))
    (hQ : ∀ σ ∈ Q.coeff.support, ∀ u ∈ C, σ u = u)
    (f₀ : Fin m → F) (hf₀ : Set.InjOn f₀ (C : Set (Fin m)))
    (x : MonoidAlgebra ℚ (Adjacency m F))
    (hx : ∀ a ∈ x.coeff.support, ∀ u ∈ C, a.slot u = Sum.inl (f₀ u)) :
    (Adjacency.adjacencyRep ℚ m F).asAlgebraHom (Q * symmetrizerOn ℚ C) x = 0 ↔
      (Adjacency.adjacencyRep ℚ m F).asAlgebraHom Q x = 0 := by
  classical
  have hcomm : Commute Q (symmetrizerOn ℚ C) := by
    refine commute_of_disjoint_support (X := Cᶜ) (Y := C) disjoint_compl_left ?_ ?_
    · intro σ hσ k hk
      exact hQ σ hσ k (by simpa using hk)
    · intro τ hτ
      rw [Finsupp.mem_support_iff, symmetrizerOn_coeff] at hτ
      by_contra h
      exact hτ (by simp [h])
  constructor
  · intro hzero
    rw [hcomm.eq, map_mul, mul_apply_eq_comp] at hzero
    ext b
    simp only [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hb : ∀ u ∈ C, b.slot u = Sum.inl (f₀ u)
    · have hcb : ((Adjacency.adjacencyRep ℚ m F).asAlgebraHom (symmetrizerOn ℚ C)
          ((Adjacency.adjacencyRep ℚ m F).asAlgebraHom Q x)).coeff b = 0 := by
        rw [hzero, MonoidAlgebra.coeff_zero]; rfl
      rw [asAlgebraHom_symmetrizerOn_apply, MonoidAlgebra.coeff_sum,
        Finsupp.finsetSum_apply] at hcb
      have hsingle : ∑ π ∈ ({σ : Equiv.Perm (Fin m) | ∀ k ∉ C, σ k = k} : Finset _),
          (Adjacency.adjacencyRep ℚ m F π ((Adjacency.adjacencyRep ℚ m F).asAlgebraHom Q x)).coeff
            b =
          ((Adjacency.adjacencyRep ℚ m F).asAlgebraHom Q x).coeff b := by
        rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
        · simp
        · intro π hπ hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
          rw [adjacencyRep_coeff]
          refine coeff_eq_zero_of_not_agrees_on_block Q C hQ f₀ x hx (π⁻¹ • b) ?_
          intro hagree
          apply hne
          refine Equiv.ext fun u ↦ ?_
          by_cases hu : u ∈ C
          · have h1 := hagree u hu
            rw [Adjacency.smul_slot] at h1
            have hπuC : π u ∈ C := by
              by_contra hnot
              have heq := π.injective (hπ (π u) hnot)
              rw [heq] at hnot
              exact hnot hu
            have h2 := hb (π u) hπuC
            change Sum.map id (⇑π⁻¹) (b.slot (π u)) = Sum.inl (f₀ u) at h1
            rw [h2] at h1
            simp only [Sum.map_inl, id_eq, Sum.inl.injEq] at h1
            exact hf₀ hπuC hu h1
          · exact hπ u hu
        · intro h1
          exfalso
          exact h1 (by simp)
      rw [hsingle] at hcb
      exact hcb
    · exact coeff_eq_zero_of_not_agrees_on_block Q C hQ f₀ x hx b hb
  · intro hQx
    rw [hcomm.eq, map_mul, mul_apply_eq_comp, hQx, map_zero]

end IsolatedFreeBlock

/-! ### Worked Examples: `R_{a b c d} F_{c d}`, `S_{a b a b}`, and `R^μ_{νρλ} F_μ^ν ε^{ijlk}` -/

section ConcreteAdjacencyExamples

/-- The 6-slot adjacency list `[-1, -2, 4, 5, 2, 3]` representing `R_{a b c d} F_{c d}`
(Section 2.7.1, `main.tex:894`). -/
def adj_R_abcd_F_cd : Adjacency 6 (Fin 2) where
  slot := ![Sum.inl 0, Sum.inl 1, Sum.inr 4, Sum.inr 5, Sum.inr 2, Sum.inr 3]
  ne_self := by decide
  invol := by decide

/-- Helper: a permutation fixing everything outside `{i, j}` is either `1` or `swap i j`. -/
private theorem perm_eq_one_or_swap_of_fix {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    {σ : Equiv.Perm (Fin m)} (hσ : ∀ k ∉ ({i, j} : Finset (Fin m)), σ k = k) :
    σ = 1 ∨ σ = Equiv.swap i j := by
  by_cases hi : σ i = i
  · left
    refine Equiv.ext fun k ↦ ?_
    by_cases hk : k = i
    · subst hk; exact hi
    · by_cases hkj : k = j
      · rw [hkj]
        by_contra hne
        have hmem : σ j ∈ ({i, j} : Finset (Fin m)) := by
          by_contra hnot
          have heq := σ.injective (hσ (σ j) hnot)
          rw [heq] at hnot
          exact hnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hji | hjj
        · exact hij (σ.injective (hi.trans hji.symm))
        · exact hne hjj
      · exact hσ k (by simp [hk, hkj])
  · right
    have hσi : σ i = j := by
      have hmem : σ i ∈ ({i, j} : Finset (Fin m)) := by
        by_contra hnot
        have heq := σ.injective (hσ (σ i) hnot)
        rw [heq] at hnot
        exact hnot (Finset.mem_insert_self i _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left hi
    have hσj : σ j = i := by
      have hmem : σ j ∈ ({i, j} : Finset (Fin m)) := by
        by_contra hnot
        have heq := σ.injective (hσ (σ j) hnot)
        rw [heq] at hnot
        exact hnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hji | hjj
      · exact hji
      · exfalso; exact hij (σ.injective (hσi.trans hjj.symm))
    refine Equiv.ext fun k ↦ ?_
    by_cases hk : k = i
    · subst hk; simp [hσi]
    · by_cases hkj : k = j
      · subst hkj; simp [hσj]
      · rw [hσ k (by simp [hk, hkj]), Equiv.swap_apply_of_ne_of_ne hk hkj]

/-- Helper: applying a 2-slot antisymmetrizer `A({i, j})` to `x` equals `x - swap i j • x`. -/
private theorem antisymmetrizerOn_pair_eq {m : ℕ} (i j : Fin m) (hij : i ≠ j) :
    antisymmetrizerOn ℚ ({i, j} : Finset (Fin m)) =
      MonoidAlgebra.single (1 : Equiv.Perm (Fin m)) 1 -
        MonoidAlgebra.single (Equiv.swap i j) 1 := by
  ext σ
  simp only [antisymmetrizerOn_coeff, MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hσ : ∀ k ∉ ({i, j} : Finset (Fin m)), σ k = k
  · simp only [eq_true hσ, ↓reduceIte]
    rcases perm_eq_one_or_swap_of_fix hij hσ with rfl | rfl
    · simp [Equiv.swap_eq_one_iff, hij]
    · have hne1 : Equiv.swap i j ≠ 1 := by simp [hij]
      simp [hne1.symm, Equiv.Perm.sign_swap hij]
  · simp only [hσ, ↓reduceIte]
    have hne1 : (1 : Equiv.Perm (Fin m)) ≠ σ := by
      rintro rfl
      exact hσ fun _ _ ↦ rfl
    have hnesw : Equiv.swap i j ≠ σ := by
      rintro rfl
      exact hσ fun k hk ↦ Equiv.swap_apply_of_ne_of_ne (fun h ↦ hk (by simp [h]))
        (fun h ↦ hk (by simp [h]))
    simp [hne1, hnesw]

/-- Helper: applying a 2-slot symmetrizer `S({i, j})` equals `1 + swap i j`. -/
private theorem symmetrizerOn_pair_eq {m : ℕ} (i j : Fin m) (hij : i ≠ j) :
    symmetrizerOn ℚ ({i, j} : Finset (Fin m)) =
      MonoidAlgebra.single (1 : Equiv.Perm (Fin m)) 1 +
        MonoidAlgebra.single (Equiv.swap i j) 1 := by
  ext σ
  simp only [symmetrizerOn_coeff, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hσ : ∀ k ∉ ({i, j} : Finset (Fin m)), σ k = k
  · simp only [eq_true hσ, ↓reduceIte]
    rcases perm_eq_one_or_swap_of_fix hij hσ with rfl | rfl
    · simp [Equiv.swap_eq_one_iff, hij]
    · have hne1 : Equiv.swap i j ≠ 1 := by simp [hij]
      simp [hne1.symm]
  · simp only [hσ, ↓reduceIte]
    have hne1 : (1 : Equiv.Perm (Fin m)) ≠ σ := by
      rintro rfl
      exact hσ fun _ _ ↦ rfl
    have hnesw : Equiv.swap i j ≠ σ := by
      rintro rfl
      exact hσ fun k hk ↦ Equiv.swap_apply_of_ne_of_ne (fun h ↦ hk (by simp [h]))
        (fun h ↦ hk (by simp [h]))
    simp [hne1, hnesw]

/-- **Worked `R_{a b c d} F_{c d}` Young symmetrization** (Section 2.7.2, `main.tex:919-987`):
applying `A(0, 1)`, `A(2, 3)`, `S(0, 2)`, `S(1, 3)` to `adj_R_abcd_F_cd` yields exactly `16`
distinct adjacency terms with weights `±1`, including the initial row `[-1, -2, 4, 5, 2, 3]`
(weight `+1`), the intermediate `(0, 2)`-swapped row `[4, -2, -1, 5, 0, 3]` (weight `+1`), and
the final row `[5, 4, -2, -1, 1, 0]` (weight `+1`). -/
theorem worked_example_R_abcd_F_cd :
    let P_riem : MonoidAlgebra ℚ (Equiv.Perm (Fin 6)) :=
      symmetrizerOn ℚ {1, 3} * symmetrizerOn ℚ {0, 2} *
        antisymmetrizerOn ℚ {2, 3} * antisymmetrizerOn ℚ {0, 1}
    let proj := (Adjacency.adjacencyRep ℚ 6 (Fin 2)).asAlgebraHom P_riem
      (MonoidAlgebra.single adj_R_abcd_F_cd 1)
    let row_swap02 : Adjacency 6 (Fin 2) :=
      ⟨![Sum.inr 4, Sum.inl 1, Sum.inl 0, Sum.inr 5, Sum.inr 0, Sum.inr 3], by decide, by decide⟩
    let row_last : Adjacency 6 (Fin 2) :=
      ⟨![Sum.inr 5, Sum.inr 4, Sum.inl 1, Sum.inl 0, Sum.inr 1, Sum.inr 0], by decide, by decide⟩
    proj.coeff.support.card = 16 ∧
      proj.coeff adj_R_abcd_F_cd = 1 ∧
      proj.coeff row_swap02 = 1 ∧
      proj.coeff row_last = 1 := by
  classical
  intro P_riem proj row_swap02 row_last
  let s01 : Equiv.Perm (Fin 6) := Equiv.swap 0 1
  let s23 : Equiv.Perm (Fin 6) := Equiv.swap 2 3
  let s02 : Equiv.Perm (Fin 6) := Equiv.swap 0 2
  let s13 : Equiv.Perm (Fin 6) := Equiv.swap 1 3
  let permOf : Bool × Bool × Bool × Bool → Equiv.Perm (Fin 6) := fun ⟨b3, b2, b1, b0⟩ ↦
    (if b3 then s13 else 1) * (if b2 then s02 else 1) *
      (if b1 then s23 else 1) * (if b0 then s01 else 1)
  let signOf : Bool × Bool × Bool × Bool → ℚ := fun ⟨_, _, b1, b0⟩ ↦
    (if b1 then -1 else 1) * (if b0 then -1 else 1)
  have hP_eq : P_riem = ∑ b : Bool × Bool × Bool × Bool,
      MonoidAlgebra.single (permOf b) (signOf b) := by
    change symmetrizerOn ℚ {1, 3} * symmetrizerOn ℚ {0, 2} *
        antisymmetrizerOn ℚ {2, 3} * antisymmetrizerOn ℚ {0, 1} = _
    rw [symmetrizerOn_pair_eq (1 : Fin 6) 3 (by decide),
      symmetrizerOn_pair_eq (0 : Fin 6) 2 (by decide),
      antisymmetrizerOn_pair_eq (2 : Fin 6) 3 (by decide),
      antisymmetrizerOn_pair_eq (0 : Fin 6) 1 (by decide)]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, permOf, signOf, s01, s23, s02, s13,
      Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, mul_add, add_mul, mul_sub, sub_mul,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_neg, mul_neg, neg_neg, mul_assoc]
    abel
  have hproj_eq : proj = ∑ b : Bool × Bool × Bool × Bool,
      MonoidAlgebra.single (permOf b • adj_R_abcd_F_cd) (signOf b) := by
    change (Adjacency.adjacencyRep ℚ 6 (Fin 2)).asAlgebraHom P_riem
      (MonoidAlgebra.single adj_R_abcd_F_cd 1) = _
    rw [hP_eq, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hsing : MonoidAlgebra.single (permOf b) (signOf b) =
        signOf b • MonoidAlgebra.single (permOf b) (1 : ℚ) := by
      rw [MonoidAlgebra.smul_single', mul_one]
    rw [hsing, map_smul, LinearMap.smul_apply, Representation.asAlgebraHom_single_one,
      Representation.ofMulAction_single, MonoidAlgebra.smul_single', mul_one]
  have hinj : Function.Injective fun b : Bool × Bool × Bool × Bool ↦
      permOf b • adj_R_abcd_F_cd := by
    intro b₁ b₂ h
    have hslot : ∀ u : Fin 6, Sum.map id (⇑(permOf b₁))
        (adj_R_abcd_F_cd.slot ((permOf b₁).symm u)) =
      Sum.map id (⇑(permOf b₂)) (adj_R_abcd_F_cd.slot ((permOf b₂).symm u)) := fun u ↦ by
      have hu := congrFun (congrArg Adjacency.slot h) u
      simpa only [Adjacency.smul_slot] using hu
    have hdec : ∀ x y : Bool × Bool × Bool × Bool,
        (∀ u : Fin 6,
          Sum.map id (⇑(permOf x)) (adj_R_abcd_F_cd.slot ((permOf x).symm u)) =
          Sum.map id (⇑(permOf y)) (adj_R_abcd_F_cd.slot ((permOf y).symm u))) →
        x = y := by decide
    exact hdec b₁ b₂ hslot
  have hcoeff : ∀ b : Bool × Bool × Bool × Bool, proj.coeff (permOf b • adj_R_abcd_F_cd) =
      signOf b := by
    intro b
    rw [hproj_eq, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single b]
    · simp
    · intro b' _ hne
      have hneq : permOf b' • adj_R_abcd_F_cd ≠ permOf b • adj_R_abcd_F_cd :=
        fun h ↦ hne (hinj h)
      simp [hneq]
    · intro h; exact absurd (Finset.mem_univ b) h
  have hsupp : proj.coeff.support = Finset.univ.image (fun b : Bool × Bool × Bool × Bool ↦
      permOf b • adj_R_abcd_F_cd) := by
    ext a
    simp only [Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hne
      by_contra hnot
      apply hne
      rw [hproj_eq, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hneq : permOf b • adj_R_abcd_F_cd ≠ a := fun h ↦ hnot ⟨b, h⟩
      simp [hneq]
    · rintro ⟨b, rfl⟩
      rw [hcoeff b]
      rcases b with ⟨b3, b2, b1, b0⟩
      cases b1 <;> cases b0 <;> norm_num [signOf]
  have h0 : permOf (false, false, false, false) • adj_R_abcd_F_cd = adj_R_abcd_F_cd := by
    ext u; rw [Adjacency.smul_slot]; revert u; decide
  have hsw : permOf (false, true, false, false) • adj_R_abcd_F_cd = row_swap02 := by
    ext u; rw [Adjacency.smul_slot]; revert u; decide
  have hlast : permOf (true, true, true, true) • adj_R_abcd_F_cd = row_last := by
    ext u; rw [Adjacency.smul_slot]; revert u; decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsupp, Finset.card_image_of_injective _ hinj]
    decide
  · rw [← h0]; exact (hcoeff (false, false, false, false)).trans (by norm_num [signOf])
  · rw [← hsw]; exact (hcoeff (false, true, false, false)).trans (by norm_num [signOf])
  · rw [← hlast]; exact (hcoeff (true, true, true, true)).trans (by norm_num [signOf])

/-- **Formalization note (`main.tex:1183-1184`)**: symmetrizing the 4-index contracted tensor
`S_{a b a b}` over all `4! = 24` permutations produces **3** distinct contractions
`S_{a a b b}`, `S_{a b a b}`, `S_{a b b a}` with weight `8` each (i.e.,
`(1/3)(S_{aabb} + S_{abab} + S_{abba})`), rather than 2 terms `(1/2)(S_{abab} + S_{abba})`. -/
theorem symmetrizer_S_abab_eq_three_terms :
    let adj_aabb : Adjacency 4 Empty :=
      ⟨![Sum.inr 1, Sum.inr 0, Sum.inr 3, Sum.inr 2], by decide, by decide⟩
    let adj_abab : Adjacency 4 Empty :=
      ⟨![Sum.inr 2, Sum.inr 3, Sum.inr 0, Sum.inr 1], by decide, by decide⟩
    let adj_abba : Adjacency 4 Empty :=
      ⟨![Sum.inr 3, Sum.inr 2, Sum.inr 1, Sum.inr 0], by decide, by decide⟩
    let res := (Adjacency.adjacencyRep ℚ 4 Empty).asAlgebraHom
      (symmetrizerOn ℚ Finset.univ) (MonoidAlgebra.single adj_abab 1)
    res = MonoidAlgebra.single adj_aabb 8 + MonoidAlgebra.single adj_abab 8 +
        MonoidAlgebra.single adj_abba 8 ∧
      res.coeff.support.card = 3 := by
  classical
  intro adj_aabb adj_abab adj_abba res
  have hres : res = ∑ σ : Equiv.Perm (Fin 4),
      MonoidAlgebra.single (σ • adj_abab) (1 : ℚ) := by
    change (Adjacency.adjacencyRep ℚ 4 Empty).asAlgebraHom
      (symmetrizerOn ℚ Finset.univ) (MonoidAlgebra.single adj_abab 1) = _
    rw [asAlgebraHom_symmetrizerOn_apply]
    have hfilt : ({σ : Equiv.Perm (Fin 4) | ∀ k ∉ (Finset.univ : Finset (Fin 4)), σ k = k} :
        Finset _) = Finset.univ := by ext σ; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    exact Representation.ofMulAction_single σ adj_abab 1
  have hcases : ∀ σ : Equiv.Perm (Fin 4),
      σ • adj_abab = adj_aabb ∨ σ • adj_abab = adj_abab ∨ σ • adj_abab = adj_abba := by
    intro σ
    have hdec : ∀ σ : Equiv.Perm (Fin 4),
        (∀ u, Sum.map id (⇑σ) (adj_abab.slot (σ.symm u)) = adj_aabb.slot u) ∨
        (∀ u, Sum.map id (⇑σ) (adj_abab.slot (σ.symm u)) = adj_abab.slot u) ∨
        (∀ u, Sum.map id (⇑σ) (adj_abab.slot (σ.symm u)) = adj_abba.slot u) := by decide
    rcases hdec σ with h1 | h2 | h3
    · exact Or.inl (Adjacency.ext (funext fun u ↦ by rw [Adjacency.smul_slot]; exact h1 u))
    · exact Or.inr (Or.inl (Adjacency.ext (funext fun u ↦ by rw [Adjacency.smul_slot]; exact h2 u)))
    · exact Or.inr (Or.inr (Adjacency.ext (funext fun u ↦ by rw [Adjacency.smul_slot]; exact h3 u)))
  have hne12 : adj_aabb ≠ adj_abab := fun h ↦ by
    have h0 := congrFun (congrArg Adjacency.slot h) 0; simp [adj_aabb, adj_abab] at h0
  have hne13 : adj_aabb ≠ adj_abba := fun h ↦ by
    have h0 := congrFun (congrArg Adjacency.slot h) 0; simp [adj_aabb, adj_abba] at h0
  have hne23 : adj_abab ≠ adj_abba := fun h ↦ by
    have h0 := congrFun (congrArg Adjacency.slot h) 0; simp [adj_abab, adj_abba] at h0
  have hc1 : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
      ∀ u, Sum.map id (⇑σ) (adj_abab.slot (σ.symm u)) = adj_aabb.slot u).card = 8 := by decide
  have hc2 : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
      ∀ u, Sum.map id (⇑σ) (adj_abab.slot (σ.symm u)) = adj_abab.slot u).card = 8 := by decide
  have hc3 : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
      ∀ u, Sum.map id (⇑σ) (adj_abab.slot (σ.symm u)) = adj_abba.slot u).card = 8 := by decide
  have heq_res : res = MonoidAlgebra.single adj_aabb 8 + MonoidAlgebra.single adj_abab 8 +
      MonoidAlgebra.single adj_abba 8 := by
    ext a
    rw [hres, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    have hcount : ∀ target : Adjacency 4 Empty,
        (∑ σ : Equiv.Perm (Fin 4), if σ • adj_abab = target then (1 : ℚ) else 0) =
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
            ∀ u, Sum.map id (⇑σ) (adj_abab.slot (σ.symm u)) = target.slot u).card : ℚ) := by
      intro target
      have hf : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ σ • adj_abab = target) =
          (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
            ∀ u, Sum.map id (⇑σ) (adj_abab.slot (σ.symm u)) = target.slot u) := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h u ↦ by
            have hu := congrFun (congrArg Adjacency.slot h) u
            simpa only [Adjacency.smul_slot] using hu,
          fun h ↦ Adjacency.ext (funext fun u ↦ by rw [Adjacency.smul_slot]; exact h u)⟩
      rw [← hf, Finset.sum_boole]
    rw [hcount a]
    by_cases ha1 : a = adj_aabb
    · subst ha1; simp [hc1, hne12.symm, hne13.symm]
    · by_cases ha2 : a = adj_abab
      · subst ha2; simp [hc2, hne12, hne23.symm]
      · by_cases ha3 : a = adj_abba
        · subst ha3; simp [hc3, hne13, hne23]
        · simp only [Ne.symm ha1, Ne.symm ha2, Ne.symm ha3, ↓reduceIte, add_zero]
          have hemp : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
              ∀ u, Sum.map id (⇑σ) (adj_abab.slot (σ.symm u)) = a.slot u) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro σ _ heq
            have hσa : σ • adj_abab = a :=
              Adjacency.ext (funext fun u ↦ by rw [Adjacency.smul_slot]; exact heq u)
            rcases hcases σ with h | h | h
            · exact ha1 (hσa.symm.trans h)
            · exact ha2 (hσa.symm.trans h)
            · exact ha3 (hσa.symm.trans h)
          simp [hemp]
  refine ⟨heq_res, ?_⟩
  rw [heq_res]
  have hsupp : (MonoidAlgebra.single adj_aabb (8 : ℚ) + MonoidAlgebra.single adj_abab 8 +
      MonoidAlgebra.single adj_abba 8).coeff.support = {adj_aabb, adj_abab, adj_abba} := by
    ext a
    simp only [Finsupp.mem_support_iff, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
    by_cases ha1 : a = adj_aabb
    · subst ha1; simp [hne12.symm, hne13.symm]
    · by_cases ha2 : a = adj_abab
      · subst ha2; simp [hne12, hne23.symm]
      · by_cases ha3 : a = adj_abba
        · subst ha3; simp [hne13, hne23]
        · simp [ha1, ha2, ha3, Ne.symm ha1, Ne.symm ha2, Ne.symm ha3]
  rw [hsupp, Finset.card_insert_of_notMem (by simp [hne12, hne13]),
    Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]

/-- **Concrete optimisation of `R^μ_{νρλ} F_μ^ν ε^{ijlk}`** (Section 2.7.4, `main.tex:1104-1144`):
for the 10-slot monomial with `R` on slots `0..3`, `F` on slots `4..5` contracted with `0..1`, and
`ε` on slots `6..9` carrying free indices `(i, j, l, k)`, commuting `A(4, 5)` cancels it with
factor `2`, sorting `(i, j, l, k) ↦ (i, j, k, l)` via `Equiv.swap 8 9` flips the sign by `-1`, and
the remaining projector factors through `Q_riem * A(6, 7, 8, 9)` (where `A(6, 7, 8, 9)` can be
dropped on sorted free-index blocks by `isolated_free_block_drop_antisym_iff`). -/
theorem example_RF_eps_optimisation :
    let a : Adjacency 10 (Fin 6) :=
      ⟨![Sum.inr 4, Sum.inr 5, Sum.inl 0, Sum.inl 1,
         Sum.inr 0, Sum.inr 1,
         Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 4], by decide, by decide⟩
    let Q_riem : MonoidAlgebra ℚ (Equiv.Perm (Fin 10)) :=
      symmetrizerOn ℚ {1, 3} * symmetrizerOn ℚ {0, 2} *
        antisymmetrizerOn ℚ {2, 3} * antisymmetrizerOn ℚ {0, 1}
    let P_full : MonoidAlgebra ℚ (Equiv.Perm (Fin 10)) :=
      Q_riem * antisymmetrizerOn ℚ {4, 5} * antisymmetrizerOn ℚ {6, 7, 8, 9}
    let a_sorted : Adjacency 10 (Fin 6) := Equiv.swap (8 : Fin 10) 9 • a
    (Adjacency.adjacencyRep ℚ 10 (Fin 6)).asAlgebraHom P_full (MonoidAlgebra.single a 1) =
      (-2 : ℚ) • (Adjacency.adjacencyRep ℚ 10 (Fin 6)).asAlgebraHom
        (Q_riem * antisymmetrizerOn ℚ {6, 7, 8, 9}) (MonoidAlgebra.single a_sorted 1) := by
  intro a Q_riem P_full a_sorted
  have hAB : IsContractedPair a ({0, 1} : Finset (Fin 10)) ({4, 5} : Finset (Fin 10)) := by
    refine ⟨by decide, ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact ⟨4, by decide, by decide⟩
      · exact ⟨5, by decide, by decide⟩
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
  have hcomm_eps_45 : Commute (antisymmetrizerOn ℚ ({4, 5} : Finset (Fin 10)))
      (antisymmetrizerOn ℚ ({6, 7, 8, 9} : Finset (Fin 10))) :=
    commute_antisymmetrizerOn_of_disjoint (by decide)
  have hcomm_eps_01 : Commute (antisymmetrizerOn ℚ ({0, 1} : Finset (Fin 10)))
      (antisymmetrizerOn ℚ ({6, 7, 8, 9} : Finset (Fin 10))) :=
    commute_antisymmetrizerOn_of_disjoint (by decide)
  have hcomm_eps_23 : Commute (antisymmetrizerOn ℚ ({2, 3} : Finset (Fin 10)))
      (antisymmetrizerOn ℚ ({6, 7, 8, 9} : Finset (Fin 10))) :=
    commute_antisymmetrizerOn_of_disjoint (by decide)
  have hcomm_eps_02 : Commute (symmetrizerOn ℚ ({0, 2} : Finset (Fin 10)))
      (antisymmetrizerOn ℚ ({6, 7, 8, 9} : Finset (Fin 10))) :=
    commute_symmetrizerOn_antisymmetrizerOn_of_disjoint (by decide)
  have hcomm_eps_13 : Commute (symmetrizerOn ℚ ({1, 3} : Finset (Fin 10)))
      (antisymmetrizerOn ℚ ({6, 7, 8, 9} : Finset (Fin 10))) :=
    commute_symmetrizerOn_antisymmetrizerOn_of_disjoint (by decide)
  have hcomm_Q_eps : Commute Q_riem (antisymmetrizerOn ℚ ({6, 7, 8, 9} : Finset (Fin 10))) := by
    change Commute (symmetrizerOn ℚ {1, 3} * symmetrizerOn ℚ {0, 2} *
        antisymmetrizerOn ℚ {2, 3} * antisymmetrizerOn ℚ {0, 1}) _
    exact ((hcomm_eps_13.mul_left hcomm_eps_02).mul_left hcomm_eps_23).mul_left hcomm_eps_01
  -- Rearrange `P_full` to pull `A(4, 5)` right next to `A(0, 1)` on `a`!
  have hP_rearr : P_full =
      (antisymmetrizerOn ℚ ({6, 7, 8, 9} : Finset (Fin 10)) *
        symmetrizerOn ℚ {1, 3} * symmetrizerOn ℚ {0, 2} * antisymmetrizerOn ℚ {2, 3}) *
      (antisymmetrizerOn ℚ {0, 1} * antisymmetrizerOn ℚ {4, 5}) := by
    change Q_riem * antisymmetrizerOn ℚ {4, 5} * antisymmetrizerOn ℚ {6, 7, 8, 9} = _
    calc Q_riem * antisymmetrizerOn ℚ {4, 5} * antisymmetrizerOn ℚ {6, 7, 8, 9}
        = Q_riem * (antisymmetrizerOn ℚ {6, 7, 8, 9} * antisymmetrizerOn ℚ {4, 5}) := by
          rw [mul_assoc, hcomm_eps_45.eq]
      _ = (antisymmetrizerOn ℚ {6, 7, 8, 9} * Q_riem) * antisymmetrizerOn ℚ {4, 5} := by
          rw [← mul_assoc, hcomm_Q_eps.eq]
      _ = (antisymmetrizerOn ℚ {6, 7, 8, 9} * symmetrizerOn ℚ {1, 3} *
            symmetrizerOn ℚ {0, 2} * antisymmetrizerOn ℚ {2, 3}) *
          (antisymmetrizerOn ℚ {0, 1} * antisymmetrizerOn ℚ {4, 5}) := by
          simp only [Q_riem, mul_assoc]
  rw [hP_rearr, map_mul, mul_apply_eq_comp, antisymmetrizerOn_contracted_cancel hAB]
  have hcard45 : ({4, 5} : Finset (Fin 10)).card.factorial = 2 := by decide
  rw [hcard45, map_smul, ← mul_apply_eq_comp, ← map_mul]
  have hback : (antisymmetrizerOn ℚ ({6, 7, 8, 9} : Finset (Fin 10)) *
      symmetrizerOn ℚ {1, 3} * symmetrizerOn ℚ {0, 2} * antisymmetrizerOn ℚ {2, 3}) *
      antisymmetrizerOn ℚ {0, 1} = Q_riem * antisymmetrizerOn ℚ {6, 7, 8, 9} := by
    rw [hcomm_Q_eps.eq]
    simp only [Q_riem, mul_assoc]
  rw [hback]
  have hsw : ∀ k ∉ ({6, 7, 8, 9} : Finset (Fin 10)), Equiv.swap (8 : Fin 10) 9 k = k := by decide
  rw [antisymmetrizerOn_sort_free_block Q_riem {6, 7, 8, 9} a hsw,
    Equiv.Perm.sign_swap (by decide : (8 : Fin 10) ≠ 9)]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Nat.cast_ofNat, smul_smul]
  norm_num
  rfl

end ConcreteAdjacencyExamples

end Papers.arxiv_2208_11946
