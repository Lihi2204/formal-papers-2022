module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "An attack on Zarankiewicz's
   problem through SAT solving", arXiv:2203.02283, https://arxiv.org/abs/2203.02283. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2203_02283.CoveringsPacking449Verify
public import Papers.arxiv_2203_02283.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2203_02283.CoveringsBase
import Papers.arxiv_2203_02283.CoveringsPacking449States
import Papers.arxiv_2203_02283.CoveringsPacking449Certs

/-!
# Permutation Transport and Multiplicity Cases 1–2 for `T_{4,4}(9) ≤ 69` (`arXiv:2203.02283`)

This module provides trimming, `S_9`-transport, `xOf` correspondence identities, the
`StateValid`-to-`Finset` bridge `stateValid_zbounds_of_packing`, and refutations of multiplicity
Cases 1 (`∃ j, 3 ≤ x_j`) and 2 (`max x_j = 2`) for `(4, 4, 9)`-packings of size `70`.
-/

public section

open Finset

namespace Papers.arxiv_2203_02283

/-! ### 1. Trimming, Permutation Transport, and `xOf` Identities -/

/-- Apply an `S_9` permutation to every 5-subset in a packing. -/
@[expose] def mapPacking (g : Equiv.Perm (Fin 9)) (C : Multiset (Finset (Fin 9))) :
    Multiset (Finset (Fin 9)) :=
  C.map (Finset.map g.toEmbedding)

/-- Definitional equation for `mapPacking`. -/
lemma mapPacking_eq (g : Equiv.Perm (Fin 9)) (C : Multiset (Finset (Fin 9))) :
    mapPacking g C = C.map (Finset.map g.toEmbedding) := rfl

/-- Permutation transport preserves packing cardinality. -/
lemma card_mapPacking (g : Equiv.Perm (Fin 9)) (C : Multiset (Finset (Fin 9))) :
    (mapPacking g C).card = C.card := by
  simp [mapPacking]

/-- Permutation transport shifts `coverCount` by the inverse permutation. -/
lemma coverCount_mapPacking (g : Equiv.Perm (Fin 9)) (C : Multiset (Finset (Fin 9)))
    (S : Finset (Fin 9)) :
    coverCount (mapPacking g C) S = coverCount C (S.map g.symm.toEmbedding) := by
  simp only [coverCount_def, mapPacking]
  rw [Multiset.filter_map, Multiset.card_map]
  congr 1
  refine Multiset.filter_congr fun E _ ↦ ?_
  constructor <;> intro h x hx
  · rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzg⟩ := Finset.mem_map.mp (h hy)
    have hzx : z = g.symm y := by
      have := congrArg g.symm hzg
      simpa using this
    exact hzx ▸ hz
  · have h1 : g.symm x ∈ E := h (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
    exact Finset.mem_map.mpr ⟨g.symm x, h1, by simp⟩

/-- Permutation transport preserves the `(4, 4, 9)`-packing property. -/
lemma isPacking_mapPacking (g : Equiv.Perm (Fin 9)) {C : Multiset (Finset (Fin 9))}
    (hC : IsPacking 4 4 9 C) : IsPacking 4 4 9 (mapPacking g C) := by
  rw [isPacking_iff] at hC ⊢
  refine ⟨fun E hE ↦ ?_, fun S hS ↦ ?_⟩
  · rcases Multiset.mem_map.mp hE with ⟨F, hF, rfl⟩
    simp [hC.1 F hF]
  · rw [coverCount_mapPacking]
    exact hC.2 (S.map g.symm.toEmbedding) (by simp [hS])

/-- Any `(4, 4, 9)`-packing of size `70 + n` can be trimmed to size `70`. -/
lemma exists_packing_trim (n : ℕ) :
    ∀ {C : Multiset (Finset (Fin 9))}, IsPacking 4 4 9 C → C.card = 70 + n →
      ∃ C' : Multiset (Finset (Fin 9)), IsPacking 4 4 9 C' ∧ C'.card = 70 := by
  induction n with
  | zero => intro C hC hcard; exact ⟨C, hC, hcard⟩
  | succ k ih =>
      intro C hC hcard
      have hne : C ≠ 0 := by intro h; subst h; simp at hcard
      rcases Multiset.exists_mem_of_ne_zero hne with ⟨E, hE⟩
      rcases Multiset.exists_cons_of_mem hE with ⟨M, hCM⟩
      have hMC : IsPacking 4 4 9 M := by
        rw [isPacking_iff] at hC ⊢
        refine ⟨fun F hF ↦ hC.1 F (hCM ▸ Multiset.mem_cons_of_mem hF), fun S hS ↦ ?_⟩
        have hle : coverCount M S ≤ coverCount C S := by
          rw [coverCount_def, coverCount_def, hCM, Multiset.filter_cons]
          split_ifs <;> simp
        exact hle.trans (hC.2 S hS)
      have hMcard : M.card = 70 + k := by
        have := congrArg Multiset.card hCM
        rw [Multiset.card_cons] at this
        omega
      exact ih hMC hMcard

/-- Multiplicity vector of a `(4, 4, 9)`-packing indexed by `Fin 126`. -/
@[expose] def xOf (C : Multiset (Finset (Fin 9))) (j : Fin 126) : ℕ :=
  C.count (s5Set j)

/-- Definitional equation for `xOf`. -/
lemma xOf_eq (C : Multiset (Finset (Fin 9))) (j : Fin 126) :
    xOf C j = C.count (s5Set j) := rfl

/-- Generic summation identity converting any predicate filter on `xOf C` to `C.filter`. -/
lemma sum_xOf_ite {C : Multiset (Finset (Fin 9))} (hC : ∀ E ∈ C, E.card = 5)
    (p : Fin 126 → Bool) (P : Finset (Fin 9) → Prop) [DecidablePred P]
    (hp : ∀ j : Fin 126, p j = true ↔ P (s5Set j)) :
    (∑ j : Fin 126, if p j then xOf C j else 0) = (C.filter P).card := by
  induction C using Multiset.induction_on with
  | empty => simp [xOf]
  | cons E M ih =>
      have hE : E.card = 5 := hC E (Multiset.mem_cons_self E M)
      rcases forall_card_five_exists_s5Set E hE with ⟨j₀, hj₀⟩
      have hstep : ∀ j : Fin 126,
          (if p j then xOf (E ::ₘ M) j else 0) =
            (if j = j₀ then if p j₀ then 1 else 0 else 0) +
              (if p j then xOf M j else 0) := by
        intro j
        simp only [xOf, Multiset.count_cons, ← hj₀]
        by_cases hj : j = j₀
        · subst hj; by_cases hpj : p j = true <;> simp [hpj, Nat.add_comm]
        · have hne : s5Set j ≠ s5Set j₀ := fun h ↦ hj (s5Set_inj h)
          by_cases hpj : p j = true <;> simp [hj, hne, hpj]
      simp_rw [hstep, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq' Finset.univ j₀,
        ih fun F hF ↦ hC F (Multiset.mem_cons_of_mem hF), Multiset.filter_cons, ← hj₀]
      simp only [Finset.mem_univ, ↓reduceIte]
      by_cases hP : P (s5Set j₀)
      · have hp0 : p j₀ = true := (hp j₀).mpr hP
        simp [hP, hp0, Nat.add_comm]
      · have hp0 : p j₀ = false := Bool.eq_false_iff.mpr fun h ↦ hP ((hp j₀).mp h)
        simp [hP, hp0]

/-- Sum of `xOf C` equals `C.card` for uniform 5-block multisets. -/
lemma sum_xOf {C : Multiset (Finset (Fin 9))} (hC : ∀ E ∈ C, E.card = 5) :
    ∑ j : Fin 126, xOf C j = C.card := by
  have h := sum_xOf_ite hC (fun _ ↦ true) (fun _ ↦ True) (fun _ ↦ by simp)
  simpa using h

/-- `s4CovX (xOf C) i` equals `coverCount C (s4Set i)`. -/
lemma s4CovX_xOf {C : Multiset (Finset (Fin 9))} (hC : ∀ E ∈ C, E.card = 5)
    (i : Fin 126) : s4CovX (xOf C) i = coverCount C (s4Set i) := by
  rw [s4CovX_def, coverCount_def]
  exact sum_xOf_ite hC (s4Sub5 i) (fun E ↦ s4Set i ⊆ E) (fun _ ↦ s4Sub5_iff_subset)

/-- `degX (xOf C) v` counts blocks of `C` containing `v`. -/
lemma degX_xOf {C : Multiset (Finset (Fin 9))} (hC : ∀ E ∈ C, E.card = 5)
    (v : Fin 9) : degX (xOf C) v = (C.filter fun E ↦ v ∈ E).card := by
  rw [degX_def]
  exact sum_xOf_ite hC (fun j ↦ vMem5 j v) (fun E ↦ v ∈ E) (fun _ ↦ vMem5_iff_mem_s5Set)

/-- `pair8X (xOf C) v` counts blocks of `C` containing both `8` and `v`. -/
lemma pair8X_xOf {C : Multiset (Finset (Fin 9))} (hC : ∀ E ∈ C, E.card = 5)
    (v : Fin 9) : pair8X (xOf C) v = (C.filter fun E ↦ (8 : Fin 9) ∈ E ∧ v ∈ E).card := by
  rw [pair8X_def]
  exact sum_xOf_ite hC (fun j ↦ inPair8 j v) (fun E ↦ (8 : Fin 9) ∈ E ∧ v ∈ E)
    (fun _ ↦ inPair8_iff_s5Set)

private lemma c4X_xOf {C : Multiset (Finset (Fin 9))} (hC : ∀ E ∈ C, E.card = 5) :
    c4X (xOf C) = (C.filter fun E ↦ (E.filter fun v : Fin 9 ↦ v.1 < 5).card = 4).card := by
  rw [c4X_def]
  exact sum_xOf_ite hC inC4 (fun E ↦ (E.filter fun v : Fin 9 ↦ v.1 < 5).card = 4)
    (fun _ ↦ inC4_iff_s5Set)

/-- Certificate refutation bridge from a `(4, 4, 9)`-packing `C` of cardinality `70`. -/
lemma stateValid_zbounds_of_packing {C : Multiset (Finset (Fin 9))}
    (hC : IsPacking 4 4 9 C) (hcard : C.card = 70)
    (lb ub : B8 (B16 ℕ)) (degLo degHi : V9) (n0Lo n0Hi : ℕ)
    (hasNondeg c4le4 : Bool) (symMode : ℕ) (pair8 : Bool)
    (hlb : ∀ j : Fin 126, b8Get lb j.1 ≤ xOf C j)
    (hub : ∀ j : Fin 126, xOf C j ≤ b8Get ub j.1)
    (hdlo : ∀ v : Fin 9, v9Get degLo v.1 ≤ degX (xOf C) v)
    (hdhi : ∀ v : Fin 9, degX (xOf C) v ≤ v9Get degHi v.1)
    (hn0 : n0Lo ≤ n0X (xOf C) ∧ n0X (xOf C) ≤ n0Hi)
    (hnd : hasNondeg = true → ∀ v : Fin 9, 35 ≤ degX (xOf C) v)
    (hc4 : c4le4 = true → c4X (xOf C) ≤ 4)
    (hs1 : symMode = 1 →
      (∀ v : Fin 8, degX (xOf C) v.succ ≤ degX (xOf C) 0) ∧
      degX (xOf C) 2 ≤ degX (xOf C) 1 ∧ degX (xOf C) 4 ≤ degX (xOf C) 3 ∧
      degX (xOf C) 5 ≤ degX (xOf C) 4 ∧ degX (xOf C) 7 ≤ degX (xOf C) 6 ∧
      degX (xOf C) 8 ≤ degX (xOf C) 7 ∧ degX (xOf C) 6 ≤ degX (xOf C) 3)
    (hs2 : symMode = 2 →
      (∀ v : Fin 8, degX (xOf C) v.succ ≤ degX (xOf C) 0) ∧
      degX (xOf C) 2 ≤ degX (xOf C) 1 ∧
      degX (xOf C) 4 + degX (xOf C) 7 ≤ degX (xOf C) 3 + degX (xOf C) 6 ∧
      degX (xOf C) 5 + degX (xOf C) 8 ≤ degX (xOf C) 4 + degX (xOf C) 7 ∧
      degX (xOf C) 6 + degX (xOf C) 7 + degX (xOf C) 8 ≤
        degX (xOf C) 3 + degX (xOf C) 4 + degX (xOf C) 5)
    (hp8 : pair8 = true →
      (symMode = 1 ∨ symMode = 2) ∧
      pair8X (xOf C) 1 ≤ pair8X (xOf C) 0 ∧ pair8X (xOf C) 2 ≤ pair8X (xOf C) 1 ∧
      (symMode = 1 →
        pair8X (xOf C) 4 ≤ pair8X (xOf C) 3 ∧ pair8X (xOf C) 5 ≤ pair8X (xOf C) 4 ∧
        pair8X (xOf C) 7 ≤ pair8X (xOf C) 6) ∧
      (symMode = 2 → pair8X (xOf C) 4 ≤ pair8X (xOf C) 3))
    (hsle2 : symMode ≤ 2)
    (hcert : ∃ ct : CertTree, checkState
      ⟨lb, ub, degLo, degHi, n0Lo, n0Hi, hasNondeg, c4le4, symMode, pair8⟩ ct = true) :
    False := by
  rcases hcert with ⟨ct, hct⟩
  rw [isPacking_iff] at hC
  have hxSum : ∑ j : Fin 126, xOf C j = 70 := (sum_xOf hC.1).trans hcard
  have hxS4 : ∀ i : Fin 126, s4CovX (xOf C) i ≤ 3 := fun i ↦ by
    rw [s4CovX_xOf hC.1 i]
    exact hC.2 (s4Set i) (s4Set_card i)
  exact checkState_sound hxSum hxS4 (tr := ct)
    ⟨fun j ↦ ⟨hlb j, hub j⟩, fun v ↦ ⟨hdlo v, hdhi v⟩, hn0, hnd, hc4, hs1, hs2, hp8, hsle2⟩ hct

/-! ### 2. Permutation Builders and Cases 1–2 Refutations -/

/-- Build a permutation of `Fin 9` fixing `P` pointwise and mapping `A` to `B`. -/
lemma exists_perm_disjoint {P A B : Finset (Fin 9)}
    (hPA : Disjoint P A) (hPB : Disjoint P B) (hAB : A.card = B.card) :
    ∃ g : Equiv.Perm (Fin 9), (∀ x ∈ P, g x = x) ∧ A.map g.toEmbedding = B := by
  let R₁ : Finset (Fin 9) := Finset.univ \ (P ∪ A)
  let R₂ : Finset (Fin 9) := Finset.univ \ (P ∪ B)
  have hR : R₁.card = R₂.card := by
    simp only [R₁, R₂, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint hPA, Finset.card_union_of_disjoint hPB, hAB]
  let eAB : A ≃ B := Finset.equivFinOfCardEq hAB |>.trans (Finset.equivFinOfCardEq rfl).symm
  let eR : R₁ ≃ R₂ := Finset.equivFinOfCardEq hR |>.trans (Finset.equivFinOfCardEq rfl).symm
  let f : Fin 9 → Fin 9 := fun x ↦
    if hxP : x ∈ P then x
    else if hxA : x ∈ A then (eAB ⟨x, hxA⟩).1
    else (eR ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by
      simp [Finset.mem_union, hxP, hxA]⟩⟩).1
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ h
    by_cases hx₁P : x₁ ∈ P <;> by_cases hx₂P : x₂ ∈ P
    · simpa [f, hx₁P, hx₂P] using h
    · by_cases hx₂A : x₂ ∈ A
      · have hB := (eAB ⟨x₂, hx₂A⟩).2
        simp only [f, hx₁P, hx₂P, hx₂A, ↓reduceDIte] at h
        exact absurd hB (Finset.disjoint_left.mp hPB (h ▸ hx₁P))
      · have hR₂ := (eR ⟨x₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₂,
          by simp [Finset.mem_union, hx₂P, hx₂A]⟩⟩).2
        simp only [f, hx₁P, hx₂P, hx₂A, ↓reduceDIte] at h
        have h' := (Finset.mem_sdiff.mp hR₂).2
        exact absurd (Finset.mem_union_left B (h ▸ hx₁P)) h'
    · by_cases hx₁A : x₁ ∈ A
      · have hB := (eAB ⟨x₁, hx₁A⟩).2
        simp only [f, hx₁P, hx₂P, hx₁A, ↓reduceDIte] at h
        exact absurd hB (Finset.disjoint_left.mp hPB (h.symm ▸ hx₂P))
      · have hR₂ := (eR ⟨x₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₁,
          by simp [Finset.mem_union, hx₁P, hx₁A]⟩⟩).2
        simp only [f, hx₁P, hx₂P, hx₁A, ↓reduceDIte] at h
        have h' := (Finset.mem_sdiff.mp hR₂).2
        exact absurd (Finset.mem_union_left B (h.symm ▸ hx₂P)) h'
    · by_cases hx₁A : x₁ ∈ A <;> by_cases hx₂A : x₂ ∈ A
      · simp only [f, hx₁P, hx₂P, hx₁A, hx₂A, ↓reduceDIte] at h
        exact congrArg Subtype.val (eAB.injective (Subtype.ext h))
      · have hB := (eAB ⟨x₁, hx₁A⟩).2
        have hR₂ := (eR ⟨x₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₂,
          by simp [Finset.mem_union, hx₂P, hx₂A]⟩⟩).2
        simp only [f, hx₁P, hx₂P, hx₁A, hx₂A, ↓reduceDIte] at h
        have h' := (Finset.mem_sdiff.mp hR₂).2
        exact absurd (Finset.mem_union_right P (h ▸ hB)) h'
      · have hB := (eAB ⟨x₂, hx₂A⟩).2
        have hR₂ := (eR ⟨x₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₁,
          by simp [Finset.mem_union, hx₁P, hx₁A]⟩⟩).2
        simp only [f, hx₁P, hx₂P, hx₁A, hx₂A, ↓reduceDIte] at h
        have h' := (Finset.mem_sdiff.mp hR₂).2
        exact absurd (Finset.mem_union_right P (h.symm ▸ hB)) h'
      · simp only [f, hx₁P, hx₂P, hx₁A, hx₂A, ↓reduceDIte] at h
        exact congrArg Subtype.val (eR.injective (Subtype.ext h))
  let g : Equiv.Perm (Fin 9) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨g, fun x hxP ↦ ?_, ?_⟩
  · change f x = x; simp [f, hxP]
  · refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (by simp [hAB])
    rcases Finset.mem_map.mp hy with ⟨x, hxA, rfl⟩
    have hxP : x ∉ P := fun h ↦ Finset.disjoint_left.mp hPA h hxA
    change f x ∈ B
    simp [f, hxP, hxA, (eAB ⟨x, hxA⟩).2]

/-- Permutation transport preserves block counts. -/
lemma count_mapPacking_eq (g : Equiv.Perm (Fin 9)) (C : Multiset (Finset (Fin 9)))
    (E : Finset (Fin 9)) :
    (mapPacking g C).count (E.map g.toEmbedding) = C.count E := by
  simp only [mapPacking, Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
  congr 1
  refine Multiset.filter_congr fun F _ ↦ ?_
  dsimp only [Function.comp_def]
  exact (Finset.map_injective g.toEmbedding).eq_iff

/-- No `(4, 4, 9)`-packing of size `70` contains a block with multiplicity `≥ 3`. -/
lemma case1_false {C : Multiset (Finset (Fin 9))} (hC : IsPacking 4 4 9 C)
    (hcard : C.card = 70) (hge3 : ∃ j₀ : Fin 126, 3 ≤ xOf C j₀) : False := by
  rcases hge3 with ⟨j₀, hj₀⟩
  have hs50 : (s5Set 0).card = 5 := s5Set_card 0
  have hs5j : (s5Set j₀).card = 5 := s5Set_card j₀
  rcases exists_perm_disjoint (P := ∅) (Finset.disjoint_empty_left _)
    (Finset.disjoint_empty_left _) (hs5j.trans hs50.symm) with ⟨g, -, hg⟩
  let C' := mapPacking g C
  have hC' : IsPacking 4 4 9 C' := isPacking_mapPacking g hC
  have hcard' : C'.card = 70 := (card_mapPacking g C).trans hcard
  have hcount : C'.count (s5Set 0) = C.count (s5Set j₀) := by
    rw [← hg]
    exact count_mapPacking_eq g C (s5Set j₀)
  have hx0 : 3 ≤ xOf C' 0 := by simpa [xOf, hcount] using hj₀
  have hlb_all : (List.finRange 126).all
      (fun j ↦ b8Get stInitCASE1.lb j.1 == if j.1 == 0 then 3 else 0) = true := by decide
  have hub_all : (List.finRange 126).all
      (fun j ↦ b8Get stInitCASE1.ub j.1 == 70) = true := by decide
  refine stateValid_zbounds_of_packing hC' hcard' stInitCASE1.lb stInitCASE1.ub
    stInitCASE1.degLo stInitCASE1.degHi stInitCASE1.n0Lo stInitCASE1.n0Hi
    stInitCASE1.hasNondeg stInitCASE1.c4le4 stInitCASE1.symMode stInitCASE1.pair8
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by decide) cert_CASE1
  · intro j
    have hlbj := beq_iff_eq.mp (List.all_eq_true.mp hlb_all j (List.mem_finRange j))
    rw [hlbj]
    by_cases hj0 : j.1 = 0
    · have hjz : j = 0 := Fin.ext hj0; subst hjz; simpa using hx0
    · simp [hj0]
  · intro j
    have hubj := beq_iff_eq.mp (List.all_eq_true.mp hub_all j (List.mem_finRange j))
    rw [hubj]
    have h1 : xOf C' j ≤ ∑ k : Fin 126, xOf C' k :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have hC'_rw := hC'; rw [isPacking_iff] at hC'_rw
    rwa [sum_xOf hC'_rw.1, hcard'] at h1
  · intro v; fin_cases v <;> exact Nat.zero_le _
  · intro v
    have hdle : degX (xOf C') v ≤ 70 := by
      have hC'_rw := hC'; rw [isPacking_iff] at hC'_rw
      rw [degX_xOf hC'_rw.1 v]
      exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq hcard'
    fin_cases v <;> exact hdle.trans (by decide)
  · constructor
    · exact Nat.zero_le _
    · have hn0le : n0X (xOf C') ≤ 70 := by
        calc n0X (xOf C') = ∑ j : Fin 126, if inN0 j then xOf C' j else 0 := rfl
          _ ≤ ∑ j : Fin 126, xOf C' j :=
            Finset.sum_le_sum fun j _ ↦ by cases inN0 j <;> simp
          _ = 70 := by
            have hC'_rw := hC'; rw [isPacking_iff] at hC'_rw
            rw [sum_xOf hC'_rw.1, hcard']
      exact hn0le
  · intro h; change false = true at h; cases h
  · intro h; change false = true at h; cases h
  · intro h; change (0 : ℕ) = 1 at h; cases h
  · intro h; change (0 : ℕ) = 2 at h; cases h
  · intro h; change false = true at h; cases h

private lemma stateValid_case12_aux {C : Multiset (Finset (Fin 9))}
    (hC : IsPacking 4 4 9 C) (hcard : C.card = 70) (st : TreeState)
    (hlb : ∀ j : Fin 126, b8Get st.lb j.1 ≤ xOf C j)
    (hub : ∀ j : Fin 126, xOf C j ≤ b8Get st.ub j.1)
    (hdlo : st.degLo = zV9) (hdhi : st.degHi = ⟨70, 70, 70, 70, 70, 70, 70, 70, 70⟩)
    (hn0lo : st.n0Lo = 0) (hn0hi : st.n0Hi = 70)
    (hnd : st.hasNondeg = false) (hc4 : st.c4le4 = true → c4X (xOf C) ≤ 4)
    (hsm : st.symMode = 0) (hp8 : st.pair8 = false)
    (hcert : ∃ ct : CertTree, checkState st ct = true) : False := by
  refine stateValid_zbounds_of_packing hC hcard st.lb st.ub st.degLo st.degHi
    st.n0Lo st.n0Hi st.hasNondeg st.c4le4 st.symMode st.pair8 hlb hub ?_ ?_ ?_ ?_ hc4
    (by simp [hsm]) (by simp [hsm]) (by simp [hp8]) (by omega) hcert
  · intro v; rw [hdlo]; fin_cases v <;> exact Nat.zero_le _
  · intro v
    have hdle : degX (xOf C) v ≤ 70 := by
      have hCr := hC; rw [isPacking_iff] at hCr
      rw [degX_xOf hCr.1 v]
      exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq hcard
    rw [hdhi]; fin_cases v <;> exact hdle
  · constructor
    · rw [hn0lo]; exact Nat.zero_le _
    · rw [hn0hi]
      calc n0X (xOf C) = ∑ j : Fin 126, if inN0 j then xOf C j else 0 := rfl
        _ ≤ ∑ j : Fin 126, xOf C j := Finset.sum_le_sum fun j _ ↦ by cases inN0 j <;> simp
        _ = 70 := by
          have hCr := hC; rw [isPacking_iff] at hCr
          rw [sum_xOf hCr.1, hcard]
  · simp [hnd]

private def c4Mask (v : Fin 5) (w : Fin 4) : ℕ :=
  (31 ^^^ (1 <<< v.1)) ||| (1 <<< (w.1 + 5))

private def c4Set (v : Fin 5) (w : Fin 4) : Finset (Fin 9) :=
  insert ⟨w.1 + 5, by omega⟩ (({0, 1, 2, 3, 4} : Finset (Fin 9)).erase ⟨v.1, by omega⟩)

private lemma mem_fin5Set (x : Fin 9) :
    x ∈ ({0, 1, 2, 3, 4} : Finset (Fin 9)) ↔ x.1 < 5 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  omega

private lemma fin5Set_card : ({0, 1, 2, 3, 4} : Finset (Fin 9)).card = 5 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp

private lemma testBit_31 (k : ℕ) (hk : k < 9) : (31 : ℕ).testBit k = decide (k < 5) := by
  have h : (List.range 9).all (fun m ↦ (31 : ℕ).testBit m == decide (m < 5)) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp h k (List.mem_range.mpr hk))

private lemma testBit_shiftLeft_one (m k : ℕ) : (1 <<< m).testBit k = decide (k = m) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases h : k = m
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma mem_c4Set_iff (v : Fin 5) (w : Fin 4) (y : Fin 9) :
    y ∈ c4Set v w ↔ y.1 = w.1 + 5 ∨ (y.1 < 5 ∧ y.1 ≠ v.1) := by
  rw [c4Set, Finset.mem_insert, Finset.mem_erase, mem_fin5Set]
  simp only [ne_eq, Fin.ext_iff]
  exact ⟨fun h ↦ h.imp id (fun h' ↦ ⟨h'.2, h'.1⟩), fun h ↦ h.imp id (fun h' ↦ ⟨h'.2, h'.1⟩)⟩

private lemma maskToFinset_c4Mask (v : Fin 5) (w : Fin 4) :
    maskToFinset 9 (c4Mask v w) = c4Set v w := by
  ext y
  rw [mem_maskToFinset, mem_c4Set_iff]
  simp only [c4Mask, Nat.testBit_or, Nat.testBit_xor, testBit_31 y.1 y.2, testBit_shiftLeft_one]
  have hv := v.2
  have hw := w.2
  by_cases hy5 : y.1 < 5 <;> by_cases hyv : y.1 = v.1 <;> by_cases hyw : y.1 = w.1 + 5 <;>
    simp [hy5, hyv, hyw]

private lemma c4Set_card (v : Fin 5) (w : Fin 4) : (c4Set v w).card = 5 := by
  have hv : (⟨v.1, by omega⟩ : Fin 9) ∈ ({0, 1, 2, 3, 4} : Finset (Fin 9)) :=
    (mem_fin5Set _).mpr v.2
  have hw : (⟨w.1 + 5, by omega⟩ : Fin 9) ∉
      (({0, 1, 2, 3, 4} : Finset (Fin 9)).erase ⟨v.1, by omega⟩) := by
    intro h
    have hlt := (mem_fin5Set _).mp (Finset.mem_of_mem_erase h)
    dsimp at hlt; omega
  rw [c4Set, Finset.card_insert_of_notMem hw, Finset.card_erase_of_mem hv, fin5Set_card]

private lemma c4Set_ne_s5Set0 (v : Fin 5) (w : Fin 4) : c4Set v w ≠ s5Set 0 := by
  intro h
  have hw : (⟨w.1 + 5, by omega⟩ : Fin 9) ∈ c4Set v w := Finset.mem_insert_self _ _
  rw [h, s5Set_zero, mem_fin5Set] at hw
  dsimp at hw; omega

private lemma c4Set_inj {v₁ v₂ : Fin 5} {w₁ w₂ : Fin 4}
    (h : c4Set v₁ w₁ = c4Set v₂ w₂) : v₁ = v₂ ∧ w₁ = w₂ := by
  have hw1 : (⟨w₁.1 + 5, by omega⟩ : Fin 9) ∈ c4Set v₂ w₂ :=
    h ▸ Finset.mem_insert_self _ _
  rw [c4Set, Finset.mem_insert] at hw1
  have hw : w₁ = w₂ := by
    rcases hw1 with hw1 | hw1
    · exact Fin.ext (by have := congrArg Fin.val hw1; dsimp at this; omega)
    · have hlt := (mem_fin5Set _).mp (Finset.mem_of_mem_erase hw1)
      dsimp at hlt; omega
  subst hw
  have hv1 : (⟨v₁.1, by omega⟩ : Fin 9) ∉ c4Set v₁ w₁ := by
    rw [c4Set, Finset.mem_insert]
    rintro (h' | h')
    · have := congrArg Fin.val h'; dsimp at this; omega
    · exact Finset.notMem_erase _ _ h'
  have hv2 : (⟨v₁.1, by omega⟩ : Fin 9) ∉ c4Set v₂ w₁ := h ▸ hv1
  have hv : v₁ = v₂ := by
    by_contra hne
    apply hv2
    rw [c4Set, Finset.mem_insert]
    right
    exact Finset.mem_erase.mpr
      ⟨fun h' ↦ hne (Fin.ext (by simpa using congrArg Fin.val h')), (mem_fin5Set _).mpr v₁.2⟩
  exact ⟨hv, rfl⟩

private lemma inC4_iff_c4Mask_bool :
    (List.finRange 126).all (fun j ↦
      inC4 j == (List.finRange 5).any (fun v ↦
        (List.finRange 4).any (fun w ↦ s5Mask j == c4Mask v w))) = true := by
  decide

private lemma inC4_iff_c4Mask (j : Fin 126) :
    inC4 j = true ↔ ∃ v : Fin 5, ∃ w : Fin 4, s5Mask j = c4Mask v w := by
  have h := beq_iff_eq.mp (List.all_eq_true.mp inC4_iff_c4Mask_bool j (List.mem_finRange j))
  rw [h, List.any_eq_true]
  simp only [List.any_eq_true, beq_iff_eq, List.mem_finRange, true_and]

private lemma s4Sub_c4Set (v : Fin 5) (w : Fin 4) :
    ({0, 1, 2, 3, 4} : Finset (Fin 9)).erase ⟨v.1, by omega⟩ ⊆ c4Set v w :=
  Finset.subset_insert _ _

private lemma s4Sub_s5Set0 (v : Fin 5) :
    ({0, 1, 2, 3, 4} : Finset (Fin 9)).erase ⟨v.1, by omega⟩ ⊆ s5Set 0 := by
  rw [s5Set_zero]; exact Finset.erase_subset _ _

private def liftTail4Perm (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 9) where
  toFun i := if h : i.1 < 5 then i else ⟨(σ ⟨i.1 - 5, by omega⟩).1 + 5, by omega⟩
  invFun i := if h : i.1 < 5 then i else ⟨(σ.symm ⟨i.1 - 5, by omega⟩).1 + 5, by omega⟩
  left_inv i := by
    by_cases h : i.1 < 5
    · simp [h]
    · have hi : ¬ ((σ ⟨i.1 - 5, by omega⟩).1 + 5 < 5) := by omega
      ext; simp [h, hi]; omega
  right_inv i := by
    by_cases h : i.1 < 5
    · simp [h]
    · have hi : ¬ ((σ.symm ⟨i.1 - 5, by omega⟩).1 + 5 < 5) := by omega
      ext; simp [h, hi]; omega

private def liftHead5Perm (σ : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 9) where
  toFun i := if h : i.1 < 5 then ⟨(σ ⟨i.1, h⟩).1, by omega⟩ else i
  invFun i := if h : i.1 < 5 then ⟨(σ.symm ⟨i.1, h⟩).1, by omega⟩ else i
  left_inv i := by
    by_cases h : i.1 < 5
    · have hi : (σ ⟨i.1, h⟩).1 < 5 := (σ ⟨i.1, h⟩).2
      ext; simp [h, hi]
    · simp [h]
  right_inv i := by
    by_cases h : i.1 < 5
    · have hi : (σ.symm ⟨i.1, h⟩).1 < 5 := (σ.symm ⟨i.1, h⟩).2
      ext; simp [h, hi]
    · simp [h]

private lemma liftTail4Perm_lt5 (σ : Equiv.Perm (Fin 4)) {x : Fin 9} (hx : x.1 < 5) :
    liftTail4Perm σ x = x := by
  ext; simp [liftTail4Perm, hx]

private lemma liftHead5Perm_lt5 (σ : Equiv.Perm (Fin 5)) {x : Fin 9} (hx : x.1 < 5) :
    (liftHead5Perm σ x).1 < 5 := by
  simp [liftHead5Perm, hx]

private lemma c4Set_map_liftTail4Perm (σ : Equiv.Perm (Fin 4)) (v : Fin 5) (w : Fin 4) :
    (c4Set v w).map (liftTail4Perm σ).toEmbedding = c4Set v (σ w) := by
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_c4Set_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with hxw | ⟨hx5, hxv⟩
    · left
      have hxnot : ¬ x.1 < 5 := by omega
      have hsub : (⟨x.1 - 5, by omega⟩ : Fin 4) = w := Fin.ext (by dsimp; omega)
      simp [liftTail4Perm, hxnot, hsub]
    · right; rw [liftTail4Perm_lt5 σ hx5]; exact ⟨hx5, hxv⟩
  · intro hy
    rcases hy with hyw | ⟨hy5, hyv⟩
    · refine ⟨⟨w.1 + 5, by omega⟩, Or.inl rfl, ?_⟩
      ext; simp [liftTail4Perm]; omega
    · exact ⟨y, Or.inr ⟨hy5, hyv⟩, liftTail4Perm_lt5 σ hy5⟩

private lemma c4Set_map_liftHead5Perm (σ : Equiv.Perm (Fin 5)) (v : Fin 5) (w : Fin 4) :
    (c4Set v w).map (liftHead5Perm σ).toEmbedding = c4Set (σ v) w := by
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_c4Set_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with hxw | ⟨hx5, hxv⟩
    · left
      have hxnot : ¬ x.1 < 5 := by omega
      have hfix : liftHead5Perm σ x = x := by ext; simp [liftHead5Perm, hxnot]
      rw [hfix]; exact hxw
    · right
      refine ⟨liftHead5Perm_lt5 σ hx5, ?_⟩
      intro h
      have hx' : (liftHead5Perm σ x).1 = (σ ⟨x.1, hx5⟩).1 := by simp [liftHead5Perm, hx5]
      rw [hx'] at h
      have heq := congrArg Fin.val (σ.injective (Fin.ext h))
      exact hxv heq
  · intro hy
    rcases hy with hyw | ⟨hy5, hyv⟩
    · refine ⟨⟨w.1 + 5, by omega⟩, Or.inl rfl, ?_⟩
      ext; simp [liftHead5Perm, hyw]
    · refine ⟨⟨(σ.symm ⟨y.1, hy5⟩).1, by omega⟩, Or.inr ⟨(σ.symm ⟨y.1, hy5⟩).2, ?_⟩, ?_⟩
      · intro h
        apply hyv
        have := congrArg σ (Fin.ext h : σ.symm ⟨y.1, hy5⟩ = v)
        simpa using congrArg Fin.val this
      · ext; simp [liftHead5Perm, (σ.symm ⟨y.1, hy5⟩).2]

private lemma s5Set0_map_liftTail4Perm (σ : Equiv.Perm (Fin 4)) :
    (s5Set 0).map (liftTail4Perm σ).toEmbedding = s5Set 0 := by
  rw [s5Set_zero]
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_fin5Set]
  constructor
  · rintro ⟨x, hx, rfl⟩; rw [liftTail4Perm_lt5 σ hx]; exact hx
  · intro hy; exact ⟨y, hy, liftTail4Perm_lt5 σ hy⟩

private lemma s5Set0_map_liftHead5Perm (σ : Equiv.Perm (Fin 5)) :
    (s5Set 0).map (liftHead5Perm σ).toEmbedding = s5Set 0 := by
  rw [s5Set_zero]
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_fin5Set]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact liftHead5Perm_lt5 σ hx
  · intro hy
    refine ⟨⟨(σ.symm ⟨y.1, hy⟩).1, by omega⟩, (σ.symm ⟨y.1, hy⟩).2, ?_⟩
    ext; simp [liftHead5Perm, (σ.symm ⟨y.1, hy⟩).2]

private def checkDegHi70 (v : V9) : Bool :=
  v.v0 == 70 && v.v1 == 70 && v.v2 == 70 && v.v3 == 70 &&
  v.v4 == 70 && v.v5 == 70 && v.v6 == 70 && v.v7 == 70 && v.v8 == 70

private lemma checkDegHi70_eq {v : V9} (h : checkDegHi70 v = true) :
    v = ⟨70, 70, 70, 70, 70, 70, 70, 70, 70⟩ := by
  rcases v with ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8⟩
  simp only [checkDegHi70, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

private def checkWState (st : TreeState) (wm0 wm1 wm2 wm3 wm4 : ℕ) : Bool :=
  (b8Get st.lb 0 == 2) && (b8Get st.ub 0 == 2) &&
  (st.degLo.v0 + st.degLo.v1 + st.degLo.v2 + st.degLo.v3 + st.degLo.v4 +
    st.degLo.v5 + st.degLo.v6 + st.degLo.v7 + st.degLo.v8 == 0) &&
  checkDegHi70 st.degHi &&
  (st.n0Lo == 0) && (st.n0Hi == 70) && (!st.hasNondeg) && (!st.c4le4) &&
  (st.symMode == 0) && (!st.pair8) &&
  ((List.finRange 126).all fun j ↦
    if j.1 == 0 then true
    else if !(inC4 j) then b8Get st.lb j.1 == 0 && b8Get st.ub j.1 == 2
    else
      let wm : Fin 5 → ℕ := ![wm0, wm1, wm2, wm3, wm4]
      (List.finRange 5).all fun v ↦ (List.finRange 4).all fun w ↦
        if s5Mask j == c4Mask v w then
          let target := if w.1 + 5 == wm v then 1 else 0
          b8Get st.lb j.1 == target && b8Get st.ub j.1 == target
        else true)

private lemma case2_W_refute {C : Multiset (Finset (Fin 9))} (hC : IsPacking 4 4 9 C)
    (hcard : C.card = 70) (hx0 : xOf C 0 = 2) (hx2 : ∀ j : Fin 126, xOf C j ≤ 2)
    (st : TreeState) (wm : Fin 5 → Fin 4)
    (hw : ∀ v : Fin 5, ∀ w : Fin 4, C.count (c4Set v w) = if w = wm v then 1 else 0)
    (hchk : checkWState st ((wm 0).1 + 5) ((wm 1).1 + 5) ((wm 2).1 + 5) ((wm 3).1 + 5)
      ((wm 4).1 + 5) = true)
    (hcert : ∃ ct : CertTree, checkState st ct = true) : False := by
  simp only [checkWState, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.all_eq_true, List.mem_finRange, true_implies] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlb0, hub0⟩, hdlo⟩, hdhi⟩, hn0lo⟩, hn0hi⟩, hnd⟩, hc4⟩, hsm⟩, hp8⟩,
    hjall⟩
  refine stateValid_case12_aux hC hcard st ?_ ?_ ?_ (checkDegHi70_eq hdhi)
    hn0lo hn0hi hnd (by simp [hc4]) hsm hp8 hcert
  · intro j
    have hj := hjall j
    by_cases hj0 : j.1 = 0
    · have hjz : j = 0 := Fin.ext hj0
      subst hjz
      change b8Get st.lb 0 ≤ xOf C 0
      omega
    · by_cases hc : inC4 j = true
      · simp only [hj0, ↓reduceIte, hc, Bool.true_eq_false] at hj
        rcases (inC4_iff_c4Mask j).mp hc with ⟨v, w, hmask⟩
        have hj' := List.all_eq_true.mp (List.all_eq_true.mp hj v (List.mem_finRange v))
          w (List.mem_finRange w)
        have hwm : ![((wm 0).1 + 5), ((wm 1).1 + 5), ((wm 2).1 + 5),
            ((wm 3).1 + 5), ((wm 4).1 + 5)] v = (wm v).1 + 5 := by
          fin_cases v <;> rfl
        simp only [hmask, ite_true, Bool.and_eq_true, beq_iff_eq, hwm] at hj'
        have hsj : s5Set j = c4Set v w := by rw [s5Set_def, hmask, maskToFinset_c4Mask]
        have hcnt : xOf C j = if w = wm v then 1 else 0 := by rw [xOf, hsj, hw v w]
        rw [hcnt, hj'.1]
        split_ifs with heq <;> simp_all; omega
      · have hcf : inC4 j = false := Bool.eq_false_iff.mpr hc
        simp only [hj0, ↓reduceIte, hcf, Bool.and_eq_true, beq_iff_eq] at hj
        omega
  · intro j
    have hj := hjall j
    by_cases hj0 : j.1 = 0
    · have hjz : j = 0 := Fin.ext hj0
      subst hjz
      change xOf C 0 ≤ b8Get st.ub 0
      omega
    · by_cases hc : inC4 j = true
      · simp only [hj0, ↓reduceIte, hc, Bool.true_eq_false] at hj
        rcases (inC4_iff_c4Mask j).mp hc with ⟨v, w, hmask⟩
        have hj' := List.all_eq_true.mp (List.all_eq_true.mp hj v (List.mem_finRange v))
          w (List.mem_finRange w)
        have hwm : ![((wm 0).1 + 5), ((wm 1).1 + 5), ((wm 2).1 + 5),
            ((wm 3).1 + 5), ((wm 4).1 + 5)] v = (wm v).1 + 5 := by
          fin_cases v <;> rfl
        simp only [hmask, ite_true, Bool.and_eq_true, beq_iff_eq, hwm] at hj'
        have hsj : s5Set j = c4Set v w := by rw [s5Set_def, hmask, maskToFinset_c4Mask]
        have hcnt : xOf C j = if w = wm v then 1 else 0 := by rw [xOf, hsj, hw v w]
        rw [hcnt, hj'.2]
        split_ifs with heq <;> simp_all
      · have hcf : inC4 j = false := Bool.eq_false_iff.mpr hc
        simp only [hj0, ↓reduceIte, hcf, Bool.and_eq_true, beq_iff_eq] at hj
        rw [hj.2]; exact hx2 j
  · rcases hdl : st.degLo with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8⟩
    rw [hdl] at hdlo
    dsimp only at hdlo
    have : v0 = 0 ∧ v1 = 0 ∧ v2 = 0 ∧ v3 = 0 ∧ v4 = 0 ∧
        v5 = 0 ∧ v6 = 0 ∧ v7 = 0 ∧ v8 = 0 := by omega
    rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl

private lemma sum_count_eq_card_filter {α : Type*} [DecidableEq α]
    (C : Multiset α) (T : Finset α) :
    ∑ E ∈ T, C.count E = (C.filter fun E ↦ E ∈ T).card := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons A M ih =>
      simp_rw [Multiset.count_cons, Finset.sum_add_distrib, ih, Multiset.filter_cons]
      by_cases hA : A ∈ T
      · have h1 : (∑ x ∈ T, if x = A then 1 else 0) = 1 := by
          rw [Finset.sum_ite_eq']; simp [hA]
        rw [h1]; simp [hA]
      · have h0 : (∑ x ∈ T, if x = A then 1 else 0) = 0 := by
          rw [Finset.sum_ite_eq']; simp [hA]
        rw [h0]; simp [hA]

private lemma sum_count_le_filter {α : Type*} [DecidableEq α]
    (C : Multiset α) (T : Finset α) (P : α → Prop) [DecidablePred P]
    (hT : ∀ E ∈ T, P E) :
    ∑ E ∈ T, C.count E ≤ (C.filter P).card := by
  rw [sum_count_eq_card_filter]
  induction C using Multiset.induction_on with
  | empty => simp
  | cons A M ih =>
      rw [Multiset.filter_cons, Multiset.filter_cons]
      by_cases hA : A ∈ T
      · simp [hA, hT A hA, ih]
      · simp only [hA, ↓reduceIte]
        split_ifs <;> simp <;> omega

private lemma count_c4_le_one_of_x0_eq2 {C : Multiset (Finset (Fin 9))}
    (hC : IsPacking 4 4 9 C) (hx0 : xOf C 0 = 2) (v : Fin 5) :
    ∑ w : Fin 4, C.count (c4Set v w) ≤ 1 := by
  let S : Finset (Fin 9) := ({0, 1, 2, 3, 4} : Finset (Fin 9)).erase ⟨v.1, by omega⟩
  have hvmem : (⟨v.1, by omega⟩ : Fin 9) ∈ ({0, 1, 2, 3, 4} : Finset (Fin 9)) :=
    (mem_fin5Set _).mpr v.2
  have hScard : S.card = 4 := by
    rw [show S = ({0, 1, 2, 3, 4} : Finset (Fin 9)).erase ⟨v.1, by omega⟩ from rfl,
      Finset.card_erase_of_mem hvmem, fin5Set_card]
  have hcov : coverCount C S ≤ 3 := (isPacking_iff 4 4 9 C).mp hC |>.2 S hScard
  let T : Finset (Finset (Fin 9)) :=
    insert (s5Set 0) (Finset.univ.image fun w : Fin 4 ↦ c4Set v w)
  have hsum_le : ∑ E ∈ T, C.count E ≤ coverCount C S := by
    rw [coverCount_def]
    refine sum_count_le_filter C T (fun E ↦ S ⊆ E) fun E hE ↦ ?_
    rcases Finset.mem_insert.mp hE with rfl | himg
    · exact s4Sub_s5Set0 v
    · rcases Finset.mem_image.mp himg with ⟨w, _, rfl⟩
      exact s4Sub_c4Set v w
  have hT_eq : ∑ E ∈ T, C.count E =
      C.count (s5Set 0) + ∑ w : Fin 4, C.count (c4Set v w) := by
    have hnot : s5Set 0 ∉ Finset.univ.image fun w : Fin 4 ↦ c4Set v w := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro w h; exact c4Set_ne_s5Set0 v w h
    rw [Finset.sum_insert hnot, Finset.sum_image]
    intro w₁ _ w₂ _ h; exact (c4Set_inj h).2
  have h0 : C.count (s5Set 0) = 2 := by simpa [xOf] using hx0
  omega

private lemma c4X_eq_sum_c4Set (D : Multiset (Finset (Fin 9))) :
    c4X (xOf D) = ∑ v : Fin 5, ∑ w : Fin 4, D.count (c4Set v w) := by
  have hrow : ∀ j : Fin 126, (if inC4 j then xOf D j else 0) =
      ∑ p : Fin 5 × Fin 4, if s5Mask j = c4Mask p.1 p.2 then D.count (c4Set p.1 p.2) else 0 := by
    intro j
    by_cases hc : inC4 j = true
    · simp only [hc, ↓reduceIte, xOf]
      rcases (inC4_iff_c4Mask j).mp hc with ⟨v₀, w₀, hv₀⟩
      rw [Finset.sum_eq_single (v₀, w₀)]
      · simp [hv₀, s5Set_def, maskToFinset_c4Mask]
      · intro p _ hne
        by_contra hnz
        have hmask : s5Mask j = c4Mask p.1 p.2 := by
          by_contra hneq; simp [hneq] at hnz
        have hset : c4Set v₀ w₀ = c4Set p.1 p.2 := by
          rw [← maskToFinset_c4Mask, ← hv₀, hmask, maskToFinset_c4Mask]
        have hp := c4Set_inj hset
        exact hne (Prod.ext hp.1.symm hp.2.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hc]
      symm
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      split_ifs with hmask
      · exact absurd ((inC4_iff_c4Mask j).mpr ⟨p.1, p.2, hmask⟩) hc
      · rfl
  calc c4X (xOf D)
      = ∑ j : Fin 126,
          ∑ p : Fin 5 × Fin 4, if s5Mask j = c4Mask p.1 p.2 then D.count (c4Set p.1 p.2) else 0 :=
          Finset.sum_congr rfl fun j _ ↦ hrow j
    _ = ∑ p : Fin 5 × Fin 4,
          ∑ j : Fin 126, if s5Mask j = c4Mask p.1 p.2 then D.count (c4Set p.1 p.2) else 0 :=
          Finset.sum_comm
    _ = ∑ p : Fin 5 × Fin 4, D.count (c4Set p.1 p.2) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rcases forall_card_five_exists_s5Set (c4Set p.1 p.2) (c4Set_card p.1 p.2) with ⟨j₀, hj₀⟩
          have hjmask : s5Mask j₀ = c4Mask p.1 p.2 := by
            apply maskToFinset9_inj (s5Mask_lt j₀)
              (by rcases p with ⟨v, w⟩; fin_cases v <;> fin_cases w <;> decide)
            simpa [s5Set_def, maskToFinset_c4Mask] using hj₀
          rw [Finset.sum_eq_single j₀]
          · simp [hjmask]
          · intro j _ hne
            split_ifs with hmask
            · exfalso
              have hset : s5Set j = c4Set p.1 p.2 := by
                rw [s5Set_def, hmask, maskToFinset_c4Mask]
              exact hne (s5Set_inj (hset.trans hj₀.symm))
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ v : Fin 5, ∑ w : Fin 4, D.count (c4Set v w) := Fintype.sum_prod_type _

private lemma card_filter_le_eq_sum_eq (h : Fin 5 → Fin 4) (k : Fin 4) :
    (Finset.univ.filter fun u : Fin 5 ↦ h u ≤ k).card =
      ∑ c ∈ Finset.Iic k, (Finset.univ.filter fun u : Fin 5 ↦ h u = c).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : h u ≤ k
  · simp [hu, Finset.mem_Iic.mpr hu]
  · simp [hu, Finset.mem_Iic]

private lemma mono_fin5_le_iff_card {h : Fin 5 → Fin 4} (hh : Monotone h)
    (k : Fin 4) (v : Fin 5) :
    h v ≤ k ↔ v.1 + 1 ≤ (Finset.univ.filter fun u : Fin 5 ↦ h u ≤ k).card := by
  constructor
  · intro hv
    have hsub : Finset.Iic v ⊆ Finset.univ.filter fun u : Fin 5 ↦ h u ≤ k := fun u hu ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, (hh (Finset.mem_Iic.mp hu)).trans hv⟩
    have hcard : (Finset.Iic v).card = v.1 + 1 := by
      fin_cases v <;> decide
    simpa [hcard] using Finset.card_le_card hsub
  · intro hc
    by_contra hlt
    have hsub : (Finset.univ.filter fun u : Fin 5 ↦ h u ≤ k) ⊆ Finset.Iio v := by
      intro u hu
      rw [Finset.mem_filter] at hu
      rw [Finset.mem_Iio]
      by_contra hle
      exact hlt ((hh (not_lt.mp hle)).trans hu.2)
    have hcard : (Finset.Iio v).card = v.1 := by
      fin_cases v <;> decide
    have := (Finset.card_le_card hsub).trans_eq hcard
    omega

private lemma mono_fin5_eq_of_counts {f g : Fin 5 → Fin 4} (hf : Monotone f) (hg : Monotone g)
    (hcnt : ∀ k : Fin 4, (Finset.univ.filter fun v : Fin 5 ↦ f v = k).card =
      (Finset.univ.filter fun v : Fin 5 ↦ g v = k).card) : f = g := by
  have hle : ∀ (k : Fin 4) (v : Fin 5), f v ≤ k ↔ g v ≤ k := fun k v ↦ by
    rw [mono_fin5_le_iff_card hf, mono_fin5_le_iff_card hg,
      card_filter_le_eq_sum_eq f, card_filter_le_eq_sum_eq g]
    simp_rw [hcnt]
  ext1 v
  exact le_antisymm ((hle (g v) v).mpr le_rfl) ((hle (f v) v).mp le_rfl)

/-- No `(4, 4, 9)`-packing of size `70` has maximum block multiplicity `2`. -/
lemma case2_false {C : Multiset (Finset (Fin 9))} (hC : IsPacking 4 4 9 C)
    (hcard : C.card = 70) (hx2 : ∀ j : Fin 126, xOf C j ≤ 2)
    (heq2 : ∃ j₀ : Fin 126, xOf C j₀ = 2) : False := by
  rcases heq2 with ⟨j₀, hj₀⟩
  have hs50 : (s5Set 0).card = 5 := s5Set_card 0
  rcases exists_perm_disjoint (P := ∅) (Finset.disjoint_empty_left _)
    (Finset.disjoint_empty_left _) ((s5Set_card j₀).trans hs50.symm) with ⟨g, -, hg⟩
  let C1 := mapPacking g C
  have hC1 : IsPacking 4 4 9 C1 := isPacking_mapPacking g hC
  have hcard1 : C1.card = 70 := (card_mapPacking g C).trans hcard
  have hx0_1 : xOf C1 0 = 2 := by
    have := count_mapPacking_eq g C (s5Set j₀)
    rw [hg] at this; simpa [xOf, C1, this] using hj₀
  have hx2_1 : ∀ j : Fin 126, xOf C1 j ≤ 2 := fun j ↦ by
    have hsj : ((s5Set j).map g.symm.toEmbedding).card = 5 := by simp [s5Set_card j]
    rcases forall_card_five_exists_s5Set ((s5Set j).map g.symm.toEmbedding) hsj with ⟨k, hk⟩
    have := count_mapPacking_eq g C (s5Set k)
    have hmk : (s5Set k).map g.toEmbedding = s5Set j := by
      rw [hk]; ext y; simp
    rw [hmk] at this
    simpa [xOf, C1, this] using hx2 k
  have hc4_le5 : c4X (xOf C1) ≤ 5 := by
    rw [c4X_eq_sum_c4Set]
    calc ∑ v : Fin 5, ∑ w : Fin 4, C1.count (c4Set v w)
        ≤ ∑ _v : Fin 5, 1 :=
          Finset.sum_le_sum fun v _ ↦ count_c4_le_one_of_x0_eq2 hC1 hx0_1 v
      _ = 5 := by simp
  by_cases hc4_le4 : c4X (xOf C1) ≤ 4
  · have hlb_all : (List.finRange 126).all
        (fun j ↦ b8Get stInitCASE2A.lb j.1 == if j.1 == 0 then 2 else 0) = true := by decide
    have hub_all : (List.finRange 126).all
        (fun j ↦ b8Get stInitCASE2A.ub j.1 == 2) = true := by decide
    refine stateValid_case12_aux hC1 hcard1 stInitCASE2A ?_ ?_ rfl rfl
      rfl rfl rfl (fun _ ↦ hc4_le4) rfl rfl cert_CASE2A
    · intro j
      have hlbj := beq_iff_eq.mp (List.all_eq_true.mp hlb_all j (List.mem_finRange j))
      rw [hlbj]
      by_cases hj0 : j.1 = 0
      · have hjz : j = 0 := Fin.ext hj0; subst hjz; simpa using hx0_1.ge
      · simp [hj0]
    · intro j
      have hubj := beq_iff_eq.mp (List.all_eq_true.mp hub_all j (List.mem_finRange j))
      rw [hubj]; exact hx2_1 j
  · have hc4_eq5 : c4X (xOf C1) = 5 := by omega
    rw [c4X_eq_sum_c4Set] at hc4_eq5
    have hrow1 : ∀ v : Fin 5, ∑ w : Fin 4, C1.count (c4Set v w) = 1 := by
      intro v
      have hle := count_c4_le_one_of_x0_eq2 hC1 hx0_1 v
      by_contra hne
      have hlt : ∑ w : Fin 4, C1.count (c4Set v w) = 0 := by omega
      have hlt_sum : ∑ u : Fin 5, ∑ w : Fin 4, C1.count (c4Set u w) ≤ 4 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hlt, zero_add]
        calc ∑ u ∈ Finset.univ.erase v, ∑ w : Fin 4, C1.count (c4Set u w)
            ≤ ∑ _u ∈ Finset.univ.erase v, 1 :=
              Finset.sum_le_sum fun u _ ↦ count_c4_le_one_of_x0_eq2 hC1 hx0_1 u
          _ = 4 := by simp
      omega
    have hex1 : ∀ v : Fin 5, ∃ f0 : Fin 4,
        ∀ w : Fin 4, C1.count (c4Set v w) = if w = f0 then 1 else 0 := fun v ↦ by
      have hv1 := hrow1 v
      have hex : ∃ w₀ : Fin 4, 1 ≤ C1.count (c4Set v w₀) := by
        by_contra hall; push Not at hall
        have hz : ∑ w : Fin 4, C1.count (c4Set v w) = 0 :=
          Finset.sum_eq_zero fun w _ ↦ Nat.lt_one_iff.mp (hall w)
        omega
      rcases hex with ⟨w₀, hw₀⟩
      refine ⟨w₀, fun w ↦ ?_⟩
      by_cases hw : w = w₀
      · subst hw
        have hle1 : C1.count (c4Set v w) ≤ 1 := by
          have := Finset.single_le_sum (f := fun x : Fin 4 ↦ C1.count (c4Set v x))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)
          omega
        simp [Nat.le_antisymm hle1 hw₀]
      · have h0 : C1.count (c4Set v w) = 0 := by
          have hpair : C1.count (c4Set v w₀) + C1.count (c4Set v w) ≤
              ∑ x : Fin 4, C1.count (c4Set v x) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w₀)]
            exact Nat.add_le_add_left
              (Finset.single_le_sum (f := fun x : Fin 4 ↦ C1.count (c4Set v x))
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩))
              (C1.count (c4Set v w₀))
          omega
        simp [hw, h0]
    let f1 : Fin 5 → Fin 4 := fun v ↦ Classical.choose (hex1 v)
    have hf1 : ∀ v w, C1.count (c4Set v w) = if w = f1 v then 1 else 0 :=
      fun v w ↦ Classical.choose_spec (hex1 v) w
    let cnt : Fin 4 → ℕ := fun w ↦ (Finset.univ.filter fun v : Fin 5 ↦ f1 v = w).card
    let σt : Equiv.Perm (Fin 4) := Tuple.sortDesc cnt
    let g2 : Equiv.Perm (Fin 9) := liftTail4Perm σt.symm
    let C2 := mapPacking g2 C1
    have hC2 : IsPacking 4 4 9 C2 := isPacking_mapPacking g2 hC1
    have hcard2 : C2.card = 70 := (card_mapPacking g2 C1).trans hcard1
    have hx0_2 : xOf C2 0 = 2 := by
      have := count_mapPacking_eq g2 C1 (s5Set 0)
      rw [s5Set0_map_liftTail4Perm] at this; simpa [xOf, C2, this] using hx0_1
    have hx2_2 : ∀ j : Fin 126, xOf C2 j ≤ 2 := fun j ↦ by
      have hsj : ((s5Set j).map g2.symm.toEmbedding).card = 5 := by simp [s5Set_card j]
      rcases forall_card_five_exists_s5Set ((s5Set j).map g2.symm.toEmbedding) hsj with ⟨k, hk⟩
      have := count_mapPacking_eq g2 C1 (s5Set k)
      have hmk : (s5Set k).map g2.toEmbedding = s5Set j := by rw [hk]; ext y; simp
      rw [hmk] at this; simpa [xOf, C2, this] using hx2_1 k
    let f2 : Fin 5 → Fin 4 := fun v ↦ σt.symm (f1 v)
    have hf2 : ∀ v w, C2.count (c4Set v w) = if w = f2 v then 1 else 0 := fun v w ↦ by
      have := count_mapPacking_eq g2 C1 (c4Set v (σt w))
      rw [c4Set_map_liftTail4Perm, Equiv.symm_apply_apply] at this
      dsimp only [C2]; rw [this, hf1]
      congr 1
      exact propext ⟨fun h ↦ by simp [f2, ← h], fun h ↦ by simpa [f2] using congrArg σt h⟩
    let σh : Equiv.Perm (Fin 5) := Tuple.sort f2
    let g3 : Equiv.Perm (Fin 9) := liftHead5Perm σh.symm
    let C3 := mapPacking g3 C2
    have hC3 : IsPacking 4 4 9 C3 := isPacking_mapPacking g3 hC2
    have hcard3 : C3.card = 70 := (card_mapPacking g3 C2).trans hcard2
    have hx0_3 : xOf C3 0 = 2 := by
      have := count_mapPacking_eq g3 C2 (s5Set 0)
      rw [s5Set0_map_liftHead5Perm] at this; simpa [xOf, C3, this] using hx0_2
    have hx2_3 : ∀ j : Fin 126, xOf C3 j ≤ 2 := fun j ↦ by
      have hsj : ((s5Set j).map g3.symm.toEmbedding).card = 5 := by simp [s5Set_card j]
      rcases forall_card_five_exists_s5Set ((s5Set j).map g3.symm.toEmbedding) hsj with ⟨k, hk⟩
      have := count_mapPacking_eq g3 C2 (s5Set k)
      have hmk : (s5Set k).map g3.toEmbedding = s5Set j := by rw [hk]; ext y; simp
      rw [hmk] at this; simpa [xOf, C3, this] using hx2_2 k
    let f3 : Fin 5 → Fin 4 := fun v ↦ f2 (σh v)
    have hf3 : ∀ v w, C3.count (c4Set v w) = if w = f3 v then 1 else 0 := fun v w ↦ by
      have := count_mapPacking_eq g3 C2 (c4Set (σh v) w)
      rw [c4Set_map_liftHead5Perm, Equiv.symm_apply_apply] at this
      dsimp only [C3]; rw [this, hf2]
    have hf3_mono : Monotone f3 := Tuple.monotone_sort f2
    let a : Fin 4 → ℕ := fun w ↦ (Finset.univ.filter fun v : Fin 5 ↦ f3 v = w).card
    have ha_anti : Antitone a := fun w₁ w₂ hw ↦ by
      change (Finset.univ.filter fun v : Fin 5 ↦ f3 v = w₂).card ≤
        (Finset.univ.filter fun v : Fin 5 ↦ f3 v = w₁).card
      have ha_eq : ∀ w : Fin 4,
          (Finset.univ.filter fun v : Fin 5 ↦ f3 v = w).card = cnt (σt w) := fun w ↦ by
        simp only [cnt]
        refine Finset.card_bij (fun v _ ↦ σh v) ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          change σt.symm (f1 (σh v)) = w at hv
          rw [← hv]; simp
        · intro v₁ _ v₂ _ h; exact σh.injective h
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          refine ⟨σh.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σh.apply_symm_apply u⟩
          change σt.symm (f1 (σh (σh.symm u))) = w
          rw [Equiv.apply_symm_apply, hu, Equiv.symm_apply_apply]
      rw [ha_eq w₁, ha_eq w₂]
      exact Tuple.antitone_sortDesc cnt hw
    have ha_sum : a 0 + a 1 + a 2 + a 3 = 5 := by
      have hpart : ∑ w : Fin 4, a w = 5 := by
        simp only [a, Finset.card_filter]
        rw [Finset.sum_comm]
        calc ∑ v : Fin 5, ∑ w : Fin 4, (if f3 v = w then 1 else 0)
            = ∑ v : Fin 5, 1 := Finset.sum_congr rfl fun v _ ↦ by simp
          _ = 5 := by simp
      simpa [Fin.sum_univ_four] using hpart
    have ha0 : a 1 ≤ a 0 := ha_anti (by decide)
    have ha1 : a 2 ≤ a 1 := ha_anti (by decide)
    have ha2 : a 3 ≤ a 2 := ha_anti (by decide)
    have hsplit : (a 0 = 5 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0) ∨
        (a 0 = 4 ∧ a 1 = 1 ∧ a 2 = 0 ∧ a 3 = 0) ∨
        (a 0 = 3 ∧ a 1 = 2 ∧ a 2 = 0 ∧ a 3 = 0) ∨
        (a 0 = 3 ∧ a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 0) ∨
        (a 0 = 2 ∧ a 1 = 2 ∧ a 2 = 1 ∧ a 3 = 0) ∨
        (a 0 = 2 ∧ a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 1) := by omega
    have hfm : ∀ (m : Fin 5 → Fin 4), Monotone m →
        (∀ k : Fin 4, a k = (Finset.univ.filter fun v : Fin 5 ↦ m v = k).card) →
        f3 = m :=
      fun m hm hcnt ↦ mono_fin5_eq_of_counts hf3_mono hm hcnt
    rcases hsplit with ⟨r0, r1, r2, r3⟩ | ⟨r0, r1, r2, r3⟩ | ⟨r0, r1, r2, r3⟩ |
        ⟨r0, r1, r2, r3⟩ | ⟨r0, r1, r2, r3⟩ | ⟨r0, r1, r2, r3⟩
    · have hf_eq : f3 = ![0, 0, 0, 0, 0] := hfm ![0, 0, 0, 0, 0] (by decide)
        (fun k ↦ by
          fin_cases k
          · exact r0.trans (by decide)
          · exact r1.trans (by decide)
          · exact r2.trans (by decide)
          · exact r3.trans (by decide))
      exact case2_W_refute hC3 hcard3 hx0_3 hx2_3 stInitW5000 ![0, 0, 0, 0, 0]
        (fun v w ↦ by simpa [hf_eq] using hf3 v w) (by decide) cert_W5000
    · have hf_eq : f3 = ![0, 0, 0, 0, 1] := hfm ![0, 0, 0, 0, 1] (by decide)
        (fun k ↦ by
          fin_cases k
          · exact r0.trans (by decide)
          · exact r1.trans (by decide)
          · exact r2.trans (by decide)
          · exact r3.trans (by decide))
      exact case2_W_refute hC3 hcard3 hx0_3 hx2_3 stInitW4100 ![0, 0, 0, 0, 1]
        (fun v w ↦ by simpa [hf_eq] using hf3 v w) (by decide) cert_W4100
    · have hf_eq : f3 = ![0, 0, 0, 1, 1] := hfm ![0, 0, 0, 1, 1] (by decide)
        (fun k ↦ by
          fin_cases k
          · exact r0.trans (by decide)
          · exact r1.trans (by decide)
          · exact r2.trans (by decide)
          · exact r3.trans (by decide))
      exact case2_W_refute hC3 hcard3 hx0_3 hx2_3 stInitW3200 ![0, 0, 0, 1, 1]
        (fun v w ↦ by simpa [hf_eq] using hf3 v w) (by decide) cert_W3200
    · have hf_eq : f3 = ![0, 0, 0, 1, 2] := hfm ![0, 0, 0, 1, 2] (by decide)
        (fun k ↦ by
          fin_cases k
          · exact r0.trans (by decide)
          · exact r1.trans (by decide)
          · exact r2.trans (by decide)
          · exact r3.trans (by decide))
      exact case2_W_refute hC3 hcard3 hx0_3 hx2_3 stInitW3110 ![0, 0, 0, 1, 2]
        (fun v w ↦ by simpa [hf_eq] using hf3 v w) (by decide) cert_W3110
    · have hf_eq : f3 = ![0, 0, 1, 1, 2] := hfm ![0, 0, 1, 1, 2] (by decide)
        (fun k ↦ by
          fin_cases k
          · exact r0.trans (by decide)
          · exact r1.trans (by decide)
          · exact r2.trans (by decide)
          · exact r3.trans (by decide))
      exact case2_W_refute hC3 hcard3 hx0_3 hx2_3 stInitW2210 ![0, 0, 1, 1, 2]
        (fun v w ↦ by simpa [hf_eq] using hf3 v w) (by decide) cert_W2210
    · have hf_eq : f3 = ![0, 0, 1, 2, 3] := hfm ![0, 0, 1, 2, 3] (by decide)
        (fun k ↦ by
          fin_cases k
          · exact r0.trans (by decide)
          · exact r1.trans (by decide)
          · exact r2.trans (by decide)
          · exact r3.trans (by decide))
      exact case2_W_refute hC3 hcard3 hx0_3 hx2_3 stInitW2111 ![0, 0, 1, 2, 3]
        (fun v w ↦ by simpa [hf_eq] using hf3 v w) (by decide) cert_W2111

end Papers.arxiv_2203_02283
