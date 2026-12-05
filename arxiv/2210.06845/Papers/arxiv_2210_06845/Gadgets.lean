/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ganian, Thekla Hamm, Viktoriia
   Korchemna, Karolina Okrasa, Kirill Simonov, "The Fine-Grained Complexity of Graph
   Homomorphism Parameterized by Clique-Width", arXiv:2210.06845,
   https://arxiv.org/abs/2210.06845, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.66. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06845.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# $(S, w, w')$-Gadgets, Implication Gadgets, and $t$-OR-Gadgets (`arXiv:2210.06845`, Section 5.1)

This module formalizes the gadget constructions of Section 5.1 (`lem:non-projective-s-gadget`,
proper pair sets, implication gadgets, and `lem:non-projective_or_gadget`) of Ganian, Hamm,
Korchemna, Okrasa, and Simonov (`arXiv:2210.06845`):

* **`SGadget`** & **`lem_non_projective_s_gadget`** (`\label{lem:non-projective-s-gadget}`): for any
  connected non-trivial core $H$ with factorization $H \simeq H_i \times W$ that is
  $H_i$-projective,
  any $S \subseteq V(H_i)^2$, and any $w, w' \in V(W)$, constructs an $(S, w, w')$-gadget on
  $F = H_i^\ell \times W$ (and a $2$-vertex obstruction when $S = \emptyset$).
* **`IsProperPairSet`** & **`implicationSet`** ($S_{a,b}$): characterizes proper subsets of
  $V(H_i)^2$ (`main-homocliquewidth.tex:645-649`) and proves that properness keeps the boundary
  vertices $p, q$ outside $\mathrm{dom}(h')$ and distinct.
* **`TOrGadget`** & **`lem_non_projective_or_gadget`** (`\label{lem:non-projective_or_gadget}`):
  constructs a $t$-or-gadget $(F, h', R)$ with domain $((a, b, c), w)$ for every triple of pairwise
  distinct vertices $a, b, c \in V(H_i)$, every $w \in V(W)$, and every $t \in \mathbb{N}$
  ($t = 0, 1, 2$, and $t > 2$).
-/

public section

open Function PaperLib PaperLib.SimpleGraph Set

namespace Papers.arxiv_2210_06845

universe u

/-! ### 1. Proper Pair Sets and Implication Sets (`main-homocliquewidth.tex:645-649`) -/

/-- A subset $S \subseteq X \times X$ is **proper** (`main-homocliquewidth.tex:645`) if for every
coordinate there exist two elements in $S$ that differ on that coordinate. -/
@[expose]
def IsProperPairSet {X : Type*} (S : Set (X × X)) : Prop :=
  (∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁.1 ≠ p₂.1) ∧ (∃ q₁ ∈ S, ∃ q₂ ∈ S, q₁.2 ≠ q₂.2)

/-- Equivalent characterization (`main-homocliquewidth.tex:645`): when `X` is nonempty, `S` is
proper if and only if `S` is neither contained in `{s} ×ˢ U` nor in `U ×ˢ {s}` (in particular, not
of the form `{s} ×ˢ U` or `U ×ˢ {s}`). -/
theorem isProperPairSet_iff_not_row_or_col {X : Type*} [Nonempty X] {S : Set (X × X)} :
    IsProperPairSet S ↔
      ¬ ∃ (s : X) (U : Set X), S = {s} ×ˢ U ∨ S = U ×ˢ {s} := by
  constructor
  · rintro ⟨⟨p₁, hp₁, p₂, hp₂, hne1⟩, ⟨q₁, hq₁, q₂, hq₂, hne2⟩⟩ ⟨s, U, hform⟩
    rcases hform with rfl | rfl
    · exact hne1 ((mem_singleton_iff.mp hp₁.1).trans (mem_singleton_iff.mp hp₂.1).symm)
    · exact hne2 ((mem_singleton_iff.mp hq₁.2).trans (mem_singleton_iff.mp hq₂.2).symm)
  · intro hnot
    refine ⟨?_, ?_⟩
    · by_contra h1
      push Not at h1
      by_cases hne : S.Nonempty
      · obtain ⟨⟨s, y₀⟩, hs⟩ := hne
        refine hnot ⟨s, Prod.snd '' S, Or.inl ?_⟩
        ext ⟨x, y⟩
        simp only [mem_prod, mem_singleton_iff, mem_image, Prod.exists]
        exact ⟨fun hxy ↦ ⟨h1 (x, y) hxy (s, y₀) hs, x, y, hxy, rfl⟩,
          fun ⟨hsx, x', y', hx'y', hy⟩ ↦ by
            rw [hsx, ← hy]
            have hx' : x' = s := h1 (x', y') hx'y' (s, y₀) hs
            rwa [← hx']⟩
      · rw [not_nonempty_iff_eq_empty] at hne
        exact hnot ⟨Classical.arbitrary X, ∅, Or.inl (by simp [hne])⟩
    · by_contra h2
      push Not at h2
      by_cases hne : S.Nonempty
      · obtain ⟨⟨x₀, s⟩, hs⟩ := hne
        refine hnot ⟨s, Prod.fst '' S, Or.inr ?_⟩
        ext ⟨x, y⟩
        simp only [mem_prod, mem_singleton_iff, mem_image, Prod.exists]
        exact ⟨fun hxy ↦ ⟨⟨x, y, hxy, rfl⟩, h2 (x, y) hxy (x₀, s) hs⟩,
          fun ⟨⟨x', y', hx'y', hx⟩, hsy⟩ ↦ by
            rw [hsy, ← hx]
            have hy' : y' = s := h2 (x', y') hx'y' (x₀, s) hs
            rwa [← hy']⟩
      · rw [not_nonempty_iff_eq_empty] at hne
        exact hnot ⟨Classical.arbitrary X, ∅, Or.inl (by simp [hne])⟩

/-- The **implication pair set** $S_{a,b} = \{(a', b') \mid a' \neq a\} \cup \{(a, b)\}$
(`main-homocliquewidth.tex:647`). -/
@[expose]
def implicationSet {X : Type*} (a b : X) : Set (X × X) :=
  {p : X × X | p.1 ≠ a} ∪ {(a, b)}

/-- Membership in `implicationSet a b` encodes the logical implication `x = a → y = b`
(`main-homocliquewidth.tex:649`). -/
theorem mem_implicationSet_iff {X : Type*} {a b x y : X} :
    (x, y) ∈ implicationSet a b ↔ (x = a → y = b) := by
  simp only [implicationSet, mem_union, mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
  by_cases hxa : x = a <;> simp [hxa]

/-- Whenever `|X| ≥ 2`, `implicationSet a b` is proper. -/
theorem isProperPairSet_implicationSet {X : Type*} [Nontrivial X] (a b : X) :
    IsProperPairSet (implicationSet a b) := by
  obtain ⟨a', ha'⟩ := exists_ne a
  obtain ⟨b', hb'⟩ := exists_ne b
  exact ⟨⟨(a', b), Or.inl ha', (a, b), Or.inr rfl, ha'⟩,
    ⟨(a', b'), Or.inl ha', (a, b), Or.inr rfl, hb'⟩⟩

/-! ### 2. $(S, w, w')$-Gadgets (`lem:non-projective-s-gadget`) -/

/-- Projection $\pi_i \colon V(H) \to V(H_i)$ along `splitFactorIso F i`. -/
@[expose]
def factorCoord {V : Type u} {H : _root_.SimpleGraph V}
    (F : SymmFactorization (ofSimpleGraph H)) (i : Fin F.m) (v : V) : F.Carrier i :=
  (splitFactorIso F i v).1

/-- Embedding $(s, w) \mapsto v \in V(H)$ inverse to `splitFactorIso F i`. -/
@[expose]
def unsplitFactor {V : Type u} {H : _root_.SimpleGraph V}
    (F : SymmFactorization (ofSimpleGraph H)) (i : Fin F.m) (s : F.Carrier i)
    (w : ∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) : V :=
  (splitFactorIso F i).symm (s, w)

@[simp]
theorem factorCoord_unsplitFactor {V : Type u} {H : _root_.SimpleGraph V}
    (F : SymmFactorization (ofSimpleGraph H)) (i : Fin F.m) (s : F.Carrier i)
    (w : ∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) :
    factorCoord F i (unsplitFactor F i s w) = s := by
  simp [factorCoord, unsplitFactor]

/-- An **$(S, w, w')$-gadget** (`main-homocliquewidth.tex:617-622`) for a target graph `H` with
factorization `F : SymmFactorization (ofSimpleGraph H)` at factor `i`. -/
structure SGadget {V : Type u} {H : _root_.SimpleGraph V}
    (F : SymmFactorization (ofSimpleGraph H)) (i : Fin F.m)
    (S : Set (F.Carrier i × F.Carrier i))
    (w w' : ∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) where
  /-- Finite vertex set of the gadget graph `F`. -/
  Vertex : Type u
  /-- Finiteness of `Vertex`. -/
  finVertex : Finite Vertex
  /-- Loopless simple graph `F`. -/
  graph : _root_.SimpleGraph Vertex
  /-- Partial precoloring $h' \colon V' \to V(H)$ represented via `Option V`. -/
  precolor : Vertex → Option V
  /-- First terminal vertex $p \in V(F)$. -/
  p : Vertex
  /-- Second terminal vertex $q \in V(F)$. -/
  q : Vertex
  /-- Property `(S1)` (`\label{lab:notins}`): every extension $h \colon F \to H$ of $h'$ satisfies
  $(h_i(p), h_i(q)) \in S$. -/
  cond_s1 :
    ∀ h : graph →g H, (∀ u x, precolor u = some x → h u = x) →
      (factorCoord F i (h p), factorCoord F i (h q)) ∈ S
  /-- Property `(S2)` (`\label{lab:ins}`): for every $(s_1, s_2) \in S$, some extension
  $h \colon F \to H$ of $h'$ maps $p \mapsto (s_1, w)$ and $q \mapsto (s_2, w')$. -/
  cond_s2 :
    ∀ s₁ s₂, (s₁, s₂) ∈ S →
      ∃ h : graph →g H, (∀ u x, precolor u = some x → h u = x) ∧
        h p = unsplitFactor F i s₁ w ∧ h q = unsplitFactor F i s₂ w'

attribute [instance] SGadget.finVertex

/-- Every $H_i$-projective factor $H_i$ is loopless and has at least $3$ vertices. -/
theorem factor_loopless_and_three_card {V : Type u} [Finite V] {H : _root_.SimpleGraph V}
    (hconn : H.Connected) (F : SymmFactorization (ofSimpleGraph H)) (i : Fin F.m)
    (hproj : IsFactorProjective F i) :
    IsSymmLoopless (F.factor i) ∧ Finite (F.Carrier i) ∧
      Finite (∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) ∧ 3 ≤ Nat.card (F.Carrier i) := by
  classical
  have : Nonempty V := hconn.nonempty
  have hfinProd : Finite (F.Carrier i × ∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) :=
    Finite.of_equiv V (splitFactorIso F i).toEquiv
  have hne_i : Nonempty (F.Carrier i) := ⟨(splitFactorIso F i (Classical.arbitrary V)).1⟩
  have hne_W : Nonempty (∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) :=
    ⟨(splitFactorIso F i (Classical.arbitrary V)).2⟩
  have hfin_i : Finite (F.Carrier i) :=
    Finite.of_surjective Prod.fst
      fun x ↦ ⟨(x, Classical.arbitrary (∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1)), rfl⟩
  have hfin_W : Finite (∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) :=
    Finite.of_surjective Prod.snd fun y ↦ ⟨(Classical.arbitrary (F.Carrier i), y), rfl⟩
  have hloop : IsSymmLoopless (F.factor i) :=
    fun v hv ↦ hproj.1 (isTrivialSymmGraph_iff.mpr (Or.inr ⟨v, hv⟩))
  have hnb : ¬ IsSymmBipartite (F.factor i) :=
    fun hb ↦ hproj.1 (isTrivialSymmGraph_iff.mpr (Or.inl hb))
  have hcard3 : 3 ≤ Nat.card (F.Carrier i) := by
    cases nonempty_fintype (F.Carrier i)
    rw [Nat.card_eq_fintype_card]
    by_contra hlt3
    have hle2 : Fintype.card (F.Carrier i) ≤ 2 := by omega
    let eqFin := Fintype.equivFin (F.Carrier i)
    rw [← ofSimpleGraph_toSimpleGraphOfLoopless hloop, isSymmBipartite_ofSimpleGraph_iff] at hnb
    refine hnb ⟨_root_.SimpleGraph.Coloring.mk (fun x ↦ eqFin x |>.castLE hle2) fun {u v} huv ↦ ?_⟩
    have hadj : (F.factor i).Adj u v := (toSimpleGraphOfLoopless_adj hloop u v).mp huv
    have hne_uv : u ≠ v := fun heq ↦ hloop u (heq ▸ hadj)
    exact fun hcol ↦ hne_uv (eqFin.injective (Fin.castLE_injective hle2 hcol))
  exact ⟨hloop, hfin_i, hfin_W, hcard3⟩

/-- Concrete $(S, w, w')$-gadget constructed on $H_i^\ell \times W$ as in the proof of
`lem:non-projective-s-gadget` (`main-homocliquewidth.tex:630-644`) for nonempty `S` enumerated by
`enumS : Fin ℓ → F.Carrier i × F.Carrier i` (`2 ≤ ℓ`, `Set.range enumS = S`). -/
noncomputable def mkEnumSGadget {V : Type u} [Finite V] {H : _root_.SimpleGraph V}
    (hconn : H.Connected) (F : SymmFactorization (ofSimpleGraph H)) (i : Fin F.m)
    (hproj : IsFactorProjective F i) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {S : Set (F.Carrier i × F.Carrier i)} (enumS : Fin ℓ → F.Carrier i × F.Carrier i)
    (hrange : Set.range enumS = S)
    (w w' : ∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) :
    SGadget F i S w w' := by
  classical
  obtain ⟨hloop_i, hfin_i, hfin_W, _⟩ := factor_loopless_and_three_card hconn F i hproj
  have hℓ_pos : 0 < ℓ := by omega
  let symmF := (symmTensorPow (F.factor i) ℓ).tensorProd (restFactor F i)
  have hloopF : IsSymmLoopless symmF := fun ⟨xs, _⟩ hadj ↦
    hloop_i (xs ⟨0, hℓ_pos⟩)
      ((symmTensorPow_adj _ _ _ _).mp ((SymmGraph.tensorProd_adj _ _ _ _).mp hadj).1 ⟨0, hℓ_pos⟩)
  let graphF := toSimpleGraphOfLoopless hloopF
  let preF : (Fin ℓ → F.Carrier i) × (∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) → Option V :=
    fun ⟨xs, y⟩ ↦
      if ∀ r : Fin ℓ, xs r = xs ⟨0, hℓ_pos⟩ then
        some (unsplitFactor F i (xs ⟨0, hℓ_pos⟩) y)
      else none
  let pF : (Fin ℓ → F.Carrier i) × _ := (fun r ↦ (enumS r).1, w)
  let qF : (Fin ℓ → F.Carrier i) × _ := (fun r ↦ (enumS r).2, w')
  refine
    { Vertex := (Fin ℓ → F.Carrier i) × (∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1)
      finVertex := inferInstance
      graph := graphF
      precolor := preF
      p := pF
      q := qF
      cond_s1 := fun h hext ↦ ?_
      cond_s2 := fun s₁ s₂ hs ↦ ?_ }
  · -- Lift `π_i ∘ splitFactorIso ∘ h` to an `H_i`-idempotent `SymmHom symmF (F.factor i)`
    let h₁ : SymmHom symmF (F.factor i) :=
      { toFun := fun u ↦ factorCoord F i (h u)
        map_adj' := fun u₁ u₂ hu ↦ by
          have hadj_g : graphF.Adj u₁ u₂ := (toSimpleGraphOfLoopless_adj hloopF u₁ u₂).mpr hu
          have hadj_H : (ofSimpleGraph H).Adj (h u₁) (h u₂) :=
            (ofSimpleGraph_adj H _ _).mpr (h.map_adj hadj_g)
          exact ((SymmGraph.tensorProd_adj _ _ _ _).mp
            ((splitFactorIso F i).map_rel_iff.mpr hadj_H)).1 }
    have hidem : IsFactorIdempotent h₁ := fun x y ↦ by
      have hpre : preF (fun _ ↦ x, y) = some (unsplitFactor F i x y) := by simp [preF]
      change factorCoord F i (h (fun _ ↦ x, y)) = x
      rw [hext _ _ hpre, factorCoord_unsplitFactor]
    obtain ⟨r₀, hr₀⟩ := hproj.2 hℓ h₁ hidem
    have hp_eq : factorCoord F i (h pF) = (enumS r₀).1 := hr₀ (fun r ↦ (enumS r).1) w
    have hq_eq : factorCoord F i (h qF) = (enumS r₀).2 := hr₀ (fun r ↦ (enumS r).2) w'
    rw [hp_eq, hq_eq, ← hrange]
    exact mem_range_self r₀
  · rw [← hrange] at hs
    obtain ⟨r₀, hr₀⟩ := hs
    let projHom : graphF →g H :=
      { toFun := fun ⟨xs, y⟩ ↦ unsplitFactor F i (xs r₀) y
        map_rel' := fun {u₁ u₂} hu ↦ by
          have hadj_symm : symmF.Adj u₁ u₂ := (toSimpleGraphOfLoopless_adj hloopF u₁ u₂).mp hu
          obtain ⟨hpow, hrest⟩ := (SymmGraph.tensorProd_adj _ _ _ _).mp hadj_symm
          have hcoord : (F.factor i).Adj (u₁.1 r₀) (u₂.1 r₀) :=
            (symmTensorPow_adj _ _ _ _).mp hpow r₀
          have hprod : ((F.factor i).tensorProd (restFactor F i)).Adj
              (u₁.1 r₀, u₁.2) (u₂.1 r₀, u₂.2) :=
            (SymmGraph.tensorProd_adj _ _ _ _).mpr ⟨hcoord, hrest⟩
          exact (ofSimpleGraph_adj H _ _).mp ((splitFactorIso F i).symm.map_rel_iff.mpr hprod) }
    refine ⟨projHom, ?_, ?_, ?_⟩
    · intro ⟨xs, y⟩ v₀ hv₀
      dsimp [preF] at hv₀
      split_ifs at hv₀ with hconst
      · injection hv₀ with hv₀'
        rw [← hv₀']
        change unsplitFactor F i (xs r₀) y = unsplitFactor F i (xs ⟨0, hℓ_pos⟩) y
        rw [hconst r₀]
    · change unsplitFactor F i (enumS r₀).1 w = unsplitFactor F i s₁ w
      rw [hr₀]
    · change unsplitFactor F i (enumS r₀).2 w' = unsplitFactor F i s₂ w'
      rw [hr₀]

/-- Canonical finite-set wrapper building an `SGadget` for any nonempty `S` by enumerating `S` (or
duplicating the single pair if `|S| = 1` so `ℓ = max 2 |S|`), together with sharp structural
properties when `S` is proper (`main-homocliquewidth.tex:646, 823`). -/
noncomputable def mkNonemptySGadget {V : Type u} [Finite V] {H : _root_.SimpleGraph V}
    (hconn : H.Connected) (F : SymmFactorization (ofSimpleGraph H)) (i : Fin F.m)
    (hproj : IsFactorProjective F i) {S : Set (F.Carrier i × F.Carrier i)} (hS : S.Nonempty)
    (w w' : ∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) :
    {gad : SGadget F i S w w' //
      Nat.card gad.Vertex =
        Nat.card (F.Carrier i) ^ max 2 (Nat.card S) *
          Nat.card (∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) ∧
      (IsProperPairSet S → gad.precolor gad.p = none ∧ gad.precolor gad.q = none) ∧
      ((∃ x ∈ S, x.1 ≠ x.2) → gad.p ≠ gad.q) ∧
      ((∃ a : F.Carrier i, (a, a) ∈ S) → ¬ gad.graph.Adj gad.p gad.q)} := by
  classical
  obtain ⟨hloop_i, hfin_i, hfin_W, _⟩ := factor_loopless_and_three_card hconn F i hproj
  let _ : Fintype (F.Carrier i) := Fintype.ofFinite _
  let _ : Fintype (∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) := Fintype.ofFinite _
  let _ : Fintype S := Fintype.ofFinite _
  have : Nonempty S := hS.to_subtype
  have hcardS_pos : 0 < Nat.card S := Nat.card_pos
  let eqS : Fin (Nat.card S) ≃ S := (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm).symm
  let ℓ := max 2 (Nat.card S)
  have hℓ : 2 ≤ ℓ := le_max_left 2 _
  have hℓ_pos : 0 < ℓ := by omega
  let enumS : Fin ℓ → F.Carrier i × F.Carrier i := fun r ↦
    (eqS ⟨r.1 % Nat.card S, Nat.mod_lt r.1 hcardS_pos⟩).1
  have hmem_enum : ∀ r : Fin ℓ, enumS r ∈ S := fun r ↦ (eqS _).2
  have hsurj_enum : ∀ p ∈ S, ∃ r : Fin ℓ, enumS r = p := by
    intro p hp
    obtain ⟨idx, hidx⟩ := eqS.surjective ⟨p, hp⟩
    have hlt : idx.1 < ℓ := idx.isLt.trans_le (le_max_right 2 _)
    refine ⟨⟨idx.1, hlt⟩, ?_⟩
    change (eqS ⟨idx.1 % Nat.card S, Nat.mod_lt idx.1 hcardS_pos⟩).1 = p
    have hmod : idx.1 % Nat.card S = idx.1 := Nat.mod_eq_of_lt idx.isLt
    have hfin_eq : (⟨idx.1 % Nat.card S, Nat.mod_lt idx.1 hcardS_pos⟩ : Fin (Nat.card S)) = idx :=
      Fin.ext hmod
    rw [hfin_eq]
    exact congrArg Subtype.val hidx
  have hrange : Set.range enumS = S := by
    ext p
    exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ hmem_enum r, hsurj_enum p⟩
  let gad := mkEnumSGadget hconn F i hproj hℓ enumS hrange w w'
  refine ⟨gad, ?_, ?_, ?_, ?_⟩
  · simp [gad, mkEnumSGadget, ℓ]
  · rintro ⟨⟨p₁, hp₁, p₂, hp₂, hne1⟩, ⟨q₁, hq₁, q₂, hq₂, hne2⟩⟩
    obtain ⟨r₁, hr₁⟩ := hsurj_enum p₁ hp₁
    obtain ⟨r₂, hr₂⟩ := hsurj_enum p₂ hp₂
    obtain ⟨s₁, hs₁⟩ := hsurj_enum q₁ hq₁
    obtain ⟨s₂, hs₂⟩ := hsurj_enum q₂ hq₂
    have hnc1 : ¬ ∀ r : Fin ℓ, (enumS r).1 = (enumS ⟨0, hℓ_pos⟩).1 := fun hconst ↦
      hne1 (by rw [← hr₁, ← hr₂, hconst r₁, hconst r₂])
    have hnc2 : ¬ ∀ r : Fin ℓ, (enumS r).2 = (enumS ⟨0, hℓ_pos⟩).2 := fun hconst ↦
      hne2 (by rw [← hs₁, ← hs₂, hconst s₁, hconst s₂])
    exact ⟨by simp [gad, mkEnumSGadget, hnc1], by simp [gad, mkEnumSGadget, hnc2]⟩
  · rintro ⟨x, hxS, hne_x⟩ heq
    obtain ⟨rx, hrx⟩ := hsurj_enum x hxS
    have hfst := congrFun (Prod.ext_iff.mp heq).1 rx
    dsimp [gad, mkEnumSGadget] at hfst
    rw [hrx] at hfst
    exact hne_x hfst
  · rintro ⟨a, haS⟩ hadj
    obtain ⟨ra, hra⟩ := hsurj_enum (a, a) haS
    dsimp [gad, mkEnumSGadget] at hadj
    have hsymm := (toSimpleGraphOfLoopless_adj _ _ _).mp hadj
    have hcoord :=
      (symmTensorPow_adj _ _ _ _).mp ((SymmGraph.tensorProd_adj _ _ _ _).mp hsymm).1 ra
    dsimp at hcoord
    rw [hra] at hcoord
    exact hloop_i a hcoord

/-- **Lemma (`lem:non-projective-s-gadget`, `main-homocliquewidth.tex:624-644`)**: if $H$ is a
finite connected non-trivial core with factorization $H \simeq H_i \times W$ that is
$H_i$-projective, then for every $S \subseteq V(H_i)^2$ and every $w, w' \in V(W)$, there exists an
$(S, w, w')$-gadget. -/
theorem lem_non_projective_s_gadget {V : Type u} [Finite V] {H : _root_.SimpleGraph V}
    (hconn : H.Connected) (_hntriv : ¬ IsTrivialGraph H) (_hcore : IsHomCore H)
    (F : SymmFactorization (ofSimpleGraph H)) (i : Fin F.m) (hproj : IsFactorProjective F i)
    (S : Set (F.Carrier i × F.Carrier i))
    (w w' : ∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) :
    Nonempty (SGadget F i S w w') := by
  classical
  by_cases hS : S.Nonempty
  · exact ⟨(mkNonemptySGadget hconn F i hproj hS w w').1⟩
  · -- Empty `S`: 2-vertex complete graph `K_2` (`ULift (Fin 2)`) with both endpoints precolored
    -- identically to `v₀`, admitting no homomorphism to loopless `H`.
    rw [not_nonempty_iff_eq_empty] at hS
    subst hS
    have : Nonempty V := hconn.nonempty
    let v₀ : V := Classical.arbitrary V
    let K₂ : _root_.SimpleGraph (ULift.{u} (Fin 2)) :=
      { Adj := fun x y ↦ x.down ≠ y.down
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ h rfl⟩ }
    refine ⟨{
      Vertex := ULift.{u} (Fin 2)
      finVertex := inferInstance
      graph := K₂
      precolor := fun _ ↦ some v₀
      p := ULift.up 0
      q := ULift.up 1
      cond_s1 := fun h hext ↦ by
        have h0 : h (ULift.up 0) = v₀ := hext _ _ rfl
        have h1 : h (ULift.up 1) = v₀ := hext _ _ rfl
        have hadj : H.Adj (h (ULift.up 0)) (h (ULift.up 1)) :=
          h.map_adj (by decide : K₂.Adj (ULift.up 0) (ULift.up 1))
        rw [h0, h1] at hadj
        exact (H.loopless.irrefl v₀ hadj).elim
      cond_s2 := fun _ _ hs ↦ hs.elim }⟩

/-! ### 3. $t$-OR-Gadgets (`lem:non-projective_or_gadget`) -/

/-- A **$t$-or-gadget with domain $((a, b, c), w)$** (`main-homocliquewidth.tex:650-655`) for a
target graph `H` with factorization `F : SymmFactorization (ofSimpleGraph H)` at coordinate `i`. -/
structure TOrGadget {V : Type u} {H : _root_.SimpleGraph V}
    (F : SymmFactorization (ofSimpleGraph H)) (i : Fin F.m)
    (a b c : F.Carrier i) (w : ∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) (t : ℕ) where
  /-- Finite vertex carrier of `F`. -/
  Vertex : Type u
  /-- Finiteness of `Vertex`. -/
  finVertex : Finite Vertex
  /-- Loopless simple graph `F`. -/
  graph : _root_.SimpleGraph Vertex
  /-- Partial precoloring $h' \colon V' \to V(H)$. -/
  precolor : Vertex → Option V
  /-- Terminal subset $R \subseteq V(F)$ of cardinality $t$. -/
  R : Set Vertex
  /-- `|R| = t`. -/
  card_R : Nat.card R = t
  /-- Property `(O1)` (`\label{lab:or-gadget-a}`): for every extension $h \colon F \to H$ of $h'$,
  every $u \in R$ satisfies $h_i(u) \in \{a, b, c\}$ and some $v \in R$ satisfies $h_i(v) = a$. -/
  cond_o1 :
    ∀ h : graph →g H, (∀ x y, precolor x = some y → h x = y) →
      (∀ u ∈ R, factorCoord F i (h u) ∈ ({a, b, c} : Set (F.Carrier i))) ∧
        (∃ v ∈ R, factorCoord F i (h v) = a)
  /-- Property `(O2)` (`\label{lab:or-gadget-nota}`): for every $v \in R$, there exists an
  extension $h \colon F \to H$ of $h'$ mapping $v \mapsto (a, w)$ and every $u \in R \setminus
  \{v\}$
  into $\{(b, w), (c, w)\}$. -/
  cond_o2 :
    ∀ v ∈ R, ∃ h : graph →g H,
      (∀ x y, precolor x = some y → h x = y) ∧
      h v = unsplitFactor F i a w ∧
      ∀ u ∈ R, u ≠ v → h u = unsplitFactor F i b w ∨ h u = unsplitFactor F i c w

attribute [instance] TOrGadget.finVertex

/-- Indexed $t$-or-gadget packaging an explicit injective enumeration `rEmb : Fin t ↪ Vertex` of
`R` and an explicit vertex-count bound $\le \max(2, (t - 1) \cdot |V(H)|^7)$ matching
`main-homocliquewidth.tex:825` for direct use in Section 5.2 (`Reduction.lean`). -/
structure IndexedTOrGadget {V : Type u} {H : _root_.SimpleGraph V}
    (F : SymmFactorization (ofSimpleGraph H)) (i : Fin F.m)
    (a b c : F.Carrier i) (w : ∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) (t : ℕ)
    extends TOrGadget F i a b c w t where
  /-- Explicit enumeration $r_0, \dots, r_{t-1}$ of `R`. -/
  rEmb : Fin t ↪ Vertex
  /-- `Set.range rEmb = R`. -/
  range_rEmb : Set.range rEmb = R
  /-- When `t ≥ 2`, `r_0, ..., r_{t-1}` are unprecolored (`precolor (rEmb k) = none`). -/
  precolor_rEmb_of_two_le : 2 ≤ t → ∀ k : Fin t, precolor (rEmb k) = none
  /-- Explicit size bound `|V(F)| ≤ max 2 ((t - 1) * |V(H)| ^ 7)`. -/
  card_le : Nat.card Vertex ≤ max 2 ((t - 1) * Nat.card V ^ 7)

private def sLeftSet {X : Type*} (a b c : X) : Set (X × X) :=
  {(a, a), (a, b), (a, c), (c, a), (c, c)}

private def sMidSet {X : Type*} (a b c : X) : Set (X × X) :=
  {(a, a), (a, b), (a, c), (b, a), (b, b), (c, a), (c, c)}

private def sRightSet {X : Type*} (a b c : X) : Set (X × X) :=
  {(a, a), (a, b), (b, a), (b, b), (c, a)}

private lemma card_set_le_seven {X : Type*} (a b c : X) :
    Nat.card (sLeftSet a b c) ≤ 7 ∧ Nat.card (sMidSet a b c) ≤ 7 ∧
      Nat.card (sRightSet a b c) ≤ 7 := by
  classical
  let fL : Fin 5 → sLeftSet a b c := fun
    | ⟨0, _⟩ => ⟨(a, a), by simp [sLeftSet]⟩
    | ⟨1, _⟩ => ⟨(a, b), by simp [sLeftSet]⟩
    | ⟨2, _⟩ => ⟨(a, c), by simp [sLeftSet]⟩
    | ⟨3, _⟩ => ⟨(c, a), by simp [sLeftSet]⟩
    | ⟨4, _⟩ => ⟨(c, c), by simp [sLeftSet]⟩
  have hsurjL : Surjective fL := by
    rintro ⟨x, hx⟩
    simp only [sLeftSet, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  let fM : Fin 7 → sMidSet a b c := fun
    | ⟨0, _⟩ => ⟨(a, a), by simp [sMidSet]⟩
    | ⟨1, _⟩ => ⟨(a, b), by simp [sMidSet]⟩
    | ⟨2, _⟩ => ⟨(a, c), by simp [sMidSet]⟩
    | ⟨3, _⟩ => ⟨(b, a), by simp [sMidSet]⟩
    | ⟨4, _⟩ => ⟨(b, b), by simp [sMidSet]⟩
    | ⟨5, _⟩ => ⟨(c, a), by simp [sMidSet]⟩
    | ⟨6, _⟩ => ⟨(c, c), by simp [sMidSet]⟩
  have hsurjM : Surjective fM := by
    rintro ⟨x, hx⟩
    simp only [sMidSet, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
  let fR : Fin 5 → sRightSet a b c := fun
    | ⟨0, _⟩ => ⟨(a, a), by simp [sRightSet]⟩
    | ⟨1, _⟩ => ⟨(a, b), by simp [sRightSet]⟩
    | ⟨2, _⟩ => ⟨(b, a), by simp [sRightSet]⟩
    | ⟨3, _⟩ => ⟨(b, b), by simp [sRightSet]⟩
    | ⟨4, _⟩ => ⟨(c, a), by simp [sRightSet]⟩
  have hsurjR : Surjective fR := by
    rintro ⟨x, hx⟩
    simp only [sRightSet, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  exact ⟨(Nat.card_le_card_of_surjective fL hsurjL).trans (by simp),
    (Nat.card_le_card_of_surjective fM hsurjM).trans (by simp),
    (Nat.card_le_card_of_surjective fR hsurjR).trans (by simp)⟩

private noncomputable def mkChainTOrGadget {V : Type u} [Finite V] {H : _root_.SimpleGraph V}
    (hconn : H.Connected) (F : SymmFactorization (ofSimpleGraph H)) (i : Fin F.m)
    (hproj : IsFactorProjective F i) {a b c : F.Carrier i}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (w : ∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) (m : ℕ) :
    IndexedTOrGadget F i a b c w (m + 3) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨hloop_i, hfin_i, hfin_W, hcard_i3⟩ := factor_loopless_and_three_card hconn F i hproj
  let _ : Fintype (F.Carrier i) := Fintype.ofFinite _
  let _ : Fintype (∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) := Fintype.ofFinite _
  have : Nonempty (∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) := ⟨w⟩
  have hcard_prod : Nat.card (F.Carrier i) *
      Nat.card (∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) = Nat.card V := by
    rw [← Nat.card_prod]
    exact (Nat.card_congr (splitFactorIso F i).toEquiv).symm
  have hcardW_pos : 0 < Nat.card (∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) := Nat.card_pos
  have hcardV_ge : Nat.card (F.Carrier i) ≤ Nat.card V := by
    rw [← hcard_prod]
    exact Nat.le_mul_of_pos_right _ hcardW_pos
  let pairSet : Fin (m + 2) → Set (F.Carrier i × F.Carrier i) := fun j ↦
    if j.1 = 0 then sLeftSet a b c
    else if j.1 = m + 1 then sRightSet a b c
    else sMidSet a b c
  have hprop_j : ∀ j : Fin (m + 2), IsProperPairSet (pairSet j) := by
    intro j; dsimp [pairSet]
    split_ifs
    · exact ⟨⟨(a, a), by simp [sLeftSet], (c, a), by simp [sLeftSet], hac⟩,
             ⟨(a, a), by simp [sLeftSet], (a, b), by simp [sLeftSet], hab⟩⟩
    · exact ⟨⟨(a, a), by simp [sRightSet], (c, a), by simp [sRightSet], hac⟩,
             ⟨(a, a), by simp [sRightSet], (a, b), by simp [sRightSet], hab⟩⟩
    · exact ⟨⟨(a, a), by simp [sMidSet], (c, a), by simp [sMidSet], hac⟩,
             ⟨(a, a), by simp [sMidSet], (a, b), by simp [sMidSet], hab⟩⟩
  have hne_j : ∀ j : Fin (m + 2), (pairSet j).Nonempty := by
    intro j; dsimp [pairSet]; split_ifs <;> exact ⟨(a, a), by simp [sLeftSet, sRightSet, sMidSet]⟩
  have hab_j : ∀ j : Fin (m + 2), (a, b) ∈ pairSet j := by
    intro j; dsimp [pairSet]; split_ifs <;> simp [sLeftSet, sRightSet, sMidSet]
  let pack := fun j : Fin (m + 2) ↦ mkNonemptySGadget hconn F i hproj (hne_j j) w w
  let gads := fun j : Fin (m + 2) ↦ (pack j).1
  have hp_ne_q : ∀ j : Fin (m + 2), (gads j).p ≠ (gads j).q :=
    fun j ↦ (pack j).2.2.2.1 ⟨(a, b), hab_j j, hab⟩
  have hpre_pq : ∀ j : Fin (m + 2),
      (gads j).precolor (gads j).p = none ∧ (gads j).precolor (gads j).q = none :=
    fun j ↦ (pack j).2.2.1 (hprop_j j)
  let IntVert := Σ j : Fin (m + 2), {v : (gads j).Vertex // v ≠ (gads j).p ∧ v ≠ (gads j).q}
  let Carrier := ULift.{u} (Fin (m + 3)) ⊕ IntVert
  let embedJ : ∀ j : Fin (m + 2), (gads j).Vertex → Carrier := fun j v ↦
    if hp : v = (gads j).p then .inl (ULift.up ⟨j.1, by omega⟩)
    else if hq : v = (gads j).q then .inl (ULift.up ⟨j.1 + 1, by omega⟩)
    else .inr ⟨j, ⟨v, hp, hq⟩⟩
  have hembed_inj : ∀ j : Fin (m + 2), Injective (embedJ j) := by
    intro j x y hxy
    dsimp only [embedJ] at hxy
    split_ifs at hxy
    all_goals first
      | (subst_vars; rfl)
      | (have hv := congrArg Fin.val (ULift.up.inj (Sum.inl.inj hxy)); dsimp at hv; omega)
      | exact Subtype.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hxy)).2)
  let gluedGraph : _root_.SimpleGraph Carrier :=
    { Adj := fun u v ↦
        ∃ (j : Fin (m + 2)) (x y : (gads j).Vertex),
          (gads j).graph.Adj x y ∧ embedJ j x = u ∧ embedJ j y = v
      symm := ⟨fun _ _ h ↦ by
        obtain ⟨j, x, y, hxy, hx, hy⟩ := h
        exact ⟨j, y, x, hxy.symm, hy, hx⟩⟩
      loopless := ⟨fun _ h ↦ by
        obtain ⟨j, x, y, hxy, hx, hy⟩ := h
        exact (gads j).graph.loopless.irrefl x (hembed_inj j (hx.trans hy.symm) ▸ hxy)⟩ }
  let gluedPre : Carrier → Option V :=
    Sum.elim (fun _ ↦ none) (fun jv ↦ (gads jv.1).precolor jv.2.1)
  let hembed_hom : ∀ j : Fin (m + 2), (gads j).graph →g gluedGraph := fun j ↦
    ⟨embedJ j, fun hxy ↦ ⟨j, _, _, hxy, rfl, rfl⟩⟩
  let rEmbT : Fin (m + 3) ↪ Carrier :=
    ⟨fun k ↦ .inl (ULift.up k), fun k₁ k₂ h ↦ ULift.up.inj (Sum.inl.inj h)⟩
  have hcard_j_le : ∀ j : Fin (m + 2), Nat.card (gads j).Vertex ≤ Nat.card V ^ 7 := by
    intro j
    obtain ⟨hL7, hM7, hR7⟩ := card_set_le_seven a b c
    have hS7 : Nat.card (pairSet j) ≤ 7 := by
      dsimp [pairSet]; split_ifs <;> assumption
    have hm7 : max 2 (Nat.card (pairSet j)) ≤ 7 := max_le (by decide) hS7
    have hcg := (pack j).2.1
    change Nat.card (gads j).Vertex ≤ Nat.card V ^ 7
    rw [hcg]
    calc Nat.card (F.Carrier i) ^ max 2 (Nat.card (pairSet j)) *
          Nat.card (∀ k : {k : Fin F.m // k ≠ i}, F.Carrier k.1)
        ≤ Nat.card (F.Carrier i) ^ (max 2 (Nat.card (pairSet j)) - 1) *
          (Nat.card (F.Carrier i) *
            Nat.card (∀ k : {k : Fin F.m // k ≠ i}, F.Carrier k.1)) := by
          have hpos_m : 1 ≤ max 2 (Nat.card (pairSet j)) :=
            le_trans (by decide) (le_max_left _ _)
          have hpow_split : Nat.card (F.Carrier i) ^ max 2 (Nat.card (pairSet j)) =
              Nat.card (F.Carrier i) ^ (max 2 (Nat.card (pairSet j)) - 1) *
                Nat.card (F.Carrier i) := by
            conv_lhs => rw [← Nat.sub_add_cancel hpos_m, pow_succ]
          rw [hpow_split, mul_assoc]
      _ = Nat.card (F.Carrier i) ^ (max 2 (Nat.card (pairSet j)) - 1) * Nat.card V := by
          rw [hcard_prod]
      _ ≤ Nat.card V ^ 6 * Nat.card V := by
          refine Nat.mul_le_mul_right _ ?_
          calc Nat.card (F.Carrier i) ^ (max 2 (Nat.card (pairSet j)) - 1)
              ≤ Nat.card V ^ (max 2 (Nat.card (pairSet j)) - 1) :=
                Nat.pow_le_pow_left hcardV_ge _
            _ ≤ Nat.card V ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      _ = Nat.card V ^ 7 := by ring
  have hsurj_cov : Surjective (fun x : Σ j : Fin (m + 2), (gads j).Vertex ↦ embedJ x.1 x.2) := by
    rintro (⟨k⟩ | ⟨j, ⟨v, hvp, hvq⟩⟩)
    · by_cases hk : k.1 < m + 2
      · refine ⟨⟨⟨k.1, hk⟩, (gads ⟨k.1, hk⟩).p⟩, ?_⟩
        simp [embedJ]
      · have hk_eq : k.1 = m + 2 := by omega
        let j_last : Fin (m + 2) := ⟨m + 1, by omega⟩
        refine ⟨⟨j_last, (gads j_last).q⟩, ?_⟩
        have hqp_ne : (gads j_last).q ≠ (gads j_last).p := (hp_ne_q j_last).symm
        simp only [embedJ, j_last, hqp_ne, ↓reduceDIte]
        congr 2
        exact Fin.ext hk_eq.symm
    · refine ⟨⟨j, v⟩, ?_⟩
      simp [embedJ, hvp, hvq]
  have hcard_tot : Nat.card Carrier ≤ max 2 ((m + 3 - 1) * Nat.card V ^ 7) := by
    let _ : ∀ j, Fintype (gads j).Vertex := fun j ↦ Fintype.ofFinite _
    let _ : Fintype IntVert := inferInstance
    let _ : Fintype Carrier := inferInstance
    have hle_sig : Nat.card Carrier ≤ Nat.card (Σ j : Fin (m + 2), (gads j).Vertex) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_surjective _ hsurj_cov
    have hsig_eq : Nat.card (Σ j : Fin (m + 2), (gads j).Vertex) ≤
        (m + 2) * Nat.card V ^ 7 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      calc ∑ j : Fin (m + 2), Fintype.card (gads j).Vertex
          = ∑ j : Fin (m + 2), Nat.card (gads j).Vertex :=
            Finset.sum_congr rfl fun j _ ↦ Nat.card_eq_fintype_card.symm
        _ ≤ ∑ _ : Fin (m + 2), Nat.card V ^ 7 := Finset.sum_le_sum fun j _ ↦ hcard_j_le j
        _ = (m + 2) * Nat.card V ^ 7 := by simp
    exact hle_sig.trans (hsig_eq.trans (le_max_right 2 _))
  exact
    { Vertex := Carrier
      finVertex :=
        have : ∀ j, Finite {v : (gads j).Vertex // v ≠ (gads j).p ∧ v ≠ (gads j).q} :=
          fun _ ↦ inferInstance
        have : Finite IntVert := Finite.instSigma
        inferInstance
      graph := gluedGraph
      precolor := gluedPre
      R := Set.range rEmbT
      card_R := by rw [Nat.card_range_of_injective rEmbT.injective, Nat.card_fin]
      cond_o1 := fun h hext ↦ by
        have hstep : ∀ j : Fin (m + 2),
            (factorCoord F i (h (rEmbT ⟨j.1, by omega⟩)),
             factorCoord F i (h (rEmbT ⟨j.1 + 1, by omega⟩))) ∈ pairSet j := by
          intro j
          let hj : (gads j).graph →g H := h.comp (hembed_hom j)
          have hext_j : ∀ u x, (gads j).precolor u = some x → hj u = x := by
            intro u x hpre_u
            have hup : u ≠ (gads j).p := fun hEq ↦ by
              rw [hEq, (hpre_pq j).1] at hpre_u; cases hpre_u
            have huq : u ≠ (gads j).q := fun hEq ↦ by
              rw [hEq, (hpre_pq j).2] at hpre_u; cases hpre_u
            have hglued : gluedPre (embedJ j u) = some x := by
              simp only [embedJ, hup, huq, ↓reduceDIte, gluedPre, Sum.elim_inr]
              exact hpre_u
            change h (embedJ j u) = x
            exact hext (embedJ j u) x hglued
          have hs1 := (gads j).cond_s1 hj hext_j
          have hp_eq : hj (gads j).p = h (rEmbT ⟨j.1, by omega⟩) := by
            change h (embedJ j (gads j).p) = h (rEmbT ⟨j.1, by omega⟩)
            simp only [embedJ, ↓reduceDIte]
            rfl
          have hq_eq : hj (gads j).q = h (rEmbT ⟨j.1 + 1, by omega⟩) := by
            change h (embedJ j (gads j).q) = h (rEmbT ⟨j.1 + 1, by omega⟩)
            have hqp_ne : (gads j).q ≠ (gads j).p := (hp_ne_q j).symm
            simp only [embedJ, hqp_ne, ↓reduceDIte]
            rfl
          rwa [hp_eq, hq_eq] at hs1
        have hmem_sub : ∀ j : Fin (m + 2), pairSet j ⊆ sMidSet a b c := by
          intro j x hx; dsimp [pairSet] at hx
          split_ifs at hx <;>
            simp only [sLeftSet, sRightSet, sMidSet, mem_insert_iff, mem_singleton_iff] at hx ⊢ <;>
            tauto
        let val : Fin (m + 3) → F.Carrier i := fun k ↦ factorCoord F i (h (rEmbT k))
        have hval_abc : ∀ k : Fin (m + 3), val k ∈ ({a, b, c} : Set (F.Carrier i)) := by
          intro k
          by_cases hk : k.1 < m + 2
          · have hm_k : (val k, val ⟨k.1 + 1, by omega⟩) ∈ sMidSet a b c :=
              hmem_sub ⟨k.1, hk⟩ (hstep ⟨k.1, hk⟩)
            simp only [sMidSet, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hm_k
            rcases hm_k with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
              simp [h1]
          · have hk_eq : k = ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ :=
              Fin.ext (Nat.eq_of_lt_succ_of_not_lt k.isLt hk)
            rw [hk_eq]
            have hm_k : (val ⟨m + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (m + 1))⟩,
                val ⟨m + 2, Nat.lt_succ_self (m + 2)⟩) ∈ sMidSet a b c :=
              hmem_sub ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ (hstep ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
            simp only [sMidSet, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hm_k
            rcases hm_k with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
              simp [h2]
        refine ⟨?_, ?_⟩
        · rintro _ ⟨k, rfl⟩
          exact hval_abc k
        · by_contra hno_a
          push Not at hno_a
          have hbc_only : ∀ k : Fin (m + 3), val k = b ∨ val k = c := by
            intro k
            have hk := hval_abc k
            have hna : val k ≠ a := fun ha ↦ hno_a (rEmbT k) (mem_range_self k) ha
            rcases hk with h1 | h1 | h1
            · exact (hna h1).elim
            · exact Or.inl h1
            · exact Or.inr h1
          have h0_c : val ⟨0, by omega⟩ = c := by
            have hL := hstep ⟨0, by omega⟩
            dsimp [pairSet] at hL
            rcases hbc_only ⟨0, by omega⟩ with hb0 | hc0
            · exfalso
              change (val ⟨0, _⟩, val ⟨1, _⟩) ∈ sLeftSet a b c at hL
              rw [hb0] at hL
              simp [sLeftSet, hab.symm, hbc] at hL
            · exact hc0
          have hall_c : ∀ n : ℕ, (hn : n < m + 3) → val ⟨n, hn⟩ = c := by
            intro n
            induction n with
            | zero => intro _; exact h0_c
            | succ n ih =>
                intro hn
                have hprev : val ⟨n, by omega⟩ = c := ih (by omega)
                have hst : (val ⟨n, by omega⟩, val ⟨n + 1, hn⟩) ∈ sMidSet a b c :=
                  hmem_sub ⟨n, by omega⟩ (hstep ⟨n, by omega⟩)
                rw [hprev] at hst
                rcases hbc_only ⟨n + 1, hn⟩ with hb1 | hc1
                · exfalso
                  rw [hb1] at hst
                  simp [sMidSet, hab.symm, hac.symm, hbc, hbc.symm] at hst
                · exact hc1
          have hlast_c : val ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ = c :=
            hall_c (m + 2) (Nat.lt_succ_self (m + 2))
          have hR := hstep ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
          have hR' : (val ⟨m + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (m + 1))⟩,
              val ⟨m + 2, Nat.lt_succ_self (m + 2)⟩) ∈ sRightSet a b c := by
            simpa [pairSet] using hR
          rw [hlast_c] at hR'
          simp [sRightSet, hac.symm, hbc.symm] at hR'
      cond_o2 := by
        rintro _ ⟨k₀, rfl⟩
        let targetCoord : Fin (m + 3) → F.Carrier i := fun ℓ ↦
          if ℓ.1 < k₀.1 then c else if ℓ.1 = k₀.1 then a else b
        have hpair_mem : ∀ j : Fin (m + 2),
            (targetCoord ⟨j.1, by omega⟩, targetCoord ⟨j.1 + 1, by omega⟩) ∈ pairSet j := by
          intro j
          dsimp [pairSet, targetCoord]
          split_ifs with hj0 hjm h1 h2 h3 h4
          all_goals first
            | omega
            | simp [sLeftSet, sRightSet, sMidSet]
        choose hj hext_j hp_j hq_j using fun j : Fin (m + 2) ↦
          (gads j).cond_s2 (targetCoord ⟨j.1, by omega⟩) (targetCoord ⟨j.1 + 1, by omega⟩)
            (hpair_mem j)
        let gluedFun : Carrier → V :=
          Sum.elim (fun ℓ ↦ unsplitFactor F i (targetCoord ℓ.down) w)
            (fun jv ↦ hj jv.1 jv.2.1)
        let hGlued : gluedGraph →g H :=
          { toFun := gluedFun
            map_rel' := by
              rintro u₁ u₂ ⟨j, x, y, hxy, rfl, rfl⟩
              have hmatch : ∀ z : (gads j).Vertex, gluedFun (embedJ j z) = hj j z := by
                intro z
                by_cases hzp : z = (gads j).p
                · subst hzp
                  simp only [embedJ, ↓reduceDIte, gluedFun, Sum.elim_inl]
                  exact (hp_j j).symm
                · by_cases hzq : z = (gads j).q
                  · subst hzq
                    simp only [embedJ, hzp, ↓reduceDIte, gluedFun, Sum.elim_inl]
                    exact (hq_j j).symm
                  · simp only [embedJ, hzp, hzq, ↓reduceDIte, gluedFun, Sum.elim_inr]
              rw [hmatch x, hmatch y]
              exact (hj j).map_adj hxy }
        refine ⟨hGlued, ?_, ?_, ?_⟩
        · rintro (⟨_⟩ | ⟨j, v⟩) y hy
          · cases hy
          · exact hext_j j v.1 y hy
        · change unsplitFactor F i (targetCoord k₀) w = unsplitFactor F i a w
          simp [targetCoord]
        · rintro _ ⟨ℓ, rfl⟩ hne
          have hne_ℓ : ℓ.1 ≠ k₀.1 := fun h ↦ hne (congrArg rEmbT (Fin.ext h))
          change unsplitFactor F i (targetCoord ℓ) w = unsplitFactor F i b w ∨
            unsplitFactor F i (targetCoord ℓ) w = unsplitFactor F i c w
          dsimp [targetCoord]
          by_cases hlt : ℓ.1 < k₀.1
          · exact Or.inr (by simp [hlt])
          · exact Or.inl (by simp [hlt, hne_ℓ])
      rEmb := rEmbT
      range_rEmb := rfl
      precolor_rEmb_of_two_le := fun _ _ ↦ rfl
      card_le := hcard_tot }

/-- Construct the concrete `IndexedTOrGadget` of `lem:non-projective_or_gadget`
(`main-homocliquewidth.tex:657-702, 825`) for all `t : ℕ`. -/
noncomputable def mkIndexedTOrGadget {V : Type u} [Finite V] {H : _root_.SimpleGraph V}
    (hconn : H.Connected) (F : SymmFactorization (ofSimpleGraph H)) (i : Fin F.m)
    (hproj : IsFactorProjective F i) {a b c : F.Carrier i}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (w : ∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) (t : ℕ) :
    IndexedTOrGadget F i a b c w t := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨_, hfin_i, hfin_W, hcard_i3⟩ := factor_loopless_and_three_card hconn F i hproj
  let _ : Fintype (F.Carrier i) := Fintype.ofFinite _
  let _ : Fintype (∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) := Fintype.ofFinite _
  have : Nonempty (∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) := ⟨w⟩
  have hcard_prod : Nat.card (F.Carrier i) *
      Nat.card (∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) = Nat.card V := by
    rw [← Nat.card_prod]
    exact (Nat.card_congr (splitFactorIso F i).toEquiv).symm
  have hcardW_pos : 0 < Nat.card (∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) := Nat.card_pos
  have hcardV_ge : Nat.card (F.Carrier i) ≤ Nat.card V := by
    rw [← hcard_prod]
    exact Nat.le_mul_of_pos_right _ hcardW_pos
  have hcardW_le : Nat.card (∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) ≤ Nat.card V := by
    rw [← hcard_prod]
    exact Nat.le_mul_of_pos_left _ (by omega)
  match t with
  | 0 =>
      have : Nonempty V := hconn.nonempty
      let v₀ : V := unsplitFactor F i a w
      let K₂ : _root_.SimpleGraph (ULift.{u} (Fin 2)) :=
        { Adj := fun x y ↦ x.down ≠ y.down
          symm := ⟨fun _ _ h ↦ h.symm⟩
          loopless := ⟨fun _ h ↦ h rfl⟩ }
      exact
        { Vertex := ULift.{u} (Fin 2)
          finVertex := inferInstance
          graph := K₂
          precolor := fun _ ↦ some v₀
          R := ∅
          card_R := by simp
          cond_o1 := fun h hext ↦ by
            have h0 := hext (ULift.up 0) v₀ rfl
            have h1 := hext (ULift.up 1) v₀ rfl
            have hadj := h.map_adj (by decide : K₂.Adj (ULift.up 0) (ULift.up 1))
            rw [h0, h1] at hadj
            exact (H.loopless.irrefl v₀ hadj).elim
          cond_o2 := fun _ hv ↦ hv.elim
          rEmb := ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
          range_rEmb := by ext x; simp
          precolor_rEmb_of_two_le := fun h2 ↦ absurd h2 (by decide)
          card_le := by simp }
  | 1 =>
      exact
        { Vertex := PUnit.{u + 1}
          finVertex := inferInstance
          graph := ⊥
          precolor := fun _ ↦ some (unsplitFactor F i a w)
          R := Set.univ
          card_R := by simp
          cond_o1 := fun h hext ↦ by
            have hp : h PUnit.unit = unsplitFactor F i a w := hext _ _ rfl
            refine ⟨fun u _ ↦ ?_, PUnit.unit, trivial, ?_⟩
            · rw [Subsingleton.elim u PUnit.unit, hp, factorCoord_unsplitFactor]
              exact Or.inl rfl
            · rw [hp, factorCoord_unsplitFactor]
          cond_o2 := fun v _ ↦
            ⟨⟨fun _ ↦ unsplitFactor F i a w, fun {_ _} h ↦ h.elim⟩,
              fun _ _ hy ↦ Option.some.inj hy,
              rfl,
              fun u _ huv ↦ absurd (Subsingleton.elim u v) huv⟩
          rEmb := ⟨fun _ ↦ PUnit.unit, fun x y _ ↦ Subsingleton.elim x y⟩
          range_rEmb := by ext x; simp
          precolor_rEmb_of_two_le := fun h2 ↦ absurd h2 (by decide)
          card_le := by simp }
  | 2 =>
      let S₂ : Set (F.Carrier i × F.Carrier i) := {(a, b), (b, a), (a, a)}
      have hne_S₂ : S₂.Nonempty := ⟨(a, b), Or.inl rfl⟩
      have hprop_S₂ : IsProperPairSet S₂ :=
        ⟨⟨(a, b), Or.inl rfl, (b, a), Or.inr (Or.inl rfl), hab⟩,
         ⟨(a, b), Or.inl rfl, (b, a), Or.inr (Or.inl rfl), hab.symm⟩⟩
      obtain ⟨gad, hcard_gad, hnone_pq, hp_ne_q, _⟩ :=
        mkNonemptySGadget hconn F i hproj hne_S₂ w w
      obtain ⟨hpre_p, hpre_q⟩ := hnone_pq hprop_S₂
      have hpq_ne : gad.p ≠ gad.q := hp_ne_q ⟨(a, b), Or.inl rfl, hab⟩
      let rEmb₂ : Fin 2 ↪ gad.Vertex :=
        { toFun := fun k ↦ if k = 0 then gad.p else gad.q
          inj' := fun x y hxy ↦ by
            fin_cases x <;> fin_cases y
            · rfl
            · exact (hpq_ne hxy).elim
            · exact (hpq_ne hxy.symm).elim
            · rfl }
      have hcard_S₂_le : Nat.card S₂ ≤ 3 := by
        let f₂ : Fin 3 → S₂ := fun
          | ⟨0, _⟩ => ⟨(a, b), Or.inl rfl⟩
          | ⟨1, _⟩ => ⟨(b, a), Or.inr (Or.inl rfl)⟩
          | ⟨2, _⟩ => ⟨(a, a), Or.inr (Or.inr rfl)⟩
        have hsurj₂ : Surjective f₂ := by
          rintro ⟨x, rfl | rfl | rfl⟩
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        exact (Nat.card_le_card_of_surjective f₂ hsurj₂).trans (by simp)
      have hcard_bound : Nat.card gad.Vertex ≤ max 2 ((2 - 1) * Nat.card V ^ 7) := by
        rw [hcard_gad]
        have hm : max 2 (Nat.card S₂) ≤ 6 := max_le (by decide) (by omega)
        calc Nat.card (F.Carrier i) ^ max 2 (Nat.card S₂) *
              Nat.card (∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1)
            ≤ Nat.card V ^ max 2 (Nat.card S₂) * Nat.card V :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hcardV_ge _) hcardW_le
          _ ≤ Nat.card V ^ 6 * Nat.card V :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hm)
          _ = 1 * Nat.card V ^ 7 := by ring
          _ ≤ max 2 ((2 - 1) * Nat.card V ^ 7) := le_max_right _ _
      have hrng : Set.range rEmb₂ = {gad.p, gad.q} := by
        ext x
        simp only [mem_range, rEmb₂, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨k, hk⟩ ↦ by fin_cases k; exacts [Or.inl hk.symm, Or.inr hk.symm],
          fun hx ↦ hx.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)⟩
      exact
        { Vertex := gad.Vertex
          finVertex := gad.finVertex
          graph := gad.graph
          precolor := gad.precolor
          R := {gad.p, gad.q}
          card_R := by rw [← hrng, Nat.card_range_of_injective rEmb₂.injective, Nat.card_fin]
          cond_o1 := fun h hext ↦ by
            have hs1 := gad.cond_s1 h hext
            simp only [S₂, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hs1
            rcases hs1 with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
            · refine ⟨fun u hu ↦ ?_, gad.p, Or.inl rfl, hp⟩
              rcases hu with rfl | rfl <;> simp [hp, hq]
            · refine ⟨fun u hu ↦ ?_, gad.q, Or.inr rfl, hq⟩
              rcases hu with rfl | rfl <;> simp [hp, hq]
            · refine ⟨fun u hu ↦ ?_, gad.p, Or.inl rfl, hp⟩
              rcases hu with rfl | rfl <;> simp [hp, hq]
          cond_o2 := fun v hv ↦ by
            rcases hv with rfl | rfl
            · obtain ⟨h, hext, hp, hq⟩ := gad.cond_s2 a b (Or.inl rfl)
              refine ⟨h, hext, hp, fun u hu huv ↦ ?_⟩
              rcases hu with rfl | rfl
              · exact (huv rfl).elim
              · exact Or.inl hq
            · obtain ⟨h, hext, hp, hq⟩ := gad.cond_s2 b a (Or.inr (Or.inl rfl))
              refine ⟨h, hext, hq, fun u hu huv ↦ ?_⟩
              rcases hu with rfl | rfl
              · exact Or.inl hp
              · exact (huv rfl).elim
          rEmb := rEmb₂
          range_rEmb := hrng
          precolor_rEmb_of_two_le := fun _ k ↦ by
            fin_cases k
            · exact hpre_p
            · exact hpre_q
          card_le := hcard_bound }
  | m + 3 => exact mkChainTOrGadget hconn F i hproj hab hbc hac w m

/-- **Lemma (`lem:non-projective_or_gadget`, `main-homocliquewidth.tex:657-702`)**: let $H$ be a
finite connected non-trivial core with factorization $H \simeq H_i \times W$ that is
$H_i$-projective. Then for every triple of distinct vertices $a, b, c \in V(H_i)$, every
$w \in V(W)$, and every $t \in \mathbb{N}$, there exists a $t$-or-gadget $(F, h', R)$ with domain
$((a, b, c), w)$. -/
theorem lem_non_projective_or_gadget {V : Type u} [Finite V] {H : _root_.SimpleGraph V}
    (hconn : H.Connected) (_hntriv : ¬ IsTrivialGraph H) (_hcore : IsHomCore H)
    (F : SymmFactorization (ofSimpleGraph H)) (i : Fin F.m) (hproj : IsFactorProjective F i)
    {a b c : F.Carrier i} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (w : ∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1) (t : ℕ) :
    Nonempty (TOrGadget F i a b c w t) :=
  ⟨(mkIndexedTOrGadget hconn F i hproj hab hbc hac w t).toTOrGadget⟩

end Papers.arxiv_2210_06845
