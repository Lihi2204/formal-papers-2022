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

public import Papers.arxiv_2210_06845.Gadgets

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card

/-!
# Section 5.2 Target-Dependent Gadget Package and Local Satisfying Tuples (`arXiv:2210.06845`)

This module defines the target-dependent gadget package `RedSetup` (`mkRedSetup`), clause distinct
variables `clauseVars`, local satisfying tuples `satTuples` and `satTuplesBounded`, and the trivial
yes-instance `emptyHomExtInst` for Section 5.2 (`main-homocliquewidth.tex:718-766`) of Ganian,
Hamm, Korchemna, Okrasa, and Simonov (`arXiv:2210.06845`).
-/

public section

open Cslib.Complexity Cslib.Logic.PL Function PaperLib PaperLib.Computability
open PaperLib.SimpleGraph Set

namespace Papers.arxiv_2210_06845

/-! ### 1. Target-Dependent Gadget Package (`RedSetup`) -/

/-- Pre-indexed target-dependent data for the Section 5.2 reduction at factor `i` and arity `q`. -/
structure RedSetup {V : Type} {H : _root_.SimpleGraph V}
    (F : SymmFactorization (ofSimpleGraph H)) (i : Fin F.m) (q : ℕ) where
  /-- Factor `i` is loopless. -/
  hloop : IsSymmLoopless (F.factor i)
  /-- Cardinality `|V(H_i)|`. -/
  rI : ℕ
  /-- `3 ≤ |V(H_i)|`. -/
  hrI : 3 ≤ rI
  /-- Enumeration of `V(H_i)`. -/
  eI : Fin rI ≃ F.Carrier i
  /-- Alphabet size `B = s(H_i)`. -/
  B : ℕ
  /-- Identification `B = symmSignatureNumber (F.factor i)`. -/
  hB_eq : B = symmSignatureNumber (F.factor i)
  /-- `2 ≤ B`. -/
  hB : 2 ≤ B
  /-- Bijection `[B] ≃ S(H_i)`. -/
  sigEquiv : Fin B ≃ SignatureSets (toSimpleGraphOfLoopless hloop)
  /-- First distinguished vertex in `V(H_i)`. -/
  a : F.Carrier i
  /-- Second distinguished vertex in `V(H_i)`. -/
  b : F.Carrier i
  /-- Third distinguished vertex in `V(H_i)`. -/
  c : F.Carrier i
  /-- `a ≠ b`. -/
  hab : a ≠ b
  /-- `b ≠ c`. -/
  hbc : b ≠ c
  /-- `a ≠ c`. -/
  hac : a ≠ c
  /-- First distinguished vertex in `V(W)`. -/
  w : ∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1
  /-- Adjacent vertex in `V(W)`. -/
  w' : ∀ j : {j : Fin F.m // j ≠ i}, F.Carrier j.1
  /-- `w w' ∈ E(W)`. -/
  hw_adj : (restFactor F i).Adj w w'
  /-- Indexed `p`-or-gadgets for `0 ≤ p ≤ B ^ q`. -/
  orGad : ∀ p : Fin (B ^ q + 1), IndexedTOrGadget F i a b c w p.1
  /-- Vertex count of `orGad p`. -/
  nOr : Fin (B ^ q + 1) → ℕ
  /-- Enumeration of `(orGad p).Vertex`. -/
  eOr : ∀ p : Fin (B ^ q + 1), Fin (nOr p) ≃ (orGad p).Vertex
  /-- `((a, d), w, w)`-implication gadget for `V`-vertices. -/
  impV : ∀ d : Fin rI, SGadget F i (implicationSet a (eI d)) w w
  /-- Boundary properties of `impV d`. -/
  hpqV : ∀ d : Fin rI,
    (impV d).p ≠ (impV d).q ∧
    (impV d).precolor (impV d).p = none ∧ (impV d).precolor (impV d).q = none
  /-- Internal vertex count of `impV d`. -/
  nIntV : Fin rI → ℕ
  /-- Enumeration of internal vertices of `impV d`. -/
  eIntV : ∀ d : Fin rI,
    Fin (nIntV d) ≃ {v : (impV d).Vertex // v ≠ (impV d).p ∧ v ≠ (impV d).q}
  /-- Total vertex count of `impV d`. -/
  nAllV : Fin rI → ℕ
  /-- Enumeration of all vertices of `impV d`. -/
  eAllV : ∀ d : Fin rI, Fin (nAllV d) ≃ (impV d).Vertex
  /-- `((a, d), w, w')`-implication gadget for `U`-vertices. -/
  impU : ∀ d : Fin rI, SGadget F i (implicationSet a (eI d)) w w'
  /-- Boundary properties of `impU d`. -/
  hpqU : ∀ d : Fin rI,
    (impU d).p ≠ (impU d).q ∧
    (impU d).precolor (impU d).p = none ∧ (impU d).precolor (impU d).q = none
  /-- Internal vertex count of `impU d`. -/
  nIntU : Fin rI → ℕ
  /-- Enumeration of internal vertices of `impU d`. -/
  eIntU : ∀ d : Fin rI,
    Fin (nIntU d) ≃ {v : (impU d).Vertex // v ≠ (impU d).p ∧ v ≠ (impU d).q}
  /-- Total vertex count of `impU d`. -/
  nAllU : Fin rI → ℕ
  /-- Enumeration of all vertices of `impU d`. -/
  eAllU : ∀ d : Fin rI, Fin (nAllU d) ≃ (impU d).Vertex

/-- Simple graph $H_i$ associated with a `RedSetup`. -/
@[expose]
def RedSetup.Hi {V : Type} {H : _root_.SimpleGraph V}
    {F : SymmFactorization (ofSimpleGraph H)} {i : Fin F.m} {q : ℕ}
    (S : RedSetup F i q) : _root_.SimpleGraph (F.Carrier i) :=
  toSimpleGraphOfLoopless S.hloop

/-- Base vertex `v₀ = (a, w) ∈ V(H)` of a `RedSetup`. -/
@[expose]
def RedSetup.v₀ {V : Type} {H : _root_.SimpleGraph V}
    {F : SymmFactorization (ofSimpleGraph H)} {i : Fin F.m} {q : ℕ}
    (S : RedSetup F i q) : V :=
  unsplitFactor F i S.a S.w

/-- Build `RedSetup` for any finite connected graph `H` and $H_i$-projective factorization `F`. -/
noncomputable def mkRedSetup {V : Type} [Finite V] {H : _root_.SimpleGraph V}
    (hconn : H.Connected) (F : SymmFactorization (ofSimpleGraph H)) (i : Fin F.m)
    (hproj : IsFactorProjective F i) (q : ℕ) : RedSetup F i q := by
  classical
  obtain ⟨hloop, hfin_i, _, hrI⟩ := factor_loopless_and_three_card hconn F i hproj
  let _ : Fintype (F.Carrier i) := Fintype.ofFinite _
  let rI := Nat.card (F.Carrier i)
  let eI : Fin rI ≃ F.Carrier i :=
    (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm).symm
  let Hi := toSimpleGraphOfLoopless hloop
  have hfac_eq : ofSimpleGraph Hi = F.factor i := ofSimpleGraph_toSimpleGraphOfLoopless hloop
  let B := symmSignatureNumber (F.factor i)
  have hsig_eq : signatureNumber Hi = B := by
    dsimp [B]; rw [← hfac_eq, symmSignatureNumber_ofSimpleGraph]
  have hne_i : Nonempty (F.Carrier i) := ⟨eI ⟨0, by omega⟩⟩
  have hnt_i : Nontrivial (F.Carrier i) :=
    ⟨eI ⟨0, by omega⟩, eI ⟨1, by omega⟩, fun h ↦ by
      have := Fin.mk.inj (eI.injective h); omega⟩
  let _ : Fintype (SignatureSets Hi) := Fintype.ofFinite _
  have hB : 2 ≤ B := by
    rw [← hsig_eq]
    have hncol : ¬ Hi.Colorable 2 := fun hc ↦
      hproj.1 (hfac_eq ▸ isTrivialSymmGraph_iff.mpr
        (Or.inl (isSymmBipartite_ofSimpleGraph_iff.mpr hc)))
    have hex_hi : ∃ u v : F.Carrier i, Hi.Adj u v := by
      by_contra hno
      push Not at hno
      exact hncol ⟨_root_.SimpleGraph.Coloring.mk (fun _ ↦ 0) fun {u v} huv ↦
        (hno u v huv).elim⟩
    obtain ⟨u, v, huv⟩ := hex_hi
    let s₁ : SignatureSets Hi :=
      ⟨sigSet Hi {u}, ⟨v, by simp [mem_sigSet, huv]⟩, {u}, ⟨u, rfl⟩, rfl⟩
    let s₂ : SignatureSets Hi :=
      ⟨sigSet Hi {v}, ⟨u, by simp [mem_sigSet, huv.symm]⟩, {v}, ⟨v, rfl⟩, rfl⟩
    have hs_ne : s₁ ≠ s₂ := fun h ↦ by
      have hset : sigSet Hi {u} = sigSet Hi {v} := congrArg Subtype.val h
      have hu : u ∈ sigSet Hi {u} := by
        rw [hset, mem_sigSet]
        intro w hw
        rw [Set.mem_singleton_iff.mp hw]
        exact huv.symm
      exact Hi.loopless.irrefl u (mem_sigSet.mp hu u rfl)
    have : Nontrivial (SignatureSets Hi) := ⟨s₁, s₂, hs_ne⟩
    have hlt1 : 1 < Fintype.card (SignatureSets Hi) := Fintype.one_lt_card
    rw [signatureNumber_eq_card, Nat.card_eq_fintype_card]
    omega
  let sigEquiv : Fin B ≃ SignatureSets Hi :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hsig_eq)).symm
  let a := eI ⟨0, by omega⟩
  let b := eI ⟨1, by omega⟩
  let c := eI ⟨2, by omega⟩
  have hab : a ≠ b := fun h ↦ by have := Fin.mk.inj (eI.injective h); omega
  have hbc : b ≠ c := fun h ↦ by have := Fin.mk.inj (eI.injective h); omega
  have hac : a ≠ c := fun h ↦ by have := Fin.mk.inj (eI.injective h); omega
  have hv_base : Nonempty V := hconn.nonempty
  let w₀ := (splitFactorIso F i (Classical.arbitrary V)).2
  have huv_ne : unsplitFactor F i a w₀ ≠ unsplitFactor F i b w₀ := fun h ↦ by
    have := congrArg (factorCoord F i) h
    simp only [factorCoord_unsplitFactor] at this
    exact hab this
  have hex_of_ne : ∀ {x y : V}, x ≠ y → H.Reachable x y → ∃ u₁ u₂ : V, H.Adj u₁ u₂ := by
    rintro x y hne ⟨walk⟩
    cases walk with
    | nil => exact (hne rfl).elim
    | cons hadj _ => exact ⟨_, _, hadj⟩
  have hex_edge : ∃ u₁ u₂ : V, H.Adj u₁ u₂ :=
    hex_of_ne huv_ne (hconn.preconnected _ _)
  let u₁ := Classical.choose hex_edge
  let u₂ := Classical.choose (Classical.choose_spec hex_edge)
  have hu12 : H.Adj u₁ u₂ := Classical.choose_spec (Classical.choose_spec hex_edge)
  let w := (splitFactorIso F i u₁).2
  let w' := (splitFactorIso F i u₂).2
  have hw_adj : (restFactor F i).Adj w w' :=
    ((SymmGraph.tensorProd_adj _ _ _ _).mp
      ((splitFactorIso F i).map_rel_iff.mpr ((ofSimpleGraph_adj H u₁ u₂).mpr hu12))).2
  let orGad := fun p : Fin (B ^ q + 1) ↦ mkIndexedTOrGadget hconn F i hproj hab hbc hac w p.1
  let nOr := fun p : Fin (B ^ q + 1) ↦ Nat.card (orGad p).Vertex
  let eOr : ∀ p : Fin (B ^ q + 1), Fin (nOr p) ≃ (orGad p).Vertex := fun p ↦ by
    let _ : Fintype (orGad p).Vertex := Fintype.ofFinite _
    exact (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm).symm
  have hne_imp : ∀ d : Fin rI, (implicationSet a (eI d)).Nonempty :=
    fun d ↦ ⟨(a, eI d), Or.inr rfl⟩
  have hprop_imp : ∀ d : Fin rI, IsProperPairSet (implicationSet a (eI d)) :=
    fun d ↦ isProperPairSet_implicationSet a (eI d)
  have hdiff_imp : ∀ d : Fin rI, ∃ x ∈ implicationSet a (eI d), x.1 ≠ x.2 :=
    fun d ↦ by
      by_cases hbd : b = eI d
      · exact ⟨(c, b), Or.inl hac.symm, hbc.symm⟩
      · exact ⟨(b, eI d), Or.inl hab.symm, hbd⟩
  let packV := fun d : Fin rI ↦ mkNonemptySGadget hconn F i hproj (hne_imp d) w w
  let impV := fun d : Fin rI ↦ (packV d).1
  have hpqV : ∀ d : Fin rI,
      (impV d).p ≠ (impV d).q ∧
      (impV d).precolor (impV d).p = none ∧ (impV d).precolor (impV d).q = none :=
    fun d ↦ ⟨(packV d).2.2.2.1 (hdiff_imp d), (packV d).2.2.1 (hprop_imp d)⟩
  let nIntV := fun d : Fin rI ↦
    Nat.card {v : (impV d).Vertex // v ≠ (impV d).p ∧ v ≠ (impV d).q}
  let eIntV : ∀ d : Fin rI,
      Fin (nIntV d) ≃ {v : (impV d).Vertex // v ≠ (impV d).p ∧ v ≠ (impV d).q} := fun d ↦ by
    let _ : Fintype (impV d).Vertex := Fintype.ofFinite _
    exact (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm).symm
  let nAllV := fun d : Fin rI ↦ Nat.card (impV d).Vertex
  let eAllV : ∀ d : Fin rI, Fin (nAllV d) ≃ (impV d).Vertex := fun d ↦ by
    let _ : Fintype (impV d).Vertex := Fintype.ofFinite _
    exact (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm).symm
  let packU := fun d : Fin rI ↦ mkNonemptySGadget hconn F i hproj (hne_imp d) w w'
  let impU := fun d : Fin rI ↦ (packU d).1
  have hpqU : ∀ d : Fin rI,
      (impU d).p ≠ (impU d).q ∧
      (impU d).precolor (impU d).p = none ∧ (impU d).precolor (impU d).q = none :=
    fun d ↦ ⟨(packU d).2.2.2.1 (hdiff_imp d), (packU d).2.2.1 (hprop_imp d)⟩
  let nIntU := fun d : Fin rI ↦
    Nat.card {v : (impU d).Vertex // v ≠ (impU d).p ∧ v ≠ (impU d).q}
  let eIntU : ∀ d : Fin rI,
      Fin (nIntU d) ≃ {v : (impU d).Vertex // v ≠ (impU d).p ∧ v ≠ (impU d).q} := fun d ↦ by
    let _ : Fintype (impU d).Vertex := Fintype.ofFinite _
    exact (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm).symm
  let nAllU := fun d : Fin rI ↦ Nat.card (impU d).Vertex
  let eAllU : ∀ d : Fin rI, Fin (nAllU d) ≃ (impU d).Vertex := fun d ↦ by
    let _ : Fintype (impU d).Vertex := Fintype.ofFinite _
    exact (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm).symm
  exact
    { hloop := hloop, rI := rI, hrI := hrI, eI := eI
      B := B, hB_eq := rfl, hB := hB, sigEquiv := sigEquiv
      a := a, b := b, c := c, hab := hab, hbc := hbc, hac := hac
      w := w, w' := w', hw_adj := hw_adj
      orGad := orGad, nOr := nOr, eOr := eOr
      impV := impV, hpqV := hpqV, nIntV := nIntV, eIntV := eIntV, nAllV := nAllV, eAllV := eAllV
      impU := impU, hpqU := hpqU, nIntU := nIntU, eIntU := eIntU, nAllU := nAllU, eAllU := eAllU }

/-! ### 2. Clause Distinct Variables and Local Satisfying Tuples -/

/-- Distinct variables $X_c$ occurring in a constraint scope `c.scope`, in first-occurrence order.
-/
@[expose]
def clauseVars (c : Constraint (List (List ℕ)) ℕ) : List ℕ :=
  selectDistinct c.scope (List.replicate c.scope.length true)

theorem clauseVars_eq_selectDistinct (c : Constraint (List (List ℕ)) ℕ) :
    clauseVars c = selectDistinct c.scope (List.replicate c.scope.length true) :=
  rfl

theorem nodup_clauseVars (c : Constraint (List (List ℕ)) ℕ) : (clauseVars c).Nodup :=
  nodup_selectDistinct _ _

theorem mem_clauseVars {c : Constraint (List (List ℕ)) ℕ} {x : ℕ} :
    x ∈ clauseVars c ↔ x ∈ c.scope :=
  mem_selectDistinct_replicate

theorem length_clauseVars_le (c : Constraint (List (List ℕ)) ℕ) :
    (clauseVars c).length ≤ c.scope.length := by
  rw [clauseVars, length_selectDistinct_replicate]
  exact List.toFinset_card_le c.scope

/-- Enumerate all length-`len` tuples over `{0, …, B - 1}` with an exposed body. -/
@[expose]
def tupleList (B : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | len + 1 => (List.range B).flatMap fun d ↦ (tupleList B len).map (d :: ·)

/-- Satisfying tuples over `{0, …, B - 1}` of length `len` for `c` relative to `xc`. -/
@[expose]
def satTuplesAt (B len : ℕ) (xc : List ℕ) (c : Constraint (List (List ℕ)) ℕ) : List (List ℕ) :=
  (tupleList B len).filter fun ds ↦
    decide ((c.scope.map fun x ↦ ds.getD (xc.idxOf x) 0) ∈ c.rel)

theorem satTuplesAt_eq_filter (B len : ℕ) (xc : List ℕ)
    (c : Constraint (List (List ℕ)) ℕ) :
    satTuplesAt B len xc c =
      (tupleList B len).filter fun ds ↦
        decide ((c.scope.map fun x ↦ ds.getD (xc.idxOf x) 0) ∈ c.rel) :=
  rfl

/-- All valid local assignments $f \colon X_c \to [B]$ satisfying constraint `c`. -/
@[expose]
def satTuples (B : ℕ) (c : Constraint (List (List ℕ)) ℕ) : List (List ℕ) :=
  satTuplesAt B (clauseVars c).length (clauseVars c) c

/-- Constant-bound dispatch for `satTuples B c` when `(clauseVars c).length ≤ r`. -/
@[expose]
def satTuplesBounded (B : ℕ) : ℕ → Constraint (List (List ℕ)) ℕ → List (List ℕ)
  | 0, c =>
      if (clauseVars c).length == 0 then satTuplesAt B 0 (clauseVars c) c else []
  | r + 1, c =>
      if (clauseVars c).length == r + 1 then satTuplesAt B (r + 1) (clauseVars c) c
      else satTuplesBounded B r c

theorem satTuplesBounded_eq_of_le (B : ℕ) :
    ∀ {r : ℕ} {c : Constraint (List (List ℕ)) ℕ},
      (clauseVars c).length ≤ r → satTuplesBounded B r c = satTuples B c
  | 0, c, hle => by
      have h0 : (clauseVars c).length = 0 := Nat.eq_zero_of_le_zero hle
      simp [satTuplesBounded, satTuples, h0]
  | r + 1, c, hle => by
      by_cases htop : (clauseVars c).length = r + 1
      · simp [satTuplesBounded, satTuples, htop]
      · simp only [satTuplesBounded, beq_false_of_ne htop, Bool.false_eq_true, ↓reduceIte]
        exact satTuplesBounded_eq_of_le B (by omega)

theorem satTuplesBounded_eq_satTuples {B r : ℕ} {c : Constraint (List (List ℕ)) ℕ}
    (hc : c.scope.length ≤ r) : satTuplesBounded B r c = satTuples B c :=
  satTuplesBounded_eq_of_le B ((length_clauseVars_le c).trans hc)

theorem length_tupleList (B : ℕ) : ∀ len : ℕ, (tupleList B len).length = B ^ len
  | 0 => rfl
  | len + 1 => by
      rw [tupleList, List.length_flatMap]
      have hmap : List.map (fun d ↦ ((tupleList B len).map (d :: ·)).length) (List.range B) =
          List.replicate B (B ^ len) := by
        have hcongr : List.map (fun d ↦ ((tupleList B len).map (d :: ·)).length) (List.range B) =
            List.map (fun _ ↦ B ^ len) (List.range B) :=
          List.map_congr_left fun d _ ↦ by rw [List.length_map, length_tupleList B len]
        rw [hcongr, List.map_const', List.length_range]
      rw [hmap, List.sum_replicate, smul_eq_mul, pow_succ']

theorem mem_enumTuples {B len : ℕ} {ds : List ℕ} :
    ds ∈ tupleList B len ↔ ds.length = len ∧ ∀ d ∈ ds, d < B := by
  induction len generalizing ds with
  | zero =>
      cases ds <;> simp [tupleList]
  | succ len ih =>
      cases ds with
      | nil => simp [tupleList]
      | cons d tl =>
          simp only [tupleList, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
            List.length_cons, List.mem_cons]
          constructor
          · rintro ⟨d', hd', tl', htl', rfl, rfl⟩
            obtain ⟨hl, hall⟩ := ih.mp htl'
            exact ⟨by omega, fun x hx ↦ hx.elim (fun h ↦ h ▸ hd') (hall x)⟩
          · rintro ⟨hl, hall⟩
            exact ⟨d, hall d (Or.inl rfl), tl,
              ih.mpr ⟨by omega, fun x hx ↦ hall x (Or.inr hx)⟩, rfl, rfl⟩

theorem length_satTuples_le {B q : ℕ} (hB : 1 ≤ B) {c : Constraint (List (List ℕ)) ℕ}
    (hc : c.scope.length ≤ q) : (satTuples B c).length ≤ B ^ q := by
  calc (satTuples B c).length
      ≤ (tupleList B (clauseVars c).length).length := List.length_filter_le _ _
    _ = B ^ (clauseVars c).length := length_tupleList B _
    _ ≤ B ^ q := Nat.pow_le_pow_right hB ((length_clauseVars_le c).trans hc)

theorem mem_satTuples_iff {B : ℕ} {c : Constraint (List (List ℕ)) ℕ} {ds : List ℕ} :
    ds ∈ satTuples B c ↔
      (ds.length = (clauseVars c).length ∧ ∀ d ∈ ds, d < B) ∧
        (c.scope.map fun x ↦ ds.getD ((clauseVars c).idxOf x) 0) ∈ c.rel := by
  simp [satTuples, satTuplesAt, List.mem_filter, mem_enumTuples]

/-- Trivial yes-instance `(∅, ∅)` of `HomExtProblem H`. -/
@[expose]
def emptyHomExtInst (V : Type) : HomExtInst V := ⟨⟨[], []⟩, []⟩

theorem emptyHomExtInst_mem {V : Type} (H : _root_.SimpleGraph V) :
    emptyHomExtInst V ∈ HomExtProblem H :=
  ⟨{ toFun := fun x ↦ nomatch x.2
     map_rel' := fun {x _} _ ↦ nomatch x.2 },
   fun x ↦ nomatch x.2⟩

end Papers.arxiv_2210_06845
