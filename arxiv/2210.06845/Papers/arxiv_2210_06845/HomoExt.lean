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

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Reduction from $\textsc{HomExt}(H)$ to $\textsc{Hom}(H)$ (`thm:homoextiffhomo`)

This module formalizes Theorem `thm:homoextiffhomo` (`main-homocliquewidth.tex:554-586`) of Ganian,
Hamm, Korchemna, Okrasa, and Simonov (`arXiv:2210.06845`):

* **`homoExtSimpleGraph`** & **`homoExtSimpleGraph_hom_iff`**: mathematical construction of $G$
  from $(G', h')$ by adding a disjoint copy $\hat{H}$ of $H$ and connecting each precolored vertex
  $u \in \mathrm{dom}(h')$ to $N_{\hat{H}}(h'(u))$, proving equivalence of homomorphisms whenever
  $H$ is a finite core (`IsHomCore H`).
* **`homoExtToHom`**, **`computableInPolyTime_homoExtToHom`**, & **`thm_homoextiffhomo_equiv`**:
  polynomial-time reduction from `HomExtInst W` to `Graph` on multi-tape Turing machines.
* **`thm_homoextiffhomo_lcw`** & **`thm_homoextiffhomo_cw_mul`**: sharp clique-width bounds for $G$:
  - additive linear clique-width bound
    $\mathrm{cw}(G) \le \mathrm{lcw}(G) \le \mathrm{lcw}(G') + |V(H)| + 1$ (which suffices directly
    for `thm:lower-bound-homo`, as Section 5.2 builds $G_\varphi$ with bounded linear clique-width),
  - multiplicative tree clique-width bound
    $\mathrm{cw}(G) \le (|V(H)| + 1) \cdot \mathrm{cw}(G') + |V(H)|$ on arbitrary input graphs.
  (See `HomoExtNote.lean` for the cograph counterexample `not_homoExt_cw_le_cw_add_card` to the
  literal tree clique-width bound $\mathrm{cw}(G) \le \mathrm{cw}(G') + |V(H)|$ for this
  construction.)
-/

public section

open Cslib.Complexity Function PaperLib PaperLib.SimpleGraph Set Turing.MultiTapeTM

namespace Papers.arxiv_2210_06845

/-! ### 1. Mathematical Graph Construction and Core Equivalence -/

/-- Graph $G$ constructed from an instance $(G', h')$ of $\textsc{HomExt}(H)$ in the proof of
`thm:homoextiffhomo` (`main-homocliquewidth.tex:559-562`): disjoint union of $G'$ (`Sum.inl`) and a
copy $\hat{H}$ of $H$ (`Sum.inr`), with edges between `Sum.inl u` and `Sum.inr w` whenever
`h' u = some c` and `H.Adj c w`. -/
@[expose]
def homoExtSimpleGraph {U W : Type*} (H : _root_.SimpleGraph W) (G' : _root_.SimpleGraph U)
    (h' : U → Option W) : _root_.SimpleGraph (U ⊕ W) where
  Adj x y :=
    match x, y with
    | .inl u₁, .inl u₂ => G'.Adj u₁ u₂
    | .inr w₁, .inr w₂ => H.Adj w₁ w₂
    | .inl u, .inr w => ∃ c : W, h' u = some c ∧ H.Adj c w
    | .inr w, .inl u => ∃ c : W, h' u = some c ∧ H.Adj c w
  symm := ⟨by
    rintro (u₁ | w₁) (u₂ | w₂) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (u | w) h
    · exact G'.loopless.irrefl u h
    · exact H.loopless.irrefl w h⟩

@[simp]
theorem homoExtSimpleGraph_adj_inl_inl {U W : Type*} (H : _root_.SimpleGraph W)
    (G' : _root_.SimpleGraph U) (h' : U → Option W) (u₁ u₂ : U) :
    (homoExtSimpleGraph H G' h').Adj (.inl u₁) (.inl u₂) ↔ G'.Adj u₁ u₂ := Iff.rfl

@[simp]
theorem homoExtSimpleGraph_adj_inr_inr {U W : Type*} (H : _root_.SimpleGraph W)
    (G' : _root_.SimpleGraph U) (h' : U → Option W) (w₁ w₂ : W) :
    (homoExtSimpleGraph H G' h').Adj (.inr w₁) (.inr w₂) ↔ H.Adj w₁ w₂ := Iff.rfl

theorem homoExtSimpleGraph_adj_inl_inr {U W : Type*} (H : _root_.SimpleGraph W)
    (G' : _root_.SimpleGraph U) (h' : U → Option W) (u : U) (w : W) :
    (homoExtSimpleGraph H G' h').Adj (.inl u) (.inr w) ↔ ∃ c : W, h' u = some c ∧ H.Adj c w :=
  Iff.rfl

theorem homoExtSimpleGraph_adj_inr_inl {U W : Type*} (H : _root_.SimpleGraph W)
    (G' : _root_.SimpleGraph U) (h' : U → Option W) (w : W) (u : U) :
    (homoExtSimpleGraph H G' h').Adj (.inr w) (.inl u) ↔ ∃ c : W, h' u = some c ∧ H.Adj c w :=
  Iff.rfl

private lemma exists_iso_of_isHomCore {W : Type*} [Finite W] {H : _root_.SimpleGraph W}
    (hcore : IsHomCore H) (f : H →g H) : ∃ σ : H ≃g H, ∀ w : W, σ w = f w := by
  have hinj : Injective f := isHomCore_iff_forall_injective.mp hcore f
  have hsurj : Surjective f := Finite.surjective_of_injective hinj
  let eMap : H.edgeSet → H.edgeSet := fun e ↦
    ⟨Sym2.map f e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y => exact f.map_adj he⟩
  have heInj : Injective eMap := by
    rintro ⟨e₁, _⟩ ⟨e₂, _⟩ heq
    exact Subtype.ext (Sym2.map.injective hinj (Subtype.ext_iff.mp heq))
  have heSurj : Surjective eMap := Finite.surjective_of_injective heInj
  refine ⟨⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun {u v} ↦ ⟨fun huv ↦ ?_, f.map_adj⟩⟩, fun _ ↦ rfl⟩
  obtain ⟨⟨e, he⟩, hmap⟩ := heSurj ⟨s(f u, f v), huv⟩
  have he_eq : e = s(u, v) := Sym2.map.injective hinj (Subtype.ext_iff.mp hmap)
  rwa [he_eq] at he

/-- Equivalence of $(G', h') \in \textsc{HomExt}(H)$ and $G \to H$ (`main-homocliquewidth.tex:
563-580`) for any finite core $H$. -/
theorem homoExtSimpleGraph_hom_iff {U W : Type*} [Finite W] {H : _root_.SimpleGraph W}
    (hcore : IsHomCore H) (G' : _root_.SimpleGraph U) (h' : U → Option W) :
    (∃ h : G' →g H, ∀ u c, h' u = some c → h u = c) ↔
      Nonempty (homoExtSimpleGraph H G' h' →g H) := by
  constructor
  · rintro ⟨h, hext⟩
    refine ⟨{
      toFun := Sum.elim h id
      map_rel' := by
        rintro (u₁ | w₁) (u₂ | w₂) hadj
        · exact h.map_adj hadj
        · obtain ⟨c, hu, hcw⟩ := hadj
          rw [Sum.elim_inl, Sum.elim_inr, id_eq, hext u₁ c hu]
          exact hcw
        · obtain ⟨c, hu, hcw⟩ := hadj
          rw [Sum.elim_inr, Sum.elim_inl, id_eq, hext u₂ c hu]
          exact hcw.symm
        · exact hadj }⟩
  · rintro ⟨f⟩
    let inrHom : H →g homoExtSimpleGraph H G' h' := ⟨Sum.inr, fun h ↦ h⟩
    let fH : H →g H := f.comp inrHom
    obtain ⟨σ, hσ_app⟩ := exists_iso_of_isHomCore hcore fH
    let g : homoExtSimpleGraph H G' h' →g H := σ.symm.toHom.comp f
    have hg_inr : ∀ w : W, g (.inr w) = w := fun w ↦ by
      change σ.symm (fH w) = w
      rw [← hσ_app w, σ.symm_apply_apply]
    let inlHom : G' →g homoExtSimpleGraph H G' h' := ⟨Sum.inl, fun h ↦ h⟩
    refine ⟨g.comp inlHom, fun u c hu ↦ ?_⟩
    change g (.inl u) = c
    by_contra hne
    have hnsub : ¬ H.neighborSet c ⊆ H.neighborSet (g (.inl u)) := by
      classical
      intro hsub
      let foldHom : H →g H :=
        { toFun := fun x ↦ if x = c then g (.inl u) else x
          map_rel' := fun {x y} hxy ↦ by
            by_cases hxc : x = c
            · have hyc : y ≠ c := fun hy ↦ H.loopless.irrefl c (by subst hxc; subst hy; exact hxy)
              simp only [hxc, hyc, ↓reduceIte]
              exact (H.mem_neighborSet _ _).mp (hsub ((H.mem_neighborSet _ _).mpr (hxc ▸ hxy)))
            · by_cases hyc : y = c
              · simp only [hxc, hyc, ↓reduceIte]
                exact ((H.mem_neighborSet _ _).mp
                  (hsub ((H.mem_neighborSet _ _).mpr (hyc ▸ hxy.symm)))).symm
              · simp [hxc, hyc, hxy] }
      have hinj := isHomCore_iff_forall_injective.mp hcore foldHom
      have heq : foldHom c = foldHom (g (.inl u)) := by simp [foldHom, hne]
      exact (Ne.symm hne) (hinj heq)
    rw [Set.not_subset] at hnsub
    obtain ⟨w, hcw, hnadj⟩ := hnsub
    rw [H.mem_neighborSet] at hcw hnadj
    have hadjG : (homoExtSimpleGraph H G' h').Adj (.inl u) (.inr w) := ⟨c, hu, hcw⟩
    have hadjH : H.Adj (g (.inl u)) (g (.inr w)) := g.map_adj hadjG
    rw [hg_inr w] at hadjH
    exact hnadj hadjH

/-! ### 2. Polynomial-Time Reduction on Encoded Instances -/

/-- Encoded graph transformation $(G', h') \mapsto G$ of `thm:homoextiffhomo`: places $\hat{H}$ on
vertex ids `0, …, r - 1` via `eW : W ≃ Fin r` and shifts all declared vertices of `G'` by `+ r`. -/
@[expose]
def homoExtToHom {W : Type} {r : ℕ} (eW : W ≃ Fin r) (H : _root_.SimpleGraph W)
    [DecidableRel H.Adj] (inst : HomExtInst W) : Graph where
  vertices := List.range r ++ inst.graph.vertices.map (· + r)
  edges :=
    ((List.finRange r).flatMap fun i ↦
      (List.finRange r).filterMap fun j ↦
        if decide (H.Adj (eW.symm i) (eW.symm j)) then some (i.1, j.1) else none) ++
    inst.graph.edges.map (fun p ↦ (p.1 + r, p.2 + r)) ++
    ((List.finRange r).flatMap fun j ↦
      (inst.graph.vertices.filter fun u ↦
        ((inst.precolor.find? fun p ↦ p.1 == u).map fun p ↦
          decide (H.Adj p.2 (eW.symm j))).getD false).map fun u ↦ (u + r, j.1))

/-- `homoExtToHom eW H` is computable in polynomial time on multi-tape Turing machines. -/
theorem computableInPolyTime_homoExtToHom {W : Type} {r : ℕ} (eW : W ≃ Fin r)
    (H : _root_.SimpleGraph W) [DecidableRel H.Adj] :
    ComputableInPolyTime (homoExtToHom eW H)
      (encHomExtInst W (encOfEquivFin eW)) encGraph := by
  open ComputableInPolyTime in
  let encW := encOfEquivFin eW
  let encIn := encHomExtInst W encW
  have : Finite W := Finite.of_equiv _ eW.symm
  have hpair : ComputableInPolyTime (fun inst : HomExtInst W ↦ (inst.graph, inst.precolor))
      encIn (encPair encGraph (encList (encPair encNat encW))) :=
    of_eq fun _ ↦ rfl
  have hgraph : ComputableInPolyTime HomExtInst.graph encIn encGraph := hpair.fst'
  have hpre : ComputableInPolyTime HomExtInst.precolor
      encIn (encList (encPair encNat encW)) := hpair.snd'
  have hverts_in : ComputableInPolyTime (fun inst : HomExtInst W ↦ inst.graph.vertices)
      encIn (encList encNat) :=
    encGraph_vertices_polyTime hgraph
  have hedges_in : ComputableInPolyTime (fun inst : HomExtInst W ↦ inst.graph.edges)
      encIn (encList (encPair encNat encNat)) :=
    encGraph_edges_polyTime hgraph
  have hshiftV : ComputableInPolyTime
      (fun inst : HomExtInst W ↦ inst.graph.vertices.map (· + r))
      encIn (encList encNat) :=
    mapWith (binary_add.comp ((snd encBool encNat).prod (const r))) (const true) hverts_in
  have hverts_out : ComputableInPolyTime
      (fun inst : HomExtInst W ↦ List.range r ++ inst.graph.vertices.map (· + r))
      encIn (encList encNat) :=
    (listAppend encNat).comp ((const (List.range r)).prod hshiftV)
  let hEdgesConst : List (ℕ × ℕ) :=
    (List.finRange r).flatMap fun i ↦
      (List.finRange r).filterMap fun j ↦
        if decide (H.Adj (eW.symm i) (eW.symm j)) then some (i.1, j.1) else none
  have hshiftE : ComputableInPolyTime
      (fun inst : HomExtInst W ↦ inst.graph.edges.map fun p ↦ (p.1 + r, p.2 + r))
      encIn (encList (encPair encNat encNat)) := by
    have hp := snd encBool (encPair encNat encNat)
    exact mapWith
      ((binary_add.comp (hp.fst'.prod (const r))).prod
        (binary_add.comp (hp.snd'.prod (const r))))
      (const true) hedges_in
  have hcrossE : ComputableInPolyTime
      (fun inst : HomExtInst W ↦
        (List.finRange r).flatMap fun j ↦
          (inst.graph.vertices.filter fun u ↦
            ((inst.precolor.find? fun p ↦ p.1 == u).map fun p ↦
              decide (H.Adj p.2 (eW.symm j))).getD false).map fun u ↦ (u + r, j.1))
      encIn (encList (encPair encNat encNat)) := by
    refine flatMapConst (List.finRange r) fun j _ ↦ ?_
    have hadjW : ComputableInPolyTime (fun w : W ↦ decide (H.Adj w (eW.symm j)))
        encW encBool := of_finite _
    have hfind : ComputableInPolyTime
        (fun q : HomExtInst W × ℕ ↦ q.1.precolor.find? fun p ↦ p.1 == q.2)
        (encPair encIn encNat) (encOption (encPair encNat encW)) :=
      findWithInput (hpre.comp (fst encIn encNat))
        (ComputableInPolyTime.beq ((snd _ _).fst') ((fst _ _).snd'))
    have hopt : ComputableInPolyTime
        (fun q : HomExtInst W × ℕ ↦
          (q.1.precolor.find? fun p ↦ p.1 == q.2).map fun p ↦
            decide (H.Adj p.2 (eW.symm j)))
        (encPair encIn encNat) (encOption encBool) :=
      optionMapWithInput hfind (hadjW.comp ((snd _ _).snd'))
    have hfilt : ComputableInPolyTime
        (fun inst : HomExtInst W ↦
          inst.graph.vertices.filter fun u ↦
            ((inst.precolor.find? fun p ↦ p.1 == u).map fun p ↦
              decide (H.Adj p.2 (eW.symm j))).getD false)
        encIn (encList encNat) :=
      filterWithInput hverts_in (optionGetDWithInput hopt (const false))
    exact mapWith
      ((binary_add.comp ((snd encBool encNat).prod (const r))).prod (const j.1))
      (const true) hfilt
  have hedges_out : ComputableInPolyTime
      (fun inst : HomExtInst W ↦
        (hEdgesConst ++ inst.graph.edges.map fun p ↦ (p.1 + r, p.2 + r)) ++
          (List.finRange r).flatMap fun j ↦
            (inst.graph.vertices.filter fun u ↦
              ((inst.precolor.find? fun p ↦ p.1 == u).map fun p ↦
                decide (H.Adj p.2 (eW.symm j))).getD false).map fun u ↦ (u + r, j.1))
      encIn (encList (encPair encNat encNat)) :=
    (listAppend (encPair encNat encNat)).comp
      (((listAppend (encPair encNat encNat)).comp
        ((const hEdgesConst).prod hshiftE)).prod hcrossE)
  exact encGraph_mk_polyTime hverts_out hedges_out

/-- Canonical graph isomorphism between `(homoExtToHom eW H inst).induced` and
`homoExtSimpleGraph H inst.graph.induced inst.partialMap`. -/
def homoExtToHom_induced_iso {W : Type} {r : ℕ} (eW : W ≃ Fin r)
    (H : _root_.SimpleGraph W) [DecidableRel H.Adj] (inst : HomExtInst W) :
    (homoExtToHom eW H inst).induced ≃g
      homoExtSimpleGraph H inst.graph.induced inst.partialMap := by
  let G := homoExtToHom eW H inst
  have hsub_mem : ∀ x : ℕ, x ∈ G.vertices → ¬ x < r → x - r ∈ inst.graph.vertices := by
    intro x hx hnl
    simp only [G, homoExtToHom, List.mem_append, List.mem_range, List.mem_map] at hx
    rcases hx with hlt | ⟨u, hu, rfl⟩
    · exact (hnl hlt).elim
    · simpa using hu
  let equivV : {x // x ∈ G.vertices} ≃ ({u // u ∈ inst.graph.vertices} ⊕ W) :=
    { toFun := fun ⟨x, hx⟩ ↦
        if hlt : x < r then .inr (eW.symm ⟨x, hlt⟩)
        else .inl ⟨x - r, hsub_mem x hx hlt⟩
      invFun := Sum.elim
        (fun ⟨u, hu⟩ ↦ ⟨u + r, by
          simp only [G, homoExtToHom, List.mem_append, List.mem_map]
          exact Or.inr ⟨u, hu, rfl⟩⟩)
        (fun w ↦ ⟨(eW w).1, by
          simp only [G, homoExtToHom, List.mem_append, List.mem_range]
          exact Or.inl (eW w).isLt⟩)
      left_inv := fun ⟨x, hx⟩ ↦ by
        dsimp only
        split_ifs with hlt
        · simp
        · exact Subtype.ext (by dsimp; omega)
      right_inv := by
        rintro (⟨u, hu⟩ | w)
        · have hnl : ¬ u + r < r := by omega
          simp [hnl]
        · simp [(eW w).isLt] }
  refine ⟨equivV, ?_⟩
  intro x y
  obtain ⟨s₁, rfl⟩ := equivV.symm.surjective x
  obtain ⟨s₂, rfl⟩ := equivV.symm.surjective y
  simp only [Equiv.apply_symm_apply]
  have hmem_hEdges : ∀ a b : ℕ,
      (a, b) ∈ ((List.finRange r).flatMap fun i ↦
        (List.finRange r).filterMap fun j ↦
          if decide (H.Adj (eW.symm i) (eW.symm j)) then some (i.1, j.1) else none) ↔
      ∃ (ha : a < r) (hb : b < r), H.Adj (eW.symm ⟨a, ha⟩) (eW.symm ⟨b, hb⟩) := by
    intro a b
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
    constructor
    · rintro ⟨i, j, hif⟩
      split_ifs at hif with hadj
      injection hif with hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact ⟨i.isLt, j.isLt, of_decide_eq_true hadj⟩
    · rintro ⟨ha, hb, hadj⟩
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, by simp [hadj]⟩
  have hmem_shiftE : ∀ a b : ℕ,
      (a, b) ∈ inst.graph.edges.map (fun p ↦ (p.1 + r, p.2 + r)) ↔
      ∃ p ∈ inst.graph.edges, p.1 + r = a ∧ p.2 + r = b := by
    intro a b
    simp [Prod.ext_iff]
  have hmem_crossE : ∀ a b : ℕ,
      (a, b) ∈ ((List.finRange r).flatMap fun j ↦
        (inst.graph.vertices.filter fun u ↦
          ((inst.precolor.find? fun p ↦ p.1 == u).map fun p ↦
            decide (H.Adj p.2 (eW.symm j))).getD false).map fun u ↦ (u + r, j.1)) ↔
      ∃ (hb : b < r) (u : ℕ), u ∈ inst.graph.vertices ∧ u + r = a ∧
        ∃ c : W, (inst.precolor.find? fun p ↦ p.1 == u).map Prod.snd = some c ∧
          H.Adj c (eW.symm ⟨b, hb⟩) := by
    intro a b
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
      Prod.mk.injEq]
    constructor
    · rintro ⟨j, u, ⟨hu, hopt⟩, rfl, rfl⟩
      refine ⟨j.isLt, u, hu, rfl, ?_⟩
      rcases hf : inst.precolor.find? (fun p ↦ p.1 == u) with _ | ⟨pv, pw⟩
      · simp [hf] at hopt
      · simp only [hf, Option.map_some, Option.getD_some, decide_eq_true_eq] at hopt
        exact ⟨pw, by simp [hf], hopt⟩
    · rintro ⟨hb, u, hu, rfl, c, hc, hadj⟩
      refine ⟨⟨b, hb⟩, u, ⟨hu, ?_⟩, rfl, rfl⟩
      rcases hf : inst.precolor.find? (fun p ↦ p.1 == u) with _ | ⟨pv, pw⟩
      · simp [hf] at hc
      · simp only [hf, Option.map_some, Option.some.injEq] at hc
        subst hc
        simp [hf, hadj]
  change _ ↔ (homoExtToHom eW H inst).toSimpleGraph.Adj (equivV.symm s₁).1 (equivV.symm s₂).1
  rcases s₁ with ⟨u₁, hu₁⟩ | w₁ <;> rcases s₂ with ⟨u₂, hu₂⟩ | w₂
  · -- Both in `G'`
    change inst.graph.toSimpleGraph.Adj u₁ u₂ ↔ _
    dsimp only [equivV, Equiv.coe_fn_symm_mk, Sum.elim_inl]
    simp only [homoExtToHom, Graph.toSimpleGraph_adj, ne_eq, List.mem_append]
    constructor
    · intro hg
      refine ⟨by omega, ?_⟩
      rcases hg.2 with h1 | h2
      · exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨(u₁, u₂), h1, rfl⟩)))
      · exact Or.inr (Or.inl (Or.inr (List.mem_map.mpr ⟨(u₂, u₁), h2, rfl⟩)))
    · rintro ⟨hne, ((hh | hs) | hcr) | ((hh | hs) | hcr)⟩
      · obtain ⟨hlt, _⟩ := (hmem_hEdges _ _).mp hh; omega
      · obtain ⟨⟨a, b⟩, hab, ha, hb⟩ := (hmem_shiftE _ _).mp hs
        exact ⟨by omega, Or.inl (by convert hab <;> omega)⟩
      · obtain ⟨hlt, _⟩ := (hmem_crossE _ _).mp hcr; omega
      · obtain ⟨hlt, _⟩ := (hmem_hEdges _ _).mp hh; omega
      · obtain ⟨⟨a, b⟩, hab, ha, hb⟩ := (hmem_shiftE _ _).mp hs
        exact ⟨by omega, Or.inr (by convert hab <;> omega)⟩
      · obtain ⟨hlt, _⟩ := (hmem_crossE _ _).mp hcr; omega
  · -- `u₁` in `G'`, `w₂` in `H`
    dsimp only [equivV, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr]
    simp only [homoExtSimpleGraph_adj_inl_inr, homoExtToHom, Graph.toSimpleGraph_adj, ne_eq,
      List.mem_append, HomExtInst.partialMap_apply]
    constructor
    · rintro ⟨c, hc, hadj⟩
      refine ⟨by omega, Or.inl (Or.inr ((hmem_crossE _ _).mpr
        ⟨(eW w₂).isLt, u₁, hu₁, rfl, c, hc, by simpa using hadj⟩))⟩
    · rintro ⟨_, ((hh | hs) | hcr) | ((hh | hs) | hcr)⟩
      · obtain ⟨hlt, _⟩ := (hmem_hEdges _ _).mp hh; omega
      · obtain ⟨_, _, _, hb⟩ := (hmem_shiftE _ _).mp hs; have := (eW w₂).isLt; omega
      · obtain ⟨_, u, _, hu_eq, c, hc_opt, hadj⟩ := (hmem_crossE _ _).mp hcr
        obtain rfl : u = u₁ := by omega
        exact ⟨c, hc_opt, by simpa using hadj⟩
      · obtain ⟨_, hlt, _⟩ := (hmem_hEdges _ _).mp hh; omega
      · obtain ⟨_, _, ha, _⟩ := (hmem_shiftE _ _).mp hs; have := (eW w₂).isLt; omega
      · obtain ⟨hlt, _⟩ := (hmem_crossE _ _).mp hcr; omega
  · -- `w₁` in `H`, `u₂` in `G'`
    dsimp only [equivV, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr]
    simp only [homoExtSimpleGraph_adj_inr_inl, homoExtToHom, Graph.toSimpleGraph_adj, ne_eq,
      List.mem_append, HomExtInst.partialMap_apply]
    constructor
    · rintro ⟨c, hc, hadj⟩
      refine ⟨by omega, Or.inr (Or.inr ((hmem_crossE _ _).mpr
        ⟨(eW w₁).isLt, u₂, hu₂, rfl, c, hc, by simpa using hadj⟩))⟩
    · rintro ⟨_, ((hh | hs) | hcr) | ((hh | hs) | hcr)⟩
      · obtain ⟨_, hlt, _⟩ := (hmem_hEdges _ _).mp hh; omega
      · obtain ⟨_, _, ha, _⟩ := (hmem_shiftE _ _).mp hs; have := (eW w₁).isLt; omega
      · obtain ⟨hlt, _⟩ := (hmem_crossE _ _).mp hcr; omega
      · obtain ⟨hlt, _⟩ := (hmem_hEdges _ _).mp hh; omega
      · obtain ⟨_, _, _, hb⟩ := (hmem_shiftE _ _).mp hs; have := (eW w₁).isLt; omega
      · obtain ⟨_, u, _, hu_eq, c, hc_opt, hadj⟩ := (hmem_crossE _ _).mp hcr
        obtain rfl : u = u₂ := by omega
        exact ⟨c, hc_opt, by simpa using hadj⟩
  · -- Both in `H`
    dsimp only [equivV, Equiv.coe_fn_symm_mk, Sum.elim_inr]
    simp only [homoExtSimpleGraph, homoExtToHom, Graph.toSimpleGraph_adj, ne_eq, List.mem_append]
    constructor
    · intro hadj
      have hne_val : (eW w₁).1 ≠ (eW w₂).1 :=
        fun h ↦ H.loopless.irrefl w₁ ((eW.injective (Fin.ext h)) ▸ hadj)
      refine ⟨hne_val, Or.inl (Or.inl (Or.inl ((hmem_hEdges _ _).mpr
        ⟨(eW w₁).isLt, (eW w₂).isLt, by simpa using hadj⟩)))⟩
    · rintro ⟨_, ((hh | hs) | hc) | ((hh | hs) | hc)⟩
      · obtain ⟨_, _, hadj⟩ := (hmem_hEdges _ _).mp hh
        simpa using hadj
      · obtain ⟨_, _, ha, _⟩ := (hmem_shiftE _ _).mp hs
        have := (eW w₁).isLt; omega
      · obtain ⟨_, _, _, ha, _⟩ := (hmem_crossE _ _).mp hc
        have := (eW w₁).isLt; omega
      · obtain ⟨_, _, hadj⟩ := (hmem_hEdges _ _).mp hh
        exact (by simpa using hadj : H.Adj w₂ w₁).symm
      · obtain ⟨_, _, ha, _⟩ := (hmem_shiftE _ _).mp hs
        have := (eW w₂).isLt; omega
      · obtain ⟨_, _, _, ha, _⟩ := (hmem_crossE _ _).mp hc
        have := (eW w₂).isLt; omega

/-- **Theorem (`thm:homoextiffhomo`, equivalence & polynomial time,
`main-homocliquewidth.tex:554-580`)**: for any finite core $H$, `homoExtToHom eW H` runs in
polynomial time and satisfies `inst ∈ HomExtProblem H ↔ homoExtToHom eW H inst ∈ HomProblem H`. -/
theorem thm_homoextiffhomo_equiv {W : Type} {r : ℕ} (eW : W ≃ Fin r)
    {H : _root_.SimpleGraph W} [DecidableRel H.Adj] (hcore : IsHomCore H) :
    ComputableInPolyTime (homoExtToHom eW H) (encHomExtInst W (encOfEquivFin eW)) encGraph ∧
      ∀ inst : HomExtInst W,
        inst ∈ HomExtProblem H ↔ homoExtToHom eW H inst ∈ HomProblem H := by
  have : Finite W := Finite.of_equiv _ eW.symm
  refine ⟨computableInPolyTime_homoExtToHom eW H, fun inst ↦ ?_⟩
  simp only [mem_homExtProblem_iff, HomExtInst.isExtension_iff, mem_homProblem_iff]
  rw [homoExtSimpleGraph_hom_iff hcore inst.graph.induced inst.partialMap]
  have iso := homoExtToHom_induced_iso eW H inst
  exact ⟨fun ⟨f⟩ ↦ ⟨f.comp iso.toHom⟩, fun ⟨g⟩ ↦ ⟨g.comp iso.symm.toHom⟩⟩

/-! ### 3. Sharp Clique-Width Bounds (`thm_homoextiffhomo_lcw` and `thm_homoextiffhomo_cw_mul`) -/

private lemma foldl_lcw_joins {k : ℕ} (js : List (_root_.SimpleGraph.LcwOp k))
    (s : _root_.SimpleGraph.LcwState k)
    (hjs : ∀ op ∈ js, ∃ a b hne, op = _root_.SimpleGraph.LcwOp.join a b hne) :
    (js.foldl _root_.SimpleGraph.LcwState.step s).size = s.size ∧
    (∀ u, (js.foldl _root_.SimpleGraph.LcwState.step s).label u = s.label u) ∧
    (∀ u v, (js.foldl _root_.SimpleGraph.LcwState.step s).adj u v ↔
      s.adj u v ∨ ∃ a b hne, _root_.SimpleGraph.LcwOp.join a b hne ∈ js ∧
        ((s.label u = some a ∧ s.label v = some b) ∨
         (s.label u = some b ∧ s.label v = some a))) := by
  induction js generalizing s with
  | nil => simp
  | cons op js ih =>
      obtain ⟨a, b, hne, rfl⟩ := hjs op List.mem_cons_self
      obtain ⟨hsz, hlbl, hadj⟩ := ih (s.step (.join a b hne))
        fun o ho ↦ hjs o (List.mem_cons_of_mem _ ho)
      refine ⟨hsz, hlbl, fun u v ↦ ?_⟩
      rw [List.foldl_cons, hadj u v]
      simp only [_root_.SimpleGraph.LcwState.step_join]
      constructor
      · rintro ((h | h) | ⟨a', b', hne', hmem, hpair⟩)
        · exact Or.inl h
        · exact Or.inr ⟨a, b, hne, List.mem_cons_self, h⟩
        · exact Or.inr ⟨a', b', hne', List.mem_cons_of_mem _ hmem, hpair⟩
      · rintro (h | ⟨a', b', hne', hmem, hpair⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hmem with heq | hmem
          · cases heq; exact Or.inl (Or.inr hpair)
          · exact Or.inr ⟨a', b', hne', hmem, hpair⟩

private def transLcwOps (k r : ℕ) (crossJoins : ℕ → List (_root_.SimpleGraph.LcwOp (k + r + 1))) :
    ℕ → List (_root_.SimpleGraph.LcwOp k) → List (_root_.SimpleGraph.LcwOp (k + r + 1))
  | _, [] => []
  | idx, .intro l :: rest =>
      let lblScratch : Fin (k + r + 1) := ⟨k + r, by omega⟩
      let lblG : Fin (k + r + 1) := ⟨l.1, by omega⟩
      [.intro lblScratch] ++ crossJoins idx ++
        [.relabel lblScratch lblG (fun heq ↦ by
          have hv := congrArg Fin.val heq; dsimp [lblScratch, lblG] at hv; omega)] ++
        transLcwOps k r crossJoins (idx + 1) rest
  | idx, .join a b hne :: rest =>
      let lblGa : Fin (k + r + 1) := ⟨a.1, by omega⟩
      let lblGb : Fin (k + r + 1) := ⟨b.1, by omega⟩
      .join lblGa lblGb (fun heq ↦ hne (Fin.ext (by
        have hv := congrArg Fin.val heq; dsimp [lblGa, lblGb] at hv; omega))) ::
        transLcwOps k r crossJoins idx rest
  | idx, .relabel a b hne :: rest =>
      let lblGa : Fin (k + r + 1) := ⟨a.1, by omega⟩
      let lblGb : Fin (k + r + 1) := ⟨b.1, by omega⟩
      .relabel lblGa lblGb (fun heq ↦ hne (Fin.ext (by
        have hv := congrArg Fin.val heq; dsimp [lblGa, lblGb] at hv; omega))) ::
        transLcwOps k r crossJoins idx rest

private def introLcwRange (k r : ℕ) :
    ∀ m : ℕ, m ≤ r → List (_root_.SimpleGraph.LcwOp (k + r + 1))
  | 0, _ => []
  | m + 1, hm =>
      introLcwRange k r m (by omega) ++
        [_root_.SimpleGraph.LcwOp.intro ⟨k + m, by omega⟩]

private theorem homoExtSimpleGraph_hasLinearCliqueWidth {U W : Type*} {k r : ℕ}
    (H : _root_.SimpleGraph W) (G' : _root_.SimpleGraph U) (h' : U → Option W)
    (eW : Fin r ≃ W) (ops : List (_root_.SimpleGraph.LcwOp k))
    (isoG : _root_.SimpleGraph.lcwGraph ops ≃g G') :
    (homoExtSimpleGraph H G' h').HasLinearCliqueWidth (k + r + 1) := by
  classical
  let N := k + r + 1
  let lblG (l : Fin k) : Fin N := ⟨l.1, by omega⟩
  let lblH (j : Fin r) : Fin N := ⟨k + j.1, by omega⟩
  let lblScratch : Fin N := ⟨k + r, by omega⟩
  -- Step 1: introduce the `r` vertices of `H` in labels `lblH 0 .. lblH (r - 1)` and join `H`-edges
  let introH : ∀ m : ℕ, m ≤ r → List (_root_.SimpleGraph.LcwOp N) := introLcwRange k r
  let joinsH : List (_root_.SimpleGraph.LcwOp N) :=
    ((List.finRange r).flatMap fun i ↦ (List.finRange r).map fun j ↦ (i, j)).filterMap fun p ↦
      if h : p.1 ≠ p.2 ∧ H.Adj (eW p.1) (eW p.2) then
        some (.join (lblH p.1) (lblH p.2) (fun heq ↦ h.1 (Fin.ext (by
          have hv := congrArg Fin.val heq; dsimp [lblH] at hv; omega))))
      else none
  have hintroH : ∀ (m : ℕ) (hm : m ≤ r),
      let st := (introH m hm).foldl _root_.SimpleGraph.LcwState.step (.empty N)
      st.size = m ∧ (∀ u v, ¬ st.adj u v) ∧
        (∀ u, st.label u = if hu : u < m then some (lblH ⟨u, by omega⟩) else none) := by
    intro m
    induction m with
    | zero => intro _; simp [introH, introLcwRange]
    | succ m ih =>
        intro hm
        obtain ⟨hsz, hadj, hlbl⟩ := ih (by omega)
        dsimp only [introH] at hsz hadj hlbl ⊢
        simp only [introLcwRange, List.foldl_append, List.foldl_cons, List.foldl_nil]
        refine ⟨by simp [hsz], hadj, fun u ↦ ?_⟩
        simp only [_root_.SimpleGraph.LcwState.step_intro, hsz, Function.update_apply]
        rcases lt_trichotomy u m with hum | rfl | hum
        · have hne : u ≠ m := by omega
          have hum1 : u < m + 1 := by omega
          simp [hne, hum, hum1, hlbl u]
        · simp [lblH]
        · have hne : u ≠ m := by omega
          have hnm : ¬ u < m := by omega
          have hnm1 : ¬ u < m + 1 := by omega
          simp [hne, hnm, hnm1, hlbl u]
  let initOps := introH r le_rfl ++ joinsH
  obtain ⟨hsz₀, hadj₀, hlbl₀⟩ := hintroH r le_rfl
  obtain ⟨hsz₁, hlbl₁, hadj₁⟩ := foldl_lcw_joins joinsH
    ((introH r le_rfl).foldl _root_.SimpleGraph.LcwState.step (.empty N)) fun op hop ↦ by
      rw [List.mem_filterMap] at hop
      rcases hop with ⟨⟨a, b⟩, _, hcond⟩
      split_ifs at hcond with h
      exact ⟨lblH a, lblH b, _, (Option.some.inj hcond).symm⟩
  -- Step 2: translate `ops` tracking current vertex index `idx` of `G'`
  let crossJoins (idx : ℕ) : List (_root_.SimpleGraph.LcwOp N) :=
    if hidx : idx < (_root_.SimpleGraph.LcwState.run ops).size then
      (List.finRange r).filterMap fun j ↦
        if decide (∃ c : W, h' (isoG ⟨idx, hidx⟩) = some c ∧ H.Adj c (eW j)) then
          some (.join lblScratch (lblH j) (fun heq ↦ by
            have hv := congrArg Fin.val heq; dsimp [lblScratch, lblH] at hv; omega))
        else none
    else []
  -- Simulation invariant between `(s : LcwState k)` and `(s' : LcwState N)`
  have hsim : ∀ (rem : List (_root_.SimpleGraph.LcwOp k))
      (s : _root_.SimpleGraph.LcwState k) (s' : _root_.SimpleGraph.LcwState N),
      s.IsWellFormed → s'.IsWellFormed →
      (hfin : (rem.foldl _root_.SimpleGraph.LcwState.step s).size =
        (_root_.SimpleGraph.LcwState.run ops).size) →
      s'.size = r + s.size →
      (∀ j : Fin r, s'.label j.1 = some (lblH j)) →
      (∀ u, s'.label (r + u) = (s.label u).map lblG) →
      (∀ i j : Fin r, s'.adj i.1 j.1 ↔ H.Adj (eW i) (eW j)) →
      (∀ u v, u < s.size → v < s.size → (s'.adj (r + u) (r + v) ↔ s.adj u v)) →
      (∀ (u : ℕ) (hu : u < s.size) (j : Fin r),
        (s'.adj (r + u) j.1 ↔
          ∃ c : W, h' (isoG ⟨u, by
            have hle : s.size ≤ (rem.foldl _root_.SimpleGraph.LcwState.step s).size := by
              clear * -
              induction rem generalizing s with
              | nil => exact le_rfl
              | cons o tl ih =>
                  cases o <;> exact (by simp [_root_.SimpleGraph.LcwState.step] :
                    s.size ≤ (s.step _).size).trans (ih _)
            omega⟩) = some c ∧ H.Adj c (eW j))) →
      let rf := rem.foldl _root_.SimpleGraph.LcwState.step s
      let rf' := (transLcwOps k r crossJoins s.size rem).foldl _root_.SimpleGraph.LcwState.step s'
      rf'.size = r + rf.size ∧
      (∀ i j : Fin r, rf'.adj i.1 j.1 ↔ H.Adj (eW i) (eW j)) ∧
      (∀ u v, u < rf.size → v < rf.size → (rf'.adj (r + u) (r + v) ↔ rf.adj u v)) ∧
      (∀ (u : ℕ) (hu : u < rf.size) (j : Fin r),
        rf'.adj (r + u) j.1 ↔
          ∃ c : W, h' (isoG ⟨u, by rw [← hfin]; exact hu⟩) =
            some c ∧ H.Adj c (eW j)) := by
    intro rem
    induction rem with
    | nil =>
        intro s s' _ _ hfin hsz _ _ hadjH hadjG hadjC
        simp only [transLcwOps, List.foldl_nil]
        exact ⟨hsz, hadjH, hadjG, hadjC⟩
    | cons op rest ih =>
        intro s s' hs hs' hfin hsz hlblH hlblG hadjH hadjG hadjC
        have hsize_mono : ∀ (l : List (_root_.SimpleGraph.LcwOp k))
            (st : _root_.SimpleGraph.LcwState k),
            st.size ≤ (l.foldl _root_.SimpleGraph.LcwState.step st).size := by
          intro l; induction l with
          | nil => intro _; exact le_rfl
          | cons o tl ihl =>
              intro st; cases o <;>
                exact (by simp [_root_.SimpleGraph.LcwState.step] :
                  st.size ≤ (st.step _).size).trans (ihl _)
        cases op with
        | join a b hne =>
            simp only [transLcwOps, List.foldl_cons]
            refine ih (s.step (.join a b hne)) (s'.step _) (hs.step _) (hs'.step _)
              hfin hsz hlblH hlblG ?_ ?_ ?_
            · intro i j
              simp only [_root_.SimpleGraph.LcwState.step_join, hlblH i, hlblH j, Option.some.injEq]
              have hi_ne_a : lblH i ≠ lblG a := by
                intro h; have hv := congrArg Fin.val h; dsimp [lblH, lblG] at hv; omega
              have hi_ne_b : lblH i ≠ lblG b := by
                intro h; have hv := congrArg Fin.val h; dsimp [lblH, lblG] at hv; omega
              change _ ∨ ((lblH i = lblG a ∧ lblH j = lblG b) ∨
                (lblH i = lblG b ∧ lblH j = lblG a)) ↔ _
              simp [hi_ne_a, hi_ne_b, hadjH i j]
            · intro u v hu hv
              have lblG_inj : Injective lblG := fun x y h ↦
                Fin.ext (by have hv := congrArg Fin.val h; dsimp [lblG] at hv; omega)
              change s'.adj (r + u) (r + v) ∨
                ((s'.label (r + u) = some (lblG a) ∧ s'.label (r + v) = some (lblG b)) ∨
                 (s'.label (r + u) = some (lblG b) ∧ s'.label (r + v) = some (lblG a))) ↔ _
              simp only [_root_.SimpleGraph.LcwState.step_join, hlblG u, hlblG v,
                Option.map_eq_some_iff, lblG_inj.eq_iff, exists_eq_right, hadjG u v hu hv]
            · intro u hu j
              simp only [_root_.SimpleGraph.LcwState.step_join, hlblH j, Option.some.injEq]
              have hj_ne_a : lblH j ≠ lblG a := by
                intro h; have hv := congrArg Fin.val h; dsimp [lblH, lblG] at hv; omega
              have hj_ne_b : lblH j ≠ lblG b := by
                intro h; have hv := congrArg Fin.val h; dsimp [lblH, lblG] at hv; omega
              change s'.adj (r + u) j.1 ∨
                ((s'.label (r + u) = some (lblG a) ∧ lblH j = lblG b) ∨
                 (s'.label (r + u) = some (lblG b) ∧ lblH j = lblG a)) ↔ _
              simp [hj_ne_a, hj_ne_b, hadjC u hu j]
        | relabel a b hne =>
            simp only [transLcwOps, List.foldl_cons]
            have lblG_inj : Injective lblG := fun x y h ↦
              Fin.ext (by have hv := congrArg Fin.val h; dsimp [lblG] at hv; omega)
            refine ih (s.step (.relabel a b hne)) (s'.step _) (hs.step _) (hs'.step _)
              hfin hsz ?_ ?_ hadjH hadjG hadjC
            · intro j
              have hj_ne : lblH j ≠ lblG a := by
                intro h; have hv := congrArg Fin.val h; dsimp [lblH, lblG] at hv; omega
              change (if s'.label j.1 = some (lblG a) then some (lblG b) else s'.label j.1) = _
              simp [hlblH j, hj_ne]
            · intro u
              change (if s'.label (r + u) = some (lblG a) then some (lblG b)
                else s'.label (r + u)) = ((s.step (.relabel a b hne)).label u).map lblG
              simp only [_root_.SimpleGraph.LcwState.step_relabel, hlblG u]
              rcases s.label u with _ | x
              · simp
              · simp only [Option.map_some, Option.some.injEq, lblG_inj.eq_iff]
                split_ifs <;> rfl
        | intro l =>
            have hs_lt_nG : s.size < (_root_.SimpleGraph.LcwState.run ops).size := by
              rw [List.foldl_cons] at hfin
              have hle := hsize_mono rest (s.step (.intro l))
              have hstep_sz : (s.step (.intro l)).size = s.size + 1 := rfl
              omega
            let s₁ := s.step (.intro l)
            let s'₁ := s'.step (.intro lblScratch)
            let s'₂ := (crossJoins s.size).foldl _root_.SimpleGraph.LcwState.step s'₁
            let hne_sl : lblScratch ≠ lblG l := fun heq ↦ by
              have hv := congrArg Fin.val heq; dsimp [lblScratch, lblG] at hv; omega
            let s'₃ := s'₂.step (.relabel lblScratch (lblG l) hne_sl)
            have hfold : (transLcwOps k r crossJoins s.size (.intro l :: rest)).foldl
                _root_.SimpleGraph.LcwState.step s' =
                (transLcwOps k r crossJoins (s.size + 1) rest).foldl
                  _root_.SimpleGraph.LcwState.step s'₃ := by
              simp only [transLcwOps, List.cons_append, List.append_assoc,
                List.foldl_cons, List.foldl_append]
              rfl
            dsimp only
            rw [hfold]
            have hcj_joins : ∀ o ∈ crossJoins s.size,
                ∃ a b hne, o = _root_.SimpleGraph.LcwOp.join a b hne := by
              intro o ho
              simp only [crossJoins, hs_lt_nG, ↓reduceDIte, List.mem_filterMap] at ho
              rcases ho with ⟨j, _, hif⟩
              split_ifs at hif
              exact ⟨lblScratch, lblH j, _, (Option.some.inj hif).symm⟩
            obtain ⟨hsz_cj, hlbl_cj, hadj_cj⟩ := foldl_lcw_joins (crossJoins s.size) s'₁ hcj_joins
            have hs'₁_wf : s'₁.IsWellFormed := hs'.step _
            have hs'₂_wf : s'₂.IsWellFormed :=
              _root_.SimpleGraph.LcwState.isWellFormed_foldl hs'₁_wf _
            have hs'₃_wf : s'₃.IsWellFormed := hs'₂_wf.step _
            have hno_scratch : ∀ x, x ≠ s'.size → s'₁.label x ≠ some lblScratch := by
              intro x hx
              simp only [s'₁, _root_.SimpleGraph.LcwState.step_intro, Function.update_of_ne hx]
              by_cases hxr : x < r
              · rw [hlblH ⟨x, hxr⟩]
                intro heq; have hv := congrArg Fin.val (Option.some.inj heq)
                dsimp [lblH, lblScratch] at hv; omega
              · have hxu : x = r + (x - r) := by omega
                rw [hxu, hlblG (x - r)]
                rcases s.label (x - r) with _ | lx
                · simp
                · simp only [Option.map_some]
                  intro heq; have hv := congrArg Fin.val (Option.some.inj heq)
                  dsimp [lblG, lblScratch] at hv; omega
            refine ih s₁ s'₃ (hs.step _) hs'₃_wf hfin ?_ ?_ ?_ ?_ ?_ ?_
            · change s'₂.size = r + (s.size + 1)
              rw [hsz_cj]
              change s'.size + 1 = r + (s.size + 1)
              omega
            · intro j
              change (if s'₂.label j.1 = some lblScratch then some (lblG l) else s'₂.label j.1) = _
              rw [hlbl_cj j.1]
              have hj_ne : j.1 ≠ s'.size := by have := j.isLt; omega
              rw [ite_eq_right_iff.mpr fun h ↦ (hno_scratch j.1 hj_ne h).elim]
              simp [s'₁, hj_ne, hlblH j]
            · intro u
              change (if s'₂.label (r + u) = some lblScratch then some (lblG l)
                else s'₂.label (r + u)) = (s₁.label u).map lblG
              rw [hlbl_cj (r + u)]
              by_cases hus : u = s.size
              · subst hus
                have heq_sz : r + s.size = s'.size := hsz.symm
                simp [s'₁, s₁, heq_sz]
              · have hne_sz : r + u ≠ s'.size := by omega
                rw [ite_eq_right_iff.mpr fun h ↦ (hno_scratch (r + u) hne_sz h).elim]
                simp [s'₁, s₁, hus, hne_sz, hlblG u]
            · intro i j
              change s'₂.adj i.1 j.1 ↔ _
              rw [hadj_cj i.1 j.1]
              have hi_ne : i.1 ≠ s'.size := by have := i.isLt; omega
              have hj_ne : j.1 ≠ s'.size := by have := j.isLt; omega
              have hno : ¬ ∃ a b hne, _root_.SimpleGraph.LcwOp.join a b hne ∈ crossJoins s.size ∧
                  ((s'₁.label i.1 = some a ∧ s'₁.label j.1 = some b) ∨
                   (s'₁.label i.1 = some b ∧ s'₁.label j.1 = some a)) := by
                rintro ⟨a, b, _, hmem, hpair⟩
                simp only [crossJoins, hs_lt_nG, ↓reduceDIte, List.mem_filterMap] at hmem
                rcases hmem with ⟨j', _, hif⟩
                split_ifs at hif
                obtain ⟨rfl, rfl⟩ := _root_.SimpleGraph.LcwOp.join.inj (Option.some.inj hif)
                rcases hpair with ⟨hi_s, _⟩ | ⟨_, hj_s⟩
                · exact hno_scratch i.1 hi_ne hi_s
                · exact hno_scratch j.1 hj_ne hj_s
              rw [or_iff_left hno]
              exact hadjH i j
            · intro u v hu hv
              change s'₂.adj (r + u) (r + v) ↔ s₁.adj u v
              rw [hadj_cj (r + u) (r + v)]
              have hs1_sz : s₁.size = s.size + 1 := rfl
              rw [hs1_sz] at hu hv
              have hno : ¬ ∃ a b hne, _root_.SimpleGraph.LcwOp.join a b hne ∈ crossJoins s.size ∧
                  ((s'₁.label (r + u) = some a ∧ s'₁.label (r + v) = some b) ∨
                   (s'₁.label (r + u) = some b ∧ s'₁.label (r + v) = some a)) := by
                rintro ⟨a, b, _, hmem, hpair⟩
                simp only [crossJoins, hs_lt_nG, ↓reduceDIte, List.mem_filterMap] at hmem
                rcases hmem with ⟨j', _, hif⟩
                split_ifs at hif
                obtain ⟨rfl, rfl⟩ := _root_.SimpleGraph.LcwOp.join.inj (Option.some.inj hif)
                have not_lblH : ∀ w < s.size + 1, s'₁.label (r + w) ≠ some (lblH j') := by
                  intro w hw
                  by_cases hws : w = s.size
                  · subst hws
                    simp only [s'₁, _root_.SimpleGraph.LcwState.step_intro, hsz,
                      Function.update_self]
                    intro heq; have hv := congrArg Fin.val (Option.some.inj heq)
                    dsimp [lblScratch, lblH] at hv; omega
                  · have hne_w : r + w ≠ s'.size := by omega
                    simp only [s'₁, _root_.SimpleGraph.LcwState.step_intro,
                      Function.update_of_ne hne_w, hlblG w]
                    rcases s.label w with _ | lw
                    · simp
                    · simp only [Option.map_some]
                      intro heq; have hv := congrArg Fin.val (Option.some.inj heq)
                      dsimp [lblG, lblH] at hv; omega
                rcases hpair with ⟨_, hv_h⟩ | ⟨hu_h, _⟩
                · exact not_lblH v hv hv_h
                · exact not_lblH u hu hu_h
              rw [or_iff_left hno]
              change s'.adj (r + u) (r + v) ↔ s.adj u v
              by_cases hus : u = s.size
              · subst hus
                exact ⟨fun h ↦ False.elim (Nat.lt_irrefl _ (hsz ▸ (hs'.2.2.2 _ _ h).1)),
                  fun h ↦ False.elim (Nat.lt_irrefl _ (hs.2.2.2 _ _ h).1)⟩
              · by_cases hvs : v = s.size
                · subst hvs
                  exact ⟨fun h ↦ False.elim (Nat.lt_irrefl _ (hsz ▸ (hs'.2.2.2 _ _ h).2)),
                    fun h ↦ False.elim (Nat.lt_irrefl _ (hs.2.2.2 _ _ h).2)⟩
                · exact hadjG u v (by omega) (by omega)
            · intro u hu j
              change s'₂.adj (r + u) j.1 ↔ _
              rw [hadj_cj (r + u) j.1]
              have hs1_sz : s₁.size = s.size + 1 := rfl
              rw [hs1_sz] at hu
              have hj_ne : j.1 ≠ s'.size := by have := j.isLt; omega
              have hj_lbl : s'₁.label j.1 = some (lblH j) := by
                simp [s'₁, hj_ne, hlblH j]
              by_cases hus : u = s.size
              · subst hus
                have hu_lbl : s'₁.label (r + s.size) = some lblScratch := by
                  simp [s'₁, hsz]
                have hna0 : ¬ s'₁.adj (r + s.size) j.1 := fun h ↦
                  Nat.lt_irrefl s'.size (hsz ▸ (hs'.2.2.2 (r + s.size) j.1 h).1)
                simp only [hna0, false_or, hu_lbl, hj_lbl, Option.some.injEq]
                constructor
                · rintro ⟨a, b, _, hmem, hpair⟩
                  simp only [crossJoins, hs_lt_nG, ↓reduceDIte, List.mem_filterMap] at hmem
                  rcases hmem with ⟨j', _, hif⟩
                  split_ifs at hif with hc
                  obtain ⟨rfl, rfl⟩ := _root_.SimpleGraph.LcwOp.join.inj (Option.some.inj hif)
                  rcases hpair with ⟨_, hjb⟩ | ⟨hbad, _⟩
                  · have hj_eq : j' = j := Fin.ext (by
                      have hv := congrArg Fin.val hjb; dsimp [lblH] at hv; omega)
                    subst hj_eq
                    exact of_decide_eq_true hc
                  · have hv := congrArg Fin.val hbad; dsimp [lblScratch, lblH] at hv
                    have := j'.isLt; omega
                · intro hex
                  have hne_sj : lblScratch ≠ lblH j := fun heq ↦ by
                    have hv := congrArg Fin.val heq; dsimp [lblScratch, lblH] at hv; omega
                  refine ⟨lblScratch, lblH j, hne_sj, ?_, Or.inl ⟨rfl, rfl⟩⟩
                  simp only [crossJoins, hs_lt_nG, ↓reduceDIte, List.mem_filterMap]
                  exact ⟨j, List.mem_finRange j, by simp [hex]⟩
              · have hu_lt : u < s.size := by omega
                have hne_u : r + u ≠ s'.size := by omega
                have hno : ¬ ∃ a b hne, _root_.SimpleGraph.LcwOp.join a b hne ∈ crossJoins s.size ∧
                    ((s'₁.label (r + u) = some a ∧ s'₁.label j.1 = some b) ∨
                     (s'₁.label (r + u) = some b ∧ s'₁.label j.1 = some a)) := by
                  rintro ⟨a, b, _, hmem, hpair⟩
                  simp only [crossJoins, hs_lt_nG, ↓reduceDIte, List.mem_filterMap] at hmem
                  rcases hmem with ⟨j', _, hif⟩
                  split_ifs at hif
                  obtain ⟨rfl, rfl⟩ := _root_.SimpleGraph.LcwOp.join.inj (Option.some.inj hif)
                  rcases hpair with ⟨hu_s, _⟩ | ⟨_, hj_s⟩
                  · exact hno_scratch (r + u) hne_u hu_s
                  · exact hno_scratch j.1 hj_ne hj_s
                rw [or_iff_left hno]
                exact hadjC u hu_lt j
  -- Apply `hsim` from `s = empty k` and `s' = run initOps`
  let sInit' := _root_.SimpleGraph.LcwState.run initOps
  have hsInit'_eq : sInit' = joinsH.foldl _root_.SimpleGraph.LcwState.step
      ((introH r le_rfl).foldl _root_.SimpleGraph.LcwState.step (.empty N)) := List.foldl_append
  have hsInit'_sz : sInit'.size = r := by
    rw [hsInit'_eq]
    exact hsz₁.trans hsz₀
  have hsInit'_lblH : ∀ j : Fin r, sInit'.label j.1 = some (lblH j) := by
    intro j
    rw [hsInit'_eq, hlbl₁ j.1, hlbl₀ j.1]
    simp [j.isLt]
  have hsInit'_lblG : ∀ u, sInit'.label (r + u) = none := by
    intro u
    rw [hsInit'_eq, hlbl₁ (r + u), hlbl₀ (r + u)]
    have : ¬ r + u < r := by omega
    simp [this]
  have hsInit'_adjH : ∀ i j : Fin r, sInit'.adj i.1 j.1 ↔ H.Adj (eW i) (eW j) := by
    intro i j
    rw [hsInit'_eq, hadj₁ i.1 j.1]
    have hli : ((introH r le_rfl).foldl _root_.SimpleGraph.LcwState.step (.empty N)).label i.1 =
        some (lblH i) := by rw [hlbl₀ i.1]; simp [i.isLt]
    have hlj : ((introH r le_rfl).foldl _root_.SimpleGraph.LcwState.step (.empty N)).label j.1 =
        some (lblH j) := by rw [hlbl₀ j.1]; simp [j.isLt]
    simp only [hadj₀ i.1 j.1, false_or, hli, hlj, Option.some.injEq]
    have lblH_inj : Injective lblH := fun x y h ↦
      Fin.ext (by have hv := congrArg Fin.val h; dsimp [lblH] at hv; omega)
    constructor
    · rintro ⟨a, b, _, hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [List.mem_filterMap] at hmem
        rcases hmem with ⟨⟨i', j'⟩, _, hif⟩
        split_ifs at hif with hc
        have hinj := _root_.SimpleGraph.LcwOp.join.inj (Option.some.inj hif)
        obtain ⟨rfl, rfl⟩ := lblH_inj hinj.1, lblH_inj hinj.2
        exact hc.2
      · rw [List.mem_filterMap] at hmem
        rcases hmem with ⟨⟨i', j'⟩, _, hif⟩
        split_ifs at hif with hc
        have hinj := _root_.SimpleGraph.LcwOp.join.inj (Option.some.inj hif)
        obtain ⟨rfl, rfl⟩ := lblH_inj hinj.2, lblH_inj hinj.1
        exact hc.2.symm
    · intro hadj
      have hne_ij : i ≠ j := fun h ↦ H.loopless.irrefl (eW i) (h ▸ hadj)
      refine ⟨lblH i, lblH j, lblH_inj.ne hne_ij, ?_, Or.inl ⟨rfl, rfl⟩⟩
      rw [List.mem_filterMap]
      refine ⟨(i, j), ?_, ?_⟩
      · simp [List.mem_flatMap]
      · simp [hne_ij, hadj]
  obtain ⟨hszF, hadjFH, hadjFG, hadjFC⟩ := hsim ops (.empty k) sInit'
    (_root_.SimpleGraph.LcwState.isWellFormed_empty k)
    (_root_.SimpleGraph.LcwState.isWellFormed_run initOps)
    rfl hsInit'_sz hsInit'_lblH (fun u ↦ by simp [hsInit'_lblG u]) hsInit'_adjH
    (fun _ _ h ↦ (Nat.not_lt_zero _ h).elim) (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
  dsimp [_root_.SimpleGraph.LcwState.empty] at hszF hadjFH hadjFG hadjFC
  let totalOps := initOps ++ transLcwOps k r crossJoins 0 ops
  have hrun_eq : _root_.SimpleGraph.LcwState.run totalOps =
      (transLcwOps k r crossJoins 0 ops).foldl _root_.SimpleGraph.LcwState.step sInit' :=
    List.foldl_append
  have htot_sz : (_root_.SimpleGraph.LcwState.run totalOps).size =
      r + (_root_.SimpleGraph.LcwState.run ops).size := hrun_eq ▸ hszF
  have htot_wf := _root_.SimpleGraph.LcwState.isWellFormed_run totalOps
  -- Build isomorphism `lcwGraph totalOps ≃g homoExtSimpleGraph H G' h'`
  let eqV : Fin (_root_.SimpleGraph.LcwState.run totalOps).size ≃ (U ⊕ W) :=
    (finCongr htot_sz).trans
      { toFun := fun x ↦
          if hlt : x.1 < r then .inr (eW ⟨x.1, hlt⟩)
          else .inl (isoG ⟨x.1 - r, by omega⟩)
        invFun := Sum.elim
          (fun u ↦ ⟨r + (isoG.symm u).1, by have := (isoG.symm u).isLt; omega⟩)
          (fun w ↦ ⟨(eW.symm w).1, by have := (eW.symm w).isLt; omega⟩)
        left_inv := fun x ↦ by
          dsimp only
          split_ifs with hlt
          · simp
          · apply Fin.ext; simp; omega
        right_inv := by
          rintro (u | w)
          · have hnl : ¬ r + (isoG.symm u).1 < r := by omega
            simp [hnl]
          · simp [(eW.symm w).isLt] }
  refine ⟨totalOps, ⟨eqV, ?_⟩⟩
  intro x y
  obtain ⟨s₁, rfl⟩ := eqV.symm.surjective x
  obtain ⟨s₂, rfl⟩ := eqV.symm.surjective y
  simp only [Equiv.apply_symm_apply, _root_.SimpleGraph.lcwGraph_adj]
  have hadj_tot : ∀ a b, (_root_.SimpleGraph.LcwState.run totalOps).adj a b ↔
      ((transLcwOps k r crossJoins 0 ops).foldl _root_.SimpleGraph.LcwState.step sInit').adj a b :=
    fun a b ↦ by rw [hrun_eq]
  have hsymm_tot : ∀ a b,
      ((transLcwOps k r crossJoins 0 ops).foldl _root_.SimpleGraph.LcwState.step sInit').adj a b ↔
      ((transLcwOps k r crossJoins 0 ops).foldl
        _root_.SimpleGraph.LcwState.step sInit').adj b a := by
    intro a b
    have hwf := hrun_eq ▸ htot_wf
    exact ⟨hwf.1.symm a b, hwf.1.symm b a⟩
  rcases s₁ with u₁ | w₁ <;> rcases s₂ with u₂ | w₂
  · change G'.Adj u₁ u₂ ↔ _
    rw [hadj_tot]
    have h1 := hadjFG (isoG.symm u₁).1 (isoG.symm u₂).1 (isoG.symm u₁).isLt (isoG.symm u₂).isLt
    simp only [eqV, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk,
      Sum.elim_inl, finCongr_symm_apply, Fin.val_cast]
    rw [h1, ← isoG.symm.map_adj_iff]
    rfl
  · change (∃ c, h' u₁ = some c ∧ H.Adj c w₂) ↔ _
    rw [hadj_tot]
    simp only [eqV, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr,
      finCongr_symm_apply, Fin.val_cast]
    have hc := hadjFC (isoG.symm u₁).1 (isoG.symm u₁).isLt (eW.symm w₂)
    simp only [Fin.eta, isoG.apply_symm_apply, eW.apply_symm_apply] at hc
    exact hc.symm
  · change (∃ c, h' u₂ = some c ∧ H.Adj c w₁) ↔ _
    rw [hadj_tot]
    simp only [eqV, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr,
      finCongr_symm_apply, Fin.val_cast]
    rw [hsymm_tot]
    have hc := hadjFC (isoG.symm u₂).1 (isoG.symm u₂).isLt (eW.symm w₁)
    simp only [Fin.eta, isoG.apply_symm_apply, eW.apply_symm_apply] at hc
    exact hc.symm
  · change H.Adj w₁ w₂ ↔ _
    rw [hadj_tot]
    simp only [eqV, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk, Sum.elim_inr,
      finCongr_symm_apply, Fin.val_cast]
    have hh := hadjFH (eW.symm w₁) (eW.symm w₂)
    simp only [eW.apply_symm_apply] at hh
    exact hh.symm

/-- **Sharp Linear Clique-Width Bound**: adding $\hat{H}$ and all precoloring neighborhood edges
increases linear clique-width by at most $|V(H)| + 1$ (`|V(H)|` dedicated labels for $\hat{H}$ plus
`1` scratch vertex-introduction label). -/
theorem homoExtSimpleGraph_linearCliqueWidth_le {U W : Type*} [Finite U] [Finite W]
    (H : _root_.SimpleGraph W) (G' : _root_.SimpleGraph U) (h' : U → Option W) :
    (homoExtSimpleGraph H G' h').linearCliqueWidth ≤
      G'.linearCliqueWidth + Nat.card W + 1 := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype W := Fintype.ofFinite W
  rw [_root_.SimpleGraph.linearCliqueWidth_le_iff]
  obtain ⟨ops, ⟨isoG⟩⟩ := _root_.SimpleGraph.hasLinearCliqueWidth_linearCliqueWidth G'
  exact homoExtSimpleGraph_hasLinearCliqueWidth H G' h'
    (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm).symm ops isoG

/-- **Theorem (`thm:homoextiffhomo`, linear clique-width bound)**: for every encoded instance
`inst : HomExtInst W`, the output `homoExtToHom eW H inst` satisfies
`cw(G) ≤ lcw(G) ≤ lcw(G') + |V(H)| + 1`. -/
theorem thm_homoextiffhomo_lcw {W : Type} {r : ℕ} (eW : W ≃ Fin r)
    (H : _root_.SimpleGraph W) [DecidableRel H.Adj] (inst : HomExtInst W) :
    (homoExtToHom eW H inst).induced.cliqueWidth ≤
      (homoExtToHom eW H inst).induced.linearCliqueWidth ∧
    (homoExtToHom eW H inst).induced.linearCliqueWidth ≤
      inst.graph.induced.linearCliqueWidth + r + 1 := by
  have : Finite W := Finite.of_equiv _ eW.symm
  have hr : Nat.card W = r := Nat.card_eq_of_equiv_fin eW
  refine ⟨_root_.SimpleGraph.cliqueWidth_le_linearCliqueWidth _, ?_⟩
  rw [(homoExtToHom_induced_iso eW H inst).linearCliqueWidth_eq, ← hr]
  exact homoExtSimpleGraph_linearCliqueWidth_le H inst.graph.induced inst.partialMap

private theorem homoExtSimpleGraph_hasCliqueWidth_mul {U W : Type*} {k r : ℕ}
    (H : _root_.SimpleGraph W) (G' : _root_.SimpleGraph U) (h' : U → Option W)
    (eW : W ≃ Fin r) (eG : _root_.SimpleGraph.CwExpr k) (isoG : eG.graph ≃g G') :
    (homoExtSimpleGraph H G' h').HasCliqueWidth ((r + 1) * k + r) := by
  classical
  let M := (r + 1) * k + r
  let pairLbl (t : Fin (r + 1)) (l : Fin k) : Fin M :=
    ⟨t.1 * k + l.1, by
      have ht : t.1 ≤ r := Nat.le_of_lt_succ t.isLt
      have hl : l.1 < k := l.isLt
      have hmul : t.1 * k + l.1 < (r + 1) * k := by
        calc t.1 * k + l.1 < t.1 * k + k := Nat.add_lt_add_left hl _
          _ = (t.1 + 1) * k := by ring
          _ ≤ (r + 1) * k := Nat.mul_le_mul_right k (by omega)
      omega⟩
  have hpair_inj : ∀ {t₁ t₂ : Fin (r + 1)} {l₁ l₂ : Fin k},
      pairLbl t₁ l₁ = pairLbl t₂ l₂ ↔ t₁ = t₂ ∧ l₁ = l₂ := by
    intro t₁ t₂ l₁ l₂
    constructor
    · intro h
      have hv := congrArg Fin.val h
      dsimp [pairLbl] at hv
      have hk_pos : 0 < k := l₁.pos
      have ht : t₁.1 = t₂.1 := by
        have h1 : (t₁.1 * k + l₁.1) / k = t₁.1 := by
          rw [mul_comm t₁.1 k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt l₁.isLt, add_zero]
        have h2 : (t₂.1 * k + l₂.1) / k = t₂.1 := by
          rw [mul_comm t₂.1 k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt l₂.isLt, add_zero]
        rw [← h1, hv, h2]
      exact ⟨Fin.ext ht, Fin.ext (by rw [ht] at hv; omega)⟩
    · rintro ⟨rfl, rfl⟩; rfl
  let inrLbl (j : Fin r) : Fin M := ⟨(r + 1) * k + j.1, by omega⟩
  have hinr_inj : Injective inrLbl := fun i j h ↦
    Fin.ext (by have hv := congrArg Fin.val h; dsimp [inrLbl] at hv; omega)
  have hdisj_lbl : ∀ t l j, pairLbl t l ≠ inrLbl j := fun t l j h ↦ by
    have hv := congrArg Fin.val h; dsimp [pairLbl, inrLbl] at hv
    have hmul : t.1 * k + l.1 < (r + 1) * k := by
      calc t.1 * k + l.1 < t.1 * k + k := Nat.add_lt_add_left l.isLt _
        _ = (t.1 + 1) * k := by ring
        _ ≤ (r + 1) * k := Nat.mul_le_mul_right k (by omega)
    omega
  -- Helper applying a list of label-pair joins to any `CwExpr M` without changing `Vertex`
  let applyJoins : List {p : Fin M × Fin M // p.1 ≠ p.2} →
      _root_.SimpleGraph.CwExpr M → _root_.SimpleGraph.CwExpr M :=
    fun ps e₀ ↦ ps.foldl (fun acc p ↦ .join p.1.1 p.1.2 p.2 acc) e₀
  have happlyJoins : ∀ (ps : List {p : Fin M × Fin M // p.1 ≠ p.2})
      (e₀ : _root_.SimpleGraph.CwExpr M),
      ∃ eqV : (applyJoins ps e₀).Vertex ≃ e₀.Vertex,
        (∀ x, (applyJoins ps e₀).label x = e₀.label (eqV x)) ∧
        (∀ x y, (applyJoins ps e₀).graph.Adj x y ↔
          e₀.graph.Adj (eqV x) (eqV y) ∨
          ∃ p ∈ ps,
            (e₀.label (eqV x) = p.1.1 ∧ e₀.label (eqV y) = p.1.2) ∨
            (e₀.label (eqV x) = p.1.2 ∧ e₀.label (eqV y) = p.1.1)) := by
    intro ps
    induction ps with
    | nil =>
        intro e₀
        exact ⟨Equiv.refl _, fun _ ↦ rfl,
          fun _ _ ↦ ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, hm, _⟩ ↦ nomatch hm⟩⟩
    | cons p tl ih =>
        intro e₀
        obtain ⟨eqV, hlbl, hadj⟩ := ih (.join p.1.1 p.1.2 p.2 e₀)
        refine ⟨eqV, fun x ↦ hlbl x, fun x y ↦ ?_⟩
        change (applyJoins tl (.join p.1.1 p.1.2 p.2 e₀)).graph.Adj x y ↔ _
        rw [hadj x y]
        simp only [_root_.SimpleGraph.CwExpr.graph_join_adj, _root_.SimpleGraph.CwExpr.label_join,
          List.mem_cons, exists_eq_or_imp]
        exact or_assoc
  let applyRelabels : List {p : Fin M × Fin M // p.1 ≠ p.2} →
      _root_.SimpleGraph.CwExpr M → _root_.SimpleGraph.CwExpr M :=
    fun ps e₀ ↦ ps.foldl (fun acc p ↦ .relabel p.1.1 p.1.2 p.2 acc) e₀
  have happlyRelabels : ∀ (ps : List {p : Fin M × Fin M // p.1 ≠ p.2})
      (hdst_disj : ∀ p₁ ∈ ps, ∀ p₂ ∈ ps, p₁.1.2 ≠ p₂.1.1)
      (hsrc_nodup : (ps.map fun p ↦ p.1.1).Nodup)
      (e₀ : _root_.SimpleGraph.CwExpr M),
      ∃ eqV : (applyRelabels ps e₀).Vertex ≃ e₀.Vertex,
        (∀ x y, (applyRelabels ps e₀).graph.Adj x y ↔ e₀.graph.Adj (eqV x) (eqV y)) ∧
        (∀ x, (applyRelabels ps e₀).label x =
          match ps.find? (fun p ↦ e₀.label (eqV x) == p.1.1) with
          | some p => p.1.2
          | none => e₀.label (eqV x)) := by
    intro ps
    induction ps with
    | nil =>
        intro _ _ e₀
        exact ⟨Equiv.refl _, fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩
    | cons p tl ih =>
        intro hdisj hnd e₀
        rw [List.map_cons, List.nodup_cons] at hnd
        obtain ⟨eqV, hadj, hlbl⟩ := ih
          (fun p₁ h₁ p₂ h₂ ↦ hdisj p₁ (List.mem_cons_of_mem _ h₁) p₂ (List.mem_cons_of_mem _ h₂))
          hnd.2 (.relabel p.1.1 p.1.2 p.2 e₀)
        refine ⟨eqV, fun x y ↦ hadj x y, fun x ↦ ?_⟩
        change (applyRelabels tl (.relabel p.1.1 p.1.2 p.2 e₀)).label x =
          match (p :: tl).find? (fun q ↦ e₀.label (eqV x) == q.1.1) with
          | some q => q.1.2
          | none => e₀.label (eqV x)
        rw [hlbl x, List.find?_cons]
        simp only [_root_.SimpleGraph.CwExpr.label_relabel]
        by_cases heq : e₀.label (eqV x) = p.1.1
        · have hnone : tl.find? (fun q ↦ p.1.2 == q.1.1) = none := by
            rw [List.find?_eq_none]
            intro q hq
            rw [Bool.not_eq_true]
            exact beq_false_of_ne (hdisj p List.mem_cons_self q (List.mem_cons_of_mem _ hq))
          simp only [heq, ↓reduceIte, beq_self_eq_true, hnone]
        · have hbeq : (e₀.label (eqV x) == p.1.1) = false := beq_false_of_ne heq
          simp only [heq, ↓reduceIte, hbeq]
  -- Lift `e : CwExpr k` along `tag : e.Vertex → Fin (r + 1)`
  have hlift : ∀ (e : _root_.SimpleGraph.CwExpr k) (tag : e.Vertex → Fin (r + 1)),
      ∃ e' : _root_.SimpleGraph.CwExpr M, ∃ eqV : e'.Vertex ≃ e.Vertex,
        (∀ x y, e'.graph.Adj x y ↔ e.graph.Adj (eqV x) (eqV y)) ∧
        (∀ x, e'.label x = pairLbl (tag (eqV x)) (e.label (eqV x))) := by
    intro e
    induction e with
    | empty =>
        intro _
        exact ⟨.empty, Equiv.refl _, fun x ↦ x.elim, fun x ↦ x.elim⟩
    | vertex l =>
        intro tag
        exact ⟨.vertex (pairLbl (tag ()) l), Equiv.refl _, fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩
    | union e₁ e₂ ih₁ ih₂ =>
        intro tag
        obtain ⟨e'₁, eq₁, ha₁, hl₁⟩ := ih₁ (fun x ↦ tag (.inl x))
        obtain ⟨e'₂, eq₂, ha₂, hl₂⟩ := ih₂ (fun y ↦ tag (.inr y))
        refine ⟨.union e'₁ e'₂, eq₁.sumCongr eq₂, ?_, ?_⟩
        · rintro (x | x) (y | y)
          · exact ha₁ x y
          · exact Iff.rfl
          · exact Iff.rfl
          · exact ha₂ x y
        · rintro (x | y)
          · exact hl₁ x
          · exact hl₂ y
    | join s d hne e₀ ih =>
        intro tag
        obtain ⟨e'₀, eq₀, ha₀, hl₀⟩ := ih tag
        let ps : List {p : Fin M × Fin M // p.1 ≠ p.2} :=
          (List.finRange (r + 1)).flatMap fun t₁ ↦
            (List.finRange (r + 1)).map fun t₂ ↦
              ⟨(pairLbl t₁ s, pairLbl t₂ d), fun heq ↦ hne (hpair_inj.mp heq).2⟩
        obtain ⟨eqJ, hlJ, haJ⟩ := happlyJoins ps e'₀
        refine ⟨applyJoins ps e'₀, eqJ.trans eq₀, fun x y ↦ ?_, fun x ↦ ?_⟩
        · rw [haJ x y]
          simp only [Equiv.trans_apply, ha₀ (eqJ x) (eqJ y), hl₀ (eqJ x), hl₀ (eqJ y),
            _root_.SimpleGraph.CwExpr.graph_join_adj]
          refine or_congr_right ⟨?_, ?_⟩
          · rintro ⟨p, hp, hmatch⟩
            simp only [ps, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hp
            obtain ⟨t₁, t₂, rfl⟩ := hp
            simp only [hpair_inj] at hmatch
            rcases hmatch with ⟨⟨_, hs⟩, ⟨_, hd⟩⟩ | ⟨⟨_, hd⟩, ⟨_, hs⟩⟩
            · exact Or.inl ⟨hs, hd⟩
            · exact Or.inr ⟨hd, hs⟩
          · rintro (⟨hs, hd⟩ | ⟨hd, hs⟩)
            · refine ⟨⟨(pairLbl (tag (eq₀ (eqJ x))) s, pairLbl (tag (eq₀ (eqJ y))) d),
                fun heq ↦ hne (hpair_inj.mp heq).2⟩, ?_, Or.inl ⟨by rw [hs], by rw [hd]⟩⟩
              simp only [ps, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
              exact ⟨_, _, rfl⟩
            · refine ⟨⟨(pairLbl (tag (eq₀ (eqJ y))) s, pairLbl (tag (eq₀ (eqJ x))) d),
                fun heq ↦ hne (hpair_inj.mp heq).2⟩, ?_, Or.inr ⟨by rw [hd], by rw [hs]⟩⟩
              simp only [ps, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
              exact ⟨_, _, rfl⟩
        · rw [hlJ x, Equiv.trans_apply, hl₀ (eqJ x)]
          rfl
    | relabel s d hne e₀ ih =>
        intro tag
        obtain ⟨e'₀, eq₀, ha₀, hl₀⟩ := ih tag
        let ps : List {p : Fin M × Fin M // p.1 ≠ p.2} :=
          (List.finRange (r + 1)).map fun t ↦
            ⟨(pairLbl t s, pairLbl t d), fun heq ↦ hne (hpair_inj.mp heq).2⟩
        have hdisj : ∀ p₁ ∈ ps, ∀ p₂ ∈ ps, p₁.1.2 ≠ p₂.1.1 := by
          intro p₁ hp₁ p₂ hp₂ heq
          simp only [ps, List.mem_map, List.mem_finRange, true_and] at hp₁ hp₂
          obtain ⟨t₁, rfl⟩ := hp₁; obtain ⟨t₂, rfl⟩ := hp₂
          exact hne (hpair_inj.mp heq).2.symm
        have hnd : (ps.map fun p ↦ p.1.1).Nodup := by
          simp only [ps, List.map_map]
          exact (List.nodup_finRange (r + 1)).map fun t₁ t₂ heq ↦ (hpair_inj.mp heq).1
        obtain ⟨eqR, haR, hlR⟩ := happlyRelabels ps hdisj hnd e'₀
        refine ⟨applyRelabels ps e'₀, eqR.trans eq₀, fun x y ↦ ?_, fun x ↦ ?_⟩
        · rw [haR x y, Equiv.trans_apply, Equiv.trans_apply, ha₀]
          rfl
        · rw [hlR x, Equiv.trans_apply, hl₀ (eqR x), _root_.SimpleGraph.CwExpr.label_relabel]
          by_cases hls : e₀.label (eq₀ (eqR x)) = s
          · rw [hls]
            simp only [↓reduceIte]
            have hmem : (⟨(pairLbl (tag (eq₀ (eqR x))) s, pairLbl (tag (eq₀ (eqR x))) d),
                fun heq ↦ hne (hpair_inj.mp heq).2⟩ : {p : Fin M × Fin M // p.1 ≠ p.2}) ∈ ps := by
              simp only [ps, List.mem_map, List.mem_finRange, true_and]
              exact ⟨_, rfl⟩
            rcases hf : ps.find? (fun p ↦ pairLbl (tag (eq₀ (eqR x))) s == p.1.1) with _ | q
            · exfalso
              exact List.find?_eq_none.mp hf _ hmem (beq_self_eq_true _)
            · have find_pred : ∀ {α} (f : α → Bool) (l : List α) {r : α},
                  l.find? f = some r → f r = true := by
                intro α f l
                induction l with
                | nil => intro _ h; cases h
                | cons hd tl ihl =>
                    intro r h
                    rw [List.find?_cons] at h
                    cases hhd : f hd
                    · rw [hhd] at h; exact ihl h
                    · rw [hhd] at h; cases h; exact hhd
              have hq_bool : (pairLbl (tag (eq₀ (eqR x))) s == q.1.1) = true :=
                find_pred _ ps hf
              have hq : pairLbl (tag (eq₀ (eqR x))) s = q.1.1 := beq_iff_eq.mp hq_bool
              have hq_mem := List.mem_of_find?_eq_some hf
              simp only [ps, List.mem_map, List.mem_finRange, true_and] at hq_mem
              obtain ⟨tq, rfl⟩ := hq_mem
              have ht_eq : tag (eq₀ (eqR x)) = tq := (hpair_inj.mp hq).1
              rw [ht_eq] at hf ⊢
              rw [hf]
          · simp only [hls, ↓reduceIte]
            have hnone : ps.find? (fun p ↦
                pairLbl (tag (eq₀ (eqR x))) (e₀.label (eq₀ (eqR x))) == p.1.1) = none := by
              rw [List.find?_eq_none]
              intro q hq
              simp only [ps, List.mem_map, List.mem_finRange, true_and] at hq
              obtain ⟨tq, rfl⟩ := hq
              simp [hpair_inj, hls]
            rw [hnone]
  -- Build expression for `H` on labels `inrLbl 0 .. inrLbl (r - 1)`
  have hexprH : ∃ eH : _root_.SimpleGraph.CwExpr M, ∃ eqH : eH.Vertex ≃ W,
      (∀ w₁ w₂, eH.graph.Adj w₁ w₂ ↔ H.Adj (eqH w₁) (eqH w₂)) ∧
      (∀ w, eH.label w = inrLbl (eW (eqH w))) := by
    have hverts : ∀ (m : ℕ) (hm : m ≤ r),
        ∃ em : _root_.SimpleGraph.CwExpr M, ∃ eqm : em.Vertex ≃ Fin m,
          (∀ x y, ¬ em.graph.Adj x y) ∧
          (∀ x, em.label x = inrLbl ⟨(eqm x).1, by have := (eqm x).isLt; omega⟩) := by
      intro m
      induction m with
      | zero =>
          intro _
          exact ⟨.empty, Equiv.equivOfIsEmpty Empty (Fin 0), fun x ↦ x.elim, fun x ↦ x.elim⟩
      | succ m ih =>
          intro hm
          obtain ⟨em, eqm, ham, hlm⟩ := ih (by omega)
          let eqS : (em.Vertex ⊕ Unit) ≃ Fin (m + 1) :=
            { toFun := Sum.elim (fun x ↦ (eqm x).castSucc) (fun _ ↦ Fin.last m)
              invFun := Fin.lastCases (.inr ()) (fun i ↦ .inl (eqm.symm i))
              left_inv := by
                rintro (x | ⟨⟩)
                · simp
                · simp
              right_inv := fun i ↦ by
                induction i using Fin.lastCases with
                | last => simp
                | cast j => simp }
          refine ⟨.union em (.vertex (inrLbl ⟨m, hm⟩)), eqS, ?_, ?_⟩
          · rintro (x | ⟨⟩) (y | ⟨⟩)
            · exact ham x y
            · exact id
            · exact id
            · exact id
          · rintro (x | ⟨⟩)
            · change em.label x = _
              rw [hlm x]; rfl
            · rfl
    obtain ⟨e₀, eq₀, ha₀, hl₀⟩ := hverts r le_rfl
    let psH : List {p : Fin M × Fin M // p.1 ≠ p.2} :=
      ((List.finRange r).flatMap fun i ↦ (List.finRange r).map fun j ↦ (i, j)).filterMap fun p ↦
        if h : p.1 ≠ p.2 ∧ H.Adj (eW.symm p.1) (eW.symm p.2) then
          some ⟨(inrLbl p.1, inrLbl p.2), hinr_inj.ne h.1⟩
        else none
    obtain ⟨eqJ, hlJ, haJ⟩ := happlyJoins psH e₀
    refine ⟨applyJoins psH e₀, (eqJ.trans eq₀).trans eW.symm, fun x y ↦ ?_, fun x ↦ ?_⟩
    · rw [haJ x y]
      simp only [ha₀ (eqJ x) (eqJ y), false_or, hl₀ (eqJ x), hl₀ (eqJ y), Fin.eta,
        Equiv.trans_apply]
      constructor
      · rintro ⟨p, hp, hmatch⟩
        rw [List.mem_filterMap] at hp
        rcases hp with ⟨⟨i, j⟩, _, hif⟩
        split_ifs at hif with hc
        have hp_eq := Subtype.ext_iff.mp (Option.some.inj hif)
        rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← hp_eq] at h1 h2
          rw [hinr_inj h1, hinr_inj h2]; exact hc.2
        · rw [← hp_eq] at h1 h2
          rw [hinr_inj h2, hinr_inj h1]; exact hc.2.symm
      · intro hadj
        have hne : eq₀ (eqJ x) ≠ eq₀ (eqJ y) := fun h ↦
          H.loopless.irrefl (eW.symm (eq₀ (eqJ x))) (by rw [← h] at hadj; exact hadj)
        refine ⟨⟨(inrLbl (eq₀ (eqJ x)), inrLbl (eq₀ (eqJ y))), hinr_inj.ne hne⟩, ?_,
          Or.inl ⟨rfl, rfl⟩⟩
        rw [List.mem_filterMap]
        exact ⟨(eq₀ (eqJ x), eq₀ (eqJ y)), by simp [List.mem_flatMap], by simp [hne, hadj]⟩
    · rw [hlJ x, hl₀ (eqJ x)]
      simp [Equiv.trans_apply]
  -- Combine `lift eG` and `eH` with cross-joins
  let tagG : eG.Vertex → Fin (r + 1) := fun x ↦
    match h' (isoG x) with
    | none => 0
    | some c => (eW c).succ
  obtain ⟨eG', eqG', haG', hlG'⟩ := hlift eG tagG
  obtain ⟨eH, eqH, haH, hlH⟩ := hexprH
  let crossPs : List {p : Fin M × Fin M // p.1 ≠ p.2} :=
    (List.finRange r).flatMap fun cIdx ↦
      (List.finRange k).flatMap fun l ↦
        (List.finRange r).filterMap fun j ↦
          if decide (H.Adj (eW.symm cIdx) (eW.symm j)) then
            some ⟨(pairLbl cIdx.succ l, inrLbl j), hdisj_lbl cIdx.succ l j⟩
          else none
  let eTot := applyJoins crossPs (.union eG' eH)
  obtain ⟨eqC, _, haC⟩ := happlyJoins crossPs (.union eG' eH)
  let finalEq : eTot.Vertex ≃ (U ⊕ W) :=
    eqC.trans ((eqG'.trans isoG.toEquiv).sumCongr eqH)
  refine ⟨eTot, ⟨finalEq, ?_⟩⟩
  intro x y
  obtain ⟨s₁, rfl⟩ := finalEq.symm.surjective x
  obtain ⟨s₂, rfl⟩ := finalEq.symm.surjective y
  simp only [Equiv.apply_symm_apply]
  rw [haC]
  simp only [finalEq, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.apply_symm_apply]
  rcases s₁ with u₁ | w₁ <;> rcases s₂ with u₂ | w₂
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_trans_apply,
      _root_.SimpleGraph.CwExpr.graph_union, _root_.SimpleGraph.sum_adj_inl,
      _root_.SimpleGraph.CwExpr.label_union_inl, haG', Equiv.apply_symm_apply]
    change G'.Adj u₁ u₂ ↔ _
    rw [← isoG.symm.map_adj_iff]
    refine (or_iff_left ?_).symm
    rintro ⟨p, hp, ⟨_, h2⟩ | ⟨h1, _⟩⟩
    · simp only [crossPs, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_filterMap] at hp
      rcases hp with ⟨cIdx, l, j, hif⟩
      split_ifs at hif
      have hp_eq := Subtype.ext_iff.mp (Option.some.inj hif)
      rw [← hp_eq, hlG'] at h2
      exact hdisj_lbl _ _ j h2
    · simp only [crossPs, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_filterMap] at hp
      rcases hp with ⟨cIdx, l, j, hif⟩
      split_ifs at hif
      have hp_eq := Subtype.ext_iff.mp (Option.some.inj hif)
      rw [← hp_eq, hlG'] at h1
      exact hdisj_lbl _ _ j h1
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.symm_trans_apply,
      _root_.SimpleGraph.CwExpr.graph_union, _root_.SimpleGraph.CwExpr.label_union_inl,
      _root_.SimpleGraph.CwExpr.label_union_inr, hlG', hlH, Equiv.apply_symm_apply]
    refine Iff.trans ?_ (or_iff_right (by simp)).symm
    change (∃ c, h' u₁ = some c ∧ H.Adj c w₂) ↔ _
    constructor
    · rintro ⟨c, hu₁, hadj⟩
      have htag : tagG (isoG.toEquiv.symm u₁) = (eW c).succ := by
        dsimp [tagG]
        change (match h' (isoG.toEquiv (isoG.toEquiv.symm u₁)) with
          | none => 0 | some c => (eW c).succ) = (eW c).succ
        rw [isoG.toEquiv.apply_symm_apply, hu₁]
      refine ⟨⟨(pairLbl (eW c).succ (eG.label (isoG.toEquiv.symm u₁)), inrLbl (eW w₂)),
        hdisj_lbl _ _ _⟩, ?_, Or.inl ⟨by rw [htag], rfl⟩⟩
      simp only [crossPs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
      exact ⟨eW c, eG.label (isoG.toEquiv.symm u₁), eW w₂, by simp [hadj]⟩
    · rintro ⟨p, hp, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
      · simp only [crossPs, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_filterMap] at hp
        rcases hp with ⟨cIdx, l, j, hif⟩
        split_ifs at hif with hc
        have hp_eq := Subtype.ext_iff.mp (Option.some.inj hif)
        rw [← hp_eq] at h1 h2
        have htag := (hpair_inj.mp h1).1
        have hj := hinr_inj h2
        change (match h' (isoG.toEquiv (isoG.toEquiv.symm u₁)) with
          | none => 0 | some c => (eW c).succ) = cIdx.succ at htag
        rw [isoG.toEquiv.apply_symm_apply] at htag
        rcases hpre : h' u₁ with _ | c
        · rw [hpre] at htag
          exact (Fin.succ_ne_zero cIdx htag.symm).elim
        · simp only [hpre, Fin.succ_inj] at htag
          refine ⟨c, rfl, ?_⟩
          have hadj := of_decide_eq_true hc
          rwa [← htag, ← hj, eW.symm_apply_apply, eW.symm_apply_apply] at hadj
      · simp only [crossPs, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_filterMap] at hp
        rcases hp with ⟨cIdx, l, j, hif⟩
        split_ifs at hif
        have hp_eq := Subtype.ext_iff.mp (Option.some.inj hif)
        rw [← hp_eq] at h1
        exact (hdisj_lbl _ _ j h1).elim
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.symm_trans_apply,
      _root_.SimpleGraph.CwExpr.graph_union, _root_.SimpleGraph.CwExpr.label_union_inl,
      _root_.SimpleGraph.CwExpr.label_union_inr, hlG', hlH, Equiv.apply_symm_apply]
    refine Iff.trans ?_ (or_iff_right (by simp)).symm
    change (∃ c, h' u₂ = some c ∧ H.Adj c w₁) ↔ _
    constructor
    · rintro ⟨c, hu₂, hadj⟩
      have htag : tagG (isoG.toEquiv.symm u₂) = (eW c).succ := by
        dsimp [tagG]
        change (match h' (isoG.toEquiv (isoG.toEquiv.symm u₂)) with
          | none => 0 | some c => (eW c).succ) = (eW c).succ
        rw [isoG.toEquiv.apply_symm_apply, hu₂]
      refine ⟨⟨(pairLbl (eW c).succ (eG.label (isoG.toEquiv.symm u₂)), inrLbl (eW w₁)),
        hdisj_lbl _ _ _⟩, ?_, Or.inr ⟨rfl, by rw [htag]⟩⟩
      simp only [crossPs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
      exact ⟨eW c, eG.label (isoG.toEquiv.symm u₂), eW w₁, by simp [hadj]⟩
    · rintro ⟨p, hp, ⟨h1, _⟩ | ⟨h1, h2⟩⟩
      · simp only [crossPs, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_filterMap] at hp
        rcases hp with ⟨cIdx, l, j, hif⟩
        split_ifs at hif
        have hp_eq := Subtype.ext_iff.mp (Option.some.inj hif)
        rw [← hp_eq] at h1
        exact (hdisj_lbl _ _ _ h1.symm).elim
      · simp only [crossPs, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_filterMap] at hp
        rcases hp with ⟨cIdx, l, j, hif⟩
        split_ifs at hif with hc
        have hp_eq := Subtype.ext_iff.mp (Option.some.inj hif)
        rw [← hp_eq] at h1 h2
        have htag := (hpair_inj.mp h2).1
        have hj := hinr_inj h1
        change (match h' (isoG.toEquiv (isoG.toEquiv.symm u₂)) with
          | none => 0 | some c => (eW c).succ) = cIdx.succ at htag
        rw [isoG.toEquiv.apply_symm_apply] at htag
        rcases hpre : h' u₂ with _ | c
        · rw [hpre] at htag
          exact (Fin.succ_ne_zero cIdx htag.symm).elim
        · simp only [hpre, Fin.succ_inj] at htag
          refine ⟨c, rfl, ?_⟩
          have hadj := of_decide_eq_true hc
          rwa [← htag, ← hj, eW.symm_apply_apply, eW.symm_apply_apply] at hadj
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, _root_.SimpleGraph.CwExpr.graph_union,
      _root_.SimpleGraph.sum_adj_inr, _root_.SimpleGraph.CwExpr.label_union_inr,
      haH, hlH, Equiv.apply_symm_apply]
    change H.Adj w₁ w₂ ↔ _
    refine (or_iff_left ?_).symm
    rintro ⟨p, hp, ⟨h1, _⟩ | ⟨_, h2⟩⟩
    · simp only [crossPs, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_filterMap] at hp
      rcases hp with ⟨cIdx, l, j, hif⟩
      split_ifs at hif
      have hp_eq := Subtype.ext_iff.mp (Option.some.inj hif)
      rw [← hp_eq] at h1
      exact hdisj_lbl _ _ _ h1.symm
    · simp only [crossPs, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_filterMap] at hp
      rcases hp with ⟨cIdx, l, j, hif⟩
      split_ifs at hif
      have hp_eq := Subtype.ext_iff.mp (Option.some.inj hif)
      rw [← hp_eq] at h2
      exact hdisj_lbl _ _ _ h2.symm

/-- **Multiplicative Tree Clique-Width Bound**: on arbitrary input graphs (without linear
clique-width assumptions), blowing up each label of `G'` by the `|V(H)| + 1` possible `Option W`
precoloring values bounds the tree clique-width of `homoExtSimpleGraph H G' h'` by
`(|V(H)| + 1) * G'.cliqueWidth + |V(H)|`. -/
theorem homoExtSimpleGraph_cliqueWidth_le_mul {U W : Type*} [Finite U] [Finite W]
    (H : _root_.SimpleGraph W) (G' : _root_.SimpleGraph U) (h' : U → Option W) :
    (homoExtSimpleGraph H G' h').cliqueWidth ≤
      (Nat.card W + 1) * G'.cliqueWidth + Nat.card W := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype W := Fintype.ofFinite W
  rw [_root_.SimpleGraph.cliqueWidth_le_iff]
  obtain ⟨eG, ⟨isoG⟩⟩ := _root_.SimpleGraph.hasCliqueWidth_cliqueWidth G'
  exact homoExtSimpleGraph_hasCliqueWidth_mul H G' h'
    (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm) eG isoG

/-- **Theorem (`thm:homoextiffhomo`, general tree clique-width bound)**: on arbitrary encoded
instances `inst : HomExtInst W`, `(homoExtToHom eW H inst).induced.cliqueWidth ≤
(r + 1) * inst.graph.induced.cliqueWidth + r`. -/
theorem thm_homoextiffhomo_cw_mul {W : Type} {r : ℕ} (eW : W ≃ Fin r)
    (H : _root_.SimpleGraph W) [DecidableRel H.Adj] (inst : HomExtInst W) :
    (homoExtToHom eW H inst).induced.cliqueWidth ≤
      (r + 1) * inst.graph.induced.cliqueWidth + r := by
  have : Finite W := Finite.of_equiv _ eW.symm
  have hr : Nat.card W = r := Nat.card_eq_of_equiv_fin eW
  have hiso := homoExtToHom_induced_iso eW H inst
  have heq : (homoExtToHom eW H inst).induced.cliqueWidth =
      (homoExtSimpleGraph H inst.graph.induced inst.partialMap).cliqueWidth := by
    apply le_antisymm <;> rw [_root_.SimpleGraph.cliqueWidth_le_iff]
    · exact (hiso.hasCliqueWidth_iff _).mpr (_root_.SimpleGraph.hasCliqueWidth_cliqueWidth _)
    · exact (hiso.hasCliqueWidth_iff _).mp (_root_.SimpleGraph.hasCliqueWidth_cliqueWidth _)
  rw [heq, ← hr]
  exact homoExtSimpleGraph_cliqueWidth_le_mul H inst.graph.induced inst.partialMap

end Papers.arxiv_2210_06845
