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

public import Papers.arxiv_2210_06845.HomoExt

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Formalization Note Witness on Tree Clique-Width in `thm:homoextiffhomo`

In `thm:homoextiffhomo` (`main-homocliquewidth.tex:556, 581-586`), the proof sketches modifying a
tree clique-width expression $\sigma$ of $G'$ by introducing each vertex of $G'$ together with edges
to its precoloring neighbors in $\hat{H}$. In a general binary `.union e₁ e₂` tree (as opposed to a
linear clique-width expression, where `thm_homoextiffhomo_lcw` gives the additive bound
$\mathrm{cw}(G) \le \mathrm{lcw}(G) \le \mathrm{lcw}(G') + |V(H)| + 1$ used in
`thm:lower-bound-homo`), `.join` operations above `.union e₁ e₂` act simultaneously on both
branches, so vertices of $G'$ with distinct precolorings cannot share a label across pending joins
(compare the general bound $\mathrm{cw}(G) \le (|V(H)| + 1) \cdot \mathrm{cw}(G') + |V(H)|$ of
`thm_homoextiffhomo_cw_mul`).

This module constructs under standard Lean axioms a concrete cograph
$G' = \bowtie_{b \in \mathrm{Fin}\ 30} (2 K_2)$ ($\mathrm{cw}(G') \le 2$) and a precoloring $h'$
into the non-trivial core $K_3$ ($|V(K_3)| = 3$) whose constructed graph
$G = \mathrm{homoExtSimpleGraph}\ K_3\ G'\ h'$ satisfies $\neg G.\mathrm{HasCliqueWidth}\ 5$, hence
$\mathrm{cw}(G) \ge 6 > 5 \ge \mathrm{cw}(G') + |V(K_3)|$ (`not_homoExt_cw_le_cw_add_card`).
-/

public section

open Function PaperLib PaperLib.SimpleGraph Set

namespace Papers.arxiv_2210_06845

/-- Complete join of `M` disjoint copies of $2 K_2$ (`(0 ~ 1)` and `(2 ~ 3)` in each `Fin 4`
block). -/
@[expose]
def cographBlocks (M : ℕ) : _root_.SimpleGraph (Fin M × Fin 4) where
  Adj u v := u.1 ≠ v.1 ∨ (u.1 = v.1 ∧ u.2.1 / 2 = v.2.1 / 2 ∧ u.2 ≠ v.2)
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm)
    (fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h1.symm, h2.symm, h3.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ h1 rfl) (fun ⟨_, _, h3⟩ ↦ h3 rfl)⟩

/-- Precoloring on `Fin M × Fin 4` into `Fin 3` ($K_3$): `(b, 0) ↦ none`, `(b, 1) ↦ some 0`,
`(b, 2) ↦ some 1`, `(b, 3) ↦ some 2`. -/
@[expose]
def blockPrecolor {M : ℕ} (u : Fin M × Fin 4) : Option (Fin 3) :=
  match u.2 with
  | ⟨0, _⟩ => none
  | ⟨1, _⟩ => some 0
  | ⟨2, _⟩ => some 1
  | ⟨3, _⟩ => some 2

private def eq4Unit : ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ≃ Fin 4 where
  toFun
    | .inl (.inl ()) => 0
    | .inl (.inr ()) => 1
    | .inr (.inl ()) => 2
    | .inr (.inr ()) => 3
  invFun
    | ⟨0, _⟩ => .inl (.inl ())
    | ⟨1, _⟩ => .inl (.inr ())
    | ⟨2, _⟩ => .inr (.inl ())
    | ⟨3, _⟩ => .inr (.inr ())
  left_inv := by rintro ((⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩)) <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Every `cographBlocks M` has clique-width at most `2`. -/
theorem cographBlocks_cliqueWidth_le_two (M : ℕ) : (cographBlocks M).cliqueWidth ≤ 2 := by
  rw [_root_.SimpleGraph.cliqueWidth_le_iff]
  let eK2 : _root_.SimpleGraph.CwExpr 2 :=
    .relabel 1 0 (by decide) (.join 0 1 (by decide) (.union (.vertex 0) (.vertex 1)))
  let e2K2 : _root_.SimpleGraph.CwExpr 2 := .union eK2 eK2
  have hlbl4 : ∀ x : e2K2.Vertex, e2K2.label x = 0 := by
    rintro ((⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩)) <;> rfl
  have hadj4 : ∀ x y : e2K2.Vertex,
      e2K2.graph.Adj x y ↔ (eq4Unit x).1 / 2 = (eq4Unit y).1 / 2 ∧ eq4Unit x ≠ eq4Unit y := by
    rintro ((⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩)) ((⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩)) <;>
      (dsimp [e2K2, eK2, eq4Unit, _root_.SimpleGraph.CwExpr.graph,
        _root_.SimpleGraph.CwExpr.adjRel, _root_.SimpleGraph.CwExpr.label]; decide)
  have hind : ∀ m : ℕ, ∃ em : _root_.SimpleGraph.CwExpr 2,
      ∃ eqm : em.Vertex ≃ Fin m × Fin 4,
        (∀ x, em.label x = 0) ∧
        (∀ x y, em.graph.Adj x y ↔ (cographBlocks m).Adj (eqm x) (eqm y)) := by
    intro m
    induction m with
    | zero =>
        exact ⟨.empty,
          ⟨fun x ↦ x.elim, fun p ↦ p.1.elim0, fun x ↦ x.elim, fun p ↦ p.1.elim0⟩,
          fun x ↦ x.elim, fun x ↦ x.elim⟩
    | succ m ih =>
        obtain ⟨em, eqm, hlm, ham⟩ := ih
        let eNext : _root_.SimpleGraph.CwExpr 2 :=
          .relabel 1 0 (by decide)
            (.join 0 1 (by decide) (.union em (.relabel 0 1 (by decide) e2K2)))
        let eqNext : (em.Vertex ⊕ e2K2.Vertex) ≃ Fin (m + 1) × Fin 4 :=
          { toFun := Sum.elim
              (fun x ↦ ((eqm x).1.castSucc, (eqm x).2))
              (fun y ↦ (Fin.last m, eq4Unit y))
            invFun := fun ⟨b, c⟩ ↦
              if hb : b.1 < m then .inl (eqm.symm (⟨b.1, hb⟩, c))
              else .inr (eq4Unit.symm c)
            left_inv := by
              rintro (x | y)
              · simp [(eqm x).1.isLt]
              · simp
            right_inv := fun ⟨b, c⟩ ↦ by
              dsimp only
              by_cases hb : b.1 < m
              · simp [hb]
              · have hlast : b = Fin.last m := Fin.ext (by simp; omega)
                subst hlast
                simp }
        refine ⟨eNext, eqNext, ?_, ?_⟩
        · rintro (x | y)
          · simp [eNext, hlm x]
          · simp [eNext, hlbl4 y]
        · rintro (x | x) (y | y)
          · simp [eNext, hlm x, hlm y, ham x y, cographBlocks, eqNext]
          · simp [eNext, hlm x, hlbl4 y, cographBlocks, eqNext, Fin.castSucc_ne_last]
          · simp [eNext, hlm y, hlbl4 x, cographBlocks, eqNext, (Fin.castSucc_ne_last _).symm]
          · simp [eNext, hlbl4 x, hlbl4 y, hadj4 x y, cographBlocks, eqNext]
  obtain ⟨eM, eqM, _, haM⟩ := hind M
  exact ⟨eM, ⟨⟨eqM, fun {x y} ↦ (haM x y).symm⟩⟩⟩

section CounterexampleLowerBound

private inductive SubexprEmbed {k : ℕ} :
    ∀ (e₀ e : _root_.SimpleGraph.CwExpr k), (e₀.Vertex ↪ e.Vertex) → Prop
  | refl (e : _root_.SimpleGraph.CwExpr k) : SubexprEmbed e e (.refl _)
  | union_inl {e₀ e₁ e₂ : _root_.SimpleGraph.CwExpr k} {ι : e₀.Vertex ↪ e₁.Vertex} :
      SubexprEmbed e₀ e₁ ι → SubexprEmbed e₀ (.union e₁ e₂) (ι.trans .inl)
  | union_inr {e₀ e₁ e₂ : _root_.SimpleGraph.CwExpr k} {ι : e₀.Vertex ↪ e₂.Vertex} :
      SubexprEmbed e₀ e₂ ι → SubexprEmbed e₀ (.union e₁ e₂) (ι.trans .inr)
  | join {e₀ e : _root_.SimpleGraph.CwExpr k} (s d : Fin k) (hne : s ≠ d)
      {ι : e₀.Vertex ↪ e.Vertex} :
      SubexprEmbed e₀ e ι → SubexprEmbed e₀ (.join s d hne e) ι
  | relabel {e₀ e : _root_.SimpleGraph.CwExpr k} (s d : Fin k) (hne : s ≠ d)
      {ι : e₀.Vertex ↪ e.Vertex} :
      SubexprEmbed e₀ e ι → SubexprEmbed e₀ (.relabel s d hne e) ι

private lemma SubexprEmbed.trans {k : ℕ} {e₀ e₁ e₂ : _root_.SimpleGraph.CwExpr k}
    {ι₁ : e₀.Vertex ↪ e₁.Vertex} {ι₂ : e₁.Vertex ↪ e₂.Vertex}
    (h₁ : SubexprEmbed e₀ e₁ ι₁) (h₂ : SubexprEmbed e₁ e₂ ι₂) :
    SubexprEmbed e₀ e₂ (ι₁.trans ι₂) := by
  induction h₂ with
  | refl => exact h₁
  | union_inl _ ih => exact ih.union_inl
  | union_inr _ ih => exact ih.union_inr
  | join s d hne _ ih => exact ih.join s d hne
  | relabel s d hne _ ih => exact ih.relabel s d hne

private lemma SubexprEmbed.adj_mono {k : ℕ} {e₀ e : _root_.SimpleGraph.CwExpr k}
    {ι : e₀.Vertex ↪ e.Vertex} (h : SubexprEmbed e₀ e ι) {x y : e₀.Vertex}
    (hadj : e₀.graph.Adj x y) : e.graph.Adj (ι x) (ι y) := by
  induction h with
  | refl => exact hadj
  | union_inl _ ih => exact ih
  | union_inr _ ih => exact ih
  | join _ _ _ _ ih => exact Or.inl ih
  | relabel _ _ _ _ ih => exact ih

private lemma SubexprEmbed.label_eq {k : ℕ} {e₀ e : _root_.SimpleGraph.CwExpr k}
    {ι : e₀.Vertex ↪ e.Vertex} (h : SubexprEmbed e₀ e ι) {x y : e₀.Vertex}
    (hl : e₀.label x = e₀.label y) : e.label (ι x) = e.label (ι y) := by
  induction h with
  | refl => exact hl
  | union_inl _ ih => exact ih
  | union_inr _ ih => exact ih
  | join _ _ _ _ ih => exact ih
  | relabel _ _ _ _ ih =>
      simp only [_root_.SimpleGraph.CwExpr.label_relabel]
      rw [ih]

private lemma SubexprEmbed.ext_adj_congr {k : ℕ} {e₀ e : _root_.SimpleGraph.CwExpr k}
    {ι : e₀.Vertex ↪ e.Vertex} (h : SubexprEmbed e₀ e ι) {x y : e₀.Vertex}
    (hl : e₀.label x = e₀.label y) {z : e.Vertex} (hz : z ∉ Set.range ι) :
    e.graph.Adj (ι x) z ↔ e.graph.Adj (ι y) z := by
  induction h with
  | refl => exact False.elim (hz ⟨z, rfl⟩)
  | union_inl _ ih =>
      rcases z with z₁ | z₂
      · exact ih fun ⟨u, hu⟩ ↦ hz ⟨u, congrArg Sum.inl hu⟩
      · exact Iff.rfl
  | union_inr _ ih =>
      rcases z with z₁ | z₂
      · exact Iff.rfl
      · exact ih fun ⟨u, hu⟩ ↦ hz ⟨u, congrArg Sum.inr hu⟩
  | join s d hne hsub ih =>
      simp only [_root_.SimpleGraph.CwExpr.graph_join_adj, ih hz, hsub.label_eq hl]
  | relabel _ _ _ _ ih => exact ih hz

private lemma SubexprEmbed.same_label_adj_iff {k : ℕ} {e₀ e : _root_.SimpleGraph.CwExpr k}
    {ι : e₀.Vertex ↪ e.Vertex} (h : SubexprEmbed e₀ e ι) {x y : e₀.Vertex}
    (hl : e₀.label x = e₀.label y) :
    e.graph.Adj (ι x) (ι y) ↔ e₀.graph.Adj x y := by
  induction h with
  | refl => exact Iff.rfl
  | union_inl _ ih => exact ih
  | union_inr _ ih => exact ih
  | join s d hne hsub ih =>
      rw [_root_.SimpleGraph.CwExpr.graph_join_adj, ← ih]
      have heql := hsub.label_eq hl
      refine or_iff_left ?_
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hne (h1.symm.trans (heql.trans h2))
      · exact hne (h2.symm.trans (heql.symm.trans h1))
  | relabel _ _ _ _ ih => exact ih

private lemma SubexprEmbed.nonadj_congr {k : ℕ} {e₀ e : _root_.SimpleGraph.CwExpr k}
    {ι : e₀.Vertex ↪ e.Vertex} (h : SubexprEmbed e₀ e ι) {x y z : e₀.Vertex}
    (hl : e₀.label x = e₀.label y) (hnx : ¬ e₀.graph.Adj x z) (hny : ¬ e₀.graph.Adj y z) :
    e.graph.Adj (ι x) (ι z) ↔ e.graph.Adj (ι y) (ι z) := by
  induction h with
  | refl => simp [hnx, hny]
  | union_inl _ ih => exact ih
  | union_inr _ ih => exact ih
  | join s d hne hsub ih =>
      simp only [_root_.SimpleGraph.CwExpr.graph_join_adj, ih, hsub.label_eq hl]
  | relabel _ _ _ _ ih => exact ih

-- Finite 15-vertex slice checker (`B₁ (0..3)`, `B_* (4..7)`, `K₃ (8..10)`, `B_out (11..14)`)
private def adj15 (i j : Fin 15) : Bool :=
  if i == j then false
  else
    let ki := decide (8 ≤ i.1 ∧ i.1 < 11)
    let kj := decide (8 ≤ j.1 ∧ j.1 < 11)
    if ki && kj then true
    else if ki then
      let x := if j.1 < 4 then j.1 else if j.1 < 8 then j.1 - 4 else j.1 - 11
      let c := i.1 - 8
      if x == 0 then false else (x - 1) != c
    else if kj then
      let x := if i.1 < 4 then i.1 else if i.1 < 8 then i.1 - 4 else i.1 - 11
      let c := j.1 - 8
      if x == 0 then false else (x - 1) != c
    else
      let bi := if i.1 < 4 then 0 else if i.1 < 8 then 1 else 2
      let bj := if j.1 < 4 then 0 else if j.1 < 8 then 1 else 2
      if bi != bj then true
      else
        let xi := if i.1 < 4 then i.1 else if i.1 < 8 then i.1 - 4 else i.1 - 11
        let xj := if j.1 < 4 then j.1 else if j.1 < 8 then j.1 - 4 else j.1 - 11
        (xi / 2 == xj / 2) && (xi != xj)

private def sideOf15 (m : Fin 15) (kp : Fin 27) (p : Fin 15) : Fin 3 :=
  if p.1 < 4 then 1
  else if p.1 < 8 then
    if (m.1 / 2 ^ (p.1 - 4)) % 2 == 1 then 1 else 2
  else if p.1 == 8 then ⟨kp.1 % 3, Nat.mod_lt _ (by decide)⟩
  else if p.1 == 9 then ⟨(kp.1 / 3) % 3, Nat.mod_lt _ (by decide)⟩
  else if p.1 == 10 then ⟨(kp.1 / 9) % 3, Nat.mod_lt _ (by decide)⟩
  else 0

private def incompat15 (m : Fin 15) (kp : Fin 27) (u v : Fin 15) : Bool :=
  (sideOf15 m kp u != 0) && (sideOf15 m kp v != 0) &&
    (((List.finRange 15).any fun z ↦
        (sideOf15 m kp z == 0) && (adj15 u z != adj15 v z)) ||
      ((sideOf15 m kp u != sideOf15 m kp v) && adj15 u v) ||
      ((List.finRange 15).any fun z ↦
        (sideOf15 m kp z != 0) &&
          ((sideOf15 m kp u != sideOf15 m kp z) || !adj15 u z) &&
          ((sideOf15 m kp v != sideOf15 m kp z) || !adj15 v z) &&
          (adj15 u z != adj15 v z)))

private def mkTuple6 (a₀ a₁ a₂ a₃ a₄ a₅ : Fin 15) : Fin 6 → Fin 15
  | ⟨0, _⟩ => a₀
  | ⟨1, _⟩ => a₁
  | ⟨2, _⟩ => a₂
  | ⟨3, _⟩ => a₃
  | ⟨4, _⟩ => a₄
  | ⟨5, _⟩ => a₅

private def pool10 : List (Fin 6 → Fin 15) :=
  [mkTuple6 0 1 4 5 6 7,
   mkTuple6 1 2 4 7 9 10,
   mkTuple6 0 1 2 3 6 7,
   mkTuple6 0 5 6 8 9 10,
   mkTuple6 0 1 5 6 7 8,
   mkTuple6 0 4 5 6 7 8,
   mkTuple6 0 2 5 6 9 10,
   mkTuple6 0 4 7 8 9 10,
   mkTuple6 1 4 5 6 7 8,
   mkTuple6 0 1 2 3 4 8]

private def validTuple15 (m : Fin 15) (kp : Fin 27) (t : Fin 6 → Fin 15) : Bool :=
  ((List.finRange 6).all fun i ↦ sideOf15 m kp (t i) != 0) &&
    ((List.finRange 6).all fun i ↦
      (List.finRange 6).all fun j ↦ (i == j) || incompat15 m kp (t i) (t j))

private def check405 : Bool :=
  (List.finRange 15).all fun m ↦ (List.finRange 27).all fun kp ↦ pool10.any (validTuple15 m kp)

private theorem check405_true : check405 = true := by decide

private abbrev V30 := (Fin 30 × Fin 4) ⊕ Fin 3
private abbrev K3Graph : _root_.SimpleGraph (Fin 3) := ⊤
private abbrev G30Graph : _root_.SimpleGraph V30 :=
  homoExtSimpleGraph K3Graph (cographBlocks 30) blockPrecolor

private def emb15 (b₁ bs bo : Fin 30) (p : Fin 15) : V30 :=
  if h1 : p.1 < 4 then .inl (b₁, ⟨p.1, h1⟩)
  else if h2 : p.1 < 8 then .inl (bs, ⟨p.1 - 4, by omega⟩)
  else if h3 : p.1 < 11 then .inr ⟨p.1 - 8, by omega⟩
  else .inl (bo, ⟨p.1 - 11, by omega⟩)

private def emb15Canon (p : Fin 15) : (Fin 3 × Fin 4) ⊕ Fin 3 :=
  if h1 : p.1 < 4 then .inl (0, ⟨p.1, h1⟩)
  else if h2 : p.1 < 8 then .inl (1, ⟨p.1 - 4, by omega⟩)
  else if h3 : p.1 < 11 then .inr ⟨p.1 - 8, by omega⟩
  else .inl (2, ⟨p.1 - 11, by omega⟩)

private def decideG3Adj (u v : (Fin 3 × Fin 4) ⊕ Fin 3) : Bool :=
  match u, v with
  | .inl x, .inl y =>
      decide (x.1 ≠ y.1 ∨ (x.1 = y.1 ∧ x.2.1 / 2 = y.2.1 / 2 ∧ x.2 ≠ y.2))
  | .inr w₁, .inr w₂ => decide (w₁ ≠ w₂)
  | .inl x, .inr w =>
      match blockPrecolor x with
      | none => false
      | some c => decide (c ≠ w)
  | .inr w, .inl x =>
      match blockPrecolor x with
      | none => false
      | some c => decide (c ≠ w)

private theorem adj15_eq_decideG3Adj :
    ∀ p q : Fin 15, adj15 p q = decideG3Adj (emb15Canon p) (emb15Canon q) := by
  decide

private lemma adj15_iff_G30 {b₁ bs bo : Fin 30} (h1s : b₁ ≠ bs) (h1o : b₁ ≠ bo)
    (hso : bs ≠ bo) (p q : Fin 15) :
    adj15 p q = true ↔ G30Graph.Adj (emb15 b₁ bs bo p) (emb15 b₁ bs bo q) := by
  rw [adj15_eq_decideG3Adj]
  let fB : Fin 3 → Fin 30 := fun
    | ⟨0, _⟩ => b₁
    | ⟨1, _⟩ => bs
    | ⟨2, _⟩ => bo
  have hfB_inj : Injective fB := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [fB] at hij
    all_goals first | rfl | exact (h1s hij).elim | exact (h1o hij).elim |
      exact (h1s hij.symm).elim | exact (hso hij).elim |
      exact (h1o hij.symm).elim | exact (hso hij.symm).elim
  let mapV : (Fin 3 × Fin 4) ⊕ Fin 3 → V30 := Sum.map (Prod.map fB id) id
  have hemb : ∀ r : Fin 15, emb15 b₁ bs bo r = mapV (emb15Canon r) := fun r ↦ by
    unfold emb15 emb15Canon
    split_ifs <;> rfl
  rw [hemb p, hemb q]
  rcases emb15Canon p with ⟨bi, xi⟩ | wi <;> rcases emb15Canon q with ⟨bj, xj⟩ | wj
  · simp [decideG3Adj, mapV, G30Graph, cographBlocks, hfB_inj.eq_iff]
  · simp only [decideG3Adj, mapV, Sum.map_inl, Sum.map_inr, Prod.map_apply, id_eq, G30Graph,
      homoExtSimpleGraph_adj_inl_inr, K3Graph]
    rcases hpre : blockPrecolor (bi, xi) with _ | c
    · have hpre' : blockPrecolor (fB bi, xi) = none := hpre
      simp [hpre']
    · have hpre' : blockPrecolor (fB bi, xi) = some c := hpre
      simp [hpre']
  · simp only [decideG3Adj, mapV, Sum.map_inl, Sum.map_inr, Prod.map_apply, id_eq, G30Graph,
      homoExtSimpleGraph_adj_inr_inl, K3Graph]
    rcases hpre : blockPrecolor (bj, xj) with _ | c
    · have hpre' : blockPrecolor (fB bj, xj) = none := hpre
      simp [hpre']
    · have hpre' : blockPrecolor (fB bj, xj) = some c := hpre
      simp [hpre']
  · simp [decideG3Adj, mapV, G30Graph, K3Graph]

private theorem not_G30Graph_hasCliqueWidth_five :
    ¬ _root_.SimpleGraph.HasCliqueWidth G30Graph 5 := by
  classical
  rintro ⟨e, ⟨iso⟩⟩
  let isoEmb : e.Vertex ↪ V30 := ⟨iso, iso.injective⟩
  let SOf {e' : _root_.SimpleGraph.CwExpr 5} (ι : e'.Vertex ↪ e.Vertex) : Finset V30 :=
    Finset.univ.map (ι.trans isoEmb)
  let fullBlocks {e' : _root_.SimpleGraph.CwExpr 5} (ι : e'.Vertex ↪ e.Vertex) :
      Finset (Fin 30) :=
    Finset.univ.filter fun b ↦ ∀ x : Fin 4, Sum.inl (b, x) ∈ SOf ι
  let partBlocks {e' : _root_.SimpleGraph.CwExpr 5} (ι : e'.Vertex ↪ e.Vertex) :
      Finset (Fin 30) :=
    Finset.univ.filter fun b ↦
      (∃ x : Fin 4, Sum.inl (b, x) ∈ SOf ι) ∧ (∃ y : Fin 4, Sum.inl (b, y) ∉ SOf ι)
  have h2K2_cut : ∀ P : Fin 4 → Prop, (∃ x, P x) → (∃ y, ¬ P y) →
      ∃ x y : Fin 4, P x ∧ ¬ P y ∧ ¬ (x.1 / 2 = y.1 / 2 ∧ x ≠ y) := by
    intro P ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩
    by_cases hp0 : P 0
    · by_cases hp2 : P 2
      · by_cases hp3 : P 3
        · have hnp1 : ¬ P 1 := fun hp1 ↦ by fin_cases y₀ <;> contradiction
          exact ⟨2, 1, hp2, hnp1, by decide⟩
        · exact ⟨0, 3, hp0, hp3, by decide⟩
      · exact ⟨0, 2, hp0, hp2, by decide⟩
    · by_cases hp2 : P 2
      · exact ⟨2, 0, hp2, hp0, by decide⟩
      · by_cases hp3 : P 3
        · exact ⟨3, 0, hp3, hp0, by decide⟩
        · have hp1 : P 1 := by fin_cases x₀ <;> first | assumption | contradiction
          exact ⟨1, 2, hp1, hp2, by decide⟩
  have hpart_le : ∀ {e' : _root_.SimpleGraph.CwExpr 5} {ι : e'.Vertex ↪ e.Vertex},
      SubexprEmbed e' e ι → (partBlocks ι).card ≤ 5 := by
    intro e' ι hsub
    have hex_cut : ∀ b : partBlocks ι,
        ∃ (vx : e'.Vertex) (x y : Fin 4),
          iso (ι vx) = .inl (b.1, x) ∧ Sum.inl (b.1, y) ∉ SOf ι ∧
          ¬ G30Graph.Adj (.inl (b.1, x)) (.inl (b.1, y)) := by
      intro ⟨b, hb⟩
      obtain ⟨_, hex, hney⟩ := Finset.mem_filter.mp hb
      obtain ⟨x, y, hx, hy, hnadj⟩ := h2K2_cut (fun z ↦ Sum.inl (b, z) ∈ SOf ι) hex hney
      simp only [SOf, isoEmb, Finset.mem_map, Finset.mem_univ, true_and, Embedding.trans_apply,
        Embedding.coeFn_mk] at hx
      obtain ⟨vx, hvx⟩ := hx
      refine ⟨vx, x, y, hvx, hy, ?_⟩
      simp [G30Graph, cographBlocks, hnadj]
    choose vx xOf yOf hvx hy_out hnadj_self using hex_cut
    have hinj : Injective (fun b : partBlocks ι ↦ e'.label (vx b)) := by
      intro b₁ b₂ hlbl
      by_contra hne
      have hb_ne : b₁.1 ≠ b₂.1 := Subtype.coe_ne_coe.mpr hne
      have hz_not : iso.symm (.inl (b₁.1, yOf b₁)) ∉ Set.range ι := by
        rintro ⟨u, hu⟩
        apply hy_out b₁
        simp only [SOf, isoEmb, Finset.mem_map, Finset.mem_univ, true_and, Embedding.trans_apply,
          Embedding.coeFn_mk]
        exact ⟨u, by rw [hu, iso.apply_symm_apply]⟩
      have hcongr := hsub.ext_adj_congr hlbl hz_not
      rw [← iso.map_adj_iff, ← iso.map_adj_iff, iso.apply_symm_apply, hvx b₁, hvx b₂] at hcongr
      have hadj_cross : G30Graph.Adj (.inl (b₂.1, xOf b₂)) (.inl (b₁.1, yOf b₁)) :=
        Or.inl hb_ne.symm
      exact hnadj_self b₁ (hcongr.mpr hadj_cross)
    have hcard := Fintype.card_le_of_injective _ hinj
    simpa using hcard
  have hex_min_union : ∀ (e' : _root_.SimpleGraph.CwExpr 5) (ι : e'.Vertex ↪ e.Vertex),
      SubexprEmbed e' e ι → 7 ≤ (fullBlocks ι).card →
      ∃ (e₁ e₂ : _root_.SimpleGraph.CwExpr 5) (ι₀ : (e₁.union e₂).Vertex ↪ e.Vertex),
        SubexprEmbed (.union e₁ e₂) e ι₀ ∧
        7 ≤ (fullBlocks ι₀).card ∧
        (fullBlocks (Embedding.inl.trans ι₀)).card ≤ 6 ∧
        (fullBlocks (Embedding.inr.trans ι₀)).card ≤ 6 := by
    intro e'
    induction e' with
    | empty =>
        intro ι _ h7
        have hemp : fullBlocks ι = ∅ := by
          ext b; simp [fullBlocks, SOf]
        simp [hemp] at h7
    | vertex l =>
        intro ι _ h7
        have hemp : fullBlocks ι = ∅ := by
          ext b
          simp only [fullBlocks, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_forall]
          by_contra hall
          push Not at hall
          have h0 := hall 0; have h1 := hall 1
          simp only [SOf, Finset.mem_map, Finset.mem_univ, true_and] at h0 h1
          obtain ⟨⟨⟩, h0'⟩ := h0; obtain ⟨⟨⟩, h1'⟩ := h1
          have := h0'.symm.trans h1'
          simp at this
        simp [hemp] at h7
    | join s d hne e₀ ih =>
        intro ι hsub h7
        exact ih ι (((SubexprEmbed.refl e₀).join s d hne).trans hsub) h7
    | relabel s d hne e₀ ih =>
        intro ι hsub h7
        exact ih ι (((SubexprEmbed.refl e₀).relabel s d hne).trans hsub) h7
    | union e₁ e₂ ih₁ ih₂ =>
        intro ι hsub h7
        by_cases h1 : 7 ≤ (fullBlocks (Embedding.inl.trans ι)).card
        · exact ih₁ (Embedding.inl.trans ι) ((SubexprEmbed.refl e₁).union_inl.trans hsub) h1
        · by_cases h2 : 7 ≤ (fullBlocks (Embedding.inr.trans ι)).card
          · exact ih₂ (Embedding.inr.trans ι) ((SubexprEmbed.refl e₂).union_inr.trans hsub) h2
          · exact ⟨e₁, e₂, ι, hsub, h7, by omega, by omega⟩
  have hroot_30 : (fullBlocks (.refl e.Vertex)).card = 30 := by
    have huniv : fullBlocks (.refl e.Vertex) = Finset.univ := by
      apply Finset.eq_univ_iff_forall.mpr
      intro b
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, fun x ↦ ?_⟩
      simp only [SOf, isoEmb, Finset.mem_map, Finset.mem_univ, true_and,
        Embedding.refl_trans, Embedding.coeFn_mk]
      exact ⟨iso.symm (.inl (b, x)), iso.apply_symm_apply _⟩
    simp [huniv]
  obtain ⟨e₁, e₂, ι₀, hsub₀, h7, hle1, hle2⟩ :=
    hex_min_union e (.refl e.Vertex) (.refl e) (by omega)
  let ι₁ : e₁.Vertex ↪ e.Vertex := Embedding.inl.trans ι₀
  let ι₂ : e₂.Vertex ↪ e.Vertex := Embedding.inr.trans ι₀
  change (fullBlocks ι₁).card ≤ 6 at hle1
  change (fullBlocks ι₂).card ≤ 6 at hle2
  have hsub₁ : SubexprEmbed e₁ e ι₁ := (SubexprEmbed.refl e₁).union_inl.trans hsub₀
  have hsub₂ : SubexprEmbed e₂ e ι₂ := (SubexprEmbed.refl e₂).union_inr.trans hsub₀
  have hS_union : SOf ι₀ = SOf ι₁ ∪ SOf ι₂ := by
    ext v
    simp only [SOf, isoEmb, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
      Embedding.trans_apply, Embedding.coeFn_mk, ι₁, ι₂, Embedding.inl_apply, Embedding.inr_apply]
    exact ⟨fun ⟨z, hz⟩ ↦ match z with | .inl x => Or.inl ⟨x, hz⟩ | .inr y => Or.inr ⟨y, hz⟩,
      fun h ↦ h.elim (fun ⟨x, hx⟩ ↦ ⟨.inl x, hx⟩) (fun ⟨y, hy⟩ ↦ ⟨.inr y, hy⟩)⟩
  have hS_disj : Disjoint (SOf ι₁) (SOf ι₂) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [SOf, isoEmb, Finset.mem_map, Finset.mem_univ, true_and, Embedding.trans_apply,
      Embedding.coeFn_mk, ι₁, ι₂, Embedding.inl_apply, Embedding.inr_apply] at hv1 hv2
    obtain ⟨x, hx⟩ := hv1; obtain ⟨y, hy⟩ := hv2
    have hinj0 := ι₀.injective (iso.injective (hx.trans hy.symm))
    cases hinj0
  let touched : Finset (Fin 30) :=
    fullBlocks ι₁ ∪ partBlocks ι₁ ∪ fullBlocks ι₂ ∪ partBlocks ι₂
  have htouched_le : touched.card ≤ 22 := by
    have hp1 := hpart_le hsub₁
    have hp2 := hpart_le hsub₂
    calc touched.card
        ≤ (fullBlocks ι₁ ∪ partBlocks ι₁ ∪ fullBlocks ι₂).card + (partBlocks ι₂).card :=
          Finset.card_union_le _ _
      _ ≤ (fullBlocks ι₁ ∪ partBlocks ι₁).card + (fullBlocks ι₂).card + (partBlocks ι₂).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (fullBlocks ι₁).card + (partBlocks ι₁).card +
            (fullBlocks ι₂).card + (partBlocks ι₂).card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      _ ≤ 6 + 5 + 6 + 5 := by omega
  have hex_bo : ∃ bo : Fin 30, bo ∉ touched := by
    by_contra hno
    push Not at hno
    have heq_u : touched = Finset.univ := Finset.eq_univ_iff_forall.mpr hno
    rw [heq_u] at htouched_le
    simp at htouched_le
  obtain ⟨bo, hbo_not⟩ := hex_bo
  have hbo_out : ∀ x : Fin 4, Sum.inl (bo, x) ∉ SOf ι₀ := by
    intro x hmem
    rw [hS_union, Finset.mem_union] at hmem
    apply hbo_not
    simp only [touched, Finset.mem_union]
    rcases hmem with hm1 | hm2
    · by_cases hall1 : ∀ y : Fin 4, Sum.inl (bo, y) ∈ SOf ι₁
      · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall1⟩)))
      · push Not at hall1
        exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hm1⟩, hall1⟩)))
    · by_cases hall2 : ∀ y : Fin 4, Sum.inl (bo, y) ∈ SOf ι₂
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall2⟩))
      · push Not at hall2
        exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hm2⟩, hall2⟩)
  have hsplit_sub : fullBlocks ι₀ \ (fullBlocks ι₁ ∪ fullBlocks ι₂) ⊆ partBlocks ι₁ := by
    intro b hb
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hb
    obtain ⟨hb0, hnf1, hnf2⟩ := hb
    have hall0 := (Finset.mem_filter.mp hb0).2
    simp only [fullBlocks, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnf1 hnf2
    obtain ⟨y1, hy1⟩ := hnf1
    obtain ⟨y2, hy2⟩ := hnf2
    have hy2_in1 : Sum.inl (b, y2) ∈ SOf ι₁ := by
      have := hall0 y2
      rw [hS_union, Finset.mem_union] at this
      exact this.resolve_right hy2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y2, hy2_in1⟩, ⟨y1, hy1⟩⟩
  have hsum_full : 2 ≤ (fullBlocks ι₁).card + (fullBlocks ι₂).card := by
    have h1 : (fullBlocks ι₀).card ≤
        (fullBlocks ι₁ ∪ fullBlocks ι₂).card +
          (fullBlocks ι₀ \ (fullBlocks ι₁ ∪ fullBlocks ι₂)).card := by
      have := Finset.card_sdiff_add_card_inter (fullBlocks ι₀) (fullBlocks ι₁ ∪ fullBlocks ι₂)
      have := Finset.inter_subset_right (s₁ := fullBlocks ι₀)
        (s₂ := fullBlocks ι₁ ∪ fullBlocks ι₂)
      have := Finset.card_le_card this
      omega
    have h2 := Finset.card_union_le (fullBlocks ι₁) (fullBlocks ι₂)
    have h3 := (Finset.card_le_card hsplit_sub).trans (hpart_le hsub₁)
    omega
  have hkill : ∀ (isLeft : Bool),
      (if isLeft then (fullBlocks ι₁).Nonempty else (fullBlocks ι₂).Nonempty) → False := by
    intro isLeft hne_main
    let SMain : Finset V30 := if isLeft then SOf ι₁ else SOf ι₂
    let SOther : Finset V30 := if isLeft then SOf ι₂ else SOf ι₁
    let fbMain : Finset (Fin 30) := if isLeft then fullBlocks ι₁ else fullBlocks ι₂
    have hfb_le6 : fbMain.card ≤ 6 := by cases isLeft <;> [exact hle2; exact hle1]
    have hne_fb : fbMain.Nonempty := by cases isLeft <;> simpa [fbMain] using hne_main
    obtain ⟨b₁, hb₁_mem⟩ := hne_fb
    have hb₁_main : ∀ x : Fin 4, Sum.inl (b₁, x) ∈ SMain := by
      cases isLeft <;> exact (Finset.mem_filter.mp hb₁_mem).2
    have hex_bs : ∃ bs ∈ fullBlocks ι₀, bs ∉ fbMain := by
      by_contra hsub_all
      push Not at hsub_all
      have := Finset.card_le_card hsub_all
      omega
    obtain ⟨bs, hbs_full0, hbs_not_main⟩ := hex_bs
    have h1s : b₁ ≠ bs := fun h ↦ hbs_not_main (h ▸ hb₁_mem)
    have h1o : b₁ ≠ bo := fun h ↦ hbo_out 0 (by
      rw [hS_union, Finset.mem_union]
      cases isLeft
      · exact Or.inr (h ▸ hb₁_main 0)
      · exact Or.inl (h ▸ hb₁_main 0))
    have hso : bs ≠ bo := fun h ↦ hbo_out 0 (h ▸ (Finset.mem_filter.mp hbs_full0).2 0)
    have hbs_in0 : ∀ x : Fin 4, Sum.inl (bs, x) ∈ SOf ι₀ := (Finset.mem_filter.mp hbs_full0).2
    let mVal : ℕ :=
      (if Sum.inl (bs, 0) ∈ SMain then 1 else 0) +
      (if Sum.inl (bs, 1) ∈ SMain then 2 else 0) +
      (if Sum.inl (bs, 2) ∈ SMain then 4 else 0) +
      (if Sum.inl (bs, 3) ∈ SMain then 8 else 0)
    have hm_lt15 : mVal < 15 := by
      by_cases c0 : Sum.inl (bs, 0) ∈ SMain <;> by_cases c1 : Sum.inl (bs, 1) ∈ SMain <;>
        by_cases c2 : Sum.inl (bs, 2) ∈ SMain <;> by_cases c3 : Sum.inl (bs, 3) ∈ SMain
      · exfalso; apply hbs_not_main
        cases isLeft <;>
          (refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x ↦ ?_⟩;
           fin_cases x <;> assumption)
      all_goals simp [mVal, c0, c1, c2, c3]
    let mFin : Fin 15 := ⟨mVal, hm_lt15⟩
    let kSide (c : Fin 3) : ℕ :=
      if Sum.inr c ∈ SMain then 1 else if Sum.inr c ∈ SOther then 2 else 0
    have hk_lt3 : ∀ c, kSide c < 3 := fun c ↦ by dsimp [kSide]; split_ifs <;> decide
    let kpVal : ℕ := kSide 0 + 3 * kSide 1 + 9 * kSide 2
    have hkp_lt27 : kpVal < 27 := by
      have := hk_lt3 0; have := hk_lt3 1; have := hk_lt3 2; omega
    let kpFin : Fin 27 := ⟨kpVal, hkp_lt27⟩
    have hdisj_MO : Disjoint SMain SOther := by
      cases isLeft
      · exact hS_disj.symm
      · exact hS_disj
    have hunion_MO : SOf ι₀ = SMain ∪ SOther := by
      cases isLeft
      · exact hS_union.trans (Finset.union_comm _ _)
      · exact hS_union
    have hside_spec : ∀ p : Fin 15,
        let v := emb15 b₁ bs bo p
        (sideOf15 mFin kpFin p = 0 ↔ v ∉ SOf ι₀) ∧
        (sideOf15 mFin kpFin p = 1 ↔ v ∈ SMain) ∧
        (sideOf15 mFin kpFin p = 2 ↔ v ∈ SOther) := by
      intro p
      have hnot_both : ∀ v, v ∈ SMain → v ∉ SOther := Finset.disjoint_left.mp hdisj_MO
      have hbs_part : ∀ x : Fin 4, Sum.inl (bs, x) ∉ SMain ↔ Sum.inl (bs, x) ∈ SOther := by
        intro x
        have hx0 := hbs_in0 x
        rw [hunion_MO, Finset.mem_union] at hx0
        exact ⟨fun hn ↦ hx0.resolve_left hn, fun ho hn ↦ hnot_both _ hn ho⟩
      fin_cases p
      · have hm := hb₁_main 0; have hno := hnot_both _ hm
        have h0 : Sum.inl (b₁, 0) ∈ SOf ι₀ := by rw [hunion_MO]; exact Finset.mem_union_left _ hm
        simp [emb15, sideOf15, hm, hno, h0]
      · have hm := hb₁_main 1; have hno := hnot_both _ hm
        have h0 : Sum.inl (b₁, 1) ∈ SOf ι₀ := by rw [hunion_MO]; exact Finset.mem_union_left _ hm
        simp [emb15, sideOf15, hm, hno, h0]
      · have hm := hb₁_main 2; have hno := hnot_both _ hm
        have h0 : Sum.inl (b₁, 2) ∈ SOf ι₀ := by rw [hunion_MO]; exact Finset.mem_union_left _ hm
        simp [emb15, sideOf15, hm, hno, h0]
      · have hm := hb₁_main 3; have hno := hnot_both _ hm
        have h0 : Sum.inl (b₁, 3) ∈ SOf ι₀ := by rw [hunion_MO]; exact Finset.mem_union_left _ hm
        simp [emb15, sideOf15, hm, hno, h0]
      · have h0 := hbs_in0 0
        have hp := hbs_part 0
        dsimp [emb15, sideOf15, mFin, mVal]
        by_cases c0 : Sum.inl (bs, 0) ∈ SMain <;> by_cases c1 : Sum.inl (bs, 1) ∈ SMain <;>
          by_cases c2 : Sum.inl (bs, 2) ∈ SMain <;> by_cases c3 : Sum.inl (bs, 3) ∈ SMain <;>
          simp [c0, c1, c2, c3, h0, ← hp]
      · have h0 := hbs_in0 1
        have hp := hbs_part 1
        dsimp [emb15, sideOf15, mFin, mVal]
        by_cases c0 : Sum.inl (bs, 0) ∈ SMain <;> by_cases c1 : Sum.inl (bs, 1) ∈ SMain <;>
          by_cases c2 : Sum.inl (bs, 2) ∈ SMain <;> by_cases c3 : Sum.inl (bs, 3) ∈ SMain <;>
          simp [c0, c1, c2, c3, h0, ← hp]
      · have h0 := hbs_in0 2
        have hp := hbs_part 2
        dsimp [emb15, sideOf15, mFin, mVal]
        by_cases c0 : Sum.inl (bs, 0) ∈ SMain <;> by_cases c1 : Sum.inl (bs, 1) ∈ SMain <;>
          by_cases c2 : Sum.inl (bs, 2) ∈ SMain <;> by_cases c3 : Sum.inl (bs, 3) ∈ SMain <;>
          simp [c0, c1, c2, c3, h0, ← hp]
      · have h0 := hbs_in0 3
        have hp := hbs_part 3
        dsimp [emb15, sideOf15, mFin, mVal]
        by_cases c0 : Sum.inl (bs, 0) ∈ SMain <;> by_cases c1 : Sum.inl (bs, 1) ∈ SMain <;>
          by_cases c2 : Sum.inl (bs, 2) ∈ SMain <;> by_cases c3 : Sum.inl (bs, 3) ∈ SMain <;>
          simp [c0, c1, c2, c3, h0, ← hp]
      · have hdiv : kpVal % 3 = kSide 0 := by
          have := hk_lt3 0; have := hk_lt3 1; have := hk_lt3 2; dsimp [kpVal]; omega
        dsimp [emb15, sideOf15, kpFin]
        simp only [hdiv, hunion_MO, Finset.mem_union]
        dsimp [kSide]
        by_cases hm : Sum.inr (0 : Fin 3) ∈ SMain
        · have hno := hnot_both _ hm
          simp [hm, hno, Fin.ext_iff]
        · by_cases ho : Sum.inr (0 : Fin 3) ∈ SOther
          · simp [hm, ho, Fin.ext_iff]
          · simp [hm, ho, Fin.ext_iff]
      · have hdiv : (kpVal / 3) % 3 = kSide 1 := by
          have := hk_lt3 0; have := hk_lt3 1; have := hk_lt3 2; dsimp [kpVal]; omega
        dsimp [emb15, sideOf15, kpFin]
        simp only [hdiv, hunion_MO, Finset.mem_union]
        dsimp [kSide]
        by_cases hm : Sum.inr (1 : Fin 3) ∈ SMain
        · have hno := hnot_both _ hm
          simp [hm, hno, Fin.ext_iff]
        · by_cases ho : Sum.inr (1 : Fin 3) ∈ SOther
          · simp [hm, ho, Fin.ext_iff]
          · simp [hm, ho, Fin.ext_iff]
      · have hdiv : (kpVal / 9) % 3 = kSide 2 := by
          have := hk_lt3 0; have := hk_lt3 1; have := hk_lt3 2; dsimp [kpVal]; omega
        dsimp [emb15, sideOf15, kpFin]
        simp only [hdiv, hunion_MO, Finset.mem_union]
        dsimp [kSide]
        by_cases hm : Sum.inr (2 : Fin 3) ∈ SMain
        · have hno := hnot_both _ hm
          simp [hm, hno, Fin.ext_iff]
        · by_cases ho : Sum.inr (2 : Fin 3) ∈ SOther
          · simp [hm, ho, Fin.ext_iff]
          · simp [hm, ho, Fin.ext_iff]
      · have hout := hbo_out 0
        have hnm : Sum.inl (bo, 0) ∉ SMain := fun h ↦
          hout (by rw [hunion_MO]; exact Finset.mem_union_left _ h)
        have hno : Sum.inl (bo, 0) ∉ SOther := fun h ↦
          hout (by rw [hunion_MO]; exact Finset.mem_union_right _ h)
        simp [emb15, sideOf15, hout, hnm, hno]
      · have hout := hbo_out 1
        have hnm : Sum.inl (bo, 1) ∉ SMain := fun h ↦
          hout (by rw [hunion_MO]; exact Finset.mem_union_left _ h)
        have hno : Sum.inl (bo, 1) ∉ SOther := fun h ↦
          hout (by rw [hunion_MO]; exact Finset.mem_union_right _ h)
        simp [emb15, sideOf15, hout, hnm, hno]
      · have hout := hbo_out 2
        have hnm : Sum.inl (bo, 2) ∉ SMain := fun h ↦
          hout (by rw [hunion_MO]; exact Finset.mem_union_left _ h)
        have hno : Sum.inl (bo, 2) ∉ SOther := fun h ↦
          hout (by rw [hunion_MO]; exact Finset.mem_union_right _ h)
        simp [emb15, sideOf15, hout, hnm, hno]
      · have hout := hbo_out 3
        have hnm : Sum.inl (bo, 3) ∉ SMain := fun h ↦
          hout (by rw [hunion_MO]; exact Finset.mem_union_left _ h)
        have hno : Sum.inl (bo, 3) ∉ SOther := fun h ↦
          hout (by rw [hunion_MO]; exact Finset.mem_union_right _ h)
        simp [emb15, sideOf15, hout, hnm, hno]
    have h405 := check405_true
    unfold check405 at h405
    rw [List.all_eq_true] at h405
    have hkp_all := h405 mFin (List.mem_finRange mFin)
    rw [List.all_eq_true] at hkp_all
    have hex_t := hkp_all kpFin (List.mem_finRange kpFin)
    rw [List.any_eq_true] at hex_t
    obtain ⟨t, _, hvt⟩ := hex_t
    unfold validTuple15 at hvt
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hvt
    obtain ⟨hin_S0, hpair_inc⟩ := hvt
    have hmem0 : ∀ i : Fin 6, emb15 b₁ bs bo (t i) ∈ SOf ι₀ := by
      intro i
      have hne0 : sideOf15 mFin kpFin (t i) ≠ 0 := by
        simpa using hin_S0 i (List.mem_finRange i)
      by_contra hout
      exact hne0 ((hside_spec (t i)).1.mpr hout)
    choose v0 hv0 using fun i : Fin 6 ↦
      Finset.mem_map.mp (hmem0 i)
    have hv0_eq : ∀ i : Fin 6, iso (ι₀ (v0 i)) = emb15 b₁ bs bo (t i) :=
      fun i ↦ (hv0 i).2
    have hsame_branch_iff : ∀ {p q : Fin 15} {vp vq : (e₁.union e₂).Vertex},
        iso (ι₀ vp) = emb15 b₁ bs bo p →
        iso (ι₀ vq) = emb15 b₁ bs bo q →
        sideOf15 mFin kpFin p ≠ 0 →
        sideOf15 mFin kpFin q ≠ 0 →
        (sideOf15 mFin kpFin p ≠ sideOf15 mFin kpFin q ↔
          ((∃ x₁, vp = .inl x₁) ∧ (∃ y₂, vq = .inr y₂)) ∨
          ((∃ y₁, vp = .inr y₁) ∧ (∃ x₂, vq = .inl x₂))) := by
      intro p q vp vq hvp hvq hp0 hq0
      have hmem_inl : ∀ w : (e₁.union e₂).Vertex,
          iso (ι₀ w) ∈ SOf ι₁ ↔ ∃ x, w = .inl x := by
        intro w
        simp only [SOf, isoEmb, Finset.mem_map, Finset.mem_univ, true_and, Embedding.trans_apply,
          Embedding.coeFn_mk, ι₁, Embedding.inl_apply]
        exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (ι₀.injective (iso.injective hx)).symm⟩,
          fun ⟨x, hx⟩ ↦ ⟨x, by rw [hx]⟩⟩
      have hmem_inr : ∀ w : (e₁.union e₂).Vertex,
          iso (ι₀ w) ∈ SOf ι₂ ↔ ∃ y, w = .inr y := by
        intro w
        simp only [SOf, isoEmb, Finset.mem_map, Finset.mem_univ, true_and, Embedding.trans_apply,
          Embedding.coeFn_mk, ι₂, Embedding.inr_apply]
        exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, (ι₀.injective (iso.injective hy)).symm⟩,
          fun ⟨y, hy⟩ ↦ ⟨y, by rw [hy]⟩⟩
      have hsp := hside_spec p
      have hsq := hside_spec q
      have hfin3 : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2 := fun s ↦ by fin_cases s <;> simp
      rcases hfin3 (sideOf15 mFin kpFin p) with h1p | h1p | h1p
      · exact (hp0 h1p).elim
      · rcases hfin3 (sideOf15 mFin kpFin q) with h1q | h1q | h1q
        · exact (hq0 h1q).elim
        · rw [h1p, h1q]
          simp only [ne_eq, not_true_eq_false, false_iff, not_or, not_and]
          have hpM : iso (ι₀ vp) ∈ SMain := hvp ▸ hsp.2.1.mp h1p
          have hqM : iso (ι₀ vq) ∈ SMain := hvq ▸ hsq.2.1.mp h1q
          cases isLeft
          · dsimp [SMain] at hpM hqM
            obtain ⟨y₁, hy₁⟩ := (hmem_inr vp).mp hpM
            obtain ⟨y₂, hy₂⟩ := (hmem_inr vq).mp hqM
            simp [hy₁, hy₂]
          · dsimp [SMain] at hpM hqM
            obtain ⟨x₁, hx₁⟩ := (hmem_inl vp).mp hpM
            obtain ⟨x₂, hx₂⟩ := (hmem_inl vq).mp hqM
            simp [hx₁, hx₂]
        · rw [h1p, h1q]
          have h12 : (1 : Fin 3) ≠ 2 := by decide
          refine iff_of_true h12 ?_
          have hpM : iso (ι₀ vp) ∈ SMain := hvp ▸ hsp.2.1.mp h1p
          have hqO : iso (ι₀ vq) ∈ SOther := hvq ▸ hsq.2.2.mp h1q
          cases isLeft
          · dsimp [SMain, SOther] at hpM hqO
            exact Or.inr ⟨(hmem_inr vp).mp hpM, (hmem_inl vq).mp hqO⟩
          · dsimp [SMain, SOther] at hpM hqO
            exact Or.inl ⟨(hmem_inl vp).mp hpM, (hmem_inr vq).mp hqO⟩
      · rcases hfin3 (sideOf15 mFin kpFin q) with h1q | h1q | h1q
        · exact (hq0 h1q).elim
        · rw [h1p, h1q]
          have h21 : (2 : Fin 3) ≠ 1 := by decide
          refine iff_of_true h21 ?_
          have hpO : iso (ι₀ vp) ∈ SOther := hvp ▸ hsp.2.2.mp h1p
          have hqM : iso (ι₀ vq) ∈ SMain := hvq ▸ hsq.2.1.mp h1q
          cases isLeft
          · dsimp [SMain, SOther] at hpO hqM
            exact Or.inl ⟨(hmem_inl vp).mp hpO, (hmem_inr vq).mp hqM⟩
          · dsimp [SMain, SOther] at hpO hqM
            exact Or.inr ⟨(hmem_inr vp).mp hpO, (hmem_inl vq).mp hqM⟩
        · rw [h1p, h1q]
          simp only [ne_eq, not_true_eq_false, false_iff, not_or, not_and]
          have hpO : iso (ι₀ vp) ∈ SOther := hvp ▸ hsp.2.2.mp h1p
          have hqO : iso (ι₀ vq) ∈ SOther := hvq ▸ hsq.2.2.mp h1q
          cases isLeft
          · dsimp [SOther] at hpO hqO
            obtain ⟨x₁, hx₁⟩ := (hmem_inl vp).mp hpO
            obtain ⟨x₂, hx₂⟩ := (hmem_inl vq).mp hqO
            simp [hx₁, hx₂]
          · dsimp [SOther] at hpO hqO
            obtain ⟨y₁, hy₁⟩ := (hmem_inr vp).mp hpO
            obtain ⟨y₂, hy₂⟩ := (hmem_inr vq).mp hqO
            simp [hy₁, hy₂]
    have hinj6 : Injective (fun i : Fin 6 ↦ (e₁.union e₂).label (v0 i)) := by
      intro i j hlbl
      by_contra hij
      have hinc := hpair_inc i (List.mem_finRange i)
      rw [List.all_eq_true] at hinc
      have hij_inc := hinc j (List.mem_finRange j)
      have hbeq_ij : (i == j) = false := beq_false_of_ne hij
      rw [hbeq_ij, Bool.false_or] at hij_inc
      unfold incompat15 at hij_inc
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hij_inc
      obtain ⟨⟨hsi, hsj⟩, (hext_w | hcross_w) | hnon_w⟩ := hij_inc
      · rw [List.any_eq_true] at hext_w
        obtain ⟨z, _, hz_cond⟩ := hext_w
        rw [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hz_cond
        have hz_out : emb15 b₁ bs bo z ∉ SOf ι₀ := (hside_spec z).1.mp hz_cond.1
        have hz_nrange : iso.symm (emb15 b₁ bs bo z) ∉ Set.range ι₀ := by
          rintro ⟨u, hu⟩
          apply hz_out
          simp only [SOf, isoEmb, Finset.mem_map, Finset.mem_univ, true_and, Embedding.trans_apply,
            Embedding.coeFn_mk]
          exact ⟨u, by rw [hu, iso.apply_symm_apply]⟩
        have hcongr := hsub₀.ext_adj_congr hlbl hz_nrange
        rw [← iso.map_adj_iff, ← iso.map_adj_iff, iso.apply_symm_apply,
          hv0_eq i, hv0_eq j, ← adj15_iff_G30 h1s h1o hso,
          ← adj15_iff_G30 h1s h1o hso] at hcongr
        exact hz_cond.2 (Bool.eq_iff_iff.mpr hcongr)
      · rw [Bool.and_eq_true, bne_iff_ne] at hcross_w
        have hopp := (hsame_branch_iff (hv0_eq i) (hv0_eq j)
          (bne_iff_ne.mp hsi) (bne_iff_ne.mp hsj)).mp hcross_w.1
        have hadjG : G30Graph.Adj (iso (ι₀ (v0 i))) (iso (ι₀ (v0 j))) := by
          rw [hv0_eq i, hv0_eq j]
          exact (adj15_iff_G30 h1s h1o hso _ _).mp hcross_w.2
        have hadj_u : (e₁.union e₂).graph.Adj (v0 i) (v0 j) :=
          (hsub₀.same_label_adj_iff hlbl).mp (iso.map_adj_iff.mp hadjG)
        rcases hopp with ⟨⟨x₁, hx₁⟩, ⟨y₂, hy₂⟩⟩ | ⟨⟨y₁, hy₁⟩, ⟨x₂, hx₂⟩⟩
        · simp [hx₁, hy₂] at hadj_u
        · simp [hy₁, hx₂] at hadj_u
      · rw [List.any_eq_true] at hnon_w
        obtain ⟨z, _, hz_cond⟩ := hnon_w
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hz_cond
        obtain ⟨⟨⟨hsz, hni⟩, hnj⟩, hdiff⟩ := hz_cond
        have hz_in0 : emb15 b₁ bs bo z ∈ SOf ι₀ := by
          by_contra hout
          exact (bne_iff_ne.mp hsz) ((hside_spec z).1.mpr hout)
        obtain ⟨vz, hvz⟩ := Finset.mem_map.mp hz_in0
        have hvz_eq : iso (ι₀ vz) = emb15 b₁ bs bo z := hvz.2
        have hnon_u : ∀ {q : Fin 15} {vq : (e₁.union e₂).Vertex},
            iso (ι₀ vq) = emb15 b₁ bs bo q →
            sideOf15 mFin kpFin q ≠ 0 →
            ((sideOf15 mFin kpFin q != sideOf15 mFin kpFin z) || !adj15 q z) = true →
            ¬ (e₁.union e₂).graph.Adj vq vz := by
          intro q vq hvq hsq hcond hadj_u
          rw [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true'] at hcond
          rcases hcond with hopp_s | hnadj15
          · have hopp := (hsame_branch_iff hvq hvz_eq hsq (bne_iff_ne.mp hsz)).mp hopp_s
            rcases hopp with ⟨⟨x₁, hx₁⟩, ⟨y₂, hy₂⟩⟩ | ⟨⟨y₁, hy₁⟩, ⟨x₂, hx₂⟩⟩
            · simp [hx₁, hy₂] at hadj_u
            · simp [hy₁, hx₂] at hadj_u
          · have hadjG : G30Graph.Adj (emb15 b₁ bs bo q) (emb15 b₁ bs bo z) := by
              rw [← hvq, ← hvz_eq, iso.map_adj_iff]
              exact hsub₀.adj_mono hadj_u
            have := (adj15_iff_G30 h1s h1o hso q z).mpr hadjG
            rw [hnadj15] at this
            cases this
        have hni_u := hnon_u (hv0_eq i) (bne_iff_ne.mp hsi) hni
        have hnj_u := hnon_u (hv0_eq j) (bne_iff_ne.mp hsj) hnj
        have hcongr := hsub₀.nonadj_congr hlbl hni_u hnj_u
        rw [← iso.map_adj_iff, ← iso.map_adj_iff, hv0_eq i, hv0_eq j, hvz_eq,
          ← adj15_iff_G30 h1s h1o hso, ← adj15_iff_G30 h1s h1o hso] at hcongr
        exact (bne_iff_ne.mp hdiff) (Bool.eq_iff_iff.mpr hcongr)
    have h6_le_5 := Fintype.card_le_of_injective _ hinj6
    simp at h6_le_5
  by_cases hne1 : (fullBlocks ι₁).Nonempty
  · exact hkill true hne1
  · have hcard1_0 : (fullBlocks ι₁).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne1)
    have hne2 : (fullBlocks ι₂).Nonempty := Finset.card_pos.mp (by omega)
    exact hkill false hne2

end CounterexampleLowerBound

/-- **Counterexample to the tree clique-width bound of `thm:homoextiffhomo`
(`main-homocliquewidth.tex:556, 581-586`)**: for the non-trivial finite core
$H = K_3 = (\top : \mathrm{SimpleGraph}\ (\mathrm{Fin}\ 3))$, the cograph `cographBlocks 30`
($\mathrm{cw}(G') \le 2$) and precoloring `blockPrecolor` yield a constructed graph $G$ satisfying
$\mathrm{cw}(G') + |V(K_3)| < \mathrm{cw}(G)$ ($2 + 3 = 5 < 6 \le \mathrm{cw}(G)$). -/
theorem not_homoExt_cw_le_cw_add_card :
    IsHomCore (⊤ : _root_.SimpleGraph (Fin 3)) ∧
    ¬ IsTrivialGraph (⊤ : _root_.SimpleGraph (Fin 3)) ∧
    (cographBlocks 30).cliqueWidth + Nat.card (Fin 3) <
      (homoExtSimpleGraph (⊤ : _root_.SimpleGraph (Fin 3))
        (cographBlocks 30) blockPrecolor).cliqueWidth := by
  refine ⟨isHomCore_top, ?_, ?_⟩
  · rw [obs_trivial_cores_simple]
    rintro ⟨col⟩
    have h01 : col 0 ≠ col 1 := col.valid (by decide)
    have h02 : col 0 ≠ col 2 := col.valid (by decide)
    have h12 : col 1 ≠ col 2 := col.valid (by decide)
    rcases h0 : col 0 with ⟨c0, hc0⟩
    rcases h1 : col 1 with ⟨c1, hc1⟩
    rcases h2 : col 2 with ⟨c2, hc2⟩
    rw [h0, h1] at h01; rw [h0, h2] at h02; rw [h1, h2] at h12
    simp only [ne_eq, Fin.ext_iff] at h01 h02 h12
    omega
  · have hle2 : (cographBlocks 30).cliqueWidth ≤ 2 := cographBlocks_cliqueWidth_le_two 30
    have hcard3 : Nat.card (Fin 3) = 3 := by simp
    have hge6 : 6 ≤ (homoExtSimpleGraph (⊤ : _root_.SimpleGraph (Fin 3))
        (cographBlocks 30) blockPrecolor).cliqueWidth := by
      change 6 ≤ G30Graph.cliqueWidth
      by_contra hlt6
      have hle5 : G30Graph.cliqueWidth ≤ 5 := by omega
      exact not_G30Graph_hasCliqueWidth_five (_root_.SimpleGraph.cliqueWidth_le_iff.mp hle5)
    omega

end Papers.arxiv_2210_06845
