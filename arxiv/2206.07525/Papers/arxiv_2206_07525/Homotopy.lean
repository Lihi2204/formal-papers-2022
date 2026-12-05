module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Sankar, "Homotopy and the Homomorphism
   Threshold of Odd Cycles", arXiv:2206.07525v1, https://arxiv.org/abs/2206.07525.
   Copyright © 2022 Maya Sankar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
public import Mathlib.Data.Multiset.Filter

/-!
# Discrete Homotopy of Walks in Simple Graphs

Under standard Lean axioms, this module formalizes the multiset preliminaries and the discrete
homotopy theory of walks in simple graphs from Maya Sankar, *Homotopy and the Homomorphism
Threshold of Odd Cycles* (`arXiv:2206.07525v1`).

Given an arbitrary simple graph `G : SimpleGraph V` without finiteness or decidability assumptions,
two walks are homotopic (`Homotopic`) if one can be obtained from the other by a finite sequence of
elementary substitution (`Sub`), insertion (`Ins`), and deletion (`Del`) steps (`HomotopicStep`).
We prove that discrete homotopy forms an equivalence relation compatible with walk concatenation,
reversal, and graph homomorphisms, preserves both endpoints (`FreeHomotopic.endpoints_eq`) and walk
length parity (`Homotopic.length_mod_two_eq`), and is witnessed on the 7-vertex, 11-edge example
graph (`exampleGraph_triangles_homotopic`).

## Main declarations

* Edge multisets and multiset-set intersections: `edgeMultiset`, `multisetInter`, and their
  algebraic, membership, and cardinality `@[simp]` lemmas.
* Discrete walk homotopy: `HomotopicStep`, `Homotopic`, `HomotopicSetoid`, `PackedWalk`,
  `FreeHomotopicStep`, `FreeHomotopic`, `FreeHomotopic.endpoints_eq`, `freeHomotopic_mk_iff`,
  `Homotopic.length_mod_two_eq`, `Homotopic.odd_length_iff`, `Homotopic.even_length_iff`.
* Concrete 7-vertex TikZ example: `exampleEdgeSet`, `exampleGraph`, `exampleTriangleTop`,
  `exampleTriangleBot`, `exampleGraph_triangles_homotopic`.

## Source correspondence

* `main.tex`, Section 1 (notation, lines 226–228) and Section 2
  ("Homotopy and Invariants", lines 231–298):
  * Preliminaries on walks and multisets (lines 226–238): `edgeMultiset`, `multisetInter`.
  * `\label{dfn:homotopy}` (lines 246–256): `HomotopicStep`, `Homotopic`, `HomotopicSetoid`,
    `PackedWalk`, `FreeHomotopicStep`, `FreeHomotopic`.
  * Concrete 7-vertex example (lines 260–287): `exampleGraph`, `exampleTriangleTop`,
    `exampleTriangleBot`, `exampleGraph_triangles_homotopic`.
  * `\label{prop:homt-trivial}` and `\label{prop:homt-trivial-parity}` (lines 292–298):
    `FreeHomotopic.endpoints_eq`, `freeHomotopic_mk_iff`, `Homotopic.length_mod_two_eq`,
    `Homotopic.odd_length_iff`, `Homotopic.even_length_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2206_07525

open SimpleGraph

/-! ### 1. Edge Multisets and Multiset-Set Intersections -/

section EdgeMultiset

variable {V α : Type*} {G : SimpleGraph V}

/-- The multiset $\widetilde{E}(P)$ of undirected edges traversed by a walk $P$, counted with
multiplicity. -/
def edgeMultiset {u v : V} (P : G.Walk u v) : Multiset (Sym2 V) :=
  Multiset.ofList P.edges

/-- Definitional unfolding of `edgeMultiset`. -/
lemma edgeMultiset_def {u v : V} (P : G.Walk u v) :
    edgeMultiset P = Multiset.ofList P.edges := rfl

@[simp]
lemma edgeMultiset_nil {u : V} : edgeMultiset (Walk.nil : G.Walk u u) = 0 := rfl

@[simp]
lemma edgeMultiset_cons {u v w : V} (h : G.Adj u v) (P : G.Walk v w) :
    edgeMultiset (Walk.cons h P) = s(u, v) ::ₘ edgeMultiset P := rfl

@[simp]
lemma edgeMultiset_append {u v w : V} (P₁ : G.Walk u v) (P₂ : G.Walk v w) :
    edgeMultiset (P₁.append P₂) = edgeMultiset P₁ + edgeMultiset P₂ := by
  simp [edgeMultiset, Walk.edges_append]

@[simp]
lemma edgeMultiset_reverse {u v : V} (P : G.Walk u v) :
    edgeMultiset P.reverse = edgeMultiset P := by
  simp [edgeMultiset, Walk.edges_reverse]

@[simp]
lemma edgeMultiset_copy {u v u' v' : V} (P : G.Walk u v) (hu : u = u') (hv : v = v') :
    edgeMultiset (P.copy hu hv) = edgeMultiset P := by subst hu hv; rfl

@[simp]
lemma card_edgeMultiset {u v : V} (P : G.Walk u v) :
    Multiset.card (edgeMultiset P) = P.length := by simp [edgeMultiset]

@[simp]
lemma mem_edgeMultiset {u v : V} {P : G.Walk u v} {e : Sym2 V} :
    e ∈ edgeMultiset P ↔ e ∈ P.edges := by simp [edgeMultiset]

lemma edgeMultiset_subset_edgeSet {u v : V} (P : G.Walk u v) {e : Sym2 V}
    (he : e ∈ edgeMultiset P) : e ∈ G.edgeSet :=
  Walk.edges_subset_edgeSet P (mem_edgeMultiset.mp he)

lemma edgeMultiset_map {W : Type*} {H : SimpleGraph W} (φ : G →g H) {u v : V} (P : G.Walk u v) :
    edgeMultiset (P.map φ) = (edgeMultiset P).map (Sym2.map φ) := by
  simp [edgeMultiset, Walk.edges_map]

/-- The multiset $\widetilde{F} \cap A$ containing each element $b \in A$ with multiplicity equal
to its multiplicity in $\widetilde{F}$. -/
noncomputable def multisetInter (F : Multiset α) (A : Set α) : Multiset α := by
  classical exact F.filter (· ∈ A)

/-- Definitional characterization of `multisetInter` via classical `Multiset.filter`. -/
lemma multisetInter_def (F : Multiset α) (A : Set α) :
    multisetInter F A = @Multiset.filter α (· ∈ A) (Classical.decPred _) F := by
  unfold multisetInter; congr

@[simp]
lemma count_multisetInter [DecidableEq α] (F : Multiset α) (A : Set α) (x : α) :
    (multisetInter F A).count x = by classical exact if x ∈ A then F.count x else 0 := by
  classical rw [multisetInter_def, Multiset.count_filter]

@[simp]
lemma multisetInter_zero (A : Set α) : multisetInter (0 : Multiset α) A = 0 := by
  classical simp [multisetInter_def]

@[simp]
lemma multisetInter_add (F₁ F₂ : Multiset α) (A : Set α) :
    multisetInter (F₁ + F₂) A = multisetInter F₁ A + multisetInter F₂ A := by
  classical simp [multisetInter_def]

@[simp]
lemma multisetInter_cons (a : α) (F : Multiset α) (A : Set α) :
    multisetInter (a ::ₘ F) A =
      by classical exact if a ∈ A then a ::ₘ multisetInter F A else multisetInter F A := by
  classical
  rw [multisetInter_def, Multiset.filter_cons]
  split_ifs <;> simp [multisetInter_def]

@[simp]
lemma multisetInter_singleton (a : α) (A : Set α) :
    multisetInter {a} A = by classical exact if a ∈ A then {a} else 0 := by
  classical
  change multisetInter (a ::ₘ 0) A = if a ∈ A then a ::ₘ 0 else 0
  rw [multisetInter_cons, multisetInter_zero]

@[simp]
lemma mem_multisetInter {F : Multiset α} {A : Set α} {x : α} :
    x ∈ multisetInter F A ↔ x ∈ F ∧ x ∈ A := by
  classical simp [multisetInter_def]

@[simp]
lemma multisetInter_empty (F : Multiset α) : multisetInter F (∅ : Set α) = 0 := by
  classical simp [multisetInter_def]

@[simp]
lemma multisetInter_univ (F : Multiset α) : multisetInter F Set.univ = F := by
  classical simp [multisetInter_def]

lemma multisetInter_eq_self {F : Multiset α} {A : Set α} (h : ∀ x ∈ F, x ∈ A) :
    multisetInter F A = F := by
  classical rw [multisetInter_def, Multiset.filter_eq_self]; exact h

lemma multisetInter_eq_zero {F : Multiset α} {A : Set α} (h : ∀ x ∈ F, x ∉ A) :
    multisetInter F A = 0 := by
  classical rw [multisetInter_def, Multiset.filter_eq_nil]; exact h

@[simp]
lemma multisetInter_idem (F : Multiset α) (A B : Set α) :
    multisetInter (multisetInter F A) B = multisetInter F (A ∩ B) := by
  classical simp [multisetInter_def, Multiset.filter_filter, and_comm]

lemma multisetInter_eq_zero_of_disjoint (F : Multiset α) {A B : Set α} (h : Disjoint A B) :
    multisetInter (multisetInter F A) B = 0 := by
  rw [multisetInter_idem, h.inter_eq, multisetInter_empty]

lemma multisetInter_add_compl (F : Multiset α) (A : Set α) :
    multisetInter F A + multisetInter F Aᶜ = F := by
  classical simpa [multisetInter_def] using Multiset.filter_add_not (· ∈ A) F

lemma multisetInter_union_of_disjoint (F : Multiset α) {A B : Set α} (h : Disjoint A B) :
    multisetInter F (A ∪ B) = multisetInter F A + multisetInter F B := by
  induction F using Multiset.induction_on with
  | empty => simp
  | cons x F ih =>
    classical
    rw [multisetInter_cons, multisetInter_cons, multisetInter_cons]
    by_cases hxA : x ∈ A
    · simp only [Set.mem_union, hxA, Set.disjoint_left.mp h hxA, true_or, ↓reduceIte, ih,
        Multiset.cons_add]
    · by_cases hxB : x ∈ B
      · simp only [Set.mem_union, hxA, hxB, or_true, ↓reduceIte, ih, Multiset.add_cons]
      · simp only [Set.mem_union, hxA, hxB, or_self, ↓reduceIte, ih]

lemma card_multisetInter_add (F₁ F₂ : Multiset α) (A : Set α) :
    Multiset.card (multisetInter (F₁ + F₂) A) =
      Multiset.card (multisetInter F₁ A) + Multiset.card (multisetInter F₂ A) := by
  rw [multisetInter_add, Multiset.card_add]

lemma card_multisetInter_le (F : Multiset α) (A : Set α) :
    Multiset.card (multisetInter F A) ≤ Multiset.card F := by
  classical rw [multisetInter_def]; exact Multiset.card_le_card (Multiset.filter_le _ _)

end EdgeMultiset

/-! ### 2. Discrete Walk Homotopy and Elementary Properties -/

section Homotopy

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A single elementary homotopy step between walks in `G` with fixed endpoints `u` and `v`:
* `sub`: replace an internal length-2 subwalk `x - y - z` by `x - y' - z` (`(Sub)`),
* `ins`: replace a vertex `x` along the walk by a spur `x - w - x` (`(Ins)`),
* `del`: contract a spur `x - w - x` along the walk to `x` (`(Del)`). -/
inductive HomotopicStep {G : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → G.Walk u v → Prop
  | sub {u v x y y' z : V} (P₁ : G.Walk u x) (P₂ : G.Walk z v)
      (h₁ : G.Adj x y) (h₂ : G.Adj y z) (h₁' : G.Adj x y') (h₂' : G.Adj y' z) :
      HomotopicStep
        (P₁.append ((Walk.cons h₁ (Walk.cons h₂ Walk.nil)).append P₂))
        (P₁.append ((Walk.cons h₁' (Walk.cons h₂' Walk.nil)).append P₂))
  | ins {u v x w : V} (P₁ : G.Walk u x) (P₂ : G.Walk x v) (hw : G.Adj x w) :
      HomotopicStep
        (P₁.append P₂)
        (P₁.append ((Walk.cons hw (Walk.cons hw.symm Walk.nil)).append P₂))
  | del {u v x w : V} (P₁ : G.Walk u x) (P₂ : G.Walk x v) (hw : G.Adj x w) :
      HomotopicStep
        (P₁.append ((Walk.cons hw (Walk.cons hw.symm Walk.nil)).append P₂))
        (P₁.append P₂)

/-- Discrete homotopy equivalence on walks in `G` with fixed endpoints `u` and `v`, defined as
the reflexive-transitive closure of `HomotopicStep`. -/
def Homotopic {G : SimpleGraph V} {u v : V} (P P' : G.Walk u v) : Prop :=
  Relation.ReflTransGen HomotopicStep P P'

/-- Definitional unfolding of `Homotopic`. -/
lemma homotopic_def {u v : V} (P P' : G.Walk u v) :
    Homotopic P P' ↔ Relation.ReflTransGen HomotopicStep P P' := Iff.rfl

lemma HomotopicStep.to_homotopic {u v : V} {P P' : G.Walk u v} (h : HomotopicStep P P') :
    Homotopic P P' := Relation.ReflTransGen.single h

lemma HomotopicStep.symm {u v : V} {P P' : G.Walk u v} (h : HomotopicStep P P') :
    HomotopicStep P' P := by
  cases h with
  | sub P₁ P₂ h₁ h₂ h₁' h₂' => exact .sub P₁ P₂ h₁' h₂' h₁ h₂
  | ins P₁ P₂ hw => exact .del P₁ P₂ hw
  | del P₁ P₂ hw => exact .ins P₁ P₂ hw

@[refl]
lemma Homotopic.refl {u v : V} (P : G.Walk u v) : Homotopic P P :=
  Relation.ReflTransGen.refl

lemma Homotopic.rfl {u v : V} {P : G.Walk u v} : Homotopic P P :=
  Relation.ReflTransGen.refl

@[symm]
lemma Homotopic.symm {u v : V} {P P' : G.Walk u v} (h : Homotopic P P') :
    Homotopic P' P := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih

@[trans]
lemma Homotopic.trans {u v : V} {P₁ P₂ P₃ : G.Walk u v}
    (h₁ : Homotopic P₁ P₂) (h₂ : Homotopic P₂ P₃) : Homotopic P₁ P₃ :=
  Relation.ReflTransGen.trans h₁ h₂

lemma Homotopic.equivalence (G : SimpleGraph V) (u v : V) :
    Equivalence (@Homotopic V G u v) :=
  ⟨Homotopic.refl, Homotopic.symm, Homotopic.trans⟩

/-- The setoid of walks from `u` to `v` in `G` modulo discrete homotopy equivalence. -/
def HomotopicSetoid (G : SimpleGraph V) (u v : V) : Setoid (G.Walk u v) where
  r := Homotopic
  iseqv := Homotopic.equivalence G u v

lemma homotopicSetoid_rel (G : SimpleGraph V) (u v : V) (P P' : G.Walk u v) :
    @HasEquiv.Equiv (G.Walk u v) (@instHasEquivOfSetoid _ (HomotopicSetoid G u v)) P P' ↔
      Homotopic P P' := Iff.rfl

lemma HomotopicStep.append_left {u v w : V} (Q : G.Walk u v) {P P' : G.Walk v w}
    (h : HomotopicStep P P') : HomotopicStep (Q.append P) (Q.append P') := by
  cases h with
  | sub P₁ P₂ h₁ h₂ h₁' h₂' =>
    simpa only [Walk.append_assoc] using HomotopicStep.sub (Q.append P₁) P₂ h₁ h₂ h₁' h₂'
  | ins P₁ P₂ hw =>
    simpa only [Walk.append_assoc] using HomotopicStep.ins (Q.append P₁) P₂ hw
  | del P₁ P₂ hw =>
    simpa only [Walk.append_assoc] using HomotopicStep.del (Q.append P₁) P₂ hw

lemma HomotopicStep.append_right {u v w : V} {P P' : G.Walk u v}
    (h : HomotopicStep P P') (Q : G.Walk v w) : HomotopicStep (P.append Q) (P'.append Q) := by
  cases h with
  | sub P₁ P₂ h₁ h₂ h₁' h₂' =>
    simpa only [Walk.append_assoc] using HomotopicStep.sub P₁ (P₂.append Q) h₁ h₂ h₁' h₂'
  | ins P₁ P₂ hw =>
    simpa only [Walk.append_assoc] using HomotopicStep.ins P₁ (P₂.append Q) hw
  | del P₁ P₂ hw =>
    simpa only [Walk.append_assoc] using HomotopicStep.del P₁ (P₂.append Q) hw

lemma Homotopic.append_left {u v w : V} (Q : G.Walk u v) {P P' : G.Walk v w}
    (h : Homotopic P P') : Homotopic (Q.append P) (Q.append P') := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.trans (hstep.append_left Q).to_homotopic

lemma Homotopic.append_right {u v w : V} {P P' : G.Walk u v}
    (h : Homotopic P P') (Q : G.Walk v w) : Homotopic (P.append Q) (P'.append Q) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.trans (hstep.append_right Q).to_homotopic

lemma Homotopic.append {u v w : V} {P₁ P₁' : G.Walk u v} {P₂ P₂' : G.Walk v w}
    (h₁ : Homotopic P₁ P₁') (h₂ : Homotopic P₂ P₂') :
    Homotopic (P₁.append P₂) (P₁'.append P₂') :=
  (h₁.append_right P₂).trans (h₂.append_left P₁')

lemma Homotopic.cons {u v w : V} (h : G.Adj u v) {P P' : G.Walk v w} (hp : Homotopic P P') :
    Homotopic (Walk.cons h P) (Walk.cons h P') := by
  simpa using hp.append_left (Walk.cons h Walk.nil)

lemma Homotopic.copy {u v u' v' : V} {P P' : G.Walk u v} (h : Homotopic P P')
    (hu : u = u') (hv : v = v') : Homotopic (P.copy hu hv) (P'.copy hu hv) := by
  subst hu hv; exact h

private lemma reverse_two_step_mid {u v x y z : V} (P₁ : G.Walk u x) (P₂ : G.Walk z v)
    (ha : G.Adj x y) (hb : G.Adj y z) :
    (P₁.append ((Walk.cons ha (Walk.cons hb Walk.nil)).append P₂)).reverse =
      P₂.reverse.append
        ((Walk.cons hb.symm (Walk.cons ha.symm Walk.nil)).append P₁.reverse) := by
  simp only [Walk.reverse_append, Walk.cons_append, Walk.nil_append, Walk.reverse_cons,
    ← Walk.append_assoc]

lemma HomotopicStep.reverse {u v : V} {P P' : G.Walk u v} (h : HomotopicStep P P') :
    HomotopicStep P.reverse P'.reverse := by
  cases h with
  | sub P₁ P₂ h₁ h₂ h₁' h₂' =>
    rw [reverse_two_step_mid P₁ P₂ h₁ h₂, reverse_two_step_mid P₁ P₂ h₁' h₂']
    exact .sub P₂.reverse P₁.reverse h₂.symm h₁.symm h₂'.symm h₁'.symm
  | ins P₁ P₂ hw =>
    rw [Walk.reverse_append, reverse_two_step_mid P₁ P₂ hw hw.symm]
    exact .ins P₂.reverse P₁.reverse hw
  | del P₁ P₂ hw =>
    rw [reverse_two_step_mid P₁ P₂ hw hw.symm, Walk.reverse_append]
    exact .del P₂.reverse P₁.reverse hw

lemma Homotopic.reverse {u v : V} {P P' : G.Walk u v} (h : Homotopic P P') :
    Homotopic P.reverse P'.reverse := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.trans hstep.reverse.to_homotopic

lemma HomotopicStep.map (φ : G →g H) {u v : V} {P P' : G.Walk u v} (h : HomotopicStep P P') :
    HomotopicStep (P.map φ) (P'.map φ) := by
  cases h with
  | sub P₁ P₂ h₁ h₂ h₁' h₂' =>
    simpa [Walk.map_append] using
      HomotopicStep.sub (P₁.map φ) (P₂.map φ)
        (φ.map_adj h₁) (φ.map_adj h₂) (φ.map_adj h₁') (φ.map_adj h₂')
  | ins P₁ P₂ hw =>
    simpa [Walk.map_append] using
      HomotopicStep.ins (P₁.map φ) (P₂.map φ) (φ.map_adj hw)
  | del P₁ P₂ hw =>
    simpa [Walk.map_append] using
      HomotopicStep.del (P₁.map φ) (P₂.map φ) (φ.map_adj hw)

lemma Homotopic.map (φ : G →g H) {u v : V} {P P' : G.Walk u v} (h : Homotopic P P') :
    Homotopic (P.map φ) (P'.map φ) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.trans (hstep.map φ).to_homotopic

/-- Appending a walk with its reverse is homotopic to `.nil`. -/
lemma Homotopic.append_reverse {u v : V} (P : G.Walk u v) :
    Homotopic (P.append P.reverse) Walk.nil := by
  induction P with
  | nil => exact .refl _
  | @cons a b c h Q ih =>
    have h₁ :
        (Walk.cons h Q).append (Walk.cons h Q).reverse =
          (Walk.cons h Walk.nil).append
            ((Q.append Q.reverse).append (Walk.cons h.symm Walk.nil)) := by
      simp [Walk.reverse_cons, Walk.append_assoc]
    rw [h₁]
    refine ((ih.append_right (Walk.cons h.symm Walk.nil)).append_left
      (Walk.cons h Walk.nil)).trans ?_
    simpa using (HomotopicStep.del (Walk.nil : G.Walk a a) (Walk.nil : G.Walk a a) h).to_homotopic

lemma Homotopic.reverse_append {u v : V} (P : G.Walk u v) :
    Homotopic (P.reverse.append P) Walk.nil := by
  simpa using Homotopic.append_reverse P.reverse

/-- An unindexed walk in `G` bundling its start and end vertices, used to state endpoint
preservation of discrete homotopy without dependent-type tautology. -/
abbrev PackedWalk (G : SimpleGraph V) : Type _ :=
  Σ u v : V, G.Walk u v

/-- Single elementary `(Sub)` / `(Ins)` / `(Del)` step on `PackedWalk G` without fixing endpoints
in the ambient type. -/
inductive FreeHomotopicStep {G : SimpleGraph V} : PackedWalk G → PackedWalk G → Prop
  | sub {u v x y y' z : V} (P₁ : G.Walk u x) (P₂ : G.Walk z v)
      (h₁ : G.Adj x y) (h₂ : G.Adj y z) (h₁' : G.Adj x y') (h₂' : G.Adj y' z) :
      FreeHomotopicStep
        ⟨u, v, P₁.append ((Walk.cons h₁ (Walk.cons h₂ Walk.nil)).append P₂)⟩
        ⟨u, v, P₁.append ((Walk.cons h₁' (Walk.cons h₂' Walk.nil)).append P₂)⟩
  | ins {u v x w : V} (P₁ : G.Walk u x) (P₂ : G.Walk x v) (hw : G.Adj x w) :
      FreeHomotopicStep
        ⟨u, v, P₁.append P₂⟩
        ⟨u, v, P₁.append ((Walk.cons hw (Walk.cons hw.symm Walk.nil)).append P₂)⟩
  | del {u v x w : V} (P₁ : G.Walk u x) (P₂ : G.Walk x v) (hw : G.Adj x w) :
      FreeHomotopicStep
        ⟨u, v, P₁.append ((Walk.cons hw (Walk.cons hw.symm Walk.nil)).append P₂)⟩
        ⟨u, v, P₁.append P₂⟩

/-- Discrete homotopy on `PackedWalk G` as the reflexive-transitive closure of
`FreeHomotopicStep`. -/
def FreeHomotopic {G : SimpleGraph V} (W₁ W₂ : PackedWalk G) : Prop :=
  Relation.ReflTransGen FreeHomotopicStep W₁ W₂

/-- Definitional unfolding of `FreeHomotopic`. -/
lemma freeHomotopic_def (W₁ W₂ : PackedWalk G) :
    FreeHomotopic W₁ W₂ ↔ Relation.ReflTransGen FreeHomotopicStep W₁ W₂ := Iff.rfl

lemma FreeHomotopicStep.endpoints_eq {W₁ W₂ : PackedWalk G} (h : FreeHomotopicStep W₁ W₂) :
    W₁.1 = W₂.1 ∧ W₁.2.1 = W₂.2.1 := by
  cases h <;> exact ⟨rfl, rfl⟩

private lemma freeHomotopic_endpoints_eq_aux {W₁ W₂ : PackedWalk G}
    (h : FreeHomotopic W₁ W₂) : W₁.1 = W₂.1 ∧ W₁.2.1 = W₂.2.1 := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ hstep ih => exact ⟨ih.1.trans hstep.endpoints_eq.1, ih.2.trans hstep.endpoints_eq.2⟩

/-- Homotopic walks in `G` have identical first and last endpoints. -/
theorem FreeHomotopic.endpoints_eq {u v u' v' : V} {P : G.Walk u v} {P' : G.Walk u' v'}
    (h : FreeHomotopic ⟨u, v, P⟩ ⟨u', v', P'⟩) : u = u' ∧ v = v' :=
  freeHomotopic_endpoints_eq_aux h

lemma HomotopicStep.to_freeHomotopicStep {u v : V} {P P' : G.Walk u v} (h : HomotopicStep P P') :
    FreeHomotopicStep ⟨u, v, P⟩ ⟨u, v, P'⟩ := by
  cases h with
  | sub P₁ P₂ h₁ h₂ h₁' h₂' => exact .sub P₁ P₂ h₁ h₂ h₁' h₂'
  | ins P₁ P₂ hw => exact .ins P₁ P₂ hw
  | del P₁ P₂ hw => exact .del P₁ P₂ hw

lemma freeHomotopicStep_mk_iff {u v : V} {P P' : G.Walk u v} :
    FreeHomotopicStep ⟨u, v, P⟩ ⟨u, v, P'⟩ ↔ HomotopicStep P P' := by
  refine ⟨fun h ↦ ?_, HomotopicStep.to_freeHomotopicStep⟩
  generalize hW₁ : (⟨u, v, P⟩ : PackedWalk G) = W₁ at h
  generalize hW₂ : (⟨u, v, P'⟩ : PackedWalk G) = W₂ at h
  cases h with
  | sub P₁ P₂ h₁ h₂ h₁' h₂' => cases hW₁; cases hW₂; exact .sub P₁ P₂ h₁ h₂ h₁' h₂'
  | ins P₁ P₂ hw => cases hW₁; cases hW₂; exact .ins P₁ P₂ hw
  | del P₁ P₂ hw => cases hW₁; cases hW₂; exact .del P₁ P₂ hw

@[simp]
theorem freeHomotopic_mk_iff {u v : V} {P P' : G.Walk u v} :
    FreeHomotopic ⟨u, v, P⟩ ⟨u, v, P'⟩ ↔ Homotopic P P' := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · generalize hW₁ : (⟨u, v, P⟩ : PackedWalk G) = W₁ at h
    generalize hW₂ : (⟨u, v, P'⟩ : PackedWalk G) = W₂ at h
    induction h generalizing u v P P' with
    | refl => subst hW₁; cases hW₂; exact .refl _
    | @tail b c h₁₂ hstep ih =>
      rcases b with ⟨u₁, v₁, Q⟩
      have hend : u = u₁ ∧ v = v₁ := by subst hW₁; exact FreeHomotopic.endpoints_eq h₁₂
      rcases hend with ⟨rfl, rfl⟩
      subst hW₂
      exact (ih hW₁ rfl).trans (freeHomotopicStep_mk_iff.mp hstep).to_homotopic
  · induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih hstep.to_freeHomotopicStep

lemma HomotopicStep.length_mod_two_eq {u v : V} {P P' : G.Walk u v} (h : HomotopicStep P P') :
    P.length % 2 = P'.length % 2 := by
  cases h <;> simp [Walk.length_append] <;> omega

/-- Homotopic walks in `G` have the same length modulo `2`. -/
theorem Homotopic.length_mod_two_eq {u v : V} {P P' : G.Walk u v} (h : Homotopic P P') :
    P.length % 2 = P'.length % 2 := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans hstep.length_mod_two_eq

theorem Homotopic.odd_length_iff {u v : V} {P P' : G.Walk u v} (h : Homotopic P P') :
    Odd P.length ↔ Odd P'.length := by
  rw [Nat.odd_iff, Nat.odd_iff, h.length_mod_two_eq]

theorem Homotopic.even_length_iff {u v : V} {P P' : G.Walk u v} (h : Homotopic P P') :
    Even P.length ↔ Even P'.length := by
  rw [Nat.even_iff, Nat.even_iff, h.length_mod_two_eq]

end Homotopy

/-! ### 3. Concrete 7-Vertex Example -/

section ExampleGraph

/-- Edge set of the 11-edge, 7-vertex example graph on `Fin 7`:
`{01, 02, 05, 06, 12, 13, 24, 34, 35, 46, 56}`. -/
def exampleEdgeSet : Set (Sym2 (Fin 7)) :=
  {s(0, 1), s(0, 2), s(0, 5), s(0, 6), s(1, 2), s(1, 3),
   s(2, 4), s(3, 4), s(3, 5), s(4, 6), s(5, 6)}

/-- The 7-vertex simple graph with 11 edges `{01, 02, 05, 06, 12, 13, 24, 34, 35, 46, 56}`
illustrating discrete walk homotopy between two triangles. -/
def exampleGraph : SimpleGraph (Fin 7) :=
  SimpleGraph.fromEdgeSet exampleEdgeSet

/-- The upper triangle closed walk `0 - 1 - 2 - 0` in `exampleGraph`. -/
def exampleTriangleTop : exampleGraph.Walk 0 0 :=
  Walk.cons (by simp [exampleGraph, exampleEdgeSet] : exampleGraph.Adj 0 1)
    (Walk.cons (by simp [exampleGraph, exampleEdgeSet] : exampleGraph.Adj 1 2)
      (Walk.cons (by simp [exampleGraph, exampleEdgeSet] : exampleGraph.Adj 2 0) Walk.nil))

/-- The lower triangle closed walk `0 - 5 - 6 - 0` in `exampleGraph`. -/
def exampleTriangleBot : exampleGraph.Walk 0 0 :=
  Walk.cons (by simp [exampleGraph, exampleEdgeSet] : exampleGraph.Adj 0 5)
    (Walk.cons (by simp [exampleGraph, exampleEdgeSet] : exampleGraph.Adj 5 6)
      (Walk.cons (by simp [exampleGraph, exampleEdgeSet] : exampleGraph.Adj 6 0) Walk.nil))

/-- In `exampleGraph`, the upper triangle `0 - 1 - 2 - 0` is homotopic to the lower triangle
`0 - 5 - 6 - 0` via the 6-step sequence `Ins → Sub → Sub → Sub → Sub → Del`. -/
theorem exampleGraph_triangles_homotopic :
    Homotopic exampleTriangleTop exampleTriangleBot := by
  have ha (u v : Fin 7) (h : s(u, v) ∈ exampleEdgeSet) (hne : u ≠ v := by decide) :
      exampleGraph.Adj u v := by rw [exampleGraph, fromEdgeSet_adj]; exact ⟨h, hne⟩
  have h01 := ha 0 1 (by simp [exampleEdgeSet]); have h12 := ha 1 2 (by simp [exampleEdgeSet])
  have h20 := ha 2 0 (by simp [exampleEdgeSet]); have h24 := ha 2 4 (by simp [exampleEdgeSet])
  have h13 := ha 1 3 (by simp [exampleEdgeSet]); have h34 := ha 3 4 (by simp [exampleEdgeSet])
  have h05 := ha 0 5 (by simp [exampleEdgeSet]); have h53 := ha 5 3 (by simp [exampleEdgeSet])
  have h46 := ha 4 6 (by simp [exampleEdgeSet]); have h60 := ha 6 0 (by simp [exampleEdgeSet])
  have h56 := ha 5 6 (by simp [exampleEdgeSet])
  let w₁ := Walk.cons h01 (Walk.cons h12 (Walk.cons h24 (Walk.cons h24.symm (Walk.cons h20 .nil))))
  let w₂ := Walk.cons h01 (Walk.cons h13 (Walk.cons h34 (Walk.cons h24.symm (Walk.cons h20 .nil))))
  let w₃ := Walk.cons h05 (Walk.cons h53 (Walk.cons h34 (Walk.cons h24.symm (Walk.cons h20 .nil))))
  let w₄ := Walk.cons h05 (Walk.cons h53 (Walk.cons h34 (Walk.cons h46 (Walk.cons h60 .nil))))
  let w₅ := Walk.cons h05 (Walk.cons h53 (Walk.cons h53.symm (Walk.cons h56 (Walk.cons h60 .nil))))
  have s₁ : HomotopicStep exampleTriangleTop w₁ := by
    simpa [exampleTriangleTop, w₁] using
      HomotopicStep.ins (Walk.cons h01 (Walk.cons h12 .nil)) (Walk.cons h20 .nil) h24
  have s₂ : HomotopicStep w₁ w₂ :=
    HomotopicStep.sub (Walk.cons h01 .nil) (Walk.cons h24.symm (Walk.cons h20 .nil)) h12 h24 h13 h34
  have s₃ : HomotopicStep w₂ w₃ :=
    HomotopicStep.sub (.nil : exampleGraph.Walk 0 0)
      (Walk.cons h34 (Walk.cons h24.symm (Walk.cons h20 .nil))) h01 h13 h05 h53
  have s₄ : HomotopicStep w₃ w₄ :=
    HomotopicStep.sub (Walk.cons h05 (Walk.cons h53 (Walk.cons h34 .nil)))
      (.nil : exampleGraph.Walk 0 0) h24.symm h20 h46 h60
  have s₅ : HomotopicStep w₄ w₅ :=
    HomotopicStep.sub (Walk.cons h05 (Walk.cons h53 .nil)) (Walk.cons h60 .nil) h34 h46 h53.symm h56
  have s₆ : HomotopicStep w₅ exampleTriangleBot := by
    simpa [w₅, exampleTriangleBot] using
      HomotopicStep.del (Walk.cons h05 .nil) (Walk.cons h56 (Walk.cons h60 .nil)) h53
  exact s₁.to_homotopic.trans <| s₂.to_homotopic.trans <| s₃.to_homotopic.trans <|
    s₄.to_homotopic.trans <| s₅.to_homotopic.trans s₆.to_homotopic

end ExampleGraph

end Papers.arxiv_2206_07525
