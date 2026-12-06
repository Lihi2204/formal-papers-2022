module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Collin, "How to find all connections
   in the Pantelides algorithm for delay differential-algebraic equations", arXiv:2202.01772,
   https://arxiv.org/abs/2202.01772. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Network.Branching
public import PaperLib.Combinatorics.Network.DirectedImmersion
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Data.Finset.Card

/-!
# Trees and Arborescence Characterizations

Formalizes the graph-theoretic definitions and lemmas from Section 3 of Daniel Collin,
*How to find all connections in the Pantelides algorithm for delay differential-algebraic
equations* (`arXiv:2202.01772`), bridging finite directed arc sets `Finset (V × V)` to
`TauCeti.IsBranching` and `TauCeti.IsRootedArborescence`.

## Main declarations

- `arcSetToSigma`: Embeds `B : Finset (V × V)` into `Finset (Σ _u _v : V, Unit)`.
- `IsSpanningArborescence`: Definition 3.5 of a spanning arborescence of a
  directed graph `D : Digraph V` rooted at `r : V`.
- `lemma_tree_iff_card_and_connected`: Lemma 3.6 characterizing finite
  undirected trees via connectedness and edge count `|V| - 1`.
- `IsDirectedArcPath`, `lemma_arborescence_tfae`: Lemma 3.7 establishing the
  three-way equivalence for rooted arborescences.

## Source correspondence

Compiled source `Paper_Daniel_Collin.tex` (`arXiv:2202.01772v1`):
- Section 3, Definition 3.5: `arcSetToSigma`, `IsSpanningArborescence`.
- Section 3, Lemma 3.6: `lemma_tree_iff_card_and_connected`.
- Section 3, Lemma 3.7: `IsDirectedArcPath`, `lemma_arborescence_tfae`,
  `counterexample_lemma_arborescence_disconnected`.

## Formalization Notes

- In `lemma_arborescence_tfae` (Lemma 3.7, item 2), connectedness of the underlying undirected
  graph `(TauCeti.underlyingMultigraph (arcSetToSigma B)).Connected` is required alongside
  `TauCeti.IsBranching (arcSetToSigma B)` and `(B.filter fun e ↦ e.2 = r).card = 0`; the
  necessity of this connectedness hypothesis is proved in
  `counterexample_lemma_arborescence_disconnected`.
-/

public section

open scoped Graph

namespace Papers.arxiv_2202_01772

section ArborescencePreliminaries

variable {V : Type*}

/-- Embed a finite arc set `B : Finset (V × V)` into `Finset (Σ _u _v : V, Unit)` so that
`TauCeti.IsBranching`, `TauCeti.IsArborescence`, and `TauCeti.IsRootedArborescence` apply
directly. -/
@[nolint defsWithUnderscore]
def arcSetToSigma [DecidableEq V] (B : Finset (V × V)) : Finset (Σ _u _v : V, Unit) :=
  B.image fun e ↦ ⟨e.1, e.2, ()⟩

/-- Membership characterization for `arcSetToSigma`. -/
@[simp, grind =]
theorem mem_arcSetToSigma_iff [DecidableEq V] {B : Finset (V × V)} {a : Σ _u _v : V, Unit} :
    a ∈ arcSetToSigma B ↔ (a.1, a.2.1) ∈ B := by
  simp only [arcSetToSigma, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    exact huv
  · intro h
    rcases a with ⟨u, v, ⟨⟩⟩
    exact ⟨u, v, h, rfl⟩

/-- `arcSetToSigma` is injective on finite arc sets. -/
theorem arcSetToSigma_injective [DecidableEq V] :
    Function.Injective (arcSetToSigma (V := V)) := by
  intro B₁ B₂ h
  ext ⟨u, v⟩
  have hmem : (⟨u, v, ()⟩ : Σ _x _y : V, Unit) ∈ arcSetToSigma B₁ ↔
      (⟨u, v, ()⟩ : Σ _x _y : V, Unit) ∈ arcSetToSigma B₂ := by rw [h]
  simpa using hmem

/-- `arcSetToSigma` preserves cardinality. -/
@[simp]
theorem card_arcSetToSigma [DecidableEq V] (B : Finset (V × V)) :
    (arcSetToSigma B).card = B.card := by
  rw [arcSetToSigma, Finset.card_image_of_injOn]
  intro e₁ _ e₂ _ h
  rcases e₁ with ⟨u₁, v₁⟩
  rcases e₂ with ⟨u₂, v₂⟩
  injection h with h1 h2
  subst h1
  injection h2 with h2'
  subst h2'
  rfl

/-- In-degree of `v` in `arcSetToSigma B` equals `(B.filter (fun e ↦ e.2 = v)).card`. -/
theorem inDegree_arcSetToSigma [DecidableEq V] (B : Finset (V × V)) (v : V) :
    TauCeti.ArrowSubgraph.inDegree (arcSetToSigma B) v =
      (B.filter fun e ↦ e.2 = v).card := by
  rw [TauCeti.ArrowSubgraph.inDegree_def, TauCeti.ArrowSubgraph.inArcs_def]
  refine Finset.card_bij (fun a _ ↦ (a.1, a.2.1)) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, mem_arcSetToSigma_iff] at ha ⊢
    exact ha
  · intro a₁ _ a₂ _ h
    rcases a₁ with ⟨u₁, v₁, ⟨⟩⟩
    rcases a₂ with ⟨u₂, v₂, ⟨⟩⟩
    injection h with hu hv
    subst hu; subst hv; rfl
  · rintro ⟨u, w⟩ he
    simp only [Finset.mem_filter] at he
    rcases he with ⟨huw, rfl⟩
    exact ⟨⟨u, w, ()⟩, by simp [huw], rfl⟩

/-- Directed reachability in `arcSetToSigma B` is equivalent to `Relation.ReflTransGen` of edge
membership in `B`. -/
theorem directedReachable_arcSetToSigma_iff [DecidableEq V] {B : Finset (V × V)} {s t : V} :
    TauCeti.DirectedReachable (arcSetToSigma B) s t ↔
      Relation.ReflTransGen (fun u w ↦ (u, w) ∈ B) s t := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := TauCeti.reachableWithout_def.mp h
    clear h
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | @cons x y p e ih =>
      rcases e with ⟨⟩
      have hp' : ∀ a ∈ TauCeti.ArrowWalk.arrows (Q := fun _ _ ↦ Unit) p,
          a ∉ (arcSetToSigma B : Set _)ᶜ := fun a ha ↦
        hp a (by simp [TauCeti.ArrowWalk.arrows_cons, ha])
      have heB : (x, y) ∈ B := by
        have hmem : (⟨x, y, ()⟩ : Σ _u _v : V, Unit) ∈ arcSetToSigma B := by
          simpa using hp ⟨x, y, ()⟩ (by simp [TauCeti.ArrowWalk.arrows_cons])
        exact mem_arcSetToSigma_iff.mp hmem
      exact (ih hp').tail heB
  · intro h
    induction h with
    | refl => exact TauCeti.ReachableWithout.refl _ s
    | tail _ he ih =>
      have hmem : (⟨_, _, ()⟩ : Σ _u _v : V, Unit) ∈ arcSetToSigma B :=
        mem_arcSetToSigma_iff.mpr he
      exact ih.tail () (by simpa using hmem)

/-- A finite arc subset `B : Finset (V × V)` is a **spanning arborescence** of a directed graph
`D : Digraph V` rooted at `r : V` if every arc of `B` is an arc of `D` and `arcSetToSigma B` is a
rooted arborescence with root `r` in the sense of `TauCeti.IsRootedArborescence`. -/
@[nolint defsWithUnderscore]
def IsSpanningArborescence [DecidableEq V] (D : Digraph V) (r : V) (B : Finset (V × V)) : Prop :=
  (∀ e ∈ B, D.Adj e.1 e.2) ∧ TauCeti.IsRootedArborescence r (arcSetToSigma B)

/-- Unfolding of `IsSpanningArborescence`. -/
lemma isSpanningArborescence_def [DecidableEq V] (D : Digraph V) (r : V) (B : Finset (V × V)) :
    IsSpanningArborescence D r B =
      ((∀ e ∈ B, D.Adj e.1 e.2) ∧ TauCeti.IsRootedArborescence r (arcSetToSigma B)) := by rfl

/-- Characterization of `IsSpanningArborescence` on finite vertex types via in-degrees and directed
reachability from `r`. -/
theorem isSpanningArborescence_iff_inDegree_and_reachable [Finite V] [DecidableEq V]
    (D : Digraph V) (r : V) (B : Finset (V × V)) :
    IsSpanningArborescence D r B ↔
      (∀ e ∈ B, D.Adj e.1 e.2) ∧
        (B.filter fun e ↦ e.2 = r).card = 0 ∧
        (∀ v ≠ r, (B.filter fun e ↦ e.2 = v).card = 1) ∧
        ∀ v : V, Relation.ReflTransGen (fun u w ↦ (u, w) ∈ B) r v := by
  rw [isSpanningArborescence_def, TauCeti.isRootedArborescence_iff_inDegree_and_reachable]
  simp only [inDegree_arcSetToSigma, directedReachable_arcSetToSigma_iff]

/-- **Lemma 3.6**: A finite undirected simple graph `G` is a tree iff `G`
is connected and has `Fintype.card V - 1` edges (`G.edgeFinset.card + 1 = Fintype.card V`). -/
theorem lemma_tree_iff_card_and_connected [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsTree ↔ G.Connected ∧ G.edgeFinset.card + 1 = Fintype.card V := by
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, SimpleGraph.edgeFinset, Set.toFinset_card]

/-- A directed walk in `B : Finset (V × V)` from `s` to `t`, represented as a list of arcs in `B`
forming a chain from `s` to `t`. -/
@[nolint defsWithUnderscore]
def IsDirectedArcPath (B : Finset (V × V)) (s t : V) (p : List (V × V)) : Prop :=
  (∀ e ∈ p, e ∈ B) ∧
    p.IsChain (fun e₁ e₂ ↦ e₁.2 = e₂.1) ∧
    (∀ e ∈ p.head?, e.1 = s) ∧
    (∀ e ∈ p.getLast?, e.2 = t) ∧
    (p = [] → s = t)

private theorem isDirectedArcPath_append_singleton {B : Finset (V × V)} {r b c : V}
    {p : List (V × V)} (hp : IsDirectedArcPath B r b p) (hbc : (b, c) ∈ B) :
    IsDirectedArcPath B r c (p ++ [(b, c)]) := by
  rcases hp with ⟨hpB, hpchain, hphead, hplast, hpnil⟩
  refine ⟨?_, ?_, ?_, ?_, by simp⟩
  · intro e he
    rcases List.mem_append.mp he with hep | he1
    · exact hpB e hep
    · simp only [List.mem_singleton] at he1; subst he1; exact hbc
  · induction p generalizing r with
    | nil => exact List.isChain_singleton _
    | cons a tl ihp =>
      cases tl with
      | nil =>
        change [a, (b, c)].IsChain (fun e₁ e₂ ↦ e₁.2 = e₂.1)
        rw [List.isChain_cons_cons]
        exact ⟨hplast a (by simp), List.isChain_singleton _⟩
      | cons d tl₂ =>
        have hc' := List.isChain_cons_cons.mp hpchain
        change (a :: d :: (tl₂ ++ [(b, c)])).IsChain (fun e₁ e₂ ↦ e₁.2 = e₂.1)
        rw [List.isChain_cons_cons]
        refine ⟨hc'.1, ihp (r := d.1)
          (fun e he ↦ hpB e (List.mem_cons_of_mem _ he)) hc'.2 ?_ ?_ (by simp)⟩
        · intro e he
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he
          subst he; rfl
        · intro e he
          exact hplast e (by simpa using he)
  · intro e he
    cases hp0 : p with
    | nil =>
      subst hp0
      simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at he
      subst he
      exact (hpnil rfl).symm
    | cons a tl =>
      subst hp0
      simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at he
      subst he
      exact hphead a (by simp)
  · intro e he
    have hgl : (p ++ [(b, c)]).getLast? = some (b, c) := by simp
    rw [hgl] at he
    simp only [Option.mem_def, Option.some.injEq] at he
    subst he; rfl

private theorem isDirectedArcPath_prefix {B : Finset (V × V)} {r w : V}
    {l : List (V × V)} {e : V × V} (hl : IsDirectedArcPath B r w (l ++ [e])) :
    IsDirectedArcPath B r e.1 l := by
  refine ⟨fun a ha ↦ hl.1 a (List.mem_append_left _ ha), ?_, ?_, ?_, ?_⟩
  · cases l with
    | nil => exact List.isChain_nil
    | cons a tl =>
      have hc := hl.2.1
      rw [List.cons_append] at hc
      exact (List.isChain_append.mp hc).1
  · intro a ha
    cases l with
    | nil => simp at ha
    | cons b tl =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha
      subst ha
      exact hl.2.2.1 b (by simp)
  · intro a ha
    cases l using List.reverseRecOn with
    | nil => simp at ha
    | append_singleton l₀ b =>
      simp only [List.getLast?_concat, Option.mem_def, Option.some.injEq] at ha
      subst ha
      have hc := hl.2.1
      rw [List.append_assoc] at hc
      exact (List.isChain_cons_cons.mp (List.isChain_append.mp hc).2.1).1
  · intro hnil
    subst hnil
    exact (hl.2.2.1 e (by simp)).symm

/-- **Lemma 3.7**: For a finite arc set `B : Finset (V × V)` and vertex `r`,
the following three characterizations of an arborescence with root `r` are equivalent:
1. `B` is an arborescence with root `r` (`TauCeti.IsRootedArborescence r (arcSetToSigma B)`),
2. `B` is a connected branching (`TauCeti.IsArborescence (arcSetToSigma B)`, i.e., a branching
   whose underlying undirected graph is connected) and has no arcs entering `r`,
3. `r` has no incoming arcs and there is a unique directed path from `r` to every vertex `v`. -/
theorem lemma_arborescence_tfae [Finite V] [DecidableEq V] (B : Finset (V × V)) (r : V) :
    List.TFAE [
      TauCeti.IsRootedArborescence r (arcSetToSigma B),
      TauCeti.IsBranching (arcSetToSigma B) ∧
        (TauCeti.underlyingMultigraph (arcSetToSigma B)).Connected ∧
        (B.filter fun e ↦ e.2 = r).card = 0,
      (B.filter fun e ↦ e.2 = r).card = 0 ∧ ∀ v : V, ∃! p : List (V × V), IsDirectedArcPath B r v p
    ] := by
  let _ : Fintype V := Fintype.ofFinite V
  have h12 : TauCeti.IsRootedArborescence r (arcSetToSigma B) ↔
      TauCeti.IsBranching (arcSetToSigma B) ∧
        (TauCeti.underlyingMultigraph (arcSetToSigma B)).Connected ∧
        (B.filter fun e ↦ e.2 = r).card = 0 := by
    rw [TauCeti.isRootedArborescence_iff_inDegree_eq_zero, TauCeti.isArborescence_iff,
      inDegree_arcSetToSigma]
    tauto
  have h13 : TauCeti.IsRootedArborescence r (arcSetToSigma B) ↔
      (B.filter fun e ↦ e.2 = r).card = 0 ∧
        ∀ v : V, ∃! p : List (V × V), IsDirectedArcPath B r v p := by
    constructor
    · intro hB
      have hr0 : (B.filter fun e ↦ e.2 = r).card = 0 := by
        rw [← inDegree_arcSetToSigma]
        exact ((TauCeti.isRootedArborescence_iff_inDegree_eq_zero r _).mp hB).2
      refine ⟨hr0, fun v ↦ ?_⟩
      have hex : ∃ p : List (V × V), IsDirectedArcPath B r v p := by
        have hreach : Relation.ReflTransGen (fun u w ↦ (u, w) ∈ B) r v :=
          directedReachable_arcSetToSigma_iff.mp (hB.reachable v)
        induction hreach with
        | refl => exact ⟨[], by simp [IsDirectedArcPath]⟩
        | @tail b c _ hbc ih =>
          obtain ⟨p, hp⟩ := ih
          exact ⟨p ++ [(b, c)], isDirectedArcPath_append_singleton hp hbc⟩
      obtain ⟨p₀, hp₀⟩ := hex
      refine ⟨p₀, hp₀, fun q hq ↦ ?_⟩
      have huniq : ∀ (n : ℕ) (l₁ l₂ : List (V × V)) (w : V),
          l₁.length = n → IsDirectedArcPath B r w l₁ → IsDirectedArcPath B r w l₂ → l₁ = l₂ := by
        intro n
        induction n with
        | zero =>
          intro l₁ l₂ w hlen hl₁ hl₂
          have hl₁0 : l₁ = [] := List.length_eq_zero_iff.mp hlen
          subst hl₁0
          have hwr : r = w := hl₁.2.2.2.2 rfl
          subst hwr
          cases l₂ using List.reverseRecOn with
          | nil => rfl
          | append_singleton l₂' e =>
            have heB : e ∈ B := hl₂.1 e (by simp)
            have her : e.2 = r := hl₂.2.2.2.1 e (by simp)
            have hpos : 0 < (B.filter fun a ↦ a.2 = r).card :=
              Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heB, her⟩⟩
            omega
        | succ m ih =>
          intro l₁ l₂ w hlen hl₁ hl₂
          cases l₁ using List.reverseRecOn with
          | nil => simp at hlen
          | append_singleton l₁' e₁ =>
            simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
            have he₁B : e₁ ∈ B := hl₁.1 e₁ (by simp)
            have he₁w : e₁.2 = w := hl₁.2.2.2.1 e₁ (by simp)
            have hwr : w ≠ r := by
              intro hwr
              have hpos : 0 < (B.filter fun a ↦ a.2 = r).card :=
                Finset.card_pos.mpr ⟨e₁, Finset.mem_filter.mpr ⟨he₁B, he₁w.trans hwr⟩⟩
              omega
            cases l₂ using List.reverseRecOn with
            | nil =>
              exact (hwr (hl₂.2.2.2.2 rfl).symm).elim
            | append_singleton l₂' e₂ =>
              have he₂B : e₂ ∈ B := hl₂.1 e₂ (by simp)
              have he₂w : e₂.2 = w := hl₂.2.2.2.1 e₂ (by simp)
              have hdeg1 : (B.filter fun a ↦ a.2 = w).card = 1 := by
                rw [← inDegree_arcSetToSigma]
                exact hB.inDegree_eq_one_of_ne hwr
              have he_eq : e₁ = e₂ := by
                rw [Finset.card_eq_one] at hdeg1
                obtain ⟨e₀, he₀⟩ := hdeg1
                have h1 : e₁ ∈ ({e₀} : Finset (V × V)) :=
                  he₀ ▸ Finset.mem_filter.mpr ⟨he₁B, he₁w⟩
                have h2 : e₂ ∈ ({e₀} : Finset (V × V)) :=
                  he₀ ▸ Finset.mem_filter.mpr ⟨he₂B, he₂w⟩
                simp only [Finset.mem_singleton] at h1 h2
                exact h1.trans h2.symm
              subst he_eq
              rw [ih l₁' l₂' e₁.1 hlen
                (isDirectedArcPath_prefix hl₁) (isDirectedArcPath_prefix hl₂)]
      exact huniq q.length q p₀ v rfl hq hp₀
    · rintro ⟨hr0, huniq⟩
      rw [TauCeti.isRootedArborescence_iff_inDegree_and_reachable]
      simp only [inDegree_arcSetToSigma, directedReachable_arcSetToSigma_iff]
      refine ⟨hr0, fun v hvr ↦ ?_, fun v ↦ ?_⟩
      · obtain ⟨p, hp, hp_uniq⟩ := huniq v
        cases p using List.reverseRecOn with
        | nil => exact (hvr (hp.2.2.2.2 rfl).symm).elim
        | append_singleton p' e =>
          have heB : e ∈ B := hp.1 e (by simp)
          have hev : e.2 = v := hp.2.2.2.1 e (by simp)
          rw [Finset.card_eq_one]
          refine ⟨e, ?_⟩
          ext f
          simp only [Finset.mem_filter, Finset.mem_singleton]
          refine ⟨fun ⟨hfB, hfv⟩ ↦ ?_, fun hfe ↦ hfe ▸ ⟨heB, hev⟩⟩
          obtain ⟨q, hq, _⟩ := huniq f.1
          have hqf : IsDirectedArcPath B r v (q ++ [f]) :=
            hfv ▸ isDirectedArcPath_append_singleton hq hfB
          have hp_eq : q ++ [f] = p' ++ [e] := hp_uniq (q ++ [f]) hqf
          exact List.singleton_inj.mp (List.append_inj_right' hp_eq rfl)
      · obtain ⟨p, hp, _⟩ := huniq v
        have haux : ∀ (l : List (V × V)) (a b : V),
            IsDirectedArcPath B a b l → Relation.ReflTransGen (fun u w ↦ (u, w) ∈ B) a b := by
          intro l
          induction l with
          | nil =>
            intro a b hl
            rw [hl.2.2.2.2 rfl]
          | cons e tl ih =>
            intro a b hl
            have hea : e.1 = a := hl.2.2.1 e (by simp)
            have heB : (a, e.2) ∈ B := hea ▸ hl.1 e (by simp)
            cases tl with
            | nil =>
              have heb : e.2 = b := hl.2.2.2.1 e (by simp)
              exact heb ▸ Relation.ReflTransGen.single heB
            | cons e₂ tl₂ =>
              have hc := List.isChain_cons.mp hl.2.1
              have hsub : IsDirectedArcPath B e.2 b (e₂ :: tl₂) := by
                refine ⟨fun x hx ↦ hl.1 x (List.mem_cons_of_mem _ hx), hc.2, ?_, ?_, by simp⟩
                · intro x hx
                  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
                  subst hx; exact (hc.1 e₂ (by simp)).symm
                · intro x hx
                  exact hl.2.2.2.1 x (by simpa using hx)
              exact Relation.ReflTransGen.head heB (ih e.2 b hsub)
        exact haux p r v hp
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_finish

/-- Counterexample demonstrating that connectedness cannot be omitted from statement (2) of
Lemma 3.7: the empty arc set on `Bool` is a branching with no arcs entering
`false`, yet it is not an arborescence rooted at `false` because `true` is not reachable from
`false`. -/
theorem counterexample_lemma_arborescence_disconnected :
    let B : Finset (Bool × Bool) := ∅
    TauCeti.IsBranching (arcSetToSigma B) ∧
      (B.filter fun e ↦ e.2 = false).card = 0 ∧
      ¬ TauCeti.IsRootedArborescence false (arcSetToSigma B) := by
  refine ⟨by simp [arcSetToSigma], by simp, fun harb ↦ ?_⟩
  have hreach := harb.reachable true
  rw [directedReachable_arcSetToSigma_iff] at hreach
  rcases Relation.ReflTransGen.cases_head hreach with h_eq | ⟨w, hw, _⟩
  · exact Bool.false_ne_true h_eq
  · simp at hw

end ArborescencePreliminaries

end Papers.arxiv_2202_01772
