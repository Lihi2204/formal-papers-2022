module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Chudnovsky, Paul Seymour, "Proof of a
   conjecture of Plummer and Zha", arXiv:2201.11505, https://arxiv.org/abs/2201.11505, DOI:
   https://doi.org/10.1002/jgt.22926. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2201_11505.Defs

/-!
# Cutset Decompositions for Pentagraphs

Clique cutsets, $P_3$-cutsets, parity star-cutsets, strong parity star-cutsets, isomorphism
invariance, and the implication from clique cutsets to strong parity star-cutsets in pentagraphs
with at least one edge.

## Main declarations

- `Papers.arxiv_2201_11505.IsCliqueCutset`, `Papers.arxiv_2201_11505.HasCliqueCutset`
- `Papers.arxiv_2201_11505.IsP3Cutset`, `Papers.arxiv_2201_11505.HasP3Cutset`,
  `Papers.arxiv_2201_11505.hasP3Cutset_iff_exists_triple`
- `Papers.arxiv_2201_11505.IsParityStarCutset`, `Papers.arxiv_2201_11505.HasParityStarCutset`,
  `Papers.arxiv_2201_11505.IsStrongParityStarCutset`,
  `Papers.arxiv_2201_11505.HasStrongParityStarCutset`
- `Papers.arxiv_2201_11505.IsPentagraph.hasStrongParityStarCutset_of_hasCliqueCutset`

## Source correspondence

All references are to `main.tex` (`arXiv:2201.11505`):
- Lines 122–130: `IsP3Cutset`, `HasP3Cutset`, `IsParityStarCutset`, `HasParityStarCutset`,
  `IsStrongParityStarCutset`, `HasStrongParityStarCutset`.
- Lines 215–217: `IsCliqueCutset`, `HasCliqueCutset`,
  `IsPentagraph.hasStrongParityStarCutset_of_hasCliqueCutset`.

## Formalization Notes

See `README.md#formalization-notes` (none in this module).
-/

public section

namespace Papers.arxiv_2201_11505

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A subset `X : Set V` is a *clique cutset* of `G` if `X` is a clique of `G` and `G \ X`
(`G.induce Xᶜ`) is disconnected (`¬ Preconnected`). -/
def IsCliqueCutset (G : SimpleGraph V) (X : Set V) : Prop :=
  G.IsClique X ∧ ¬ (G.induce Xᶜ).Preconnected

lemma isCliqueCutset_def (G : SimpleGraph V) (X : Set V) :
    IsCliqueCutset G X = (G.IsClique X ∧ ¬ (G.induce Xᶜ).Preconnected) := by rfl

@[simp, grind =]
lemma isCliqueCutset_iff {X : Set V} :
    IsCliqueCutset G X ↔ G.IsClique X ∧ ¬ (G.induce Xᶜ).Preconnected := by rfl

/-- `G` admits a clique cutset if some `X : Set V` is a clique cutset of `G`. -/
def HasCliqueCutset (G : SimpleGraph V) : Prop :=
  ∃ X : Set V, IsCliqueCutset G X

lemma hasCliqueCutset_def (G : SimpleGraph V) :
    HasCliqueCutset G = ∃ X : Set V, IsCliqueCutset G X := by rfl

@[simp, grind =]
lemma hasCliqueCutset_iff :
    HasCliqueCutset G ↔ ∃ X : Set V, IsCliqueCutset G X := by rfl

/-- A subset `X : Set V` is a *$P_3$-cutset* of `G` if `G.induce X` is isomorphic to the
three-vertex path `SimpleGraph.pathGraph 3` and `G \ X` (`G.induce Xᶜ`) is disconnected. -/
def IsP3Cutset (G : SimpleGraph V) (X : Set V) : Prop :=
  Nonempty (G.induce X ≃g pathGraph 3) ∧ ¬ (G.induce Xᶜ).Preconnected

lemma isP3Cutset_def (G : SimpleGraph V) (X : Set V) :
    IsP3Cutset G X =
      (Nonempty (G.induce X ≃g pathGraph 3) ∧ ¬ (G.induce Xᶜ).Preconnected) := by rfl

@[simp, grind =]
lemma isP3Cutset_iff {X : Set V} :
    IsP3Cutset G X ↔
      Nonempty (G.induce X ≃g pathGraph 3) ∧ ¬ (G.induce Xᶜ).Preconnected := by rfl

/-- `G` admits a $P_3$-cutset if some `X : Set V` is a $P_3$-cutset of `G`. -/
def HasP3Cutset (G : SimpleGraph V) : Prop :=
  ∃ X : Set V, IsP3Cutset G X

lemma hasP3Cutset_def (G : SimpleGraph V) :
    HasP3Cutset G = ∃ X : Set V, IsP3Cutset G X := by rfl

@[simp, grind =]
lemma hasP3Cutset_iff :
    HasP3Cutset G ↔ ∃ X : Set V, IsP3Cutset G X := by rfl

/-- Explicit three-vertex characterization of `HasP3Cutset`: there exist $v_1, v_2, v_3$ with
$v_1 \neq v_3$, $v_1 \sim v_2 \sim v_3$, $v_1 \not\sim v_3$, and $G \setminus \{v_1, v_2, v_3\}$
disconnected. -/
lemma hasP3Cutset_iff_exists_triple :
    HasP3Cutset G ↔
      ∃ v₁ v₂ v₃ : V, v₁ ≠ v₃ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ ¬ G.Adj v₁ v₃ ∧
        ¬ (G.induce ({v₁, v₂, v₃} : Set V)ᶜ).Preconnected := by
  constructor
  · rintro ⟨X, ⟨⟨e⟩, hdisc⟩⟩
    let u₁ : X := e.symm 0
    let u₂ : X := e.symm 1
    let u₃ : X := e.symm 2
    have h12 : G.Adj u₁.1 u₂.1 := by
      have : (pathGraph 3).Adj 0 1 := by decide
      exact e.symm.map_adj_iff.mpr this
    have h23 : G.Adj u₂.1 u₃.1 := by
      have : (pathGraph 3).Adj 1 2 := by decide
      exact e.symm.map_adj_iff.mpr this
    have h13 : ¬ G.Adj u₁.1 u₃.1 := by
      have : ¬ (pathGraph 3).Adj 0 2 := by decide
      intro hadj
      exact this (e.symm.map_adj_iff.mp hadj)
    have hne13 : u₁.1 ≠ u₃.1 := by
      intro h
      have : u₁ = u₃ := Subtype.ext h
      have : (0 : Fin 3) = 2 := e.symm.injective this
      omega
    have hX_eq : X = {u₁.1, u₂.1, u₃.1} := by
      ext x
      constructor
      · intro hx
        have hval : e ⟨x, hx⟩ = 0 ∨ e ⟨x, hx⟩ = 1 ∨ e ⟨x, hx⟩ = 2 := by omega
        rcases hval with h0 | h1 | h2
        · have : (⟨x, hx⟩ : X) = u₁ := by simpa [u₁] using congrArg e.symm h0
          exact Or.inl (congrArg Subtype.val this)
        · have : (⟨x, hx⟩ : X) = u₂ := by simpa [u₂] using congrArg e.symm h1
          exact Or.inr (Or.inl (congrArg Subtype.val this))
        · have : (⟨x, hx⟩ : X) = u₃ := by simpa [u₃] using congrArg e.symm h2
          exact Or.inr (Or.inr (congrArg Subtype.val this))
      · rintro (rfl | rfl | rfl)
        · exact u₁.2
        · exact u₂.2
        · exact u₃.2
    refine ⟨u₁.1, u₂.1, u₃.1, hne13, h12, h23, h13, ?_⟩
    rwa [← hX_eq]
  · rintro ⟨v₁, v₂, v₃, hne13, h12, h23, h13, hdisc⟩
    have hne12 : v₁ ≠ v₂ := h12.ne
    have hne23 : v₂ ≠ v₃ := h23.ne
    let X : Set V := {v₁, v₂, v₃}
    let f : Fin 3 → X
      | 0 => ⟨v₁, by simp [X]⟩
      | 1 => ⟨v₂, by simp [X]⟩
      | 2 => ⟨v₃, by simp [X]⟩
    have hbij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro i j hij
        have hv : (f i).1 = (f j).1 := congrArg Subtype.val hij
        fin_cases i <;> fin_cases j <;> dsimp only [f] at hv
        · rfl
        · exact absurd hv hne12
        · exact absurd hv hne13
        · exact absurd hv.symm hne12
        · rfl
        · exact absurd hv hne23
        · exact absurd hv.symm hne13
        · exact absurd hv.symm hne23
        · rfl
      · rintro ⟨x, hx⟩
        rcases (by simpa [X] using hx : x = v₁ ∨ x = v₂ ∨ x = v₃) with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    let eqv : Fin 3 ≃ X := Equiv.ofBijective f hbij
    have iso : pathGraph 3 ≃g G.induce X :=
      { eqv with
        map_rel_iff' := by
          intro i j
          fin_cases i <;> fin_cases j <;>
            simp [eqv, f, pathGraph_adj, h12, h12.symm, h23, h23.symm, h13,
              show ¬ G.Adj v₃ v₁ from fun h ↦ h13 h.symm] }
    exact ⟨X, ⟨iso.symm⟩, hdisc⟩

/-- A subset `X : Set V` is a *parity star-cutset* of `G` if `G \ X` is disconnected and there exist
a center `x ∈ X` adjacent to every other vertex in `X` and a connected component `A` of `G \ X` such
that every two distinct vertices of `X \ {x}` are joined in `G` by an induced path of even length
with interior contained in `V(A)`. -/
def IsParityStarCutset (G : SimpleGraph V) (X : Set V) : Prop :=
  ¬ (G.induce Xᶜ).Preconnected ∧
    ∃ x ∈ X, (∀ y ∈ X, y ≠ x → G.Adj x y) ∧
      ∃ A : (G.induce Xᶜ).ConnectedComponent,
        ∀ y ∈ X \ {x}, ∀ z ∈ X \ {x}, y ≠ z →
          ∃ p : G.Walk y z, IsInducedPath p ∧ Even p.length ∧
            interiorVerts p ⊆ Subtype.val '' A.supp

lemma isParityStarCutset_def (G : SimpleGraph V) (X : Set V) :
    IsParityStarCutset G X =
      (¬ (G.induce Xᶜ).Preconnected ∧
        ∃ x ∈ X, (∀ y ∈ X, y ≠ x → G.Adj x y) ∧
          ∃ A : (G.induce Xᶜ).ConnectedComponent,
            ∀ y ∈ X \ {x}, ∀ z ∈ X \ {x}, y ≠ z →
              ∃ p : G.Walk y z, IsInducedPath p ∧ Even p.length ∧
                interiorVerts p ⊆ Subtype.val '' A.supp) := by rfl

@[simp, grind =]
lemma isParityStarCutset_iff {X : Set V} :
    IsParityStarCutset G X ↔
      ¬ (G.induce Xᶜ).Preconnected ∧
        ∃ x ∈ X, (∀ y ∈ X, y ≠ x → G.Adj x y) ∧
          ∃ A : (G.induce Xᶜ).ConnectedComponent,
            ∀ y ∈ X \ {x}, ∀ z ∈ X \ {x}, y ≠ z →
              ∃ p : G.Walk y z, IsInducedPath p ∧ Even p.length ∧
                interiorVerts p ⊆ Subtype.val '' A.supp := by rfl

/-- `G` admits a parity star-cutset if some `X : Set V` is a parity star-cutset of `G`. -/
def HasParityStarCutset (G : SimpleGraph V) : Prop :=
  ∃ X : Set V, IsParityStarCutset G X

lemma hasParityStarCutset_def (G : SimpleGraph V) :
    HasParityStarCutset G = ∃ X : Set V, IsParityStarCutset G X := by rfl

@[simp, grind =]
lemma hasParityStarCutset_iff :
    HasParityStarCutset G ↔ ∃ X : Set V, IsParityStarCutset G X := by rfl

/-- A subset `X : Set V` is a *strong parity star-cutset* of `G` if it is a parity star-cutset in
which the component `A` of `G \ X` can be chosen so that the center `x ∈ X` also has a neighbour in
`V(A)`. -/
def IsStrongParityStarCutset (G : SimpleGraph V) (X : Set V) : Prop :=
  ¬ (G.induce Xᶜ).Preconnected ∧
    ∃ x ∈ X, (∀ y ∈ X, y ≠ x → G.Adj x y) ∧
      ∃ A : (G.induce Xᶜ).ConnectedComponent,
        (∃ a ∈ Subtype.val '' A.supp, G.Adj x a) ∧
          ∀ y ∈ X \ {x}, ∀ z ∈ X \ {x}, y ≠ z →
            ∃ p : G.Walk y z, IsInducedPath p ∧ Even p.length ∧
              interiorVerts p ⊆ Subtype.val '' A.supp

lemma isStrongParityStarCutset_def (G : SimpleGraph V) (X : Set V) :
    IsStrongParityStarCutset G X =
      (¬ (G.induce Xᶜ).Preconnected ∧
        ∃ x ∈ X, (∀ y ∈ X, y ≠ x → G.Adj x y) ∧
          ∃ A : (G.induce Xᶜ).ConnectedComponent,
            (∃ a ∈ Subtype.val '' A.supp, G.Adj x a) ∧
              ∀ y ∈ X \ {x}, ∀ z ∈ X \ {x}, y ≠ z →
                ∃ p : G.Walk y z, IsInducedPath p ∧ Even p.length ∧
                  interiorVerts p ⊆ Subtype.val '' A.supp) := by rfl

@[simp, grind =]
lemma isStrongParityStarCutset_iff {X : Set V} :
    IsStrongParityStarCutset G X ↔
      ¬ (G.induce Xᶜ).Preconnected ∧
        ∃ x ∈ X, (∀ y ∈ X, y ≠ x → G.Adj x y) ∧
          ∃ A : (G.induce Xᶜ).ConnectedComponent,
            (∃ a ∈ Subtype.val '' A.supp, G.Adj x a) ∧
              ∀ y ∈ X \ {x}, ∀ z ∈ X \ {x}, y ≠ z →
                ∃ p : G.Walk y z, IsInducedPath p ∧ Even p.length ∧
                  interiorVerts p ⊆ Subtype.val '' A.supp := by rfl

/-- `G` admits a strong parity star-cutset if some `X : Set V` is a strong parity star-cutset of
`G`. -/
def HasStrongParityStarCutset (G : SimpleGraph V) : Prop :=
  ∃ X : Set V, IsStrongParityStarCutset G X

lemma hasStrongParityStarCutset_def (G : SimpleGraph V) :
    HasStrongParityStarCutset G = ∃ X : Set V, IsStrongParityStarCutset G X := by rfl

@[simp, grind =]
lemma hasStrongParityStarCutset_iff :
    HasStrongParityStarCutset G ↔ ∃ X : Set V, IsStrongParityStarCutset G X := by rfl

/-- Every strong parity star-cutset is a parity star-cutset. -/
lemma IsStrongParityStarCutset.isParityStarCutset {X : Set V}
    (h : IsStrongParityStarCutset G X) : IsParityStarCutset G X := by
  rcases h with ⟨hdisc, x, hx, hstar, A, _, heven⟩
  exact ⟨hdisc, x, hx, hstar, A, heven⟩

/-- Every graph admitting a strong parity star-cutset admits a parity star-cutset. -/
lemma HasStrongParityStarCutset.hasParityStarCutset (h : HasStrongParityStarCutset G) :
    HasParityStarCutset G :=
  let ⟨X, hX⟩ := h
  ⟨X, hX.isParityStarCutset⟩

/-- If `G` is disconnected (`¬ G.Preconnected`) and has an edge `G.Adj u v`, then `{u}` is a strong
parity star-cutset of `G`. -/
private lemma hasStrongParityStarCutset_of_not_preconnected_of_adj {u v : V}
    (hdisc : ¬ G.Preconnected) (hadj : G.Adj u v) : HasStrongParityStarCutset G := by
  have huv : v ≠ u := hadj.ne.symm
  have hnot_all : ¬ ∀ w : V, G.Reachable u w := by
    intro hall
    exact hdisc fun a b ↦ (hall a).symm.trans (hall b)
  obtain ⟨w, hnw⟩ := not_forall.mp hnot_all
  have hwu : w ≠ u := by
    rintro rfl
    exact hnw (SimpleGraph.Reachable.refl w)
  have hdisc' : ¬ (G.induce ({u} : Set V)ᶜ).Preconnected := by
    intro hpre
    have hreach := hpre ⟨v, huv⟩ ⟨w, hwu⟩
    exact hnw (SimpleGraph.Reachable.trans ⟨hadj.toWalk⟩
      (hreach.map (Embedding.induce _).toHom))
  refine ⟨{u}, hdisc', u, Set.mem_singleton u,
    fun y hy hne ↦ absurd (Set.eq_of_mem_singleton hy) hne,
    (G.induce ({u} : Set V)ᶜ).connectedComponentMk ⟨v, huv⟩, ?_, ?_⟩
  · exact ⟨v, ⟨⟨v, huv⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩, hadj⟩
  · intro y hy
    simp at hy

/-- In a pentagraph `G` that has at least one edge, if `G` admits a clique cutset then `G` admits a
strong parity star-cutset. -/
theorem IsPentagraph.hasStrongParityStarCutset_of_hasCliqueCutset (hG : IsPentagraph G)
    {u₀ v₀ : V} (hedge : G.Adj u₀ v₀) (hcut : HasCliqueCutset G) :
    HasStrongParityStarCutset G := by
  by_cases hpre : G.Preconnected
  · rcases hcut with ⟨X, hclique, hdisc⟩
    rcases Set.eq_empty_or_nonempty X with rfl | ⟨x, hx⟩
    · exfalso
      apply hdisc
      intro a b
      obtain ⟨p⟩ := hpre a.1 b.1
      exact ⟨p.induce (∅ : Set V)ᶜ fun _ _ h ↦ h⟩
    · by_cases hsub : X = {x}
      · subst hsub
        have hnot_iso : ∃ a : V, a ≠ x ∧ G.Adj x a := by
          by_contra! hiso
          have hu₀x : u₀ ≠ x := fun h ↦ hiso v₀ (h ▸ hedge.ne.symm) (h ▸ hedge)
          obtain ⟨p⟩ := hpre u₀ x
          have : ∀ z b (r : G.Walk z b), b = x → z ≠ x → False := by
            intro z b r hb hzx
            induction r with
            | nil => exact hzx hb
            | @cons a b' _ hab r' ih =>
              by_cases hb' : b' = x
              · subst hb'
                exact hiso a hzx hab.symm
              · exact ih hb hb'
          exact this u₀ x p rfl hu₀x
        rcases hnot_iso with ⟨a, hax, hadj⟩
        refine ⟨{x}, hdisc, x, Set.mem_singleton x,
          fun y hy hne ↦ absurd (Set.eq_of_mem_singleton hy) hne,
          (G.induce ({x} : Set V)ᶜ).connectedComponentMk ⟨a, hax⟩,
          ⟨a, ⟨⟨a, hax⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩, hadj⟩, ?_⟩
        intro y hy
        simp at hy
      · obtain ⟨y, hy, hyx⟩ : ∃ y ∈ X, y ≠ x := by
          by_contra! hall
          apply hsub
          ext z
          exact ⟨fun hz ↦ Set.mem_singleton_iff.mpr (hall z hz),
            fun hz ↦ Set.mem_singleton_iff.mp hz ▸ hx⟩
        have hX_pair : X = {x, y} := by
          ext z
          constructor
          · intro hz
            rcases hG.eq_or_eq_or_eq_of_isClique hclique hx hy hz with hxy | hyz | hzx
            · exact absurd hxy.symm hyx
            · simp [hyz.symm]
            · simp [hzx]
          · rintro (rfl | rfl) <;> assumption
        obtain ⟨u₁, _, _⟩ : ∃ u₁ u₂ : (Xᶜ : Set V), ¬ (G.induce Xᶜ).Reachable u₁ u₂ := by
          simpa [SimpleGraph.Preconnected] using hdisc
        have hex_nbr : ∃ z ∈ X, ∃ a : (Xᶜ : Set V), G.Adj z a.1 := by
          obtain ⟨p⟩ := hpre u₁.1 x
          have : ∀ w t (q : G.Walk w t), t ∈ X → w ∈ Xᶜ →
              ∃ z ∈ X, ∃ a : (Xᶜ : Set V), G.Adj z a.1 := by
            intro w t q ht hw
            induction q with
            | nil => exact absurd ht hw
            | @cons b c _ hbc r ih =>
              by_cases hc : c ∈ X
              · exact ⟨c, hc, ⟨b, hw⟩, hbc.symm⟩
              · exact ih ht hc
          exact this u₁.1 x p hx u₁.2
        rcases hex_nbr with ⟨z, hz, a, hza⟩
        have hzx_or : z = x ∨ z = y := by simpa [hX_pair] using hz
        rcases hzx_or with hzx | hzy
        · refine ⟨X, hdisc, x, hx, fun w hw hwx ↦ hclique hx hw hwx.symm,
            (G.induce Xᶜ).connectedComponentMk a,
            ⟨a.1, ⟨a, ConnectedComponent.connectedComponentMk_mem, rfl⟩, hzx ▸ hza⟩, ?_⟩
          intro w₁ hw₁ w₂ hw₂ hne
          have hw₁' : w₁ = y := by
            rcases (by simpa [hX_pair] using hw₁.1 : w₁ = x ∨ w₁ = y) with h | h
            · exact absurd h hw₁.2
            · exact h
          have hw₂' : w₂ = y := by
            rcases (by simpa [hX_pair] using hw₂.1 : w₂ = x ∨ w₂ = y) with h | h
            · exact absurd h hw₂.2
            · exact h
          exact absurd (hw₁'.trans hw₂'.symm) hne
        · refine ⟨X, hdisc, y, hy, fun w hw hwy ↦ hclique hy hw hwy.symm,
            (G.induce Xᶜ).connectedComponentMk a,
            ⟨a.1, ⟨a, ConnectedComponent.connectedComponentMk_mem, rfl⟩, hzy ▸ hza⟩, ?_⟩
          intro w₁ hw₁ w₂ hw₂ hne
          have hw₁' : w₁ = x := by
            rcases (by simpa [hX_pair] using hw₁.1 : w₁ = x ∨ w₁ = y) with h | h
            · exact h
            · exact absurd h hw₁.2
          have hw₂' : w₂ = x := by
            rcases (by simpa [hX_pair] using hw₂.1 : w₂ = x ∨ w₂ = y) with h | h
            · exact h
            · exact absurd h hw₂.2
          exact absurd (hw₁'.trans hw₂'.symm) hne
  · exact hasStrongParityStarCutset_of_not_preconnected_of_adj hpre hedge

end Papers.arxiv_2201_11505
