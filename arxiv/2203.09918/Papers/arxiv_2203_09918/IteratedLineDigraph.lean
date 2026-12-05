module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josep Fàbrega, Jaume Martí-Farré, Xavier
   Munoz, "Distance-layer structure of the De Bruijn and Kautz digraphs: analysis and
   application to deflection routing (with examples and remarks)", arXiv:2203.09918,
   https://arxiv.org/abs/2203.09918. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09918.Digraphs
public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Digraph.Basic

/-!
# Iterated Line Digraphs for De Bruijn and Kautz Networks

This module formalizes the line digraph `lineDigraph G`, the recursively defined `k`-iterated
line digraph `iterLineDigraph G k`, and the classical characterizations of De Bruijn and Kautz
digraphs as iterated line digraphs under standard Lean axioms.

## Main declarations

- `LineDigraphVertex`, `lineDigraph`, `lineDigraph_adj`, `lineDigraphIso`:
  arc-vertex carrier, line digraph adjacency `(x, y) → (z, t)` iff `y = z`, and functoriality
  along digraph isomorphisms.
- `iterLinePair`, `IterLineVertex`, `iterLineDigraph`, `iterLineDigraph_zero`,
  `iterLineDigraph_succ`, `iterLineDigraphIso`:
  recursive `k`-iterated line digraph construction `L^k(G)` and isomorphism invariance.
- `deBruijnDigraphOneIso`, `kautzDigraphOneIso`, `deBruijnDigraphLineIso`,
  `kautzDigraphLineIso`, `deBruijnDigraphIterLineIso`, `kautzDigraphIterLineIso`,
  `networkDigraphDeBruijnIterLineIso`, `networkDigraphKautzIterLineIso`:
  isomorphisms identifying `B(α, 1)` with `Digraph.completeDigraph α`, `K(α, 1)` with
  `(Digraph.completeDigraph α).loopless`, one-step line-digraph shifts `B(α, k + 1) ≃ L(B(α, k))`
  and `K(α, k + 1) ≃ L(K(α, k))` for `1 ≤ k`, and iterated identifications
  `B(α, D) ≃ L^{D - 1}(K_α^∘)` and `K(α, D) ≃ L^{D - 1}(K_α)` for `1 ≤ D`.
- `iterLine_deBruijn_finTwo_witness`, `iterLine_kautz_finThree_witness`:
  concrete non-vacuity and degree/diameter/looplessness checks on `Fin 2` and `Fin 3`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.09918`), Section 5
(lines 1429–1430):
- Line digraph `L(G_0)` and iterated line digraph `L^k(G_0)`: `LineDigraphVertex`, `lineDigraph`,
  `iterLinePair`, `iterLineDigraph`.
- `B(d, D) = L^{D-1}(G_0)` where `G_0` is the complete symmetric digraph with loops:
  `deBruijnDigraphOneIso`, `deBruijnDigraphLineIso`, `deBruijnDigraphIterLineIso`,
  `networkDigraphDeBruijnIterLineIso`.
- `K(d, D) = L^{D-1}(G_0)` where `G_0` is the complete symmetric loopless digraph:
  `kautzDigraphOneIso`, `kautzDigraphLineIso`, `kautzDigraphIterLineIso`,
  `networkDigraphKautzIterLineIso`.

## Formalization Notes

None in this section.
-/

@[expose] public section

namespace Papers.arxiv_2203_09918

section LineDigraph

/-- Vertex type of the line digraph `L(G)`: directed arcs `(x, y)` of `G`. -/
def LineDigraphVertex {V : Type*} (G : Digraph V) : Type _ :=
  { p : V × V // G.Adj p.1 p.2 }

namespace LineDigraphVertex

/-- Extensionality for `LineDigraphVertex`: two arcs are equal if their endpoints match. -/
@[ext]
lemma ext {V : Type*} {G : Digraph V} {e₁ e₂ : LineDigraphVertex G}
    (h₁ : e₁.1.1 = e₂.1.1) (h₂ : e₁.1.2 = e₂.1.2) : e₁ = e₂ :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- Decidable equality on `LineDigraphVertex G` induced by decidable equality on `V`. -/
instance instDecidableEq {V : Type*} [DecidableEq V] (G : Digraph V) :
    DecidableEq (LineDigraphVertex G) :=
  fun e₁ e₂ ↦ decidable_of_iff (e₁.1.1 = e₂.1.1 ∧ e₁.1.2 = e₂.1.2)
    ⟨fun ⟨h₁, h₂⟩ ↦ ext h₁ h₂, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- Finite vertex instance on `LineDigraphVertex G` when `V` is finite. -/
noncomputable instance instFintype {V : Type*} [Fintype V] (G : Digraph V) :
    Fintype (LineDigraphVertex G) := by
  classical exact Subtype.fintype (fun p : V × V ↦ G.Adj p.1 p.2)

end LineDigraphVertex

/-- The line digraph `L(G)` of a digraph `G`: an arc `(x, y)` is adjacent to `(z, t)` iff
`y = z`. -/
def lineDigraph {V : Type*} (G : Digraph V) : Digraph (LineDigraphVertex G) where
  Adj e₁ e₂ := e₁.1.2 = e₂.1.1

/-- Definitional unfolding of `lineDigraph`. -/
lemma lineDigraph_def {V : Type*} (G : Digraph V) :
    lineDigraph G = ⟨fun e₁ e₂ ↦ e₁.1.2 = e₂.1.1⟩ :=
  rfl

/-- Adjacency in `lineDigraph G`: `(x, y)` is adjacent to `(z, t)` iff `y = z`. -/
@[simp, grind =]
theorem lineDigraph_adj {V : Type*} {G : Digraph V} (e₁ e₂ : LineDigraphVertex G) :
    (lineDigraph G).Adj e₁ e₂ ↔ e₁.1.2 = e₂.1.1 :=
  Iff.rfl

/-- Decidability of adjacency in `lineDigraph G` when `V` has decidable equality. -/
instance instDecidableRelLineDigraphAdj {V : Type*} [DecidableEq V] (G : Digraph V) :
    DecidableRel (lineDigraph G).Adj :=
  fun e₁ e₂ ↦ inferInstanceAs (Decidable (e₁.1.2 = e₂.1.1))

/-- The line digraph of `G` is loopless if and only if `G` is loopless. -/
theorem isLoopless_lineDigraph_iff {V : Type*} (G : Digraph V) :
    (lineDigraph G).IsLoopless ↔ G.IsLoopless := by
  constructor
  · intro h v hv
    exact h ⟨(v, v), hv⟩ rfl
  · intro h e he
    rw [lineDigraph_adj] at he
    exact h e.1.1 (he ▸ e.2)

/-- Outdegree of an arc `(x, y)` in `lineDigraph G` equals the outdegree of `y` in `G`. -/
theorem outDegree_lineDigraph {V : Type*} [Fintype V] (G : Digraph V)
    (e : LineDigraphVertex G) : (lineDigraph G).outDegree e = G.outDegree e.1.2 := by
  classical
  let eqv : { e' : LineDigraphVertex G // (lineDigraph G).Adj e e' } ≃
      { w : V // G.Adj e.1.2 w } :=
    { toFun := fun ⟨e', he'⟩ ↦ ⟨e'.1.2, by rw [lineDigraph_adj] at he'; rw [he']; exact e'.2⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨⟨(e.1.2, w), hw⟩, rfl⟩
      left_inv := fun ⟨e', he'⟩ ↦ by
        apply Subtype.ext
        exact LineDigraphVertex.ext ((lineDigraph_adj e e').mp he') rfl
      right_inv := fun _ ↦ rfl }
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter,
    ← Fintype.card_subtype, ← Fintype.card_subtype]
  convert Fintype.card_congr eqv

/-- Indegree of an arc `(x, y)` in `lineDigraph G` equals the indegree of `x` in `G`. -/
theorem inDegree_lineDigraph {V : Type*} [Fintype V] (G : Digraph V)
    (e : LineDigraphVertex G) : (lineDigraph G).inDegree e = G.inDegree e.1.1 := by
  classical
  let eqv : { e' : LineDigraphVertex G // (lineDigraph G).Adj e' e } ≃
      { u : V // G.Adj u e.1.1 } :=
    { toFun := fun ⟨e', he'⟩ ↦ ⟨e'.1.1, by rw [lineDigraph_adj] at he'; rw [← he']; exact e'.2⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨⟨(u, e.1.1), hu⟩, rfl⟩
      left_inv := fun ⟨e', he'⟩ ↦ by
        apply Subtype.ext
        exact LineDigraphVertex.ext rfl ((lineDigraph_adj e' e).mp he').symm
      right_inv := fun _ ↦ rfl }
  rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter,
    ← Fintype.card_subtype, ← Fintype.card_subtype]
  convert Fintype.card_congr eqv

/-- If `G` is `d`-regular, then `lineDigraph G` is also `d`-regular. -/
theorem isRegularOfDegree_lineDigraph {V : Type*} [Fintype V] {G : Digraph V} {d : ℕ}
    (hG : G.IsRegularOfDegree d) : (lineDigraph G).IsRegularOfDegree d := by
  rw [Digraph.isRegularOfDegree_iff] at hG ⊢
  intro e
  exact ⟨(outDegree_lineDigraph G e).trans (hG e.1.2).1,
    (inDegree_lineDigraph G e).trans (hG e.1.1).2⟩

/-- Functoriality of `lineDigraph`: a digraph isomorphism `G.Iso H` induces a digraph
isomorphism `(lineDigraph G).Iso (lineDigraph H)`. -/
def lineDigraphIso {V W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H) :
    (lineDigraph G).Iso (lineDigraph H) where
  toFun e := ⟨(φ e.1.1, φ e.1.2), φ.map_rel_iff.mpr e.2⟩
  invFun e := ⟨(φ.symm e.1.1, φ.symm e.1.2), φ.symm.map_rel_iff.mpr e.2⟩
  left_inv e := by ext <;> simp
  right_inv e := by ext <;> simp
  map_rel_iff' := φ.injective.eq_iff

/-- Forward action of `lineDigraphIso φ` on an arc `(x, y)` of `G`. -/
@[simp]
theorem lineDigraphIso_apply {V W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (e : LineDigraphVertex G) :
    lineDigraphIso φ e = ⟨(φ e.1.1, φ e.1.2), φ.map_rel_iff.mpr e.2⟩ :=
  rfl

/-- Inverse action of `lineDigraphIso φ` on an arc `(z, t)` of `H`. -/
@[simp]
theorem lineDigraphIso_symm_apply {V W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (e : LineDigraphVertex H) :
    (lineDigraphIso φ).symm e = ⟨(φ.symm e.1.1, φ.symm e.1.2), φ.symm.map_rel_iff.mpr e.2⟩ :=
  rfl

end LineDigraph

section IteratedLineDigraph

/-- Recursive Sigma step building the vertex type and digraph of the `k`-iterated line digraph
`L^k(G)` in a single universe-polymorphic recursion. -/
def iterLinePair.{u} {V : Type u} (G : Digraph V) : ℕ → Σ W : Type u, Digraph W
  | 0 => ⟨V, G⟩
  | k + 1 =>
    let prev := iterLinePair G k
    ⟨LineDigraphVertex prev.2, lineDigraph prev.2⟩

/-- Vertex type of the `k`-iterated line digraph `L^k(G)`. -/
abbrev IterLineVertex.{u} {V : Type u} (G : Digraph V) (k : ℕ) : Type u :=
  (iterLinePair G k).1

/-- The `k`-iterated line digraph `L^k(G)`, defined recursively by `L^0(G) = G` and
`L^{k+1}(G) = L(L^k(G))`. -/
def iterLineDigraph.{u} {V : Type u} (G : Digraph V) (k : ℕ) : Digraph (IterLineVertex G k) :=
  (iterLinePair G k).2

/-- Decidable equality on `IterLineVertex G k` induced by decidable equality on `V`. -/
instance instDecidableEqIterLineVertex {V : Type*} [DecidableEq V] (G : Digraph V) :
    (k : ℕ) → DecidableEq (IterLineVertex G k)
  | 0 => inferInstanceAs (DecidableEq V)
  | k + 1 =>
    let _ := instDecidableEqIterLineVertex G k
    LineDigraphVertex.instDecidableEq (iterLineDigraph G k)

/-- Finite vertex instance on `IterLineVertex G k` when `V` is finite. -/
noncomputable instance instFintypeIterLineVertex {V : Type*} [Fintype V] (G : Digraph V) :
    (k : ℕ) → Fintype (IterLineVertex G k)
  | 0 => inferInstanceAs (Fintype V)
  | k + 1 =>
    let _ := instFintypeIterLineVertex G k
    LineDigraphVertex.instFintype (iterLineDigraph G k)

/-- Base case `L^0(G) = G`. -/
theorem iterLineDigraph_zero {V : Type*} (G : Digraph V) : iterLineDigraph G 0 = G :=
  rfl

/-- Recursive step `L^{k+1}(G) = L(L^k(G))`. -/
theorem iterLineDigraph_succ {V : Type*} (G : Digraph V) (k : ℕ) :
    iterLineDigraph G (k + 1) = lineDigraph (iterLineDigraph G k) :=
  rfl

/-- Digraph isomorphism invariance for iterated line digraphs: `G.Iso H` induces
`(iterLineDigraph G k).Iso (iterLineDigraph H k)` for all `k`. -/
def iterLineDigraphIso {V W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H) :
    (k : ℕ) → (iterLineDigraph G k).Iso (iterLineDigraph H k)
  | 0 => φ
  | k + 1 => lineDigraphIso (iterLineDigraphIso φ k)

/-- Base case `k = 0` of `iterLineDigraphIso`. -/
theorem iterLineDigraphIso_zero {V W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H) :
    iterLineDigraphIso φ 0 = φ :=
  rfl

/-- Recursive step `k + 1` of `iterLineDigraphIso`. -/
theorem iterLineDigraphIso_succ {V W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    (k : ℕ) : iterLineDigraphIso φ (k + 1) = lineDigraphIso (iterLineDigraphIso φ k) :=
  rfl

/-- `L^k(G)` is loopless if and only if `G` is loopless. -/
theorem isLoopless_iterLineDigraph_iff {V : Type*} (G : Digraph V) (k : ℕ) :
    (iterLineDigraph G k).IsLoopless ↔ G.IsLoopless := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (lineDigraph (iterLineDigraph G k)).IsLoopless ↔ G.IsLoopless
    rw [isLoopless_lineDigraph_iff, ih]

/-- If `G` is `d`-regular, then `iterLineDigraph G k` is `d`-regular for every `k`. -/
theorem isRegularOfDegree_iterLineDigraph {V : Type*} [Fintype V] {G : Digraph V} {d : ℕ}
    (hG : G.IsRegularOfDegree d) (k : ℕ) : (iterLineDigraph G k).IsRegularOfDegree d := by
  induction k with
  | zero => exact hG
  | succ k ih =>
    change (lineDigraph (iterLineDigraph G k)).IsRegularOfDegree d
    exact isRegularOfDegree_lineDigraph ih

end IteratedLineDigraph

section DeBruijnAndKautzLineDigraphs

/-- Base isomorphism: the `1`-dimensional De Bruijn digraph `deBruijnDigraph α 1` is isomorphic
to the complete symmetric digraph with self-loops `Digraph.completeDigraph α`. -/
def deBruijnDigraphOneIso (α : Type*) :
    (deBruijnDigraph α 1).Iso (Digraph.completeDigraph α) where
  toFun u := u.val[0]'(by rw [u.length_val]; omega)
  invFun a := DeBruijnVertex.mk [a] rfl
  left_inv u := by
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp u.length_val
    ext1; simp [ha]
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp u.length_val
    rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take (le_refl 1),
      Digraph.completeDigraph_eq_top, ha]
    simp

/-- Base isomorphism: the `1`-dimensional Kautz digraph `Digraph.kautzDigraph α 1` is isomorphic
to the complete symmetric digraph without self-loops `(Digraph.completeDigraph α).loopless`. -/
def kautzDigraphOneIso (α : Type*) :
    (Digraph.kautzDigraph α 1).Iso (Digraph.completeDigraph α).loopless where
  toFun u := u.val[0]'(by rw [u.length_val]; omega)
  invFun a := Digraph.KautzVertex.mk [a] rfl (.singleton a)
  left_inv u := by
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp u.length_val
    ext1; simp [ha]
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp u.length_val
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp v.length_val
    rw [Digraph.loopless_adj, Digraph.completeDigraph_eq_top, Digraph.kautzDigraph_adj,
      Digraph.kautzAdj_iff_drop_eq_take (le_refl 1)]
    simp only [Digraph.top_adj, true_and]
    change u.val[0]'(by rw [u.length_val]; omega) ≠ v.val[0]'(by rw [v.length_val]; omega) ↔ _
    simp [ha, hb]

/-- One-step line-digraph isomorphism for De Bruijn digraphs: for `1 ≤ k`,
`deBruijnDigraph α (k + 1)` is isomorphic to `lineDigraph (deBruijnDigraph α k)`. -/
def deBruijnDigraphLineIso (α : Type*) {k : ℕ} (hk : 1 ≤ k) :
    (deBruijnDigraph α (k + 1)).Iso (lineDigraph (deBruijnDigraph α k)) where
  toFun w :=
    ⟨(DeBruijnVertex.mk (w.val.take k) (List.length_take_of_le (by simp [w.length_val])),
      DeBruijnVertex.mk (w.val.drop 1) (by simp [w.length_val])), by
      rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take hk]
      simp [List.drop_take]⟩
  invFun e :=
    DeBruijnVertex.mk (e.1.1.val.take 1 ++ e.1.2.val) (by
      have h1 : (e.1.1.val.take 1).length = 1 :=
        List.length_take_of_le (by rw [e.1.1.length_val]; exact hk)
      simp [h1, e.1.2.length_val, Nat.add_comm])
  left_inv w := by
    ext1
    change (w.val.take k).take 1 ++ w.val.drop 1 = w.val
    rw [List.take_take, min_eq_left hk, List.take_append_drop]
  right_inv e := by
    obtain ⟨x, a, b, hu, hv⟩ := e.2
    apply LineDigraphVertex.ext <;> apply DeBruijnVertex.ext
    · change (e.1.1.val.take 1 ++ e.1.2.val).take k = e.1.1.val
      have hx : x.length = k - 1 := by
        have hl := e.1.1.length_val
        rw [hu, List.length_cons] at hl
        omega
      rw [hu, hv]
      simp only [List.take_succ_cons, List.take_zero, List.singleton_append]
      rw [← List.cons_append, List.take_left' (by simp [hx]; omega)]
    · change (e.1.1.val.take 1 ++ e.1.2.val).drop 1 = e.1.2.val
      have h1 : (e.1.1.val.take 1).length = 1 :=
        List.length_take_of_le (by rw [e.1.1.length_val]; exact hk)
      exact List.drop_left' h1
  map_rel_iff' {w₁ w₂} := by
    rw [lineDigraph_adj, deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take (by omega),
      DeBruijnVertex.ext_iff, Nat.add_sub_cancel]
    rfl

/-- One-step line-digraph isomorphism for Kautz digraphs: for `1 ≤ k`,
`Digraph.kautzDigraph α (k + 1)` is isomorphic to `lineDigraph (Digraph.kautzDigraph α k)`. -/
def kautzDigraphLineIso (α : Type*) {k : ℕ} (hk : 1 ≤ k) :
    (Digraph.kautzDigraph α (k + 1)).Iso (lineDigraph (Digraph.kautzDigraph α k)) where
  toFun w :=
    let u := Digraph.KautzVertex.mk (w.val.take k)
      (List.length_take_of_le (by simp [w.length_val])) (w.isChain_val.take k)
    let v := Digraph.KautzVertex.mk (w.val.drop 1)
      (by simp [w.length_val]) (w.isChain_val.drop 1)
    ⟨(u, v), by
      rw [Digraph.kautzDigraph_adj, Digraph.kautzAdj_iff_drop_eq_take hk]
      refine ⟨by simp [u, v, List.drop_take], ?_⟩
      have hu_len : u.val.length = k := u.length_val
      have hv_len : v.val.length = k := v.length_val
      have hu_ne : u.val ≠ [] := by intro h; rw [h, List.length_nil] at hu_len; omega
      have hv_ne : v.val ≠ [] := by intro h; rw [h, List.length_nil] at hv_len; omega
      rw [List.getLast?_eq_some_getLast hu_ne, List.getLast?_eq_some_getLast hv_ne,
        ne_eq, Option.some.injEq, List.getLast_eq_getElem, List.getLast_eq_getElem]
      have hu_last : u.val[u.val.length - 1]'(by omega) = w.val[k - 1]'(by
          rw [w.length_val]; omega) := by
        simp [u, List.getElem_take]
      have hv_last : v.val[v.val.length - 1]'(by omega) = w.val[k]'(by
          rw [w.length_val]; omega) := by
        have hv_idx : v.val.length - 1 = k - 1 := by omega
        calc
          v.val[v.val.length - 1]'(by omega) = (w.val.drop 1)[k - 1]'(by
              simp [w.length_val]; omega) := by
            congr 1
          _ = w.val[1 + (k - 1)]'(by rw [w.length_val]; omega) := List.getElem_drop
          _ = w.val[k]'(by rw [w.length_val]; omega) := by congr 1; omega
      rw [hu_last, hv_last]
      have hrel := List.isChain_iff_getElem.mp w.isChain_val (k - 1) (by
        rw [w.length_val]; omega)
      simpa [Nat.sub_add_cancel hk] using hrel⟩
  invFun e :=
    Digraph.KautzVertex.mk (e.1.1.val.take 1 ++ e.1.2.val) (by
      have h1 : (e.1.1.val.take 1).length = 1 :=
        List.length_take_of_le (by rw [e.1.1.length_val]; exact hk)
      simp [h1, e.1.2.length_val, Nat.add_comm]) (by
      obtain ⟨x, a, b, hu, hv, hlast⟩ := e.2
      rw [hu, hv]
      simp only [List.take_succ_cons, List.take_zero, List.singleton_append]
      cases x with
      | nil =>
        rw [hu, hv] at hlast
        have hab : a ≠ b := by simpa using hlast
        exact List.IsChain.cons_cons hab (.singleton b)
      | cons c x' =>
        have hu_chain := e.1.1.isChain_val
        rw [hu] at hu_chain
        have hac : a ≠ c := List.isChain_cons_cons.mp hu_chain |>.1
        have hv_chain := e.1.2.isChain_val
        rw [hv] at hv_chain
        exact List.IsChain.cons_cons hac hv_chain)
  left_inv w := by
    ext1
    change (w.val.take k).take 1 ++ w.val.drop 1 = w.val
    rw [List.take_take, min_eq_left hk, List.take_append_drop]
  right_inv e := by
    obtain ⟨x, a, b, hu, hv, _⟩ := e.2
    apply LineDigraphVertex.ext <;> apply Digraph.KautzVertex.ext
    · change (e.1.1.val.take 1 ++ e.1.2.val).take k = e.1.1.val
      have hx : x.length = k - 1 := by
        have hl := e.1.1.length_val
        rw [hu, List.length_cons] at hl
        omega
      rw [hu, hv]
      simp only [List.take_succ_cons, List.take_zero, List.singleton_append]
      rw [← List.cons_append, List.take_left' (by simp [hx]; omega)]
    · change (e.1.1.val.take 1 ++ e.1.2.val).drop 1 = e.1.2.val
      have h1 : (e.1.1.val.take 1).length = 1 :=
        List.length_take_of_le (by rw [e.1.1.length_val]; exact hk)
      exact List.drop_left' h1
  map_rel_iff' {w₁ w₂} := by
    rw [lineDigraph_adj, Digraph.kautzDigraph_adj,
      Digraph.kautzAdj_iff_drop_eq_take_of_two_le (by omega),
      Digraph.KautzVertex.ext_iff, Nat.add_sub_cancel]
    rfl

/-- Iterated line digraph isomorphism for De Bruijn digraphs: `deBruijnDigraph α (k + 1)` is
isomorphic to `iterLineDigraph (Digraph.completeDigraph α) k`. -/
def deBruijnDigraphIterLineIso (α : Type*) :
    (k : ℕ) →
      (deBruijnDigraph α (k + 1)).Iso (iterLineDigraph (Digraph.completeDigraph α) k)
  | 0 => deBruijnDigraphOneIso α
  | k + 1 =>
    (deBruijnDigraphLineIso α (Nat.succ_pos k)).trans
      (lineDigraphIso (deBruijnDigraphIterLineIso α k))

/-- Iterated line digraph isomorphism for Kautz digraphs: `Digraph.kautzDigraph α (k + 1)` is
isomorphic to `iterLineDigraph (Digraph.completeDigraph α).loopless k`. -/
def kautzDigraphIterLineIso (α : Type*) :
    (k : ℕ) →
      (Digraph.kautzDigraph α (k + 1)).Iso
        (iterLineDigraph (Digraph.completeDigraph α).loopless k)
  | 0 => kautzDigraphOneIso α
  | k + 1 =>
    (kautzDigraphLineIso α (Nat.succ_pos k)).trans
      (lineDigraphIso (kautzDigraphIterLineIso α k))

/-- Unified network-family isomorphism for De Bruijn digraphs (`1 ≤ D`):
`networkDigraph .deBruijn α D ≃ iterLineDigraph (Digraph.completeDigraph α) (D - 1)`. -/
def networkDigraphDeBruijnIterLineIso (α : Type*) {D : ℕ} (hD : 1 ≤ D) :
    (networkDigraph .deBruijn α D).Iso
      (iterLineDigraph (Digraph.completeDigraph α) (D - 1)) :=
  match D with
  | 0 => False.elim (Nat.not_succ_le_zero 0 hD)
  | k + 1 => deBruijnDigraphIterLineIso α k

/-- Unified network-family isomorphism for Kautz digraphs (`1 ≤ D`):
`networkDigraph .kautz α D ≃ iterLineDigraph (Digraph.completeDigraph α).loopless (D - 1)`. -/
def networkDigraphKautzIterLineIso (α : Type*) {D : ℕ} (hD : 1 ≤ D) :
    (networkDigraph .kautz α D).Iso
      (iterLineDigraph (Digraph.completeDigraph α).loopless (D - 1)) :=
  match D with
  | 0 => False.elim (Nat.not_succ_le_zero 0 hD)
  | k + 1 => kautzDigraphIterLineIso α k

end DeBruijnAndKautzLineDigraphs

section LineDigraphSanityChecks

/-- Concrete non-vacuity check for De Bruijn iterated line digraphs on `Fin 2` (`D = 2`):
`iterLineDigraph (Digraph.completeDigraph (Fin 2)) 1` is nonempty, has `4` vertices, diameter `2`,
uniform outdegree `2`, is not loopless (loop at `(0, 0)`), and admits `(0, 1) → (1, 0)`. -/
theorem iterLine_deBruijn_finTwo_witness :
    Nonempty (IterLineVertex (Digraph.completeDigraph (Fin 2)) 1) ∧
      Fintype.card (IterLineVertex (Digraph.completeDigraph (Fin 2)) 1) = 4 ∧
      (iterLineDigraph (Digraph.completeDigraph (Fin 2)) 1).diam = 2 ∧
      (∀ v : IterLineVertex (Digraph.completeDigraph (Fin 2)) 1,
        (iterLineDigraph (Digraph.completeDigraph (Fin 2)) 1).outDegree v = 2) ∧
      ¬ (iterLineDigraph (Digraph.completeDigraph (Fin 2)) 1).IsLoopless ∧
      (lineDigraph (Digraph.completeDigraph (Fin 2))).Adj
        ⟨((0 : Fin 2), (1 : Fin 2)), trivial⟩ ⟨(1, 0), trivial⟩ := by
  let φ := deBruijnDigraphIterLineIso (Fin 2) 1
  refine ⟨⟨⟨((0 : Fin 2), (0 : Fin 2)), trivial⟩⟩, ?_, ?_, ?_, ?_, rfl⟩
  · rw [Fintype.card_congr φ.toEquiv.symm, DeBruijnVertex.card]
    decide
  · rw [φ.diam_eq]
    exact diam_deBruijnDigraph (by decide) 2
  · intro v
    have hv : φ (φ.symm v) = v := φ.apply_symm_apply v
    rw [← hv, φ.outDegree_eq (φ.symm v), outDegree_deBruijnDigraph (by decide)]
    decide
  · intro hloop
    exact hloop ⟨((0 : Fin 2), (0 : Fin 2)), trivial⟩ rfl

/-- Concrete non-vacuity check for Kautz iterated line digraphs on `Fin 3` (`D = 2`, `K(2, 2)`):
`iterLineDigraph (Digraph.completeDigraph (Fin 3)).loopless 1` is nonempty, has `6` vertices,
diameter `2`, uniform outdegree `2`, is loopless, and admits `(0, 1) → (1, 2)` without
`(0, 1) → (0, 2)`. -/
theorem iterLine_kautz_finThree_witness :
    Nonempty (IterLineVertex (Digraph.completeDigraph (Fin 3)).loopless 1) ∧
      Fintype.card (IterLineVertex (Digraph.completeDigraph (Fin 3)).loopless 1) = 6 ∧
      (iterLineDigraph (Digraph.completeDigraph (Fin 3)).loopless 1).diam = 2 ∧
      (∀ v : IterLineVertex (Digraph.completeDigraph (Fin 3)).loopless 1,
        (iterLineDigraph (Digraph.completeDigraph (Fin 3)).loopless 1).outDegree v = 2) ∧
      (iterLineDigraph (Digraph.completeDigraph (Fin 3)).loopless 1).IsLoopless ∧
      (lineDigraph (Digraph.completeDigraph (Fin 3)).loopless).Adj
        ⟨((0 : Fin 3), (1 : Fin 3)), (Digraph.loopless_adj _ _ _).mpr ⟨trivial, by decide⟩⟩
        ⟨(1, 2), (Digraph.loopless_adj _ _ _).mpr ⟨trivial, by decide⟩⟩ ∧
      ¬ (lineDigraph (Digraph.completeDigraph (Fin 3)).loopless).Adj
        ⟨((0 : Fin 3), (1 : Fin 3)), (Digraph.loopless_adj _ _ _).mpr ⟨trivial, by decide⟩⟩
        ⟨(0, 2), (Digraph.loopless_adj _ _ _).mpr ⟨trivial, by decide⟩⟩ := by
  let φ := kautzDigraphIterLineIso (Fin 3) 1
  refine ⟨⟨⟨((0 : Fin 3), (1 : Fin 3)),
      (Digraph.loopless_adj _ _ _).mpr ⟨trivial, by decide⟩⟩⟩,
    ?_, ?_, ?_, ?_, rfl, ?_⟩
  · rw [Fintype.card_congr φ.toEquiv.symm, Digraph.KautzVertex.card (by decide)]
    decide
  · rw [φ.diam_eq]
    exact Digraph.diam_kautzDigraph (by decide) 2
  · intro v
    have hv : φ (φ.symm v) = v := φ.apply_symm_apply v
    rw [← hv, φ.outDegree_eq (φ.symm v), Digraph.outDegree_kautzDigraph (by decide)]
    decide
  · rw [isLoopless_iterLineDigraph_iff]
    exact Digraph.isLoopless_loopless _
  · intro h
    cases h

end LineDigraphSanityChecks

end Papers.arxiv_2203_09918
