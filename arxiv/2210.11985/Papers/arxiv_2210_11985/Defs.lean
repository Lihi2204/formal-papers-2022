module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Walter Fischer, "On sub-graphs of the
   Johnson J(n,k) graph induced by particle systems on simple graphs", arXiv:2210.11985 (v2),
   https://arxiv.org/abs/2210.11985. Original paper copyright (c) 2022 Jens Walter Fischer,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TokenGraph

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-!
# Token Graphs ($k$-Particle Graphs): Definitions and Functoriality

This module recalls and adapts the $k$-particle graph (token graph) $\mathfrak{L}_k$ associated
to a simple graph $L = (V, E)$ from `SimpleGraph.tokenGraph`
(`PaperLib.Combinatorics.SimpleGraph.TokenGraph`) and `SimpleGraph.johnsonGraph`
(`PaperLib.Combinatorics.SimpleGraph.Kneser`), together with sdiff/insert-erase adjacency
characterizations, functorial embeddings and isomorphisms, particle-hole symmetry
$\mathfrak{L}_k \simeq_g \mathfrak{L}_{|V| - k}$, and the $4$-cycle benchmark at $k = 2$.

## Main declarations

- **Token graph and adjacency characterizations**:
  `tokenGraph`, `tokenGraph_def`, `tokenGraph_adj`, `tokenGraph_adj_iff_sdiff`,
  `tokenGraph_adj_iff_exists_mem`, `tokenGraph_adj_erase_insert`,
  `tokenGraph_adj_iff_johnsonGraph`, `tokenGraph_le_johnsonGraph`,
  `tokenGraph_top`, `tokenGraph_bot`, `tokenGraph_zero`, `tokenGraph_mono`.
- **Functoriality and particle-hole symmetry**:
  `tokenGraphOneIso`, `tokenGraphOneIso_mem`, `singleton_tokenGraphOneIso`,
  `tokenGraphOneIso_symm_apply_val`, `tokenGraphOneIso_apply`, `tokenGraphMap`,
  `tokenGraphMap_apply_val`, `tokenGraphMap_id`, `tokenGraphMap_comp`, `tokenGraphIso`,
  `tokenGraphIso_apply_val`, `tokenGraphIso_symm_apply_val`, `tokenGraphIso_refl`,
  `tokenGraphIso_trans`, `tokenGraphSymmIso`, `tokenGraphSymmIso_apply_val`,
  `tokenGraphSymmIso_symm_apply_val`.
- **Figure 2 benchmark (`cycleGraph 4` at `k = 2`)**:
  `card_edgeFinset_tokenGraph_cycleGraph_four_two`,
  `nonempty_iso_tokenGraph_cycleGraph_four_two_completeBipartiteGraph`.

## Source correspondence

Corresponds to `arXiv:2210.11985v2`:
- Section 1: `tokenGraph_le_johnsonGraph`,
  `tokenGraph_top`, `tokenGraphMap`, `tokenGraphIso`.
- Section 2, Definition 2.1 and Figure 2: `tokenGraph`, `tokenGraph_adj_iff_sdiff`,
  `tokenGraph_adj_iff_exists_mem`, `tokenGraph_adj_iff_johnsonGraph`, `tokenGraphOneIso`,
  `card_edgeFinset_tokenGraph_cycleGraph_four_two`,
  `nonempty_iso_tokenGraph_cycleGraph_four_two_completeBipartiteGraph`.
- Section 3.1, Theorem 3.3: `tokenGraphSymmIso`.
-/

public section

namespace Papers.arxiv_2210_11985

open Finset Function SimpleGraph
open scoped symmDiff

/-! ### 1. Token Graphs (`tokenGraph`), Characterizations, and Functoriality -/

section TokenGraph

variable {V W U : Type*}

/-- The $k$-particle graph (token graph) `tokenGraph L k` of a simple graph `L : SimpleGraph V` on
$k$-element vertex configurations `{s : Finset V // s.card = k}`, defined via the canonical shared
carrier `SimpleGraph.tokenGraph`. -/
abbrev tokenGraph (L : SimpleGraph V) [DecidableEq V] (k : ℕ) :
    SimpleGraph {s : Finset V // s.card = k} :=
  SimpleGraph.tokenGraph L k

/-- Definitional unfolding of adjacency in `tokenGraph`. -/
theorem tokenGraph_def (L : SimpleGraph V) [DecidableEq V] (k : ℕ) :
    (tokenGraph L k).Adj = fun s t ↦ ∃ v w, L.Adj v w ∧ s.1 ∆ t.1 = {v, w} :=
  SimpleGraph.tokenGraph_def L k

/-- Adjacency characterization in `tokenGraph L k`. -/
theorem tokenGraph_adj (L : SimpleGraph V) [DecidableEq V] {k : ℕ}
    (s t : {s : Finset V // s.card = k}) :
    (tokenGraph L k).Adj s t ↔ ∃ v w, L.Adj v w ∧ s.1 ∆ t.1 = {v, w} :=
  SimpleGraph.tokenGraph_adj L k s t

private lemma sdiff_insert_erase_eq_singleton [DecidableEq V] {s : Finset V} {v w : V}
    (hv : v ∈ s) (hw : w ∉ s) : s \ insert w (s.erase v) = {v} := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  grind

private lemma insert_erase_sdiff_eq_singleton [DecidableEq V] {s : Finset V} {v w : V}
    (hw : w ∉ s) : insert w (s.erase v) \ s = {w} := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  grind

/-- Two $k$-configurations `s` and `t` are adjacent in `tokenGraph L k` iff `t` is obtained from
`s` by moving one occupied vertex `v ∈ s.1` along an edge of `L` to an unoccupied vertex
`w ∉ s.1`. -/
theorem tokenGraph_adj_iff_exists_mem [DecidableEq V] {L : SimpleGraph V} {k : ℕ}
    {s t : {s : Finset V // s.card = k}} :
    (tokenGraph L k).Adj s t ↔
      ∃ v ∈ s.1, ∃ w ∉ s.1, L.Adj v w ∧ t.1 = insert w (s.1.erase v) := by
  rw [SimpleGraph.tokenGraph_adj_iff_exists_insert_erase]
  exact ⟨fun ⟨v, w, hadj, hv, hw, ht⟩ ↦ ⟨v, hv, w, hw, hadj, ht⟩,
    fun ⟨v, hv, w, hw, hadj, ht⟩ ↦ ⟨v, w, hadj, hv, hw, ht⟩⟩

/-- Two $k$-configurations `s` and `t` are adjacent in `tokenGraph L k` iff `s.1 \ t.1` and
`t.1 \ s.1` are singletons `{v}` and `{w}` connected by an edge of `L`. -/
theorem tokenGraph_adj_iff_sdiff [DecidableEq V] {L : SimpleGraph V} {k : ℕ}
    {s t : {s : Finset V // s.card = k}} :
    (tokenGraph L k).Adj s t ↔ ∃ v w, s.1 \ t.1 = {v} ∧ t.1 \ s.1 = {w} ∧ L.Adj v w := by
  rw [tokenGraph_adj_iff_exists_mem]
  constructor
  · rintro ⟨v, hv, w, hw, hadj, ht⟩
    exact ⟨v, w, ht ▸ sdiff_insert_erase_eq_singleton hv hw,
      ht ▸ insert_erase_sdiff_eq_singleton hw, hadj⟩
  · rintro ⟨v, w, hsv, htw, hadj⟩
    have hv : v ∈ s.1 ∧ v ∉ t.1 := by
      simpa only [Finset.mem_sdiff] using (hsv ▸ Finset.mem_singleton_self v : v ∈ s.1 \ t.1)
    have hw : w ∈ t.1 ∧ w ∉ s.1 := by
      simpa only [Finset.mem_sdiff] using (htw ▸ Finset.mem_singleton_self w : w ∈ t.1 \ s.1)
    refine ⟨v, hv.1, w, hw.2, hadj, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hxt
      by_cases hxs : x ∈ s.1
      · exact Or.inr ⟨fun hxv ↦ hv.2 (hxv ▸ hxt), hxs⟩
      · exact Or.inl <| Finset.mem_singleton.mp (htw ▸ Finset.mem_sdiff.mpr ⟨hxt, hxs⟩)
    · rintro (rfl | ⟨hxv, hxs⟩)
      · exact hw.1
      · by_contra hxt
        exact hxv <| Finset.mem_singleton.mp (hsv ▸ Finset.mem_sdiff.mpr ⟨hxs, hxt⟩)

/-- Moving a token from `v ∈ s.1` to `w ∉ s.1` along an edge `L.Adj v w` produces an adjacent
configuration in `tokenGraph L k`. -/
theorem tokenGraph_adj_erase_insert [DecidableEq V] {L : SimpleGraph V} {k : ℕ}
    (s : {s : Finset V // s.card = k}) {v w : V} (hv : v ∈ s.1) (hw : w ∉ s.1)
    (hadj : L.Adj v w) :
    (tokenGraph L k).Adj s
      ⟨insert w (s.1.erase v), by
        rw [Finset.card_insert_of_notMem (fun h ↦ hw (Finset.mem_of_mem_erase h)),
          Finset.card_erase_add_one hv, s.2]⟩ :=
  tokenGraph_adj_iff_exists_mem.mpr ⟨v, hv, w, hw, hadj, rfl⟩

/-- Adjacency in `tokenGraph L k` is equivalent to adjacency in `johnsonGraph V k` together with
adjacency in `L` of the exchanged vertices in `s.1 \ t.1` and `t.1 \ s.1`. -/
theorem tokenGraph_adj_iff_johnsonGraph [DecidableEq V] {L : SimpleGraph V} {k : ℕ}
    {s t : {s : Finset V // s.card = k}} :
    (tokenGraph L k).Adj s t ↔
      (johnsonGraph V k).Adj s t ∧ ∀ v ∈ s.1 \ t.1, ∀ w ∈ t.1 \ s.1, L.Adj v w := by
  rw [tokenGraph_adj_iff_sdiff, johnsonGraph_adj]
  constructor
  · rintro ⟨v₀, w₀, hsv, htw, hadj⟩
    have h1 := Finset.card_sdiff_add_card_inter s.1 t.1
    rw [hsv, Finset.card_singleton, s.2, add_comm] at h1
    refine ⟨h1, fun v hv w hw ↦ ?_⟩
    rw [hsv, Finset.mem_singleton] at hv
    rw [htw, Finset.mem_singleton] at hw
    exact hv ▸ hw ▸ hadj
  · rintro ⟨hinter, hall⟩
    have h1 := Finset.card_sdiff_add_card_inter s.1 t.1
    have h2 := Finset.card_sdiff_add_card_inter t.1 s.1
    rw [s.2] at h1
    rw [t.2, Finset.inter_comm] at h2
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (show (s.1 \ t.1).card = 1 by omega)
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (show (t.1 \ s.1).card = 1 by omega)
    exact ⟨v, w, hv, hw, hall v (hv ▸ Finset.mem_singleton_self v)
      w (hw ▸ Finset.mem_singleton_self w)⟩

/-- Every token graph `tokenGraph L k` is a spanning subgraph of `johnsonGraph V k`. -/
theorem tokenGraph_le_johnsonGraph (L : SimpleGraph V) [DecidableEq V] (k : ℕ) :
    tokenGraph L k ≤ johnsonGraph V k :=
  SimpleGraph.tokenGraph_le_johnsonGraph L k

/-- The token graph of the complete graph `⊤` is the Johnson graph `johnsonGraph V k`. -/
theorem tokenGraph_top [DecidableEq V] (k : ℕ) :
    tokenGraph (⊤ : SimpleGraph V) k = johnsonGraph V k :=
  SimpleGraph.tokenGraph_top_eq_johnsonGraph V k

/-- The token graph of the edgeless graph `⊥` is edgeless. -/
@[simp, grind =]
theorem tokenGraph_bot [DecidableEq V] (k : ℕ) : tokenGraph (⊥ : SimpleGraph V) k = ⊥ := by
  ext s t
  simp

/-- The $0$-particle graph `tokenGraph L 0` is edgeless. -/
theorem tokenGraph_zero (L : SimpleGraph V) [DecidableEq V] : tokenGraph L 0 = ⊥ :=
  SimpleGraph.tokenGraph_zero L

/-- Monotonicity of `tokenGraph` with respect to spanning subgraphs on `V`. -/
theorem tokenGraph_mono {L₁ L₂ : SimpleGraph V} [DecidableEq V] (h : L₁ ≤ L₂) (k : ℕ) :
    tokenGraph L₁ k ≤ tokenGraph L₂ k :=
  SimpleGraph.tokenGraph_mono h k

/-- Canonical graph isomorphism `tokenGraph L 1 ≃g L` identifying `{v}` with `v`. -/
noncomputable abbrev tokenGraphOneIso (L : SimpleGraph V) [DecidableEq V] :
    tokenGraph L 1 ≃g L :=
  SimpleGraph.tokenGraphOneIso L

/-- The singleton of `tokenGraphOneIso L s` reconstructs `s.1`. -/
theorem singleton_tokenGraphOneIso (L : SimpleGraph V) [DecidableEq V]
    (s : {s : Finset V // s.card = 1}) : ({tokenGraphOneIso L s} : Finset V) = s.1 :=
  congrArg Subtype.val ((tokenGraphOneIso L).symm_apply_apply s)

/-- The vertex extracted by `tokenGraphOneIso L` belongs to the underlying singleton subset. -/
theorem tokenGraphOneIso_mem (L : SimpleGraph V) [DecidableEq V]
    (s : {s : Finset V // s.card = 1}) : tokenGraphOneIso L s ∈ s.1 := by
  rw [← singleton_tokenGraphOneIso L s]
  exact Finset.mem_singleton_self _

theorem tokenGraphOneIso_symm_apply_val (L : SimpleGraph V) [DecidableEq V] (v : V) :
    ((tokenGraphOneIso L).symm v).1 = {v} :=
  congrArg Subtype.val (SimpleGraph.tokenGraphOneIso_symm_apply L v)

theorem tokenGraphOneIso_apply (L : SimpleGraph V) [DecidableEq V] (v : V) :
    tokenGraphOneIso L ⟨{v}, Finset.card_singleton v⟩ = v :=
  SimpleGraph.tokenGraphOneIso_apply L v

/-- Functorial induced graph embedding `tokenGraph L₁ k ↪g tokenGraph L₂ k` lifted from an induced
graph embedding `f : L₁ ↪g L₂`. -/
abbrev tokenGraphMap [DecidableEq V] [DecidableEq W]
    {L₁ : SimpleGraph V} {L₂ : SimpleGraph W} (f : L₁ ↪g L₂) (k : ℕ) :
    tokenGraph L₁ k ↪g tokenGraph L₂ k :=
  SimpleGraph.tokenGraphMap f k

theorem tokenGraphMap_apply_val [DecidableEq V] [DecidableEq W] {L₁ : SimpleGraph V}
    {L₂ : SimpleGraph W} (f : L₁ ↪g L₂) (k : ℕ) (s : {s : Finset V // s.card = k}) :
    (tokenGraphMap f k s).1 = s.1.map f.toEmbedding :=
  SimpleGraph.tokenGraphMap_apply_val f k s

/-- `tokenGraphMap` sends the identity embedding to the identity embedding. -/
@[simp]
theorem tokenGraphMap_id (L : SimpleGraph V) [DecidableEq V] (k : ℕ) :
    tokenGraphMap (SimpleGraph.Embedding.refl : L ↪g L) k = SimpleGraph.Embedding.refl :=
  SimpleGraph.tokenGraphMap_id L k

/-- `tokenGraphMap` preserves composition of induced graph embeddings. -/
theorem tokenGraphMap_comp [DecidableEq V] [DecidableEq W] [DecidableEq U]
    {L₁ : SimpleGraph V} {L₂ : SimpleGraph W} {L₃ : SimpleGraph U}
    (g : L₂ ↪g L₃) (f : L₁ ↪g L₂) (k : ℕ) :
    tokenGraphMap (g.comp f) k = (tokenGraphMap g k).comp (tokenGraphMap f k) :=
  SimpleGraph.tokenGraphMap_comp g f k

/-- Functorial graph isomorphism `tokenGraph L₁ k ≃g tokenGraph L₂ k` lifted from a graph
isomorphism `e : L₁ ≃g L₂`. -/
abbrev tokenGraphIso [DecidableEq V] [DecidableEq W]
    {L₁ : SimpleGraph V} {L₂ : SimpleGraph W} (e : L₁ ≃g L₂) (k : ℕ) :
    tokenGraph L₁ k ≃g tokenGraph L₂ k :=
  SimpleGraph.tokenGraphIso e k

theorem tokenGraphIso_apply_val [DecidableEq V] [DecidableEq W] {L₁ : SimpleGraph V}
    {L₂ : SimpleGraph W} (e : L₁ ≃g L₂) (k : ℕ) (s : {s : Finset V // s.card = k}) :
    (tokenGraphIso e k s).1 = s.1.map e.toEquiv.toEmbedding :=
  SimpleGraph.tokenGraphIso_apply_val e k s

theorem tokenGraphIso_symm_apply_val [DecidableEq V] [DecidableEq W] {L₁ : SimpleGraph V}
    {L₂ : SimpleGraph W} (e : L₁ ≃g L₂) (k : ℕ) (t : {t : Finset W // t.card = k}) :
    ((tokenGraphIso e k).symm t).1 = t.1.map e.symm.toEquiv.toEmbedding :=
  SimpleGraph.tokenGraphIso_symm_apply_val e k t

@[simp, grind =]
theorem tokenGraphIso_refl {L : SimpleGraph V} [DecidableEq V] (k : ℕ) :
    tokenGraphIso (SimpleGraph.Iso.refl : L ≃g L) k = SimpleGraph.Iso.refl :=
  SimpleGraph.tokenGraphIso_refl L k

@[simp, grind =]
theorem tokenGraphIso_trans [DecidableEq V] [DecidableEq W] [DecidableEq U]
    {L₁ : SimpleGraph V} {L₂ : SimpleGraph W} {L₃ : SimpleGraph U}
    (e₁ : L₁ ≃g L₂) (e₂ : L₂ ≃g L₃) (k : ℕ) :
    tokenGraphIso (e₁.trans e₂) k = (tokenGraphIso e₁ k).trans (tokenGraphIso e₂ k) :=
  SimpleGraph.tokenGraphIso_trans e₁ e₂ k

/-- Particle-hole symmetry isomorphism `tokenGraph L k ≃g tokenGraph L (Fintype.card V - k)`
sending each $k$-configuration `s` to its complement `s.1ᶜ`. -/
abbrev tokenGraphSymmIso (L : SimpleGraph V) [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    tokenGraph L k ≃g tokenGraph L (Fintype.card V - k) :=
  SimpleGraph.tokenGraphComplIso L hk

theorem tokenGraphSymmIso_apply_val (L : SimpleGraph V) [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : k ≤ Fintype.card V) (s : {s : Finset V // s.card = k}) :
    (tokenGraphSymmIso L hk s).1 = s.1ᶜ :=
  SimpleGraph.tokenGraphComplIso_apply_val L hk s

theorem tokenGraphSymmIso_symm_apply_val (L : SimpleGraph V) [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : k ≤ Fintype.card V) (t : {t : Finset V // t.card = Fintype.card V - k}) :
    ((tokenGraphSymmIso L hk).symm t).1 = t.1ᶜ :=
  SimpleGraph.tokenGraphComplIso_symm_apply_val L hk t

end TokenGraph

/-! ### 2. Figure 2 Benchmark: `cycleGraph 4` at `k = 2` -/

/-- The $2$-particle graph of the $4$-cycle `cycleGraph 4` has $8$ edges (Figure 2). -/
theorem card_edgeFinset_tokenGraph_cycleGraph_four_two :
    (tokenGraph (cycleGraph 4) 2).edgeFinset.card = 8 :=
  SimpleGraph.card_edgeFinset_tokenGraph_cycleGraph_four_two

/-- Figure 2 structural identification: `tokenGraph (cycleGraph 4) 2` has `6` vertices and is
isomorphic to the complete bipartite graph `K_{2,4}` (with degree-$4$ vertices `{0, 2}` and
`{1, 3}`). -/
theorem nonempty_iso_tokenGraph_cycleGraph_four_two_completeBipartiteGraph :
    Fintype.card {s : Finset (Fin 4) // s.card = 2} = 6 ∧
      Nonempty (tokenGraph (cycleGraph 4) 2 ≃g completeBipartiteGraph (Fin 2) (Fin 4)) := by
  refine ⟨by rw [card_finset_card_eq, Fintype.card_fin]; decide, ?_⟩
  let toBip (s : {s : Finset (Fin 4) // s.card = 2}) : Fin 2 ⊕ Fin 4 :=
    if s.1 = ({0, 2} : Finset (Fin 4)) then Sum.inl 0
    else if s.1 = ({1, 3} : Finset (Fin 4)) then Sum.inl 1
    else if s.1 = ({0, 1} : Finset (Fin 4)) then Sum.inr 0
    else if s.1 = ({1, 2} : Finset (Fin 4)) then Sum.inr 1
    else if s.1 = ({2, 3} : Finset (Fin 4)) then Sum.inr 2
    else Sum.inr 3
  let ofBip : Fin 2 ⊕ Fin 4 → {s : Finset (Fin 4) // s.card = 2}
    | .inl 0 => ⟨{0, 2}, by decide⟩
    | .inl 1 => ⟨{1, 3}, by decide⟩
    | .inr 0 => ⟨{0, 1}, by decide⟩
    | .inr 1 => ⟨{1, 2}, by decide⟩
    | .inr 2 => ⟨{2, 3}, by decide⟩
    | .inr 3 => ⟨{0, 3}, by decide⟩
  let _ : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 4)).Adj := fun u v ↦
    match u, v with
    | .inl _, .inr _ => isTrue (by simp)
    | .inr _, .inl _ => isTrue (by simp)
    | .inl _, .inl _ => isFalse (by simp)
    | .inr _, .inr _ => isFalse (by simp)
  exact ⟨{
    toFun := toBip
    invFun := ofBip
    left_inv := by decide
    right_inv := by
      rintro (i | j)
      · fin_cases i <;> decide
      · fin_cases j <;> decide
    map_rel_iff' := by
      intro a b
      change (completeBipartiteGraph (Fin 2) (Fin 4)).Adj (toBip a) (toBip b) ↔
        (tokenGraph (cycleGraph 4) 2).Adj a b
      revert a b
      decide }⟩

end Papers.arxiv_2210_11985
