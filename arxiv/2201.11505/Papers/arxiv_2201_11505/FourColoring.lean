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

public import Papers.arxiv_2201_11505.Defs

import PaperLib.Combinatorics.SimpleGraph.DistanceLayerColoring
import PaperLib.Combinatorics.SimpleGraph.OddGirth
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Four-Colorability of Pentagraphs

Formalization of Theorem `fourthm` from Maria Chudnovsky and Paul Seymour, *Proof of a conjecture
of Plummer and Zha* (`arXiv:2201.11505`, lines 89–114 of
`main.tex`), proving that every pentagraph is $4$-colorable.

The distance-layer bipartiteness proof holds verbatim for arbitrary (possibly infinite) vertex
types `V : Type*` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2201_11505.exists_isInducedCycle_of_not_isBipartite`: every nonbipartite simple
  graph contains an induced cycle of odd length (a shortest odd simple cycle is chordless).
- `Papers.arxiv_2201_11505.IsPentagraph.colorable_four_of_connected`: every connected pentagraph
  on an arbitrary vertex type is $4$-colorable.
- `Papers.arxiv_2201_11505.IsPentagraph.colorable_four`: every pentagraph on an arbitrary vertex
  type is $4$-colorable (`fourthm`).
- `Papers.arxiv_2201_11505.IsPentagraph.chromaticNumber_le_four`: chromatic-number bound
  `G.chromaticNumber ≤ 4` for every pentagraph `G`.

## Source correspondence

All references are to `main.tex` (`arXiv:2201.11505`):
- Lines 89–114: `IsPentagraph.colorable_four_of_connected`,
  `IsPentagraph.colorable_four`, `IsPentagraph.chromaticNumber_le_four`.

## Formalization Notes

See `README.md#formalization-notes` (none in this module).
-/

public section

namespace Papers.arxiv_2201_11505

open SimpleGraph

/-! ### Finite-index arithmetic helpers on `Fin 5` -/

section Fin5Helpers

private lemma fin5_ne_add_one (a : Fin 5) : a ≠ a + 1 := by revert a; decide
private lemma fin5_ne_add_two (a : Fin 5) : a ≠ a + 2 := by revert a; decide
private lemma fin5_add_one_ne_add_two (a : Fin 5) : a + 1 ≠ a + 2 := by revert a; decide
private lemma fin5_add_one_add_one (a : Fin 5) : a + 1 + 1 = a + 2 := by revert a; decide
private lemma fin5_add_two_add_three (a : Fin 5) : a + 2 + 2 + 1 = a := by revert a; decide

private lemma fin5_rel_cases (i r : Fin 5) :
    r = i ∨ r = i + 1 ∨ i = r + 1 ∨ r = i + 2 ∨ i = r + 2 := by revert i r; decide

private lemma fin5_q1_ne (i : Fin 5) :
    i + 2 ≠ i + 2 + 1 ∧ i + 2 ≠ i + 2 + 2 ∧ i + 2 ≠ i ∧
      i + 2 + 1 ≠ i + 2 + 2 ∧ i + 2 + 1 ≠ i ∧ i + 2 + 2 ≠ i := by revert i; decide

private lemma fin5_q1_adj (i a b : Fin 5)
    (ha : a = i + 2 ∨ a = i + 2 + 1 ∨ a = i + 2 + 2 ∨ a = i)
    (hb : b = i + 2 ∨ b = i + 2 + 1 ∨ b = i + 2 + 2 ∨ b = i)
    (hadj : b = a + 1 ∨ a = b + 1) :
    (a = i + 2 ∧ b = i + 2 + 1) ∨ (a = i + 2 + 1 ∧ b = i + 2 + 2) ∨
      (a = i + 2 + 2 ∧ b = i) ∨ (a = i + 2 + 1 ∧ b = i + 2) ∨
      (a = i + 2 + 2 ∧ b = i + 2 + 1) ∨ (a = i ∧ b = i + 2 + 2) := by
  revert i a b ha hb hadj; decide

private lemma fin5_q2_ne (i : Fin 5) : i + 2 ≠ i + 1 ∧ i + 2 ≠ i ∧ i + 1 ≠ i := by
  revert i; decide

private lemma fin5_q2_adj (i a b : Fin 5)
    (ha : a = i + 2 ∨ a = i + 1 ∨ a = i) (hb : b = i + 2 ∨ b = i + 1 ∨ b = i)
    (hadj : b = a + 1 ∨ a = b + 1) :
    (a = i + 2 ∧ b = i + 1) ∨ (a = i + 1 ∧ b = i) ∨
      (a = i + 1 ∧ b = i + 2) ∨ (a = i ∧ b = i + 1) := by
  revert i a b ha hb hadj; decide

end Fin5Helpers

/-! ### Shortest paths and shortest odd cycles -/

section ShortestAndOddCycles

variable {V : Type*} {G : SimpleGraph V}

private lemma mem_edges_of_length_eq_one {u v : V} {p : G.Walk u v}
    (hp : p.length = 1) : s(u, v) ∈ p.edges := by
  cases p with
  | nil => simp at hp
  | cons _ q =>
    cases q with
    | nil => simp
    | cons _ _ => simp at hp

private lemma isInducedPath_copy {u v u' v' : V} {p : G.Walk u v}
    (hu : u = u') (hv : v = v') (hp : IsInducedPath p) :
    IsInducedPath (p.copy hu hv) := by
  subst hu hv
  simpa using hp

private lemma mem_edges_of_length_eq_dist_decomp {u v a b : V} {p : G.Walk u v}
    (hp : p.length = G.dist u v) (q₁ : G.Walk u a) (q₂ : G.Walk a b) (q₃ : G.Walk b v)
    (hdecomp : p = (q₁.append q₂).append q₃) (hab : G.Adj a b) :
    s(a, b) ∈ p.edges := by
  have hlen_p : p.length = q₁.length + q₂.length + q₃.length := by
    conv_lhs => rw [hdecomp]
    simp [Walk.length_append]
  let p' : G.Walk u v := (q₁.append (.cons hab .nil)).append q₃
  have hdist : p.length ≤ p'.length := hp ▸ dist_le p'
  have hlen_p' : p'.length = q₁.length + 1 + q₃.length := by simp [p', Walk.length_append]
  have hq2_le : q₂.length ≤ 1 := by omega
  have hq2_ne0 : q₂.length ≠ 0 := fun h0 ↦ hab.ne (Walk.eq_of_length_eq_zero h0)
  have hed : s(a, b) ∈ q₂.edges := mem_edges_of_length_eq_one (by omega)
  rw [hdecomp]
  simp [Walk.edges_append, hed]

/-- A shortest walk between two vertices of a simple graph is an induced (chordless) path. -/
private lemma isInducedPath_of_length_eq_dist {u v : V} {p : G.Walk u v}
    (hp : p.length = G.dist u v) : IsInducedPath p := by
  refine isInducedPath_iff.mpr ⟨p.isPath_of_length_eq_dist hp, ?_⟩
  rw [Walk.isChordless_iff_forall_mem_edges]
  intro x y hx hy hadj
  classical
  by_cases hy_drop : y ∈ (p.dropUntil x hx).support
  · let q₁ := p.takeUntil x hx
    let r := p.dropUntil x hx
    let q₂ := r.takeUntil y hy_drop
    let q₃ := r.dropUntil y hy_drop
    have hdecomp : p = (q₁.append q₂).append q₃ := by
      rw [← Walk.append_assoc]
      have h1 : q₂.append q₃ = r := r.take_spec hy_drop
      rw [h1]
      exact (p.take_spec hx).symm
    exact mem_edges_of_length_eq_dist_decomp hp q₁ q₂ q₃ hdecomp hadj
  · have hy_take : y ∈ (p.takeUntil x hx).support := by
      have hp_mem : y ∈ ((p.takeUntil x hx).append (p.dropUntil x hx)).support := by
        rwa [p.take_spec hx]
      exact ((Walk.mem_support_append_iff _ _).mp hp_mem).resolve_right hy_drop
    let q₁ := (p.takeUntil x hx).takeUntil y hy_take
    let q₂ := (p.takeUntil x hx).dropUntil y hy_take
    let q₃ := p.dropUntil x hx
    have hdecomp : p = (q₁.append q₂).append q₃ := by
      have h1 : q₁.append q₂ = p.takeUntil x hx := (p.takeUntil x hx).take_spec hy_take
      rw [h1]
      exact (p.take_spec hx).symm
    rw [Sym2.eq_swap]
    exact mem_edges_of_length_eq_dist_decomp hp q₁ q₂ q₃ hdecomp hadj.symm

/-- Every nonbipartite simple graph contains an induced cycle of odd length: any shortest odd
simple cycle is chordless. -/
theorem exists_isInducedCycle_of_not_isBipartite (hnb : ¬ G.IsBipartite) :
    ∃ (u : V) (c : G.Walk u u), IsInducedCycle c ∧ Odd c.length := by
  obtain ⟨a, c, hc, hodd, hmin⟩ := exists_eoddGirth_eq_length hnb
  refine ⟨a, c, isInducedCycle_iff.mpr ⟨hc, ?_⟩, hodd⟩
  rw [Walk.isChordless_iff_forall_mem_edges]
  intro x y hx hy hadj
  by_contra hnmem
  classical
  let c' := c.rotate x hx
  have hy' : y ∈ c'.support := (c.mem_support_rotate_iff x hx).mpr hy
  have hnmem' : s(x, y) ∉ c'.edges := by rwa [(c.rotate_edges x hx).mem_iff]
  let p := c'.takeUntil y hy'
  let q := c'.dropUntil y hy'
  have hc'_eq : p.append q = c' := c'.take_spec hy'
  have hsum : p.length + q.length = c.length := by
    rw [← Walk.length_append, hc'_eq, c.length_rotate x hx]
  have hp_ge2 : 2 ≤ p.length := by
    by_contra hp_lt
    have hp0 : p.length ≠ 0 := fun h0 ↦ hadj.ne (Walk.eq_of_length_eq_zero h0)
    have hp1 : p.length = 1 := by omega
    exact hnmem' (c'.edges_takeUntil_subset_edges hy' (mem_edges_of_length_eq_one hp1))
  have hq_ge2 : 2 ≤ q.length := by
    by_contra hq_lt
    have hq0 : q.length ≠ 0 := fun h0 ↦ hadj.ne.symm (Walk.eq_of_length_eq_zero h0)
    have hq1 : q.length = 1 := by omega
    have hed : s(x, y) ∈ q.edges := by
      rw [Sym2.eq_swap]
      exact mem_edges_of_length_eq_one hq1
    exact hnmem' (c'.edges_dropUntil_subset_edges hy' hed)
  rcases Nat.even_or_odd p.length with ⟨t, ht⟩ | ⟨t, ht⟩
  · let w : G.Walk y y := Walk.cons hadj.symm p
    have hge : G.eoddGirth ≤ w.length := w.eoddGirth_le_length_of_odd ⟨t, by simp [w]; omega⟩
    rw [hmin, ENat.natCast_le_natCast] at hge
    simp [w] at hge; omega
  · obtain ⟨s, hs⟩ := hodd
    let w : G.Walk x x := Walk.cons hadj q
    have hge : G.eoddGirth ≤ w.length := w.eoddGirth_le_length_of_odd ⟨s - t, by simp [w]; omega⟩
    rw [hmin, ENat.natCast_le_natCast] at hge
    simp [w] at hge; omega

end ShortestAndOddCycles

/-! ### Distance-layer connectivity and parity coloring -/

section DistanceLayers

variable {W : Type*} {H : SimpleGraph W}

/-- Every vertex in `H.metricSphere v₀ (m + 1)` has a neighbor in `H.metricSphere v₀ m`. -/
private lemma exists_adj_metricSphere_pred {v₀ u : W} {m : ℕ}
    (hu : u ∈ H.metricSphere v₀ (m + 1)) :
    ∃ u' ∈ H.metricSphere v₀ m, H.Adj u' u := by
  obtain ⟨q, hqlen⟩ := exists_walk_of_edist_eq_coe (mem_metricSphere_iff.mp hu)
  have hqnn : ¬ q.Nil := fun hnil ↦ by have h0 := hnil.length_eq_zero; omega
  refine ⟨q.penultimate, mem_metricSphere_iff.mpr (le_antisymm ?_ ?_), q.adj_penultimate hqnn⟩
  · have hdl : q.dropLast.length = m := by have h := Walk.length_dropLast q; omega
    exact hdl ▸ q.dropLast.edist_le
  · have htri : ((m + 1 : ℕ) : ℕ∞) ≤ H.edist v₀ q.penultimate + 1 :=
      (mem_metricSphere_iff.mp hu).symm.le.trans (H.edist_triangle.trans_eq (by
        rw [edist_eq_one_iff_adj.mpr (q.adj_penultimate hqnn)]))
    cases h : H.edist v₀ q.penultimate with
    | top => exact le_top
    | coe d =>
      rw [h] at htri
      have hle_nat : m + 1 ≤ d + 1 := by exact_mod_cast htri
      exact_mod_cast (by omega : m ≤ d)

/-- Every closed metric ball `H.metricBall v₀ r` induces a connected subgraph of `H`. -/
private lemma connected_induce_metricBall (v₀ : W) (r : ℕ) :
    (H.induce (H.metricBall v₀ r)).Connected where
  preconnected x y := by
    classical
    have hreach_base : ∀ z : H.metricBall v₀ r,
        (H.induce (H.metricBall v₀ r)).Reachable ⟨v₀, H.self_mem_metricBall v₀ r⟩ z := by
      intro z
      obtain ⟨q, hqlen⟩ := mem_metricBall_iff_exists_walk.mp z.2
      have hmem : ∀ a ∈ q.support, a ∈ H.metricBall v₀ r := fun a ha ↦ by
        rw [mem_metricBall_iff]
        have htake : (q.takeUntil a ha).length ≤ r :=
          (q.length_takeUntil_le_length ha).trans hqlen
        exact (q.takeUntil a ha).edist_le.trans (Nat.cast_le.mpr htake)
      exact ⟨q.induce (H.metricBall v₀ r) hmem⟩
    exact (hreach_base x).symm.trans (hreach_base y)
  nonempty := ⟨⟨v₀, H.self_mem_metricBall v₀ r⟩⟩

/-- Vertices in `H.metricBall v₀ m` are neither equal nor adjacent to vertices in
`H.metricSphere v₀ k` whenever `m + 2 ≤ k`. -/
private lemma not_adj_metricBall_metricSphere {v₀ x y : W} {m k : ℕ} (hmk : m + 2 ≤ k)
    (hx : x ∈ H.metricBall v₀ m) (hy : y ∈ H.metricSphere v₀ k) :
    x ≠ y ∧ ¬ H.Adj x y := by
  rw [mem_metricBall_iff] at hx
  rw [mem_metricSphere_iff] at hy
  refine ⟨fun hxy ↦ ?_, fun hadj ↦ ?_⟩
  · subst hxy
    have hnat : k ≤ m := by exact_mod_cast hy.symm.le.trans hx
    omega
  · have hle : (k : ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) := by
      calc (k : ℕ∞) = H.edist v₀ y := hy.symm
        _ ≤ H.edist v₀ x + H.edist x y := H.edist_triangle
        _ = H.edist v₀ x + 1 := by rw [edist_eq_one_iff_adj.mpr hadj]
        _ ≤ (m : ℕ∞) + 1 := add_le_add_left hx 1
        _ = ((m + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    have hnat : k ≤ m + 1 := by exact_mod_cast hle
    omega

/-- Helper to apply coloring validity across spheres whose radii turn out to be equal. -/
private lemma sphere_coloring_ne_of_eq {v₀ : W}
    (col : ∀ k : ℕ, (H.induce (H.metricSphere v₀ k)).Coloring (Fin 2))
    {r₁ r₂ : ℕ} (hr : r₁ = r₂) {x y : W}
    (hx : x ∈ H.metricSphere v₀ r₁) (hy : y ∈ H.metricSphere v₀ r₂) (hadj : H.Adj x y) :
    col r₁ ⟨x, hx⟩ ≠ col r₂ ⟨y, hy⟩ := by
  subst hr
  exact (col r₁).valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) (induce_adj.mpr hadj)

/-- If every metric sphere around `v₀` in a connected graph `H` is bipartite, then `H` is
$4$-colorable by combining layer parity with a $2$-coloring of each layer. -/
private lemma colorable_four_of_connected_of_forall_isBipartite_metricSphere
    (hconn : H.Connected) (v₀ : W)
    (hbip : ∀ k : ℕ, (H.induce (H.metricSphere v₀ k)).IsBipartite) :
    H.Colorable 4 := by
  classical
  let col : ∀ k : ℕ, (H.induce (H.metricSphere v₀ k)).Coloring (Fin 2) :=
    fun k ↦ (hbip k).some
  have hmem : ∀ x : W, x ∈ H.metricSphere v₀ (H.dist v₀ x) := fun x ↦
    mem_metricSphere_iff.mpr (hconn v₀ x).coe_dist_eq_edist.symm
  refine ⟨Coloring.mk (fun x ↦
    ⟨2 * (H.dist v₀ x % 2) + (col (H.dist v₀ x) ⟨x, hmem x⟩).val, by
      have h1 : H.dist v₀ x % 2 < 2 := Nat.mod_lt _ (by decide)
      have h2 : (col (H.dist v₀ x) ⟨x, hmem x⟩).val < 2 :=
        (col (H.dist v₀ x) ⟨x, hmem x⟩).isLt
      omega⟩) ?_⟩
  intro x y hxy heq
  have hdiff := adj_metricSphere_le hxy (hmem x) (hmem y)
  have hval : 2 * (H.dist v₀ x % 2) + (col (H.dist v₀ x) ⟨x, hmem x⟩).val =
      2 * (H.dist v₀ y % 2) + (col (H.dist v₀ y) ⟨y, hmem y⟩).val :=
    congrArg Fin.val heq
  have hxlt : (col (H.dist v₀ x) ⟨x, hmem x⟩).val < 2 :=
    (col (H.dist v₀ x) ⟨x, hmem x⟩).isLt
  have hylt : (col (H.dist v₀ y) ⟨y, hmem y⟩).val < 2 :=
    (col (H.dist v₀ y) ⟨y, hmem y⟩).isLt
  have hmod : H.dist v₀ x % 2 = H.dist v₀ y % 2 := by omega
  have hdeq : H.dist v₀ x = H.dist v₀ y := by omega
  have hceq : col (H.dist v₀ x) ⟨x, hmem x⟩ = col (H.dist v₀ y) ⟨y, hmem y⟩ :=
    Fin.ext (by omega)
  exact sphere_coloring_ne_of_eq col hdeq (hmem x) (hmem y) hxy hceq

end DistanceLayers

/-! ### Bipartiteness of metric spheres in connected pentagraphs (`fourthm`) -/

section PentagraphSpheres

variable {W : Type*} {H : SimpleGraph W}

/-- Extract an induced $5$-cycle parameterized by `Fin 5` inside a nonbipartite metric sphere of a
pentagraph. -/
private lemma exists_induced_five_cycle_in_sphere (hH : IsPentagraph H) (v₀ : W) {k : ℕ}
    (hk_nbip : ¬ (H.induce (H.metricSphere v₀ k)).IsBipartite) :
    ∃ c : Fin 5 → W,
      Function.Injective c ∧
      (∀ i : Fin 5, c i ∈ H.metricSphere v₀ k) ∧
      (∀ i : Fin 5, H.Adj (c i) (c (i + 1))) ∧
      (∀ a b : Fin 5, H.Adj (c a) (c b) → b = a + 1 ∨ a = b + 1) := by
  obtain ⟨u₀, w₀, hw₀_ind, hw₀_odd⟩ := exists_isInducedCycle_of_not_isBipartite hk_nbip
  let f := (Embedding.induce (G := H) (H.metricSphere v₀ k)).toHom
  let C := w₀.map f
  have hC_ind : IsInducedCycle C := isInducedCycle_map_embedding (Embedding.induce _) hw₀_ind
  obtain ⟨hC_cyc, hC_chord⟩ := isInducedCycle_iff.mp hC_ind
  have hC_odd : Odd C.length := by
    rw [show C.length = w₀.length from w₀.length_map f]
    exact hw₀_odd
  have hC_len : C.length = 5 := hH.length_eq_five_of_isInducedCycle_of_odd hC_ind hC_odd
  have hC_supp : ∀ x ∈ C.support, x ∈ H.metricSphere v₀ k := by
    intro x hx
    rw [show C.support = w₀.support.map f from w₀.support_map f, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  let c : Fin 5 → W := fun i ↦ C.getVert i.val
  have hc_mem : ∀ i : Fin 5, c i ∈ H.metricSphere v₀ k :=
    fun i ↦ hC_supp _ (C.getVert_mem_support i.val)
  have hc_inj : Function.Injective c := fun a b hab ↦
    Fin.ext (hC_cyc.getVert_injOn'
      (by simp only [Set.mem_ofPred_eq, hC_len]; omega)
      (by simp only [Set.mem_ofPred_eq, hC_len]; omega) hab)
  have h05 : C.getVert 0 = C.getVert 5 := by
    rw [Walk.getVert_zero, ← hC_len, Walk.getVert_length]
  have hc_adj : ∀ i : Fin 5, H.Adj (c i) (c (i + 1)) := by
    intro i
    by_cases hi : i.val < 4
    · have hval : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add]; change (i.val + 1 % 5) % 5 = i.val + 1; omega
      simpa only [c, hval] using C.adj_getVert_succ (by omega : i.val < C.length)
    · have hi4 : i.val = 4 := by omega
      have hi1 : (i + 1).val = 0 := by
        rw [Fin.val_add]; change (i.val + 1 % 5) % 5 = 0; omega
      have hadj4 := C.adj_getVert_succ (by omega : 4 < C.length)
      simpa only [c, hi4, hi1, h05] using hadj4
  have hC_edge : ∀ {e : Sym2 W}, e ∈ C.edges → ∃ r : Fin 5, e = s(c r, c (r + 1)) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨n, hn, hne⟩ := (C.mk_mem_edges_iff_exists).mp he
      have hn5 : n < 5 := hC_len ▸ hn
      refine ⟨⟨n, hn5⟩, ?_⟩
      rw [← hne]
      by_cases hn4 : n < 4
      · have hval : ((⟨n, hn5⟩ : Fin 5) + 1).val = n + 1 := by
          rw [Fin.val_add]; change (n + 1 % 5) % 5 = n + 1; omega
        simp only [c, hval]
      · have hn_eq : n = 4 := by omega
        subst hn_eq
        have hval : ((⟨4, hn5⟩ : Fin 5) + 1).val = 0 :=
          show ((4 : Fin 5) + 1).val = 0 from by decide
        simp only [c, hval, h05]
  refine ⟨c, hc_inj, hc_mem, hc_adj, fun a b hadj ↦ ?_⟩
  have hed : s(c a, c b) ∈ C.edges :=
    hC_chord.mem_edges (C.getVert_mem_support a.val) (C.getVert_mem_support b.val) hadj
  obtain ⟨r, hr⟩ := hC_edge hed
  rw [Sym2.eq_iff] at hr
  rcases hr with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl (by rw [hc_inj ha, hc_inj hb])
  · exact Or.inr (by rw [hc_inj ha, hc_inj hb])

/-- Closing an induced path `P : H.Walk (d i) (d j)` with interior in `H.metricBall v₀ m` by
an appropriate path `Q : H.Walk (d j) (d i)` along the $5$-cycle `c` gives an induced cycle. -/
private lemma isInducedCycle_append_cycleArc {v₀ : W} {m k : ℕ} (hm_two : m + 2 ≤ k)
    {c d : Fin 5 → W} {i j : Fin 5}
    (hc_mem : ∀ r : Fin 5, c r ∈ H.metricSphere v₀ k)
    (hd_adj_c : ∀ a b : Fin 5, H.Adj (d a) (c b) → b = a)
    {P : H.Walk (d i) (d j)} (hP_ind : IsInducedPath P)
    (hP_int : interiorVerts P ⊆ H.metricBall v₀ m)
    {Q : H.Walk (d j) (d i)} (hQ_path : Q.IsPath) (hQ_len : 1 < Q.length)
    (hQ_supp : ∀ x ∈ Q.support, x = d i ∨ x = d j ∨ ∃ r : Fin 5, x = c r)
    (hQ_edges : ∀ a b : Fin 5, c a ∈ Q.support → c b ∈ Q.support →
      H.Adj (c a) (c b) → s(c a, c b) ∈ Q.edges)
    (hed_dj : s(d j, c j) ∈ Q.edges) (hed_di : s(c i, d i) ∈ Q.edges) :
    IsInducedCycle (P.append Q) := by
  obtain ⟨hP_path, hP_chord⟩ := isInducedPath_iff.mp hP_ind
  let B := H.metricBall v₀ m
  have hP_B : ∀ z, z ∈ P.support → z ≠ d i → z ≠ d j → z ∈ B := by
    intro z hz hzi hzj
    refine hP_int ?_
    rw [interiorVerts_eq_of_isPath hP_path, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨hz, by rintro (rfl | rfl) <;> contradiction⟩
  have hdisj_tail : P.support.tail.Disjoint Q.support.tail := by
    intro x hxP hxQ
    have hx_di : x ≠ d i := fun h ↦ by
      have hnd := hP_path.support_nodup
      rw [← Walk.cons_tail_support P, List.nodup_cons] at hnd
      exact hnd.1 (h ▸ hxP)
    have hx_dj : x ≠ d j := fun h ↦ by
      have hnd := hQ_path.support_nodup
      rw [← Walk.cons_tail_support Q, List.nodup_cons] at hnd
      exact hnd.1 (h ▸ hxQ)
    have hxB : x ∈ B := hP_B x (List.mem_of_mem_tail hxP) hx_di hx_dj
    rcases hQ_supp x (List.mem_of_mem_tail hxQ) with rfl | rfl | ⟨r, rfl⟩
    · exact hx_di rfl
    · exact hx_dj rfl
    · exact (not_adj_metricBall_metricSphere hm_two hxB (hc_mem r)).1 rfl
  refine isInducedCycle_iff.mpr
    ⟨hP_path.isCycle_append hQ_path hdisj_tail (Or.inr hQ_len), ?_⟩
  rw [Walk.isChordless_iff_forall_mem_edges]
  intro x y hx hy hadj
  have hstep : ∀ u v, u ∈ (P.append Q).support → v ∈ (P.append Q).support →
      v ∉ P.support → H.Adj u v → s(u, v) ∈ Q.edges := by
    intro u v hu hv hvP huv
    have hvQ : v ∈ Q.support := ((Walk.mem_support_append_iff _ _).mp hv).resolve_left hvP
    have hv_di : v ≠ d i := fun h ↦ hvP (h ▸ P.start_mem_support)
    have hv_dj : v ≠ d j := fun h ↦ hvP (h ▸ P.end_mem_support)
    rcases hQ_supp v hvQ with rfl | rfl | ⟨b, rfl⟩
    · exact False.elim (hv_di rfl)
    · exact False.elim (hv_dj rfl)
    · by_cases huQ : u ∈ Q.support
      · rcases hQ_supp u huQ with rfl | rfl | ⟨a, rfl⟩
        · have hb : b = i := hd_adj_c i b huv
          subst hb; simpa only [Sym2.eq_swap] using hed_di
        · have hb : b = j := hd_adj_c j b huv
          subst hb; exact hed_dj
        · exact hQ_edges a b huQ hvQ huv
      · have huP : u ∈ P.support := ((Walk.mem_support_append_iff _ _).mp hu).resolve_right huQ
        have hu_di : u ≠ d i := fun h ↦ huQ (h ▸ Q.end_mem_support)
        have hu_dj : u ≠ d j := fun h ↦ huQ (h ▸ Q.start_mem_support)
        exact False.elim
          ((not_adj_metricBall_metricSphere hm_two (hP_B u huP hu_di hu_dj) (hc_mem b)).2 huv)
  by_cases hyP : y ∈ P.support
  · by_cases hxP : x ∈ P.support
    · exact Walk.edges_append _ _ ▸ List.mem_append_left _ (hP_chord.mem_edges hxP hyP hadj)
    · rw [Sym2.eq_swap]
      exact Walk.edges_append _ _ ▸ List.mem_append_right _ (hstep y x hy hx hxP hadj.symm)
  · exact Walk.edges_append _ _ ▸ List.mem_append_right _ (hstep x y hx hy hyP hadj)

/-- In a pentagraph, a $5$-cycle in sphere `m + 2` whose vertices have distinct neighbors
`d 0, ..., d 4` in sphere `m + 1` forces `H.Adj (d i) (d (i + 2))` for every `i : Fin 5`. -/
private lemma adj_d_jump_of_five_cycle (hH : IsPentagraph H) (v₀ : W) {m k : ℕ}
    (hm_two : m + 2 ≤ k) {c d : Fin 5 → W}
    (hc_mem : ∀ r : Fin 5, c r ∈ H.metricSphere v₀ k)
    (hc_inj : Function.Injective c)
    (hc_adj : ∀ r : Fin 5, H.Adj (c r) (c (r + 1)))
    (hc_adj_iff : ∀ a b : Fin 5, H.Adj (c a) (c b) → b = a + 1 ∨ a = b + 1)
    (hd_mem : ∀ r : Fin 5, d r ∈ H.metricSphere v₀ (m + 1))
    (hd_adj : ∀ r : Fin 5, H.Adj (d r) (c r))
    (hd_ne_c : ∀ a b : Fin 5, d a ≠ c b)
    (hd_adj_c : ∀ a b : Fin 5, H.Adj (d a) (c b) → b = a)
    (hd_inj : Function.Injective d) (i : Fin 5) :
    H.Adj (d i) (d (i + 2)) := by
  let j : Fin 5 := i + 2
  have hdij_ne : d i ≠ d j := hd_inj.ne (fin5_ne_add_two i)
  obtain ⟨ei, hei_sph, hei_adj⟩ := exists_adj_metricSphere_pred (hd_mem i)
  obtain ⟨ej, hej_sph, hej_adj⟩ := exists_adj_metricSphere_pred (hd_mem j)
  let B := H.metricBall v₀ m
  let S : Set W := insert (d i) (insert (d j) B)
  have hBS : B ⊆ S := (Set.subset_insert (d j) B).trans (Set.subset_insert (d i) _)
  let fBS : H.induce B →g H.induce S := ⟨fun x ↦ ⟨x.1, hBS x.2⟩, id⟩
  have heiB : ei ∈ B := metricSphere_subset_metricBall H v₀ m hei_sph
  have hejB : ej ∈ B := metricSphere_subset_metricBall H v₀ m hej_sph
  have hdiS : d i ∈ S := Set.mem_insert (d i) _
  have hdjS : d j ∈ S := Set.mem_insert_of_mem (d i) (Set.mem_insert (d j) B)
  have hreachS : (H.induce S).Reachable ⟨d i, hdiS⟩ ⟨d j, hdjS⟩ :=
    ((induce_adj.mpr hei_adj.symm).reachable.trans
      (((connected_induce_metricBall v₀ m) ⟨ei, heiB⟩ ⟨ej, hejB⟩).map fBS)).trans
        (induce_adj.mpr hej_adj).reachable
  obtain ⟨P₀, hP₀_len⟩ := hreachS.exists_walk_length_eq_dist
  let fS := (Embedding.induce (G := H) S).toHom
  let P : H.Walk (d i) (d j) := (P₀.map fS).copy rfl rfl
  have hP_ind : IsInducedPath P :=
    isInducedPath_copy rfl rfl (isInducedPath_map_embedding (Embedding.induce S)
      (isInducedPath_of_length_eq_dist hP₀_len))
  have hP_path : P.IsPath := (isInducedPath_iff.mp hP_ind).1
  have hP_int : interiorVerts P ⊆ B := by
    intro x hx
    rw [interiorVerts_eq_of_isPath hP_path, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with ⟨hx_supp, hx_ne⟩
    have hx' : x ∈ (P₀.map fS).support :=
      (Walk.support_copy (P₀.map fS) rfl rfl) ▸ hx_supp
    rw [P₀.support_map fS, List.mem_map] at hx'
    obtain ⟨y, _, rfl⟩ := hx'
    rcases y.2 with h | h | h
    · exact absurd h (fun h' ↦ hx_ne (Or.inl h'))
    · exact absurd h (fun h' ↦ hx_ne (Or.inr h'))
    · exact h
  -- Cycle 1: `d i - P - d j - c j - c (j + 1) - c (j + 2) - c i - d i`
  have hc_j12 : H.Adj (c (j + 1)) (c (j + 2)) := by
    simpa only [fin5_add_one_add_one j] using hc_adj (j + 1)
  have hcj2_ci : H.Adj (c (j + 2)) (c i) := by
    simpa only [j, fin5_add_two_add_three i] using hc_adj (j + 2)
  let Q₁ : H.Walk (d j) (d i) :=
    .cons (hd_adj j) <| .cons (hc_adj j) <| .cons hc_j12 <|
      .cons hcj2_ci <| .cons (hd_adj i).symm .nil
  have hQ₁_path : Q₁.IsPath := by
    rw [Walk.isPath_def]
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := fin5_q1_ne i
    have hdc : ∀ a b : Fin 5, c a ≠ d b := fun a b ↦ (hd_ne_c b a).symm
    simp only [Q₁, j, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨⟨hd_ne_c _ _, hd_ne_c _ _, hd_ne_c _ _, hd_ne_c _ _, hdij_ne.symm⟩,
      ⟨hc_inj.ne h01, hc_inj.ne h02, hc_inj.ne h03, hdc _ _⟩,
      ⟨hc_inj.ne h12, hc_inj.ne h13, hdc _ _⟩,
      ⟨hc_inj.ne h23, hdc _ _⟩, hdc _ _⟩
  have hQ₁_supp : ∀ x ∈ Q₁.support, x = d i ∨ x = d j ∨ ∃ r : Fin 5, x = c r := by
    intro x hx
    simp only [Q₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨j, rfl⟩)
    · exact Or.inr (Or.inr ⟨j + 1, rfl⟩)
    · exact Or.inr (Or.inr ⟨j + 2, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, rfl⟩)
    · exact Or.inl rfl
  have hQ₁_edges : ∀ a b : Fin 5, c a ∈ Q₁.support → c b ∈ Q₁.support →
      H.Adj (c a) (c b) → s(c a, c b) ∈ Q₁.edges := by
    intro a b ha hb hadj
    simp only [Q₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at ha hb
    have hmem : ∀ x : Fin 5,
        c x = d j ∨ c x = c j ∨ c x = c (j + 1) ∨ c x = c (j + 2) ∨ c x = c i ∨
          c x = d i → x = j ∨ x = j + 1 ∨ x = j + 2 ∨ x = i := fun x hx ↦ by
      rcases hx with h | h | h | h | h | h
      · exact absurd h.symm (hd_ne_c j x)
      · exact Or.inl (hc_inj h)
      · exact Or.inr (Or.inl (hc_inj h))
      · exact Or.inr (Or.inr (Or.inl (hc_inj h)))
      · exact Or.inr (Or.inr (Or.inr (hc_inj h)))
      · exact absurd h.symm (hd_ne_c i x)
    rcases fin5_q1_adj i a b (hmem a ha) (hmem b hb) (hc_adj_iff a b hadj) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Q₁, j, Sym2.eq_swap]
  have hW₁_ind : IsInducedCycle (P.append Q₁) :=
    isInducedCycle_append_cycleArc hm_two hc_mem hd_adj_c hP_ind hP_int hQ₁_path
      (by simp [Q₁]) hQ₁_supp hQ₁_edges (by simp [Q₁]) (by simp [Q₁, Sym2.eq_swap])
  have hP_pos : 1 ≤ P.length := by
    by_contra hP0
    exact hdij_ne (Walk.eq_of_length_eq_zero (p := P) (by omega))
  have hW₁_even : Even (P.append Q₁).length := by
    have hlen : Q₁.length = 5 := by simp [Q₁]
    exact hH.even_length_of_isInducedCycle_of_six_le hW₁_ind
      (by rw [Walk.length_append, hlen]; omega)
  have hP_odd : Odd P.length := by
    have hlen : Q₁.length = 5 := by simp [Q₁]
    rw [Walk.length_append, hlen] at hW₁_even
    obtain ⟨t, ht⟩ := hW₁_even
    exact ⟨t - 3, by omega⟩
  -- Cycle 2: `d i - P - d j - c j - c (i + 1) - c i - d i`
  have hcj_ci1 : H.Adj (c j) (c (i + 1)) := by
    simpa only [j, fin5_add_one_add_one i] using (hc_adj (i + 1)).symm
  let Q₂ : H.Walk (d j) (d i) :=
    .cons (hd_adj j) <| .cons hcj_ci1 <| .cons (hc_adj i).symm <| .cons (hd_adj i).symm .nil
  have hQ₂_path : Q₂.IsPath := by
    rw [Walk.isPath_def]
    obtain ⟨h01, h02, h12⟩ := fin5_q2_ne i
    have hdc : ∀ a b : Fin 5, c a ≠ d b := fun a b ↦ (hd_ne_c b a).symm
    simp only [Q₂, j, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨⟨hd_ne_c _ _, hd_ne_c _ _, hd_ne_c _ _, hdij_ne.symm⟩,
      ⟨hc_inj.ne h01, hc_inj.ne h02, hdc _ _⟩,
      ⟨hc_inj.ne h12, hdc _ _⟩, hdc _ _⟩
  have hQ₂_supp : ∀ x ∈ Q₂.support, x = d i ∨ x = d j ∨ ∃ r : Fin 5, x = c r := by
    intro x hx
    simp only [Q₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨j, rfl⟩)
    · exact Or.inr (Or.inr ⟨i + 1, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, rfl⟩)
    · exact Or.inl rfl
  have hQ₂_edges : ∀ a b : Fin 5, c a ∈ Q₂.support → c b ∈ Q₂.support →
      H.Adj (c a) (c b) → s(c a, c b) ∈ Q₂.edges := by
    intro a b ha hb hadj
    simp only [Q₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at ha hb
    have hmem : ∀ x : Fin 5,
        c x = d j ∨ c x = c j ∨ c x = c (i + 1) ∨ c x = c i ∨ c x = d i →
          x = j ∨ x = i + 1 ∨ x = i := fun x hx ↦ by
      rcases hx with h | h | h | h | h
      · exact absurd h.symm (hd_ne_c j x)
      · exact Or.inl (hc_inj h)
      · exact Or.inr (Or.inl (hc_inj h))
      · exact Or.inr (Or.inr (hc_inj h))
      · exact absurd h.symm (hd_ne_c i x)
    rcases fin5_q2_adj i a b (hmem a ha) (hmem b hb) (hc_adj_iff a b hadj) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Q₂, j, Sym2.eq_swap]
  have hW₂_ind : IsInducedCycle (P.append Q₂) :=
    isInducedCycle_append_cycleArc hm_two hc_mem hd_adj_c hP_ind hP_int hQ₂_path
      (by simp [Q₂]) hQ₂_supp hQ₂_edges (by simp [Q₂]) (by simp [Q₂, Sym2.eq_swap])
  have hW₂_odd : Odd (P.append Q₂).length := by
    have hlen : Q₂.length = 4 := by simp [Q₂]
    rw [Walk.length_append, hlen]
    obtain ⟨t, ht⟩ := hP_odd
    exact ⟨t + 2, by omega⟩
  have hW₂_eq5 : (P.append Q₂).length = 5 :=
    hH.length_eq_five_of_isInducedCycle_of_odd hW₂_ind hW₂_odd
  have hP_len1 : P.length = 1 := by
    have hlen : Q₂.length = 4 := by simp [Q₂]
    rw [Walk.length_append, hlen] at hW₂_eq5
    omega
  exact P.adj_of_length_eq_one hP_len1

/-- In a connected pentagraph `H` with basepoint `v₀`, every metric sphere `H.metricSphere v₀ k`
induces a bipartite subgraph. -/
private lemma forall_isBipartite_metricSphere_of_isPentagraph (hH : IsPentagraph H) (v₀ : W) :
    ∀ k : ℕ, (H.induce (H.metricSphere v₀ k)).IsBipartite := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨k, hk_nbip, hk_min⟩ :
      ∃ k : ℕ, ¬ (H.induce (H.metricSphere v₀ k)).IsBipartite ∧
        ∀ m < k, (H.induce (H.metricSphere v₀ m)).IsBipartite :=
    ⟨Nat.find hnot, Nat.find_spec hnot, fun m hm ↦ not_not.mp (Nat.find_min hnot hm)⟩
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq] at hk_nbip
    exact hk_nbip ((colorable_induce_metricSphere_zero H v₀).mono (by decide))
  obtain ⟨c, hc_inj, hc_mem, hc_adj, hc_adj_iff⟩ :=
    exists_induced_five_cycle_in_sphere hH v₀ hk_nbip
  have hc_sph : ∀ i : Fin 5, c i ∈ H.metricSphere v₀ ((k - 1) + 1) :=
    fun i ↦ (Nat.sub_add_cancel hk_pos).symm ▸ hc_mem i
  let d : Fin 5 → W := fun i ↦ (exists_adj_metricSphere_pred (hc_sph i)).choose
  have hd_mem : ∀ i : Fin 5, d i ∈ H.metricSphere v₀ (k - 1) :=
    fun i ↦ (exists_adj_metricSphere_pred (hc_sph i)).choose_spec.1
  have hd_adj : ∀ i : Fin 5, H.Adj (d i) (c i) :=
    fun i ↦ (exists_adj_metricSphere_pred (hc_sph i)).choose_spec.2
  have hd_ne_c : ∀ i r : Fin 5, d i ≠ c r := fun i r heq ↦ by
    have h1 := mem_metricSphere_iff.mp (hd_mem i)
    have h2 := mem_metricSphere_iff.mp (hc_mem r)
    rw [heq, h2] at h1
    have hnat : (k : ℕ) = k - 1 := by exact_mod_cast h1
    omega
  have hd_adj_c : ∀ i r : Fin 5, H.Adj (d i) (c r) → r = i := by
    intro i r hadj
    have hno1 : ∀ a : Fin 5, H.Adj (d i) (c a) → H.Adj (d i) (c (a + 1)) → False := by
      intro a ha hb
      let w3 : H.Walk (d i) (d i) := .cons ha (.cons (hc_adj a) (.cons hb.symm .nil))
      have hw3_cyc : w3.IsCycle := by
        rw [Walk.isCycle_iff_isPath_tail_and_le_length]
        refine ⟨Walk.IsPath.mk' ?_, by simp [w3]⟩
        simp [w3, hc_inj.ne (fin5_ne_add_one a), (hd_ne_c i a).symm,
          (hd_ne_c i (a + 1)).symm]
      have h5 := hH.five_le_length_of_isCycle hw3_cyc
      simp [w3] at h5
    have hno2 : ∀ a : Fin 5, H.Adj (d i) (c a) → H.Adj (d i) (c (a + 2)) → False := by
      intro a ha hb
      have hadj2 : H.Adj (c (a + 1)) (c (a + 2)) := by
        simpa [fin5_add_one_add_one a] using hc_adj (a + 1)
      let w4 : H.Walk (d i) (d i) :=
        .cons ha (.cons (hc_adj a) (.cons hadj2 (.cons hb.symm .nil)))
      have hw4_cyc : w4.IsCycle := by
        rw [Walk.isCycle_iff_isPath_tail_and_le_length]
        refine ⟨Walk.IsPath.mk' ?_, by simp [w4]⟩
        simp [w4, hc_inj.ne (fin5_ne_add_one a), hc_inj.ne (fin5_ne_add_two a),
          hc_inj.ne (fin5_add_one_ne_add_two a), (hd_ne_c i a).symm,
          (hd_ne_c i (a + 1)).symm, (hd_ne_c i (a + 2)).symm]
      have h5 := hH.five_le_length_of_isCycle hw4_cyc
      simp [w4] at h5
    rcases fin5_rel_cases i r with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact False.elim (hno1 i (hd_adj i) hadj)
    · exact False.elim (hno1 r hadj (hd_adj (r + 1)))
    · exact False.elim (hno2 i (hd_adj i) hadj)
    · exact False.elim (hno2 r hadj (hd_adj (r + 2)))
  have hd_inj : Function.Injective d := fun a b hab ↦ (hd_adj_c a b (hab ▸ hd_adj b)).symm
  have hk_ge2 : 2 ≤ k := by
    by_contra hk_lt
    have hk1 : k = 1 := by omega
    have h0 : d 0 ∈ H.metricSphere v₀ 0 := by simpa [hk1] using hd_mem 0
    have h1 : d 1 ∈ H.metricSphere v₀ 0 := by simpa [hk1] using hd_mem 1
    rw [metricSphere_zero, Set.mem_singleton_iff] at h0 h1
    exact absurd (hd_inj (h0.trans h1.symm)) (by decide)
  let m := k - 2
  have hm_succ : m + 1 = k - 1 := by omega
  have hd_jump : ∀ i : Fin 5, H.Adj (d i) (d (i + 2)) :=
    adj_d_jump_of_five_cycle hH v₀ (by omega : m + 2 ≤ k) hc_mem hc_inj hc_adj hc_adj_iff
      (fun r ↦ hm_succ ▸ hd_mem r) hd_adj hd_ne_c hd_adj_c hd_inj
  let L₁ := H.metricSphere v₀ (k - 1)
  let d' : Fin 5 → L₁ := fun i ↦ ⟨d i, hd_mem i⟩
  have hd'_inj : Function.Injective d' := fun a b h ↦ hd_inj (congrArg Subtype.val h)
  have hd'_adj : ∀ i : Fin 5, (H.induce L₁).Adj (d' i) (d' (i + 2)) :=
    fun i ↦ induce_adj.mpr (hd_jump i)
  have h42 : (4 : Fin 5) + 2 = 1 := by decide
  have h32 : (3 : Fin 5) + 2 = 0 := by decide
  let w5 : (H.induce L₁).Walk (d' 0) (d' 0) :=
    .cons (hd'_adj 0) <| .cons (hd'_adj 2) <| .cons (h42 ▸ hd'_adj 4) <|
      .cons (hd'_adj 1) <| .cons (h32 ▸ hd'_adj 3) .nil
  have hw5_cyc : w5.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨Walk.IsPath.mk' ?_, by simp [w5]⟩
    have hne : ∀ a b : Fin 5, a ≠ b → d' a ≠ d' b := fun a b hab ↦ hd'_inj.ne hab
    simp [w5, hne 2 4 (by decide), hne 2 1 (by decide), hne 2 3 (by decide),
      hne 2 0 (by decide), hne 4 1 (by decide), hne 4 3 (by decide), hne 4 0 (by decide),
      hne 1 3 (by decide), hne 1 0 (by decide), hne 3 0 (by decide)]
  have hnbip_pred : ¬ (H.induce L₁).IsBipartite := by
    rw [isBipartite_iff_not_exists_odd_isCycle]
    exact fun h ↦ h ⟨d' 0, w5, hw5_cyc, ⟨2, by simp [w5]⟩⟩
  exact hnbip_pred (hk_min (k - 1) (by omega))

/-- Every connected pentagraph on an arbitrary (possibly infinite) vertex type is
$4$-colorable. -/
theorem IsPentagraph.colorable_four_of_connected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hG : IsPentagraph G) : G.Colorable 4 := by
  obtain ⟨v₀⟩ := hconn.nonempty
  exact colorable_four_of_connected_of_forall_isBipartite_metricSphere hconn v₀
    (forall_isBipartite_metricSphere_of_isPentagraph hG v₀)

/-- **Theorem `fourthm`** (Xu–Yu–Zha; Chudnovsky–Seymour `arXiv:2201.11505`, lines 89–114): every
pentagraph on an arbitrary (possibly infinite) vertex type is $4$-colorable. -/
theorem IsPentagraph.colorable_four {V : Type*} {G : SimpleGraph V} (hG : IsPentagraph G) :
    G.Colorable 4 := by
  rw [colorable_iff_forall_connectedComponent]
  intro K
  exact (hG.induce K.supp).colorable_four_of_connected K.connected_toSimpleGraph

/-- Every pentagraph on an arbitrary vertex type has chromatic number at most $4$. -/
theorem IsPentagraph.chromaticNumber_le_four {V : Type*} {G : SimpleGraph V}
    (hG : IsPentagraph G) : G.chromaticNumber ≤ 4 :=
  chromaticNumber_le_iff_colorable.mpr hG.colorable_four

end PentagraphSpheres

end Papers.arxiv_2201_11505
