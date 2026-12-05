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

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order

/-!
# Degeneracy of Distance Spheres and Chromatic Bounds on Bounded-Radius Odd-Cycle-Free Graphs

Under standard Lean axioms, this module formalizes the degeneracy and bounded-radius coloring
arguments for graphs avoiding odd cycles of fixed length $2r + 1$ from Maya Sankar, *Homotopy and
the Homomorphism Threshold of Odd Cycles* (`arXiv:2206.07525v1`). Given a graph $H$ on an
arbitrary (finite or infinite) vertex type $W$, a base vertex $v \in W$, and $r \ge 1$ such that
$H$ is $C_{2r+1}$-free:

- Every nonempty connected subgraph $J$ supported inside a distance sphere $N_s(v)$ ($s \le r$)
  contains a vertex of degree strictly less than $2r$.
- Every induced distance sphere $H[N_s(v)]$ ($s \le r$) is $(2r - 1)$-degenerate and therefore
  $(2r)$-colorable (proved on arbitrary vertex types via Tychonoff compactness).
- Because distance spheres of equal parity and distinct radii have no edges between them, any
  $C_{2r+1}$-free graph in which every vertex lies within extended distance $r$ of $v$ (and more
  generally every induced distance ball $H[N_{\le r}(v)]$) is $(4r)$-colorable.

## Main declarations

- `Papers.«arxiv-2206.07525».distSphere`, `Papers.«arxiv-2206.07525».distBall`:
  Extended-distance spheres $N_s(v)$ and balls $N_{\le r}(v)$ defined via `SimpleGraph.edist`.
- `Papers.«arxiv-2206.07525».colorable_of_forall_finset_induce`:
  De Bruijn--Erdős compactness principle for $c$-colorability on arbitrary vertex types.
- `Papers.«arxiv-2206.07525».IsKDegenerate`,
  `Papers.«arxiv-2206.07525».IsKDegenerate.colorable`:
  Subgraph $k$-degeneracy via `Set.encard` on `SimpleGraph.Subgraph` and its $(k + 1)$-coloring
  consequence on arbitrary vertex types.
- `Papers.«arxiv-2206.07525».exists_encard_neighborSet_lt_of_subset_distSphere`,
  `Papers.«arxiv-2206.07525».minDegree_lt_two_mul_of_subset_distSphere`:
  Parent-iteration degree bound on connected nonempty subgraphs inside $N_s(v)$ ($s \le r$).
- `Papers.«arxiv-2206.07525».isKDegenerate_induce_distSphere`,
  `Papers.«arxiv-2206.07525».colorable_induce_distSphere`:
  $(2r - 1)$-degeneracy and $(2r)$-colorability of induced distance spheres $H[N_s(v)]$ ($s \le r$).
- `Papers.«arxiv-2206.07525».colorable_four_mul_of_cycleFree_of_edist_le`,
  `Papers.«arxiv-2206.07525».chromaticNumber_le_four_mul_of_cycleFree_of_edist_le`,
  `Papers.«arxiv-2206.07525».colorable_induce_distBall`,
  `Papers.«arxiv-2206.07525».chromaticNumber_induce_distBall_le`:
  $(4r)$-colorability and chromatic number bound $\chi(H) \le 4r$ for $C_{2r+1}$-free graphs of
  radius at most $r$ around $v$, and $(4r)$-colorability of induced balls $H[N_{\le r}(v)]$.

## Source correspondence

Corresponds to `main.tex`, Section 4 (lines 517--519, 534) and
Section 4.2 (lines 670--722):
- Distance spheres $N_i(v)$ and balls $N_{\le r}(v)$ (`main.tex` lines 534, 673):
  `distSphere`, `distSphere_def`, `mem_distSphere_iff`, `distSphere_zero`, `self_mem_distBall`,
  `exists_mem_distSphere_adj_of_mem_distSphere_succ`, `le_add_one_of_mem_distSphere_of_adj`,
  `not_adj_of_mem_distSphere_of_mod_two_eq`, `distBall`, `distBall_def`, `mem_distBall_iff`,
  `distBall_eq_biUnion_distSphere`, `edist_induce_distBall_le`.
- Subgraph $k$-degeneracy and $(k + 1)$-colorability (`main.tex` lines 678--681):
  `IsKDegenerate`, `isKDegenerate_def`, `isKDegenerate_iff`, `IsKDegenerate.mono`,
  `IsKDegenerate.isSubgraphDegenerate`, `isKDegenerate_iff_isSubgraphDegenerate`,
  `colorable_of_forall_finset_induce`, `IsKDegenerate.colorable`.
- Minimum degree bound for connected subgraphs inside $N_s(v)$ (`lem:degenerate-N`,
  `main.tex` lines 683--713):
  `exists_encard_neighborSet_lt_of_subset_distSphere`,
  `minDegree_lt_two_mul_of_subset_distSphere`,
  `isKDegenerate_induce_distSphere`, `colorable_induce_distSphere`.
- Bounded-radius chromatic number bound (`keylem3`, `main.tex` lines 517--519, 534, 717--721):
  `colorable_four_mul_of_cycleFree_of_edist_le`,
  `chromaticNumber_le_four_mul_of_cycleFree_of_edist_le`,
  `colorable_induce_distBall`, `chromaticNumber_induce_distBall_le`.
-/

@[expose] public section

namespace Papers.arxiv_2206_07525

/-! ### Extended-Distance Spheres and Balls -/

section DistanceSpheres

variable {W : Type*}

/-- The distance sphere $N_s(v)$ in a simple graph `H`: the set of vertices at extended graph
distance exactly `s` from `v`. Using `SimpleGraph.edist` avoids unreachable-vertex junk values. -/
def distSphere (H : SimpleGraph W) (v : W) (s : ℕ) : Set W :=
  {w : W | H.edist v w = (s : ℕ∞)}

/-- Definitional expansion of `distSphere`. -/
theorem distSphere_def (H : SimpleGraph W) (v : W) (s : ℕ) :
    distSphere H v s = {w : W | H.edist v w = (s : ℕ∞)} := rfl

/-- Membership characterization for `distSphere`. -/
@[simp, grind =]
theorem mem_distSphere_iff {H : SimpleGraph W} {v w : W} {s : ℕ} :
    w ∈ distSphere H v s ↔ H.edist v w = (s : ℕ∞) := Iff.rfl

/-- The closed distance ball $N_{\le r}(v)$ in a simple graph `H`: the set of vertices at extended
graph distance at most `r` from `v`. -/
def distBall (H : SimpleGraph W) (v : W) (r : ℕ) : Set W :=
  {w : W | H.edist v w ≤ (r : ℕ∞)}

/-- Definitional expansion of `distBall`. -/
theorem distBall_def (H : SimpleGraph W) (v : W) (r : ℕ) :
    distBall H v r = {w : W | H.edist v w ≤ (r : ℕ∞)} := rfl

/-- Membership characterization for `distBall`. -/
@[simp, grind =]
theorem mem_distBall_iff {H : SimpleGraph W} {v w : W} {r : ℕ} :
    w ∈ distBall H v r ↔ H.edist v w ≤ (r : ℕ∞) := Iff.rfl

/-- The distance-`0` sphere around `v` is the singleton `{v}`. -/
@[simp]
theorem distSphere_zero (H : SimpleGraph W) (v : W) :
    distSphere H v 0 = {v} := by
  ext w
  simp only [mem_distSphere_iff, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff,
    Set.mem_singleton_iff]
  exact eq_comm

/-- The center `v` belongs to `distBall H v r` for every radius `r`. -/
theorem self_mem_distBall (H : SimpleGraph W) (v : W) (r : ℕ) :
    v ∈ distBall H v r := by
  simp [distBall]

/-- Every closed distance ball is the union of the distance spheres up to its radius. -/
theorem distBall_eq_biUnion_distSphere (H : SimpleGraph W) (v : W) (r : ℕ) :
    distBall H v r = ⋃ s ≤ r, distSphere H v s := by
  ext w
  simp only [mem_distBall_iff, Set.mem_iUnion, mem_distSphere_iff, exists_prop]
  constructor
  · intro hw
    have hne : H.edist v w ≠ ⊤ := (hw.trans_lt (ENat.natCast_lt_top r)).ne
    refine ⟨(H.edist v w).toNat, ENat.toNat_le_of_le_natCast hw, ?_⟩
    exact (ENat.natCast_toNat hne).symm
  · rintro ⟨s, hsr, hs⟩
    rw [hs]
    exact Nat.cast_le.mpr hsr

/-- Parent existence: every vertex in $N_{s+1}(v)$ is adjacent to at least one vertex in
$N_s(v)$. -/
theorem exists_mem_distSphere_adj_of_mem_distSphere_succ {H : SimpleGraph W} {v w : W} {s : ℕ}
    (hw : w ∈ distSphere H v (s + 1)) :
    ∃ u ∈ distSphere H v s, H.Adj w u := by
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hw
  have hnnil : ¬ p.Nil := by
    intro hnil
    have := hnil.length_eq_zero
    omega
  refine ⟨p.penultimate, ?_, (p.adj_penultimate hnnil).symm⟩
  rw [mem_distSphere_iff]
  apply le_antisymm
  · have hlen : p.dropLast.length = s := by
      have := p.length_dropLast_add_one hnnil
      omega
    exact (SimpleGraph.edist_le p.dropLast).trans (by simp [hlen])
  · by_contra! hlt
    have hadj : H.edist p.penultimate w ≤ 1 := by
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr (p.adj_penultimate hnnil)]
    have htri : H.edist v w ≤ H.edist v p.penultimate + H.edist p.penultimate w :=
      SimpleGraph.edist_triangle
    have hle_s : H.edist v p.penultimate + 1 ≤ (s : ℕ∞) := Order.add_one_le_of_lt hlt
    have hbad : ((s + 1 : ℕ) : ℕ∞) ≤ (s : ℕ∞) := by
      calc ((s + 1 : ℕ) : ℕ∞) = H.edist v w := hw.symm
        _ ≤ H.edist v p.penultimate + H.edist p.penultimate w := htri
        _ ≤ H.edist v p.penultimate + 1 := add_le_add_right hadj _
        _ ≤ (s : ℕ∞) := hle_s
    exact absurd (Nat.cast_le.mp hbad) (by omega)

/-- Adjacent vertices lie in distance spheres whose radii differ by at most `1`. -/
theorem le_add_one_of_mem_distSphere_of_adj {H : SimpleGraph W} {v w₁ w₂ : W} {s t : ℕ}
    (hw₁ : w₁ ∈ distSphere H v s) (hw₂ : w₂ ∈ distSphere H v t) (hadj : H.Adj w₁ w₂) :
    s ≤ t + 1 ∧ t ≤ s + 1 := by
  have he12 : H.edist w₁ w₂ = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj
  have he21 : H.edist w₂ w₁ = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj.symm
  have h1 : ((s : ℕ) : ℕ∞) ≤ ((t + 1 : ℕ) : ℕ∞) := by
    calc ((s : ℕ) : ℕ∞) = H.edist v w₁ := hw₁.symm
      _ ≤ H.edist v w₂ + H.edist w₂ w₁ := SimpleGraph.edist_triangle
      _ = ((t + 1 : ℕ) : ℕ∞) := by rw [hw₂, he21, Nat.cast_add, Nat.cast_one]
  have h2 : ((t : ℕ) : ℕ∞) ≤ ((s + 1 : ℕ) : ℕ∞) := by
    calc ((t : ℕ) : ℕ∞) = H.edist v w₂ := hw₂.symm
      _ ≤ H.edist v w₁ + H.edist w₁ w₂ := SimpleGraph.edist_triangle
      _ = ((s + 1 : ℕ) : ℕ∞) := by rw [hw₁, he12, Nat.cast_add, Nat.cast_one]
  exact ⟨Nat.cast_le.mp h1, Nat.cast_le.mp h2⟩

/-- Distance spheres of the same parity with distinct radii have no edges between them. -/
theorem not_adj_of_mem_distSphere_of_mod_two_eq {H : SimpleGraph W} {v w₁ w₂ : W} {s t : ℕ}
    (hw₁ : w₁ ∈ distSphere H v s) (hw₂ : w₂ ∈ distSphere H v t)
    (hpar : s % 2 = t % 2) (hne : s ≠ t) :
    ¬ H.Adj w₁ w₂ := by
  intro hadj
  obtain ⟨h1, h2⟩ := le_add_one_of_mem_distSphere_of_adj hw₁ hw₂ hadj
  omega

/-- Shortest paths from `v` to any vertex in `distBall H v r` stay inside `distBall H v r`, so
extended distances from `v` inside the induced subgraph `H.induce (distBall H v r)` remain at most
`r`. -/
theorem edist_induce_distBall_le (H : SimpleGraph W) (v : W) (r : ℕ)
    (w : distBall H v r) :
    (H.induce (distBall H v r)).edist ⟨v, self_mem_distBall H v r⟩ w ≤ (r : ℕ∞) := by
  have hw : H.edist v w.1 ≤ (r : ℕ∞) := w.2
  have hne : H.edist v w.1 ≠ ⊤ := (hw.trans_lt (ENat.natCast_lt_top r)).ne
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
  have hsupp : ∀ x ∈ p.support, x ∈ distBall H v r := by
    intro x hx
    rw [mem_distBall_iff]
    obtain ⟨q₁, q₂, hq⟩ := p.mem_support_iff_exists_append.mp hx
    have hlen : (q₁.length : ℕ∞) ≤ (p.length : ℕ∞) := by
      exact_mod_cast (by
        have := congrArg SimpleGraph.Walk.length hq
        rw [SimpleGraph.Walk.length_append] at this
        omega : q₁.length ≤ p.length)
    exact (SimpleGraph.edist_le q₁).trans (hlen.trans (hp ▸ hw))
  let p' : (H.induce (distBall H v r)).Walk ⟨v, self_mem_distBall H v r⟩ w :=
    (p.induce (distBall H v r) hsupp).copy rfl (Subtype.ext rfl)
  have hp'_len : (p'.length : ℕ∞) = (p.length : ℕ∞) := by
    have hmap := congrArg SimpleGraph.Walk.length
      (SimpleGraph.Walk.map_induce (s := distBall H v r) p hsupp)
    rw [SimpleGraph.Walk.length_map] at hmap
    simp [p', hmap]
  exact (SimpleGraph.edist_le p').trans (hp'_len.trans_le (hp ▸ hw))

end DistanceSpheres

/-! ### Compactness Coloring and Subgraph $k$-Degeneracy -/

section Degeneracy

variable {W : Type*}

/-- **De Bruijn--Erdős compactness theorem**: if every finite induced subgraph of `G` is
`c`-colorable, then `G` itself is `c`-colorable. Proved directly via
`isCompact_iff_finite_subfamily_closed` on the compact product space `W → Fin c`. -/
theorem colorable_of_forall_finset_induce {G : SimpleGraph W} {c : ℕ}
    (hfin : ∀ S : Finset W, (G.induce (S : Set W)).Colorable c) :
    G.Colorable c := by
  classical
  let _ : TopologicalSpace (Fin c) := ⊥
  have _ : DiscreteTopology (Fin c) := ⟨rfl⟩
  have _ : CompactSpace (Fin c) := Finite.compactSpace
  let K : ∀ e : {p : W × W // G.Adj p.1 p.2}, Set (W → Fin c) :=
    fun e ↦ {f : W → Fin c | f e.1.1 ≠ f e.1.2}
  have hK_closed : ∀ e, IsClosed (K e) := by
    intro e
    have hcont : Continuous (fun f : W → Fin c ↦ (f e.1.1, f e.1.2)) :=
      (continuous_apply e.1.1).prodMk (continuous_apply e.1.2)
    exact (isClosed_discrete {q : Fin c × Fin c | q.1 ≠ q.2}).preimage hcont
  by_contra hnot
  have hdisj : Disjoint (Set.univ : Set (W → Fin c)) (⋂ e, K e) := by
    rw [Set.disjoint_left]
    intro f _ hf
    rw [Set.mem_iInter] at hf
    exact hnot ⟨SimpleGraph.Coloring.mk f fun {u v} hadj ↦ hf ⟨(u, v), hadj⟩⟩
  obtain ⟨t, ht⟩ :=
    (isCompact_iff_finite_subfamily_closed.mp isCompact_univ) K hK_closed hdisj
  let S : Finset W := t.biUnion fun e ↦ {e.1.1, e.1.2}
  obtain ⟨C⟩ := hfin S
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · by_cases hW : IsEmpty W
    · exact hnot (SimpleGraph.Colorable.of_isEmpty 0)
    · rw [not_isEmpty_iff] at hW
      obtain ⟨w₀⟩ := hW
      obtain ⟨C₀⟩ := hfin {w₀}
      exact Fin.elim0 (C₀ ⟨w₀, Finset.mem_singleton_self w₀⟩)
  · let f₀ : W → Fin c := fun w ↦ if hw : w ∈ S then C ⟨w, hw⟩ else ⟨0, hc⟩
    have hf₀ : f₀ ∈ ⋂ e ∈ t, K e := by
      rw [Set.mem_iInter₂]
      intro e he
      have h1 : e.1.1 ∈ S := Finset.mem_biUnion.mpr ⟨e, he, by simp⟩
      have h2 : e.1.2 ∈ S := Finset.mem_biUnion.mpr ⟨e, he, by simp⟩
      simpa only [K, Set.mem_ofPred_eq, f₀, h1, h2, ↓reduceDIte] using
        C.valid (v := ⟨e.1.1, h1⟩) (w := ⟨e.1.2, h2⟩) e.2
    exact Set.disjoint_left.mp ht (Set.mem_univ f₀) hf₀

/-- A simple graph `G` is *$k$-degenerate* if every nonempty subgraph `J` of `G` contains a vertex
whose degree in `J` (measured by `Set.encard` to handle finite and infinite graphs uniformly) is at
most `k`. -/
def IsKDegenerate (G : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ J : G.Subgraph, J.verts.Nonempty → ∃ w ∈ J.verts, (J.neighborSet w).encard ≤ (k : ℕ∞)

/-- Definitional expansion of `IsKDegenerate`. -/
theorem isKDegenerate_def (G : SimpleGraph W) (k : ℕ) :
    IsKDegenerate G k =
      ∀ J : G.Subgraph, J.verts.Nonempty → ∃ w ∈ J.verts, (J.neighborSet w).encard ≤ (k : ℕ∞) :=
  rfl

/-- Logical characterization of `IsKDegenerate`. -/
@[simp, grind =]
theorem isKDegenerate_iff {G : SimpleGraph W} {k : ℕ} :
    IsKDegenerate G k ↔
      ∀ J : G.Subgraph, J.verts.Nonempty → ∃ w ∈ J.verts, (J.neighborSet w).encard ≤ (k : ℕ∞) :=
  Iff.rfl

/-- Monotonicity of `IsKDegenerate` in the degeneracy bound `k`. -/
theorem IsKDegenerate.mono {G : SimpleGraph W} {k₁ k₂ : ℕ}
    (h : IsKDegenerate G k₁) (hle : k₁ ≤ k₂) : IsKDegenerate G k₂ :=
  fun J hne ↦ let ⟨w, hw, hc⟩ := h J hne; ⟨w, hw, hc.trans (Nat.cast_le.mpr hle)⟩

/-- Every $k$-degenerate graph (on an arbitrary vertex type) is `k`-subgraph-degenerate in the
finite-induced sense `SimpleGraph.IsSubgraphDegenerate`. -/
theorem IsKDegenerate.isSubgraphDegenerate {G : SimpleGraph W} {k : ℕ}
    (h : IsKDegenerate G k) : G.IsSubgraphDegenerate k := by
  intro S hSfin hSne
  let J : G.Subgraph := (⊤ : G.Subgraph).induce S
  obtain ⟨w, hw, hdeg⟩ := h J (by simpa [J] using hSne)
  have hwS : w ∈ S := by simpa [J] using hw
  have heq : J.neighborSet w = {u ∈ S | G.Adj w u} := by
    ext u
    simp [J, hwS]
  rw [heq] at hdeg
  have hfin_nb : {u ∈ S | G.Adj w u}.Finite := hSfin.subset fun _ hu ↦ hu.1
  refine ⟨w, hwS, ?_⟩
  have hncard : (({u ∈ S | G.Adj w u}.ncard : ℕ) : ℕ∞) = {u ∈ S | G.Adj w u}.encard := by
    rw [hfin_nb.encard_eq_coe_toFinset_card, Set.ncard_eq_toFinset_card _ hfin_nb]
  exact Nat.cast_le.mp (hncard.trans_le hdeg)

/-- On a finite vertex type, `IsKDegenerate G k` is equivalent to
`SimpleGraph.IsSubgraphDegenerate G k`. -/
theorem isKDegenerate_iff_isSubgraphDegenerate [Finite W] {G : SimpleGraph W} {k : ℕ} :
    IsKDegenerate G k ↔ G.IsSubgraphDegenerate k := by
  refine ⟨IsKDegenerate.isSubgraphDegenerate, fun h J hne ↦ ?_⟩
  obtain ⟨w, hw, hcard⟩ := h J.verts J.verts.toFinite hne
  refine ⟨w, hw, ?_⟩
  have hsub : J.neighborSet w ⊆ {u ∈ J.verts | G.Adj w u} :=
    fun u hu ↦ ⟨J.edge_vert hu.symm, J.adj_sub hu⟩
  calc (J.neighborSet w).encard
      ≤ {u ∈ J.verts | G.Adj w u}.encard := Set.encard_le_encard hsub
    _ = (({u ∈ J.verts | G.Adj w u}.ncard : ℕ) : ℕ∞) := by
        have hfin : {u ∈ J.verts | G.Adj w u}.Finite := Set.toFinite _
        rw [hfin.encard_eq_coe_toFinset_card, Set.ncard_eq_toFinset_card _ hfin]
    _ ≤ (k : ℕ∞) := Nat.cast_le.mpr hcard

/-- Every $k$-degenerate graph on an arbitrary (finite or infinite) vertex type is
`(k + 1)`-colorable. -/
theorem IsKDegenerate.colorable {G : SimpleGraph W} {k : ℕ}
    (h : IsKDegenerate G k) : G.Colorable (k + 1) :=
  colorable_of_forall_finset_induce fun S ↦
    (h.isSubgraphDegenerate.induce (S : Set W)).colorable_of_finite

end Degeneracy

/-! ### Parent-Iteration Degree Bound on Distance Spheres (`lem:degenerate-N`) -/

section SphereDegeneracy

variable {W : Type*}

/-- Greedy path-extension helper: if every vertex of `J` has degree at least `N` in `J`, any simple
path `p : J.coe.Walk x y` can be extended by `d` fresh vertices avoiding a given finite forbidden
set `forb`, provided `forb.card + p.length + d ≤ N`. -/
private lemma exists_extended_path_avoiding {H : SimpleGraph W} {J : H.Subgraph}
    {N : ℕ} (hdeg : ∀ w ∈ J.verts, (N : ℕ∞) ≤ (J.neighborSet w).encard)
    (forb : Finset W) {x y : J.verts} (p : J.coe.Walk x y) (hp : p.IsPath) :
    ∀ d : ℕ, forb.card + p.length + d ≤ N →
      ∃ (z : J.verts) (q : J.coe.Walk y z),
        q.length = d ∧ (p.append q).IsPath ∧
        ∀ u ∈ q.support, u = y ∨ (u : W) ∉ forb := by
  classical
  intro d
  induction d with
  | zero =>
    intro _
    exact ⟨y, .nil, rfl, by simpa using hp, fun u hu ↦ Or.inl (by simpa using hu)⟩
  | succ d ih =>
    intro hbound
    obtain ⟨z, q, hq_len, hpq_path, hq_forb⟩ := ih (by omega)
    let pq := p.append q
    let suppSet : Finset W := (pq.support.map Subtype.val).toFinset
    let bad : Finset W := (forb ∪ suppSet).erase z.1
    have hpq_len : pq.length = p.length + d := by
      rw [SimpleGraph.Walk.length_append, hq_len]
    have hz_mem : z.1 ∈ forb ∪ suppSet := by
      rw [Finset.mem_union]
      right
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (f := Subtype.val) pq.end_mem_support)
    have hbad_card : bad.card < N := by
      have hsupp_card : suppSet.card ≤ p.length + d + 1 := by
        calc suppSet.card
            ≤ (pq.support.map Subtype.val).length := List.toFinset_card_le _
          _ = pq.support.length := List.length_map _
          _ = pq.length + 1 := pq.length_support
          _ = p.length + d + 1 := by rw [hpq_len]
      have hunion : (forb ∪ suppSet).card ≤ forb.card + suppSet.card :=
        Finset.card_union_le forb suppSet
      have herase : bad.card + 1 = (forb ∪ suppSet).card :=
        Finset.card_erase_add_one hz_mem
      omega
    have hnot_sub : ¬ J.neighborSet z.1 ⊆ (bad : Set W) := by
      intro hsub
      have henc := (hdeg z.1 z.2).trans (Set.encard_le_encard hsub)
      rw [Set.encard_coe_eq_coe_finsetCard] at henc
      exact absurd (Nat.cast_le.mp henc) (by omega)
    obtain ⟨u_val, hu_nb, hu_not_bad⟩ := Set.not_subset.mp hnot_sub
    have hu_ne_z : u_val ≠ z.1 := (J.adj_sub hu_nb).ne'
    have hu_not_union : u_val ∉ forb ∪ suppSet := by
      intro hmem
      exact hu_not_bad (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hu_ne_z, hmem⟩))
    have hu_mem : u_val ∈ J.verts := J.edge_vert hu_nb.symm
    let u : J.verts := ⟨u_val, hu_mem⟩
    have hadj : J.coe.Adj z u := hu_nb
    have hu_not_forb : u_val ∉ forb :=
      fun h ↦ hu_not_union (Finset.mem_union_left _ h)
    have hu_not_pq : u ∉ pq.support := by
      intro hmem
      apply hu_not_union
      exact Finset.mem_union_right _
        (List.mem_toFinset.mpr (List.mem_map_of_mem (f := Subtype.val) hmem))
    refine ⟨u, q.concat hadj, by simp [hq_len], ?_, ?_⟩
    · rw [SimpleGraph.Walk.append_concat]
      exact hpq_path.concat hu_not_pq hadj
    · intro x' hx'
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx'
      rcases hx' with hx_old | rfl
      · exact hq_forb x' hx_old
      · exact Or.inr hu_not_forb

/-- Every iterate $\alpha^i(w)$ of a parent map on $w \in N_s(v)$ ($i \le s$) lies in
$N_{s - i}(v)$. -/
private lemma iterate_mem_distSphere {H : SimpleGraph W} {v : W}
    (α : W → W) (hα : ∀ {i : ℕ} {x : W}, x ∈ distSphere H v (i + 1) →
      α x ∈ distSphere H v i ∧ H.Adj x (α x)) :
    ∀ (i : ℕ) {s : ℕ}, i ≤ s → ∀ {w : W}, w ∈ distSphere H v s →
      α^[i] w ∈ distSphere H v (s - i)
  | 0, _, _, _, hw => by simpa using hw
  | i + 1, s, his, _, hw => by
    have hs_eq : s = (s - 1) + 1 := by omega
    have hw' : _ ∈ distSphere H v ((s - 1) + 1) := hs_eq ▸ hw
    have h1 := (hα hw').1
    have hrec := iterate_mem_distSphere α hα i (s := s - 1) (by omega) h1
    rw [Function.iterate_succ_apply]
    convert hrec using 2
    omega

/-- Constructing the parent-climb walk $w \to \alpha(w) \to \cdots \to \alpha^t(w)$ of length `t`
for a vertex $w \in N_s(v)$ with $t \le s$, built via `Walk.concat` at the top so that the
endpoint has definitional type $\alpha^t(w)$. -/
private noncomputable def climbWalk {H : SimpleGraph W} {v : W}
    (α : W → W) (hα : ∀ {i : ℕ} {x : W}, x ∈ distSphere H v (i + 1) →
      α x ∈ distSphere H v i ∧ H.Adj x (α x)) :
    ∀ (t : ℕ) {s : ℕ}, t ≤ s → ∀ (w : W), w ∈ distSphere H v s →
      H.Walk w (α^[t] w)
  | 0, _, _, _, _ => .nil
  | t + 1, s, hts, w, hw =>
    let p := climbWalk α hα t (Nat.le_of_succ_le hts) w hw
    have hmem : α^[t] w ∈ distSphere H v ((s - t - 1) + 1) := by
      have hm := iterate_mem_distSphere α hα t (Nat.le_of_succ_le hts) hw
      have heq : s - t = (s - t - 1) + 1 := by omega
      exact heq ▸ hm
    (p.concat (hα hmem).2).copy rfl (Function.iterate_succ_apply' α t w).symm

private lemma length_climbWalk {H : SimpleGraph W} {v : W}
    (α : W → W) (hα : ∀ {i : ℕ} {x : W}, x ∈ distSphere H v (i + 1) →
      α x ∈ distSphere H v i ∧ H.Adj x (α x)) :
    ∀ (t : ℕ) {s : ℕ} (hts : t ≤ s) (w : W) (hw : w ∈ distSphere H v s),
      (climbWalk α hα t hts w hw).length = t
  | 0, _, _, _, _ => rfl
  | t + 1, _, hts, w, hw => by
    dsimp only [climbWalk]
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_concat,
      length_climbWalk α hα t (Nat.le_of_succ_le hts) w hw]

private lemma support_climbWalk {H : SimpleGraph W} {v : W}
    (α : W → W) (hα : ∀ {i : ℕ} {x : W}, x ∈ distSphere H v (i + 1) →
      α x ∈ distSphere H v i ∧ H.Adj x (α x)) :
    ∀ (t : ℕ) {s : ℕ} (hts : t ≤ s) (w : W) (hw : w ∈ distSphere H v s),
      (climbWalk α hα t hts w hw).support =
        (List.range (t + 1)).map (fun i ↦ α^[i] w)
  | 0, _, _, w, _ => by simp [climbWalk]
  | t + 1, _, hts, w, hw => by
    dsimp only [climbWalk]
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_concat,
      support_climbWalk α hα t (Nat.le_of_succ_le hts) w hw]
    conv_rhs =>
      rw [List.range_succ, List.map_append, List.map_singleton, Function.iterate_succ_apply']

private lemma isPath_climbWalk {H : SimpleGraph W} {v : W}
    (α : W → W) (hα : ∀ {i : ℕ} {x : W}, x ∈ distSphere H v (i + 1) →
      α x ∈ distSphere H v i ∧ H.Adj x (α x))
    (t : ℕ) {s : ℕ} (hts : t ≤ s) (w : W) (hw : w ∈ distSphere H v s) :
    (climbWalk α hα t hts w hw).IsPath := by
  refine SimpleGraph.Walk.IsPath.mk' ?_
  rw [support_climbWalk]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj hij
  rw [List.mem_range] at hi hj
  have hmi : H.edist v (α^[i] w) = ((s - i : ℕ) : ℕ∞) :=
    iterate_mem_distSphere α hα i (by omega) hw
  have hmj : H.edist v (α^[j] w) = ((s - j : ℕ) : ℕ∞) :=
    iterate_mem_distSphere α hα j (by omega) hw
  rw [hij] at hmi
  have hsub : s - i = s - j := Nat.cast_injective (hmi.symm.trans hmj)
  omega

/-- Key cycle-freeness step: if `H` is $C_{2r+1}$-free, $\alpha^t(w) = \alpha^t(w')$, and `w` and
`w'` are joined in $J \subseteq N_s(v)$ ($s \le r$) by a path of length $2r - 2t + 1$, then
$\alpha^{t-1}(w) = \alpha^{t-1}(w')$. -/
private lemma iterate_pred_eq_of_path_odd {H : SimpleGraph W} {r s t : ℕ}
    (hr : 1 ≤ r) (hfree : (SimpleGraph.cycleGraph (2 * r + 1)).Free H)
    {v : W} (hs : s ≤ r) {J : H.Subgraph} (hJ_sub : J.verts ⊆ distSphere H v s)
    (hts : t ≤ s) (ht_pos : 0 < t)
    (α : W → W) (hα : ∀ {i : ℕ} {x : W}, x ∈ distSphere H v (i + 1) →
      α x ∈ distSphere H v i ∧ H.Adj x (α x))
    {w w' : J.verts} (hconst_t : α^[t] w.1 = α^[t] w'.1)
    (P : J.coe.Walk w w') (hP_path : P.IsPath) (hP_len : P.length = 2 * r - 2 * t + 1) :
    α^[t - 1] w.1 = α^[t - 1] w'.1 := by
  by_contra hne
  have hdiff : ∀ i < t, α^[i] w.1 ≠ α^[i] w'.1 := by
    intro i hi heq
    apply hne
    have hadd : (t - 1 - i) + i = t - 1 := by omega
    rw [← hadd, Function.iterate_add_apply, Function.iterate_add_apply, heq]
  have hw_sp : w.1 ∈ distSphere H v s := hJ_sub w.2
  have hw'_sp : w'.1 ∈ distSphere H v s := hJ_sub w'.2
  let cw := climbWalk α hα t hts w.1 hw_sp
  let cw' := climbWalk α hα t hts w'.1 hw'_sp
  let PH : H.Walk w.1 w'.1 := (P.map J.hom).copy (J.hom_apply w) (J.hom_apply w')
  have hcw_path : cw.IsPath := isPath_climbWalk α hα t hts w.1 hw_sp
  have hcw'_path : cw'.IsPath := isPath_climbWalk α hα t hts w'.1 hw'_sp
  have hPH_path : PH.IsPath :=
    (SimpleGraph.Walk.isPath_copy _ (J.hom_apply w) (J.hom_apply w')).mpr
      (hP_path.map Subtype.val_injective)
  have hPH_sp : ∀ x ∈ PH.support, x ∈ distSphere H v s := by
    intro x hx
    dsimp only [PH] at hx
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hx
    obtain ⟨u, _, rfl⟩ := hx
    exact hJ_sub u.2
  have hcw_len : cw.length = t := length_climbWalk α hα t hts w.1 hw_sp
  have hcw'_len : cw'.length = t := length_climbWalk α hα t hts w'.1 hw'_sp
  have hPH_len : PH.length = 2 * r - 2 * t + 1 := by
    dsimp only [PH]
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map, hP_len]
  let p₁ : H.Walk (α^[t] w.1) w'.1 := cw.reverse.append PH
  let p₂ : H.Walk w'.1 (α^[t] w.1) := cw'.copy rfl hconst_t.symm
  have hp₁ : p₁.IsPath := by
    refine (SimpleGraph.Walk.isPath_append' cw.reverse PH).mpr
      ⟨hcw_path.reverse.dropLast, hPH_path, List.disjoint_left.mpr ?_⟩
    intro z hz₁ hz₂
    have hdrop : cw.reverse.support.dropLast =
        ((List.range t).map (fun i ↦ α^[i + 1] w.1)).reverse := by
      rw [SimpleGraph.Walk.support_reverse, support_climbWalk α hα t hts w.1 hw_sp,
        List.range_succ_eq_map, List.map_cons, List.map_map, Function.iterate_zero_apply,
        List.reverse_cons, List.dropLast_concat]
      rfl
    rw [hdrop, List.mem_reverse, List.mem_map] at hz₁
    obtain ⟨i, hi, rfl⟩ := hz₁
    rw [List.mem_range] at hi
    have he₁ : H.edist v (α^[i + 1] w.1) = ((s - (i + 1) : ℕ) : ℕ∞) :=
      iterate_mem_distSphere α hα (i + 1) (by omega) hw_sp
    have he₂ : H.edist v (α^[i + 1] w.1) = (s : ℕ∞) := hPH_sp _ hz₂
    have : s - (i + 1) = s := Nat.cast_injective (he₁.symm.trans he₂)
    omega
  have hp₂ : p₂.IsPath := (SimpleGraph.Walk.isPath_copy cw' rfl hconst_t.symm).mpr hcw'_path
  have hp₁_len : p₁.length = t + (2 * r - 2 * t + 1) := by
    dsimp only [p₁]
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hcw_len, hPH_len]
  have hcyc : (p₁.append p₂).IsCycle := by
    refine hp₁.isCycle_append hp₂ (List.disjoint_left.mpr ?_) (Or.inl (by omega))
    intro z hz₁ hz₂
    have htail₂ : p₂.support.tail = (List.range t).map (fun j ↦ α^[j + 1] w'.1) := by
      dsimp only [p₂]
      rw [SimpleGraph.Walk.support_copy, support_climbWalk α hα t hts w'.1 hw'_sp,
        List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
      rfl
    rw [htail₂, List.mem_map] at hz₂
    obtain ⟨j, hj, hzj⟩ := hz₂
    rw [List.mem_range] at hj
    have hz_edist : H.edist v z = ((s - (j + 1) : ℕ) : ℕ∞) := by
      rw [← hzj]
      exact iterate_mem_distSphere α hα (j + 1) (by omega) hw'_sp
    dsimp only [p₁] at hz₁
    rw [SimpleGraph.Walk.mem_tail_support_append_iff] at hz₁
    rcases hz₁ with hzcw | hzPH
    · have htail₁ : cw.reverse.support.tail =
          ((List.range t).map (fun i ↦ α^[i] w.1)).reverse := by
        rw [SimpleGraph.Walk.support_reverse, support_climbWalk α hα t hts w.1 hw_sp,
          List.range_succ, List.map_append, List.map_singleton, List.reverse_concat',
          List.tail_cons]
      rw [htail₁, List.mem_reverse, List.mem_map] at hzcw
      obtain ⟨i, hi, hzi⟩ := hzcw
      rw [List.mem_range] at hi
      have hzi_edist : H.edist v z = ((s - i : ℕ) : ℕ∞) := by
        rw [← hzi]
        exact iterate_mem_distSphere α hα i (by omega) hw_sp
      have hsub_eq : s - i = s - (j + 1) :=
        Nat.cast_injective (hzi_edist.symm.trans hz_edist)
      have hij_eq : i = j + 1 := by omega
      exact hdiff i hi (hzi.trans (hij_eq ▸ hzj.symm))
    · have hz_s : H.edist v z = (s : ℕ∞) := hPH_sp z (List.mem_of_mem_tail hzPH)
      have : s - (j + 1) = s := Nat.cast_injective (hz_edist.symm.trans hz_s)
      omega
  have hQ_len : (p₁.append p₂).length = 2 * r + 1 := by
    rw [SimpleGraph.Walk.length_append, hp₁_len]
    dsimp only [p₂]
    rw [SimpleGraph.Walk.length_copy, hcw'_len]
    omega
  exact hfree ((SimpleGraph.cycleGraph_isContained_iff (by omega)).mpr
    ⟨α^[t] w.1, p₁.append p₂, hcyc, hQ_len⟩)

/-- Inductive descent step: if $\alpha^t$ is constant on a connected subgraph $J \subseteq N_s(v)$
whose vertices all have degree at least $2r$ in $J$, then $\alpha^{t-1}$ is also constant on $J$. -/
private lemma iterate_pred_eq_of_forall_eq {H : SimpleGraph W} {r s t : ℕ}
    (hr : 1 ≤ r) (hfree : (SimpleGraph.cycleGraph (2 * r + 1)).Free H)
    {v : W} (hs : s ≤ r) {J : H.Subgraph} (hconn : J.Preconnected)
    (hJ_sub : J.verts ⊆ distSphere H v s)
    (hdeg : ∀ w ∈ J.verts, ((2 * r : ℕ) : ℕ∞) ≤ (J.neighborSet w).encard)
    (hts : t ≤ s) (ht_pos : 0 < t)
    (α : W → W) (hα : ∀ {i : ℕ} {x : W}, x ∈ distSphere H v (i + 1) →
      α x ∈ distSphere H v i ∧ H.Adj x (α x))
    (hconst_t : ∀ x y : J.verts, α^[t] x.1 = α^[t] y.1) :
    ∀ x y : J.verts, α^[t - 1] x.1 = α^[t - 1] y.1 := by
  classical
  have h_two : ∀ {x u y : J.verts}, J.coe.Adj x u → J.coe.Adj u y →
      α^[t - 1] x.1 = α^[t - 1] y.1 := by
    intro x u y hxu huy
    have hcard_le : ({x.1, y.1} : Finset W).card ≤ 2 := Finset.card_le_two
    obtain ⟨z, q, hq_len, hq_path_raw, hq_forb⟩ :=
      exists_extended_path_avoiding hdeg {x.1, y.1} (.nil : J.coe.Walk u u) .nil (2 * r - 2 * t)
        (by simp only [SimpleGraph.Walk.length_nil]; omega)
    have hq_path : q.IsPath := by simpa using hq_path_raw
    have hx_not_q : x ∉ q.support := by
      intro hmem
      rcases hq_forb x hmem with rfl | hnot
      · exact hxu.ne rfl
      · exact hnot (by simp)
    have hy_not_q : y ∉ q.support := by
      intro hmem
      rcases hq_forb y hmem with rfl | hnot
      · exact huy.ne' rfl
      · exact hnot (by simp)
    have hxz := iterate_pred_eq_of_path_odd hr hfree hs hJ_sub hts ht_pos α hα (hconst_t x z)
      (.cons hxu q) (hq_path.cons hx_not_q) (by rw [SimpleGraph.Walk.length_cons, hq_len])
    have hyz := iterate_pred_eq_of_path_odd hr hfree hs hJ_sub hts ht_pos α hα (hconst_t y z)
      (.cons huy.symm q) (hq_path.cons hy_not_q) (by rw [SimpleGraph.Walk.length_cons, hq_len])
    exact hxz.trans hyz.symm
  have h_even : ∀ (m : ℕ) {x y : J.verts} (p : J.coe.Walk x y),
      p.length = 2 * m → α^[t - 1] x.1 = α^[t - 1] y.1 := by
    intro m
    induction m with
    | zero =>
      intro x y p hp
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp
    | succ m ih =>
      intro x y p hp
      match p with
      | .nil => simp at hp
      | .cons _ .nil =>
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hp
        omega
      | .cons h₁ (.cons h₂ rest) =>
        simp only [SimpleGraph.Walk.length_cons] at hp
        exact (h_two h₁ h₂).trans (ih rest (by omega))
  intro x y
  obtain ⟨W₀⟩ := hconn x y
  let P : J.coe.Walk x y := W₀.bypass
  have hP : P.IsPath := W₀.bypass_isPath
  rcases Nat.even_or_odd' P.length with ⟨m, hm | hm⟩
  · exact h_even m P hm
  · by_cases hle : 2 * r - 2 * t + 1 ≤ P.length
    · let n := 2 * r - 2 * t + 1
      have htake_len : (P.take n).length = 2 * r - 2 * t + 1 := by
        rw [SimpleGraph.Walk.take_length]
        omega
      have h1 := iterate_pred_eq_of_path_odd hr hfree hs hJ_sub hts ht_pos α hα
        (hconst_t x (P.getVert n)) (P.take n) (hP.take n) htake_len
      have hdrop_len : (P.drop n).length = 2 * (m - (r - t)) := by
        rw [SimpleGraph.Walk.drop_length]
        omega
      have h2 := h_even (m - (r - t)) (P.drop n) hdrop_len
      exact h1.trans h2
    · push Not at hle
      let d := (2 * r - 2 * t + 1) - P.length
      obtain ⟨z, q, hq_len, hPq_path, _⟩ :=
        exists_extended_path_avoiding hdeg ∅ P hP d (by simp only [Finset.card_empty]; omega)
      have hPq_len : (P.append q).length = 2 * r - 2 * t + 1 := by
        rw [SimpleGraph.Walk.length_append, hq_len]
        omega
      have h1 := iterate_pred_eq_of_path_odd hr hfree hs hJ_sub hts ht_pos α hα
        (hconst_t x z) (P.append q) hPq_path hPq_len
      have hq_even : q.length = 2 * (r - t - m) := by omega
      have h2 := h_even (r - t - m) q hq_even
      exact h1.trans h2.symm

/-- **Minimum-degree bound on distance spheres** (general subgraph form):
for $r \ge 1$, any $C_{2r+1}$-free graph $H$ on an arbitrary vertex type $W$, any vertex $v \in W$,
any $s \le r$, and any nonempty connected subgraph $J$ of $H$ with $V(J) \subseteq N_s(v)$, there
exists a vertex $w \in V(J)$ with degree strictly less than $2r$ in $J$. -/
theorem exists_encard_neighborSet_lt_of_subset_distSphere
    {H : SimpleGraph W} {r s : ℕ} (hr : 1 ≤ r)
    (hfree : (SimpleGraph.cycleGraph (2 * r + 1)).Free H)
    (v : W) (hs : s ≤ r) {J : H.Subgraph}
    (hne : J.verts.Nonempty) (hconn : J.Preconnected)
    (hsub : J.verts ⊆ distSphere H v s) :
    ∃ w ∈ J.verts, (J.neighborSet w).encard < (2 * r : ℕ∞) := by
  classical
  by_contra hnot
  push Not at hnot
  have hdeg : ∀ w ∈ J.verts, ((2 * r : ℕ) : ℕ∞) ≤ (J.neighborSet w).encard := by
    intro w hw
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hnot w hw
  let α : W → W := fun x ↦
    if hx : ∃ i : ℕ, x ∈ distSphere H v (i + 1) then
      (exists_mem_distSphere_adj_of_mem_distSphere_succ hx.choose_spec).choose
    else x
  have hα : ∀ {i : ℕ} {x : W}, x ∈ distSphere H v (i + 1) →
      α x ∈ distSphere H v i ∧ H.Adj x (α x) := by
    intro i x hx_i
    have hex : ∃ j : ℕ, x ∈ distSphere H v (j + 1) := ⟨i, hx_i⟩
    have hα_eq : α x =
        (exists_mem_distSphere_adj_of_mem_distSphere_succ hex.choose_spec).choose :=
      dite_eq_left hex
    have hspec := (exists_mem_distSphere_adj_of_mem_distSphere_succ hex.choose_spec).choose_spec
    have hj_eq : hex.choose = i := by
      have he₁ : H.edist v x = ((hex.choose + 1 : ℕ) : ℕ∞) := hex.choose_spec
      have he₂ : H.edist v x = ((i + 1 : ℕ) : ℕ∞) := hx_i
      have hsucc : hex.choose + 1 = i + 1 := Nat.cast_injective (he₁.symm.trans he₂)
      omega
    simpa only [← hα_eq, ← hj_eq] using hspec
  have hconst : ∀ k ≤ s, ∀ x y : J.verts, α^[s - k] x.1 = α^[s - k] y.1 := by
    intro k
    induction k with
    | zero =>
      intro _ x y
      have hx0 : α^[s] x.1 ∈ distSphere H v 0 := by
        simpa using iterate_mem_distSphere α hα s le_rfl (hsub x.2)
      have hy0 : α^[s] y.1 ∈ distSphere H v 0 := by
        simpa using iterate_mem_distSphere α hα s le_rfl (hsub y.2)
      rw [distSphere_zero, Set.mem_singleton_iff] at hx0 hy0
      simp [hx0, hy0]
    | succ k ih =>
      intro hks x y
      have hstep := iterate_pred_eq_of_forall_eq hr hfree hs hconn hsub hdeg
        (t := s - k) (by omega) (by omega) α hα (ih (by omega)) x y
      have hsub_eq : s - (k + 1) = (s - k) - 1 := by omega
      rwa [hsub_eq]
  have hconst_zero : ∀ x y : J.verts, x.1 = y.1 := by
    intro x y
    simpa using hconst s le_rfl x y
  obtain ⟨w₀, hw₀⟩ := hne
  have hpos : 0 < (J.neighborSet w₀).encard := by
    have h2r : (0 : ℕ∞) < ((2 * r : ℕ) : ℕ∞) := Nat.cast_pos.mpr (by omega)
    exact h2r.trans_le (hdeg w₀ hw₀)
  obtain ⟨w₁, hw₁_nb⟩ := Set.encard_pos.mp hpos
  have hw₁_mem : w₁ ∈ J.verts := J.edge_vert hw₁_nb.symm
  exact (J.adj_sub hw₁_nb).ne (hconst_zero ⟨w₀, hw₀⟩ ⟨w₁, hw₁_mem⟩)

/-- Finite-subgraph `minDegree` specialization: if a nonempty connected subgraph `J` of a
$C_{2r+1}$-free graph `H` ($r \ge 1$) has finite vertex set $V(J) \subseteq N_s(v)$ ($s \le r$),
then `J.coe.minDegree < 2 * r`. -/
theorem minDegree_lt_two_mul_of_subset_distSphere
    {H : SimpleGraph W} {r s : ℕ} (hr : 1 ≤ r)
    (hfree : (SimpleGraph.cycleGraph (2 * r + 1)).Free H)
    (v : W) (hs : s ≤ r) {J : H.Subgraph} [Fintype J.verts] [DecidableRel J.coe.Adj]
    (hne : J.verts.Nonempty) (hconn : J.Preconnected)
    (hsub : J.verts ⊆ distSphere H v s) :
    J.coe.minDegree < 2 * r := by
  obtain ⟨w, hw, hlt⟩ :=
    exists_encard_neighborSet_lt_of_subset_distSphere hr hfree v hs hne hconn hsub
  have himg : Subtype.val '' J.coe.neighborSet ⟨w, hw⟩ = J.neighborSet w := by
    ext u
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.Subgraph.coe_adj,
      Subtype.exists, exists_and_right, exists_eq_right, SimpleGraph.Subgraph.mem_neighborSet]
    exact ⟨fun ⟨_, hadj⟩ ↦ hadj, fun hadj ↦ ⟨J.edge_vert hadj.symm, hadj⟩⟩
  have henc : ((J.coe.degree ⟨w, hw⟩ : ℕ) : ℕ∞) < ((2 * r : ℕ) : ℕ∞) := by
    rw [← SimpleGraph.encard_neighborSet, ← Subtype.val_injective.encard_image, himg]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hlt
  exact (J.coe.minDegree_le_degree ⟨w, hw⟩).trans_lt (Nat.cast_lt.mp henc)

/-- Every induced distance sphere $H[N_s(v)]$ ($s \le r$) in a $C_{2r+1}$-free graph ($r \ge 1$) is
$(2r - 1)$-degenerate. -/
theorem isKDegenerate_induce_distSphere
    {H : SimpleGraph W} {r s : ℕ} (hr : 1 ≤ r)
    (hfree : (SimpleGraph.cycleGraph (2 * r + 1)).Free H)
    (v : W) (hs : s ≤ r) :
    IsKDegenerate (H.induce (distSphere H v s)) (2 * r - 1) := by
  intro J₀ hne₀
  obtain ⟨x₀, hx₀⟩ := hne₀
  let root : J₀.verts := ⟨x₀, hx₀⟩
  let J : H.Subgraph :=
    { verts := {w : W | ∃ (hwS : w ∈ distSphere H v s)
        (hwJ : (⟨w, hwS⟩ : distSphere H v s) ∈ J₀.verts),
        J₀.coe.Reachable root ⟨⟨w, hwS⟩, hwJ⟩}
      Adj := fun a b ↦ ∃ (haS : a ∈ distSphere H v s) (hbS : b ∈ distSphere H v s)
        (haJ : (⟨a, haS⟩ : distSphere H v s) ∈ J₀.verts)
        (hbJ : (⟨b, hbS⟩ : distSphere H v s) ∈ J₀.verts),
        J₀.coe.Reachable root ⟨⟨a, haS⟩, haJ⟩ ∧
          J₀.Adj (⟨a, haS⟩ : distSphere H v s) (⟨b, hbS⟩ : distSphere H v s)
      adj_sub := fun ⟨_, _, _, _, _, hadj⟩ ↦ J₀.adj_sub hadj
      edge_vert := fun ⟨haS, _, haJ, _, hreach, _⟩ ↦ ⟨haS, haJ, hreach⟩
      symm := ⟨fun _ _ ⟨haS, hbS, haJ, hbJ, hreach, hadj⟩ ↦
        ⟨hbS, haS, hbJ, haJ,
          hreach.trans (SimpleGraph.Adj.reachable hadj), hadj.symm⟩⟩ }
  have hJ_ne : J.verts.Nonempty := ⟨x₀.1, x₀.2, hx₀, .refl root⟩
  have hJ_sub : J.verts ⊆ distSphere H v s := fun _ ⟨hwS, _, _⟩ ↦ hwS
  have hwalk_lift : ∀ {u' v' : J₀.verts} (p : J₀.coe.Walk u' v')
      (hu : J₀.coe.Reachable root u'),
      J.coe.Reachable ⟨u'.1.1, u'.1.2, u'.2, hu⟩
        ⟨v'.1.1, v'.1.2, v'.2, hu.trans ⟨p⟩⟩ := by
    intro u' v' p
    induction p with
    | nil => intro _; rfl
    | @cons a b c hadj q ih =>
      intro ha
      have hb : J₀.coe.Reachable root b := ha.trans hadj.reachable
      have hadjJ : J.coe.Adj ⟨a.1.1, a.1.2, a.2, ha⟩ ⟨b.1.1, b.1.2, b.2, hb⟩ :=
        ⟨a.1.2, b.1.2, a.2, b.2, ha, hadj⟩
      exact hadjJ.reachable.trans (ih hb)
  have hJ_conn : J.Preconnected := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨haS, haJ, haR⟩ := a.2
    obtain ⟨hbS, hbJ, hbR⟩ := b.2
    obtain ⟨pa⟩ := haR
    obtain ⟨pb⟩ := hbR
    have h1 := hwalk_lift pa (.refl root)
    have h2 := hwalk_lift pb (.refl root)
    exact h1.symm.trans h2
  obtain ⟨w, hwJ_mem, hlt⟩ :=
    exists_encard_neighborSet_lt_of_subset_distSphere hr hfree v hs hJ_ne hJ_conn hJ_sub
  obtain ⟨hwS, hwJ₀, hwR⟩ := hwJ_mem
  refine ⟨⟨w, hwS⟩, hwJ₀, ?_⟩
  have hsub_img : Subtype.val '' J₀.neighborSet ⟨w, hwS⟩ ⊆ J.neighborSet w := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨hwS, u.2, hwJ₀, J₀.edge_vert hu.symm, hwR, hu⟩
  have henc_lt : (J₀.neighborSet ⟨w, hwS⟩).encard < ((2 * r : ℕ) : ℕ∞) := by
    rw [← Subtype.val_injective.encard_image]
    exact (Set.encard_le_encard hsub_img).trans_lt
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hlt)
  have hne_top : (J₀.neighborSet ⟨w, hwS⟩).encard ≠ ⊤ :=
    (henc_lt.trans (ENat.natCast_lt_top _)).ne
  rw [← ENat.natCast_toNat hne_top] at henc_lt ⊢
  have hnat_lt : (J₀.neighborSet ⟨w, hwS⟩).encard.toNat < 2 * r := Nat.cast_lt.mp henc_lt
  exact Nat.cast_le.mpr (by omega)

/-- Every induced distance sphere $H[N_s(v)]$ ($s \le r$) in a $C_{2r+1}$-free graph ($r \ge 1$) is
$(2r)$-colorable. -/
theorem colorable_induce_distSphere
    {H : SimpleGraph W} {r s : ℕ} (hr : 1 ≤ r)
    (hfree : (SimpleGraph.cycleGraph (2 * r + 1)).Free H)
    (v : W) (hs : s ≤ r) :
    (H.induce (distSphere H v s)).Colorable (2 * r) := by
  have hc := (isKDegenerate_induce_distSphere hr hfree v hs).colorable
  have heq : 2 * r - 1 + 1 = 2 * r := by omega
  rwa [heq] at hc

end SphereDegeneracy

/-! ### Bounded-Radius Chromatic Number Bound (`keylem3`) -/

section BoundedRadiusColoring

variable {W : Type*}

/-- **Bounded-radius odd-cycle-free coloring**: if $r \ge 1$, $H$ is $C_{2r+1}$-free, and every
vertex of $H$ has extended distance at most $r$ from a center $v$, then $H$ is $(4r)$-colorable. -/
theorem colorable_four_mul_of_cycleFree_of_edist_le
    {H : SimpleGraph W} {r : ℕ} (hr : 1 ≤ r)
    (hfree : (SimpleGraph.cycleGraph (2 * r + 1)).Free H)
    (v : W) (hdist : ∀ w : W, H.edist v w ≤ (r : ℕ∞)) :
    H.Colorable (4 * r) := by
  classical
  let C : ∀ (s : ℕ), s ≤ r → (H.induce (distSphere H v s)).Coloring (Fin (2 * r)) :=
    fun s hs ↦ (colorable_induce_distSphere hr hfree v hs).some
  let colorAt : ∀ (s : ℕ), s ≤ r → distSphere H v s → Fin (4 * r) :=
    fun s hs x ↦
      if s % 2 = 0 then ⟨(C s hs x).1, by omega⟩
      else ⟨(C s hs x).1 + 2 * r, by omega⟩
  let rad : W → ℕ := fun w ↦ (H.edist v w).toNat
  have hrad_le : ∀ w : W, rad w ≤ r :=
    fun w ↦ ENat.toNat_le_of_le_natCast (hdist w)
  have hrad_mem : ∀ w : W, w ∈ distSphere H v (rad w) := by
    intro w
    rw [mem_distSphere_iff]
    have hne : H.edist v w ≠ ⊤ := ((hdist w).trans_lt (ENat.natCast_lt_top r)).ne
    exact (ENat.natCast_toNat hne).symm
  let f : W → Fin (4 * r) := fun w ↦ colorAt (rad w) (hrad_le w) ⟨w, hrad_mem w⟩
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro w₁ w₂ hadj heq
  have hval_eq : (f w₁).1 = (f w₂).1 := congrArg Fin.val heq
  have hpar : rad w₁ % 2 = rad w₂ % 2 := by
    dsimp only [f, colorAt] at hval_eq
    have hc₁ : (C (rad w₁) (hrad_le w₁) ⟨w₁, hrad_mem w₁⟩).1 < 2 * r :=
      (C (rad w₁) (hrad_le w₁) ⟨w₁, hrad_mem w₁⟩).is_lt
    have hc₂ : (C (rad w₂) (hrad_le w₂) ⟨w₂, hrad_mem w₂⟩).1 < 2 * r :=
      (C (rad w₂) (hrad_le w₂) ⟨w₂, hrad_mem w₂⟩).is_lt
    split_ifs at hval_eq <;> simp only at hval_eq <;> omega
  by_cases hne : rad w₁ ≠ rad w₂
  · exact not_adj_of_mem_distSphere_of_mod_two_eq (hrad_mem w₁) (hrad_mem w₂) hpar hne hadj
  · push Not at hne
    have hcol : ∀ (s₁ s₂ : ℕ) (hs₁ : s₁ ≤ r) (hs₂ : s₂ ≤ r)
        (hw₁ : w₁ ∈ distSphere H v s₁) (hw₂ : w₂ ∈ distSphere H v s₂),
        s₁ = s₂ → colorAt s₁ hs₁ ⟨w₁, hw₁⟩ = colorAt s₂ hs₂ ⟨w₂, hw₂⟩ → False := by
      rintro s _ hs₁ hs₂ hw₁ hw₂ rfl hce
      have hsub : Subsingleton (s ≤ r) := inferInstance
      cases hsub.elim hs₁ hs₂
      have hce_val : (colorAt s hs₁ ⟨w₁, hw₁⟩).1 = (colorAt s hs₁ ⟨w₂, hw₂⟩).1 :=
        congrArg Fin.val hce
      dsimp only [colorAt] at hce_val
      have hc_eq : C s hs₁ ⟨w₁, hw₁⟩ = C s hs₁ ⟨w₂, hw₂⟩ := by
        apply Fin.ext
        split_ifs at hce_val <;> simp only at hce_val <;> omega
      exact (C s hs₁).valid (v := ⟨w₁, hw₁⟩) (w := ⟨w₂, hw₂⟩) hadj hc_eq
    exact hcol (rad w₁) (rad w₂) (hrad_le w₁) (hrad_le w₂) (hrad_mem w₁) (hrad_mem w₂) hne heq

/-- Chromatic number formulation of bounded-radius odd-cycle-free coloring: if $r \ge 1$, $H$ is
$C_{2r+1}$-free, and every vertex of $H$ lies within extended distance $r$ of $v$, then
$\chi(H) \le 4r$. -/
theorem chromaticNumber_le_four_mul_of_cycleFree_of_edist_le
    {H : SimpleGraph W} {r : ℕ} (hr : 1 ≤ r)
    (hfree : (SimpleGraph.cycleGraph (2 * r + 1)).Free H)
    (v : W) (hdist : ∀ w : W, H.edist v w ≤ (r : ℕ∞)) :
    H.chromaticNumber ≤ 4 * r := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    (colorable_four_mul_of_cycleFree_of_edist_le hr hfree v hdist).chromaticNumber_le

/-- Induced ball $(4r)$-colorability: for $r \ge 1$, any $C_{2r+1}$-free graph $H$, and any vertex
$v \in W$, the induced subgraph $H[N_{\le r}(v)]$ on the closed radius-$r$ ball around $v$ is
$(4r)$-colorable. -/
theorem colorable_induce_distBall
    {H : SimpleGraph W} {r : ℕ} (hr : 1 ≤ r)
    (hfree : (SimpleGraph.cycleGraph (2 * r + 1)).Free H)
    (v : W) :
    (H.induce (distBall H v r)).Colorable (4 * r) := by
  have hfree_ball : (SimpleGraph.cycleGraph (2 * r + 1)).Free (H.induce (distBall H v r)) :=
    fun hcont ↦ hfree (hcont.trans ⟨SimpleGraph.Copy.induce H (distBall H v r)⟩)
  exact colorable_four_mul_of_cycleFree_of_edist_le hr hfree_ball
    ⟨v, self_mem_distBall H v r⟩ (edist_induce_distBall_le H v r)

/-- Chromatic number bound for induced distance balls: for $r \ge 1$, any $C_{2r+1}$-free graph
$H$, and any vertex $v \in W$, $\chi(H[N_{\le r}(v)]) \le 4r$. -/
theorem chromaticNumber_induce_distBall_le
    {H : SimpleGraph W} {r : ℕ} (hr : 1 ≤ r)
    (hfree : (SimpleGraph.cycleGraph (2 * r + 1)).Free H)
    (v : W) :
    (H.induce (distBall H v r)).chromaticNumber ≤ 4 * r := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    (colorable_induce_distBall hr hfree v).chromaticNumber_le

end BoundedRadiusColoring

end Papers.arxiv_2206_07525
