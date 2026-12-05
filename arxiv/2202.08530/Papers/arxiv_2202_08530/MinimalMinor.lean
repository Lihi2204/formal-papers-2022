module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Michael Krivelevich, Benny
   Sudakov, "Complete minors and average degree: A short proof", arXiv:2202.08530,
   https://arxiv.org/abs/2202.08530, DOI: https://doi.org/10.1002/jgt.22937. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Basic.Real.Basic
import PaperLib.Combinatorics.Domination.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-!
# Extremal Minimal Minors, Connectivity, and Diameter Bounds

This module formalizes the deterministic structural core of Alon, Krivelevich, and Sudakov's
proof of the Kostochka--Thomason extremal theorem for complete minors (`arXiv:2202.08530`):

1. **Minimal dense minor and bounded-degree neighborhood subgraph**: Any finite simple graph with
   average degree at least $d \ge 1$ contains a minor $H$ on $1 \le m \le 2d$ vertices with
   minimum degree $\delta(H) \ge d$, obtained by minimizing $|V'| + |E'|$ among nonempty minors
   satisfying $|E'| \ge d |V'|$ and passing to the neighborhood of a vertex of degree at most
   $2d$.
2. **High vertex-connectivity induced subgraph**: Every finite simple graph $H$ on
   $1 \le |V| \le 2d$ vertices with $\delta(H) \ge d$ contains an induced subgraph $H_1$ (hence
   a minor) on $1 \le m_1 \le 2d$ vertices that is $\lceil d/3 \rceil$-vertex-connected and
   satisfies $3 \delta(H_1) \ge 2d$.
3. **Diameter bound from minimum degree**: Every connected finite simple graph on at most $2d$
   vertices with $3 \delta(G) > d$ has diameter at most $14$, since vertices at distance steps
   of $3$ along a shortest path have pairwise disjoint closed neighborhoods of size at least
   $\delta(G) + 1$.
4. **Connecting small component families by shortest paths**: In a connected finite graph of
   diameter at most $14$, any nonempty vertex subset inducing at most $6$ connected components
   can be extended to a connected induced subgraph by adding at most $5 \times 13 = 65$ vertices
   along shortest paths to a fixed base component.

## Main declarations

* `Papers.arxiv_2202_08530.exists_minor_subgraph_minDegree`: existence of a minor $H$ on
  $1 \le m \le 2d$ vertices with $\delta(H) \ge d$ when $|E(G)| / |V(G)| \ge d$.
* `Papers.arxiv_2202_08530.exists_vertexConnected_inducedSubgraph`: existence of a minor $H_1$
  on $1 \le m_1 \le 2d$ vertices that is $((d + 2) / 3)$-vertex-connected with
  $2d \le 3 \delta(H_1)$.
* `Papers.arxiv_2202_08530.dist_le_fourteen_of_minDegree`: diameter bound `G.dist u v ≤ 14`
  when $|V(G)| \le 2d$ and $d < 3 \delta(G)$.
* `Papers.arxiv_2202_08530.exists_connected_superset_of_components_le_six`: extending a
  nonempty vertex set $B$ with at most $6$ induced connected components to a connected superset
  $B'$ with $|B'| \le |B| + 65$.

## Source correspondence

Formalizes the deterministic structural core of the proof of Theorem 1 in
`main.tex` (`arXiv:2202.08530`, lines 150--164):

* Paragraph 1 of the proof of Theorem 1 (lines 150--152):
  `Papers.arxiv_2202_08530.exists_minor_subgraph_minDegree`.
* Paragraph 2 of the proof of Theorem 1 (lines 153--156):
  `Papers.arxiv_2202_08530.exists_vertexConnected_inducedSubgraph`.
* Diameter bound in Paragraph 3 of the proof of Theorem 1 (lines 157--159):
  `Papers.arxiv_2202_08530.dist_le_fourteen_of_minDegree`.
* Component-connecting bound in Paragraph 3 of the proof of Theorem 1 (lines 160--164):
  `Papers.arxiv_2202_08530.exists_connected_superset_of_components_le_six`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_08530

open SimpleGraph

section Helpers

private lemma iso_ncard_edgeSet {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (e : G₁ ≃g G₂) : G₁.edgeSet.ncard = G₂.edgeSet.ncard := by
  have himg : Sym2.map e '' G₁.edgeSet = G₂.edgeSet := by
    ext f
    induction f with | h x y =>
    simp only [Set.mem_image, mem_edgeSet]
    refine ⟨?_, fun h ↦ ⟨s(e.symm x, e.symm y), e.symm.map_rel_iff.mpr h, by simp⟩⟩
    rintro ⟨f', hf', heq⟩
    induction f' with | h a b =>
    rw [Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact e.map_rel_iff.mpr hf'
    · exact (e.map_rel_iff.mpr hf').symm
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

private lemma le_minDegree_iff_forall_le_ncard {W : Type*} [Fintype W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ) :
    k ≤ G.minDegree ↔ ∀ v : W, k ≤ (G.neighborSet v).ncard := by
  simp_rw [G.ncard_neighborSet]
  exact ⟨fun h v ↦ h.trans (G.minDegree_le_degree v), G.le_minDegree_of_forall_le_degree k⟩

private lemma ncard_edgeSet_deleteEdges_singleton {W : Type*} [Finite W] (G : SimpleGraph W)
    {e : Sym2 W} (he : e ∈ G.edgeSet) :
    (G.deleteEdges {e}).edgeSet.ncard + 1 = G.edgeSet.ncard := by
  have hedge : (G.deleteEdges {e}).edgeSet = G.edgeSet \ {e} := by
    ext f
    induction f with | h x y =>
    simp
  rw [hedge]
  have h := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr he) (Set.toFinite _)
  rwa [Set.ncard_singleton] at h

private lemma ncard_edgeSet_induce_compl_isolated {W : Type*} (G : SimpleGraph W)
    {v : W} (hv : ∀ w, ¬ G.Adj v w) :
    (G.induce ({v}ᶜ : Set W)).edgeSet.ncard = G.edgeSet.ncard := by
  have himg : Sym2.map (Subtype.val : ({v}ᶜ : Set W) → W) ''
      (G.induce ({v}ᶜ : Set W)).edgeSet = G.edgeSet := by
    ext e
    induction e with | h x y =>
    simp only [Set.mem_image, mem_edgeSet]
    refine ⟨?_, fun hxy ↦ ?_⟩
    · rintro ⟨e', he', heq⟩
      induction e' with | h a b =>
      rw [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact he'
      · exact he'.symm
    · have hx : x ∈ ({v}ᶜ : Set W) := fun hxv ↦ hv y (hxv ▸ hxy)
      have hy : y ∈ ({v}ᶜ : Set W) := fun hyv ↦ hv x (hyv ▸ hxy.symm)
      exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

private lemma exists_degree_le_twice_mul {m : ℕ} (hm : 1 ≤ m) (G : SimpleGraph (Fin m))
    {d : ℕ} (hedge : G.edgeSet.ncard = d * m) :
    ∃ v : Fin m, (G.neighborSet v).ncard ≤ 2 * d := by
  classical
  have hsum : ∑ v : Fin m, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hcard : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [G.edgeFinset_card, Set.fintypeCard_eq_ncard]
  by_contra! hgt
  have hle : ∑ _v : Fin m, (2 * d + 1) ≤ ∑ v : Fin m, G.degree v :=
    Finset.sum_le_sum fun v _ ↦ by rw [← G.ncard_neighborSet]; exact hgt v
  rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, hsum, hcard, hedge] at hle
  nlinarith

private lemma ncard_neighborSet_comap_induce {W : Type*} {G : SimpleGraph W} {S : Set W}
    {m : ℕ} (e : Fin m ≃ S) (x : Fin m) :
    (((G.induce S).comap e).neighborSet x).ncard =
      (G.neighborSet (e x).1 ∩ S).ncard := by
  classical
  have hS : S.Finite := (Set.finite_range (fun y : Fin m ↦ (e y).1)).subset
    fun w hw ↦ ⟨e.symm ⟨w, hw⟩, by simp⟩
  have hfin1 : Finite (((G.induce S).comap e).neighborSet x) := Subtype.finite
  have hfin2 : Finite (↥(G.neighborSet (e x).1 ∩ S)) := (hS.inter_of_right _).to_subtype
  cases nonempty_fintype (((G.induce S).comap e).neighborSet x)
  cases nonempty_fintype (↥(G.neighborSet (e x).1 ∩ S))
  rw [← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard]
  refine Fintype.card_congr ⟨fun ⟨y, hy⟩ ↦ ⟨(e y).1, hy, (e y).2⟩,
    fun ⟨w, hwx, hwS⟩ ↦ ⟨e.symm ⟨w, hwS⟩, by
      change G.Adj (e x).1 (e (e.symm ⟨w, hwS⟩)).1
      simpa using hwx⟩,
    fun ⟨y, hy⟩ ↦ by ext; simp, fun ⟨w, hw⟩ ↦ by ext; simp⟩

end Helpers

/-! ### Minimal Dense Minor and Neighborhood Subgraph -/

/-- Any finite simple graph `G` of average degree at least `d ≥ 1` contains a minor `H` on
`1 ≤ m ≤ 2 * d` vertices with minimum degree at least `d`. -/
theorem exists_minor_subgraph_minDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) (havg : (d : ℝ) ≤ (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ)) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
      1 ≤ m ∧ m ≤ 2 * d ∧ H.IsMinor G ∧
        ∀ [DecidableRel H.Adj], d ≤ H.minDegree := by
  classical
  have hV_ne : Fintype.card V ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, div_zero] at havg
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hV_pos : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero hV_ne
  have hV_real : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hV_pos
  have hedge_V : d * Fintype.card V ≤ G.edgeSet.ncard := by
    exact_mod_cast (le_div_iff₀ hV_real).mp havg
  let P : ℕ → Prop := fun k ↦ ∃ (m' : ℕ) (G' : SimpleGraph (Fin m')),
    1 ≤ m' ∧ d * m' ≤ G'.edgeSet.ncard ∧ G'.IsMinor G ∧ k = m' + G'.edgeSet.ncard
  have hex : ∃ k, P k := by
    let e₀ : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let G₀ : SimpleGraph (Fin (Fintype.card V)) := G.comap e₀
    let φ₀ : G₀ ≃g G := { toEquiv := e₀, map_rel_iff' := Iff.rfl }
    refine ⟨Fintype.card V + G₀.edgeSet.ncard, Fintype.card V, G₀, hV_pos, ?_,
      φ₀.isMinor_congr_left.mpr (IsMinor.refl G), rfl⟩
    simpa [iso_ncard_edgeSet φ₀] using hedge_V
  obtain ⟨m', G', hm', hedge_le, hminor, hk_eq⟩ := Nat.find_spec hex
  have hmin : ∀ (m'' : ℕ) (G'' : SimpleGraph (Fin m'')),
      1 ≤ m'' → d * m'' ≤ G''.edgeSet.ncard → G''.IsMinor G →
      m' + G'.edgeSet.ncard ≤ m'' + G''.edgeSet.ncard := fun m'' G'' hm'' hedge'' hmin'' ↦ by
    rw [← hk_eq]
    exact Nat.find_min' hex ⟨m'', G'', hm'', hedge'', hmin'', rfl⟩
  have hedge_eq : G'.edgeSet.ncard = d * m' := by
    by_contra hne
    have hgt : d * m' + 1 ≤ G'.edgeSet.ncard := by omega
    have hne_edges : G'.edgeSet.Nonempty :=
      (Set.ncard_pos (Set.toFinite G'.edgeSet)).mp (by omega)
    obtain ⟨e, he⟩ := hne_edges
    have hdel_card := ncard_edgeSet_deleteEdges_singleton G' he
    have hle_min := hmin m' (G'.deleteEdges {e}) hm' (by omega)
      ((IsMinor.of_le (G'.deleteEdges_le {e})).trans hminor)
    omega
  have hcommon : ∀ ⦃u v : Fin m'⦄, G'.Adj u v →
      d ≤ (G'.neighborSet u ∩ G'.neighborSet v).ncard := by
    intro u v hadj
    by_contra! hlt
    have hm'_two : 1 < m' := by simpa using Fintype.one_lt_card_iff.mpr ⟨u, v, hadj.ne⟩
    have hfinQ : Finite (Quotient (edgeSetoid s(u, v))) :=
      Finite.of_surjective _ Quotient.mk_surjective
    cases nonempty_fintype (Quotient (edgeSetoid s(u, v)))
    let m'' := Fintype.card (Quotient (edgeSetoid s(u, v)))
    have hm''_add : m'' + 1 = m' := by
      simpa [m'', Fintype.card_fin] using hadj.card_quotient_edgeSetoid_add_one
    have hm''_pos : 1 ≤ m'' := by omega
    let eQ : Fin m'' ≃ Quotient (edgeSetoid s(u, v)) :=
      (Fintype.equivFin (Quotient (edgeSetoid s(u, v)))).symm
    let G'' : SimpleGraph (Fin m'') := (G'.contractEdge s(u, v)).comap eQ
    let φQ : G'' ≃g G'.contractEdge s(u, v) := { toEquiv := eQ, map_rel_iff' := Iff.rfl }
    have hG''_min : G''.IsMinor G :=
      (φQ.isMinor_congr_left.mpr hadj.isMinor_contractEdge).trans hminor
    have hG''_edges : G''.edgeSet.ncard = (G'.contractEdge s(u, v)).edgeSet.ncard :=
      iso_ncard_edgeSet φQ
    have hQ_edges := hadj.ncard_edgeSet_eq_ncard_contractEdge_add
    have hmul : d * m' = d * m'' + d := by rw [← hm''_add, Nat.mul_succ]
    have hedge_eq' : G'.edgeSet.ncard = d * m'' + d := hedge_eq.trans hmul
    have hle_min := hmin m'' G'' hm''_pos (by omega) hG''_min
    omega
  have hpos_deg : ∀ v : Fin m', 1 ≤ (G'.neighborSet v).ncard := by
    intro v
    by_contra! h0
    have hdeg0 : (G'.neighborSet v).ncard = 0 := by omega
    have hvisol : ∀ w, ¬ G'.Adj v w := fun w hadj ↦ by
      have hpos : 0 < (G'.neighborSet v).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hadj⟩
      omega
    have he_pos : 0 < G'.edgeSet.ncard := by
      rw [hedge_eq]
      exact Nat.mul_pos hd hm'
    obtain ⟨e, he⟩ := (Set.ncard_pos (Set.toFinite G'.edgeSet)).mp he_pos
    have hm'_two : 1 < m' := by
      induction e with | h x y =>
      simpa using Fintype.one_lt_card_iff.mpr ⟨x, y, (G'.mem_edgeSet.mp he).ne⟩
    have hS_fin : ({v}ᶜ : Set (Fin m')).Finite := Set.toFinite _
    cases nonempty_fintype ({v}ᶜ : Set (Fin m'))
    let m'' := Fintype.card ({v}ᶜ : Set (Fin m'))
    have hm''_add : m'' + 1 = m' := by
      have h := Set.ncard_add_ncard_compl ({v} : Set (Fin m'))
      rw [Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin,
        ← Set.fintypeCard_eq_ncard] at h
      omega
    have hm''_pos : 1 ≤ m'' := by omega
    let eS : Fin m'' ≃ ({v}ᶜ : Set (Fin m')) :=
      (Fintype.equivFin ({v}ᶜ : Set (Fin m'))).symm
    let G'' : SimpleGraph (Fin m'') := (G'.induce ({v}ᶜ : Set (Fin m'))).comap eS
    let φS : G'' ≃g G'.induce ({v}ᶜ : Set (Fin m')) :=
      { toEquiv := eS, map_rel_iff' := Iff.rfl }
    have hG''_min : G''.IsMinor G :=
      (φS.isMinor_congr_left.mpr (isMinor_induce G' {v}ᶜ)).trans hminor
    have hG''_edges : G''.edgeSet.ncard = G'.edgeSet.ncard :=
      (iso_ncard_edgeSet φS).trans (ncard_edgeSet_induce_compl_isolated G' hvisol)
    have hmul : d * m'' ≤ d * m' := Nat.mul_le_mul_left d (by omega)
    have hle_min := hmin m'' G'' hm''_pos (by omega) hG''_min
    omega
  obtain ⟨v, hv⟩ := exists_degree_le_twice_mul hm' G' hedge_eq
  have hN_fin : (G'.neighborSet v).Finite := Set.toFinite _
  cases nonempty_fintype (G'.neighborSet v)
  let m := Fintype.card (G'.neighborSet v)
  have hm_eq : m = (G'.neighborSet v).ncard := Set.fintypeCard_eq_ncard _
  have hm_pos : 1 ≤ m := hm_eq ▸ hpos_deg v
  have hm_le : m ≤ 2 * d := hm_eq ▸ hv
  let eN : Fin m ≃ G'.neighborSet v := (Fintype.equivFin (G'.neighborSet v)).symm
  let H : SimpleGraph (Fin m) := (G'.induce (G'.neighborSet v)).comap eN
  let φH : H ≃g G'.induce (G'.neighborSet v) := { toEquiv := eN, map_rel_iff' := Iff.rfl }
  refine ⟨m, H, hm_pos, hm_le,
    (φH.isMinor_congr_left.mpr (isMinor_induce G' (G'.neighborSet v))).trans hminor, ?_⟩
  intro _
  have hne_m : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
  rw [le_minDegree_iff_forall_le_ncard]
  intro x
  rw [ncard_neighborSet_comap_induce eN x, Set.inter_comm]
  exact hcommon (eN x).2

/-! ### High Vertex-Connectivity Induced Subgraph -/

private lemma exists_vertexConnected_inducedSubgraph_aux {V : Type*} [Fintype V]
    (H : SimpleGraph V) {d : ℕ} (hcard : Fintype.card V ≤ 2 * d)
    (hdeg : ∀ [DecidableRel H.Adj], d ≤ H.minDegree)
    (hk_card : (d + 2) / 3 + 1 ≤ Fintype.card V)
    (hconn : ¬ H.IsVertexConnected (((d + 2) / 3 : ℕ) : ℕ∞)) :
    ∃ (m₁ : ℕ) (H₁ : SimpleGraph (Fin m₁)),
      1 ≤ m₁ ∧ m₁ ≤ 2 * d ∧ H₁.IsMinor H ∧
        H₁.IsVertexConnected ((d + 2) / 3 : ℕ) ∧
        ∀ [DecidableRel H₁.Adj], 2 * d ≤ 3 * H₁.minDegree := by
  classical
  let k : ℕ := (d + 2) / 3
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hk_hi : 3 * k ≤ d + 2 := by omega
  have hENat_card : (k : ℕ∞) + 1 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hk_card
  rw [isVertexConnected_iff] at hconn
  push Not at hconn
  obtain ⟨S, hS_lt, hnot_pre⟩ := hconn hENat_card
  have hS_fin : S.Finite := Set.encard_lt_top_iff.mp (hS_lt.trans (ENat.natCast_lt_top k))
  have hS_ncard : S.ncard < k := by
    rw [← Nat.cast_lt (α := ℕ∞), hS_fin.cast_ncard_eq]
    exact hS_lt
  have hS3 : 3 * S.ncard + 1 ≤ d := by omega
  rw [Preconnected] at hnot_pre
  push Not at hnot_pre
  obtain ⟨x, y, hnreach⟩ := hnot_pre
  let A₀ : Set V := {z | ∃ hz : z ∈ Sᶜ, (H.induce Sᶜ).Reachable x ⟨z, hz⟩}
  let B₀ : Set V := Sᶜ \ A₀
  have hA₀_sub : A₀ ⊆ Sᶜ := fun _ ⟨hz, _⟩ ↦ hz
  have hB₀_sub : B₀ ⊆ Sᶜ := Set.sdiff_subset
  have hA₀_ne : A₀.Nonempty := ⟨x.1, x.2, .refl x⟩
  have hB₀_ne : B₀.Nonempty := ⟨y.1, y.2, fun ⟨_, hxy⟩ ↦ hnreach hxy⟩
  have hAB_disj : Disjoint A₀ B₀ := disjoint_sdiff_self_right
  have hAB_union : A₀ ∪ B₀ = Sᶜ := Set.union_sdiff_cancel hA₀_sub
  have hAB_no_adj : ∀ a ∈ A₀, ∀ b ∈ B₀, ¬ H.Adj a b := by
    intro a ⟨ha, hxa⟩ b ⟨hb, hbA⟩ hab
    exact hbA ⟨hb, hxa.trans (Adj.reachable (show (H.induce Sᶜ).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab))⟩
  have hAB_card : A₀.ncard + B₀.ncard ≤ 2 * d := by
    have hU : (A₀ ∪ B₀).ncard = A₀.ncard + B₀.ncard :=
      Set.ncard_union_eq hAB_disj (Set.toFinite A₀) (Set.toFinite B₀)
    rw [hAB_union] at hU
    have hcompl : S.ncard + (Sᶜ : Set V).ncard = Fintype.card V := by
      simpa [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl S
    omega
  let A : Set V := if A₀.ncard ≤ B₀.ncard then A₀ else B₀
  have hA_ne : A.Nonempty := by dsimp [A]; split_ifs <;> assumption
  have hA_sub : A ⊆ Sᶜ := by dsimp [A]; split_ifs <;> assumption
  have hA_le_d : A.ncard ≤ d := by dsimp [A]; split_ifs <;> omega
  have hA_no_adj : ∀ a ∈ A, ∀ b ∈ Sᶜ \ A, ¬ H.Adj a b := by
    dsimp [A]
    split_ifs with hle
    · exact hAB_no_adj
    · have hdiff : Sᶜ \ B₀ = A₀ := by
        rw [← hAB_union, Set.union_sdiff_right, hAB_disj.sdiff_eq_left]
      rw [hdiff]
      exact fun b hb a ha hba ↦ hAB_no_adj a ha b hb hba.symm
  have hN_sub : ∀ a ∈ A, H.neighborSet a ⊆ (H.neighborSet a ∩ A) ∪ S := by
    intro a ha w haw
    by_cases hwS : w ∈ S
    · exact Or.inr hwS
    · refine Or.inl ⟨haw, ?_⟩
      by_contra hwA
      exact hA_no_adj a ha w ⟨hwS, hwA⟩ haw
  have hN_le : ∀ a ∈ A, d ≤ (H.neighborSet a ∩ A).ncard + S.ncard := by
    intro a ha
    have ha_deg : d ≤ (H.neighborSet a).ncard :=
      (le_minDegree_iff_forall_le_ncard H d).mp hdeg a
    have h1 : (H.neighborSet a).ncard ≤ ((H.neighborSet a ∩ A) ∪ S).ncard :=
      Set.ncard_le_ncard (hN_sub a ha) (Set.toFinite _)
    have h2 : ((H.neighborSet a ∩ A) ∪ S).ncard ≤ (H.neighborSet a ∩ A).ncard + S.ncard :=
      Set.ncard_union_le _ _
    omega
  have hA_fin : A.Finite := Set.toFinite A
  have : Finite A := hA_fin.to_subtype
  cases nonempty_fintype A
  let m₁ : ℕ := Fintype.card A
  let e₁ : Fin m₁ ≃ A := (Fintype.equivFin A).symm
  let H₁ : SimpleGraph (Fin m₁) := (H.induce A).comap e₁
  let φ : H₁ ≃g H.induce A := { toEquiv := e₁, map_rel_iff' := Iff.rfl }
  have hm₁_eq : m₁ = A.ncard := Set.fintypeCard_eq_ncard A
  have hm₁_pos : 1 ≤ m₁ := by
    have hneA : Nonempty A := hA_ne.to_subtype
    exact Fintype.card_pos
  have hInd_conn : (H.induce A).IsVertexConnected (k : ℕ∞) := by
    rw [isVertexConnected_iff]
    refine ⟨?_, fun T hT ↦ ?_⟩
    · obtain ⟨a₀, ha₀⟩ := hA_ne
      have hsub : insert a₀ (H.neighborSet a₀ ∩ A) ⊆ A :=
        Set.insert_subset_iff.mpr ⟨ha₀, Set.inter_subset_right⟩
      have hnot : a₀ ∉ H.neighborSet a₀ ∩ A := fun ⟨h, _⟩ ↦ H.loopless.irrefl a₀ h
      have hins : (H.neighborSet a₀ ∩ A).ncard + 1 ≤ A.ncard := by
        rw [← Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
        exact Set.ncard_le_ncard hsub hA_fin
      have hNa₀ := hN_le a₀ ha₀
      have hkA : k + 1 ≤ A.ncard := by omega
      rw [ENat.card_eq_coe_fintype_card]
      exact_mod_cast hm₁_eq ▸ hkA
    · have hT_fin : T.Finite := Set.encard_lt_top_iff.mp (hT.trans (ENat.natCast_lt_top k))
      have hT_ncard : T.ncard < k := by
        rw [← Nat.cast_lt (α := ℕ∞), hT_fin.cast_ncard_eq]
        exact hT
      let T' : Set V := Subtype.val '' T
      have hT'_ncard : T'.ncard = T.ncard := Set.ncard_image_of_injective T Subtype.val_injective
      intro u v
      let a := u.1.1
      have ha := u.1.2
      let b := v.1.1
      have hb := v.1.2
      let Na := H.neighborSet a ∩ A
      let Nb := H.neighborSet b ∩ A
      have hNa : d ≤ Na.ncard + S.ncard := hN_le a ha
      have hNb : d ≤ Nb.ncard + S.ncard := hN_le b hb
      have hUn : (Na ∪ Nb).ncard ≤ d :=
        (Set.ncard_le_ncard (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
          hA_fin).trans hA_le_d
      have hIE : (Na ∪ Nb).ncard + (Na ∩ Nb).ncard = Na.ncard + Nb.ncard :=
        Set.ncard_union_add_ncard_inter Na Nb (Set.toFinite Na) (Set.toFinite Nb)
      have hlt : T'.ncard < (Na ∩ Nb).ncard := by omega
      have hnotsub : ¬ (Na ∩ Nb ⊆ T') := fun hsub ↦
        hlt.not_ge (Set.ncard_le_ncard hsub (Set.toFinite T'))
      obtain ⟨w, ⟨⟨haw, hwA⟩, ⟨hbw, _⟩⟩, hwT'⟩ := Set.not_subset.mp hnotsub
      have hwT : (⟨w, hwA⟩ : A) ∉ T := fun hmem ↦ hwT' ⟨⟨w, hwA⟩, hmem, rfl⟩
      let w' : ↥(Tᶜ : Set A) := ⟨⟨w, hwA⟩, hwT⟩
      have hadj1 : ((H.induce A).induce Tᶜ).Adj u w' := haw
      have hadj2 : ((H.induce A).induce Tᶜ).Adj w' v := hbw.symm
      exact hadj1.reachable.trans hadj2.reachable
  refine ⟨m₁, H₁, hm₁_pos, by omega,
    (φ.isMinor_congr_left.mpr (isMinor_induce H A)).trans (IsMinor.refl H),
    φ.isVertexConnected_iff.mp hInd_conn, ?_⟩
  intro _
  have hne_m₁ : Nonempty (Fin m₁) := Fin.pos_iff_nonempty.mp hm₁_pos
  have hmin_le : ∀ x : Fin m₁, 2 * d ≤ 3 * (H₁.neighborSet x).ncard := by
    intro x
    rw [ncard_neighborSet_comap_induce e₁ x]
    have hNx := hN_le (e₁ x).1 (e₁ x).2
    omega
  have hdeg_le : ∀ x : Fin m₁, (2 * d + 2) / 3 ≤ H₁.degree x := fun x ↦ by
    rw [← H₁.ncard_neighborSet]
    have := hmin_le x
    omega
  have hmin' := H₁.le_minDegree_of_forall_le_degree ((2 * d + 2) / 3) hdeg_le
  omega

/-- Every finite simple graph `H` on `1 ≤ |V| ≤ 2 * d` vertices with minimum degree at least `d ≥ 1`
contains a minor `H₁` on `1 ≤ m₁ ≤ 2 * d` vertices that is `((d + 2) / 3)`-vertex-connected and
satisfies `2 * d ≤ 3 * H₁.minDegree`. -/
theorem exists_vertexConnected_inducedSubgraph {V : Type*} [Fintype V] (H : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) (hne : 1 ≤ Fintype.card V) (hcard : Fintype.card V ≤ 2 * d)
    (hdeg : ∀ [DecidableRel H.Adj], d ≤ H.minDegree) :
    ∃ (m₁ : ℕ) (H₁ : SimpleGraph (Fin m₁)),
      1 ≤ m₁ ∧ m₁ ≤ 2 * d ∧ H₁.IsMinor H ∧
        H₁.IsVertexConnected ((d + 2) / 3 : ℕ) ∧
        ∀ [DecidableRel H₁.Adj], 2 * d ≤ 3 * H₁.minDegree := by
  classical
  let k : ℕ := (d + 2) / 3
  have hk_pos : 1 ≤ k := Nat.div_pos (Nat.add_le_add_right hd 2) (by decide)
  have hk_le_d : k ≤ d := by omega
  have hneV : Nonempty V := Fintype.card_pos_iff.mp hne
  have hmin_lt : H.minDegree < Fintype.card V := H.minDegree_lt_card
  have hmin_ge : d ≤ H.minDegree := hdeg
  have hk_card : k + 1 ≤ Fintype.card V := by omega
  by_cases hconn : H.IsVertexConnected (k : ℕ∞)
  · let m₁ := Fintype.card V
    let e₁ : Fin m₁ ≃ V := (Fintype.equivFin V).symm
    let H₁ : SimpleGraph (Fin m₁) := H.comap e₁
    let φ : H₁ ≃g H := { toEquiv := e₁, map_rel_iff' := Iff.rfl }
    refine ⟨m₁, H₁, hne, hcard, φ.isMinor_congr_left.mpr (IsMinor.refl H),
      φ.isVertexConnected_iff.mp hconn, ?_⟩
    intro _
    have hne_m₁ : Nonempty (Fin m₁) := Fin.pos_iff_nonempty.mp hne
    have hmin_d : d ≤ H₁.minDegree := by
      rw [le_minDegree_iff_forall_le_ncard]
      intro x
      have himg : (e₁ : Fin m₁ → V) '' H₁.neighborSet x = H.neighborSet (e₁ x) := by
        ext w
        simp only [Set.mem_image, mem_neighborSet]
        exact ⟨fun ⟨y, hy, hyw⟩ ↦ hyw ▸ hy, fun hw ↦ ⟨e₁.symm w, by
          change H.Adj (e₁ x) (e₁ (e₁.symm w))
          simpa using hw, by simp⟩⟩
      have hcard_eq : (H₁.neighborSet x).ncard = (H.neighborSet (e₁ x)).ncard := by
        rw [← himg, Set.ncard_image_of_injective _ e₁.injective]
      exact hcard_eq ▸ (le_minDegree_iff_forall_le_ncard H d).mp hdeg (e₁ x)
    omega
  · exact exists_vertexConnected_inducedSubgraph_aux H hcard hdeg hk_card hconn

/-! ### Diameter Bound from Minimum Degree -/

private lemma dist_getVert_eq_sub {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  let q := (p.take j).drop i
  have hsub : q.IsSubwalk p :=
    (Walk.isSubwalk_drop (p.take j) i).trans (Walk.isSubwalk_take p j)
  have hlen : q.length = j - i := by
    rw [Walk.drop_length, Walk.take_length, Nat.min_eq_left hj]
  have hdist := length_eq_dist_of_subwalk hp hsub
  rw [hlen, Walk.take_getVert, Nat.min_eq_right hij] at hdist
  exact hdist.symm

/-- Every connected finite simple graph `G` on at most `2 * d` vertices with `d < 3 * G.minDegree`
has diameter at most `14`. -/
theorem dist_le_fourteen_of_minDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) {d : ℕ}
    (hcard : Fintype.card V ≤ 2 * d) (hdeg : d < 3 * G.minDegree) (u v : V) :
    G.dist u v ≤ 14 := by
  classical
  by_contra! hdist
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  let f : Fin 6 → V := fun m ↦ p.getVert (3 * m.1)
  let C : Fin 6 → Finset V := fun m ↦ G.closedNeighborFinset (f m)
  have hdisj : Pairwise fun m₁ m₂ : Fin 6 ↦ Disjoint (C m₁) (C m₂) := by
    suffices hlt : ∀ m₁ m₂ : Fin 6, m₁ < m₂ → Disjoint (C m₁) (C m₂) from
      fun m₁ m₂ hne ↦ hne.lt_or_gt.elim (hlt m₁ m₂) fun h ↦ (hlt m₂ m₁ h).symm
    intro m₁ m₂ hm
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have hd1 : G.dist (f m₁) w ≤ 1 := by
      rcases (G.mem_closedNeighborFinset (f m₁) w).mp hw₁ with rfl | hadj
      · simp
      · exact (G.dist_eq_one_iff_adj.mpr hadj).le
    have hd2 : G.dist w (f m₂) ≤ 1 := by
      rcases (G.mem_closedNeighborFinset (f m₂) w).mp hw₂ with rfl | hadj
      · simp
      · exact (G.dist_eq_one_iff_adj.mpr hadj.symm).le
    have hd12 : G.dist (f m₁) (f m₂) = 3 * m₂.1 - 3 * m₁.1 :=
      dist_getVert_eq_sub p hp (by omega) (by omega)
    have htri : G.dist (f m₁) (f m₂) ≤ G.dist (f m₁) w + G.dist w (f m₂) :=
      hconn.dist_triangle
    omega
  have hcard_C : ∀ m : Fin 6, G.minDegree + 1 ≤ (C m).card := by
    intro m
    have hcoe : (C m).card = (G.closedNeighborSet (f m)).ncard := by
      rw [← G.coe_closedNeighborFinset (f m), Set.ncard_coe_finset]
    have hnot : f m ∉ G.neighborSet (f m) := G.loopless.irrefl (f m)
    rw [hcoe, closedNeighborSet_def, Set.ncard_insert_of_notMem hnot (Set.toFinite _),
      G.ncard_neighborSet]
    exact Nat.add_le_add_right (G.minDegree_le_degree (f m)) 1
  have hsum_le : ∑ _m : Fin 6, (G.minDegree + 1) ≤ (Finset.univ.biUnion C).card := by
    rw [Finset.card_biUnion (fun m₁ _ m₂ _ hne ↦ hdisj hne)]
    exact Finset.sum_le_sum fun m _ ↦ hcard_C m
  have huniv_le : (Finset.univ.biUnion C).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum_le
  omega

/-! ### Connecting Small Component Families by Shortest Paths -/

/-- In a connected finite graph `G` of diameter at most `14`, any nonempty vertex subset `B`
whose induced subgraph has at most `6` connected components is contained in a connected subset `B'`
with `B'.ncard ≤ B.ncard + 65`. -/
theorem exists_connected_superset_of_components_le_six {V : Type*} [Finite V]
    (G : SimpleGraph V) (hconn : G.Connected)
    (hdiam : ∀ u v : V, G.dist u v ≤ 14)
    {B : Set V} (hBne : B.Nonempty)
    (hcomp : Nat.card (G.induce B).ConnectedComponent ≤ 6) :
    ∃ B' : Set V, B ⊆ B' ∧ (G.induce B').Connected ∧ B'.ncard ≤ B.ncard + 65 := by
  classical
  let H := G.induce B
  have hB_fin : B.Finite := Set.toFinite B
  have hsubB_fin : Finite B := hB_fin.to_subtype
  have hC_fin : Finite H.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
  cases nonempty_fintype H.ConnectedComponent
  have hC_card : Fintype.card H.ConnectedComponent ≤ 6 := by
    rwa [← Nat.card_eq_fintype_card]
  obtain ⟨b₀, hb₀⟩ := hBne
  let c₀ : H.ConnectedComponent := H.connectedComponentMk ⟨b₀, hb₀⟩
  let rep : H.ConnectedComponent → B := fun c ↦ c.nonempty_supp.some
  have hrep_mk : ∀ c : H.ConnectedComponent, H.connectedComponentMk (rep c) = c :=
    fun c ↦ c.nonempty_supp.some_mem
  have hwalk_ex : ∀ c : H.ConnectedComponent,
      ∃ p : G.Walk b₀ (rep c).1, p.length = G.dist b₀ (rep c).1 :=
    fun c ↦ hconn.exists_walk_length_eq_dist b₀ (rep c).1
  let p : ∀ c : H.ConnectedComponent, G.Walk b₀ (rep c).1 :=
    fun c ↦ (hwalk_ex c).choose
  have hp_len : ∀ c : H.ConnectedComponent, (p c).length ≤ 14 :=
    fun c ↦ (hwalk_ex c).choose_spec ▸ hdiam b₀ (rep c).1
  let B_fin : Finset V := hB_fin.toFinset
  let S : H.ConnectedComponent → Finset V := fun c ↦ (p c).support.toFinset \ B_fin
  have hS_card : ∀ c ∈ Finset.univ.erase c₀, (S c).card ≤ 13 := by
    intro c hc
    have hc_ne : c ≠ c₀ := Finset.ne_of_mem_erase hc
    have hne_b₀ : (rep c).1 ≠ b₀ := by
      intro heq
      have hsub : rep c = ⟨b₀, hb₀⟩ := Subtype.ext heq
      exact hc_ne ((hrep_mk c).symm.trans (congrArg H.connectedComponentMk hsub))
    let P_fin : Finset V := (p c).support.toFinset
    have hP_card : P_fin.card ≤ 15 :=
      (List.toFinset_card_le _).trans
        (by rw [Walk.length_support]; exact Nat.add_le_add_right (hp_len c) 1)
    have hsub_inter : {b₀, (rep c).1} ⊆ P_fin ∩ B_fin := by
      intro z hz
      rw [Finset.mem_inter, List.mem_toFinset, hB_fin.mem_toFinset]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact ⟨(p c).start_mem_support, hb₀⟩
      · obtain rfl : z = (rep c).1 := Finset.mem_singleton.mp hz'
        exact ⟨(p c).end_mem_support, (rep c).2⟩
    have hinter_card : 2 ≤ (P_fin ∩ B_fin).card := by
      rw [← Finset.card_pair hne_b₀.symm]
      exact Finset.card_le_card hsub_inter
    have hsdiff := Finset.card_sdiff_add_card_inter P_fin B_fin
    change (S c).card + (P_fin ∩ B_fin).card = P_fin.card at hsdiff
    omega
  let U : Finset V := (Finset.univ.erase c₀).biUnion S
  let B' : Set V := B ∪ (U : Set V)
  have hB_sub : B ⊆ B' := Set.subset_union_left
  have hU_sub : (U : Set V) ⊆ B' := Set.subset_union_right
  have hp_sub : ∀ c ∈ Finset.univ.erase c₀, ∀ w ∈ (p c).support, w ∈ B' := by
    intro c hc w hw
    by_cases hwB : w ∈ B
    · exact hB_sub hwB
    · refine hU_sub (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨c, hc, ?_⟩))
      exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hw, mt hB_fin.mem_toFinset.mp hwB⟩
  have hU_card : U.card ≤ 65 := by
    have hbi : U.card ≤ ∑ c ∈ Finset.univ.erase c₀, (S c).card := Finset.card_biUnion_le
    have hsum : ∑ c ∈ Finset.univ.erase c₀, (S c).card ≤ ∑ _c ∈ Finset.univ.erase c₀, 13 :=
      Finset.sum_le_sum hS_card
    rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ c₀),
      Finset.card_univ] at hsum
    omega
  have hB'_card : B'.ncard ≤ B.ncard + 65 := by
    have hun := Set.ncard_union_le B (U : Set V)
    rw [Set.ncard_coe_finset] at hun
    change B'.ncard ≤ B.ncard + U.card at hun
    omega
  have hB'_conn : (G.induce B').Connected := by
    rw [connected_iff]
    let b₀' : B' := ⟨b₀, hB_sub hb₀⟩
    have hreach_walk : ∀ c (hc : c ∈ Finset.univ.erase c₀), ∀ w (hw : w ∈ (p c).support),
        (G.induce B').Reachable b₀' ⟨w, hp_sub c hc w hw⟩ := by
      intro c hc w hw
      exact ⟨((p c).takeUntil w hw).induce B' fun z hz ↦
        hp_sub c hc z ((p c).support_takeUntil_subset_support hw hz)⟩
    have hreach_B : ∀ x (hx : x ∈ B), (G.induce B').Reachable b₀' ⟨x, hB_sub hx⟩ := by
      intro x hx
      let c := H.connectedComponentMk ⟨x, hx⟩
      by_cases hcc₀ : c = c₀
      · have hrx : H.Reachable ⟨b₀, hb₀⟩ ⟨x, hx⟩ := ConnectedComponent.eq.mp hcc₀.symm
        exact hrx.map (G.induceHomOfLE hB_sub).toHom
      · have hc_mem : c ∈ Finset.univ.erase c₀ := Finset.mem_erase.mpr ⟨hcc₀, Finset.mem_univ c⟩
        have h1 : (G.induce B').Reachable b₀' ⟨(rep c).1, hB_sub (rep c).2⟩ :=
          hreach_walk c hc_mem (rep c).1 (p c).end_mem_support
        have hrx : H.Reachable (rep c) ⟨x, hx⟩ := ConnectedComponent.eq.mp (hrep_mk c)
        have h2 : (G.induce B').Reachable ⟨(rep c).1, hB_sub (rep c).2⟩ ⟨x, hB_sub hx⟩ :=
          hrx.map (G.induceHomOfLE hB_sub).toHom
        exact h1.trans h2
    have hreach_all : ∀ z : B', (G.induce B').Reachable b₀' z := by
      rintro ⟨z, hzB | hzU⟩
      · exact hreach_B z hzB
      · obtain ⟨c, hc, hzS⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hzU)
        have hzw : z ∈ (p c).support := List.mem_toFinset.mp (Finset.mem_sdiff.mp hzS).1
        exact hreach_walk c hc z hzw
    exact ⟨fun x y ↦ (hreach_all x).symm.trans (hreach_all y), ⟨b₀'⟩⟩
  exact ⟨B', hB_sub, hB'_conn, hB'_card⟩

end Papers.arxiv_2202_08530
