module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, "Minimum $2$-edge strongly
   biconnected spanning directed subgraph problem", arXiv:2207.03401,
   https://arxiv.org/abs/2207.03401. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03401.Defs
public import Papers.arxiv_2207_03401.MinimalSubgraphAlgo
public import Papers.arxiv_2207_03401.AlgorithmSpec
public import Papers.arxiv_2207_03401.AlgorithmTime
import Papers.arxiv_2207_03401.StronglyBiconnectedComponents

/-!
# Figure 1 Example and Non-Vacuity Witnesses (`arXiv:2207.03401`)

This file formalizes the 12-vertex example in **Figure 1** (,
lines 71–247 of `arXiv:2207.03401`), showing that an optimal solution for the minimum
`2`-edge-connected spanning subgraph (M2ECSS) problem need not be a feasible solution for the
minimum `2`-edge-strongly biconnected spanning subgraph (M2ESBSS) problem.

Vertices `1, …, 12` of Figure 1 are indexed as `0, …, 11 : Fin 12` (vertex `k` corresponds to
`(k - 1 : Fin 12)`):

* `fig1M2ECSS` (Figure 1(b), `26` arcs): two bidirectional cycles sharing cut vertex `4`
  (label `5`), namely `4 ↔ 0 ↔ 9 ↔ 8 ↔ 1 ↔ 2 ↔ 4` (`12` arcs) and
  `4 ↔ 6 ↔ 5 ↔ 7 ↔ 3 ↔ 11 ↔ 10 ↔ 4` (`14` arcs).
* `fig1M2ESBSS` (Figure 1(c), `28` arcs): `fig1M2ECSS` plus the two cross-cycle arcs `(5, 9)`
  (label `(6, 10)`) and `(1, 3)` (label `(2, 4)`).
* `fig1Graph` (Figure 1(a), `29` arcs): `fig1M2ESBSS` plus the chord `(1, 9)` (label `(2, 10)`).

We prove:
1. `fig1Graph_isTwoEdgeStronglyBiconnected`: Figure 1(a) is `2`-edge-strongly biconnected (`29`
   arcs).
2. `fig1M2ECSS_isOptimalM2ECSS` & `fig1M2ECSS_not_isTwoEdgeStronglyBiconnected`: Figure 1(b)
   (`26` arcs) is an optimal M2ECSS solution (and a minimal `2`-edge-connected spanning subgraph)
   of Figure 1(a), yet is neither strongly biconnected nor `2`-edge-strongly biconnected.
3. `fig1M2ESBSS_isOptimalM2ESBSS`: Figure 1(c) (`28` arcs) is an optimal M2ESBSS solution of
   Figure 1(a).
4. `exists_optimalM2ECSS_not_isTwoEdgeStronglyBiconnected`: the Section 1 separation claim
   (`main.tex:71`).
5. Non-degenerate 12-vertex joint witnesses for Lemma 2.1 (`fig1_lemma21_instantiation`), b-bridges
   (`fig1OneCrossing_isBBridge`), and executable Algorithm 2.2 (`fig1GraphRep`,
   `fig1_algo22_instantiation`).

## Main definitions

* `fig1M2ECSSEdges`, `fig1M2ESBSSEdges`, `fig1GraphEdges`: deduplicated arc lists of Figure 1.
* `fig1M2ECSS`, `fig1M2ESBSS`, `fig1Graph`: the three 12-vertex digraphs of Figure 1(b), (c), (a).
* `fig1OneCrossing`: `fig1M2ECSS` augmented by `(5, 9)`, a strongly biconnected digraph with a
  genuine b-bridge.
* `fig1GraphRep`: concrete `GraphRep fig1Graph`.

## Main results

* `fig1M2ECSS_arcCount`, `fig1M2ESBSS_arcCount`, `fig1Graph_arcCount`.
* `fig1M2ECSS_isOptimalM2ECSS`, `fig1M2ECSS_not_isTwoEdgeStronglyBiconnected`.
* `fig1M2ESBSS_isOptimalM2ESBSS`, `fig1Graph_isTwoEdgeStronglyBiconnected`.
* `exists_optimalM2ECSS_not_isTwoEdgeStronglyBiconnected`.

## References

* Raed Jaberi, *Minimum 2-edge strongly biconnected spanning directed subgraph problem*,
  arXiv:2207.03401 (2022), Section 1, Figure 1.
-/

open Relation TauCeti

namespace Papers.arxiv_2207_03401

public section

/-! ### Figure 1 Definitions -/

/-- Deduplicated arc list of Figure 1(b) (`26` arcs on `Fin 12`, where `i : Fin 12` represents
vertex `i.val + 1`). -/
def fig1M2ECSSEdges : List (Fin 12 × Fin 12) :=
  -- Left bidirectional 6-cycle: 4 ↔ 0 ↔ 9 ↔ 8 ↔ 1 ↔ 2 ↔ 4 (labels 5-1-10-9-2-3-5)
  [ (4, 0), (0, 4), (0, 9), (9, 0), (9, 8), (8, 9),
    (8, 1), (1, 8), (1, 2), (2, 1), (2, 4), (4, 2),
  -- Right bidirectional 7-cycle: 4 ↔ 6 ↔ 5 ↔ 7 ↔ 3 ↔ 11 ↔ 10 ↔ 4 (labels 5-7-6-8-4-12-11-5)
    (4, 6), (6, 4), (6, 5), (5, 6), (5, 7), (7, 5),
    (7, 3), (3, 7), (3, 11), (11, 3), (11, 10), (10, 11), (10, 4), (4, 10) ]

/-- Deduplicated arc list of Figure 1(c) (`28` arcs): Figure 1(b) plus `(6, 10)` and `(2, 4)`. -/
def fig1M2ESBSSEdges : List (Fin 12 × Fin 12) :=
  (5, 9) :: (1, 3) :: fig1M2ECSSEdges

/-- Deduplicated arc list of Figure 1(a) (`29` arcs): Figure 1(c) plus `(2, 10)`. -/
def fig1GraphEdges : List (Fin 12 × Fin 12) :=
  (1, 9) :: fig1M2ESBSSEdges

/-- Figure 1(b): optimal M2ECSS subgraph (`26` arcs), not strongly biconnected. -/
def fig1M2ECSS : Digraph (Fin 12) := digraphOfEdges fig1M2ECSSEdges

/-- Figure 1(c): optimal M2ESBSS subgraph (`28` arcs). -/
def fig1M2ESBSS : Digraph (Fin 12) := digraphOfEdges fig1M2ESBSSEdges

/-- Figure 1(a): `2`-edge-strongly biconnected input digraph (`29` arcs). -/
def fig1Graph : Digraph (Fin 12) := digraphOfEdges fig1GraphEdges

/-- Intermediate `27`-arc digraph obtained from Figure 1(b) by adding `(5, 9)` (label `(6, 10)`):
strongly biconnected, with `(5, 9)` as a genuine b-bridge. -/
def fig1OneCrossing : Digraph (Fin 12) := addEdge fig1M2ECSS (5, 9)

/-! ### Exact Arc Counts and Subgraph Inclusions -/

private theorem arcCount_digraphOfEdges {n : ℕ} {E : List (Fin n × Fin n)} (hnd : E.Nodup) :
    arcCount (digraphOfEdges E) = E.length := by
  have hset : { e : Fin n × Fin n | (digraphOfEdges E).Adj e.1 e.2 } =
      (E.toFinset : Set (Fin n × Fin n)) := by
    ext e
    simp [digraphOfEdges_adj]
  rw [arcCount_eq_ncard, hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]

private theorem fig1M2ECSSEdges_nodup : fig1M2ECSSEdges.Nodup := by decide

private theorem fig1M2ESBSSEdges_nodup : fig1M2ESBSSEdges.Nodup := by decide

private theorem fig1GraphEdges_nodup : fig1GraphEdges.Nodup := by decide

/-- Figure 1(b) has exactly `26` directed edges. -/
theorem fig1M2ECSS_arcCount : arcCount fig1M2ECSS = 26 :=
  arcCount_digraphOfEdges fig1M2ECSSEdges_nodup

/-- Figure 1(c) has exactly `28` directed edges. -/
theorem fig1M2ESBSS_arcCount : arcCount fig1M2ESBSS = 28 :=
  arcCount_digraphOfEdges fig1M2ESBSSEdges_nodup

/-- Figure 1(a) has exactly `29` directed edges. -/
theorem fig1Graph_arcCount : arcCount fig1Graph = 29 :=
  arcCount_digraphOfEdges fig1GraphEdges_nodup

/-- Figure 1(b) is a spanning subgraph of Figure 1(c). -/
theorem fig1M2ECSS_le_fig1M2ESBSS : fig1M2ECSS ≤ fig1M2ESBSS := by
  intro u v huv
  rw [fig1M2ESBSS, digraphOfEdges_adj]
  rw [fig1M2ECSS, digraphOfEdges_adj] at huv
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ huv)

/-- Figure 1(c) is a spanning subgraph of Figure 1(a). -/
theorem fig1M2ESBSS_le_fig1Graph : fig1M2ESBSS ≤ fig1Graph := by
  intro u v huv
  rw [fig1Graph, digraphOfEdges_adj]
  rw [fig1M2ESBSS, digraphOfEdges_adj] at huv
  exact List.mem_cons_of_mem _ huv

/-- Figure 1(b) is a spanning subgraph of Figure 1(a). -/
theorem fig1M2ECSS_le_fig1Graph : fig1M2ECSS ≤ fig1Graph :=
  fig1M2ECSS_le_fig1M2ESBSS.trans fig1M2ESBSS_le_fig1Graph

/-! ### Bidirectional Cycle Lemmas for `2`-Edge-Connectivity and Biconnectedness -/

private def leftCyc : Fin 6 → Fin 12
  | 0 => 4
  | 1 => 0
  | 2 => 9
  | 3 => 8
  | 4 => 1
  | 5 => 2

private def rightCyc : Fin 7 → Fin 12
  | 0 => 4
  | 1 => 6
  | 2 => 5
  | 3 => 7
  | 4 => 3
  | 5 => 11
  | 6 => 10

private theorem leftCyc_inj : Function.Injective leftCyc := by decide

private theorem rightCyc_inj : Function.Injective rightCyc := by decide

private theorem leftCyc_fwd : ∀ i : Fin 6, (leftCyc i, leftCyc (i + 1)) ∈ fig1M2ECSSEdges := by
  decide

private theorem leftCyc_bwd : ∀ i : Fin 6, (leftCyc (i + 1), leftCyc i) ∈ fig1M2ECSSEdges := by
  decide

private theorem rightCyc_fwd : ∀ i : Fin 7, (rightCyc i, rightCyc (i + 1)) ∈ fig1M2ECSSEdges := by
  decide

private theorem rightCyc_bwd : ∀ i : Fin 7, (rightCyc (i + 1), rightCyc i) ∈ fig1M2ECSSEdges := by
  decide

private theorem mem_left_or_right :
    ∀ v : Fin 12, (∃ i : Fin 6, leftCyc i = v) ∨ (∃ j : Fin 7, rightCyc j = v) := by
  decide

private def stepFin {k : ℕ} [NeZero k] (i : Fin k) : ℕ → Fin k
  | 0 => i
  | d + 1 => stepFin i d + 1

private theorem stepFin_val {k : ℕ} [NeZero k] (i : Fin k) (d : ℕ) :
    (stepFin i d).val = (i.val + d) % k := by
  induction d with
  | zero => simp [stepFin, Nat.mod_eq_of_lt i.isLt]
  | succ d ih =>
    simp only [stepFin, Fin.val_add, ih]
    have h1 : (1 : Fin k).val = 1 % k := Fin.val_one' k
    rw [h1, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private theorem stepFin_sub {k : ℕ} [NeZero k] (i j : Fin k) :
    stepFin i (j - i).val = j := by
  apply Fin.ext
  rw [stepFin_val, Fin.val_sub]
  have h1 : (i.val + (k - i.val + j.val) % k) % k = (i.val + (k - i.val + j.val)) % k :=
    Nat.ModEq.add_left i.val (Nat.mod_modEq _ _)
  have h2 : i.val + (k - i.val + j.val) = k + j.val := by
    have := i.isLt; omega
  rw [h1, h2, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]

private theorem reach_of_bidir_cycle {n k : ℕ} [NeZero k] (hk : 3 ≤ k) {D : Digraph (Fin n)}
    (f : Fin k → Fin n) (hinj : Function.Injective f)
    (hfwd : ∀ i : Fin k, D.Adj (f i) (f (i + 1)))
    (hbwd : ∀ i : Fin k, D.Adj (f (i + 1)) (f i))
    (e : Fin n × Fin n) (i j : Fin k) :
    ReflTransGen (deleteEdge D e).Adj (f i) (f j) := by
  by_cases hall : ∀ r : Fin k, (f r, f (r + 1)) ≠ e
  · have hstep : ∀ d : ℕ, ReflTransGen (deleteEdge D e).Adj (f i) (f (stepFin i d)) := by
      intro d
      induction d with
      | zero => exact ReflTransGen.refl
      | succ d ih =>
        have hadj : (deleteEdge D e).Adj (f (stepFin i d)) (f (stepFin i d + 1)) :=
          (deleteEdge_adj D e _ _).mpr ⟨hfwd _, hall _⟩
        exact ih.tail hadj
    simpa only [stepFin_sub] using hstep (j - i).val
  · push Not at hall
    obtain ⟨r₀, hr₀⟩ := hall
    have hbwd_ok : ∀ r : Fin k, (f (r + 1), f r) ≠ e := by
      intro r heq
      have hpair : (f (r + 1), f r) = (f r₀, f (r₀ + 1)) := heq.trans hr₀.symm
      have h1 : r + 1 = r₀ := hinj (congrArg Prod.fst hpair)
      have h2 : r = r₀ + 1 := hinj (congrArg Prod.snd hpair)
      have hval : (stepFin r 2).val = r.val := by
        have hstep2 : stepFin r 2 = r := by
          change (r + 1) + 1 = r
          rw [h1, ← h2]
        exact congrArg Fin.val hstep2
      rw [stepFin_val] at hval
      have hlt : r.val < k := r.isLt
      have hmod : (r.val + 2) % k = if r.val + 2 < k then r.val + 2 else r.val + 2 - k := by
        split_ifs with hlt2
        · exact Nat.mod_eq_of_lt hlt2
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hval
      split_ifs at hval <;> omega
    have hstep : ∀ d : ℕ, ReflTransGen (deleteEdge D e).Adj (f (stepFin j d)) (f j) := by
      intro d
      induction d with
      | zero => exact ReflTransGen.refl
      | succ d ih =>
        have hadj : (deleteEdge D e).Adj (f (stepFin j d + 1)) (f (stepFin j d)) :=
          (deleteEdge_adj D e _ _).mpr ⟨hbwd _, hbwd_ok _⟩
        exact ReflTransGen.head hadj ih
    simpa only [stepFin_sub] using hstep (i - j).val

/-- Figure 1(b) is `2`-edge-connected. -/
theorem fig1M2ECSS_isTwoEdgeConnected : IsTwoEdgeConnected fig1M2ECSS := by
  rw [isTwoEdgeConnected_iff]
  have hdel : ∀ e : Fin 12 × Fin 12, IsStronglyConnected (deleteEdge fig1M2ECSS e) := by
    intro e
    rw [isStronglyConnected_iff]
    intro u v
    have hleft : ∀ i j : Fin 6,
        ReflTransGen (deleteEdge fig1M2ECSS e).Adj (leftCyc i) (leftCyc j) :=
      reach_of_bidir_cycle (by omega) leftCyc leftCyc_inj
        (fun i ↦ (digraphOfEdges_adj _ _ _).mpr (leftCyc_fwd i))
        (fun i ↦ (digraphOfEdges_adj _ _ _).mpr (leftCyc_bwd i)) e
    have hright : ∀ i j : Fin 7,
        ReflTransGen (deleteEdge fig1M2ECSS e).Adj (rightCyc i) (rightCyc j) :=
      reach_of_bidir_cycle (by omega) rightCyc rightCyc_inj
        (fun i ↦ (digraphOfEdges_adj _ _ _).mpr (rightCyc_fwd i))
        (fun i ↦ (digraphOfEdges_adj _ _ _).mpr (rightCyc_bwd i)) e
    have hu4 : ReflTransGen (deleteEdge fig1M2ECSS e).Adj u 4 := by
      rcases mem_left_or_right u with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact hleft i 0
      · exact hright j 0
    have h4v : ReflTransGen (deleteEdge fig1M2ECSS e).Adj 4 v := by
      rcases mem_left_or_right v with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact hleft 0 i
      · exact hright 0 j
    exact hu4.trans h4v
  refine ⟨(hdel (0, 0)).mono (deleteEdge_le _ (0, 0)), fun e _ ↦ hdel e⟩

private theorem cycle_induce_reach {k : ℕ} [NeZero k] (hk : 2 ≤ k) {G : SimpleGraph (Fin 12)}
    (f : Fin k → Fin 12) (hinj : Function.Injective f)
    (hedge : ∀ i : Fin k, G.Adj (f i) (f (i + 1)))
    (c : Fin 12) :
    ∀ (i j : Fin k) (hi : f i ≠ c) (hj : f j ≠ c),
      (G.induce ({c}ᶜ : Set (Fin 12))).Reachable ⟨f i, hi⟩ ⟨f j, hj⟩ := by
  by_cases hc : ∃ r₀ : Fin k, f r₀ = c
  · obtain ⟨r₀, rfl⟩ := hc
    have hbase_ne : f (r₀ + 1) ≠ f r₀ := by
      intro h
      have h1 : (r₀ + 1).val = r₀.val := congrArg Fin.val (hinj h)
      have hval : (stepFin r₀ 1).val = r₀.val := h1
      rw [stepFin_val] at hval
      have hlt : r₀.val < k := r₀.isLt
      have hmod : (r₀.val + 1) % k = if r₀.val + 1 < k then r₀.val + 1 else 0 := by
        split_ifs with hlt1
        · exact Nat.mod_eq_of_lt hlt1
        · have heq : r₀.val + 1 = k := by omega
          rw [heq, Nat.mod_self]
      rw [hmod] at hval
      split_ifs at hval <;> omega
    have hstep_add : ∀ d : ℕ, stepFin (r₀ + 1) d = stepFin r₀ (d + 1) := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih => exact congrArg (· + 1) ih
    have hstep_ne : ∀ d : ℕ, d < k - 1 → f (stepFin (r₀ + 1) d) ≠ f r₀ := by
      intro d hd heq
      have h1 : (stepFin (r₀ + 1) d).val = r₀.val := congrArg Fin.val (hinj heq)
      rw [hstep_add d, stepFin_val] at h1
      have hlt : r₀.val < k := r₀.isLt
      have hmod : (r₀.val + (d + 1)) % k =
          if r₀.val + (d + 1) < k then r₀.val + (d + 1) else r₀.val + (d + 1) - k := by
        split_ifs with hlt2
        · exact Nat.mod_eq_of_lt hlt2
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at h1
      split_ifs at h1 <;> omega
    have hpath : ∀ d : ℕ, (hd : d < k - 1) →
        (G.induce ({f r₀}ᶜ : Set (Fin 12))).Reachable
          ⟨f (r₀ + 1), hbase_ne⟩ ⟨f (stepFin (r₀ + 1) d), hstep_ne d hd⟩ := by
      intro d
      induction d with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ d ih =>
        intro hd
        have hadj : (G.induce ({f r₀}ᶜ : Set (Fin 12))).Adj
            ⟨f (stepFin (r₀ + 1) d), hstep_ne d (by omega)⟩
            ⟨f (stepFin (r₀ + 1) d + 1), hstep_ne (d + 1) hd⟩ := by
          rw [SimpleGraph.induce_adj]
          exact hedge _
        exact (ih (by omega)).trans hadj.reachable
    have hto_base : ∀ (i : Fin k) (hi : f i ≠ f r₀),
        (G.induce ({f r₀}ᶜ : Set (Fin 12))).Reachable ⟨f (r₀ + 1), hbase_ne⟩ ⟨f i, hi⟩ := by
      intro i hi
      have hd_lt : (i - (r₀ + 1)).val < k - 1 := by
        have hlt : (i - (r₀ + 1)).val < k := (i - (r₀ + 1)).isLt
        by_contra hge
        have hdeq : (i - (r₀ + 1)).val = k - 1 := by omega
        have hi_eq : i = r₀ := by
          have hs := stepFin_sub (r₀ + 1) i
          rw [hdeq, hstep_add] at hs
          rw [← hs]
          apply Fin.ext
          rw [stepFin_val]
          have hsum : k - 1 + 1 = k := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt r₀.isLt]
        exact hi (congrArg f hi_eq)
      have hres := hpath (i - (r₀ + 1)).val hd_lt
      simpa only [stepFin_sub] using hres
    intro i j hi hj
    exact (hto_base i hi).symm.trans (hto_base j hj)
  · have hall : ∀ r : Fin k, f r ≠ c := fun r hr ↦ hc ⟨r, hr⟩
    intro i j hi hj
    have hstep : ∀ d : ℕ,
        (G.induce ({c}ᶜ : Set (Fin 12))).Reachable ⟨f i, hi⟩ ⟨f (stepFin i d), hall _⟩ := by
      intro d
      induction d with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ d ih =>
        have hadj : (G.induce ({c}ᶜ : Set (Fin 12))).Adj
            ⟨f (stepFin i d), hall _⟩ ⟨f (stepFin i d + 1), hall _⟩ := by
          rw [SimpleGraph.induce_adj]
          exact hedge _
        exact ih.trans hadj.reachable
    simpa only [stepFin_sub] using hstep (j - i).val

private theorem isBiconnected_of_two_cycles_and_cross {G : SimpleGraph (Fin 12)}
    (hl : ∀ i : Fin 6, G.Adj (leftCyc i) (leftCyc (i + 1)))
    (hr : ∀ i : Fin 7, G.Adj (rightCyc i) (rightCyc (i + 1)))
    {ia : Fin 6} {ib : Fin 7} (hia : ia ≠ 0) (hib : ib ≠ 0)
    (hcross : G.Adj (leftCyc ia) (rightCyc ib)) :
    IsBiconnected G := by
  have hconn : G.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hreach_cyc : ∀ {k : ℕ} [NeZero k] (f : Fin k → Fin 12),
        (∀ i : Fin k, G.Adj (f i) (f (i + 1))) → ∀ i : Fin k, G.Reachable (f 0) (f i) := by
      intro k _ f hf i
      have hst : ∀ d : ℕ, G.Reachable (f 0) (f (stepFin 0 d)) := by
        intro d
        induction d with
        | zero => exact SimpleGraph.Reachable.refl _
        | succ d ih => exact ih.trans (hf _).reachable
      have heq : stepFin (0 : Fin k) i.val = i := by
        apply Fin.ext
        rw [stepFin_val, Fin.val_zero, zero_add, Nat.mod_eq_of_lt i.isLt]
      simpa only [heq] using hst i.val
    have hu : G.Reachable 4 u := by
      rcases mem_left_or_right u with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact hreach_cyc leftCyc hl i
      · exact hreach_cyc rightCyc hr j
    have hv : G.Reachable 4 v := by
      rcases mem_left_or_right v with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact hreach_cyc leftCyc hl i
      · exact hreach_cyc rightCyc hr j
    exact hu.symm.trans hv
  refine (isBiconnected_iff G).mpr ⟨hconn, fun c hc ↦ ?_⟩
  rw [isCutVertex_iff_not_preconnected hconn] at hc
  apply hc
  intro ⟨u, hu⟩ ⟨v, hv⟩
  by_cases hc4 : c = 4
  · subst hc4
    have ha4 : leftCyc ia ≠ 4 := fun h ↦ hia (leftCyc_inj h)
    have hb4 : rightCyc ib ≠ 4 := fun h ↦ hib (rightCyc_inj h)
    have hbridge : (G.induce ({(4 : Fin 12)}ᶜ : Set (Fin 12))).Reachable
        ⟨leftCyc ia, ha4⟩ ⟨rightCyc ib, hb4⟩ :=
      SimpleGraph.Adj.reachable (by rw [SimpleGraph.induce_adj]; exact hcross)
    have hto_a : ∀ (x : Fin 12) (hx : x ≠ 4),
        (G.induce ({(4 : Fin 12)}ᶜ : Set (Fin 12))).Reachable ⟨x, hx⟩ ⟨leftCyc ia, ha4⟩ := by
      intro x hx
      rcases mem_left_or_right x with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact cycle_induce_reach (by omega) leftCyc leftCyc_inj hl 4 i ia hx ha4
      · exact (cycle_induce_reach (by omega) rightCyc rightCyc_inj hr 4 j ib hx hb4).trans
          hbridge.symm
    exact (hto_a u hu).trans (hto_a v hv).symm
  · have h4c : (4 : Fin 12) ≠ c := Ne.symm hc4
    have hto_4 : ∀ (x : Fin 12) (hx : x ≠ c),
        (G.induce ({c}ᶜ : Set (Fin 12))).Reachable ⟨x, hx⟩ ⟨4, h4c⟩ := by
      intro x hx
      rcases mem_left_or_right x with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact cycle_induce_reach (by omega) leftCyc leftCyc_inj hl c i 0 hx h4c
      · exact cycle_induce_reach (by omega) rightCyc rightCyc_inj hr c j 0 hx h4c
    exact (hto_4 u hu).trans (hto_4 v hv).symm

private theorem deleteEdge_fig1M2ECSS_left_adj (e : Fin 12 × Fin 12) (i : Fin 6) :
    (deleteEdge fig1M2ECSS e).toSimpleGraphInclusive.Adj (leftCyc i) (leftCyc (i + 1)) := by
  have hne : leftCyc i ≠ leftCyc (i + 1) := by
    intro h
    have h1 := leftCyc_inj h
    have h2 : (1 : Fin 6) = 0 := by simpa using congrArg (fun x : Fin 6 ↦ x - i) h1.symm
    exact absurd h2 (by decide)
  refine ⟨hne, ?_⟩
  by_cases he : (leftCyc i, leftCyc (i + 1)) = e
  · refine Or.inr ((deleteEdge_adj _ e _ _).mpr
      ⟨(digraphOfEdges_adj _ _ _).mpr (leftCyc_bwd i), fun he' ↦ hne ?_⟩)
    exact (congrArg Prod.fst (he'.trans he.symm)).symm
  · exact Or.inl ((deleteEdge_adj _ e _ _).mpr
      ⟨(digraphOfEdges_adj _ _ _).mpr (leftCyc_fwd i), he⟩)

private theorem deleteEdge_fig1M2ECSS_right_adj (e : Fin 12 × Fin 12) (i : Fin 7) :
    (deleteEdge fig1M2ECSS e).toSimpleGraphInclusive.Adj (rightCyc i) (rightCyc (i + 1)) := by
  have hne : rightCyc i ≠ rightCyc (i + 1) := by
    intro h
    have h1 := rightCyc_inj h
    have h2 : (1 : Fin 7) = 0 := by simpa using congrArg (fun x : Fin 7 ↦ x - i) h1.symm
    exact absurd h2 (by decide)
  refine ⟨hne, ?_⟩
  by_cases he : (rightCyc i, rightCyc (i + 1)) = e
  · refine Or.inr ((deleteEdge_adj _ e _ _).mpr
      ⟨(digraphOfEdges_adj _ _ _).mpr (rightCyc_bwd i), fun he' ↦ hne ?_⟩)
    exact (congrArg Prod.fst (he'.trans he.symm)).symm
  · exact Or.inl ((deleteEdge_adj _ e _ _).mpr
      ⟨(digraphOfEdges_adj _ _ _).mpr (rightCyc_fwd i), he⟩)

/-- Adding `(5, 9)` (label `(6, 10)`) to Figure 1(b) yields a strongly biconnected digraph. -/
theorem fig1OneCrossing_isStronglyBiconnected : IsStronglyBiconnected fig1OneCrossing := by
  have hle : fig1M2ECSS ≤ fig1OneCrossing := le_addEdge _ _
  have hsc : IsStronglyConnected fig1OneCrossing :=
    ((isTwoEdgeConnected_iff _).mp fig1M2ECSS_isTwoEdgeConnected).1.mono hle
  have hbc : IsBiconnected fig1OneCrossing.toSimpleGraphInclusive := by
    refine isBiconnected_of_two_cycles_and_cross
      (fun i ↦ Digraph.toSimpleGraphInclusive_mono ((deleteEdge_le _ (0, 0)).trans hle)
        (deleteEdge_fig1M2ECSS_left_adj (0, 0) i))
      (fun i ↦ Digraph.toSimpleGraphInclusive_mono ((deleteEdge_le _ (0, 0)).trans hle)
        (deleteEdge_fig1M2ECSS_right_adj (0, 0) i))
      (ia := 2) (ib := 2) (by decide) (by decide) ?_
    refine ⟨by decide, Or.inr ?_⟩
    exact (addEdge_adj fig1M2ECSS (5, 9) 5 9).mpr (Or.inr rfl)
  exact (isStronglyBiconnected_iff _).mpr ⟨hsc, hbc⟩

/-- Figure 1(c) is `2`-edge-strongly biconnected. -/
theorem fig1M2ESBSS_isTwoEdgeStronglyBiconnected :
    IsTwoEdgeStronglyBiconnected fig1M2ESBSS := by
  have h2ec : IsTwoEdgeConnected fig1M2ESBSS :=
    fig1M2ECSS_isTwoEdgeConnected.mono fig1M2ECSS_le_fig1M2ESBSS
  have hcard : 3 ≤ ENat.card (Fin 12) := by
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast (by decide : 3 ≤ 12)
  have hdel_sb : ∀ e : Fin 12 × Fin 12,
      fig1M2ESBSS.Adj e.1 e.2 → IsStronglyBiconnected (deleteEdge fig1M2ESBSS e) := by
    intro e he
    have hsc_e : IsStronglyConnected (deleteEdge fig1M2ESBSS e) :=
      ((isTwoEdgeConnected_iff _).mp h2ec).2 e he
    have hle_e : deleteEdge fig1M2ECSS e ≤ deleteEdge fig1M2ESBSS e :=
      deleteEdge_mono fig1M2ECSS_le_fig1M2ESBSS e
    have hbc_e : IsBiconnected (deleteEdge fig1M2ESBSS e).toSimpleGraphInclusive := by
      by_cases he1 : e = (5, 9)
      · refine isBiconnected_of_two_cycles_and_cross
          (fun i ↦ Digraph.toSimpleGraphInclusive_mono hle_e (deleteEdge_fig1M2ECSS_left_adj e i))
          (fun i ↦ Digraph.toSimpleGraphInclusive_mono hle_e (deleteEdge_fig1M2ECSS_right_adj e i))
          (ia := 4) (ib := 4) (by decide) (by decide) ?_
        refine ⟨by decide, Or.inl ((deleteEdge_adj _ e 1 3).mpr ⟨?_, by rw [he1]; decide⟩)⟩
        exact (digraphOfEdges_adj _ 1 3).mpr (by decide)
      · refine isBiconnected_of_two_cycles_and_cross
          (fun i ↦ Digraph.toSimpleGraphInclusive_mono hle_e (deleteEdge_fig1M2ECSS_left_adj e i))
          (fun i ↦ Digraph.toSimpleGraphInclusive_mono hle_e (deleteEdge_fig1M2ECSS_right_adj e i))
          (ia := 2) (ib := 2) (by decide) (by decide) ?_
        refine ⟨by decide, Or.inr ((deleteEdge_adj _ e 5 9).mpr ⟨?_, fun h ↦ he1 h.symm⟩)⟩
        exact (digraphOfEdges_adj _ 5 9).mpr (by decide)
    exact (isStronglyBiconnected_iff _).mpr ⟨hsc_e, hbc_e⟩
  have hsb : IsStronglyBiconnected fig1M2ESBSS := by
    have hle1 : fig1OneCrossing ≤ fig1M2ESBSS :=
      addEdge_le fig1M2ECSS_le_fig1M2ESBSS ((digraphOfEdges_adj _ 5 9).mpr (by decide))
    exact fig1OneCrossing_isStronglyBiconnected.mono hle1
  exact (isTwoEdgeStronglyBiconnected_iff _).mpr ⟨hcard, hsb, hdel_sb⟩

/-- Figure 1(a) is `2`-edge-strongly biconnected. -/
theorem fig1Graph_isTwoEdgeStronglyBiconnected : IsTwoEdgeStronglyBiconnected fig1Graph :=
  fig1M2ESBSS_isTwoEdgeStronglyBiconnected.mono fig1M2ESBSS_le_fig1Graph

/-! ### Cut-Vertex Separation at Vertex `4` (Label `5`) -/

private def isLeftSide (v : Fin 12) : Bool :=
  v == 0 || v == 1 || v == 2 || v == 8 || v == 9

private theorem fig1Graph_cross_cut4 :
    ∀ u v : Fin 12, fig1Graph.Adj u v → u ≠ 4 → v ≠ 4 →
      isLeftSide u ≠ isLeftSide v → (u, v) = (5, 9) ∨ (u, v) = (1, 3) := by
  intro u v huv
  rw [fig1Graph, digraphOfEdges_adj] at huv
  revert u v huv
  decide

private theorem not_isBiconnected_of_no_cross {D : Digraph (Fin 12)} (hle : D ≤ fig1Graph)
    (hno1 : ¬ D.Adj 5 9) (hno2 : ¬ D.Adj 1 3) :
    ¬ IsBiconnected D.toSimpleGraphInclusive := by
  intro hbc
  have hnotcut := hbc.not_isCutVertex 4
  have hpre : (D.toSimpleGraphInclusive.induce ({(4 : Fin 12)}ᶜ : Set (Fin 12))).Preconnected := by
    by_contra hnot
    exact hnotcut ((isCutVertex_iff_not_preconnected hbc.connected).mpr hnot)
  have hpres : ∀ a b : ({(4 : Fin 12)}ᶜ : Set (Fin 12)),
      (D.toSimpleGraphInclusive.induce ({(4 : Fin 12)}ᶜ : Set (Fin 12))).Adj a b →
      isLeftSide a.1 = isLeftSide b.1 := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    rw [SimpleGraph.induce_adj] at hab
    by_contra hne
    rcases hab.2 with hdir | hrev
    · rcases fig1Graph_cross_cut4 a b (hle hdir) ha hb hne with h1 | h2
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact hno1 hdir
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact hno2 hdir
    · rcases fig1Graph_cross_cut4 b a (hle hrev) hb ha (Ne.symm hne) with h1 | h2
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact hno1 hrev
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact hno2 hrev
  obtain ⟨p⟩ := hpre ⟨0, by decide⟩ ⟨3, by decide⟩
  have hwalk : ∀ {x y : ({(4 : Fin 12)}ᶜ : Set (Fin 12))},
      (D.toSimpleGraphInclusive.induce ({(4 : Fin 12)}ᶜ : Set (Fin 12))).Walk x y →
      isLeftSide x.1 = isLeftSide y.1 := by
    intro x y q
    induction q with
    | nil => rfl
    | cons hq _ ih => exact (hpres _ _ hq).trans ih
  have heq : isLeftSide 0 = isLeftSide 3 := hwalk p
  exact absurd heq (by decide)

/-- Figure 1(b) is not strongly biconnected (vertex `4`, label `5`, is a cut vertex). -/
theorem fig1M2ECSS_not_isStronglyBiconnected : ¬ IsStronglyBiconnected fig1M2ECSS := by
  intro hsb
  exact not_isBiconnected_of_no_cross fig1M2ECSS_le_fig1Graph
    (fun h ↦ by rw [fig1M2ECSS, digraphOfEdges_adj] at h; exact absurd h (by decide))
    (fun h ↦ by rw [fig1M2ECSS, digraphOfEdges_adj] at h; exact absurd h (by decide))
    hsb.isBiconnected

/-- Figure 1(b) is not `2`-edge-strongly biconnected. -/
theorem fig1M2ECSS_not_isTwoEdgeStronglyBiconnected :
    ¬ IsTwoEdgeStronglyBiconnected fig1M2ECSS :=
  fun h ↦ fig1M2ECSS_not_isStronglyBiconnected h.isStronglyBiconnected

/-! ### Optimality Proofs for Figure 1(b) and Figure 1(c) -/

private theorem forced_out_arc {D H : Digraph (Fin 12)} (hH : H ≤ D)
    (h2ec : IsTwoEdgeConnected H) {u a b : Fin 12} (ha : u ≠ a)
    (honly : ∀ v : Fin 12, D.Adj u v → v = a ∨ v = b) :
    H.Adj u a := by
  by_contra hna
  have hfirst_out : ∀ D' : Digraph (Fin 12), IsStronglyConnected D' →
      ∃ v : Fin 12, D'.Adj u v ∧ v ≠ u := by
    intro D' hsc'
    have haux : ∀ x y : Fin 12, ReflTransGen D'.Adj x y → x = u → y ≠ u →
        ∃ v : Fin 12, D'.Adj u v ∧ v ≠ u := by
      intro x y hxy
      induction hxy using Relation.ReflTransGen.head_induction_on with
      | refl => intro hx hy; exact absurd hx hy
      | @head x₁ x₂ h12 _ ih =>
        intro hx₁ hy
        subst x₁
        by_cases hx₂ : x₂ = u
        · exact ih hx₂ hy
        · exact ⟨x₂, h12, hx₂⟩
    exact haux u a ((isStronglyConnected_iff D').mp hsc' u a) rfl ha.symm
  by_cases hHb : H.Adj u b
  · have hsc_del : IsStronglyConnected (deleteEdge H (u, b)) :=
      ((isTwoEdgeConnected_iff H).mp h2ec).2 (u, b) hHb
    obtain ⟨v, hv, _⟩ := hfirst_out (deleteEdge H (u, b)) hsc_del
    rcases (deleteEdge_adj H (u, b) u v).mp hv with ⟨hHuv, hne⟩
    rcases honly v (hH hHuv) with rfl | rfl
    · exact hna hHuv
    · exact hne rfl
  · have hsc_H : IsStronglyConnected H := ((isTwoEdgeConnected_iff H).mp h2ec).1
    obtain ⟨v, hHuv, _⟩ := hfirst_out H hsc_H
    rcases honly v (hH hHuv) with rfl | rfl
    · exact hna hHuv
    · exact hHb hHuv

private theorem forced_in_arc {D H : Digraph (Fin 12)} (hH : H ≤ D)
    (h2ec : IsTwoEdgeConnected H) {v a b : Fin 12} (ha : a ≠ v)
    (honly : ∀ u : Fin 12, D.Adj u v → u = a ∨ u = b) :
    H.Adj a v := by
  by_contra hna
  have hlast_in : ∀ D' : Digraph (Fin 12), IsStronglyConnected D' →
      ∃ u : Fin 12, D'.Adj u v ∧ u ≠ v := by
    intro D' hsc'
    have haux : ∀ x y : Fin 12, ReflTransGen D'.Adj x y → y = v → x ≠ v →
        ∃ u : Fin 12, D'.Adj u v ∧ u ≠ v := by
      intro x y hxy
      induction hxy with
      | refl => intro hy hx; exact absurd hy hx
      | @tail y₁ y₂ _ h12 ih =>
        intro hy₂ hx
        subst y₂
        by_cases hy₁ : y₁ = v
        · exact ih hy₁ hx
        · exact ⟨y₁, h12, hy₁⟩
    exact haux a v ((isStronglyConnected_iff D').mp hsc' a v) rfl ha
  by_cases hHb : H.Adj b v
  · have hsc_del : IsStronglyConnected (deleteEdge H (b, v)) :=
      ((isTwoEdgeConnected_iff H).mp h2ec).2 (b, v) hHb
    obtain ⟨u, hu, _⟩ := hlast_in (deleteEdge H (b, v)) hsc_del
    rcases (deleteEdge_adj H (b, v) u v).mp hu with ⟨hHuv, hne⟩
    rcases honly u (hH hHuv) with rfl | rfl
    · exact hna hHuv
    · exact hne rfl
  · have hsc_H : IsStronglyConnected H := ((isTwoEdgeConnected_iff H).mp h2ec).1
    obtain ⟨u, hHuv, _⟩ := hlast_in H hsc_H
    rcases honly u (hH hHuv) with rfl | rfl
    · exact hna hHuv
    · exact hHb hHuv

private theorem fig1Graph_out_deg2 (u a b : Fin 12)
    (h : ∀ v : Fin 12, (u, v) ∈ fig1GraphEdges → v = a ∨ v = b) :
    ∀ v : Fin 12, fig1Graph.Adj u v → v = a ∨ v = b := by
  intro v hv
  rw [fig1Graph, digraphOfEdges_adj] at hv
  exact h v hv

private theorem fig1Graph_in_deg2 (v a b : Fin 12)
    (h : ∀ u : Fin 12, (u, v) ∈ fig1GraphEdges → u = a ∨ u = b) :
    ∀ u : Fin 12, fig1Graph.Adj u v → u = a ∨ u = b := by
  intro u hu
  rw [fig1Graph, digraphOfEdges_adj] at hu
  exact h u hu

/-- Every `2`-edge-connected spanning subgraph `H` of Figure 1(a) contains all `26` arcs of
Figure 1(b) (because each arc is incident to a vertex of in-degree `2` and out-degree `2`). -/
theorem fig1M2ECSS_le_of_isTwoEdgeConnected {H : Digraph (Fin 12)} (hH : H ≤ fig1Graph)
    (h2ec : IsTwoEdgeConnected H) : fig1M2ECSS ≤ H := by
  have hout : ∀ u a b : Fin 12, u ≠ a → u ≠ b →
      (∀ v : Fin 12, (u, v) ∈ fig1GraphEdges → v = a ∨ v = b) → H.Adj u a ∧ H.Adj u b := by
    intro u a b ha hb honly
    refine ⟨forced_out_arc hH h2ec ha (fig1Graph_out_deg2 u a b honly),
      forced_out_arc hH h2ec hb (fun v hv ↦ (fig1Graph_out_deg2 u a b honly v hv).symm)⟩
  have hin : ∀ v a b : Fin 12, a ≠ v → b ≠ v →
      (∀ u : Fin 12, (u, v) ∈ fig1GraphEdges → u = a ∨ u = b) → H.Adj a v ∧ H.Adj b v := by
    intro v a b ha hb honly
    refine ⟨forced_in_arc hH h2ec ha (fig1Graph_in_deg2 v a b honly),
      forced_in_arc hH h2ec hb (fun u hu ↦ (fig1Graph_in_deg2 v a b honly u hu).symm)⟩
  have ⟨h0_4, h0_9⟩ := hout 0 4 9 (by decide) (by decide) (by decide)
  have ⟨h4_0, h9_0⟩ := hin 0 4 9 (by decide) (by decide) (by decide)
  have ⟨h2_1, h2_4⟩ := hout 2 1 4 (by decide) (by decide) (by decide)
  have ⟨h1_2, h4_2⟩ := hin 2 1 4 (by decide) (by decide) (by decide)
  have ⟨h6_4, h6_5⟩ := hout 6 4 5 (by decide) (by decide) (by decide)
  have ⟨h4_6, h5_6⟩ := hin 6 4 5 (by decide) (by decide) (by decide)
  have ⟨h7_3, h7_5⟩ := hout 7 3 5 (by decide) (by decide) (by decide)
  have ⟨h3_7, h5_7⟩ := hin 7 3 5 (by decide) (by decide) (by decide)
  have ⟨h8_1, h8_9⟩ := hout 8 1 9 (by decide) (by decide) (by decide)
  have ⟨h1_8, h9_8⟩ := hin 8 1 9 (by decide) (by decide) (by decide)
  have ⟨h10_4, h10_11⟩ := hout 10 4 11 (by decide) (by decide) (by decide)
  have ⟨h4_10, h11_10⟩ := hin 10 4 11 (by decide) (by decide) (by decide)
  have ⟨h11_3, _⟩ := hout 11 3 10 (by decide) (by decide) (by decide)
  have ⟨h3_11, _⟩ := hin 11 3 10 (by decide) (by decide) (by decide)
  intro u v huv
  rw [fig1M2ECSS, digraphOfEdges_adj, fig1M2ECSSEdges] at huv
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption

/-- Figure 1(b) is an optimal solution for the M2ECSS problem on Figure 1(a). -/
theorem fig1M2ECSS_isOptimalM2ECSS : IsOptimalM2ECSS fig1Graph fig1M2ECSS := by
  refine (isOptimalM2ECSS_iff _ _).mpr ⟨fig1M2ECSS_le_fig1Graph, fig1M2ECSS_isTwoEdgeConnected,
    fun H' hH'G hH'2 ↦ arcCount_mono (fig1M2ECSS_le_of_isTwoEdgeConnected hH'G hH'2)⟩

/-- Figure 1(b) is also a minimal `2`-edge-connected spanning subgraph of Figure 1(a). -/
theorem fig1M2ECSS_isMinimalTwoEdgeConnected :
    IsMinimalTwoEdgeConnectedSubgraph fig1Graph fig1M2ECSS := by
  rw [isMinimalTwoEdgeConnectedSubgraph_iff, isMinimalKEdgeConnectedSubgraph_iff]
  refine ⟨fig1M2ECSS_le_fig1Graph,
    (isTwoEdgeConnected_iff_isKEdgeConnected_two _).mp fig1M2ECSS_isTwoEdgeConnected,
    fun e he hdel ↦ ?_⟩
  have hle := fig1M2ECSS_le_of_isTwoEdgeConnected
    ((deleteEdge_le _ e).trans fig1M2ECSS_le_fig1Graph)
    ((isTwoEdgeConnected_iff_isKEdgeConnected_two _).mpr hdel)
  exact ((deleteEdge_adj fig1M2ECSS e e.1 e.2).mp (hle he)).2 rfl

/-- Figure 1(c) is an optimal solution for the M2ESBSS problem on Figure 1(a). -/
theorem fig1M2ESBSS_isOptimalM2ESBSS : IsOptimalM2ESBSS fig1Graph fig1M2ESBSS := by
  refine (isOptimalM2ESBSS_iff _ _).mpr
    ⟨fig1M2ESBSS_le_fig1Graph, fig1M2ESBSS_isTwoEdgeStronglyBiconnected, fun H' hH'G hH'2 ↦ ?_⟩
  have hbase : fig1M2ECSS ≤ H' :=
    fig1M2ECSS_le_of_isTwoEdgeConnected hH'G hH'2.isTwoEdgeConnected
  have h59 : H'.Adj 5 9 := by
    by_contra hno
    by_cases h13 : H'.Adj 1 3
    · have hsb := hH'2.deleteEdge_isStronglyBiconnected (e := (1, 3)) h13
      exact not_isBiconnected_of_no_cross ((deleteEdge_le _ _).trans hH'G)
        (fun h ↦ hno ((deleteEdge_adj _ _ _ _).mp h).1)
        (fun h ↦ ((deleteEdge_adj _ _ _ _).mp h).2 rfl) hsb.isBiconnected
    · exact not_isBiconnected_of_no_cross hH'G hno h13 hH'2.isStronglyBiconnected.isBiconnected
  have h13 : H'.Adj 1 3 := by
    by_contra hno
    have hsb := hH'2.deleteEdge_isStronglyBiconnected (e := (5, 9)) h59
    exact not_isBiconnected_of_no_cross ((deleteEdge_le _ _).trans hH'G)
      (fun h ↦ ((deleteEdge_adj _ _ _ _).mp h).2 rfl)
      (fun h ↦ hno ((deleteEdge_adj _ _ _ _).mp h).1) hsb.isBiconnected
  have hle : fig1M2ESBSS ≤ H' := by
    intro u v huv
    rw [fig1M2ESBSS, digraphOfEdges_adj, fig1M2ESBSSEdges] at huv
    rcases List.mem_cons.mp huv with h1 | hrest
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact h59
    · rcases List.mem_cons.mp hrest with h2 | hbase'
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact h13
      · exact hbase ((digraphOfEdges_adj _ _ _).mpr hbase')
  exact arcCount_mono hle

/-- **Section 1 separation claim (`main.tex:71`, Figure 1)**: There exists a `2`-edge-strongly
biconnected directed graph `G` and an optimal solution `H` for the M2ECSS problem on `G` such that
`H` is not a feasible (`2`-edge-strongly biconnected) solution for the M2ESBSS problem. -/
theorem exists_optimalM2ECSS_not_isTwoEdgeStronglyBiconnected :
    ∃ (G H : Digraph (Fin 12)),
      IsTwoEdgeStronglyBiconnected G ∧
      IsOptimalM2ECSS G H ∧
      ¬ IsTwoEdgeStronglyBiconnected H :=
  ⟨fig1Graph, fig1M2ECSS,
    fig1Graph_isTwoEdgeStronglyBiconnected,
    fig1M2ECSS_isOptimalM2ECSS,
    fig1M2ECSS_not_isTwoEdgeStronglyBiconnected⟩

/-! ### Joint Non-Vacuity Witnesses for Headline Definitions and Theorems -/

/-- `(5, 9)` (label `(6, 10)`) is a genuine b-bridge of the `27`-arc strongly biconnected digraph
`fig1OneCrossing`. -/
theorem fig1OneCrossing_isBBridge : IsBBridge fig1OneCrossing (5, 9) := by
  refine (isBBridge_iff _ _).mpr ⟨(addEdge_adj fig1M2ECSS (5, 9) 5 9).mpr (Or.inr rfl), ?_⟩
  have hdel : deleteEdge fig1OneCrossing (5, 9) = fig1M2ECSS := by
    ext u v
    simp only [deleteEdge_adj, fig1OneCrossing, addEdge_adj]
    constructor
    · rintro ⟨h1 | h2, hne⟩
      · exact h1
      · exact absurd h2 hne
    · intro h1
      refine ⟨Or.inl h1, fun heq ↦ ?_⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [fig1M2ECSS, digraphOfEdges_adj] at h1
      exact absurd h1 (by decide)
  rw [hdel]
  exact fig1M2ECSS_not_isStronglyBiconnected

/-- Vertices `5` and `9` do not belong to the same strongly biconnected component of Figure 1(b),
witnessing the joint hypotheses of **Lemma 2.1** (`sbcCount_addEdge_lt`) on Figure 1. -/
theorem fig1_lemma21_instantiation :
    IsStronglyBiconnected fig1Graph ∧
    fig1M2ECSS ≤ fig1Graph ∧
    IsStronglyConnected fig1M2ECSS ∧
    ¬ IsBiconnected fig1M2ECSS.toSimpleGraphInclusive ∧
    fig1Graph.Adj 5 9 ∧
    ¬ fig1M2ECSS.Adj 5 9 ∧
    (¬ ∃ B : Set (Fin 12), IsStronglyBiconnectedComponent fig1M2ECSS B ∧ 5 ∈ B ∧ 9 ∈ B) ∧
    sbcCount (addEdge fig1M2ECSS (5, 9)) < sbcCount fig1M2ECSS := by
  have hsc : IsStronglyConnected fig1M2ECSS :=
    ((isTwoEdgeConnected_iff _).mp fig1M2ECSS_isTwoEdgeConnected).1
  have hnotbc : ¬ IsBiconnected fig1M2ECSS.toSimpleGraphInclusive :=
    fun h ↦ fig1M2ECSS_not_isStronglyBiconnected ((isStronglyBiconnected_iff _).mpr ⟨hsc, h⟩)
  have h59G : fig1Graph.Adj 5 9 := (digraphOfEdges_adj _ 5 9).mpr (by decide)
  have h59not : ¬ fig1M2ECSS.Adj 5 9 := by
    rw [fig1M2ECSS, digraphOfEdges_adj]; decide
  have h13not : ¬ fig1M2ECSS.Adj 1 3 := by
    rw [fig1M2ECSS, digraphOfEdges_adj]; decide
  have hnotSame : ¬ ∃ B : Set (Fin 12),
      IsStronglyBiconnectedComponent fig1M2ECSS B ∧ 5 ∈ B ∧ 9 ∈ B := by
    rintro ⟨B, hB, h5B, h9B⟩
    have hbcB := hB.isStronglyBiconnected.isBiconnected
    have hconnB := hbcB.connected
    -- Any `4`-avoiding path in `B` stays in one side of `isLeftSide`, so `4` must separate `5`
    -- and `9` inside `B`, contradicting biconnectivity of `(fig1M2ECSS.induce B)`.
    have hpres : ∀ a b : B, (fig1M2ECSS.induce B).toSimpleGraphInclusive.Adj a b →
        a.1 ≠ 4 → b.1 ≠ 4 → isLeftSide a.1 = isLeftSide b.1 := by
      intro a b hab ha4 hb4
      by_contra hne
      rcases hab.2 with hdir | hrev
      · have hdir' : fig1M2ECSS.Adj a.1 b.1 := (Digraph.induce_adj ..).mp hdir
        rcases fig1Graph_cross_cut4 a.1 b.1 (fig1M2ECSS_le_fig1Graph hdir') ha4 hb4 hne with
          h1 | h2
        · rcases Prod.mk.inj h1 with ⟨h1a, h1b⟩
          rw [h1a, h1b] at hdir'; exact h59not hdir'
        · rcases Prod.mk.inj h2 with ⟨h2a, h2b⟩
          rw [h2a, h2b] at hdir'; exact h13not hdir'
      · have hrev' : fig1M2ECSS.Adj b.1 a.1 := (Digraph.induce_adj ..).mp hrev
        rcases fig1Graph_cross_cut4 b.1 a.1 (fig1M2ECSS_le_fig1Graph hrev') hb4 ha4
          (Ne.symm hne) with h1 | h2
        · rcases Prod.mk.inj h1 with ⟨h1a, h1b⟩
          rw [h1a, h1b] at hrev'; exact h59not hrev'
        · rcases Prod.mk.inj h2 with ⟨h2a, h2b⟩
          rw [h2a, h2b] at hrev'; exact h13not hrev'
    have h5ne4 : (5 : Fin 12) ≠ 4 := by decide
    have h9ne4 : (9 : Fin 12) ≠ 4 := by decide
    have hside59 : isLeftSide 5 ≠ isLeftSide 9 := by decide
    by_cases h4B : (4 : Fin 12) ∈ B
    · have hnotcut := hbcB.not_isCutVertex ⟨4, h4B⟩
      have hpre : ((fig1M2ECSS.induce B).toSimpleGraphInclusive.induce
          ({⟨4, h4B⟩}ᶜ : Set B)).Preconnected := by
        by_contra hnot
        exact hnotcut ((isCutVertex_iff_not_preconnected hconnB).mpr hnot)
      obtain ⟨p⟩ := hpre ⟨⟨5, h5B⟩, fun h ↦ h5ne4 (congrArg Subtype.val h)⟩
        ⟨⟨9, h9B⟩, fun h ↦ h9ne4 (congrArg Subtype.val h)⟩
      have hwalk : ∀ {x y : ({⟨4, h4B⟩}ᶜ : Set B)},
          ((fig1M2ECSS.induce B).toSimpleGraphInclusive.induce
            ({⟨4, h4B⟩}ᶜ : Set B)).Walk x y → isLeftSide x.1.1 = isLeftSide y.1.1 := by
        intro x y q
        induction q with
        | nil => rfl
        | @cons u v _ huv _ ih =>
          rw [SimpleGraph.induce_adj] at huv
          have hu4 : u.1.1 ≠ 4 := fun h ↦ u.2 (Subtype.ext h)
          have hv4 : v.1.1 ≠ 4 := fun h ↦ v.2 (Subtype.ext h)
          exact (hpres u.1 v.1 huv hu4 hv4).trans ih
      exact hside59 (hwalk p)
    · obtain ⟨p⟩ := hconnB ⟨5, h5B⟩ ⟨9, h9B⟩
      have hwalk : ∀ {x y : B},
          (fig1M2ECSS.induce B).toSimpleGraphInclusive.Walk x y →
          isLeftSide x.1 = isLeftSide y.1 := by
        intro x y q
        induction q with
        | nil => rfl
        | @cons u v _ huv _ ih =>
          have hu4 : u.1 ≠ 4 := fun h ↦ h4B (h ▸ u.2)
          have hv4 : v.1 ≠ 4 := fun h ↦ h4B (h ▸ v.2)
          exact (hpres u v huv hu4 hv4).trans ih
      exact hside59 (hwalk p)
  exact ⟨fig1Graph_isTwoEdgeStronglyBiconnected.isStronglyBiconnected,
    fig1M2ECSS_le_fig1Graph, hsc, hnotbc, h59G, h59not, hnotSame,
    sbcCount_addEdge_lt hsc hnotSame⟩

/-- Concrete computable `GraphRep` for Figure 1(a). -/
def fig1GraphRep : GraphRep fig1Graph where
  adj u := (List.finRange 12).filter fun v ↦ decide ((u, v) ∈ fig1GraphEdges)
  edges := fig1GraphEdges
  adj_spec u v := by
    simp [fig1Graph, digraphOfEdges_adj]
  adj_nodup u := (List.nodup_finRange 12).filter _
  edges_nodup := fig1GraphEdges_nodup
  edges_spec e := by
    simp [fig1Graph, digraphOfEdges_adj]

/-- End-to-end joint instantiation of **Lemma 2.3**, **Lemma 2.4**, **Theorem 2.5**, and
**Theorem 2.6** on the 12-vertex Figure 1(a) digraph (`fig1Graph`). -/
theorem fig1_algo22_instantiation :
    let G_out := digraphOfEdges (algo22M fig1GraphRep).ret
    G_out ≤ fig1Graph ∧
    IsTwoEdgeStronglyBiconnected G_out ∧
    (∃ H G_mid : Digraph (Fin 12),
      Algo22Trace fig1Graph H G_mid G_out ∧
      arcCount G_out ≤ bBridgeCount H * 11 + 60 ∧
      (arcCount G_out : ℝ) / (arcCount fig1M2ESBSS : ℝ) ≤ (5 + (bBridgeCount H : ℝ)) / 2) ∧
    2 * 12 ≤ arcCount fig1M2ESBSS := by
  obtain ⟨_, H, G_mid, htrace⟩ := algo22M_trace fig1GraphRep fig1Graph_isTwoEdgeStronglyBiconnected
  have hbound := htrace.arcCount_le_bBridgeCount fig1Graph_isTwoEdgeStronglyBiconnected
  have hreal := htrace.approx_factor_real fig1Graph_isTwoEdgeStronglyBiconnected
    fig1M2ESBSS_isOptimalM2ESBSS
  have hlow := two_mul_card_le_arcCount_of_isOptimalM2ESBSS fig1M2ESBSS_isOptimalM2ESBSS
  rw [Fintype.card_fin] at hbound hlow
  exact ⟨htrace.output_le, htrace.output_isTwoEdgeStronglyBiconnected
    fig1Graph_isTwoEdgeStronglyBiconnected, ⟨H, G_mid, htrace, hbound, hreal⟩, hlow⟩

end

end Papers.arxiv_2207_03401
