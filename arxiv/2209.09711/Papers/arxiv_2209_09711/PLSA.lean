module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Chang Yeh, "Development of a Parallel
   BAT and Its Applications in Binary-state Network Reliability Problems", arXiv:2209.09711,
   https://arxiv.org/abs/2209.09711. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2209_09711.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Card

/-!
# Path-Based Layered-Search Algorithm (PLSA) (`arXiv:2209.09711`, §3.2)

This module formalizes the Path-Based Layered-Search Algorithm (PLSA) used in Section 3.2 of
Wei-Chang Yeh, *Development of a Parallel BAT and Its Applications in Binary-state Network
Reliability Problems* (`arXiv:2209.09711`) to test source-to-sink connectivity in the active
subgraph $G(X)$.

Both the literal non-deduplicated layer recurrence $L_l$ (STEP P0–P1) and the visited-deduplicated
layered-search algorithm (which guarantees disjoint non-empty layers and termination in at most
$n = |V|$ layers) are formalized and connected via `Cslib`'s `Relation.RelatesInSteps` and
`Relation.RelatesWithinSteps`.

## Main definitions

* `Papers.arxiv_2209_09711.rawLayer`: literal STEP P0–P1 reachability layer $L_{k+1}$ without
  visited-set filtering.
* `Papers.arxiv_2209_09711.plsaVisited`, `Papers.arxiv_2209_09711.plsaFrontier`: visited-set
  deduplicated PLSA cumulative visited set and exact distance-$k$ layer $F_k$.
* `Papers.arxiv_2209_09711.plsaRun`, `Papers.arxiv_2209_09711.plsaConnected`,
  `Papers.arxiv_2209_09711.plsaLayerCount`: executable PLSA procedure returning connectivity
  and the exact number of layers processed.
* `Papers.arxiv_2209_09711.plsaArcChecks`: total number of active-arc inspections across all
  PLSA layers of a binary-state network.

## Main results

* `mem_rawLayer_iff_relatesInSteps`, `reachable_iff_exists_mem_rawLayer`: raw layer membership
  equals `Relation.RelatesInSteps`, and reachability holds iff the target appears in some raw
  layer $k < |V|$.
* `plsaFrontier_pairwiseDisjoint`, `mem_plsaVisited_iff_relatesWithinSteps`,
  `plsaFrontier_card_eq_empty`: PLSA layers are pairwise disjoint, capture exact
  `Relation.RelatesWithinSteps`, and terminate with an empty layer by depth $|V|$.
* `plsaConnected_eq_true_iff`, `plsaLayerCount_le_card`, `sum_card_plsaFrontier_le_card`,
  `plsaArcChecks_le`: soundness, completeness, $L \le |V|$ layer bound, $|V|$ total expanded
  vertices bound, and $m$ total arc-inspection bound.
-/

public section

namespace Papers.arxiv_2209_09711

open Cslib

section RawLayers

variable {V : Type*} [Fintype V]

/-! ### Raw Layers (Literal STEP P0–P1) -/

/-- Literal STEP P0–P1 layer $L_{k+1}$ (0-indexed: `rawLayer G s 0 = {s}`), collecting all
vertices reachable from `s` in exactly `k` directed steps without visited-set filtering. -/
def rawLayer (G : Digraph V) [DecidableRel G.Adj] (s : V) : ℕ → Finset V
  | 0 => {s}
  | k + 1 => Finset.univ.filter fun v ↦ ∃ u ∈ rawLayer G s k, G.Adj u v

/-- Base layer $L_1$ is `{s}`. -/
@[simp]
theorem rawLayer_zero (G : Digraph V) [DecidableRel G.Adj] (s : V) :
    rawLayer G s 0 = {s} := by
  simp only [rawLayer]

/-- Membership in the `(k + 1)`-st raw layer. -/
theorem mem_rawLayer_succ (G : Digraph V) [DecidableRel G.Adj] (s v : V) (k : ℕ) :
    v ∈ rawLayer G s (k + 1) ↔ ∃ u ∈ rawLayer G s k, G.Adj u v := by
  simp only [rawLayer, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Raw layer `k` consists exactly of the vertices related to `s` in `k` directed steps. -/
theorem mem_rawLayer_iff_relatesInSteps (G : Digraph V) [DecidableRel G.Adj] (s v : V) :
    ∀ k : ℕ, v ∈ rawLayer G s k ↔ Relation.RelatesInSteps G.Adj s v k
  | 0 => by
    simp only [rawLayer_zero, Finset.mem_singleton, Relation.RelatesInSteps.zero_iff, eq_comm]
  | k + 1 => by
    rw [mem_rawLayer_succ, Relation.RelatesInSteps.succ_iff]
    constructor
    · rintro ⟨u, hu, huv⟩
      exact ⟨u, (mem_rawLayer_iff_relatesInSteps G s u k).mp hu, huv⟩
    · rintro ⟨u, hu, huv⟩
      exact ⟨u, (mem_rawLayer_iff_relatesInSteps G s u k).mpr hu, huv⟩

/-- Directed reachability from `s` to `t` holds if and only if `t` appears in some raw layer
at depth strictly less than `Fintype.card V`. -/
theorem reachable_iff_exists_mem_rawLayer (G : Digraph V) [DecidableRel G.Adj] (s t : V) :
    Relation.ReflTransGen G.Adj s t ↔ ∃ k < Fintype.card V, t ∈ rawLayer G s k := by
  constructor
  · intro h
    obtain ⟨k, hk_steps, hk_lt⟩ := Relation.ReflTransGen.relatesInSteps_lt_encard h
    have hcard_le : {x : V | Relation.ReflTransGen G.Adj s x}.encard ≤ (Fintype.card V : ℕ∞) := by
      calc
        {x : V | Relation.ReflTransGen G.Adj s x}.encard ≤ (Set.univ : Set V).encard :=
          Set.encard_le_encard (Set.subset_univ _)
        _ = (Fintype.card V : ℕ∞) := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
    have hk_nat : k < Fintype.card V := by
      have hlt : (k : ℕ∞) < (Fintype.card V : ℕ∞) := lt_of_lt_of_le hk_lt hcard_le
      exact_mod_cast hlt
    exact ⟨k, hk_nat, (mem_rawLayer_iff_relatesInSteps G s t k).mpr hk_steps⟩
  · rintro ⟨k, -, hk⟩
    exact ((mem_rawLayer_iff_relatesInSteps G s t k).mp hk).reflTransGen

end RawLayers

section DigraphPLSA

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Deduplicated PLSA Layers and Termination Bound ($L \le n$) -/

/-- One visited-deduplicated PLSA layer expansion: given `(visited, frontier)`, computes
`(visited ∪ next, next)` where `next` contains all unvisited out-neighbors of `frontier`. -/
def plsaState (G : Digraph V) [DecidableRel G.Adj] (s : V) : ℕ → Finset V × Finset V
  | 0 => ({s}, {s})
  | k + 1 =>
    let p := plsaState G s k
    let next := Finset.univ.filter fun v ↦ v ∉ p.1 ∧ ∃ u ∈ p.2, G.Adj u v
    (p.1 ∪ next, next)

/-- Cumulative set of vertices discovered by PLSA through layer `k`. -/
def plsaVisited (G : Digraph V) [DecidableRel G.Adj] (s : V) (k : ℕ) : Finset V :=
  (plsaState G s k).1

/-- The `k`-th deduplicated PLSA layer (frontier `F_k`, 0-indexed so `F_0 = {s}`). -/
def plsaFrontier (G : Digraph V) [DecidableRel G.Adj] (s : V) (k : ℕ) : Finset V :=
  (plsaState G s k).2

/-- Base visited set at layer `0` is `{s}`. -/
@[simp]
theorem plsaVisited_zero (G : Digraph V) [DecidableRel G.Adj] (s : V) :
    plsaVisited G s 0 = {s} := by
  simp only [plsaVisited, plsaState]

/-- Base frontier at layer `0` is `{s}`. -/
@[simp]
theorem plsaFrontier_zero (G : Digraph V) [DecidableRel G.Adj] (s : V) :
    plsaFrontier G s 0 = {s} := by
  simp only [plsaFrontier, plsaState]

/-- Recurrence for the `(k + 1)`-st PLSA frontier. -/
theorem plsaFrontier_succ (G : Digraph V) [DecidableRel G.Adj] (s : V) (k : ℕ) :
    plsaFrontier G s (k + 1) =
      Finset.univ.filter fun v ↦ v ∉ plsaVisited G s k ∧ ∃ u ∈ plsaFrontier G s k, G.Adj u v := by
  ext v
  rw [Finset.mem_filter]
  simp only [plsaFrontier, plsaState, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- Recurrence for the `(k + 1)`-st cumulative visited set. -/
theorem plsaVisited_succ (G : Digraph V) [DecidableRel G.Adj] (s : V) (k : ℕ) :
    plsaVisited G s (k + 1) = plsaVisited G s k ∪ plsaFrontier G s (k + 1) := by
  simp only [plsaVisited, plsaFrontier, plsaState]

/-- Every vertex in the `k`-th frontier is in the `k`-th visited set. -/
theorem plsaFrontier_subset_plsaVisited (G : Digraph V) [DecidableRel G.Adj] (s : V) :
    ∀ k : ℕ, plsaFrontier G s k ⊆ plsaVisited G s k
  | 0 => by simp only [plsaFrontier_zero, plsaVisited_zero, Finset.Subset.refl]
  | k + 1 => by
    rw [plsaVisited_succ]
    exact Finset.subset_union_right

/-- The `(k + 1)`-st frontier is disjoint from the `k`-th visited set. -/
theorem disjoint_plsaFrontier_succ_plsaVisited (G : Digraph V) [DecidableRel G.Adj] (s : V)
    (k : ℕ) :
    Disjoint (plsaFrontier G s (k + 1)) (plsaVisited G s k) := by
  rw [Finset.disjoint_left]
  intro v hv
  rw [plsaFrontier_succ, Finset.mem_filter] at hv
  exact hv.2.1

/-- The cumulative visited sets are monotone in the layer index. -/
theorem plsaVisited_mono (G : Digraph V) [DecidableRel G.Adj] (s : V) :
    Monotone (plsaVisited G s) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [plsaVisited_succ]
  exact Finset.subset_union_left

/-- Any later PLSA frontier is disjoint from every earlier visited set. -/
theorem disjoint_plsaFrontier_plsaVisited_of_lt (G : Digraph V) [DecidableRel G.Adj] (s : V)
    {i j : ℕ} (hij : i < j) :
    Disjoint (plsaFrontier G s j) (plsaVisited G s i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have hsub : plsaVisited G s i ⊆ plsaVisited G s (i + d) :=
    plsaVisited_mono G s (Nat.le_add_right i d)
  have hstep : i + d + 1 = i + d + 1 := rfl
  rw [show i + d + 1 = (i + d) + 1 from hstep]
  exact (disjoint_plsaFrontier_succ_plsaVisited G s (i + d)).mono_right hsub

/-- Distinct PLSA layers are pairwise disjoint: each vertex appears in at most one layer. -/
theorem plsaFrontier_pairwiseDisjoint (G : Digraph V) [DecidableRel G.Adj] (s : V) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (plsaFrontier G s) := by
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ((disjoint_plsaFrontier_plsaVisited_of_lt G s hlt).mono_right
      (plsaFrontier_subset_plsaVisited G s i)).symm
  · exact (disjoint_plsaFrontier_plsaVisited_of_lt G s hgt).mono_right
      (plsaFrontier_subset_plsaVisited G s j)

/-- The cumulative visited set through layer `k` is the disjoint union of layers `0, …, k`. -/
theorem plsaVisited_eq_biUnion_plsaFrontier (G : Digraph V) [DecidableRel G.Adj] (s : V) :
    ∀ k : ℕ, plsaVisited G s k = (Finset.range (k + 1)).biUnion (plsaFrontier G s)
  | 0 => by
    simp only [zero_add, Finset.range_one, Finset.singleton_biUnion, plsaVisited_zero,
      plsaFrontier_zero]
  | k + 1 => by
    rw [plsaVisited_succ, plsaVisited_eq_biUnion_plsaFrontier G s k,
      Finset.range_add_one (n := k + 1), Finset.biUnion_insert, Finset.union_comm]

/-- The total number of vertices expanded across any prefix of PLSA layers is at most `|V|`. -/
theorem sum_card_plsaFrontier_le_card (G : Digraph V) [DecidableRel G.Adj] (s : V) (k : ℕ) :
    ∑ j ∈ Finset.range k, (plsaFrontier G s j).card ≤ Fintype.card V := by
  have hdisj : Set.PairwiseDisjoint (Finset.range k : Set ℕ) (plsaFrontier G s) :=
    (plsaFrontier_pairwiseDisjoint G s).subset (Set.subset_univ _)
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_univ _

/-- The `(k + 1)`-st visited set minus the `k`-th visited set is precisely the `(k + 1)`-st
frontier. -/
theorem plsaVisited_sdiff_eq_plsaFrontier (G : Digraph V) [DecidableRel G.Adj] (s : V) (k : ℕ) :
    plsaVisited G s (k + 1) \ plsaVisited G s k = plsaFrontier G s (k + 1) := by
  rw [plsaVisited_succ, Finset.union_sdiff_cancel_left
    (disjoint_plsaFrontier_succ_plsaVisited G s k).symm]

/-- Cumulative visited set `plsaVisited G s k` consists exactly of the vertices reachable from
`s` in at most `k` steps (`Relation.RelatesWithinSteps`). -/
theorem mem_plsaVisited_iff_relatesWithinSteps (G : Digraph V) [DecidableRel G.Adj] (s : V) :
    ∀ (k : ℕ) (v : V), v ∈ plsaVisited G s k ↔ Relation.RelatesWithinSteps G.Adj s v k
  | 0, v => by
    simp only [plsaVisited_zero, Finset.mem_singleton, Relation.RelatesWithinSteps.zero_iff,
      eq_comm]
  | k + 1, v => by
    constructor
    · intro hv
      rw [plsaVisited_succ, Finset.mem_union] at hv
      rcases hv with hv_old | hv_new
      · exact ((mem_plsaVisited_iff_relatesWithinSteps G s k v).mp hv_old).mono (Nat.le_succ k)
      · rw [plsaFrontier_succ, Finset.mem_filter] at hv_new
        obtain ⟨u, hu_fr, huv⟩ := hv_new.2.2
        have hu_vis : u ∈ plsaVisited G s k := plsaFrontier_subset_plsaVisited G s k hu_fr
        have hu_rel := (mem_plsaVisited_iff_relatesWithinSteps G s k u).mp hu_vis
        exact hu_rel.trans (Relation.RelatesWithinSteps.single huv)
    · rintro ⟨m, hm_le, hm_steps⟩
      by_cases hmk : m ≤ k
      · rw [plsaVisited_succ, Finset.mem_union]
        exact Or.inl ((mem_plsaVisited_iff_relatesWithinSteps G s k v).mpr ⟨m, hmk, hm_steps⟩)
      · have hm_eq : m = k + 1 := by omega
        subst hm_eq
        obtain ⟨u, hu_steps, huv⟩ := Relation.RelatesInSteps.succ hm_steps
        by_cases hv_old : v ∈ plsaVisited G s k
        · rw [plsaVisited_succ, Finset.mem_union]
          exact Or.inl hv_old
        · cases k with
          | zero =>
            have hus : s = u := Relation.RelatesInSteps.zero hu_steps
            subst hus
            rw [plsaVisited_succ, Finset.mem_union]
            refine Or.inr ?_
            rw [plsaFrontier_succ, Finset.mem_filter]
            exact ⟨Finset.mem_univ v, hv_old, s, by simp only [plsaFrontier_zero,
              Finset.mem_singleton], huv⟩
          | succ j =>
            by_cases hu_prev : u ∈ plsaVisited G s j
            · have hu_within := (mem_plsaVisited_iff_relatesWithinSteps G s j u).mp hu_prev
              have hv_within := hu_within.trans (Relation.RelatesWithinSteps.single huv)
              exact False.elim (hv_old ((mem_plsaVisited_iff_relatesWithinSteps G s (j + 1) v).mpr
                hv_within))
            · have hu_cur : u ∈ plsaVisited G s (j + 1) :=
                (mem_plsaVisited_iff_relatesWithinSteps G s (j + 1) u).mpr
                  ⟨j + 1, le_rfl, hu_steps⟩
              have hu_fr : u ∈ plsaFrontier G s (j + 1) := by
                rw [← plsaVisited_sdiff_eq_plsaFrontier]
                exact Finset.mem_sdiff.mpr ⟨hu_cur, hu_prev⟩
              rw [plsaVisited_succ, Finset.mem_union]
              refine Or.inr ?_
              rw [plsaFrontier_succ, Finset.mem_filter]
              exact ⟨Finset.mem_univ v, hv_old, u, hu_fr, huv⟩

/-- Once a PLSA layer is empty, all subsequent layers remain empty. -/
theorem plsaFrontier_empty_imp_succ_empty (G : Digraph V) [DecidableRel G.Adj] (s : V) {k : ℕ}
    (hk : plsaFrontier G s k = ∅) :
    plsaFrontier G s (k + 1) = ∅ := by
  ext v
  simp only [plsaFrontier_succ, hk, Finset.notMem_empty, false_and, exists_false, and_false,
    Finset.mem_filter, Finset.mem_univ]

/-- Once a PLSA layer is empty, every later layer `k + j` is also empty. -/
theorem plsaFrontier_empty_add (G : Digraph V) [DecidableRel G.Adj] (s : V) {k : ℕ}
    (hk : plsaFrontier G s k = ∅) :
    ∀ j : ℕ, plsaFrontier G s (k + j) = ∅
  | 0 => hk
  | j + 1 => by
    rw [← Nat.add_assoc]
    exact plsaFrontier_empty_imp_succ_empty G s (plsaFrontier_empty_add G s hk j)

/-- If the `k`-th PLSA frontier is nonempty, at least `k + 1` vertices have been visited. -/
theorem card_plsaVisited_ge_of_frontier_nonempty (G : Digraph V) [DecidableRel G.Adj] (s : V) :
    ∀ k : ℕ, (plsaFrontier G s k).Nonempty → k + 1 ≤ (plsaVisited G s k).card
  | 0, _ => by simp only [plsaVisited_zero, Finset.card_singleton, le_refl]
  | k + 1, hne => by
    have hprev_ne : (plsaFrontier G s k).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hnext := plsaFrontier_empty_imp_succ_empty G s hempty
      rw [hnext] at hne
      exact Finset.not_nonempty_empty hne
    have ih := card_plsaVisited_ge_of_frontier_nonempty G s k hprev_ne
    have hcard : (plsaVisited G s (k + 1)).card =
        (plsaVisited G s k).card + (plsaFrontier G s (k + 1)).card := by
      rw [plsaVisited_succ, Finset.card_union_of_disjoint
        (disjoint_plsaFrontier_succ_plsaVisited G s k).symm]
    have hpos : 1 ≤ (plsaFrontier G s (k + 1)).card := Finset.card_pos.mpr hne
    omega

/-- Section 3.2 termination bound ($L \le n$): layer `Fintype.card V` is always empty because each
non-empty layer contributes at least one new vertex. -/
theorem plsaFrontier_card_eq_empty (G : Digraph V) [DecidableRel G.Adj] (s : V) :
    plsaFrontier G s (Fintype.card V) = ∅ := by
  by_contra hne
  have hge := card_plsaVisited_ge_of_frontier_nonempty G s (Fintype.card V)
    (Finset.nonempty_iff_ne_empty.mpr hne)
  have hle : (plsaVisited G s (Fintype.card V)).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

/-! ### Executable PLSA Loop (STEP P0–P4) -/

/-- Bounded PLSA execution loop corresponding to STEP P1–P4 with visited deduplication. Returns
`(isConnected, layersProcessed)`. -/
def plsaLoop (G : Digraph V) [DecidableRel G.Adj] (t : V) :
    ℕ → Finset V → Finset V → Bool × ℕ
  | 0, _, fr => (decide (t ∈ fr), 0)
  | fuel + 1, vis, fr =>
    if t ∈ fr then
      (true, 1)
    else
      let next := Finset.univ.filter fun v ↦ v ∉ vis ∧ ∃ u ∈ fr, G.Adj u v
      if next = ∅ then
        (false, 1)
      else
        let res := plsaLoop G t fuel (vis ∪ next) next
        (res.1, res.2 + 1)

/-- Execute PLSA on `G` from source `s` to sink `t`, returning `(isConnected, layersProcessed)`. -/
def plsaRun (G : Digraph V) [DecidableRel G.Adj] (s t : V) : Bool × ℕ :=
  plsaLoop G t (Fintype.card V) {s} {s}

/-- Boolean connectivity decision produced by PLSA. -/
def plsaConnected (G : Digraph V) [DecidableRel G.Adj] (s t : V) : Bool :=
  (plsaRun G s t).1

/-- Number of layers processed by PLSA before halting. -/
def plsaLayerCount (G : Digraph V) [DecidableRel G.Adj] (s t : V) : ℕ :=
  (plsaRun G s t).2

private theorem plsaLoop_snd_le (G : Digraph V) [DecidableRel G.Adj] (t : V) :
    ∀ (fuel : ℕ) (vis fr : Finset V), (plsaLoop G t fuel vis fr).2 ≤ fuel
  | 0, _, _ => le_rfl
  | fuel + 1, vis, fr => by
    simp only [plsaLoop]
    split_ifs
    · omega
    · omega
    · have ih := plsaLoop_snd_le G t fuel
        (vis ∪ Finset.univ.filter fun v ↦ v ∉ vis ∧ ∃ u ∈ fr, G.Adj u v)
        (Finset.univ.filter fun v ↦ v ∉ vis ∧ ∃ u ∈ fr, G.Adj u v)
      omega

/-- Section 3.2 layer bound ($L \le n$): PLSA halts in at most `Fintype.card V` layers. -/
theorem plsaLayerCount_le_card (G : Digraph V) [DecidableRel G.Adj] (s t : V) :
    plsaLayerCount G s t ≤ Fintype.card V :=
  plsaLoop_snd_le G t (Fintype.card V) {s} {s}

private theorem plsaLoop_fst_eq_true_iff (G : Digraph V) [DecidableRel G.Adj] (s t : V) :
    ∀ (fuel k : ℕ),
      (plsaLoop G t fuel (plsaVisited G s k) (plsaFrontier G s k)).1 = true ↔
        ∃ j ≤ fuel, t ∈ plsaFrontier G s (k + j)
  | 0, k => by
    simp only [plsaLoop, decide_eq_true_eq, Nat.le_zero, exists_eq_left, add_zero]
  | fuel + 1, k => by
    simp only [plsaLoop]
    by_cases ht : t ∈ plsaFrontier G s k
    · simp only [ht, ↓reduceIte, true_iff]
      exact ⟨0, Nat.zero_le _, ht⟩
    · simp only [ht, ↓reduceIte]
      have hnext_eq : (Finset.univ.filter fun v ↦
          v ∉ plsaVisited G s k ∧ ∃ u ∈ plsaFrontier G s k, G.Adj u v) =
          plsaFrontier G s (k + 1) := (plsaFrontier_succ G s k).symm
      rw [hnext_eq]
      by_cases hempty : plsaFrontier G s (k + 1) = ∅
      · simp only [hempty, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
        intro j _
        cases j with
        | zero => exact ht
        | succ j' =>
          have heq : k + (j' + 1) = (k + 1) + j' := by omega
          rw [heq, plsaFrontier_empty_add G s hempty j']
          exact Finset.notMem_empty t
      · simp only [hempty, ↓reduceIte, ← plsaVisited_succ]
        rw [plsaLoop_fst_eq_true_iff G s t fuel (k + 1)]
        constructor
        · rintro ⟨j', hj', hmem⟩
          exact ⟨j' + 1, Nat.succ_le_succ hj', by rwa [show k + (j' + 1) = k + 1 + j' by omega]⟩
        · rintro ⟨j, hj, hmem⟩
          cases j with
          | zero => exact False.elim (ht hmem)
          | succ j' =>
            exact ⟨j', Nat.le_of_succ_le_succ hj,
              by rwa [show k + 1 + j' = k + (j' + 1) by omega]⟩

/-- Soundness and completeness of PLSA (Section 3.2): `plsaConnected G s t = true` if and only if
`t` is reachable from `s` by a directed path in `G`. -/
theorem plsaConnected_eq_true_iff (G : Digraph V) [DecidableRel G.Adj] (s t : V) :
    plsaConnected G s t = true ↔ Relation.ReflTransGen G.Adj s t := by
  have h0 : plsaRun G s t =
      plsaLoop G t (Fintype.card V) (plsaVisited G s 0) (plsaFrontier G s 0) := by
    simp only [plsaRun, plsaVisited_zero, plsaFrontier_zero]
  rw [plsaConnected, h0, plsaLoop_fst_eq_true_iff G s t (Fintype.card V) 0]
  have hbi : (∃ j ≤ Fintype.card V, t ∈ plsaFrontier G s (0 + j)) ↔
      t ∈ plsaVisited G s (Fintype.card V) := by
    rw [plsaVisited_eq_biUnion_plsaFrontier, Finset.mem_biUnion]
    constructor
    · rintro ⟨j, hj, hmem⟩
      exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), by simpa only [zero_add] using hmem⟩
    · rintro ⟨j, hj, hmem⟩
      exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), by simpa only [zero_add] using hmem⟩
  rw [hbi, mem_plsaVisited_iff_relatesWithinSteps]
  constructor
  · rintro ⟨m, -, hm⟩
    exact hm.reflTransGen
  · intro hreach
    obtain ⟨k, hk_lt, hk_mem⟩ := (reachable_iff_exists_mem_rawLayer G s t).mp hreach
    exact ⟨k, Nat.le_of_lt hk_lt, (mem_rawLayer_iff_relatesInSteps G s t k).mp hk_mem⟩

/-! ### Network Bridges and Arc-Inspection Bound -/

/-- Total number of active arcs inspected across all `Fintype.card V` PLSA layers of `N.subgraph X`
(counting each active arc whose tail enters a frontier). -/
def plsaArcChecks {m : ℕ} (N : BinaryStateNetwork V m) (X : BitString m) : ℕ :=
  ∑ l ∈ Finset.range (Fintype.card V),
    (Finset.univ.filter fun k : Fin m ↦
      X k = true ∧ (N.arc k).1 ∈ plsaFrontier (N.subgraph X) N.source l).card

/-- Because PLSA layers are pairwise disjoint, each arc's tail appears in at most one layer, so
the total number of arc inspections across an entire PLSA run is at most `m`. -/
theorem plsaArcChecks_le {m : ℕ} (N : BinaryStateNetwork V m) (X : BitString m) :
    plsaArcChecks N X ≤ m := by
  let S (l : ℕ) : Finset (Fin m) :=
    Finset.univ.filter fun k : Fin m ↦
      X k = true ∧ (N.arc k).1 ∈ plsaFrontier (N.subgraph X) N.source l
  have hdisj : Set.PairwiseDisjoint (Finset.range (Fintype.card V) : Set ℕ) S := by
    intro i _ j _ hij
    change Disjoint (S i) (S j)
    rw [Finset.disjoint_left]
    intro k hki hkj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hki hkj
    have hfront := plsaFrontier_pairwiseDisjoint (N.subgraph X) N.source
      (Set.mem_univ i) (Set.mem_univ j) hij
    exact Finset.disjoint_left.mp hfront hki.2 hkj.2
  change ∑ l ∈ Finset.range (Fintype.card V), (S l).card ≤ m
  rw [← Finset.card_biUnion hdisj]
  calc
    ((Finset.range (Fintype.card V)).biUnion S).card ≤ Fintype.card (Fin m) :=
      Finset.card_le_univ _
    _ = m := Fintype.card_fin m

/-- PLSA decides directed network connectivity `N.IsConnected X`. -/
theorem plsaConnected_network_iff {m : ℕ} (N : BinaryStateNetwork V m) (X : BitString m) :
    plsaConnected (N.subgraph X) N.source N.sink = true ↔ N.IsConnected X := by
  rw [plsaConnected_eq_true_iff, N.isConnected_iff_reflTransGen]

/-- Computable `DecidablePred` instance for `N.IsConnected` backed by PLSA. -/
instance instDecidablePredIsConnected {m : ℕ} (N : BinaryStateNetwork V m) :
    DecidablePred N.IsConnected :=
  fun X ↦ decidable_of_iff (plsaConnected (N.subgraph X) N.source N.sink = true)
    (plsaConnected_network_iff N X)

/-- PLSA on `U.subgraphDigraph X` decides undirected network connectivity `U.IsConnected X`. -/
theorem plsaConnected_undirected_iff {m : ℕ} (U : UndirectedBinaryStateNetwork V m)
    (X : BitString m) :
    plsaConnected (U.subgraphDigraph X) U.source U.sink = true ↔ U.IsConnected X := by
  rw [plsaConnected_eq_true_iff, U.isConnected_iff_digraphReachable]

/-- Computable `DecidablePred` instance for `U.IsConnected` backed by PLSA. -/
instance instDecidablePredUndirectedIsConnected {m : ℕ} (U : UndirectedBinaryStateNetwork V m) :
    DecidablePred U.IsConnected :=
  fun X ↦ decidable_of_iff (plsaConnected (U.subgraphDigraph X) U.source U.sink = true)
    (plsaConnected_undirected_iff U X)

end DigraphPLSA

end Papers.arxiv_2209_09711
