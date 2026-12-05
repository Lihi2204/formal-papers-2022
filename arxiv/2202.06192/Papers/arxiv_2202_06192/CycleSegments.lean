module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingjuan Shi, Songling Shan, "A note on
   hamiltonian cycles in $4$-tough $(P_2\cup kP_1)$-free graphs", arXiv:2202.06192,
   https://arxiv.org/abs/2202.06192. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06192.Defs

import TauCeti.Combinatorics.SimpleGraph.NeighborChoice
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Oriented Cycle Segments and Longer-Cycle Detour Surgeries (`arXiv:2202.06192`, Section 2)

This module formalizes the oriented-cycle segment calculus ($x^+$, $x^-$, $u \oC v$, $u \iC v$, and
edge-concatenated paths $u P v x Q y$, L155–167) together with the segment-partition identities and
the three cycle-lengthening chord-detour surgeries used across Section 2 of Lingjuan Shi and
Songling Shan, *"A note on hamiltonian cycles in $4$-tough $(P_2 \cup kP_1)$-free graphs"*,
`arXiv:2202.06192v1`.

## Main declarations

* `Papers.arxiv_2202_06192.cycleIdx`, `Papers.arxiv_2202_06192.cyclePred`,
  `Papers.arxiv_2202_06192.cycDist`: canonical vertex index along a cycle, cyclic predecessor
  $x^-$, and clockwise modular step count.
* `Papers.arxiv_2202_06192.fwdSeg`, `Papers.arxiv_2202_06192.revSeg`,
  `Papers.arxiv_2202_06192.concatEdge`, `Papers.arxiv_2202_06192.fwdSegFinset`: clockwise
  segment $u \oC v$, counterclockwise segment $u \iC v$, path concatenation $u P v x Q y$, and
  opposite-segment vertex-set partition laws.
* `Papers.arxiv_2202_06192.exists_longer_cycle_of_adj_succ`,
  `Papers.arxiv_2202_06192.exists_longer_cycle_crossed`,
  `Papers.arxiv_2202_06192.exists_longer_cycle_uncrossed`: the single-chord, crossed two-chord,
  and uncrossed two-chord cycle-extension surgeries through an off-cycle vertex $x \notin V(C)$.

## Source correspondence

Corresponds to `Hamiltonian_cycles_P2kP1_021122.tex`
(`arXiv:2202.06192v1`):

* Section 2, L155–167: `cycleIdx`, `cyclePred`, `fwdSeg`, `revSeg`, `concatEdge`, `fwdSegFinset`.
* Section 2, L227–230, L284, L299, L310: `card_fwdSegFinset_add_opp`,
  `fwdSegFinset_union_succ_left`, `disjoint_fwdSegFinset_cycleSucc_partition`.
* Section 2, L260, L265, L267, L273–274, L278, L282, L293, L295, L297:
  `exists_longer_cycle_of_adj_succ`, `exists_longer_cycle_crossed`,
  `exists_longer_cycle_uncrossed`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2202_06192

open Finset Function SimpleGraph

/-! ### 1. Canonical Cyclic Index, Predecessor $x^-$, and Modular Clockwise Distance -/

/-- Canonical index in `{0, …, c.length - 1}` of a vertex `x ∈ c.support` on a cycle `c`. -/
noncomputable def cycleIdx {V : Type*} {G : SimpleGraph V} {w₀ : V} {c : G.Walk w₀ w₀}
    (hc : c.IsCycle) {x : V} (hx : x ∈ c.support) : ℕ :=
  (hc.exists_getVert_eq hx).choose

theorem cycleIdx_lt {V : Type*} {G : SimpleGraph V} {w₀ : V} {c : G.Walk w₀ w₀}
    (hc : c.IsCycle) {x : V} (hx : x ∈ c.support) : cycleIdx hc hx < c.length :=
  (hc.exists_getVert_eq hx).choose_spec.1

@[simp]
theorem getVert_cycleIdx {V : Type*} {G : SimpleGraph V} {w₀ : V} {c : G.Walk w₀ w₀}
    (hc : c.IsCycle) {x : V} (hx : x ∈ c.support) : c.getVert (cycleIdx hc hx) = x :=
  (hc.exists_getVert_eq hx).choose_spec.2

theorem cycleIdx_getVert {V : Type*} {G : SimpleGraph V} {w₀ : V} {c : G.Walk w₀ w₀}
    (hc : c.IsCycle) {i : ℕ} (hi : i < c.length) :
    cycleIdx hc (c.getVert_mem_support i) = i :=
  hc.getVert_injOn' (Nat.le_sub_one_of_lt (cycleIdx_lt hc _)) (Nat.le_sub_one_of_lt hi)
    (getVert_cycleIdx hc _)

theorem cycleIdx_eq_iff {V : Type*} {G : SimpleGraph V} {w₀ : V} {c : G.Walk w₀ w₀}
    (hc : c.IsCycle) {x y : V} (hx : x ∈ c.support) (hy : y ∈ c.support) :
    cycleIdx hc hx = cycleIdx hc hy ↔ x = y :=
  ⟨fun h ↦ by rw [← getVert_cycleIdx hc hx, ← getVert_cycleIdx hc hy, h],
    fun h ↦ by subst h; rfl⟩

theorem cycleIdx_cycleSucc {V : Type*} {G : SimpleGraph V} {w₀ : V} {c : G.Walk w₀ w₀}
    (hc : c.IsCycle) {x : V} (hx : x ∈ c.support) :
    cycleIdx hc ((hc.mem_support_cycleSucc_iff).mpr hx) = (cycleIdx hc hx + 1) % c.length := by
  have hlen := hc.three_le_length
  have hlt : (cycleIdx hc hx + 1) % c.length < c.length := Nat.mod_lt _ (by omega)
  refine hc.getVert_injOn' (Nat.le_sub_one_of_lt (cycleIdx_lt hc _)) (Nat.le_sub_one_of_lt hlt) ?_
  rw [getVert_cycleIdx, ← hc.cycleSucc_getVert (cycleIdx_lt hc hx), getVert_cycleIdx]

/-- Immediate predecessor $x^-$ of $x$ along an oriented closed walk `c`. -/
noncomputable def cyclePred {V : Type*} {G : SimpleGraph V} {w₀ : V} (c : G.Walk w₀ w₀) (x : V) :
    V := by
  classical
  exact if h : ∃ i < c.length, c.getVert i = x then
    c.getVert ((h.choose + c.length - 1) % c.length)
  else x

theorem cyclePred_def {V : Type*} {G : SimpleGraph V} {w₀ : V} (c : G.Walk w₀ w₀) (x : V) :
    cyclePred c x = (by
      classical
      exact if h : ∃ i < c.length, c.getVert i = x then
        c.getVert ((h.choose + c.length - 1) % c.length)
      else x) := by rfl

theorem cyclePred_getVert_mod {V : Type*} {G : SimpleGraph V} {w₀ : V} {c : G.Walk w₀ w₀}
    (hc : c.IsCycle) (i : ℕ) :
    cyclePred c (c.getVert (i % c.length)) = c.getVert ((i + c.length - 1) % c.length) := by
  classical
  have hlen := hc.three_le_length
  have hlt : i % c.length < c.length := Nat.mod_lt i (by omega)
  rw [cyclePred_def]
  split_ifs with h
  · obtain ⟨hj_lt, hj_eq⟩ := h.choose_spec
    have hjeq : h.choose = i % c.length :=
      hc.getVert_injOn' (Nat.le_sub_one_of_lt hj_lt) (Nat.le_sub_one_of_lt hlt) hj_eq
    rw [hjeq]
    have hmod : (i % c.length + c.length - 1) % c.length = (i + c.length - 1) % c.length := by
      have h1 : i % c.length + c.length - 1 = i % c.length + (c.length - 1) := by omega
      have h2 : i + c.length - 1 = i + (c.length - 1) := by omega
      rw [h1, h2, Nat.mod_add_mod]
    rw [hmod]
  · exact (h ⟨i % c.length, hlt, rfl⟩).elim

@[simp]
theorem cycleSucc_cyclePred {V : Type*} {G : SimpleGraph V} {w₀ : V} {c : G.Walk w₀ w₀}
    (hc : c.IsCycle) (x : V) : c.cycleSucc (cyclePred c x) = x := by
  have hlen := hc.three_le_length
  by_cases hx : x ∈ c.support
  · obtain ⟨i, hi, rfl⟩ := hc.exists_getVert_eq hx
    have hpred : cyclePred c (c.getVert i) = c.getVert ((i + c.length - 1) % c.length) := by
      simpa [Nat.mod_eq_of_lt hi] using cyclePred_getVert_mod hc i
    rw [hpred, hc.cycleSucc_getVert_mod, show i + c.length - 1 + 1 = i + c.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · classical
    have hnot : ¬ ∃ i < c.length, c.getVert i = x :=
      fun ⟨i, _, heq⟩ ↦ hx (heq ▸ c.getVert_mem_support i)
    have hpred : cyclePred c x = x := by rw [cyclePred_def]; split_ifs; rfl
    rw [hpred, Walk.cycleSucc_of_notMem hx]

@[simp]
theorem cyclePred_cycleSucc {V : Type*} {G : SimpleGraph V} {w₀ : V} {c : G.Walk w₀ w₀}
    (hc : c.IsCycle) (x : V) : cyclePred c (c.cycleSucc x) = x :=
  hc.cycleSucc_injective (by rw [cycleSucc_cyclePred hc])

/-- Clockwise modular distance from index `i < L` to index `j < L` along a cycle of length `L`. -/
def cycDist (L i j : ℕ) : ℕ :=
  (j + L - i) % L

theorem cycDist_def (L i j : ℕ) : cycDist L i j = (j + L - i) % L := by rfl

theorem cycDist_of_le {L i j : ℕ} (hle : i ≤ j) (hj : j < L) : cycDist L i j = j - i := by
  dsimp [cycDist]
  rw [show j + L - i = (j - i) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem cycDist_of_gt {L i j : ℕ} (hgt : j < i) (hi : i < L) : cycDist L i j = j + L - i := by
  dsimp [cycDist]
  exact Nat.mod_eq_of_lt (by omega)

theorem cycDist_lt {L : ℕ} (hL : 0 < L) (i j : ℕ) : cycDist L i j < L :=
  Nat.mod_lt _ hL

@[simp]
theorem cycDist_self {L i : ℕ} (hi : i ≤ L) : cycDist L i i = 0 := by
  simp [cycDist, show i + L - i = L by omega]

theorem add_cycDist_mod {L i j : ℕ} (hi : i < L) (hj : j < L) :
    (i + cycDist L i j) % L = j := by
  have h1 : (i + (j + L - i)) % L = j := by
    rw [show i + (j + L - i) = j + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  simpa [cycDist, Nat.add_mod] using h1

theorem cycDist_eq_zero_iff {L i j : ℕ} (hi : i < L) (hj : j < L) :
    cycDist L i j = 0 ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact cycDist_self hi.le⟩
  have hmod := add_cycDist_mod hi hj
  rwa [h, Nat.add_zero, Nat.mod_eq_of_lt hi] at hmod

theorem cycDist_add_cycDist_opp {L i j : ℕ} (hi : i < L) (hj : j < L) (hne : i ≠ j) :
    cycDist L i j + cycDist L j i = L := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [cycDist_of_le hij.le hj, cycDist_of_gt hij hj]; omega
  · exact (hne rfl).elim
  · rw [cycDist_of_gt hji hi, cycDist_of_le hji.le hi]; omega

/-! ### 2. Oriented Cycle Segments $u \oC v$ and $u \iC v$, Path Concatenation, and Partitions -/

/-- Clockwise oriented segment $u \oC v$ along a cycle `c` from `u ∈ c.support` to
`v ∈ c.support`. -/
noncomputable def fwdSeg {V : Type*} {G : SimpleGraph V} {w₀ : V} {c : G.Walk w₀ w₀}
    (hc : c.IsCycle) {u v : V} (hu : u ∈ c.support) (hv : v ∈ c.support) : G.Walk u v :=
  (hc.arc (cycleIdx hc hu) (cycDist c.length (cycleIdx hc hu) (cycleIdx hc hv))).copy
    (by rw [Nat.mod_eq_of_lt (cycleIdx_lt hc hu), getVert_cycleIdx])
    (by rw [add_cycDist_mod (cycleIdx_lt hc hu) (cycleIdx_lt hc hv), getVert_cycleIdx])

@[simp]
theorem fwdSeg_length {V : Type*} {G : SimpleGraph V} {w₀ : V} {c : G.Walk w₀ w₀}
    (hc : c.IsCycle) {u v : V} (hu : u ∈ c.support) (hv : v ∈ c.support) :
    (fwdSeg hc hu hv).length = cycDist c.length (cycleIdx hc hu) (cycleIdx hc hv) := by
  simp [fwdSeg]

theorem fwdSeg_isPath {V : Type*} {G : SimpleGraph V} {w₀ : V} {c : G.Walk w₀ w₀}
    (hc : c.IsCycle) {u v : V} (hu : u ∈ c.support) (hv : v ∈ c.support) :
    (fwdSeg hc hu hv).IsPath := by
  have hlen := hc.three_le_length
  exact (Walk.isPath_copy _ _ _).mpr
    (hc.arc_isPath _ _ (cycDist_lt (by omega) _ _))

theorem mem_fwdSeg_support {V : Type*} {G : SimpleGraph V} {w₀ : V} {c : G.Walk w₀ w₀}
    (hc : c.IsCycle) {u v z : V} (hu : u ∈ c.support) (hv : v ∈ c.support) :
    z ∈ (fwdSeg hc hu hv).support ↔
      ∃ j ≤ cycDist c.length (cycleIdx hc hu) (cycleIdx hc hv),
        z = c.getVert ((cycleIdx hc hu + j) % c.length) := by
  simp [fwdSeg, hc.mem_arc_support]

theorem mem_fwdSeg_support_iff_cycDist_le {V : Type*} {G : SimpleGraph V} {w₀ : V}
    {c : G.Walk w₀ w₀} (hc : c.IsCycle) {u v z : V} (hu : u ∈ c.support) (hv : v ∈ c.support)
    (hz : z ∈ c.support) :
    z ∈ (fwdSeg hc hu hv).support ↔
      cycDist c.length (cycleIdx hc hu) (cycleIdx hc hz) ≤
        cycDist c.length (cycleIdx hc hu) (cycleIdx hc hv) := by
  have hlen := hc.three_le_length
  rw [mem_fwdSeg_support]
  refine ⟨fun ⟨j, hj, hzeq⟩ ↦ ?_, fun hle ↦ ⟨cycDist c.length (cycleIdx hc hu) (cycleIdx hc hz),
    hle, ?_⟩⟩
  · have hj_lt : j < c.length := lt_of_le_of_lt hj (cycDist_lt (by omega) _ _)
    have hidx : cycleIdx hc hz = (cycleIdx hc hu + j) % c.length := by
      refine hc.getVert_injOn' (Nat.le_sub_one_of_lt (cycleIdx_lt hc hz))
        (Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))) ?_
      rw [getVert_cycleIdx, hzeq]
    have hdist : cycDist c.length (cycleIdx hc hu) ((cycleIdx hc hu + j) % c.length) = j := by
      have hlt_u := cycleIdx_lt hc hu
      by_cases hsum : cycleIdx hc hu + j < c.length
      · rw [Nat.mod_eq_of_lt hsum]
        dsimp [cycDist]
        rw [show cycleIdx hc hu + j + c.length - cycleIdx hc hu = j + c.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
      · have hmod : (cycleIdx hc hu + j) % c.length = cycleIdx hc hu + j - c.length := by
          rw [Nat.mod_eq_sub_mod (not_lt.mp hsum), Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        dsimp [cycDist]
        rw [show cycleIdx hc hu + j - c.length + c.length - cycleIdx hc hu = j by omega,
          Nat.mod_eq_of_lt hj_lt]
    rwa [hidx, hdist]
  · rw [add_cycDist_mod (cycleIdx_lt hc hu) (cycleIdx_lt hc hz), getVert_cycleIdx]

/-- Counterclockwise oriented segment $u \iC v$ along `c` from `u` to `v`. -/
noncomputable def revSeg {V : Type*} {G : SimpleGraph V} {w₀ : V} {c : G.Walk w₀ w₀}
    (hc : c.IsCycle) {u v : V} (hu : u ∈ c.support) (hv : v ∈ c.support) : G.Walk u v :=
  (fwdSeg hc hv hu).reverse

theorem revSeg_isPath {V : Type*} {G : SimpleGraph V} {w₀ : V} {c : G.Walk w₀ w₀}
    (hc : c.IsCycle) {u v : V} (hu : u ∈ c.support) (hv : v ∈ c.support) :
    (revSeg hc hu hv).IsPath :=
  (fwdSeg_isPath hc hv hu).reverse

@[simp]
theorem mem_revSeg_support {V : Type*} {G : SimpleGraph V} {w₀ : V} {c : G.Walk w₀ w₀}
    (hc : c.IsCycle) {u v z : V} (hu : u ∈ c.support) (hv : v ∈ c.support) :
    z ∈ (revSeg hc hu hv).support ↔ z ∈ (fwdSeg hc hv hu).support := by
  simp [revSeg]

/-- Path concatenation $u P v x Q y$ of `P : G.Walk u v` and `Q : G.Walk x y` across an edge
`v x ∈ E(G)`. -/
def concatEdge {V : Type*} {G : SimpleGraph V} {u v x y : V} (P : G.Walk u v) (hadj : G.Adj v x)
    (Q : G.Walk x y) : G.Walk u y :=
  P.append (Walk.cons hadj Q)

@[simp]
theorem concatEdge_length {V : Type*} {G : SimpleGraph V} {u v x y : V} (P : G.Walk u v)
    (hadj : G.Adj v x) (Q : G.Walk x y) :
    (concatEdge P hadj Q).length = P.length + 1 + Q.length := by
  simp [concatEdge]; omega

/-- Finite vertex set $V(u \oC v)$ of the clockwise segment `fwdSeg hc hu hv`. -/
noncomputable def fwdSegFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w₀ : V}
    {c : G.Walk w₀ w₀} (hc : c.IsCycle) {u v : V} (hu : u ∈ c.support) (hv : v ∈ c.support) :
    Finset V :=
  (fwdSeg hc hu hv).support.toFinset

@[simp]
theorem mem_fwdSegFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w₀ : V}
    {c : G.Walk w₀ w₀} (hc : c.IsCycle) {u v z : V} (hu : u ∈ c.support) (hv : v ∈ c.support) :
    z ∈ fwdSegFinset hc hu hv ↔ z ∈ (fwdSeg hc hu hv).support :=
  List.mem_toFinset

theorem card_fwdSegFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w₀ : V}
    {c : G.Walk w₀ w₀} (hc : c.IsCycle) {u v : V} (hu : u ∈ c.support) (hv : v ∈ c.support) :
    (fwdSegFinset hc hu hv).card =
      cycDist c.length (cycleIdx hc hu) (cycleIdx hc hv) + 1 := by
  rw [fwdSegFinset, List.toFinset_card_of_nodup (fwdSeg_isPath hc hu hv).support_nodup,
    Walk.length_support, fwdSeg_length]

theorem fwdSegFinset_subset_support {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w₀ : V}
    {c : G.Walk w₀ w₀} (hc : c.IsCycle) {u v : V} (hu : u ∈ c.support) (hv : v ∈ c.support) :
    fwdSegFinset hc hu hv ⊆ c.support.toFinset := by
  intro z hz
  rw [mem_fwdSegFinset, mem_fwdSeg_support] at hz
  obtain ⟨_, _, rfl⟩ := hz
  exact List.mem_toFinset.mpr (c.getVert_mem_support _)

/-- Opposite-segment cardinality sum: for distinct vertices $u \ne v$ on a cycle $C$,
$|V(u \oC v)| + |V(v \oC u)| = |V(C)| + 2$. -/
theorem card_fwdSegFinset_add_opp {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w₀ : V}
    {c : G.Walk w₀ w₀} (hc : c.IsCycle) {u v : V} (hu : u ∈ c.support) (hv : v ∈ c.support)
    (hne : u ≠ v) :
    (fwdSegFinset hc hu hv).card + (fwdSegFinset hc hv hu).card = c.length + 2 := by
  have hne_idx : cycleIdx hc hu ≠ cycleIdx hc hv := mt (cycleIdx_eq_iff hc hu hv).mp hne
  have hsum := cycDist_add_cycDist_opp (cycleIdx_lt hc hu) (cycleIdx_lt hc hv) hne_idx
  rw [card_fwdSegFinset, card_fwdSegFinset]
  omega

private lemma cycDist_mod_offset {L i m : ℕ} (hi : i < L) (hm : m < L) :
    cycDist L ((i + m) % L) i = (L - m) % L := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp [Nat.mod_eq_of_lt hi, cycDist_self hi.le]
  · rw [Nat.mod_eq_of_lt (by omega : L - m < L)]
    by_cases hs : i + m < L
    · dsimp [cycDist]
      rw [Nat.mod_eq_of_lt hs, show i + L - (i + m) = L - m by omega,
        Nat.mod_eq_of_lt (by omega)]
    · have hmod : (i + m) % L = i + m - L := by
        rw [Nat.mod_eq_sub_mod (not_lt.mp hs), Nat.mod_eq_of_lt (by omega)]
      dsimp [cycDist]
      rw [hmod, show i + L - (i + m - L) = (L - m) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]

/-- Cycle partition by `w ⇀ u` and `u⁺ ⇀ w`: for any vertex $u \in V(C)$ and any $w \in V(C)$
with $w \ne u^+$, $V(w \oC u) \cup V(u^+ \oC w) = V(C)$ and
$V(w \oC u) \cap V(u^+ \oC w) = \{w\}$. -/
theorem fwdSegFinset_union_succ_left {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w₀ : V}
    {c : G.Walk w₀ w₀} (hc : c.IsCycle) {w u : V} (hw : w ∈ c.support) (hu : u ∈ c.support)
    (hw_ne : w ≠ c.cycleSucc u) :
    let hu' := (hc.mem_support_cycleSucc_iff).mpr hu
    fwdSegFinset hc hw hu ∪ fwdSegFinset hc hu' hw = c.support.toFinset ∧
      fwdSegFinset hc hw hu ∩ fwdSegFinset hc hu' hw = {w} := by
  intro hu'
  have hlen := hc.three_le_length
  let iw := cycleIdx hc hw
  have hiw : iw < c.length := cycleIdx_lt hc hw
  let d := cycDist c.length iw (cycleIdx hc hu)
  have hd_lt_L : d < c.length := cycDist_lt (by omega) iw (cycleIdx hc hu)
  have hd_mod : (iw + d) % c.length = cycleIdx hc hu := add_cycDist_mod hiw (cycleIdx_lt hc hu)
  have hiu' : cycleIdx hc hu' = (iw + (d + 1)) % c.length := by
    rw [cycleIdx_cycleSucc hc hu, ← hd_mod, Nat.mod_add_mod, Nat.add_assoc]
  have hd1_lt : d + 1 < c.length := by
    by_contra hge
    have heq : d + 1 = c.length := by omega
    have hidx : cycleIdx hc hu' = iw := by
      rw [hiu', heq, Nat.add_mod_right, Nat.mod_eq_of_lt hiw]
    exact hw_ne ((cycleIdx_eq_iff hc hw hu').mp hidx.symm)
  have hlen_right : cycDist c.length (cycleIdx hc hu') iw = c.length - (d + 1) := by
    rw [hiu', cycDist_mod_offset hiw hd1_lt, Nat.mod_eq_of_lt (by omega)]
  have hmem_right : ∀ z : V, z ∈ fwdSegFinset hc hu' hw ↔
      ∃ r, d + 1 ≤ r ∧ r ≤ c.length ∧ z = c.getVert ((iw + r) % c.length) := fun z ↦ by
    rw [mem_fwdSegFinset, mem_fwdSeg_support, hlen_right, hiu']
    refine ⟨fun ⟨j, hj, hzeq⟩ ↦ ⟨d + 1 + j, by omega, by omega, ?_⟩, fun ⟨r, hr1, hr2, hzeq⟩ ↦
      ⟨r - (d + 1), by omega, ?_⟩⟩
    · rwa [Nat.mod_add_mod, Nat.add_assoc] at hzeq
    · rw [Nat.mod_add_mod, show iw + (d + 1) + (r - (d + 1)) = iw + r by omega, hzeq]
  refine ⟨Subset.antisymm (union_subset (fwdSegFinset_subset_support hc _ _)
      (fwdSegFinset_subset_support hc _ _)) fun z hz_fin ↦ ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := hc.exists_getVert_eq (List.mem_toFinset.mp hz_fin)
    let r := cycDist c.length iw k
    have hr_lt : r < c.length := cycDist_lt (by omega) iw k
    have hr_mod : (iw + r) % c.length = k := add_cycDist_mod hiw hk
    rw [mem_union]
    by_cases hrd : r ≤ d
    · left; rw [mem_fwdSegFinset, mem_fwdSeg_support]; exact ⟨r, hrd, by rw [hr_mod]⟩
    · right; rw [hmem_right]; exact ⟨r, by omega, by omega, by rw [hr_mod]⟩
  · ext z
    rw [mem_inter, mem_singleton, mem_fwdSegFinset, mem_fwdSeg_support, hmem_right]
    refine ⟨fun ⟨⟨r₁, hr₁, hz₁⟩, ⟨r₂, hr₂a, hr₂b, hz₂⟩⟩ ↦ ?_, fun hzw ↦ ?_⟩
    · change r₁ ≤ d at hr₁
      change z = c.getVert ((iw + r₁) % c.length) at hz₁
      by_cases hr₂L : r₂ = c.length
      · rw [hz₂, hr₂L, Nat.add_mod_right, Nat.mod_eq_of_lt hiw, getVert_cycleIdx]
      · have hmod_le : ∀ k, k % c.length ≤ c.length - 1 :=
          fun k ↦ Nat.le_pred_of_lt (Nat.mod_lt k (by omega))
        have hmod : (iw + r₁) % c.length = (iw + r₂) % c.length :=
          hc.getVert_injOn' (hmod_le _) (hmod_le _) (hz₁.symm.trans hz₂)
        have hdvd : c.length ∣ (iw + r₂ - (iw + r₁)) :=
          (Nat.modEq_iff_dvd' (by omega)).mp hmod
        exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    · subst hzw
      exact ⟨⟨0, Nat.zero_le _, by rw [Nat.add_zero, Nat.mod_eq_of_lt hiw, getVert_cycleIdx]⟩,
        ⟨c.length, by omega, le_rfl, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hiw,
          getVert_cycleIdx]⟩⟩

/-- Disjoint cycle partition by `u⁺ ⇀ w` and `w⁺ ⇀ u`: for distinct vertices $u \ne w$ on $C$,
$V(u^+ \oC w)$ and $V(w^+ \oC u)$ are disjoint and their union is $V(C)$. -/
theorem disjoint_fwdSegFinset_cycleSucc_partition {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w₀ : V} {c : G.Walk w₀ w₀} (hc : c.IsCycle) {u w : V} (hu : u ∈ c.support)
    (hw : w ∈ c.support) (hne : u ≠ w) :
    let hu' := (hc.mem_support_cycleSucc_iff).mpr hu
    let hw' := (hc.mem_support_cycleSucc_iff).mpr hw
    Disjoint (fwdSegFinset hc hu' hw) (fwdSegFinset hc hw' hu) ∧
      fwdSegFinset hc hu' hw ∪ fwdSegFinset hc hw' hu = c.support.toFinset := by
  intro hu' hw'
  have hlen := hc.three_le_length
  let iu := cycleIdx hc hu
  have hiu : iu < c.length := cycleIdx_lt hc hu
  let d := cycDist c.length iu (cycleIdx hc hw)
  have hd_lt : d < c.length := cycDist_lt (by omega) iu (cycleIdx hc hw)
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero
    (mt (cycDist_eq_zero_iff hiu (cycleIdx_lt hc hw)).mp (mt (cycleIdx_eq_iff hc hu hw).mp hne))
  have hd_mod : (iu + d) % c.length = cycleIdx hc hw := add_cycDist_mod hiu (cycleIdx_lt hc hw)
  have hiu' : cycleIdx hc hu' = (iu + 1) % c.length := cycleIdx_cycleSucc hc hu
  have hiw' : cycleIdx hc hw' = (iu + (d + 1)) % c.length := by
    rw [cycleIdx_cycleSucc hc hw, ← hd_mod, Nat.mod_add_mod, Nat.add_assoc]
  have hlen_left : cycDist c.length (cycleIdx hc hu') (cycleIdx hc hw) = d - 1 := by
    have hmod_u' : (cycleIdx hc hu' + (d - 1)) % c.length = cycleIdx hc hw := by
      rw [hiu', Nat.mod_add_mod, show iu + 1 + (d - 1) = iu + d by omega, hd_mod]
    rw [← hmod_u']
    by_cases hs : cycleIdx hc hu' + (d - 1) < c.length
    · dsimp [cycDist]
      rw [Nat.mod_eq_of_lt hs,
        show cycleIdx hc hu' + (d - 1) + c.length - cycleIdx hc hu' = (d - 1) + c.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hu'_lt := cycleIdx_lt hc hu'
      have hm : (cycleIdx hc hu' + (d - 1)) % c.length = cycleIdx hc hu' + (d - 1) - c.length := by
        rw [Nat.mod_eq_sub_mod (not_lt.mp hs), Nat.mod_eq_of_lt (by omega)]
      dsimp [cycDist]
      rw [hm, show cycleIdx hc hu' + (d - 1) - c.length + c.length - cycleIdx hc hu' = d - 1 by
        omega, Nat.mod_eq_of_lt (by omega)]
  have hlen_right : cycDist c.length (cycleIdx hc hw') iu = c.length - 1 - d := by
    by_cases hd_pred : d = c.length - 1
    · have heq : cycleIdx hc hw' = iu := by
        rw [hiw', show d + 1 = c.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hiu]
      rw [heq, cycDist_self hiu.le]; omega
    · rw [hiw', cycDist_mod_offset hiu (by omega : d + 1 < c.length),
        Nat.mod_eq_of_lt (by omega), show c.length - (d + 1) = c.length - 1 - d by omega]
  have hmem_left : ∀ z : V, z ∈ fwdSegFinset hc hu' hw ↔
      ∃ r, 1 ≤ r ∧ r ≤ d ∧ z = c.getVert ((iu + r) % c.length) := fun z ↦ by
    rw [mem_fwdSegFinset, mem_fwdSeg_support, hlen_left, hiu']
    refine ⟨fun ⟨j, hj, hzeq⟩ ↦ ⟨j + 1, by omega, by omega, ?_⟩,
      fun ⟨r, hr1, hr2, hzeq⟩ ↦ ⟨r - 1, by omega, ?_⟩⟩
    · rwa [Nat.mod_add_mod, show iu + 1 + j = iu + (j + 1) by omega] at hzeq
    · rw [Nat.mod_add_mod, show iu + 1 + (r - 1) = iu + r by omega, hzeq]
  have hmem_right : ∀ z : V, z ∈ fwdSegFinset hc hw' hu ↔
      ∃ r, d + 1 ≤ r ∧ r ≤ c.length ∧ z = c.getVert ((iu + r) % c.length) := fun z ↦ by
    rw [mem_fwdSegFinset, mem_fwdSeg_support, hlen_right, hiw']
    refine ⟨fun ⟨j, hj, hzeq⟩ ↦ ⟨d + 1 + j, by omega, by omega, ?_⟩,
      fun ⟨r, hr1, hr2, hzeq⟩ ↦ ⟨r - (d + 1), by omega, ?_⟩⟩
    · rwa [Nat.mod_add_mod, Nat.add_assoc] at hzeq
    · rw [Nat.mod_add_mod, show iu + (d + 1) + (r - (d + 1)) = iu + r by omega, hzeq]
  refine ⟨disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_,
    Subset.antisymm (union_subset (fwdSegFinset_subset_support hc _ _)
      (fwdSegFinset_subset_support hc _ _)) fun z hz_fin ↦ ?_⟩
  · obtain ⟨r₁, hr₁a, hr₁b, hz₁⟩ := (hmem_left z).mp hz₁
    obtain ⟨r₂, hr₂a, hr₂b, hz₂⟩ := (hmem_right z).mp hz₂
    have hmod_le : ∀ k, k % c.length ≤ c.length - 1 :=
      fun k ↦ Nat.le_pred_of_lt (Nat.mod_lt k (by omega))
    have hmod : (iu + r₁) % c.length = (iu + r₂) % c.length :=
      hc.getVert_injOn' (hmod_le _) (hmod_le _) (hz₁.symm.trans hz₂)
    have hdvd : c.length ∣ (iu + r₂ - (iu + r₁)) :=
      (Nat.modEq_iff_dvd' (by omega)).mp hmod
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  · obtain ⟨k, hk, rfl⟩ := hc.exists_getVert_eq (List.mem_toFinset.mp hz_fin)
    let r := cycDist c.length iu k
    have hr_lt : r < c.length := cycDist_lt (by omega) iu k
    have hr_mod : (iu + r) % c.length = k := add_cycDist_mod hiu hk
    rw [mem_union, hmem_left, hmem_right]
    rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · right
      rw [hr0, Nat.add_zero, Nat.mod_eq_of_lt hiu] at hr_mod
      exact ⟨c.length, by omega, le_rfl, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hiu, hr_mod]⟩
    · by_cases hrd : r ≤ d
      · exact .inl ⟨r, hr_pos, hrd, by rw [hr_mod]⟩
      · exact .inr ⟨r, by omega, by omega, by rw [hr_mod]⟩

/-! ### 3. Longer-Cycle Detour Surgeries Through an Off-Cycle Vertex `x ∉ V(C)` -/

/-- Closing a cycle-spanning path `P : G.Walk a b` of length `c.length - 1` through an external
vertex `x ∉ c.support` adjacent to `a` and `b` yields a cycle of length `c.length + 1`. -/
theorem exists_longer_cycle_of_spanning_path {V : Type*} {G : SimpleGraph V} {w₀ : V}
    {c : G.Walk w₀ w₀} (hc : c.IsCycle) {x a b : V} (hx : x ∉ c.support) {P : G.Walk a b}
    (hP_path : P.IsPath) (hP_len : P.length = c.length - 1)
    (hP_supp : ∀ z ∈ P.support, z ∈ c.support) (hxa : G.Adj x a) (hxb : G.Adj x b) :
    ∃ (v : V) (c' : G.Walk v v), c'.IsCycle ∧ c.length < c'.length := by
  have hlen := hc.three_le_length
  have hab : a ≠ b := fun heq ↦ by
    subst heq
    cases P with
    | nil => simp at hP_len; omega
    | cons hadj R => exact ((Walk.cons_isPath_iff hadj R).mp hP_path).2 R.end_mem_support
  let Q : G.Walk x x := Walk.nil
  have hPQ : P.support.Disjoint Q.support := fun z hzP hzQ ↦ by
    simp only [Q, Walk.support_nil, List.mem_singleton] at hzQ
    subst hzQ
    exact hx (hP_supp z hzP)
  have hne_edge : s(a, x) ≠ s(x, b) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨hab', -⟩
    · exact hx (hP_supp a P.start_mem_support)
    · exact hab hab'
  let C' := Walk.cons hxa.symm (Q.append (Walk.cons hxb P.reverse))
  have hC'_cyc : C'.IsCycle :=
    hP_path.isCycle_cons_append_cons_reverse Walk.IsPath.nil hPQ hxa.symm hxb hne_edge
  refine ⟨a, C', hC'_cyc, ?_⟩
  simp only [C', Q, Walk.length_cons, Walk.length_append, Walk.length_nil, Walk.length_reverse,
    hP_len]
  omega

private lemma arc_disjoint_of_offset_bounds {V : Type*} {G : SimpleGraph V} {w₀ : V}
    {c : G.Walk w₀ w₀} (hc : c.IsCycle) {a s₁ m₁ s₂ m₂ : ℕ} (hs₀ : 1 ≤ s₁)
    (hs₁ : s₁ + m₁ < s₂) (hs₂ : s₂ + m₂ ≤ c.length) {z : V}
    (hz₁ : z ∈ (hc.arc (a + s₁) m₁).support) (hz₂ : z ∈ (hc.arc (a + s₂) m₂).support) : False := by
  have hlen := hc.three_le_length
  obtain ⟨j₁, hj₁, rfl⟩ := hc.mem_arc_support.mp hz₁
  obtain ⟨j₂, hj₂, heq⟩ := hc.mem_arc_support.mp hz₂
  have hmod_le : ∀ k, k % c.length ≤ c.length - 1 :=
    fun k ↦ Nat.le_pred_of_lt (Nat.mod_lt k (by omega))
  have hmod := hc.getVert_injOn' (hmod_le _) (hmod_le _) heq
  have hdvd : c.length ∣ ((a + s₂ + j₂) - (a + s₁ + j₁)) :=
    (Nat.modEq_iff_dvd' (by omega)).mp hmod
  exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

/-- Single-chord detour surgery: if `x ∉ V(C)` is adjacent to two distinct cycle vertices `a ≠ u`
whose clockwise successors `a⁺` and `u⁺` are adjacent in `G`, then `G` contains a cycle strictly
longer than `C`. -/
theorem exists_longer_cycle_of_adj_succ {V : Type*} {G : SimpleGraph V} {w₀ : V}
    {c : G.Walk w₀ w₀} (hc : c.IsCycle) {x a u : V} (hx : x ∉ c.support)
    (ha : a ∈ c.support) (hu : u ∈ c.support) (hne : a ≠ u)
    (hxa : G.Adj x a) (hxu : G.Adj x u) (hsucc : G.Adj (c.cycleSucc a) (c.cycleSucc u)) :
    ∃ (v : V) (c' : G.Walk v v), c'.IsCycle ∧ c.length < c'.length := by
  have hlen := hc.three_le_length
  let ia := cycleIdx hc ha
  let iu := cycleIdx hc hu
  have hia : ia < c.length := cycleIdx_lt hc ha
  have hiu : iu < c.length := cycleIdx_lt hc hu
  let d := cycDist c.length ia iu
  have hd_lt : d < c.length := cycDist_lt (by omega) ia iu
  have hd_mod : (ia + d) % c.length = iu := add_cycDist_mod hia hiu
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero
    (mt (cycDist_eq_zero_iff hia hiu).mp (mt (cycleIdx_eq_iff hc ha hu).mp hne))
  by_cases hd_pred : d = c.length - 1
  · let P := (hc.arc ia (c.length - 1)).copy
      (by rw [Nat.mod_eq_of_lt hia, getVert_cycleIdx])
      (by rw [← hd_pred, hd_mod, getVert_cycleIdx])
    have hP_path : P.IsPath := (Walk.isPath_copy _ _ _).mpr (hc.arc_isPath ia _ (by omega))
    have hP_supp : ∀ z ∈ P.support, z ∈ c.support := fun z hz ↦ by
      rw [Walk.support_copy] at hz
      obtain ⟨_, _, rfl⟩ := hc.mem_arc_support.mp hz
      exact c.getVert_mem_support _
    exact exists_longer_cycle_of_spanning_path hc hx hP_path (by simp [P]) hP_supp hxa hxu
  · let A₁ := (hc.arc (ia + 1) (d - 1)).copy rfl
      (by rw [show ia + 1 + (d - 1) = ia + d by omega, hd_mod, getVert_cycleIdx])
    let A₂ := (hc.arc (ia + (d + 1)) (c.length - 1 - d)).copy rfl
      (by rw [show ia + (d + 1) + (c.length - 1 - d) = ia + c.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hia, getVert_cycleIdx])
    have hA₁_path : A₁.IsPath := (Walk.isPath_copy _ _ _).mpr (hc.arc_isPath _ _ (by omega))
    have hA₂_path : A₂.IsPath := (Walk.isPath_copy _ _ _).mpr (hc.arc_isPath _ _ (by omega))
    have hchord : G.Adj (c.getVert ((ia + 1) % c.length))
        (c.getVert ((ia + (d + 1)) % c.length)) := by
      have ha_eq : c.cycleSucc a = c.getVert ((ia + 1) % c.length) := by
        rw [← getVert_cycleIdx hc ha, hc.cycleSucc_getVert hia]
      have hu_eq : c.cycleSucc u = c.getVert ((ia + (d + 1)) % c.length) := by
        rw [← getVert_cycleIdx hc hu, hc.cycleSucc_getVert hiu, ← hd_mod, Nat.mod_add_mod,
          Nat.add_assoc]
      rwa [← ha_eq, ← hu_eq]
    have hdisj : A₁.support.Disjoint A₂.support := fun z hz₁ hz₂ ↦ by
      rw [Walk.support_copy] at hz₁ hz₂
      exact arc_disjoint_of_offset_bounds hc (s₁ := 1) (m₁ := d - 1) (s₂ := d + 1)
        (m₂ := c.length - 1 - d) (by omega) (by omega) (by omega) hz₁ hz₂
    let R := Walk.cons hchord A₂
    have hR_path : R.IsPath := (Walk.cons_isPath_iff hchord A₂).mpr
      ⟨hA₂_path, fun hmem ↦ hdisj A₁.start_mem_support hmem⟩
    let P : G.Walk u a := A₁.reverse.append R
    have hP_path : P.IsPath := (Walk.isPath_append _ _).mpr
      ⟨hA₁_path.reverse, hR_path.tail, fun z hz₁ hz₂ ↦
        hdisj (by simpa using hz₁) (by simpa [R] using hz₂)⟩
    have hP_supp : ∀ z ∈ P.support, z ∈ c.support := fun z hz ↦ by
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
      rcases hz with hz₁ | hz₂
      · rw [Walk.support_copy] at hz₁
        obtain ⟨_, _, rfl⟩ := hc.mem_arc_support.mp hz₁; exact c.getVert_mem_support _
      · simp only [R, Walk.support_cons, List.mem_cons] at hz₂
        rcases hz₂ with rfl | hz₂
        · exact c.getVert_mem_support _
        · rw [Walk.support_copy] at hz₂
          obtain ⟨_, _, rfl⟩ := hc.mem_arc_support.mp hz₂; exact c.getVert_mem_support _
    have hP_len : P.length = c.length - 1 := by
      simp only [P, R, A₁, A₂, Walk.length_append, Walk.length_reverse, Walk.length_cons,
        Walk.length_copy, hc.arc_length]
      omega
    exact exists_longer_cycle_of_spanning_path hc hx hP_path hP_len hP_supp hxu hxa

/-- Crossed two-chord detour surgery: if `x ∉ V(C)` is adjacent to `a = c.getVert ia` and
`b = c.getVert ((ia + db) % L)` and consecutive cycle vertices `u = c.getVert ((ia + du) % L)`
and `u⁺ = c.getVert ((ia + du + 1) % L)` (`0 < db < du`, `du + 1 < L`) satisfy `u a⁺ ∈ E(G)` and
`u⁺ b⁺ ∈ E(G)`, then `G` contains a cycle longer than `C`
(namely $x a \iC u^+ b^+ \oC u a^+ \oC b x$). -/
theorem exists_longer_cycle_crossed {V : Type*} {G : SimpleGraph V} {w₀ : V}
    {c : G.Walk w₀ w₀} (hc : c.IsCycle) {x : V} (hx : x ∉ c.support) {ia db du : ℕ}
    (hia : ia < c.length) (hdb : 0 < db) (hdb_du : db < du) (hdu : du + 1 < c.length)
    (hxa : G.Adj x (c.getVert ia)) (hxb : G.Adj x (c.getVert ((ia + db) % c.length)))
    (hua : G.Adj (c.getVert ((ia + du) % c.length)) (c.getVert ((ia + 1) % c.length)))
    (hvb : G.Adj (c.getVert ((ia + (du + 1)) % c.length))
      (c.getVert ((ia + (db + 1)) % c.length))) :
    ∃ (v : V) (c' : G.Walk v v), c'.IsCycle ∧ c.length < c'.length := by
  let S₁ := (hc.arc (ia + 1) (db - 1)).copy rfl
    (by rw [show ia + 1 + (db - 1) = ia + db by omega])
  let S₂ := (hc.arc (ia + (db + 1)) (du - db - 1)).copy rfl
    (by rw [show ia + (db + 1) + (du - db - 1) = ia + du by omega])
  let S₃ := (hc.arc (ia + (du + 1)) (c.length - 1 - du)).copy rfl
    (by rw [show ia + (du + 1) + (c.length - 1 - du) = ia + c.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hia])
  have hS₁_path : S₁.IsPath := (Walk.isPath_copy _ _ _).mpr (hc.arc_isPath _ _ (by omega))
  have hS₂_path : S₂.IsPath := (Walk.isPath_copy _ _ _).mpr (hc.arc_isPath _ _ (by omega))
  have hS₃_path : S₃.IsPath := (Walk.isPath_copy _ _ _).mpr (hc.arc_isPath _ _ (by omega))
  have hdisj12 : S₁.support.Disjoint S₂.support := fun z hz₁ hz₂ ↦ by
    rw [Walk.support_copy] at hz₁ hz₂
    exact arc_disjoint_of_offset_bounds hc (s₁ := 1) (m₁ := db - 1) (s₂ := db + 1)
      (m₂ := du - db - 1) (by omega) (by omega) (by omega) hz₁ hz₂
  have hdisj13 : S₁.support.Disjoint S₃.support := fun z hz₁ hz₂ ↦ by
    rw [Walk.support_copy] at hz₁ hz₂
    exact arc_disjoint_of_offset_bounds hc (s₁ := 1) (m₁ := db - 1) (s₂ := du + 1)
      (m₂ := c.length - 1 - du) (by omega) (by omega) (by omega) hz₁ hz₂
  have hdisj23 : S₂.support.Disjoint S₃.support := fun z hz₂ hz₃ ↦ by
    rw [Walk.support_copy] at hz₂ hz₃
    exact arc_disjoint_of_offset_bounds hc (s₁ := db + 1) (m₁ := du - db - 1) (s₂ := du + 1)
      (m₂ := c.length - 1 - du) (by omega) (by omega) (by omega) hz₂ hz₃
  let W₁ := Walk.cons hua S₁
  have hW₁_path : W₁.IsPath := (Walk.cons_isPath_iff hua S₁).mpr
    ⟨hS₁_path, fun hm ↦ hdisj12 hm S₂.end_mem_support⟩
  let W₂ := S₂.append W₁
  have hW₂_path : W₂.IsPath := (Walk.isPath_append _ _).mpr
    ⟨hS₂_path, hW₁_path.tail, fun z hz₂ hz₁ ↦ hdisj12 (by simpa [W₁] using hz₁) hz₂⟩
  let W₃ := Walk.cons hvb W₂
  have hW₃_path : W₃.IsPath := (Walk.cons_isPath_iff hvb W₂).mpr
    ⟨hW₂_path, fun hm ↦ by
      rw [Walk.mem_support_append_iff] at hm
      rcases hm with hz₂ | hz₁
      · exact hdisj23 hz₂ S₃.start_mem_support
      · simp only [W₁, Walk.support_cons, List.mem_cons] at hz₁
        rcases hz₁ with hzeq | hz₁
        · exact hdisj23 S₂.end_mem_support (hzeq ▸ S₃.start_mem_support)
        · exact hdisj13 hz₁ S₃.start_mem_support⟩
  let P := S₃.reverse.append W₃
  have hP_path : P.IsPath := (Walk.isPath_append _ _).mpr
    ⟨hS₃_path.reverse, hW₃_path.tail, fun z hz₃ hz_tail ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hz₃
      have hz_W₂ : z ∈ W₂.support := by simpa [W₃] using hz_tail
      rw [Walk.mem_support_append_iff] at hz_W₂
      rcases hz_W₂ with hz₂ | hz₁
      · exact hdisj23 hz₂ hz₃
      · simp only [W₁, Walk.support_cons, List.mem_cons] at hz₁
        rcases hz₁ with hzeq | hz₁
        · exact hdisj23 (hzeq ▸ S₂.end_mem_support) hz₃
        · exact hdisj13 hz₁ hz₃⟩
  have hP_supp : ∀ z ∈ P.support, z ∈ c.support := fun z hz ↦ by
    have parc : ∀ {s m} {w : V}, w ∈ (hc.arc s m).support → w ∈ c.support := fun hw ↦ by
      obtain ⟨_, _, rfl⟩ := hc.mem_arc_support.mp hw; exact c.getVert_mem_support _
    simp only [P, W₃, W₂, W₁, S₁, S₂, S₃, Walk.mem_support_append_iff, Walk.support_reverse,
      List.mem_reverse, Walk.support_cons, List.mem_cons, Walk.support_copy] at hz
    rcases hz with hz₃ | rfl | hz₂ | rfl | hz₁
    · exact parc hz₃
    · exact c.getVert_mem_support _
    · exact parc hz₂
    · exact c.getVert_mem_support _
    · exact parc hz₁
  have hP_len : P.length = c.length - 1 := by
    simp only [P, W₃, W₂, W₁, S₁, S₂, S₃, Walk.length_append, Walk.length_reverse,
      Walk.length_cons, Walk.length_copy, hc.arc_length]
    omega
  exact exists_longer_cycle_of_spanning_path hc hx hP_path hP_len hP_supp hxa hxb

/-- Uncrossed two-chord detour surgery: if `x ∉ V(C)` is adjacent to `a = c.getVert ia` and
`b = c.getVert ((ia + db) % L)` and consecutive cycle vertices `u = c.getVert ((ia + du) % L)`
and `u⁺ = c.getVert ((ia + du + 1) % L)` (`0 < du`, `du + 1 ≤ db`, `db + 1 < L`) satisfy
`b⁺ u ∈ E(G)` and `a⁺ u⁺ ∈ E(G)`, then `G` contains a cycle longer than `C`
(namely $x a \iC b^+ u \iC a^+ u^+ \oC b x$). -/
theorem exists_longer_cycle_uncrossed {V : Type*} {G : SimpleGraph V} {w₀ : V}
    {c : G.Walk w₀ w₀} (hc : c.IsCycle) {x : V} (hx : x ∉ c.support) {ia du db : ℕ}
    (hia : ia < c.length) (hdu : 0 < du) (hdu_db : du + 1 ≤ db) (hdb : db + 1 < c.length)
    (hxa : G.Adj x (c.getVert ia)) (hxb : G.Adj x (c.getVert ((ia + db) % c.length)))
    (hub : G.Adj (c.getVert ((ia + (db + 1)) % c.length)) (c.getVert ((ia + du) % c.length)))
    (hav : G.Adj (c.getVert ((ia + 1) % c.length))
      (c.getVert ((ia + (du + 1)) % c.length))) :
    ∃ (v : V) (c' : G.Walk v v), c'.IsCycle ∧ c.length < c'.length := by
  let S₁ := (hc.arc (ia + 1) (du - 1)).copy rfl
    (by rw [show ia + 1 + (du - 1) = ia + du by omega])
  let S₂ := (hc.arc (ia + (du + 1)) (db - du - 1)).copy rfl
    (by rw [show ia + (du + 1) + (db - du - 1) = ia + db by omega])
  let S₃ := (hc.arc (ia + (db + 1)) (c.length - 1 - db)).copy rfl
    (by rw [show ia + (db + 1) + (c.length - 1 - db) = ia + c.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hia])
  have hS₁_path : S₁.IsPath := (Walk.isPath_copy _ _ _).mpr (hc.arc_isPath _ _ (by omega))
  have hS₂_path : S₂.IsPath := (Walk.isPath_copy _ _ _).mpr (hc.arc_isPath _ _ (by omega))
  have hS₃_path : S₃.IsPath := (Walk.isPath_copy _ _ _).mpr (hc.arc_isPath _ _ (by omega))
  have hdisj12 : S₁.support.Disjoint S₂.support := fun z hz₁ hz₂ ↦ by
    rw [Walk.support_copy] at hz₁ hz₂
    exact arc_disjoint_of_offset_bounds hc (s₁ := 1) (m₁ := du - 1) (s₂ := du + 1)
      (m₂ := db - du - 1) (by omega) (by omega) (by omega) hz₁ hz₂
  have hdisj13 : S₁.support.Disjoint S₃.support := fun z hz₁ hz₂ ↦ by
    rw [Walk.support_copy] at hz₁ hz₂
    exact arc_disjoint_of_offset_bounds hc (s₁ := 1) (m₁ := du - 1) (s₂ := db + 1)
      (m₂ := c.length - 1 - db) (by omega) (by omega) (by omega) hz₁ hz₂
  have hdisj23 : S₂.support.Disjoint S₃.support := fun z hz₂ hz₃ ↦ by
    rw [Walk.support_copy] at hz₂ hz₃
    exact arc_disjoint_of_offset_bounds hc (s₁ := du + 1) (m₁ := db - du - 1) (s₂ := db + 1)
      (m₂ := c.length - 1 - db) (by omega) (by omega) (by omega) hz₂ hz₃
  let W₁ := Walk.cons hav S₂
  have hW₁_path : W₁.IsPath := (Walk.cons_isPath_iff hav S₂).mpr
    ⟨hS₂_path, fun hm ↦ hdisj12 S₁.start_mem_support hm⟩
  let W₂ := S₁.reverse.append W₁
  have hW₂_path : W₂.IsPath := (Walk.isPath_append _ _).mpr
    ⟨hS₁_path.reverse, hW₁_path.tail, fun z hz₁ hz₂ ↦
      hdisj12 (by simpa using hz₁) (by simpa [W₁] using hz₂)⟩
  let W₃ := Walk.cons hub W₂
  have hW₃_path : W₃.IsPath := (Walk.cons_isPath_iff hub W₂).mpr
    ⟨hW₂_path, fun hm ↦ by
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hm
      rcases hm with hz₁ | hz₂
      · exact hdisj13 hz₁ S₃.start_mem_support
      · simp only [W₁, Walk.support_cons, List.mem_cons] at hz₂
        rcases hz₂ with hzeq | hz₂
        · exact hdisj13 S₁.start_mem_support (hzeq ▸ S₃.start_mem_support)
        · exact hdisj23 hz₂ S₃.start_mem_support⟩
  let P := S₃.reverse.append W₃
  have hP_path : P.IsPath := (Walk.isPath_append _ _).mpr
    ⟨hS₃_path.reverse, hW₃_path.tail, fun z hz₃ hz_tail ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hz₃
      have hz_W₂ : z ∈ W₂.support := by simpa [W₃] using hz_tail
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz_W₂
      rcases hz_W₂ with hz₁ | hz₂
      · exact hdisj13 hz₁ hz₃
      · simp only [W₁, Walk.support_cons, List.mem_cons] at hz₂
        rcases hz₂ with hzeq | hz₂
        · exact hdisj13 (hzeq ▸ S₁.start_mem_support) hz₃
        · exact hdisj23 hz₂ hz₃⟩
  have hP_supp : ∀ z ∈ P.support, z ∈ c.support := fun z hz ↦ by
    have parc : ∀ {s m} {w : V}, w ∈ (hc.arc s m).support → w ∈ c.support := fun hw ↦ by
      obtain ⟨_, _, rfl⟩ := hc.mem_arc_support.mp hw; exact c.getVert_mem_support _
    simp only [P, W₃, W₂, W₁, S₁, S₂, S₃, Walk.mem_support_append_iff, Walk.support_reverse,
      List.mem_reverse, Walk.support_cons, List.mem_cons, Walk.support_copy] at hz
    rcases hz with hz₃ | rfl | hz₁ | rfl | hz₂
    · exact parc hz₃
    · exact c.getVert_mem_support _
    · exact parc hz₁
    · exact c.getVert_mem_support _
    · exact parc hz₂
  have hP_len : P.length = c.length - 1 := by
    simp only [P, W₃, W₂, W₁, S₁, S₂, S₃, Walk.length_append, Walk.length_reverse,
      Walk.length_cons, Walk.length_copy, hc.arc_length]
    omega
  exact exists_longer_cycle_of_spanning_path hc hx hP_path hP_len hP_supp hxa hxb

end Papers.arxiv_2202_06192
