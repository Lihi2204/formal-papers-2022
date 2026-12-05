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

public import Papers.arxiv_2202_06192.CycleSegments

import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Connectivity.PrescribedCycle

/-!
# Longest-Cycle Claims 1–3 (`arXiv:2202.06192`, Section 2)

This module formalizes Claims 1, 2, and 3 (,
, , L178–226) of Lingjuan Shi and
Songling Shan, *"A note on hamiltonian cycles in $4$-tough $(P_2 \cup kP_1)$-free graphs"*,
`arXiv:2202.06192v1`.

## Main declarations

* `Papers.arxiv_2202_06192.exists_longest_cycle_of_isVertexConnected`: existence of a longest
  cycle $C$ and an off-cycle vertex when $G$ is $2k$-connected ($k \ge 1$) and non-Hamiltonian.
* `Papers.arxiv_2202_06192.two_mul_le_ncard_cycleAttachSet`: connectivity lower bound
  $t = |N_C(V(H))| \ge 2k$ (`L182–183`).
* `Papers.arxiv_2202_06192.claim1_neighbors_nonconsecutive_and_succ_indep`: **Claim 1**
  (, `L186–198`).
* `Papers.arxiv_2202_06192.claim2_trivial_components`: **Claim 2**
  (, `L200–208`).
* `Papers.arxiv_2202_06192.claim3_cycle_length_ge_four_fifths`: **Claim 3**
  (, `L213–222`).
* `Papers.arxiv_2202_06192.cycleNeighbors`,
  `Papers.arxiv_2202_06192.two_mul_le_card_cycleNeighbors`: finite attachment set $N_C(x)$ for a
  singleton component $V(H) = \{x\}$ (`L226`).

## Source correspondence

Corresponds to `Hamiltonian_cycles_P2kP1_021122.tex`
(`arXiv:2202.06192v1`):

* Section 2, L178–183: `exists_longest_cycle_of_isVertexConnected`,
  `two_mul_le_ncard_cycleAttachSet`.
* Section 2, Claim 1 (, L186–198):
  `claim1_neighbors_nonconsecutive_and_succ_indep`.
* Section 2, Claim 2 (, L200–208): `claim2_trivial_components`,
  `isIndepSet_compl_longest_cycle`.
* Section 2, Claim 3 (, L213–222): `claim3_cycle_length_ge_four_fifths`.
* Section 2, L226: `cycleNeighbors`, `two_mul_le_card_cycleNeighbors`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2202_06192

open Finset Function SimpleGraph

/-! ### 1. Longest Cycle Setup and Connectivity Attachment Bound (`L178–183`) -/

/-- Every non-Hamiltonian $2k$-connected graph ($k \ge 1$) contains a longest cycle $C$ and at
least one vertex outside $V(C)$. -/
theorem exists_longest_cycle_of_isVertexConnected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) (hconn : G.IsVertexConnected (2 * k : ℕ))
    (hnot : ¬ G.IsHamiltonian) :
    ∃ (w₀ : V) (c : G.Walk w₀ w₀), c.IsCycle ∧
      (∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length) ∧
      ∃ x : V, x ∉ c.support := by
  have hconn2 : G.IsVertexConnected 2 :=
    hconn.anti (by exact_mod_cast (show 2 ≤ 2 * k by omega))
  obtain ⟨u₀, c₀, hc₀, -⟩ :=
    hconn2.exists_isCycle_forall_mem_support (by omega : 2 ≤ 2) (S := ∅) (by simp)
  obtain ⟨w₀, c, hc, hmax⟩ := exists_isCycle_forall_isCycle_length_le ⟨u₀, c₀, hc₀⟩
  refine ⟨w₀, c, hc, hmax, ?_⟩
  by_contra! hall
  exact hnot ((Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hc, hall⟩
    ).isHamiltonian)

/-- On a longest cycle $C$ of a $2k$-connected graph $G$, every connected component $H$ of
$G - V(C)$ has $|N_C(V(H))| \ge 2k$. -/
theorem two_mul_le_ncard_cycleAttachSet {V : Type*} [Finite V] {G : SimpleGraph V}
    {w₀ : V} {c : G.Walk w₀ w₀} (hc : c.IsCycle)
    (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length)
    {k : ℕ} (hconn : G.IsVertexConnected (2 * k : ℕ))
    (K : (G.induce {z | z ∈ c.support}ᶜ).ConnectedComponent) :
    2 * k ≤ (c.cycleAttachSet (c.componentVerts K)).ncard := by
  let U := c.componentVerts K
  let A := c.cycleAttachSet U
  obtain ⟨w, hwU⟩ := c.nonempty_componentVerts K
  have hdisj := c.disjoint_componentVerts_support K
  have hpre := c.preconnected_induce_componentVerts K
  obtain ⟨y, hy_supp, hyA⟩ := hc.exists_mem_support_notMem_cycleAttachSet hmax hdisj hpre
  have hwA : w ∉ A := fun hA ↦ Set.disjoint_left.mp hdisj hwU (c.mem_cycleAttachSet_iff.mp hA).1
  have hnot_reach :=
    c.not_reachable_induce_compl_cycleAttachSet_componentVerts K hwU hy_supp hyA hwA
  by_contra hlt
  have hs : A.encard < (2 * k : ℕ) := by
    rw [← Set.coe_ncard_eq_encard]
    exact_mod_cast not_le.mp hlt
  exact hnot_reach ((isVertexConnected_iff.mp hconn).2 hs ⟨w, hwA⟩ ⟨y, hyA⟩)

/-! ### 2. Claim 1, Claim 2, and
Claim 3 -/

/-- For any longest cycle $C$ and any component $H$ of $G - V(C)$, no two vertices of
$N_C(V(H))$ are consecutive along $C$, and the successor set $N_C(V(H))^+$ is an independent set
in $G$ of cardinality $|N_C(V(H))|$. -/
theorem claim1_neighbors_nonconsecutive_and_succ_indep {V : Type*} {G : SimpleGraph V}
    {w₀ : V} {c : G.Walk w₀ w₀} (hc : c.IsCycle)
    (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length)
    (K : (G.induce {z | z ∈ c.support}ᶜ).ConnectedComponent) :
    (∀ z ∈ c.cycleAttachSet (c.componentVerts K),
      c.cycleSucc z ∉ c.cycleAttachSet (c.componentVerts K)) ∧
      G.IsIndepSet (c.cycleSucc '' c.cycleAttachSet (c.componentVerts K)) ∧
      (c.cycleSucc '' c.cycleAttachSet (c.componentVerts K)).ncard =
        (c.cycleAttachSet (c.componentVerts K)).ncard := by
  have hdisj := c.disjoint_componentVerts_support K
  have hpre := c.preconnected_induce_componentVerts K
  exact ⟨fun _ hz ↦ hc.cycleSucc_notMem_cycleAttachSet hmax hdisj hpre hz,
    hc.isIndepSet_image_cycleSucc_cycleAttachSet hmax hdisj hpre,
    hc.ncard_image_cycleSucc_cycleAttachSet _⟩

/-- In a $2k$-connected $(P_2 \cup kP_1)$-free graph ($k \ge 1$), every connected component $H$ of
$G - V(C)$ for a longest cycle $C$ is trivial (has no edges and consists of a single vertex). -/
theorem claim2_trivial_components {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hconn : G.IsVertexConnected (2 * k : ℕ)) (hfree : IsInducedFree (p2UnionKP1 k) G)
    {w₀ : V} {c : G.Walk w₀ w₀} (hc : c.IsCycle)
    (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length)
    (K : (G.induce {z | z ∈ c.support}ᶜ).ConnectedComponent) :
    (∀ u ∈ c.componentVerts K, ∀ v ∈ c.componentVerts K, ¬ G.Adj u v) ∧
      (c.componentVerts K).ncard = 1 := by
  classical
  cases nonempty_fintype V
  have hdisj := c.disjoint_componentVerts_support K
  have hpre := c.preconnected_induce_componentVerts K
  have ht_ge : 2 * k ≤ (c.cycleAttachSet (c.componentVerts K)).ncard :=
    two_mul_le_ncard_cycleAttachSet hc hmax hconn K
  obtain ⟨-, hI_indep, hI_ncard⟩ := claim1_neighbors_nonconsecutive_and_succ_indep hc hmax K
  have hno_edge : ∀ u ∈ c.componentVerts K, ∀ v ∈ c.componentVerts K, ¬ G.Adj u v := by
    intro u hu v hv hadj
    let I : Finset V := (c.cycleSucc '' c.cycleAttachSet (c.componentVerts K)).toFinset
    have hI_coe : (I : Set V) = c.cycleSucc '' c.cycleAttachSet (c.componentVerts K) :=
      Set.coe_toFinset _
    have hI_card : k ≤ I.card := by
      have hcard_eq : I.card = (c.cycleSucc '' c.cycleAttachSet (c.componentVerts K)).ncard := by
        simpa [hI_coe] using (Set.ncard_coe_finset I).symm
      omega
    have hu_not_I : u ∉ I := fun hm ↦ by
      rw [← mem_coe, hI_coe] at hm
      obtain ⟨z, hz, rfl⟩ := hm
      exact Set.disjoint_left.mp hdisj hu
        ((hc.mem_support_cycleSucc_iff).mpr (c.mem_cycleAttachSet_iff.mp hz).1)
    have hv_not_I : v ∉ I := fun hm ↦ by
      rw [← mem_coe, hI_coe] at hm
      obtain ⟨z, hz, rfl⟩ := hm
      exact Set.disjoint_left.mp hdisj hv
        ((hc.mem_support_cycleSucc_iff).mpr (c.mem_cycleAttachSet_iff.mp hz).1)
    have hno_u : ∀ z ∈ I, ¬ G.Adj u z := fun z hz ↦
      hc.not_adj_mem_image_cycleSucc_cycleAttachSet hmax hdisj hpre hu (by rwa [← hI_coe, mem_coe])
    have hno_v : ∀ z ∈ I, ¬ G.Adj v z := fun z hz ↦
      hc.not_adj_mem_image_cycleSucc_cycleAttachSet hmax hdisj hpre hv (by rwa [← hI_coe, mem_coe])
    obtain ⟨emb⟩ := nonempty_p2UnionKP1_embedding_of_adj_of_isIndepSet hadj hI_card
      (by rwa [hI_coe]) hu_not_I hv_not_I hno_u hno_v
    exact (isInducedFree_iff.mp hfree).false emb
  refine ⟨hno_edge, ?_⟩
  obtain ⟨u₀, hu₀⟩ := c.nonempty_componentVerts K
  have hsing : c.componentVerts K = {u₀} := by
    refine Set.Subset.antisymm (fun v hv ↦ ?_) (Set.singleton_subset_iff.mpr hu₀)
    rw [Set.mem_singleton_iff]
    obtain ⟨p⟩ := hpre ⟨u₀, hu₀⟩ ⟨v, hv⟩
    cases p with
    | nil => rfl
    | @cons _ z _ hadj _ => exact (hno_edge u₀ hu₀ z.1 z.2 hadj).elim
  rw [hsing, Set.ncard_singleton]

/-- In a $2k$-connected $(P_2 \cup kP_1)$-free graph ($k \ge 1$), the complement
$V(G) \setminus V(C)$ of any longest cycle $C$ is an independent set in $G$. -/
theorem isIndepSet_compl_longest_cycle {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hconn : G.IsVertexConnected (2 * k : ℕ)) (hfree : IsInducedFree (p2UnionKP1 k) G)
    {w₀ : V} {c : G.Walk w₀ w₀} (hc : c.IsCycle)
    (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length) :
    G.IsIndepSet ({z | z ∈ c.support}ᶜ : Set V) := by
  intro u hu v hv _ hadj
  let K := (G.induce {z | z ∈ c.support}ᶜ).connectedComponentMk ⟨u, hu⟩
  have huK : u ∈ c.componentVerts K := Walk.mem_componentVerts_iff.mpr ⟨hu, rfl⟩
  have hvK : v ∈ c.componentVerts K := Walk.mem_componentVerts_iff.mpr
    ⟨hv, (ConnectedComponent.connectedComponentMk_eq_of_adj
      (show (G.induce {z | z ∈ c.support}ᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj)).symm⟩
  exact (claim2_trivial_components hconn hfree hc hmax K).1 u huK v hvK hadj

/-- The finite vertex set `c.support.toFinset` of a cycle `c` has cardinality `c.length`. -/
theorem card_support_toFinset_eq_length {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w₀ : V}
    {c : G.Walk w₀ w₀} (hc : c.IsCycle) : c.support.toFinset.card = c.length := by
  have heq : c.support.toFinset = (Finset.range c.length).image c.getVert := by
    ext z
    simp only [List.mem_toFinset, mem_image, mem_range]
    exact ⟨fun hz ↦ ⟨cycleIdx hc hz, cycleIdx_lt hc hz, getVert_cycleIdx hc hz⟩,
      fun ⟨i, _, hiz⟩ ↦ hiz ▸ c.getVert_mem_support i⟩
  rw [heq, card_image_of_injOn, card_range]
  intro i hi j hj hij
  rw [mem_coe, mem_range] at hi hj
  exact hc.getVert_injOn' (Nat.le_sub_one_of_lt hi) (Nat.le_sub_one_of_lt hj) hij

/-- If $k \ge 4$ and $G$ is a $4$-tough, $2k$-connected, $(P_2 \cup kP_1)$-free non-Hamiltonian
graph with longest cycle $C$, then $|V(C)| \ge \frac{4n}{5}$ (equivalently
`4 * Fintype.card V ≤ 5 * c.length`). -/
theorem claim3_cycle_length_ge_four_fifths {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (htough : G.IsTough 4)
    (hconn : G.IsVertexConnected (2 * k : ℕ)) (hfree : IsInducedFree (p2UnionKP1 k) G)
    (hnot : ¬ G.IsHamiltonian) {w₀ : V} {c : G.Walk w₀ w₀} (hc : c.IsCycle)
    (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length) :
    4 * Fintype.card V ≤ 5 * c.length ∧
      (4 : ℝ) * (Fintype.card V : ℝ) / 5 ≤ (c.support.toFinset.card : ℝ) := by
  classical
  have hcard_supp : c.support.toFinset.card = c.length := card_support_toFinset_eq_length hc
  have hn45 : 45 ≤ Fintype.card V :=
    (five_mul_two_mul_add_one_le_card_of_not_isHamiltonian hk htough hconn hnot).2.2.2.2
  have hle_len : c.length ≤ Fintype.card V := by
    rw [← hcard_supp]; exact card_le_univ _
  have hindep_compl : G.IsIndepSet ({z | z ∈ c.support}ᶜ : Set V) :=
    isIndepSet_compl_longest_cycle hconn hfree hc hmax
  have hS_ncard : ({z | z ∈ c.support} : Set V).ncard = c.length := by
    have heq : ({z | z ∈ c.support} : Set V) = (c.support.toFinset : Set V) := by
      ext z; simp
    rw [heq, Set.ncard_coe_finset, hcard_supp]
  have hcompl_ncard : ({z | z ∈ c.support}ᶜ : Set V).ncard = Fintype.card V - c.length := by
    have hsum := Set.ncard_add_ncard_compl ({z | z ∈ c.support} : Set V)
    rw [hS_ncard, Nat.card_eq_fintype_card] at hsum
    omega
  have hc_comp : Nat.card (G.induce ({z | z ∈ c.support} : Set V)ᶜ).ConnectedComponent =
      Fintype.card V - c.length := by
    rw [natCard_connectedComponent_induce_of_isIndepSet hindep_compl, hcompl_ncard]
  have hnat_bound : 4 * Fintype.card V ≤ 5 * c.length := by
    by_contra hlt
    have hc2 : 2 ≤ Nat.card (G.induce ({z | z ∈ c.support} : Set V)ᶜ).ConnectedComponent := by
      omega
    have hcut := (isTough_iff.mp htough) {z | z ∈ c.support} hc2
    rw [hc_comp, hS_ncard] at hcut
    have hcut_nat : 4 * (Fintype.card V - c.length) ≤ c.length := by exact_mod_cast hcut
    omega
  refine ⟨hnat_bound, ?_⟩
  rw [hcard_supp]
  have hreal : (4 : ℝ) * (Fintype.card V : ℝ) ≤ (5 : ℝ) * (c.length : ℝ) := by
    exact_mod_cast hnat_bound
  linarith

/-! ### 3. Singleton Component Attachment Set $N_C(x)$ (`L226`) -/

section CycleNeighbors

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w₀ : V} {c : G.Walk w₀ w₀}

/-- Finite set $N_C(x)$ of cycle neighbors of a vertex $x$ on `c`. -/
noncomputable def cycleNeighbors (c : G.Walk w₀ w₀) (x : V) : Finset V := by
  classical
  exact c.support.toFinset.filter (G.Adj x)

@[simp]
theorem mem_cycleNeighbors {x z : V} :
    z ∈ cycleNeighbors c x ↔ z ∈ c.support ∧ G.Adj x z := by
  classical
  simp [cycleNeighbors]

theorem coe_cycleNeighbors_eq_cycleAttachSet (x : V) :
    (cycleNeighbors c x : Set V) = c.cycleAttachSet {x} := by
  ext z; simp [G.adj_comm]

/-- For an off-cycle vertex $x \notin V(C)$ of a longest cycle $C$ in a $2k$-connected
$(P_2 \cup kP_1)$-free graph ($k \ge 1$), $|N_C(x)| \ge 2k$, no two vertices of $N_C(x)$ are
consecutive on $C$, and $N_C(x)^+$ is an independent set having no edges to $x$. -/
theorem two_mul_le_card_cycleNeighbors [Finite V] (hc : c.IsCycle)
    (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length)
    {k : ℕ} (hconn : G.IsVertexConnected (2 * k : ℕ))
    (hfree : IsInducedFree (p2UnionKP1 k) G) {x : V} (hx : x ∉ c.support) :
    2 * k ≤ (cycleNeighbors c x).card ∧
      (∀ z ∈ cycleNeighbors c x, c.cycleSucc z ∉ cycleNeighbors c x) ∧
      G.IsIndepSet (((cycleNeighbors c x).image c.cycleSucc : Finset V) : Set V) ∧
      (∀ z ∈ (cycleNeighbors c x).image c.cycleSucc, ¬ G.Adj x z) := by
  let K := (G.induce {z | z ∈ c.support}ᶜ).connectedComponentMk ⟨x, hx⟩
  have hU_sing : c.componentVerts K = {x} := by
    have hxU : x ∈ c.componentVerts K := Walk.mem_componentVerts_iff.mpr ⟨hx, rfl⟩
    obtain ⟨y, hy_eq⟩ := Set.ncard_eq_one.mp (claim2_trivial_components hconn hfree hc hmax K).2
    rw [hy_eq] at hxU ⊢
    rw [Set.mem_singleton_iff.mp hxU]
  have hA_eq : c.cycleAttachSet (c.componentVerts K) = (cycleNeighbors c x : Set V) := by
    rw [hU_sing, coe_cycleNeighbors_eq_cycleAttachSet]
  have ht_ge := two_mul_le_ncard_cycleAttachSet hc hmax hconn K
  rw [hA_eq, Set.ncard_coe_finset] at ht_ge
  obtain ⟨hnonconsec, hindep, -⟩ := claim1_neighbors_nonconsecutive_and_succ_indep hc hmax K
  rw [hA_eq] at hnonconsec hindep
  have himg : (((cycleNeighbors c x).image c.cycleSucc : Finset V) : Set V) =
      c.cycleSucc '' (cycleNeighbors c x : Set V) := by simp
  have hdisj : Disjoint ({x} : Set V) {z | z ∈ c.support} := by simp [hx]
  have hpre : (G.induce ({x} : Set V)).Preconnected := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rw [Set.mem_singleton_iff] at ha hb
    subst ha
    have hsub : (⟨b, hb⟩ : ↑({a} : Set V)) = ⟨a, Set.mem_singleton a⟩ := Subtype.ext hb
    rw [hsub]
  refine ⟨ht_ge, fun z hz ↦ hnonconsec z hz, by rwa [himg], fun z hz ↦ ?_⟩
  rw [← mem_coe, himg, coe_cycleNeighbors_eq_cycleAttachSet] at hz
  exact hc.not_adj_mem_image_cycleSucc_cycleAttachSet hmax hdisj hpre (Set.mem_singleton x) hz

end CycleNeighbors

end Papers.arxiv_2202_06192
