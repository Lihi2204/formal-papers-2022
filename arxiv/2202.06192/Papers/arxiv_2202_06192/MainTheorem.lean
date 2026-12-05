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

public import Papers.arxiv_2202_06192.ClockwiseAttachment

import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith

/-!
# Claim 4, Theorem 1, Corollary 2, Conjecture 3, and Split Witnesses (`arXiv:2202.06192`)

This module completes the formalization of Section 1 and Section 2 of Lingjuan Shi and Songling
Shan, *"A note on hamiltonian cycles in $4$-tough $(P_2 \cup kP_1)$-free graphs"*,
`arXiv:2202.06192v1` (2022), inside `namespace Papers.arxiv_2202_06192`.

## Main declarations

* `Papers.arxiv_2202_06192.claim4_no_edges_evenSetY_succSetX_and_isIndepSet`: **Claim 4**
  (, `L238–308`), proving $N(Y) \cap X = \emptyset$ and that $Y$ is an
  independent set in $G$.
* `Papers.arxiv_2202_06192.isIndepSet_succSetX_union_evenSetY_and_card`: the concluding
  independent-set and cardinality bounds on $X \cup Y$, including
  $|Y| \ge \lfloor n / 5 - 1 / 2 \rfloor$ and $|X \cup Y| > n / 5 \ge 9$ (`L310–312`).
* `isHamiltonian_of_isTough_four_of_isVertexConnected_of_p2UnionKP1_free`:
  **Theorem 1** (, `L132–134`), establishing that every $4$-tough, $2k$-connected,
  $(P_2 \cup kP_1)$-free finite simple graph ($k \ge 4$) is Hamiltonian.
* `Papers.arxiv_2202_06192.isHamiltonian_of_isTough_of_p2UnionKP1_free`: **Corollary 2**
  (, `L139–141`), establishing that every $k$-tough $(P_2 \cup kP_1)$-free graph
  ($k \ge 4$) on at least three vertices is Hamiltonian.
* `Papers.arxiv_2202_06192.shiShanConjecture_iff_forall_fintype`,
  `Papers.arxiv_2202_06192.isHamiltonian_of_shiShanConjecture`: equivalence of Conjecture 3
  (`L150–152`) with quantification over arbitrary finite vertex types and its universe-polymorphic
  conditional consequence.
* `Papers.arxiv_2202_06192.splitGraphWitness`,
  `Papers.arxiv_2202_06192.splitGraphWitness_satisfies_hypotheses`: the non-complete split-graph
  family $K_{k(k+1)} \vee \overline{K}_{k+1}$ ($k \ge 4$), jointly satisfying all hypotheses of
  Theorem 1 and Corollary 2 while containing an independent set of size $k + 1$ (so Chvátal–Erdős
  $(k + 1)P_1$-freeness does not apply).

## Source correspondence

Corresponds to `Hamiltonian_cycles_P2kP1_021122.tex`
(`arXiv:2202.06192v1`):

* Section 1, Theorem 1 (, L132–134):
  `isHamiltonian_of_isTough_four_of_isVertexConnected_of_p2UnionKP1_free`.
* Section 1, Corollary 2 (, L139–141):
  `isHamiltonian_of_isTough_of_p2UnionKP1_free`.
* Section 1, Conjecture 3 (L150–152): `shiShanConjecture_iff_forall_fintype`,
  `isHamiltonian_of_shiShanConjecture`.
* Section 2, Claim 4 (, L238–308):
  `claim4_no_edges_evenSetY_succSetX_and_isIndepSet`.
* Section 2, conclusion of Theorem 1 (L310–316):
  `isIndepSet_succSetX_union_evenSetY_and_card`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2202_06192

open Finset Function SimpleGraph

/-! ### 1. Claim 4 (, L238–308) -/

section Claim4

private lemma offset_eq_of_getVert_mod_eq {V : Type*} {G : SimpleGraph V} {w₀ : V}
    {c : G.Walk w₀ w₀} (hc : c.IsCycle) (i₀ : ℕ) {m₁ m₂ : ℕ}
    (hm₁ : m₁ < c.length) (hm₂ : m₂ < c.length)
    (heq : c.getVert ((i₀ + m₁) % c.length) = c.getVert ((i₀ + m₂) % c.length)) :
    m₁ = m₂ := by
  have hlen := hc.three_le_length
  have hmod_le : ∀ m, m % c.length ≤ c.length - 1 :=
    fun m ↦ Nat.le_pred_of_lt (Nat.mod_lt m (by omega))
  have hmod : (i₀ + m₁) % c.length = (i₀ + m₂) % c.length :=
    hc.getVert_injOn' (hmod_le _) (hmod_le _) heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdvd : c.length ∣ ((i₀ + m₂) - (i₀ + m₁)) :=
      (Nat.modEq_iff_dvd' (by omega)).mp hmod
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  · have hdvd : c.length ∣ ((i₀ + m₁) - (i₀ + m₂)) :=
      (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

private lemma attachOffset_le_of_le {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w₀ : V}
    {c : G.Walk w₀ w₀} (hc : c.IsCycle) (x : V) (k : ℕ)
    {r₁ r₂ : Fin (cycleNeighbors c x).card} (hle : r₁ ≤ r₂) :
    attachOffset hc x k r₁ ≤ attachOffset hc x k r₂ := by
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact (strictMono_attachOffset hc x k hlt).le
  · exact le_rfl

private lemma add_mod_sub_eq {L i₀ d q : ℕ} (hd : d ≤ q) :
    ((i₀ + d) % L + (q - d)) % L = (i₀ + q) % L := by
  rw [Nat.mod_add_mod, show i₀ + d + (q - d) = i₀ + q by omega]

/-- Crossed two-chord obstruction: for $a < b$ with $\mathrm{attachOffset}(b) < q$ and
$q + 1 < |C|$, consecutive vertices $u, v$ at offsets $q, q + 1$ cannot satisfy both
$u x_a^+ \in E(G)$ and $v x_b^+ \in E(G)$ on a longest cycle. -/
private lemma not_adj_crossed_of_lt {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w₀ : V}
    {c : G.Walk w₀ w₀} (hc : c.IsCycle)
    (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length)
    {x : V} (hx : x ∉ c.support) {k : ℕ}
    {a b : Fin (cycleNeighbors c x).card} (hab : a < b) {q : ℕ}
    (hbq : attachOffset hc x k b < q) (hqL : q + 1 < c.length)
    (hua : G.Adj
      (c.getVert ((cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, a.pos⟩) + q) % c.length))
      (c.cycleSucc (clockwiseAttach hc x k a)))
    (hvb : G.Adj
      (c.getVert ((cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, a.pos⟩) + (q + 1)) %
        c.length))
      (c.cycleSucc (clockwiseAttach hc x k b))) :
    False := by
  have hlen := hc.three_le_length
  have hab_off := strictMono_attachOffset hc x k hab
  let i₀ := cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, a.pos⟩)
  let ia := (i₀ + attachOffset hc x k a) % c.length
  let db := attachOffset hc x k b - attachOffset hc x k a
  let du := q - attachOffset hc x k a
  have hxa : G.Adj x (c.getVert ia) :=
    (clockwiseAttach_eq_getVert_offset hc x k a) ▸ adj_clockwiseAttach hc x k a
  have hxb : G.Adj x (c.getVert ((ia + db) % c.length)) := by
    rw [add_mod_sub_eq hab_off.le, ← clockwiseAttach_eq_getVert_offset hc x k b]
    exact adj_clockwiseAttach hc x k b
  have hua' : G.Adj (c.getVert ((ia + du) % c.length)) (c.getVert ((ia + 1) % c.length)) := by
    rw [add_mod_sub_eq (by omega), show (ia + 1) % c.length =
      (i₀ + (attachOffset hc x k a + 1)) % c.length by dsimp [ia]; rw [Nat.mod_add_mod,
      Nat.add_assoc], ← cycleSucc_clockwiseAttach_eq_getVert_offset hc x k a]
    exact hua
  have hvb' : G.Adj (c.getVert ((ia + (du + 1)) % c.length))
      (c.getVert ((ia + (db + 1)) % c.length)) := by
    have hv_eq : du + 1 = (q + 1) - attachOffset hc x k a := by dsimp [du]; omega
    have hb_eq : db + 1 = (attachOffset hc x k b + 1) - attachOffset hc x k a := by
      dsimp [db]; omega
    rw [hv_eq, hb_eq, add_mod_sub_eq (by omega), add_mod_sub_eq (by omega),
      ← cycleSucc_clockwiseAttach_eq_getVert_offset hc x k b]
    exact hvb
  obtain ⟨w, c', hc', hlt⟩ := exists_longer_cycle_crossed hc hx (Nat.mod_lt _ (by omega))
    (by omega) (by omega) (by omega) hxa hxb hua' hvb'
  exact absurd (hmax w c' hc') (by omega)

/-- Uncrossed two-chord obstruction: if $\mathrm{attachOffset}(a) < q < \mathrm{attachOffset}(b)$
and $\mathrm{attachOffset}(b) + 1 < |C|$, consecutive vertices $u, v$ at offsets $q, q + 1$ cannot
satisfy both $v x_a^+ \in E(G)$ and $u x_b^+ \in E(G)$ on a longest cycle. -/
private lemma not_adj_uncrossed_of_sep {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w₀ : V}
    {c : G.Walk w₀ w₀} (hc : c.IsCycle)
    (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length)
    {x : V} (hx : x ∉ c.support) {k : ℕ}
    {a b : Fin (cycleNeighbors c x).card} {q : ℕ}
    (haq : attachOffset hc x k a < q) (hqb : q < attachOffset hc x k b)
    (hbL : attachOffset hc x k b + 1 < c.length)
    (hva : G.Adj
      (c.getVert ((cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, a.pos⟩) + (q + 1)) %
        c.length))
      (c.cycleSucc (clockwiseAttach hc x k a)))
    (hub : G.Adj
      (c.getVert ((cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, a.pos⟩) + q) % c.length))
      (c.cycleSucc (clockwiseAttach hc x k b))) :
    False := by
  have hlen := hc.three_le_length
  let i₀ := cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, a.pos⟩)
  let ia := (i₀ + attachOffset hc x k a) % c.length
  let du := q - attachOffset hc x k a
  let db := attachOffset hc x k b - attachOffset hc x k a
  have hxa : G.Adj x (c.getVert ia) :=
    (clockwiseAttach_eq_getVert_offset hc x k a) ▸ adj_clockwiseAttach hc x k a
  have hxb : G.Adj x (c.getVert ((ia + db) % c.length)) := by
    rw [add_mod_sub_eq (by omega), ← clockwiseAttach_eq_getVert_offset hc x k b]
    exact adj_clockwiseAttach hc x k b
  have hub' : G.Adj (c.getVert ((ia + (db + 1)) % c.length))
      (c.getVert ((ia + du) % c.length)) := by
    have hb_eq : db + 1 = (attachOffset hc x k b + 1) - attachOffset hc x k a := by
      dsimp [db]; omega
    rw [hb_eq, add_mod_sub_eq (by omega), add_mod_sub_eq haq.le,
      ← cycleSucc_clockwiseAttach_eq_getVert_offset hc x k b]
    exact hub.symm
  have hav' : G.Adj (c.getVert ((ia + 1) % c.length))
      (c.getVert ((ia + (du + 1)) % c.length)) := by
    have hv_eq : du + 1 = (q + 1) - attachOffset hc x k a := by dsimp [du]; omega
    rw [show (ia + 1) % c.length = (i₀ + (attachOffset hc x k a + 1)) % c.length by
      dsimp [ia]; rw [Nat.mod_add_mod, Nat.add_assoc], hv_eq, add_mod_sub_eq (by omega),
      ← cycleSucc_clockwiseAttach_eq_getVert_offset hc x k a]
    exact hva.symm
  obtain ⟨w, c', hc', hlt⟩ := exists_longer_cycle_uncrossed hc hx (Nat.mod_lt _ (by omega))
    (by omega) (by omega) (by omega) hxa hxb hub' hav'
  exact absurd (hmax w c' hc') (by omega)

/-- Contradiction builder against $(P_2 \cup kP_1)$-freeness from an edge $w x_{r_0}^+$ with
$w \notin Z$ and an index set $S \subseteq \mathrm{Fin}\,t \setminus \{r_0\}$ of size $\ge k$
whose successor images have no edges to $w$. -/
private lemma false_of_adj_succ_of_card_le_no_adj {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w₀ : V} {c : G.Walk w₀ w₀} (hc : c.IsCycle) {x : V} {k : ℕ}
    (hfree : IsInducedFree (p2UnionKP1 k) G)
    (hZ_indep : G.IsIndepSet (succSetZ c x : Set V))
    {S : Finset (Fin (cycleNeighbors c x).card)} (hS_card : k ≤ S.card)
    {r₀ : Fin (cycleNeighbors c x).card} (hr₀ : r₀ ∉ S)
    {w : V} (hw_not_Z : w ∉ succSetZ c x)
    (hadj : G.Adj w (c.cycleSucc (clockwiseAttach hc x k r₀)))
    (hno_w : ∀ r ∈ S, ¬ G.Adj w (c.cycleSucc (clockwiseAttach hc x k r))) :
    False := by
  let z : Fin (cycleNeighbors c x).card → V := fun r ↦ c.cycleSucc (clockwiseAttach hc x k r)
  have hz_inj : Function.Injective z :=
    hc.cycleSucc_injective.comp (clockwiseAttach_injective hc x k)
  let I : Finset V := S.image z
  have hI_card : k ≤ I.card := by rwa [card_image_of_injective S hz_inj]
  have hI_sub : (I : Set V) ⊆ (succSetZ c x : Set V) := by
    intro y hy
    obtain ⟨r, -, rfl⟩ := mem_image.mp hy
    exact (mem_succSetZ_iff_clockwiseAttach hc x k).mpr ⟨r, rfl⟩
  have hI_indep : G.IsIndepSet (I : Set V) := hZ_indep.mono hI_sub
  have hw_not_I : w ∉ I := fun hm ↦ hw_not_Z (hI_sub hm)
  have hz₀_not_I : z r₀ ∉ I := fun hm ↦ by
    obtain ⟨r, hrS, hrz⟩ := mem_image.mp hm
    exact hr₀ (hz_inj hrz ▸ hrS)
  have hno_u : ∀ y ∈ I, ¬ G.Adj w y := fun y hy ↦ by
    obtain ⟨r, hrS, rfl⟩ := mem_image.mp hy
    exact hno_w r hrS
  have hno_v : ∀ y ∈ I, ¬ G.Adj (z r₀) y := fun y hy hadj' ↦
    hZ_indep ((mem_succSetZ_iff_clockwiseAttach hc x k).mpr ⟨r₀, rfl⟩) (hI_sub hy) hadj'.ne hadj'
  obtain ⟨emb⟩ := nonempty_p2UnionKP1_embedding_of_adj_of_isIndepSet hadj hI_card hI_indep
    hw_not_I hz₀_not_I hno_u hno_v
  exact (isInducedFree_iff.mp hfree).false emb

/-- Inductive step along $x_{k+1}^+ \dots x_1^-$: for any offset $q$ strictly between
$x_{k+1}^+$ and $x_1^-$ (`attachOffset k + 2 ≤ q` and `q + 1 < c.length`), if
$u = c.\mathrm{getVert}(i_0 + q)$ has at least two neighbors in $X$, then
$v = c.\mathrm{getVert}(i_0 + q + 1)$ has no neighbors in $X$. -/
private lemma no_neighbors_succSetX_step {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hconn : G.IsVertexConnected (2 * k : ℕ)) (hfree : IsInducedFree (p2UnionKP1 k) G)
    {w₀ : V} {c : G.Walk w₀ w₀} (hc : c.IsCycle)
    (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length)
    {x : V} (hx : x ∉ c.support)
    {ht : 0 < (cycleNeighbors c x).card} {hk_lt : k < (cycleNeighbors c x).card} {q : ℕ}
    (hq_ge : attachOffset hc x k ⟨k, hk_lt⟩ + 2 ≤ q) (hq_lt : q + 1 < c.length)
    (hu2 : 2 ≤ ((succSetX hc x k).filter (G.Adj
      (c.getVert ((cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, ht⟩) + q) %
        c.length)))).card) :
    ∀ w ∈ succSetX hc x k, ¬ G.Adj
      (c.getVert ((cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, ht⟩) + (q + 1)) %
        c.length)) w := by
  intro w₀' hw₀' hvw₀
  have ht_ge : 2 * k ≤ (cycleNeighbors c x).card :=
    (two_mul_le_card_cycleNeighbors hc hmax hconn hfree hx).1
  have hZ_indep : G.IsIndepSet (succSetZ c x : Set V) :=
    isIndepSet_succSetZ hc hmax hconn hfree hx
  have hX_sub_Z : succSetX hc x k ⊆ succSetZ c x := succSetX_subset_succSetZ hc x k
  have hX_indep : G.IsIndepSet (succSetX hc x k : Set V) :=
    hZ_indep.mono (Finset.coe_subset.mpr hX_sub_Z)
  have hX_card : (succSetX hc x k).card = k + 1 := card_succSetX hc x hk_lt
  obtain ⟨-, hlast_lt⟩ := attachOffset_add_one_lt_of_longest_cycle hc hmax hconn hfree hx
  let i₀ := cycleIdx hc (clockwiseAttach_mem_support hc x k ⟨0, ht⟩)
  let u := c.getVert ((i₀ + q) % c.length)
  let v := c.getVert ((i₀ + (q + 1)) % c.length)
  have hsucc_u : c.cycleSucc u = v := by
    dsimp [u, v]; rw [hc.cycleSucc_getVert_mod, Nat.add_assoc]
  have hoff_lt_q : ∀ r : Fin (cycleNeighbors c x).card, r.val ≤ k →
      attachOffset hc x k r + 2 ≤ q := fun r hr ↦ by
    have := attachOffset_le_of_le hc x k (r₂ := ⟨k, hk_lt⟩) (Fin.le_def.mpr hr); omega
  have hv_not_X : v ∉ succSetX hc x k := fun hvX ↦ by
    obtain ⟨r, hrk, hr_eq⟩ := (mem_succSetX hc).mp hvX
    rw [cycleSucc_clockwiseAttach_eq_getVert_offset hc x k r] at hr_eq
    have := hoff_lt_q r hrk
    have := offset_eq_of_getVert_mod_eq hc i₀ (by omega) hq_lt hr_eq; omega
  have hv2 : 2 ≤ ((succSetX hc x k).filter (G.Adj v)).card :=
    two_le_card_filter_adj_of_adj_mem_indep hfree hX_indep hX_card hw₀' hv_not_X hvw₀
  have hu_not_Z : u ∉ succSetZ c x := fun huZ ↦ by
    obtain ⟨w₁, hw₁⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < 2) hu2)
    rw [mem_filter] at hw₁
    exact hZ_indep huZ (hX_sub_Z hw₁.1) hw₁.2.ne hw₁.2
  have hnot_xu : ¬ G.Adj x u := fun hxu ↦ by
    obtain ⟨r₀, hr₀k, hr₀_eq⟩ := (mem_succSetX hc).mp hw₀'
    have hne : clockwiseAttach hc x k r₀ ≠ u := fun heq ↦ by
      rw [clockwiseAttach_eq_getVert_offset hc x k r₀] at heq
      have := hoff_lt_q r₀ hr₀k
      have := offset_eq_of_getVert_mod_eq hc i₀ (by omega) (by omega) heq; omega
    have hsucc_adj : G.Adj (c.cycleSucc (clockwiseAttach hc x k r₀)) (c.cycleSucc u) := by
      rw [hr₀_eq, hsucc_u]; exact hvw₀.symm
    obtain ⟨y, c', hc', hlt⟩ := exists_longer_cycle_of_adj_succ hc hx
      (clockwiseAttach_mem_support hc x k r₀) (c.getVert_mem_support _) hne
      (adj_clockwiseAttach hc x k r₀) hxu hsucc_adj
    exact absurd (hmax y c' hc') (by omega)
  have hu_not_N : u ∉ cycleNeighbors c x := fun huN ↦ hnot_xu (mem_cycleNeighbors.mp huN).2
  have hoff_ne_q : ∀ r : Fin (cycleNeighbors c x).card, attachOffset hc x k r ≠ q :=
    fun r hrq ↦ hu_not_N (by
      rw [← show clockwiseAttach hc x k r = u by
        rw [clockwiseAttach_eq_getVert_offset hc x k r, hrq]]
      exact clockwiseAttach_mem_cycleNeighbors hc x k r)
  have hv_not_Z : v ∉ succSetZ c x := fun hvZ ↦ by
    obtain ⟨r, hr_eq⟩ := (mem_succSetZ_iff_clockwiseAttach hc x k).mp hvZ
    rw [← hsucc_u] at hr_eq
    exact hu_not_N (hc.cycleSucc_injective hr_eq ▸ clockwiseAttach_mem_cycleNeighbors hc x k r)
  let z : Fin (cycleNeighbors c x).card → V := fun r ↦ c.cycleSucc (clockwiseAttach hc x k r)
  have hz_inj : Function.Injective z :=
    hc.cycleSucc_injective.comp (clockwiseAttach_injective hc x k)
  let IdxU : Finset (Fin (cycleNeighbors c x).card) :=
    Finset.univ.filter (fun r ↦ r.val ≤ k ∧ G.Adj u (z r))
  let IdxV : Finset (Fin (cycleNeighbors c x).card) :=
    Finset.univ.filter (fun r ↦ r.val ≤ k ∧ G.Adj v (z r))
  have himg_filter : ∀ w : V,
      ((Finset.univ.filter (fun r : Fin (cycleNeighbors c x).card ↦
        r.val ≤ k ∧ G.Adj w (z r))).image z) = (succSetX hc x k).filter (G.Adj w) := fun w ↦ by
    ext y; simp only [mem_image, mem_filter, mem_univ, true_and, mem_succSetX]
    exact ⟨fun ⟨r, ⟨hrk, hadj⟩, hry⟩ ↦ ⟨⟨r, hrk, hry⟩, hry ▸ hadj⟩,
      fun ⟨⟨r, hrk, hry⟩, hadj⟩ ↦ ⟨r, ⟨hrk, by rwa [show z r = y from hry]⟩, hry⟩⟩
  have hIdxU_card : 2 ≤ IdxU.card := by
    rw [← card_image_of_injective IdxU hz_inj]; simpa [IdxU, himg_filter u] using hu2
  have hIdxV_card : 2 ≤ IdxV.card := by
    rw [← card_image_of_injective IdxV hz_inj]; simpa [IdxV, himg_filter v] using hv2
  by_cases h2 : 2 ≤ (IdxU ∩ IdxV).card
  · -- Case 1 (`L258–260`): `|N(u) ∩ N(v) ∩ X| ≥ 2`
    obtain ⟨a, b, ha, hb, hab⟩ := one_lt_card_iff.mp (by omega : 1 < (IdxU ∩ IdxV).card)
    rw [mem_inter] at ha hb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have := hoff_lt_q b (mem_filter.mp hb.2).2.1
      exact not_adj_crossed_of_lt hc hmax hx hlt (by omega) hq_lt
        (mem_filter.mp ha.1).2.2 (mem_filter.mp hb.2).2.2
    · have := hoff_lt_q a (mem_filter.mp ha.2).2.1
      exact not_adj_crossed_of_lt hc hmax hx hgt (by omega) hq_lt
        (mem_filter.mp hb.1).2.2 (mem_filter.mp ha.2).2.2
  · by_cases h1 : (IdxU ∩ IdxV).card = 1
    · -- Case 2 (`L262–288`): `|N(u) ∩ N(v) ∩ X| = 1`
      obtain ⟨i, hi_eq⟩ := card_eq_one.mp h1
      have hi_mem : i ∈ IdxU ∩ IdxV := hi_eq ▸ mem_singleton_self i
      rw [mem_inter] at hi_mem
      obtain ⟨hik, hui⟩ := (mem_filter.mp hi_mem.1).2
      obtain ⟨-, hvi⟩ := (mem_filter.mp hi_mem.2).2
      have hi_off : attachOffset hc x k i < q := by have := hoff_lt_q i hik; omega
      let Rest : Finset (Fin (cycleNeighbors c x).card) := Finset.univ.erase i
      have hRest_card : 2 * k - 1 ≤ Rest.card := by
        have hcard := card_erase_of_mem (mem_univ i); rw [card_fin] at hcard; dsimp [Rest]; omega
      let Mid := Rest.filter (fun r ↦ i < r ∧ attachOffset hc x k r < q)
      let Out := Rest.filter (fun r ↦ ¬ (i < r ∧ attachOffset hc x k r < q))
      have hpart : Mid.card + Out.card = Rest.card :=
        card_filter_add_card_filter_not (s := Rest) _
      rcases (by omega : k ≤ Mid.card ∨ k ≤ Out.card) with hMid | hOut
      · refine false_of_adj_succ_of_card_le_no_adj hc hfree hZ_indep hMid
          (fun hm ↦ notMem_erase i _ (mem_of_mem_filter i hm)) hv_not_Z hvi fun r hr hvr ↦ ?_
        obtain ⟨-, hir, hrq⟩ := mem_filter.mp hr
        exact not_adj_crossed_of_lt hc hmax hx hir hrq hq_lt hui hvr
      · refine false_of_adj_succ_of_card_le_no_adj hc hfree hZ_indep hOut
          (fun hm ↦ notMem_erase i _ (mem_of_mem_filter i hm)) hu_not_Z hui fun r hr hur ↦ ?_
        obtain ⟨hr_rest, hnot_mid⟩ := mem_filter.mp hr
        rcases lt_or_gt_of_ne (ne_of_mem_erase hr_rest) with hlt | hgt
        · exact not_adj_crossed_of_lt hc hmax hx hlt hi_off hq_lt hur hvi
        · have hqr : q < attachOffset hc x k r :=
            lt_of_le_of_ne (not_lt.mp fun hlt_q ↦ hnot_mid ⟨hgt, hlt_q⟩) (hoff_ne_q r).symm
          exact not_adj_uncrossed_of_sep hc hmax hx hi_off hqr (hlast_lt r) hvi hur
    · -- Case 3 (`L290–302`): `|N(u) ∩ N(v) ∩ X| = 0`
      have h0 : IdxU ∩ IdxV = ∅ := card_eq_zero.mp (by omega)
      have hU_ne : IdxU.Nonempty := card_pos.mp (by omega)
      have hV_ne : IdxV.Nonempty := card_pos.mp (by omega)
      let s := IdxU.min' hU_ne
      let ℓ := IdxV.max' hV_ne
      have hsU : s ∈ IdxU := min'_mem IdxU hU_ne
      have hℓV : ℓ ∈ IdxV := max'_mem IdxV hV_ne
      obtain ⟨hsk, hus⟩ := (mem_filter.mp hsU).2
      obtain ⟨hℓk, hvℓ⟩ := (mem_filter.mp hℓV).2
      have hs_off : attachOffset hc x k s < q := by have := hoff_lt_q s hsk; omega
      have hℓ_off : attachOffset hc x k ℓ < q := by have := hoff_lt_q ℓ hℓk; omega
      have hs_ne_ℓ : s ≠ ℓ := fun heq ↦ by
        have hmem : s ∈ IdxU ∩ IdxV := mem_inter.mpr ⟨hsU, heq ▸ hℓV⟩
        rw [h0] at hmem; exact notMem_empty s hmem
      have hℓs : ℓ < s := (lt_or_gt_of_ne hs_ne_ℓ).elim
        (fun hslt ↦ (not_adj_crossed_of_lt hc hmax hx hslt hℓ_off hq_lt hus hvℓ).elim) id
      let P1 : Finset (Fin (cycleNeighbors c x).card) :=
        Finset.univ.filter (fun r ↦ r < s ∨ q < attachOffset hc x k r)
      let P2 : Finset (Fin (cycleNeighbors c x).card) :=
        Finset.univ.filter (fun r ↦ ¬ (r < s ∨ q < attachOffset hc x k r))
      have hP_sum : P1.card + P2.card = (cycleNeighbors c x).card := by
        simpa [P1, P2] using card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (cycleNeighbors c x).card)))
          (fun r ↦ r < s ∨ q < attachOffset hc x k r)
      rcases (by omega : k ≤ P1.card ∨ k ≤ P2.card) with hP1 | hP2
      · have hs_not_P1 : s ∉ P1 := by
          simp only [P1, mem_filter, mem_univ, true_and, lt_irrefl, false_or, not_lt]
          exact hs_off.le
        refine false_of_adj_succ_of_card_le_no_adj hc hfree hZ_indep hP1 hs_not_P1 hu_not_Z hus
          fun r hr hur ↦ ?_
        rcases (mem_filter.mp hr).2 with hrs | hqr
        · have hrk : r.val ≤ k := by have : r.val < s.val := hrs; omega
          exact not_le_of_gt hrs (min'_le IdxU r (mem_filter.mpr ⟨mem_univ r, hrk, hur⟩))
        · exact not_adj_uncrossed_of_sep hc hmax hx hℓ_off hqr (hlast_lt r) hvℓ hur
      · have hℓ_not_P2 : ℓ ∉ P2 := by
          simp only [P2, mem_filter, mem_univ, true_and, not_not]; exact .inl hℓs
        refine false_of_adj_succ_of_card_le_no_adj hc hfree hZ_indep hP2 hℓ_not_P2 hv_not_Z hvℓ
          fun r hr hvr ↦ ?_
        have hnot_or := (mem_filter.mp hr).2
        push Not at hnot_or
        obtain ⟨hsr, hrq_le⟩ := hnot_or
        have hrq : attachOffset hc x k r < q := lt_of_le_of_ne hrq_le (hoff_ne_q r)
        by_cases hrk : r.val ≤ k
        · exact not_lt_of_ge (le_max' IdxV r (mem_filter.mpr ⟨mem_univ r, hrk, hvr⟩))
            (lt_of_lt_of_le hℓs hsr)
        · exact not_adj_crossed_of_lt hc hmax hx (Fin.lt_def.mpr (by omega)) hrq hq_lt hus hvr

/-- For any longest cycle $C$ of a $2k$-connected $(P_2 \cup kP_1)$-free graph ($k \ge 1$) and any
off-cycle vertex $x \notin V(C)$, no vertex of $Y = \mathrm{evenSetY}$ is adjacent to any vertex of
$X = \mathrm{succSetX}$, and consequently $Y$ is an independent set in $G$. -/
theorem claim4_no_edges_evenSetY_succSetX_and_isIndepSet
    {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} (hk1 : 1 ≤ k) (hconn : G.IsVertexConnected (2 * k : ℕ))
    (hfree : IsInducedFree (p2UnionKP1 k) G) {w₀ : V} {c : G.Walk w₀ w₀} (hc : c.IsCycle)
    (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length)
    {x : V} (hx : x ∉ c.support) :
    (∀ y ∈ evenSetY hc x k, ∀ z ∈ succSetX hc x k, ¬ G.Adj y z) ∧
      G.IsIndepSet (evenSetY hc x k : Set V) := by
  classical
  have ht_ge : 2 * k ≤ (cycleNeighbors c x).card :=
    (two_mul_le_card_cycleNeighbors hc hmax hconn hfree hx).1
  have ht : 0 < (cycleNeighbors c x).card := by omega
  have hk_lt : k < (cycleNeighbors c x).card := by omega
  have hZ_indep : G.IsIndepSet (succSetZ c x : Set V) :=
    isIndepSet_succSetZ hc hmax hconn hfree hx
  have hX_indep : G.IsIndepSet (succSetX hc x k : Set V) :=
    hZ_indep.mono (Finset.coe_subset.mpr (succSetX_subset_succSetZ hc x k))
  have hX_card : (succSetX hc x k).card = k + 1 := card_succSetX hc x hk_lt
  obtain ⟨hsum_h, hvert_eq⟩ := internalLenH_and_vertY_offset hc hmax hk1 hconn hfree hx
  obtain ⟨hadj_y1, -, hadj_y⟩ := adj_and_cycleSucc_internalVertY hc x hk_lt
  obtain ⟨-, hnot_mem_X, hdisj_YX, -⟩ :=
    card_evenSetY_and_disjoint_succSetX hc hmax hk1 hconn hfree hx
  have hstep_all : ∀ r < internalLenH hc x k / 2,
      ∀ z ∈ succSetX hc x k, ¬ G.Adj (internalVertY hc x k (2 * (r + 1))) z := by
    intro r
    induction r with
    | zero =>
      intro hr0
      have hx_mem : c.cycleSucc (clockwiseAttach hc x k ⟨k, hk_lt⟩) ∈ succSetX hc x k :=
        (mem_succSetX hc).mpr ⟨⟨k, hk_lt⟩, le_rfl, rfl⟩
      have hy1_two : 2 ≤ ((succSetX hc x k).filter (G.Adj (internalVertY hc x k 1))).card :=
        two_le_card_filter_adj_of_adj_mem_indep hfree hX_indep hX_card hx_mem
          (hnot_mem_X 1 (by omega) (by omega)) hadj_y1
      rw [hvert_eq 1] at hy1_two
      rw [show 2 * (0 + 1) = 2 by rfl, hvert_eq 2]
      exact no_neighbors_succSetX_step hconn hfree hc hmax hx le_rfl (by omega) hy1_two
    | succ r ih =>
      intro hr1
      have hy_odd_two : 2 ≤ ((succSetX hc x k).filter
          (G.Adj (internalVertY hc x k (2 * (r + 1) + 1)))).card :=
        two_le_card_filter_adj_of_adj_of_no_neighbors_in_indep hfree hX_indep hX_card
          (hnot_mem_X _ (by omega) (by omega)) (hnot_mem_X _ (by omega) (by omega))
          (hadj_y (2 * (r + 1))) (ih (by omega))
      let q := attachOffset hc x k ⟨k, hk_lt⟩ + 1 + (2 * (r + 1) + 1)
      rw [hvert_eq (2 * (r + 1) + 1)] at hy_odd_two
      rw [hvert_eq (2 * (r + 1 + 1)),
        show attachOffset hc x k ⟨k, hk_lt⟩ + 1 + 2 * (r + 1 + 1) = q + 1 by dsimp [q]; omega]
      exact no_neighbors_succSetX_step hconn hfree hc hmax hx (by dsimp [q]; omega)
        (by dsimp [q]; omega) hy_odd_two
  have hno_YX : ∀ y ∈ evenSetY hc x k, ∀ z ∈ succSetX hc x k, ¬ G.Adj y z := by
    intro y hy z hz
    obtain ⟨r, hr, rfl⟩ := (mem_evenSetY hc).mp hy
    exact hstep_all r hr z hz
  refine ⟨hno_YX, isIndepSet_of_disjoint_no_edges_to_indep hfree hX_indep hX_card
    (Finset.disjoint_coe.mpr hdisj_YX) fun y hy z hz ↦ hno_YX y hy z hz⟩

end Claim4

/-! ### 2. Independent-Set Cardinality Bound, Theorem 1, Corollary 2, and Conjecture 3 -/

/-- Under $k \ge 4$, $4$-toughness, $2k$-connectedness, $(P_2 \cup kP_1)$-freeness, and
non-Hamiltonicity with a longest cycle $C$ and off-cycle vertex $x \notin V(C)$, $X \cup Y$ is an
independent set in $G$, $|Y| \ge \lfloor n / 5 - 1 / 2 \rfloor$, and $|X \cup Y| > n / 5 \ge 9$
(so $5 |X \cup Y| > n$ and $|X \cup Y| \ge 10$). -/
theorem isIndepSet_succSetX_union_evenSetY_and_card
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} (hk : 4 ≤ k) (htough : G.IsTough 4)
    (hconn : G.IsVertexConnected (2 * k : ℕ))
    (hfree : IsInducedFree (p2UnionKP1 k) G) (hnot : ¬ G.IsHamiltonian)
    {w₀ : V} {c : G.Walk w₀ w₀} (hc : c.IsCycle)
    (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length)
    {x : V} (hx : x ∉ c.support) :
    G.IsIndepSet (((succSetX hc x k ∪ evenSetY hc x k : Finset V) : Set V)) ∧
      ⌊(Fintype.card V : ℝ) / 5 - 1 / 2⌋ ≤ ((evenSetY hc x k).card : ℤ) ∧
      Fintype.card V < 5 * (succSetX hc x k ∪ evenSetY hc x k).card ∧
      10 ≤ (succSetX hc x k ∪ evenSetY hc x k).card := by
  have hk1 : 1 ≤ k := by omega
  have hn45 : 45 ≤ Fintype.card V := by
    classical
    exact (five_mul_two_mul_add_one_le_card_of_not_isHamiltonian hk htough hconn hnot).2.2.2.2
  have hC_len : 4 * Fintype.card V ≤ 5 * c.length :=
    (claim3_cycle_length_ge_four_fifths hk htough hconn hfree hnot hc hmax).1
  have ht_ge : 2 * k ≤ (cycleNeighbors c x).card :=
    (two_mul_le_card_cycleNeighbors hc hmax hconn hfree hx).1
  have hcard_X : (succSetX hc x k).card = k + 1 := card_succSetX hc x (by omega)
  obtain ⟨hcard_Y, -, hdisj_YX, hL_le_2h⟩ :=
    card_evenSetY_and_disjoint_succSetX hc hmax hk1 hconn hfree hx
  obtain ⟨hno_YX, hY_indep⟩ :=
    claim4_no_edges_evenSetY_succSetX_and_isIndepSet hk1 hconn hfree hc hmax hx
  have hX_indep : G.IsIndepSet (succSetX hc x k : Set V) :=
    (isIndepSet_succSetZ hc hmax hconn hfree hx).mono
      (Finset.coe_subset.mpr (succSetX_subset_succSetZ hc x k))
  have hXY_indep : G.IsIndepSet (((succSetX hc x k ∪ evenSetY hc x k : Finset V) : Set V)) := by
    intro u hu v hv huv hadj
    rw [mem_coe, mem_union] at hu hv
    rcases hu with huX | huY <;> rcases hv with hvX | hvY
    · exact hX_indep huX hvX huv hadj
    · exact hno_YX v hvY u huX hadj.symm
    · exact hno_YX u huY v hvX hadj
    · exact hY_indep huY hvY huv hadj
  have hcard_union :
      (succSetX hc x k ∪ evenSetY hc x k).card = (k + 1) + internalLenH hc x k / 2 := by
    rw [card_union_of_disjoint hdisj_YX.symm, hcard_X, hcard_Y]
  have hnat_y : 2 * Fintype.card V < 10 * (evenSetY hc x k).card + 15 := by omega
  have hfloor_lt :
      ⌊(Fintype.card V : ℝ) / 5 - 1 / 2⌋ < ((evenSetY hc x k).card : ℤ) + 1 := by
    rw [Int.floor_lt]
    have hreal : (2 : ℝ) * (Fintype.card V : ℝ) <
        10 * ((evenSetY hc x k).card : ℝ) + 15 := by exact_mod_cast hnat_y
    push_cast
    linarith
  exact ⟨hXY_indep, by omega, by omega, by omega⟩

/-- Main Hamiltonicity criterion (Shi–Shan, 2022): for every integer $k \ge 4$, every $4$-tough
and $2k$-connected $(P_2 \cup kP_1)$-free finite simple graph is Hamiltonian. -/
theorem isHamiltonian_of_isTough_four_of_isVertexConnected_of_p2UnionKP1_free
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} (hk : 4 ≤ k) (htough : G.IsTough 4)
    (hconn : G.IsVertexConnected (2 * k : ℕ))
    (hfree : IsInducedFree (p2UnionKP1 k) G) :
    G.IsHamiltonian := by
  by_contra hnot
  obtain ⟨w₀, c, hc, hmax, x, hx⟩ :=
    exists_longest_cycle_of_isVertexConnected (by omega : 1 ≤ k) hconn hnot
  obtain ⟨hXY_indep, -, hlt5, h10⟩ :=
    isIndepSet_succSetX_union_evenSetY_and_card hk htough hconn hfree hnot hc hmax hx
  have hle := htough.mul_card_le_card_of_isIndepSet hXY_indep (by omega)
  have hlt_real : (Fintype.card V : ℝ) <
      5 * ((succSetX hc x k ∪ evenSetY hc x k).card : ℝ) := by exact_mod_cast hlt5
  linarith

/-- Toughness Hamiltonicity criterion (Shi–Shan, 2022): for every integer $k \ge 4$, every
$k$-tough $(P_2 \cup kP_1)$-free finite simple graph on at least three vertices is Hamiltonian. -/
theorem isHamiltonian_of_isTough_of_p2UnionKP1_free
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} (hk : 4 ≤ k) (hn : 3 ≤ Fintype.card V)
    (htough : G.IsTough k) (hfree : IsInducedFree (p2UnionKP1 k) G) :
    G.IsHamiltonian := by
  by_cases htop : G = ⊤
  · exact htop ▸ isHamiltonian_top hn
  · have hconn : G.IsVertexConnected (2 * k : ℕ) :=
      isVertexConnected_two_mul_of_isTough_nat htough htop
    have htough4 : G.IsTough 4 := htough.anti (by exact_mod_cast hk)
    exact isHamiltonian_of_isTough_four_of_isVertexConnected_of_p2UnionKP1_free hk htough4 hconn
      hfree

private lemma isHamiltonian_of_iso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (h : G.IsHamiltonian) :
    H.IsHamiltonian := fun hcard ↦ by
  obtain ⟨a, p, hp⟩ := h (by rwa [Fintype.card_congr φ.toEquiv])
  exact ⟨φ a, p.map φ.toHom, hp.map φ.bijective⟩

/-- Universe-polymorphic conditional consequence of `ShiShanConjecture`: assuming
`ShiShanConjecture`, every $1$-tough, $2k$-connected, $(P_2 \cup kP_1)$-free finite simple graph
($k \ge 4$) on any `Fintype` vertex carrier is Hamiltonian. -/
theorem isHamiltonian_of_shiShanConjecture
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconj : ShiShanConjecture) {k : ℕ} (hk : 4 ≤ k)
    (htough : G.IsTough 1) (hconn : G.IsVertexConnected (2 * k : ℕ))
    (hfree : IsInducedFree (p2UnionKP1 k) G) :
    G.IsHamiltonian := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let φ : G.comap e.symm ≃g G := { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
  have htough' : (G.comap e.symm).IsTough 1 := φ.isTough_iff.mpr htough
  have hconn' : (G.comap e.symm).IsVertexConnected (2 * k : ℕ) :=
    φ.isVertexConnected_iff.mp hconn
  have hfree' : IsInducedFree (p2UnionKP1 k) (G.comap e.symm) :=
    (IsInducedFree.iso_iff φ).mpr hfree
  exact isHamiltonian_of_iso φ
    ((shiShanConjecture_iff.mp hconj) k hk (Fintype.card V) (G.comap e.symm)
      htough' hconn' hfree')

/-- Equivalence of `ShiShanConjecture` with quantification over all finite vertex types
`V : Type`. -/
theorem shiShanConjecture_iff_forall_fintype :
    ShiShanConjecture ↔
      ∀ (k : ℕ), 4 ≤ k → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        G.IsTough 1 → G.IsVertexConnected (2 * k : ℕ) → IsInducedFree (p2UnionKP1 k) G →
          G.IsHamiltonian :=
  ⟨fun hconj _ hk _ _ _ _ ht hc hf ↦ isHamiltonian_of_shiShanConjecture hconj hk ht hc hf,
    fun hall ↦ shiShanConjecture_iff.mpr fun k hk n G ht hc hf ↦ hall k hk (Fin n) G ht hc hf⟩

/-! ### 3. Non-Complete Split-Graph Witness Family $K_{k(k+1)} \vee \overline{K}_{k+1}$ -/

/-- The split join $K_{k(k+1)} \vee \overline{K}_{k+1}$ on
$\mathrm{Fin}\,(k(k + 1)) \oplus \mathrm{Fin}\,(k + 1)$, in which the left part forms a clique of
size $k(k + 1)$, the right part forms an independent set of size $k + 1$, and all cross edges are
present. -/
def splitGraphWitness (k : ℕ) : SimpleGraph (Fin (k * (k + 1)) ⊕ Fin (k + 1)) where
  Adj u v := u ≠ v ∧ (u.isLeft = true ∨ v.isLeft = true)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `splitGraphWitness`. -/
theorem splitGraphWitness_def (k : ℕ) :
    splitGraphWitness k =
      SimpleGraph.mk (fun u v : Fin (k * (k + 1)) ⊕ Fin (k + 1) ↦
        u ≠ v ∧ (u.isLeft = true ∨ v.isLeft = true))
        ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩ ⟨fun _ h ↦ h.1 rfl⟩ := by rfl

/-- Adjacency characterization of `splitGraphWitness`. -/
@[simp]
theorem splitGraphWitness_adj {k : ℕ} {u v : Fin (k * (k + 1)) ⊕ Fin (k + 1)} :
    (splitGraphWitness k).Adj u v ↔ u ≠ v ∧ (u.isLeft = true ∨ v.isLeft = true) := by rfl

/-- Decidable adjacency relation on `splitGraphWitness`. -/
instance instDecidableRelSplitGraphWitness (k : ℕ) :
    DecidableRel (splitGraphWitness k).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ (u.isLeft = true ∨ v.isLeft = true))
    splitGraphWitness_adj.symm

/-- **Intended-domain non-vacuity witness (`K_{k(k+1)} ∨ K̅_{k+1}`, `4 ≤ k`)**: for every integer
$k \ge 4$, `splitGraphWitness k` is non-complete, has at least three vertices, is $k$-tough (hence
$4$-tough) and $2k$-connected, is induced $(P_2 \cup kP_1)$-free, contains an independent set of
size $k + 1$ (so Chvátal–Erdős $(k + 1)P_1$-freeness fails), and is Hamiltonian. -/
theorem splitGraphWitness_satisfies_hypotheses {k : ℕ} (hk : 4 ≤ k) :
    splitGraphWitness k ≠ ⊤ ∧
      3 ≤ Fintype.card (Fin (k * (k + 1)) ⊕ Fin (k + 1)) ∧
      (splitGraphWitness k).IsTough k ∧
      (splitGraphWitness k).IsTough 4 ∧
      (splitGraphWitness k).IsVertexConnected (2 * k : ℕ) ∧
      IsInducedFree (p2UnionKP1 k) (splitGraphWitness k) ∧
      ¬ (splitGraphWitness k).IndepSetFree (k + 1) ∧
      (splitGraphWitness k).IsHamiltonian := by
  have hne_top : splitGraphWitness k ≠ ⊤ := fun htop ↦ by
    let u : Fin (k * (k + 1)) ⊕ Fin (k + 1) := Sum.inr ⟨0, by omega⟩
    let v : Fin (k * (k + 1)) ⊕ Fin (k + 1) := Sum.inr ⟨1, by omega⟩
    have huv : u ≠ v := by simp [u, v]
    have hadj : (splitGraphWitness k).Adj u v := by rw [htop]; exact (top_adj u v).mpr huv
    simp [u, v] at hadj
  have hcard : Fintype.card (Fin (k * (k + 1)) ⊕ Fin (k + 1)) = k * (k + 1) + (k + 1) := by
    simp
  have hn3 : 3 ≤ Fintype.card (Fin (k * (k + 1)) ⊕ Fin (k + 1)) := by
    rw [hcard]; nlinarith
  have htough_k : (splitGraphWitness k).IsTough k := by
    rw [isTough_iff]
    intro S hc2
    have hall_inl : ∀ a : Fin (k * (k + 1)), Sum.inl a ∈ S := by
      intro a
      by_contra ha
      have hreach : ∀ w : ↑Sᶜ,
          ((splitGraphWitness k).induce Sᶜ).Reachable ⟨Sum.inl a, ha⟩ w := fun w ↦
        if hw : (⟨Sum.inl a, ha⟩ : ↑Sᶜ) = w then hw ▸ Reachable.rfl
        else Adj.reachable (splitGraphWitness_adj.mpr ⟨Subtype.coe_ne_coe.mpr hw, .inl rfl⟩)
      have hpre : ((splitGraphWitness k).induce Sᶜ).Preconnected :=
        fun x y ↦ (hreach x).symm.trans (hreach y)
      have hle1 : Nat.card ((splitGraphWitness k).induce Sᶜ).ConnectedComponent ≤ 1 :=
        Finite.card_le_one_iff_subsingleton.mpr hpre.subsingleton_connectedComponent
      omega
    have hS_ge : k * (k + 1) ≤ S.ncard := by
      have hsub : Set.range (Sum.inl : Fin (k * (k + 1)) →
          Fin (k * (k + 1)) ⊕ Fin (k + 1)) ⊆ S := by
        rintro _ ⟨a, rfl⟩; exact hall_inl a
      have hr_card : (Set.range (Sum.inl : Fin (k * (k + 1)) →
          Fin (k * (k + 1)) ⊕ Fin (k + 1))).ncard = k * (k + 1) := by
        rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
          Fintype.card_fin]
      exact hr_card.symm.le.trans (Set.ncard_le_ncard hsub)
    have hSc_indep : (splitGraphWitness k).IsIndepSet Sᶜ := by
      intro u hu v hv _ hadj
      rcases u with a | a <;> rcases v with b | b
      · exact hu (hall_inl a)
      · exact hu (hall_inl a)
      · exact hv (hall_inl b)
      · simp at hadj
    have hSc_le : Sᶜ.ncard ≤ k + 1 := by
      have hsub_r : Sᶜ ⊆ Set.range (Sum.inr : Fin (k + 1) →
          Fin (k * (k + 1)) ⊕ Fin (k + 1)) := by
        rintro (a | b) hz
        · exact (hz (hall_inl a)).elim
        · exact ⟨b, rfl⟩
      have hr_card : (Set.range (Sum.inr : Fin (k + 1) →
          Fin (k * (k + 1)) ⊕ Fin (k + 1))).ncard = k + 1 := by
        rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
          Fintype.card_fin]
      exact (Set.ncard_le_ncard hsub_r).trans hr_card.le
    have hcomp_le : Nat.card ((splitGraphWitness k).induce Sᶜ).ConnectedComponent ≤ k + 1 := by
      rw [natCard_connectedComponent_induce_of_isIndepSet hSc_indep]
      exact hSc_le
    have hnat : k * Nat.card ((splitGraphWitness k).induce Sᶜ).ConnectedComponent ≤ S.ncard :=
      (Nat.mul_le_mul_left k hcomp_le).trans hS_ge
    exact_mod_cast hnat
  have htough_4 : (splitGraphWitness k).IsTough 4 := htough_k.anti (by exact_mod_cast hk)
  have hconn : (splitGraphWitness k).IsVertexConnected (2 * k : ℕ) :=
    isVertexConnected_two_mul_of_isTough_nat htough_k hne_top
  have hfree : IsInducedFree (p2UnionKP1 k) (splitGraphWitness k) := by
    rw [isInducedFree_iff]
    refine ⟨fun emb ↦ ?_⟩
    have hadj01 : (splitGraphWitness k).Adj (emb (Sum.inl 0)) (emb (Sum.inl 1)) :=
      emb.map_rel_iff.mpr (by simp [pathGraph_adj])
    have hleft := (splitGraphWitness_adj.mp hadj01).2
    let j₀ : Fin k := ⟨0, by omega⟩
    rcases hleft with h0 | h1
    · have hadj_r : (splitGraphWitness k).Adj (emb (Sum.inl 0)) (emb (Sum.inr j₀)) :=
        splitGraphWitness_adj.mpr ⟨emb.injective.ne (by simp), .inl h0⟩
      exact p2UnionKP1_not_adj_inl_inr 0 j₀ (emb.map_rel_iff.mp hadj_r)
    · have hadj_r : (splitGraphWitness k).Adj (emb (Sum.inl 1)) (emb (Sum.inr j₀)) :=
        splitGraphWitness_adj.mpr ⟨emb.injective.ne (by simp), .inl h1⟩
      exact p2UnionKP1_not_adj_inl_inr 1 j₀ (emb.map_rel_iff.mp hadj_r)
  have hnot_indepFree : ¬ (splitGraphWitness k).IndepSetFree (k + 1) := by
    let I : Finset (Fin (k * (k + 1)) ⊕ Fin (k + 1)) := Finset.univ.map Embedding.inr
    have hI_indep : (splitGraphWitness k).IsIndepSet (I : Set _) := by
      intro u hu v hv _ hadj
      rw [mem_coe, mem_map] at hu hv
      obtain ⟨a, -, rfl⟩ := hu
      obtain ⟨b, -, rfl⟩ := hv
      simp at hadj
    have hI_card : I.card = k + 1 := by simp [I]
    exact fun hfree_indep ↦ hfree_indep I ⟨hI_indep, hI_card⟩
  have hham : (splitGraphWitness k).IsHamiltonian := by
    refine isHamiltonian_of_dirac hn3 fun v ↦ ?_
    let S : Finset (Fin (k * (k + 1)) ⊕ Fin (k + 1)) := (Finset.univ.map Embedding.inl).erase v
    have hS_sub : S ⊆ (splitGraphWitness k).neighborFinset v := by
      intro w hw
      have hwv : w ≠ v := ne_of_mem_erase hw
      obtain ⟨a, -, rfl⟩ := mem_map.mp (mem_of_mem_erase hw)
      rw [mem_neighborFinset]
      exact splitGraphWitness_adj.mpr ⟨hwv.symm, .inr rfl⟩
    have hdeg_ge : S.card ≤ (splitGraphWitness k).degree v := by
      rw [← card_neighborFinset_eq_degree]
      exact card_le_card hS_sub
    have hS_card : k * (k + 1) ≤ S.card + 1 := by
      dsimp [S]
      by_cases hv : v ∈ (Finset.univ : Finset (Fin (k * (k + 1)))).map Embedding.inl
      · have h := card_erase_add_one hv; simp at h; omega
      · rw [erase_eq_of_notMem hv]; simp
    rw [hcard]
    nlinarith
  exact ⟨hne_top, hn3, htough_k, htough_4, hconn, hfree, hnot_indepFree, hham⟩

end Papers.arxiv_2202_06192
