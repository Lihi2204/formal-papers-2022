module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Devulapalli, Eddie Schoute, Aniruddha
   Bapat, Andrew M. Childs, Alexey V. Gorshkov, "Quantum Routing with Teleportation",
   arXiv:2204.04185, https://arxiv.org/abs/2204.04185, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033313. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04185.SparseRouting

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# General Teleportation Advantage Upper Bounds (Section 6.1 and Appendix B)

Formalizes Section 6.1 and Appendix B of *Quantum Routing with Teleportation* (`arXiv:2204.04185`):
- **Lemma 6.2 & Appendix B (`lem:diamBound`)**: the diameter–expansion tradeoff
  `diam(G) ≤ 2 * log (N / 2) / log (1 + c(G)) + 2` for every connected finite graph `G`.
- **Lemma 6.3 (`advdiam`)**: simulating each teleportation round via `SparseRouting` gives
  `adv(G, π) ≤ C_a * (√N + diam(G))` and `adv(G) ≤ C_a * (√N + diam(G))` (`4 ≤ a`).
- **Eq. (16) & Eq. (19) (`eq:n_cut`)**: `adv(G) ≤ 16 * N * c(G)` and `adv*(N) ≤ 16 * N` (`3 ≤ a`),
  plus the Section 6.5 poor-expander corollary.
- **Theorem 6.4 (`adv_bound`)**: balancing Eq. (19) against Lemma 6.2 + Lemma 6.3 at
  `c(G) = √(log N / N)` yields `maxTeleAdvantage a N ≤ (70 * a + 32) * √(N * log N)` (`3 ≤ N`,
  `4 ≤ a`).

## Main definitions

* `Papers.arxiv_2204_04185.graphCircle`, `graphDisk`: distance circles `C(v, k)` and disks
  `D(v, k)` used in Appendix B (`diamcproof`).

## Main results

* `Papers.arxiv_2204_04185.diam_le_two_mul_log_div_log_one_add_vertexExpansion`: **Lemma 6.2**
  (`lem:diamBound`, Eq. 18 / Appendix B).
* `Papers.arxiv_2204_04185.teleAdvantagePerm_le_sqrt_add_diam`,
  `Papers.arxiv_2204_04185.teleAdvantage_le_sqrt_add_diam`: **Lemma 6.3** (`advdiam`).
* `Papers.arxiv_2204_04185.teleAdvantage_le_mul_card_mul_vertexExpansion`,
  `Papers.arxiv_2204_04185.maxTeleAdvantage_le_mul_card`: Eq. (19) (`eq:n_cut`) and Eq. (16).
* `Papers.arxiv_2204_04185.maxTeleAdvantage_le_sqrt_mul_log`: **Theorem 6.4** (`adv_bound`).
-/

public section

namespace Papers.arxiv_2204_04185

open SimpleGraph

/-! ### 1. Appendix B & Lemma 6.2 (`lem:diamBound`): Diameter–Expansion Tradeoff -/

section DiameterExpansion

universe u

variable {V : Type u} [Fintype V]

/-- Circle `C(v, k) = {u ∈ V | dist(v, u) = k}` of radius `k` centered at `v` (Appendix B). -/
noncomputable def graphCircle (G : SimpleGraph V) (v : V) (k : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ G.dist v u = k

/-- Disk `D(v, k) = {u ∈ V | dist(v, u) ≤ k}` of radius `k` centered at `v` (Appendix B). -/
noncomputable def graphDisk (G : SimpleGraph V) (v : V) (k : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ G.dist v u ≤ k

theorem mem_graphCircle_iff {G : SimpleGraph V} {v u : V} {k : ℕ} :
    u ∈ graphCircle G v k ↔ G.dist v u = k := by
  classical
  simp [graphCircle]

theorem mem_graphDisk_iff {G : SimpleGraph V} {v u : V} {k : ℕ} :
    u ∈ graphDisk G v k ↔ G.dist v u ≤ k := by
  classical
  simp [graphDisk]

theorem graphDisk_zero_eq {G : SimpleGraph V} (hconn : G.Connected) (v : V) :
    graphDisk G v 0 = {v} := by
  ext u
  rw [mem_graphDisk_iff, Finset.mem_singleton, Nat.le_zero,
    SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
  exact ⟨fun h ↦ (h.resolve_right (not_not.mpr (hconn v u))).symm, fun h ↦ Or.inl h.symm⟩

theorem graphDisk_succ_eq [DecidableEq V] {G : SimpleGraph V} (v : V) (k : ℕ) :
    graphDisk G v (k + 1) = graphDisk G v k ∪ graphCircle G v (k + 1) := by
  ext u
  simp only [mem_graphDisk_iff, Finset.mem_union, mem_graphCircle_iff]
  omega

theorem disjoint_graphDisk_graphCircle (G : SimpleGraph V) (v : V) (k : ℕ) :
    Disjoint (graphDisk G v k) (graphCircle G v (k + 1)) := by
  rw [Finset.disjoint_left]
  intro u h1 h2
  rw [mem_graphDisk_iff] at h1
  rw [mem_graphCircle_iff] at h2
  omega

/-- On a connected graph, the vertex boundary `δ D(v, k)` equals the next circle `C(v, k + 1)`. -/
theorem vertexBoundary_graphDisk_eq [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (v : V) (k : ℕ) :
    vertexBoundary G (graphDisk G v k) = graphCircle G v (k + 1) := by
  ext w
  rw [mem_vertexBoundary_iff, mem_graphDisk_iff, mem_graphCircle_iff]
  constructor
  · rintro ⟨hgt, u, hu, hadj⟩
    rw [mem_graphDisk_iff] at hu
    have htri : G.dist v w ≤ G.dist v u + 1 := by
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v u
      have hle := G.dist_le (p.append (Walk.cons hadj Walk.nil))
      rw [Walk.length_append, Walk.length_cons, Walk.length_nil, hp] at hle
      exact hle
    omega
  · intro hdist
    refine ⟨by omega, ?_⟩
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v w
    let u := p.getVert k
    have hlt : k < p.length := by omega
    have hadj : G.Adj u w := by
      have h1 := p.adj_getVert_succ hlt
      have hlast : p.getVert (k + 1) = w := by
        rw [show k + 1 = p.length by omega, Walk.getVert_length]
      rwa [hlast] at h1
    have hu_dist : G.dist v u ≤ k := by
      have hgen : ∀ j ≤ p.length, G.dist v (p.getVert j) ≤ j := by
        intro j
        induction j with
        | zero => intro _; rw [Walk.getVert_zero, SimpleGraph.dist_self]
        | succ j ih =>
          intro hj
          have h1 := ih (by omega)
          have hadj' := p.adj_getVert_succ (by omega : j < p.length)
          obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist v (p.getVert j)
          have h2 := G.dist_le (q.append (Walk.cons hadj' Walk.nil))
          rw [Walk.length_append, Walk.length_cons, Walk.length_nil, hq] at h2
          omega
      exact hgen k (by omega)
    exact ⟨u, mem_graphDisk_iff.mpr hu_dist, hadj⟩

/-- **Lemma 6.2 & Appendix B (`lem:diamBound`, Eq. 18)**: for any connected simple graph `G` on
`N ≥ 2` vertices, `diam(G) ≤ 2 * log (N / 2) / log (1 + c(G)) + 2`. -/
theorem diam_le_two_mul_log_div_log_one_add_vertexExpansion [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    (G.diam : ℝ) ≤
      2 * Real.log ((Fintype.card V : ℝ) / 2) / Real.log (1 + vertexExpansion G) + 2 := by
  classical
  let N := Fintype.card V
  have hN2 : 2 ≤ N := hcard
  have hc_pos : 0 < vertexExpansion G := vertexExpansion_pos hconn hcard
  have hlog_pos : 0 < Real.log (1 + vertexExpansion G) := Real.log_pos (by linarith)
  have hhorizon : ∀ v : V, ∃ ρ : ℕ,
      2 * (graphDisk G v ρ).card ≤ N ∧
      N < 2 * (graphDisk G v (ρ + 1)).card ∧
      (ρ : ℝ) ≤ Real.log ((N : ℝ) / 2) / Real.log (1 + vertexExpansion G) := by
    intro v
    have hex : ∃ k : ℕ, N < 2 * (graphDisk G v k).card := by
      refine ⟨G.diam, ?_⟩
      have hed : G.ediam ≠ ⊤ := by
        let D : ℕ := Finset.univ.sup fun p : V × V ↦ G.dist p.1 p.2
        have hle : G.ediam ≤ (D : ℕ∞) := by
          rw [SimpleGraph.ediam]
          refine iSup_le fun x ↦ iSup_le fun y ↦ ?_
          rw [← (hconn x y).coe_dist_eq_edist]
          exact Nat.cast_le.mpr (Finset.le_sup (f := fun p : V × V ↦ G.dist p.1 p.2)
            (Finset.mem_univ (x, y)))
        exact ne_top_of_le_ne_top (ENat.natCast_ne_top D) hle
      have hall : graphDisk G v G.diam = Finset.univ := by
        ext u
        simp only [mem_graphDisk_iff, Finset.mem_univ, iff_true]
        exact G.dist_le_diam hed
      rw [hall, Finset.card_univ]; omega
    let k₀ := Nat.find hex
    have hk₀_gt : N < 2 * (graphDisk G v k₀).card := Nat.find_spec hex
    have hk₀_pos : 1 ≤ k₀ := by
      by_contra h0
      have hk0 : k₀ = 0 := by omega
      rw [hk0, graphDisk_zero_eq hconn, Finset.card_singleton] at hk₀_gt
      omega
    let ρ := k₀ - 1
    have hρ_succ : ρ + 1 = k₀ := by omega
    have hρ_le : 2 * (graphDisk G v ρ).card ≤ N := by
      have hmin := Nat.find_min hex (by omega : ρ < k₀)
      omega
    have hgrow : ∀ j ≤ ρ, (1 + vertexExpansion G) ^ j ≤ ((graphDisk G v j).card : ℝ) := by
      intro j
      induction j with
      | zero =>
        intro _
        rw [pow_zero, graphDisk_zero_eq hconn, Finset.card_singleton]
        norm_num
      | succ j ih =>
        intro hj
        have hDj_le : (graphDisk G v j).card ≤ (graphDisk G v ρ).card := by
          apply Finset.card_le_card
          intro u hu
          rw [mem_graphDisk_iff] at hu ⊢
          omega
        have hDj_half : 2 * (graphDisk G v j).card ≤ N := by omega
        have hDj_ne : (graphDisk G v j).Nonempty := ⟨v, by simp [mem_graphDisk_iff]⟩
        have hDj_compl : (graphDisk G v j)ᶜ.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hsum := Finset.card_add_card_compl (graphDisk G v j)
          rw [hemp, Finset.card_empty] at hsum
          omega
        have hmin_eq : min (graphDisk G v j).card (graphDisk G v j)ᶜ.card =
            (graphDisk G v j).card := by
          apply min_eq_left
          have hsum := Finset.card_add_card_compl (graphDisk G v j)
          omega
        have hexp := vertexExpansion_mul_min_le (G := G) hDj_ne hDj_compl
        rw [hmin_eq, vertexBoundary_graphDisk_eq hconn v j] at hexp
        have hcard_succ : (graphDisk G v (j + 1)).card =
            (graphDisk G v j).card + (graphCircle G v (j + 1)).card := by
          rw [graphDisk_succ_eq,
            Finset.card_union_of_disjoint (disjoint_graphDisk_graphCircle G v j)]
        have hstep : (1 + vertexExpansion G) * ((graphDisk G v j).card : ℝ) ≤
            ((graphDisk G v (j + 1)).card : ℝ) := by
          rw [hcard_succ, Nat.cast_add]
          linarith
        calc (1 + vertexExpansion G) ^ (j + 1)
            = (1 + vertexExpansion G) * (1 + vertexExpansion G) ^ j := by ring
          _ ≤ (1 + vertexExpansion G) * ((graphDisk G v j).card : ℝ) := by
              have h1 : 0 ≤ 1 + vertexExpansion G := by linarith
              exact mul_le_mul_of_nonneg_left (ih (by omega)) h1
          _ ≤ ((graphDisk G v (j + 1)).card : ℝ) := hstep
    have hpow_le : (1 + vertexExpansion G) ^ ρ ≤ (N : ℝ) / 2 := by
      have h1 := hgrow ρ le_rfl
      have h2 : ((graphDisk G v ρ).card : ℝ) ≤ (N : ℝ) / 2 := by
        have h2' : (2 : ℝ) * ((graphDisk G v ρ).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hρ_le
        linarith
      exact h1.trans h2
    have hρ_bound : (ρ : ℝ) ≤ Real.log ((N : ℝ) / 2) / Real.log (1 + vertexExpansion G) := by
      rw [le_div_iff₀ hlog_pos]
      have hlog := Real.log_le_log (by positivity) hpow_le
      rwa [Real.log_pow] at hlog
    exact ⟨ρ, hρ_le, hρ_succ.symm ▸ hk₀_gt, hρ_bound⟩
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨ρu, _, hρu_gt, hρu_le⟩ := hhorizon u
  obtain ⟨ρv, _, hρv_gt, hρv_le⟩ := hhorizon v
  have hinter : (graphDisk G u (ρu + 1) ∩ graphDisk G v (ρv + 1)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h1 := Finset.card_union_add_card_inter (graphDisk G u (ρu + 1)) (graphDisk G v (ρv + 1))
    rw [hemp, Finset.card_empty, add_zero] at h1
    have h2 : (graphDisk G u (ρu + 1) ∪ graphDisk G v (ρv + 1)).card ≤ N :=
      Finset.card_le_univ _
    omega
  obtain ⟨t, ht⟩ := hinter
  have htu : G.dist u t ≤ ρu + 1 := mem_graphDisk_iff.mp (Finset.mem_inter.mp ht).1
  have htv : G.dist v t ≤ ρv + 1 := mem_graphDisk_iff.mp (Finset.mem_inter.mp ht).2
  have htri : G.dist u v ≤ ρu + ρv + 2 := by
    obtain ⟨p1, hp1⟩ := hconn.exists_walk_length_eq_dist u t
    obtain ⟨p2, hp2⟩ := hconn.exists_walk_length_eq_dist v t
    have hle := G.dist_le (p1.append p2.reverse)
    rw [Walk.length_append, Walk.length_reverse, hp1, hp2] at hle
    omega
  have hdiam_le : (G.diam : ℝ) ≤ (ρu : ℝ) + (ρv : ℝ) + 2 := by
    rw [← huv]
    exact_mod_cast htri
  dsimp only [N] at hρu_le hρv_le
  have h2div :
      2 * Real.log ((Fintype.card V : ℝ) / 2) / Real.log (1 + vertexExpansion G) =
        Real.log ((Fintype.card V : ℝ) / 2) / Real.log (1 + vertexExpansion G) +
          Real.log ((Fintype.card V : ℝ) / 2) / Real.log (1 + vertexExpansion G) := by ring
  linarith

end DiameterExpansion

/-! ### 2. Lemma 6.3 (`advdiam`): Simulating Teleportation Rounds by Swaps -/

section SimulatingTeleportation

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Simulating a single `TeleRound G a` by a `SwapProtocol G a` (`4 ≤ a`) in depth
`≤ (35 * a + 4) * (Nat.sqrt N + 1) + 4 * G.diam` (core of Lemma 6.3, `advdiam`). -/
theorem swapRoutingTime_teleRound_le (hconn : G.Connected) {a : ℕ} (ha : 4 ≤ a)
    (R : TeleRound G a) :
    swapRoutingTime G a R.perm ≤
      R.depth * ((35 * a + 4) * (Nat.sqrt (Fintype.card V) + 1) + 4 * G.diam) := by
  classical
  by_cases h1 : R.perm = 1
  · rw [h1]
    exact (swapRoutingTime_le_of_implements (SwapProtocol.id G a) SwapProtocol.implements_id).trans
      (by simp)
  · have hd_pos : 1 ≤ R.depth := R.pos_depth_of_ne_one h1
    let N := Fintype.card V
    let L := Nat.sqrt N
    let S : Finset V := Finset.univ.filter fun u : V ↦ (R.path u).length ≤ L
    let Rem : Finset V := Finset.univ \ S
    -- Congestion of `S` at every vertex `w` is `≤ a + 1` (at most `a` nontrivial + `1` trivial)
    have hcong : ∀ w : V, (S.filter fun u ↦ w ∈ (R.path u).support).card ≤ a + 1 := by
      intro w
      let S_nt : Finset V := Finset.univ.filter fun u : V ↦ R.perm u ≠ u ∧ w ∈ (R.path u).support
      have hsub : S.filter (fun u ↦ w ∈ (R.path u).support) ⊆ insert w S_nt := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨_, hmem⟩
        by_cases hfix : R.perm u = u
        · have hlen0 : (R.path u).length = 0 := by
            by_contra hpos
            have h0 : (R.path u).getVert 0 = u := Walk.getVert_zero _
            have hlast : (R.path u).getVert (R.path u).length = u := by
              rw [Walk.getVert_length, hfix]
            have hinj := (R.isPath u).getVert_injOn (by simp) (by simp) (h0.trans hlast.symm)
            omega
          rcases Walk.mem_support_iff_exists_getVert.mp hmem with ⟨j, hj_eq, hj_le⟩
          have hj0 : j = 0 := by omega
          subst hj0
          rw [Walk.getVert_zero] at hj_eq
          rw [hj_eq]
          exact Finset.mem_insert_self w S_nt
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix, hmem⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le w S_nt)
      have hnt := R.card_paths_containing_le w
      dsimp only [S_nt] at hle
      omega
    -- Double-counting bound: `Rem.card ≤ a * (L + 1)`
    have hRem_card : Rem.card ≤ a * (L + 1) := by
      have hlen_rem : ∀ u ∈ Rem, L + 2 ≤ (R.path u).support.toFinset.card := by
        intro u hu
        have hnotS : u ∉ S := (Finset.mem_sdiff.mp hu).2
        have hgt : L < (R.path u).length := by
          by_contra hle; exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        rw [List.toFinset_card_of_nodup (R.isPath u).support_nodup, Walk.length_support]
        omega
      have hsum_ge : Rem.card * (L + 2) ≤ ∑ u ∈ Rem, (R.path u).support.toFinset.card := by
        calc Rem.card * (L + 2)
            = ∑ _u ∈ Rem, (L + 2) := by simp
          _ ≤ ∑ u ∈ Rem, (R.path u).support.toFinset.card := Finset.sum_le_sum hlen_rem
      have hdouble : ∑ u ∈ Rem, (R.path u).support.toFinset.card =
          ∑ w : V, (Rem.filter fun u ↦ w ∈ (R.path u).support).card := by
        calc ∑ u ∈ Rem, (R.path u).support.toFinset.card
            = ∑ u ∈ Rem, ∑ w : V, if w ∈ (R.path u).support then 1 else 0 := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [Finset.sum_boole, Nat.cast_id]
              have heq : (Finset.univ.filter fun w : V ↦ w ∈ (R.path u).support) =
                  (R.path u).support.toFinset := by ext w; simp
              rw [heq]
          _ = ∑ w : V, ∑ u ∈ Rem, if w ∈ (R.path u).support then 1 else 0 := Finset.sum_comm
          _ = ∑ w : V, (Rem.filter fun u ↦ w ∈ (R.path u).support).card := by
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              rw [Finset.sum_boole, Nat.cast_id]
      have hrow : ∀ w : V, (Rem.filter fun u ↦ w ∈ (R.path u).support).card ≤ a := by
        intro w
        have hsub : Rem.filter (fun u ↦ w ∈ (R.path u).support) ⊆
            Finset.univ.filter fun u : V ↦ R.perm u ≠ u ∧ w ∈ (R.path u).support := by
          intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huRem, hmem⟩
          have hnotS : u ∉ S := (Finset.mem_sdiff.mp huRem).2
          have hgt : L < (R.path u).length := by
            by_contra hle; exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
          have hne : R.perm u ≠ u := by
            intro hfix
            have h0 : (R.path u).getVert 0 = u := Walk.getVert_zero _
            have hlast : (R.path u).getVert (R.path u).length = u := by
              rw [Walk.getVert_length, hfix]
            have hinj := (R.isPath u).getVert_injOn (by simp) (by simp) (h0.trans hlast.symm)
            omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hmem⟩
        exact (Finset.card_le_card hsub).trans (R.card_paths_containing_le w)
      have hsum_le : ∑ w : V, (Rem.filter fun u ↦ w ∈ (R.path u).support).card ≤ N * a := by
        calc ∑ w : V, (Rem.filter fun u ↦ w ∈ (R.path u).support).card
            ≤ ∑ _w : V, a := Finset.sum_le_sum fun w _ ↦ hrow w
          _ = N * a := by simp [N]
      have hN_lt : N < (L + 1) * (L + 1) := Nat.lt_succ_sqrt N
      have hbound : Rem.card * (L + 1) < (a * (L + 1) + 1) * (L + 1) := by
        have h1 : Rem.card * (L + 1) ≤ Rem.card * (L + 2) := Nat.mul_le_mul_left _ (by omega)
        have h2 : N * a ≤ (L + 1) * (L + 1) * a := Nat.mul_le_mul_right a hN_lt.le
        nlinarith
      nlinarith
    have hpart := swapRoutingTime_le_of_partial_paths hconn S R.path L (a + 1) ha
      (fun u _ ↦ R.isPath u) (fun u hu ↦ (Finset.mem_filter.mp hu).2) hcong
    have hstep1 : 3 * (L + 1) * (a + 1) + L + 1 + 4 * G.diam + 32 * Rem.card ≤
        (35 * a + 4) * (L + 1) + 4 * G.diam := by
      have : 32 * Rem.card ≤ 32 * (a * (L + 1)) := Nat.mul_le_mul_left 32 hRem_card
      nlinarith
    have hstep2 : (35 * a + 4) * (L + 1) + 4 * G.diam ≤
        R.depth * ((35 * a + 4) * (L + 1) + 4 * G.diam) :=
      Nat.le_mul_of_pos_left _ hd_pos
    exact hpart.trans (hstep1.trans hstep2)

/-- Simulating an arbitrary `TeleProtocol G a` by swaps (`4 ≤ a`). -/
theorem swapRoutingTime_teleProtocol_le (hconn : G.Connected) {a : ℕ} (ha : 4 ≤ a)
    (P : TeleProtocol G a) :
    swapRoutingTime G a P.perm ≤
      P.depth * ((35 * a + 4) * (Nat.sqrt (Fintype.card V) + 1) + 4 * G.diam) := by
  let C := (35 * a + 4) * (Nat.sqrt (Fintype.card V) + 1) + 4 * G.diam
  have hC1 : 1 ≤ C := by dsimp [C]; nlinarith
  induction P with
  | nil =>
    simp only [TeleProtocol.perm_nil, TeleProtocol.depth_nil, zero_mul]
    exact (swapRoutingTime_le_of_implements (SwapProtocol.id G a) SwapProtocol.implements_id).trans
      (by simp)
  | cons ph rest ih =>
    simp only [TeleProtocol.perm_cons, TeleProtocol.depth_cons]
    have hcomp := swapRoutingTime_le_of_comp hconn a ph.perm (TeleProtocol.perm rest)
    have hph : swapRoutingTime G a ph.perm ≤ ph.depth * C := by
      cases ph with
      | swap π Q hQ =>
        simp only [TelePhase.perm_swap, TelePhase.depth_swap]
        exact (swapRoutingTime_le_of_implements Q hQ).trans (Nat.le_mul_of_pos_right _ hC1)
      | tele R =>
        simp only [TelePhase.perm_tele, TelePhase.depth_tele]
        exact swapRoutingTime_teleRound_le hconn ha R
    calc swapRoutingTime G a (ph.perm.trans (TeleProtocol.perm rest))
        ≤ swapRoutingTime G a ph.perm + swapRoutingTime G a (TeleProtocol.perm rest) := hcomp
      _ ≤ ph.depth * C + (TeleProtocol.depth rest) * C := Nat.add_le_add hph ih
      _ = (ph.depth + TeleProtocol.depth rest) * C := (Nat.add_mul _ _ _).symm

/-- **Lemma 6.3 (`advdiam`, per-permutation)**: for every connected `G`, `4 ≤ a`, and permutation
`π`, `rt_swap(G, π) ≤ rt_tele(G, π) * ((35 * a + 4) * (√N + 1) + 4 * diam(G))`. -/
theorem swapRoutingTime_le_teleRoutingTime_mul_sqrt_add_diam (hconn : G.Connected) {a : ℕ}
    (ha : 4 ≤ a) (π : Equiv.Perm V) :
    swapRoutingTime G a π ≤
      teleRoutingTime G a π * ((35 * a + 4) * (Nat.sqrt (Fintype.card V) + 1) + 4 * G.diam) := by
  obtain ⟨P, hd, hP⟩ := exists_teleProtocol_eq_teleRoutingTime hconn a π
  rw [← hd, ← (TeleProtocol.implements_iff P π).mp hP]
  exact swapRoutingTime_teleProtocol_le hconn ha P

/-- **Lemma 6.3 (`advdiam`, per-permutation ratio form)**:
`adv(G, π) ≤ (35 * a + 4) * (√N + 1) + 4 * diam(G)` (`4 ≤ a`). -/
theorem teleAdvantagePerm_le_sqrt_add_diam (hconn : G.Connected) {a : ℕ} (ha : 4 ≤ a)
    (π : Equiv.Perm V) :
    teleAdvantagePerm G a π ≤
      (35 * a + 4 : ℝ) * (Real.sqrt (Fintype.card V) + 1) + 4 * (G.diam : ℝ) := by
  rw [teleAdvantagePerm_eq]
  have hle := swapRoutingTime_le_teleRoutingTime_mul_sqrt_add_diam hconn ha π
  have hsqrt : (Nat.sqrt (Fintype.card V) : ℝ) ≤ Real.sqrt (Fintype.card V) := by
    rw [Real.le_sqrt (by positivity) (by positivity), sq]
    exact_mod_cast Nat.sqrt_le (Fintype.card V)
  by_cases h0 : teleRoutingTime G a π = 0
  · rw [h0, Nat.cast_zero, div_zero]
    positivity
  · have hpos : (0 : ℝ) < (teleRoutingTime G a π : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    rw [div_le_iff₀ hpos]
    have hleR : (swapRoutingTime G a π : ℝ) ≤ (teleRoutingTime G a π : ℝ) *
        ((35 * a + 4 : ℝ) * ((Nat.sqrt (Fintype.card V) : ℝ) + 1) + 4 * (G.diam : ℝ)) := by
      exact_mod_cast hle
    calc (swapRoutingTime G a π : ℝ)
        ≤ (teleRoutingTime G a π : ℝ) *
            ((35 * a + 4 : ℝ) * ((Nat.sqrt (Fintype.card V) : ℝ) + 1) + 4 * (G.diam : ℝ)) := hleR
      _ ≤ (teleRoutingTime G a π : ℝ) *
            ((35 * a + 4 : ℝ) * (Real.sqrt (Fintype.card V) + 1) + 4 * (G.diam : ℝ)) := by gcongr
      _ = ((35 * a + 4 : ℝ) * (Real.sqrt (Fintype.card V) + 1) + 4 * (G.diam : ℝ)) *
            (teleRoutingTime G a π : ℝ) := mul_comm _ _

/-- **Lemma 6.3 (`advdiam`, worst-case)**: for any connected `G` and `4 ≤ a`,
`adv(G) ≤ (35 * a + 4) * (√N + 1) + 4 * diam(G)`. -/
theorem teleAdvantage_le_sqrt_add_diam [DecidableEq V] (hconn : G.Connected) {a : ℕ} (ha : 4 ≤ a) :
    teleAdvantage G a ≤
      (35 * a + 4 : ℝ) * (Real.sqrt (Fintype.card V) + 1) + 4 * (G.diam : ℝ) := by
  rw [teleAdvantage_eq]
  have hworst : worstSwapRoutingTime G a ≤
      worstTeleRoutingTime G a * ((35 * a + 4) * (Nat.sqrt (Fintype.card V) + 1) + 4 * G.diam) := by
    apply worstSwapRoutingTime_le
    intro π
    exact (swapRoutingTime_le_teleRoutingTime_mul_sqrt_add_diam hconn ha π).trans
      (Nat.mul_le_mul_right _ (teleRoutingTime_le_worst a π))
  have hsqrt : (Nat.sqrt (Fintype.card V) : ℝ) ≤ Real.sqrt (Fintype.card V) := by
    rw [Real.le_sqrt (by positivity) (by positivity), sq]
    exact_mod_cast Nat.sqrt_le (Fintype.card V)
  by_cases h0 : worstTeleRoutingTime G a = 0
  · rw [h0, Nat.cast_zero, div_zero]
    positivity
  · have hpos : (0 : ℝ) < (worstTeleRoutingTime G a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    rw [div_le_iff₀ hpos]
    have hleR : (worstSwapRoutingTime G a : ℝ) ≤ (worstTeleRoutingTime G a : ℝ) *
        ((35 * a + 4 : ℝ) * ((Nat.sqrt (Fintype.card V) : ℝ) + 1) + 4 * (G.diam : ℝ)) := by
      exact_mod_cast hworst
    calc (worstSwapRoutingTime G a : ℝ)
        ≤ (worstTeleRoutingTime G a : ℝ) *
            ((35 * a + 4 : ℝ) * ((Nat.sqrt (Fintype.card V) : ℝ) + 1) + 4 * (G.diam : ℝ)) := hleR
      _ ≤ (worstTeleRoutingTime G a : ℝ) *
            ((35 * a + 4 : ℝ) * (Real.sqrt (Fintype.card V) + 1) + 4 * (G.diam : ℝ)) := by gcongr
      _ = ((35 * a + 4 : ℝ) * (Real.sqrt (Fintype.card V) + 1) + 4 * (G.diam : ℝ)) *
            (worstTeleRoutingTime G a : ℝ) := mul_comm _ _

end SimulatingTeleportation

/-! ### 3. Eq. (16), Eq. (19) (`eq:n_cut`), Poor Expanders, and Theorem 6.4 (`adv_bound`) -/

section GeneralAdvantageBounds

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Every connected graph on `N ≥ 2` vertices has `1 / c(G) ≤ rt_LOCC(G) ≤ rt_tele(G)`. -/
theorem inv_vertexExpansion_le_worstTeleRoutingTime [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (a : ℕ) :
    (1 : ℝ) / vertexExpansion G ≤ (worstTeleRoutingTime G a : ℝ) := by
  have hc_pos := vertexExpansion_pos hconn hcard
  have hc_le1 := vertexExpansion_le_one G hcard
  have h1 : (1 : ℝ) ≤ 1 / vertexExpansion G := by
    rw [le_div_iff₀ hc_pos]; linarith
  have h2 := two_div_vertexExpansion_sub_one_le_worstLOCCRoutingTime hconn hcard a
  have h3 : (worstLOCCRoutingTime G a : ℝ) ≤ (worstTeleRoutingTime G a : ℝ) := by
    exact_mod_cast worstLOCCRoutingTime_le_worstTeleRoutingTime hconn a
  have hsplit : (2 : ℝ) / vertexExpansion G - 1 =
      1 / vertexExpansion G + (1 / vertexExpansion G - 1) := by ring
  linarith

/-- **Section 6.1 Eq. (19) (`eq:n_cut`)**: combining Theorem 3.4 and Theorem 3.2 gives
`adv(G) ≤ 16 * N * c(G)` for any connected graph `G` on `N ≥ 2` vertices and `3 ≤ a`. -/
theorem teleAdvantage_le_mul_card_mul_vertexExpansion [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) {a : ℕ} (ha : 3 ≤ a) :
    teleAdvantage G a ≤ 16 * (Fintype.card V : ℝ) * vertexExpansion G := by
  rw [teleAdvantage_eq]
  have hc_pos := vertexExpansion_pos hconn hcard
  have hinv := inv_vertexExpansion_le_worstTeleRoutingTime hconn hcard a
  have htele_pos : (0 : ℝ) < (worstTeleRoutingTime G a : ℝ) := lt_of_lt_of_le (by positivity) hinv
  have hswap : (worstSwapRoutingTime G a : ℝ) ≤ 16 * (Fintype.card V : ℝ) := by
    exact_mod_cast worstSwapRoutingTime_le_mul_card hconn ha
  rw [div_le_iff₀ htele_pos]
  calc (worstSwapRoutingTime G a : ℝ)
      ≤ 16 * (Fintype.card V : ℝ) := hswap
    _ = 16 * (Fintype.card V : ℝ) * vertexExpansion G * (1 / vertexExpansion G) := by
        field_simp
    _ ≤ 16 * (Fintype.card V : ℝ) * vertexExpansion G * (worstTeleRoutingTime G a : ℝ) := by
        have hnn : 0 ≤ 16 * (Fintype.card V : ℝ) * vertexExpansion G := by positivity
        exact mul_le_mul_of_nonneg_left hinv hnn

/-- **Section 6.5 (`main.tex` L841–842)**: graphs with poor vertex expansion `c(G) ≤ K / N` have
teleportation advantage at most `16 * K`. -/
theorem teleAdvantage_le_of_poor_expansion [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) {a : ℕ} (ha : 3 ≤ a) {K : ℝ}
    (hc : vertexExpansion G ≤ K / (Fintype.card V : ℝ)) :
    teleAdvantage G a ≤ 16 * K := by
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  calc teleAdvantage G a
      ≤ 16 * (Fintype.card V : ℝ) * vertexExpansion G :=
        teleAdvantage_le_mul_card_mul_vertexExpansion hconn hcard ha
    _ ≤ 16 * (Fintype.card V : ℝ) * (K / (Fintype.card V : ℝ)) := by gcongr
    _ = 16 * K := by field_simp

/-- **Section 6.1 Eq. (16)**: `maxTeleAdvantage a N ≤ 16 * N` for `2 ≤ N` and `3 ≤ a`. -/
theorem maxTeleAdvantage_le_mul_card {a N : ℕ} (hN : 2 ≤ N) (ha : 3 ≤ a) :
    maxTeleAdvantage a N ≤ 16 * (N : ℝ) := by
  classical
  rw [maxTeleAdvantage_eq]
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hne : {r : ℝ | ∃ G : SimpleGraph (Fin N), G.Connected ∧ r = teleAdvantage G a}.Nonempty :=
    ⟨teleAdvantage (⊤ : SimpleGraph (Fin N)) a, ⊤, SimpleGraph.connected_top, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨G, hconn, rfl⟩
  have hcard : 2 ≤ Fintype.card (Fin N) := by simpa using hN
  have h1 := teleAdvantage_le_mul_card_mul_vertexExpansion hconn hcard ha
  have hc1 := vertexExpansion_le_one G hcard
  simp only [Fintype.card_fin] at h1
  calc teleAdvantage G a
      ≤ 16 * (N : ℝ) * vertexExpansion G := h1
    _ ≤ 16 * (N : ℝ) * 1 := by gcongr
    _ = 16 * (N : ℝ) := mul_one _

/-- **Section 6.1 Theorem 6.4 (`adv_bound`, per-graph form)**: for any connected graph `G` on
`N ≥ 3` vertices and `4 ≤ a`, `adv(G) ≤ (70 * a + 32) * √(N * log N)`. -/
theorem teleAdvantage_le_sqrt_mul_log (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) {a : ℕ}
    (ha : 4 ≤ a) :
    teleAdvantage G a ≤
      (70 * a + 32 : ℝ) * Real.sqrt ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) := by
  classical
  let N : ℝ := (Fintype.card V : ℝ)
  have hN3 : (3 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hcard
  have hN_pos : 0 < N := by linarith
  have hlog_ge1 : 1 ≤ Real.log N := by
    have he : Real.exp 1 ≤ N := le_trans Real.exp_one_lt_d9.le (by linarith)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log N := Real.log_le_log (Real.exp_pos 1) he
  have hlog_pos : 0 < Real.log N := by linarith
  have hc_pos : 0 < vertexExpansion G := vertexExpansion_pos hconn (by omega)
  have hc_le1 : vertexExpansion G ≤ 1 := vertexExpansion_le_one G (by omega)
  let thresh : ℝ := Real.sqrt (Real.log N / N)
  have hthresh_pos : 0 < thresh := Real.sqrt_pos.mpr (div_pos hlog_pos hN_pos)
  have hN_mul_thresh : N * thresh = Real.sqrt (N * Real.log N) := by
    dsimp only [thresh]
    rw [Real.sqrt_div hlog_pos.le N]
    have hsqrt_sq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
    rw [Real.sqrt_mul hN_pos.le]
    field_simp
    linarith [hsqrt_sq]
  have hlog_div_thresh : Real.log N / thresh = Real.sqrt (N * Real.log N) := by
    dsimp only [thresh]
    rw [Real.sqrt_div hlog_pos.le N, Real.sqrt_mul hN_pos.le]
    have hsqrt_sq : Real.sqrt (Real.log N) * Real.sqrt (Real.log N) = Real.log N :=
      Real.mul_self_sqrt hlog_pos.le
    have hslog : 0 < Real.sqrt (Real.log N) := Real.sqrt_pos.mpr hlog_pos
    have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
    field_simp
    nlinarith [hsqrt_sq]
  by_cases hcut : vertexExpansion G ≤ thresh
  · -- Small expansion: `adv(G) ≤ 16 * N * c(G) ≤ 16 * √(N * log N)`
    have h1 := teleAdvantage_le_mul_card_mul_vertexExpansion hconn (by omega) (by omega : 3 ≤ a)
    calc teleAdvantage G a
        ≤ 16 * N * vertexExpansion G := h1
      _ ≤ 16 * N * thresh := by gcongr
      _ = 16 * Real.sqrt (N * Real.log N) := by rw [mul_assoc, hN_mul_thresh]
      _ ≤ (70 * a + 32 : ℝ) * Real.sqrt (N * Real.log N) := by
          have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
          have hsq : 0 ≤ Real.sqrt (N * Real.log N) := Real.sqrt_nonneg _
          nlinarith
  · -- Large expansion: use Lemma 6.2 + Lemma 6.3
    have hge : thresh ≤ vertexExpansion G := le_of_not_ge hcut
    -- `1 / log(1 + c) ≤ 1 / c + 1 ≤ 2 / c` (Eq. 20)
    have hlog1c :
        vertexExpansion G / (1 + vertexExpansion G) ≤ Real.log (1 + vertexExpansion G) := by
      have h := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + vertexExpansion G)
      have heq : 1 - (1 + vertexExpansion G)⁻¹ = vertexExpansion G / (1 + vertexExpansion G) := by
        field_simp; ring
      rwa [heq] at h
    have hlog1_pos : 0 < Real.log (1 + vertexExpansion G) := Real.log_pos (by linarith)
    have hinv_log : 1 / Real.log (1 + vertexExpansion G) ≤ 2 / vertexExpansion G := by
      have hfrac_p : 0 < vertexExpansion G / (1 + vertexExpansion G) := by positivity
      calc 1 / Real.log (1 + vertexExpansion G)
          ≤ 1 / (vertexExpansion G / (1 + vertexExpansion G)) :=
            one_div_le_one_div_of_le hfrac_p hlog1c
        _ = (1 + vertexExpansion G) / vertexExpansion G := by field_simp
        _ ≤ 2 / vertexExpansion G := by gcongr; linarith
    have hlog_half_le : Real.log (N / 2) ≤ Real.log N :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog_half_nn : 0 ≤ Real.log (N / 2) := Real.log_nonneg (by linarith)
    have hdiam : (G.diam : ℝ) ≤ 4 * Real.log N / vertexExpansion G + 2 := by
      have hd := diam_le_two_mul_log_div_log_one_add_vertexExpansion hconn (by omega)
      have h1 : 2 * Real.log (N / 2) / Real.log (1 + vertexExpansion G) =
          2 * Real.log (N / 2) * (1 / Real.log (1 + vertexExpansion G)) := by ring
      have h2 : 2 * Real.log (N / 2) * (1 / Real.log (1 + vertexExpansion G)) ≤
          2 * Real.log N * (2 / vertexExpansion G) := by
        have hinv_nn : 0 ≤ 1 / Real.log (1 + vertexExpansion G) := by positivity
        gcongr
      have h3 : 2 * Real.log N * (2 / vertexExpansion G) = 4 * Real.log N / vertexExpansion G := by
        ring
      dsimp only [N] at hd h1 h2 h3
      linarith
    have hadv := teleAdvantage_le_sqrt_add_diam hconn ha
    have hlog_div_le : Real.log N / vertexExpansion G ≤ Real.sqrt (N * Real.log N) := by
      calc Real.log N / vertexExpansion G
          ≤ Real.log N / thresh := by gcongr
        _ = Real.sqrt (N * Real.log N) := hlog_div_thresh
    have hsqrtN_le : Real.sqrt N ≤ Real.sqrt (N * Real.log N) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hone_le : (1 : ℝ) ≤ Real.sqrt (N * Real.log N) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    dsimp only [N] at hdiam hlog_div_le hsqrtN_le hone_le
    have hterm1 : (35 * (a : ℝ) + 4) * (Real.sqrt (Fintype.card V) + 1) ≤
        (70 * (a : ℝ) + 8) *
          Real.sqrt ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) := by
      have hcoeff : (0 : ℝ) ≤ 35 * (a : ℝ) + 4 := by linarith
      have hsum : Real.sqrt (Fintype.card V) + 1 ≤
          2 * Real.sqrt ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) := by linarith
      nlinarith
    have hterm2 : 4 * (G.diam : ℝ) ≤
        24 * Real.sqrt ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) := by
      have h4 : 4 * (4 * Real.log (Fintype.card V : ℝ) / vertexExpansion G + 2) =
          16 * (Real.log (Fintype.card V : ℝ) / vertexExpansion G) + 8 := by ring
      linarith
    linarith

/-- **Theorem 6.4 (`adv_bound`)**: over all connected `N`-vertex simple graphs (`3 ≤ N`, `4 ≤ a`),
`maxTeleAdvantage a N ≤ (70 * a + 32) * √(N * log N)`. -/
theorem maxTeleAdvantage_le_sqrt_mul_log {a N : ℕ} (hN : 3 ≤ N) (ha : 4 ≤ a) :
    maxTeleAdvantage a N ≤ (70 * a + 32 : ℝ) * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := by
  classical
  rw [maxTeleAdvantage_eq]
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hne : {r : ℝ | ∃ G : SimpleGraph (Fin N), G.Connected ∧ r = teleAdvantage G a}.Nonempty :=
    ⟨teleAdvantage (⊤ : SimpleGraph (Fin N)) a, ⊤, SimpleGraph.connected_top, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨G, hconn, rfl⟩
  have hcard : 3 ≤ Fintype.card (Fin N) := by simpa using hN
  simpa [Fintype.card_fin] using teleAdvantage_le_sqrt_mul_log hconn hcard ha

end GeneralAdvantageBounds

end Papers.arxiv_2204_04185
