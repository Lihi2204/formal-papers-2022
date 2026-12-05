module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "An $2\sqrt{k}$-approximation
   algorithm for minimum power $k$ edge disjoint $st$ -paths", arXiv:2208.09373,
   https://arxiv.org/abs/2208.09373. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09373.EdgeDensity

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Edge-Cost vs. Power-Cost Bound (Theorem `t3`) and Approximation Guarantee

Formalization of Section 2 (`main.tex:153-166, 237-263`) of Zeev Nutov,
*A $2\sqrt{2k}$-approximation algorithm for minimum power $k$ edge disjoint $st$-paths*
(`arXiv:2208.09373`).

## Main results

* `sum_min_nodeWeight_le_sqrt_two_mul`: equation `(\ref{e:p})` (`main.tex:241-243`) — for any
  minimally $k$-$st$-edge-connected simple graph $G = (V, E)$ and non-negative node weights
  $p : V \to \mathbb{R}_{\ge 0}$,
  $\sum_{xy \in E} \min\{p(x), p(y)\} \le \sqrt{2k} \sum_{v \in V} p(v)$.
* `edgeCost_le_sqrt_two_mul_powerCost`: **Theorem `t3`** (`main.tex:153-157`) — for any
  minimally $k$-$st$-edge-connected simple graph $G = (V, E)$ with non-negative edge costs,
  $c(G) \le \sqrt{2k} \cdot p_c(G)$.
* `powerCost_le_two_sqrt_two_mul_of_minEdgeCost`: any minimum-edge-cost $k$-$st$-edge-connected
  subgraph achieves a $2\sqrt{2k}$-approximation to `Min-Power k-EDP` (`main.tex:159-166`).
* `exists_two_sqrt_two_mul_approx_real`: existence of a $2\sqrt{2k}$-approximate solution for
  arbitrary real non-negative edge costs (the constructive polynomial-time Turing-machine
  algorithm for integer/rational costs is established in `Algorithm.lean`).
-/

public section

namespace Papers.arxiv_2208_09373

open Finset

variable {V : Type*}

/-- **Equation `(\ref{e:p})`** (`main.tex:241-243`):
for any minimally $k$-$st$-edge-connected simple graph `G` and any non-negative node weights
`p : V → ℝ`, $\sum_{xy \in E} \min\{p(x), p(y)\} \le \sqrt{2k} \sum_{v \in V} p(v)$. -/
theorem sum_min_nodeWeight_le_sqrt_two_mul [Fintype V] (G : SimpleGraph V) {s t : V} {k : ℕ}
    (hmin : IsMinimallyEdgeConnected G s t k) {p : V → ℝ} (hp : ∀ v : V, 0 ≤ p v) :
    ∑ e ∈ edgeFinsetOf G,
        Sym2.lift ⟨fun x y ↦ min (p x) (p y), fun _ _ ↦ min_comm _ _⟩ e ≤
      Real.sqrt (2 * (k : ℝ)) * ∑ v : V, p v := by
  classical
  suffices ∀ N : ℕ, ∀ p : V → ℝ, (Finset.univ.image p).card = N → (∀ v, 0 ≤ p v) →
      ∑ e ∈ edgeFinsetOf G,
          Sym2.lift ⟨fun x y ↦ min (p x) (p y), fun _ _ ↦ min_comm _ _⟩ e ≤
        Real.sqrt (2 * (k : ℝ)) * ∑ v : V, p v from
    this (Finset.univ.image p).card p rfl hp
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro p hN hp0
    by_cases hN0 : N = 0
    · have huniv : (Finset.univ : Finset V) = ∅ := by
        have hImg0 : Finset.univ.image p = ∅ := Finset.card_eq_zero.mp (hN.trans hN0)
        exact Finset.image_eq_empty.mp hImg0
      have hE0 : edgeFinsetOf G = ∅ := by
        ext e
        simp only [mem_edgeFinsetOf, Finset.notMem_empty, iff_false]
        induction e using Sym2.ind with
        | _ x _ =>
          have hx : x ∈ (Finset.univ : Finset V) := Finset.mem_univ x
          rw [huniv] at hx
          exact absurd hx (Finset.notMem_empty x)
      simp [huniv, hE0]
    let vals : Finset ℝ := Finset.univ.image p
    have hvals_ne : vals.Nonempty := Finset.card_pos.mp (by dsimp [vals]; omega)
    let M₁ : ℝ := vals.max' hvals_ne
    have hM₁_mem : M₁ ∈ vals := Finset.max'_mem vals hvals_ne
    have hp_le_M₁ : ∀ v : V, p v ≤ M₁ := fun v ↦
      Finset.le_max' vals (p v) (Finset.mem_image_of_mem p (Finset.mem_univ v))
    have hM₁_nonneg : 0 ≤ M₁ := by
      obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hM₁_mem
      exact hw ▸ hp0 w
    by_cases hN1 : N = 1
    · -- Base case `N = 1`: all weights are equal to `M₁` (`main.tex:246-247`).
      have hall_eq : ∀ v : V, p v = M₁ := by
        intro v
        have hsing : vals = {M₁} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hM₁_mem, fun y hy ↦ by
            have hcard1 : vals.card = 1 := hN.trans hN1
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
            rw [hz] at hy hM₁_mem
            exact (Finset.mem_singleton.mp hy).trans (Finset.mem_singleton.mp hM₁_mem).symm⟩
        have hv : p v ∈ vals := Finset.mem_image_of_mem p (Finset.mem_univ v)
        rw [hsing, Finset.mem_singleton] at hv
        exact hv
      have hLHS : ∑ e ∈ edgeFinsetOf G,
          Sym2.lift ⟨fun x y ↦ min (p x) (p y), fun _ _ ↦ min_comm _ _⟩ e =
          M₁ * ((edgeFinsetOf G).card : ℝ) := by
        calc ∑ e ∈ edgeFinsetOf G,
              Sym2.lift ⟨fun x y ↦ min (p x) (p y), fun _ _ ↦ min_comm _ _⟩ e
            = ∑ _e ∈ edgeFinsetOf G, M₁ := by
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              induction e using Sym2.ind with
              | _ x y => simp [hall_eq x, hall_eq y]
          _ = ((edgeFinsetOf G).card : ℝ) * M₁ := by simp
          _ = M₁ * ((edgeFinsetOf G).card : ℝ) := mul_comm _ _
      have hRHS : ∑ v : V, p v = M₁ * (Fintype.card V : ℝ) := by
        calc ∑ v : V, p v = ∑ _v : V, M₁ := Finset.sum_congr rfl fun v _ ↦ hall_eq v
          _ = (Fintype.card V : ℝ) * M₁ := by simp
          _ = M₁ * (Fintype.card V : ℝ) := mul_comm _ _
      rw [hLHS, hRHS]
      have hcor := card_edges_le_sqrt_two_mul_card_verts G hmin
      nlinarith
    · -- Inductive step `N ≥ 2` (`main.tex:249-261`).
      have hN2 : 2 ≤ N := by omega
      let vals' : Finset ℝ := vals.erase M₁
      have hvals'_card : vals'.card = N - 1 := by
        rw [Finset.card_erase_of_mem hM₁_mem, hN]
      have hvals'_ne : vals'.Nonempty := Finset.card_pos.mp (by omega)
      let M₂ : ℝ := vals'.max' hvals'_ne
      have hM₂_mem : M₂ ∈ vals' := Finset.max'_mem vals' hvals'_ne
      have hM₂_lt : M₂ < M₁ := lt_of_le_of_ne
        (Finset.le_max' vals M₂ (Finset.mem_of_mem_erase hM₂_mem))
        (Finset.ne_of_mem_erase hM₂_mem)
      have hM₂_nonneg : 0 ≤ M₂ := by
        obtain ⟨w, -, hw⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hM₂_mem)
        exact hw ▸ hp0 w
      let ε : ℝ := M₁ - M₂
      have hε_pos : 0 < ε := by linarith
      let U : Finset V := Finset.univ.filter fun v ↦ p v = M₁
      let p' : V → ℝ := fun v ↦ if v ∈ U then M₂ else p v
      have hp'_nonneg : ∀ v : V, 0 ≤ p' v := by
        intro v
        dsimp [p']
        split_ifs
        · exact hM₂_nonneg
        · exact hp0 v
      have hp'_img : Finset.univ.image p' = vals' := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, vals', Finset.mem_erase, vals]
        constructor
        · rintro ⟨v, rfl⟩
          dsimp [p']
          split_ifs with hv
          · obtain ⟨w, -, hw⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hM₂_mem)
            exact ⟨hM₂_lt.ne, w, hw⟩
          · exact ⟨fun heq ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, heq⟩), v, rfl⟩
        · rintro ⟨hyne, v, rfl⟩
          refine ⟨v, ?_⟩
          dsimp [p']
          have hv : v ∉ U := fun hmem ↦ hyne (Finset.mem_filter.mp hmem).2
          simp [hv]
      have hcard_p' : (Finset.univ.image p').card = N - 1 := by
        rw [hp'_img, hvals'_card]
      have hIH := ih (N - 1) (by omega) p' hcard_p' hp'_nonneg
      have hlem := card_induced_edges_le_sqrt_two_mul G hmin U
      -- Edge-weight decomposition: `∑ min(p x, p y) = ∑ min(p' x, p' y) + ε * |E_U|`.
      have hEdge_decomp :
          ∑ e ∈ edgeFinsetOf G,
              Sym2.lift ⟨fun x y ↦ min (p x) (p y), fun _ _ ↦ min_comm _ _⟩ e =
            (∑ e ∈ edgeFinsetOf G,
              Sym2.lift ⟨fun x y ↦ min (p' x) (p' y), fun _ _ ↦ min_comm _ _⟩ e) +
            ε * ((inducedEdges G U).card : ℝ) := by
        have hpoint : ∀ e ∈ edgeFinsetOf G,
            Sym2.lift ⟨fun x y ↦ min (p x) (p y), fun _ _ ↦ min_comm _ _⟩ e =
            Sym2.lift ⟨fun x y ↦ min (p' x) (p' y), fun _ _ ↦ min_comm _ _⟩ e +
              if e ∈ inducedEdges G U then ε else 0 := by
          intro e he
          have heG : e ∈ G.edgeSet := mem_edgeFinsetOf.mp he
          induction e using Sym2.ind with
          | _ x y =>
            simp only [Sym2.lift_mk]
            by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
            · have hmem : s(x, y) ∈ inducedEdges G U := by
                refine mem_inducedEdges.mpr ⟨heG, fun v hv ↦ ?_⟩
                rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
              have hpx : p x = M₁ := (Finset.mem_filter.mp hx).2
              have hpy : p y = M₁ := (Finset.mem_filter.mp hy).2
              simp only [hmem, ↓reduceIte, p', hx, hy, hpx, hpy, min_self, ε]
              ring
            · have hnot : s(x, y) ∉ inducedEdges G U := fun hmem ↦
                hy ((mem_inducedEdges.mp hmem).2 y (Sym2.mem_mk_right x y))
              have hpx : p x = M₁ := (Finset.mem_filter.mp hx).2
              have hpy_le : p y ≤ M₂ := Finset.le_max' vals' (p y) (Finset.mem_erase.mpr
                ⟨fun heq ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, heq⟩),
                 Finset.mem_image_of_mem p (Finset.mem_univ y)⟩)
              simp only [hnot, ↓reduceIte, add_zero, p', hx, hy, hpx]
              rw [min_eq_right (hpy_le.trans hM₂_lt.le), min_eq_right hpy_le]
            · have hnot : s(x, y) ∉ inducedEdges G U := fun hmem ↦
                hx ((mem_inducedEdges.mp hmem).2 x (Sym2.mem_mk_left x y))
              have hpy : p y = M₁ := (Finset.mem_filter.mp hy).2
              have hpx_le : p x ≤ M₂ := Finset.le_max' vals' (p x) (Finset.mem_erase.mpr
                ⟨fun heq ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, heq⟩),
                 Finset.mem_image_of_mem p (Finset.mem_univ x)⟩)
              simp only [hnot, ↓reduceIte, add_zero, p', hx, hy, hpy]
              rw [min_eq_left (hpx_le.trans hM₂_lt.le), min_eq_left hpx_le]
            · have hnot : s(x, y) ∉ inducedEdges G U := fun hmem ↦
                hx ((mem_inducedEdges.mp hmem).2 x (Sym2.mem_mk_left x y))
              simp only [hnot, ↓reduceIte, add_zero, p', hx, hy]
        rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib]
        congr 1
        have hsub : inducedEdges G U ⊆ edgeFinsetOf G := fun e he ↦
          mem_edgeFinsetOf.mpr (mem_inducedEdges.mp he).1
        rw [← Finset.sum_filter]
        have hfilt : (edgeFinsetOf G).filter (fun e ↦ e ∈ inducedEdges G U) = inducedEdges G U := by
          ext e
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun h ↦ hsub h
        rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
      -- Vertex-weight decomposition: `∑ p v = ∑ p' v + ε * |U|`.
      have hVert_decomp : ∑ v : V, p v = (∑ v : V, p' v) + ε * (U.card : ℝ) := by
        have hpoint : ∀ v : V, p v = p' v + if v ∈ U then ε else 0 := by
          intro v
          dsimp [p']
          split_ifs with hv
          · have hpv : p v = M₁ := (Finset.mem_filter.mp hv).2
            simp only [hpv, ε]
            ring
          · simp
        rw [Finset.sum_congr rfl fun v _ ↦ hpoint v, Finset.sum_add_distrib]
        congr 1
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ : Finset V).filter (fun v ↦ v ∈ U) = U := by
          ext v; simp
        rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hEdge_decomp, hVert_decomp]
      nlinarith

/-- **Theorem `t3`** (`main.tex:153-157`):
let `G = (V, E)` be a minimally $k$-$st$-edge-connected simple graph with non-negative edge costs
$\{c_e \ge 0 : e \in E\}$. Then $c(G) \le \sqrt{2k} \cdot p_c(G)$. -/
theorem edgeCost_le_sqrt_two_mul_powerCost [Fintype V] (G : SimpleGraph V) {s t : V} {k : ℕ}
    (hmin : IsMinimallyEdgeConnected G s t k) {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) :
    edgeCost G c ≤ Real.sqrt (2 * (k : ℝ)) * powerCost G c := by
  calc
    edgeCost G c
        ≤ ∑ e ∈ edgeFinsetOf G,
            Sym2.lift ⟨fun x y ↦ min (nodePower G c x) (nodePower G c y),
              fun _ _ ↦ min_comm _ _⟩ e := edgeCost_le_sum_min_nodePower G c
    _ ≤ Real.sqrt (2 * (k : ℝ)) * ∑ v : V, nodePower G c v :=
        sum_min_nodeWeight_le_sqrt_two_mul G hmin (nodePower_nonneg hc)
    _ = Real.sqrt (2 * (k : ℝ)) * powerCost G c := by rw [powerCost_eq_sum]

/-- **Approximation ratio of minimum-edge-cost $k$-EDP** (`main.tex:159-166`):
if `F ≤ G` is a minimum-edge-cost $k$-$st$-edge-connected spanning subgraph of `G`, then for
every $k$-$st$-edge-connected spanning subgraph `Fstar ≤ G`,
$p_c(F) \le 2\sqrt{2k} \cdot p_c(F^*)$. -/
theorem powerCost_le_two_sqrt_two_mul_of_minEdgeCost [Fintype V] {G F : SimpleGraph V}
    {s t : V} {k : ℕ} {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e)
    (hFG : F ≤ G)
    (hFmin : ∀ H : SimpleGraph V, H ≤ G → HasEdgeDisjointPaths H s t k →
      edgeCost F c ≤ edgeCost H c)
    {Fstar : SimpleGraph V} (hFstarG : Fstar ≤ G) (hFstar : HasEdgeDisjointPaths Fstar s t k) :
    powerCost F c ≤ 2 * Real.sqrt (2 * (k : ℝ)) * powerCost Fstar c := by
  obtain ⟨H, hHFstar, hHmin⟩ := exists_minimallyEdgeConnected_le hFstar
  have hHG : H ≤ G := hHFstar.trans hFstarG
  have hcF : ∀ e ∈ F.edgeSet, 0 ≤ c e := fun e he ↦ hc e (SimpleGraph.edgeSet_mono hFG he)
  have hcH : ∀ e ∈ H.edgeSet, 0 ≤ c e := fun e he ↦ hc e (SimpleGraph.edgeSet_mono hHG he)
  have hcFstar : ∀ e ∈ Fstar.edgeSet, 0 ≤ c e :=
    fun e he ↦ hc e (SimpleGraph.edgeSet_mono hFstarG he)
  have h1 : powerCost F c ≤ 2 * edgeCost F c := powerCost_le_two_mul_edgeCost F hcF
  have h2 : edgeCost F c ≤ edgeCost H c := hFmin H hHG (isMinimallyEdgeConnected_iff.mp hHmin).1
  have h3 : edgeCost H c ≤ Real.sqrt (2 * (k : ℝ)) * powerCost H c :=
    edgeCost_le_sqrt_two_mul_powerCost H hHmin hcH
  have h4 : powerCost H c ≤ powerCost Fstar c := powerCost_mono hHFstar hcFstar
  have hsqrt : 0 ≤ Real.sqrt (2 * (k : ℝ)) := Real.sqrt_nonneg _
  nlinarith

/-- For any finite simple graph `G` with non-negative real edge costs containing `k` edge-disjoint
`s`-`t` paths, there exists a $k$-$st$-edge-connected spanning subgraph `F ≤ G` whose power cost
is within a factor $2\sqrt{2k}$ of every feasible solution (`main.tex:138-140, 159-166`). -/
theorem exists_two_sqrt_two_mul_approx_real [Fintype V] (G : SimpleGraph V) {s t : V} {k : ℕ}
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) (hG : HasEdgeDisjointPaths G s t k) :
    ∃ F : SimpleGraph V, F ≤ G ∧ HasEdgeDisjointPaths F s t k ∧
      ∀ Fstar : SimpleGraph V, Fstar ≤ G → HasEdgeDisjointPaths Fstar s t k →
        powerCost F c ≤ 2 * Real.sqrt (2 * (k : ℝ)) * powerCost Fstar c := by
  classical
  let feas : Finset (SimpleGraph V) :=
    Finset.univ.filter fun H : SimpleGraph V ↦ H ≤ G ∧ HasEdgeDisjointPaths H s t k
  have hfeas_ne : feas.Nonempty := ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ G, le_rfl, hG⟩⟩
  obtain ⟨F, hFmem, hFmin⟩ := Finset.exists_min_image feas (fun H ↦ edgeCost H c) hfeas_ne
  obtain ⟨-, hFG, hFpaths⟩ := Finset.mem_filter.mp hFmem
  refine ⟨F, hFG, hFpaths, fun Fstar hFstarG hFstar ↦
    powerCost_le_two_sqrt_two_mul_of_minEdgeCost hc hFG ?_ hFstarG hFstar⟩
  intro H hHG hH
  exact hFmin H (Finset.mem_filter.mpr ⟨Finset.mem_univ H, hHG, hH⟩)

end Papers.arxiv_2208_09373
