module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando H. C. Dias, Lucia Williams,
   Brendan Mumey, Alexandru I. Tomescu, "Minimum Flow Decomposition in Graphs with Cycles using
   Integer Linear Programming", arXiv:2209.00042 (v1), https://arxiv.org/abs/2209.00042.
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00042.FiguresAlgoReach
public import Papers.arxiv_2209_00042.WalkReachabilityLiteral

import Papers.arxiv_2209_00042.WalkDecomposition

/-!
# Counterexamples and Disproofs for Case-1 Paper Discrepancies

Formalizes concrete genuine-carrier counterexamples on `FlowNetwork` witnesses for the 9 Case-1
discrepancies in `main.tex` (`arXiv:2209.00042v1`):

1. **Discrepancy 1 (`fig8Net`, `errata_pc_withoutOutBound_single`,
   `errata_modPC_withoutOutBound_k2_feasible`)**: omitting the out-degree bound
   `\eqref{eq:pc:s_cons}` (`main.tex:337, 810`) admits figure-8 multi-cycle solutions
   (`k = 2 < minFDPC fig8Net = 3`).
2. **Discrepancy 2 (`errata_modPC_noMinusC_infeasible`, `errata_literalModPC_infeasible`)**:
   omitting `- c_{vi}` in Model 1 (`main.tex:816`) renders cycle-bearing `fig2Net` infeasible
   for all `k`.
3. **Discrepancy 3 (`fourVertexNet`, `errata_prodLin_flow_infeasible`,
   `errata_modPC_withFlowBigM_infeasible`, `errata_modPT_withFlowBigM_infeasible`)**:
   `M = f_{uv}` in Remark 1 (`main.tex:287`) and Models 1–3 (`main.tex:813, 815, 836, 838, 858,
   860`) fails whenever `w_i > f_{uv}` and `x_{uvi} = 0`.
4. **Discrepancy 4 (`twoNodeNet`, `twoNodeNet_not_hasExactFDPC_2`,
   `errata_exactK_pc_literal_feasible_2`)**: literal exact-`k` equality
   `\eqref{eq:paths+cycles-together2}` (`main.tex:345`) without non-emptiness accepts fewer than
   `k` active components (`c_{si} = 1`, `x_i = 0`).
5. **Discrepancy 5 (`errata_tarjan_unvisited_not_sc`)**: Remark 4 (`main.tex:441`) fails on the
   full vertex set when `W` skips vertex `a = 1` in `fig5Net`.
6. **Discrepancy 6 (`path3Net`, `errata_omitNInReach1_infeasible`,
   `errata_literalModPW_path3_infeasible`)**: omitting `n` in `\eqref{reach1}` (`main.tex:601,
   861, 894`) forces `d_v ≤ 1` on `s`–`t` paths with `d_s = 1`.
7. **Discrepancy 7 (`loop4Net`, `loop4Net_hasFDW_1`, `errata_omitMInEq3_infeasible`,
   `errata_literalModPWII_loop4_infeasible`)**: omitting `M_in` in `\eqref{eq:walks-lin-3}`
   (`main.tex:607, 863, 896`) fails when incoming walk multiplicity exceeds `n`.
8. **Discrepancy 8 (`errata_cardEdgesInEq2a_infeasible`)**: using `|E|` instead of
   `totalEdgeFlow` in `\eqref{eq:walks-lin-2a}` (`main.tex:613, 897`) fails on `loop4Net`
   (`|E| = 4 < 6`).
9. **Discrepancy 9 (`errata_posD_fig5_infeasible`, `errata_posD_modPW_fourVertex_infeasible`,
   `errata_literalModPW_fourVertex_infeasible`)**: `d_{vi} ∈ ℤ^+` in Model 3 (`main.tex:874`)
   contradicts `d_{vi} = 0` at unvisited vertices.

## Source correspondence

- `main.tex` (`arXiv:2209.00042v1`): lines 287, 337, 345, 441,
  601, 607, 613, 810, 813, 815, 816, 836, 838, 858, 860, 861, 863, 864, 874, 894, 896, 897.
-/

public section

open Finset Relation TauCeti

namespace Papers.arxiv_2209_00042

section Discrepancy1FigureEight

/-- Adjacency matrix of the 5-vertex figure-8 network (`0=s, 1=a, 2=b, 3=c, 4=t`):
edges `(0,1), (1,4), (1,2), (2,1), (1,3), (3,1)`. -/
@[expose] def fig8Adj (u v : Fin 5) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 4) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 1 && v == 3) || (u == 3 && v == 1)

/-- Unit flow values on every edge of `fig8Adj`. -/
@[expose] def fig8Flow (u v : Fin 5) : ℕ :=
  if fig8Adj u v then 1 else 0

/-- Spanning-tree parent map for `fig8Net`. -/
@[expose] def fig8Parent : Fin 5 → Fin 5
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 1

/-- 5-vertex figure-8 flow network falsifying omission of `\eqref{eq:pc:s_cons}` (`main.tex:337,
810`). -/
@[expose] def fig8Net : FlowNetwork (Fin 5) :=
  mkFinFlowNetwork fig8Adj 0 4 fig8Parent fig8Flow rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Mask of the two-cycle figure-8 subgraph `{(1,2), (2,1), (1,3), (3,1)}`. -/
@[expose] def fig8ElemMask (u v : Fin 5) : Bool :=
  (u == 1 && v == 2) || (u == 2 && v == 1) || (u == 1 && v == 3) || (u == 3 && v == 1)

private def fig8ElemXVal (u v : Fin 5) : ℤ := if fig8ElemMask u v = true then 1 else 0

/-- Edge assignment selecting the figure-8 union of cycles `[1,2,1]` and `[1,3,1]`. -/
def fig8ElemX : Assignment fig8Net.digraph.AdjHom ℤ :=
  fun ⦃u v⦄ _ ↦ fig8ElemXVal u v

/-- Cycle-start indicator `c` placing `c_a = 1` (`1 ↦ 1`) and `0` elsewhere. -/
@[expose] def fig8ElemC : Fin 5 → ℤ := ![0, 1, 0, 0, 0]

/-- Pseudo-distances `d` satisfying the sequential constraint with `- c_a` on the figure-8 union. -/
@[expose] def fig8ElemD : Fin 5 → ℤ := ![1, 1, 2, 2, 1]

/-- **Discrepancy 1 (single-element)**: `fig8ElemX` satisfies `PaperPC_WithoutOutBound fig8Net`
(omitting `\eqref{eq:pc:s_cons}`) while violating `SatisfiesPathCycleElement fig8Net` (out-degree
`2` at vertex `1`). -/
theorem errata_pc_withoutOutBound_single :
    PaperPC_WithoutOutBound fig8Net fig8ElemX fig8ElemC fig8ElemD ∧
    ¬ SatisfiesPathCycleElement fig8Net fig8ElemX fig8ElemC fig8ElemD := by
  have hpce : PaperPC_WithoutOutBound fig8Net fig8ElemX fig8ElemC fig8ElemD := by
    rw [paperPC_WithoutOutBound_iff]
    refine ⟨fun u v _ ↦ ?_, fun v ↦ ?_, fun v hvs hvt ↦ ?_,
      fun v ↦ by fin_cases v <;> decide, fun u v e ↦ ?_, ?_⟩
    · change Optimization.IsBinary ((if fig8ElemMask u v = true then (1 : ℤ) else 0 : ℤ) : ℝ)
      by_cases h : fig8ElemMask u v = true <;> simp [h]
    · have : fig8ElemC v = 0 ∨ fig8ElemC v = 1 := by fin_cases v <;> decide
      rcases this with h | h <;> simp [h]
    · rw [show fig8Net.source = 0 from rfl] at hvs
      rw [show fig8Net.sink = 4 from rfl] at hvt
      change excessAt (fun ⦃a b : Fin 5⦄ (_ : fig8Net.digraph.AdjHom a b) ↦ fig8ElemXVal a b) v = 0
      rw [excessAt_finDigraph_val fig8Net.digraph fig8Adj (fun _ _ ↦ Iff.rfl)]
      have hv : v ≠ 0 ∧ v ≠ 4 := ⟨hvs, hvt⟩
      revert v hv; decide
    · have he : fig8Adj u v = true := e.down
      change fig8ElemD v ≥
        fig8ElemD u + 1 + ((5 : ℤ) - 1) * (fig8ElemXVal u v - 1 - fig8ElemC v)
      revert u v he; decide
    · rw [show fig8Net.source = 0 from rfl]
      change (∑ v : Fin 5, ∑ _e : fig8Net.digraph.AdjHom 0 v, fig8ElemXVal 0 v) +
        ∑ v : Fin 5, fig8ElemC v ≤ 1
      rw [sum_finDigraph_out_int fig8Net.digraph fig8Adj (fun _ _ ↦ Iff.rfl)]
      decide
  refine ⟨hpce, fun hsat ↦ ?_⟩
  rw [satisfiesPathCycleElement_iff] at hsat
  have hout1 := hsat.2.2.1 1
  change (∑ v : Fin 5, ∑ _e : fig8Net.digraph.AdjHom 1 v, fig8ElemXVal 1 v) ≤ 1 at hout1
  rw [sum_finDigraph_out_int fig8Net.digraph fig8Adj (fun _ _ ↦ Iff.rfl)] at hout1
  revert hout1; decide

private lemma count_fst_arrows_le_one_of_isCycle {V : Type*} [DecidableEq V] {Q : V → V → Type*}
    {a : V} {c : ArrowWalk Q a a} (hc : c.IsCycle) (u : V) :
    (c.arrows.map (fun b ↦ b.1)).count u ≤ 1 := by
  have hperm : c.vertices.tail.Perm c.vertices.dropLast := by
    cases c with
    | nil => exact absurd ((ArrowWalk.isCycle_def _).mp hc).1 (by simp)
    | @cons w _ q e =>
      change ArrowWalk Q a w at q
      have hhead : q.vertices.head? = some a := @Quiver.Path.vertices_head? V ⟨Q⟩ a w q
      have hq_eq : q.vertices = a :: q.vertices.tail := List.eq_cons_of_mem_head? hhead
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.dropLast_concat]
      conv_lhs => rw [hq_eq, List.cons_append, List.tail_cons]
      exact (List.perm_append_singleton a q.vertices.tail).trans (by rw [← hq_eq])
  have hcnt : c.vertices.dropLast.count u ≤ 1 :=
    List.nodup_iff_count_le_one.mp (hperm.nodup_iff.mp ((ArrowWalk.isCycle_def _).mp hc).2) u
  rwa [← map_fst_arrows_eq_dropLast c] at hcnt

private lemma fig8_isPath_not_mem_cycles {p : ArrowWalk fig8Net.digraph.AdjHom 0 4}
    (hp : p.IsPath) :
    (⟨1, 2, ⟨rfl⟩⟩ : Σ u v : Fin 5, fig8Net.digraph.AdjHom u v) ∉ p.arrows ∧
    (⟨1, 3, ⟨rfl⟩⟩ : Σ u v : Fin 5, fig8Net.digraph.AdjHom u v) ∉ p.arrows := by
  have hno : ∀ (v : Fin 5) (h1v : fig8Net.digraph.AdjHom 1 v), v = 2 ∨ v = 3 →
      (⟨1, v, h1v⟩ : Σ a b : Fin 5, fig8Net.digraph.AdjHom a b) ∉ p.arrows := by
    intro v h1v hv23 hmem
    obtain ⟨h1p, hvp, hlt⟩ := isPath_idxOf_lt_of_mem_arrows p hp hmem
    have hv_ne : v ≠ 4 := by rcases hv23 with rfl | rfl <;> decide
    have hdrop : p.vertices.dropLast ++ [4] = p.vertices :=
      @Quiver.Path.dropLast_append_end_eq _ ⟨fig8Net.digraph.AdjHom⟩ 0 4 p
    have hv_drop : v ∈ p.vertices.dropLast := by
      rw [← hdrop, List.mem_append, List.mem_singleton] at hvp
      exact hvp.resolve_right hv_ne
    rw [← map_fst_arrows_eq_dropLast, List.mem_map] at hv_drop
    obtain ⟨⟨a, b, e⟩, he_mem, ha⟩ := hv_drop
    dsimp only at ha
    have hadj : fig8Adj v b = true := ha ▸ e.down
    have hb1 : b = 1 := by
      rcases hv23 with rfl | rfl
      · exact (by decide : ∀ x : Fin 5, fig8Adj 2 x = true → x = 1) b hadj
      · exact (by decide : ∀ x : Fin 5, fig8Adj 3 x = true → x = 1) b hadj
    subst hb1
    obtain ⟨_, _, hlt2⟩ := isPath_idxOf_lt_of_mem_arrows p hp he_mem
    rw [ha] at hlt2
    omega
  exact ⟨hno 2 ⟨rfl⟩ (.inl rfl), hno 3 ⟨rfl⟩ (.inr rfl)⟩

/-- `fig8Net` admits no `2`-FDPC (every FDPC needs at least `3` elements: `[s, a, t]`, `[a, b,
a]`, and `[a, c, a]`). -/
theorem fig8Net_not_hasFDPC_2 : ¬ HasFDPC fig8Net 2 := by
  classical
  rintro ⟨m, hm2, D, hD⟩
  obtain ⟨i0, hi0_m⟩ := exists_walk_covering_edge fig8Net D (u := 0) (v := 1) ⟨rfl⟩
  obtain ⟨j1, hj1_m⟩ := exists_walk_covering_edge fig8Net D (u := 1) (v := 2) ⟨rfl⟩
  obtain ⟨j2, hj2_m⟩ := exists_walk_covering_edge fig8Net D (u := 1) (v := 3) ⟨rfl⟩
  have hi0_st := walk_isPath_of_mem_source_edge_fdpc fig8Net D hD hi0_m
  have hne01 : i0 ≠ j1 := by
    rintro rfl
    rcases hDi : D.walks i0 with ⟨a, b, w⟩
    have hkind := hD i0; rw [hDi] at hkind hj1_m
    rcases hkind with ⟨rfl, rfl, hp⟩ | ⟨rfl, _⟩
    · exact (fig8_isPath_not_mem_cycles hp).1 hj1_m
    · rw [hDi] at hi0_st; exact absurd (hi0_st.1.symm.trans hi0_st.2) (by decide)
  have hne02 : i0 ≠ j2 := by
    rintro rfl
    rcases hDi : D.walks i0 with ⟨a, b, w⟩
    have hkind := hD i0; rw [hDi] at hkind hj2_m
    rcases hkind with ⟨rfl, rfl, hp⟩ | ⟨rfl, _⟩
    · exact (fig8_isPath_not_mem_cycles hp).2 hj2_m
    · rw [hDi] at hi0_st; exact absurd (hi0_st.1.symm.trans hi0_st.2) (by decide)
  have hne12 : j1 ≠ j2 := by
    rintro rfl
    rcases hDj : D.walks j1 with ⟨a, b, w⟩
    have hkind := hD j1; rw [hDj] at hkind hj1_m hj2_m
    rcases hkind with ⟨rfl, rfl, hp⟩ | ⟨rfl, hc⟩
    · exact (fig8_isPath_not_mem_cycles hp).1 hj1_m
    · dsimp only at hc
      have hcnt := count_fst_arrows_le_one_of_isCycle hc (1 : Fin 5)
      have hne : (⟨1, 2, ⟨rfl⟩⟩ : Σ u v : Fin 5, fig8Net.digraph.AdjHom u v) ≠ ⟨1, 3, ⟨rfl⟩⟩ :=
        fun h ↦ by
          have := (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).1
          revert this; decide
      obtain ⟨l1, l2, hl⟩ := List.append_of_mem hj1_m
      have hj2' : (⟨1, 3, ⟨rfl⟩⟩ : Σ u v : Fin 5, fig8Net.digraph.AdjHom u v) ∈ l1 ++ l2 := by
        have := hj2_m; rw [hl, List.mem_append, List.mem_cons] at this
        rcases this with h | h | h
        · exact List.mem_append_left _ h
        · exact absurd h.symm hne
        · exact List.mem_append_right _ h
      have h2 : 2 ≤ (w.arrows.map (fun b ↦ b.1)).count (1 : Fin 5) := by
        rw [hl, List.map_append, List.map_cons, List.count_append, List.count_cons_self]
        have hmem : (1 : Fin 5) ∈ (l1 ++ l2).map (fun b ↦ b.1) :=
          List.mem_map.mpr ⟨⟨1, 3, ⟨rfl⟩⟩, hj2', rfl⟩
        rw [List.map_append] at hmem
        have hpos : 0 < (l1.map (fun b ↦ b.1)).count 1 + (l2.map (fun b ↦ b.1)).count 1 := by
          rw [← List.count_append]; exact List.count_pos_iff.mpr hmem
        omega
      omega
  have hcard : ({i0, j1, j2} : Finset (Fin m)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne12]
    simp [hne01, hne02]
  have hle := Finset.card_le_univ ({i0, j1, j2} : Finset (Fin m))
  rw [hcard, Fintype.card_fin] at hle
  omega

private def fig8PathMask (u v : Fin 5) : Bool := (u == 0 && v == 1) || (u == 1 && v == 4)
private def fig8PathXVal (u v : Fin 5) : ℤ := if fig8PathMask u v = true then 1 else 0
private def fig8PathD : Fin 5 → ℤ := ![1, 2, 1, 1, 3]

/-- **Discrepancy 1 (full `k = 2` ILP)**: `¬ HasFDPC fig8Net 2`, yet `k = 2` variables satisfy
`PaperPC_WithoutOutBound`, positive weights `w > 0`, `SatisfiesProdLin` (both `M = maxEdgeFlow`
and `M = f_{uv}`), and the flow decomposition equations. -/
theorem errata_modPC_withoutOutBound_k2_feasible :
    ¬ HasFDPC fig8Net 2 ∧
    ∃ (x : Fin 2 → Assignment fig8Net.digraph.AdjHom ℤ) (w : Fin 2 → ℤ)
      (pi : Fin 2 → Assignment fig8Net.digraph.AdjHom ℤ) (c d : Fin 2 → Fin 5 → ℤ),
      (∀ i : Fin 2, PaperPC_WithoutOutBound fig8Net (x i) (c i) (d i)) ∧
      (∀ i : Fin 2, 0 < w i) ∧
      (∀ i : Fin 2, ∀ ⦃u v : Fin 5⦄ (e : fig8Net.digraph.AdjHom u v), 0 ≤ pi i e) ∧
      (∀ i : Fin 2, ∀ ⦃u v : Fin 5⦄ (e : fig8Net.digraph.AdjHom u v),
        SatisfiesProdLin (fig8Net.maxEdgeFlow : ℤ) (x i e) (w i) (pi i e)) ∧
      (∀ i : Fin 2, ∀ ⦃u v : Fin 5⦄ (e : fig8Net.digraph.AdjHom u v),
        SatisfiesProdLin (fig8Net.flow e : ℤ) (x i e) (w i) (pi i e)) ∧
      (∀ ⦃u v : Fin 5⦄ (e : fig8Net.digraph.AdjHom u v),
        (fig8Net.flow e : ℤ) = ∑ i : Fin 2, pi i e) := by
  let x : Fin 2 → Assignment fig8Net.digraph.AdjHom ℤ :=
    ![fun ⦃u v⦄ _ ↦ fig8PathXVal u v, fig8ElemX]
  let w : Fin 2 → ℤ := ![1, 1]
  let pi : Fin 2 → Assignment fig8Net.digraph.AdjHom ℤ := x
  let c : Fin 2 → Fin 5 → ℤ := ![fun _ ↦ 0, fig8ElemC]
  let d : Fin 2 → Fin 5 → ℤ := ![fig8PathD, fig8ElemD]
  have hp0 : PaperPC_WithoutOutBound fig8Net (x 0) (c 0) (d 0) := by
    rw [paperPC_WithoutOutBound_iff]
    refine ⟨fun u v _ ↦ ?_, fun _ ↦ by simp [c], fun v hvs hvt ↦ ?_,
      fun v ↦ by fin_cases v <;> decide, fun u v e ↦ ?_, ?_⟩
    · change Optimization.IsBinary ((if fig8PathMask u v = true then (1 : ℤ) else 0 : ℤ) : ℝ)
      by_cases h : fig8PathMask u v = true <;> simp [h]
    · rw [show fig8Net.source = 0 from rfl] at hvs
      rw [show fig8Net.sink = 4 from rfl] at hvt
      change excessAt (fun ⦃a b : Fin 5⦄ (_ : fig8Net.digraph.AdjHom a b) ↦ fig8PathXVal a b) v = 0
      rw [excessAt_finDigraph_val fig8Net.digraph fig8Adj (fun _ _ ↦ Iff.rfl)]
      have hv : v ≠ 0 ∧ v ≠ 4 := ⟨hvs, hvt⟩
      revert v hv; decide
    · have he : fig8Adj u v = true := e.down
      change fig8PathD v ≥ fig8PathD u + 1 + ((5 : ℤ) - 1) * (fig8PathXVal u v - 1 - 0)
      revert u v he; decide
    · rw [show fig8Net.source = 0 from rfl]
      change (∑ v : Fin 5, ∑ _e : fig8Net.digraph.AdjHom 0 v, fig8PathXVal 0 v) +
        ∑ _v : Fin 5, (0 : ℤ) ≤ 1
      rw [sum_finDigraph_out_int fig8Net.digraph fig8Adj (fun _ _ ↦ Iff.rfl)]
      decide
  have hx01 : ∀ (i : Fin 2) ⦃u v : Fin 5⦄ (e : fig8Net.digraph.AdjHom u v),
      x i e = 0 ∨ x i e = 1 := by
    intro i u v _
    fin_cases i
    · change fig8PathXVal u v = 0 ∨ fig8PathXVal u v = 1; revert u v; decide
    · change fig8ElemXVal u v = 0 ∨ fig8ElemXVal u v = 1; revert u v; decide
  have hmax1 : (fig8Net.maxEdgeFlow : ℤ) = 1 := by
    refine le_antisymm ?_ ?_
    · rw [fig8Net.maxEdgeFlow_def]
      exact Int.ofNat_le.mpr (Finset.sup_le fun a _ ↦ by
        change fig8Flow a.1 a.2.1 ≤ 1
        have h : fig8Adj a.1 a.2.1 = true := a.2.2.down
        simp [fig8Flow, h])
    · exact Int.ofNat_le.mpr (fig8Net.le_maxEdgeFlow (⟨rfl⟩ : fig8Net.digraph.AdjHom 0 1))
  have hflow1 : ∀ ⦃u v : Fin 5⦄ (e : fig8Net.digraph.AdjHom u v), (fig8Net.flow e : ℤ) = 1 := by
    intro u v e
    have h : fig8Adj u v = true := e.down
    change (fig8Flow u v : ℤ) = 1
    simp [fig8Flow, h]
  refine ⟨fig8Net_not_hasFDPC_2, x, w, pi, c, d, fun i ↦ ?_,
    fun i ↦ by fin_cases i <;> decide, fun i u v e ↦ ?_, fun i u v e ↦ ?_,
    fun i u v e ↦ ?_, fun u v e ↦ ?_⟩
  · fin_cases i <;> [exact hp0; exact errata_pc_withoutOutBound_single.1]
  · change 0 ≤ x i e; rcases hx01 i e with h | h <;> omega
  · rw [hmax1]
    have hwi : w i = 1 := by fin_cases i <;> rfl
    change SatisfiesProdLin 1 (x i e) (w i) (x i e)
    rw [hwi]
    refine (satisfiesProdLin_iff_eq_mul ?_ zero_le_one le_rfl).mpr ⟨?_, (mul_one _).symm⟩
    · rcases hx01 i e with h | h <;> omega
    · rcases hx01 i e with h | h <;> simp [h]
  · rw [hflow1 e]
    have hwi : w i = 1 := by fin_cases i <;> rfl
    change SatisfiesProdLin 1 (x i e) (w i) (x i e)
    rw [hwi]
    refine (satisfiesProdLin_iff_eq_mul ?_ zero_le_one le_rfl).mpr ⟨?_, (mul_one _).symm⟩
    · rcases hx01 i e with h | h <;> omega
    · rcases hx01 i e with h | h <;> simp [h]
  · rw [hflow1 e, Fin.sum_univ_two]
    have he : fig8Adj u v = true := e.down
    change (1 : ℤ) = fig8PathXVal u v + fig8ElemXVal u v
    revert u v he; decide

end Discrepancy1FigureEight

section Discrepancy2NoMinusC

private lemma int_isBinary_iff {z : ℤ} :
    Optimization.IsBinary (z : ℝ) ↔ z = 0 ∨ z = 1 := by
  rw [Optimization.isBinary_iff]
  constructor
  · rintro (h | h)
    · exact .inl (Int.cast_eq_zero.mp h)
    · exact .inr (by exact_mod_cast h)
  · rintro (rfl | rfl) <;> simp

private lemma fig2_noMinusC_core {k : ℕ} (M : fig2Net.digraph.AdjHom 1 2 → ℤ)
    (x : Fin k → Assignment fig2Net.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment fig2Net.digraph.AdjHom ℤ) (d : Fin k → Fin 5 → ℤ)
    (hcons : ∀ i : Fin k, ∀ v : Fin 5, v ≠ fig2Net.source → v ≠ fig2Net.sink →
      excessAt (x i) v = 0)
    (hseq : ∀ i : Fin k, ∀ ⦃u v : Fin 5⦄ (e : fig2Net.digraph.AdjHom u v),
      d i v ≥ d i u + 1 + ((Fintype.card (Fin 5) : ℤ) - 1) * (x i e - 1))
    (hpi_nn : ∀ i : Fin k, 0 ≤ pi i (⟨rfl⟩ : fig2Net.digraph.AdjHom 1 2))
    (hprod : ∀ i : Fin k,
      SatisfiesProdLin (M (⟨rfl⟩ : fig2Net.digraph.AdjHom 1 2))
        (x i (⟨rfl⟩ : fig2Net.digraph.AdjHom 1 2)) (w i)
        (pi i (⟨rfl⟩ : fig2Net.digraph.AdjHom 1 2)))
    (hsum12 : (fig2Net.flow (⟨rfl⟩ : fig2Net.digraph.AdjHom 1 2) : ℤ) =
      ∑ i : Fin k, pi i (⟨rfl⟩ : fig2Net.digraph.AdjHom 1 2)) :
    False := by
  have hf12 : (fig2Net.flow (⟨rfl⟩ : fig2Net.digraph.AdjHom 1 2) : ℤ) = 2 := rfl
  rw [hf12] at hsum12
  have hex : ∃ i : Fin k, pi i (⟨rfl⟩ : fig2Net.digraph.AdjHom 1 2) ≠ 0 := by
    by_contra h0
    push Not at h0
    rw [Finset.sum_eq_zero fun i _ ↦ h0 i] at hsum12
    omega
  obtain ⟨i, hi⟩ := hex
  have hx12 : x i (⟨rfl⟩ : fig2Net.digraph.AdjHom 1 2) = 1 := by
    have hp := (satisfiesProdLin_iff _ _ _ _).mp (hprod i)
    rcases int_isBinary_iff.mp hp.1 with hx0 | hx1
    · have hnn := hpi_nn i
      rw [hx0, mul_zero] at hp
      omega
    · exact hx1
  have h2 := hcons i 2 (by decide) (by decide)
  have h3 := hcons i 3 (by decide) (by decide)
  have h2_val : excessAt (x i) 2 =
      x i (⟨rfl⟩ : fig2Net.digraph.AdjHom 1 2) - x i (⟨rfl⟩ : fig2Net.digraph.AdjHom 2 3) := by
    rw [excessAt_def]
    have hin : (∑ u : Fin 5, ∑ e : fig2Net.digraph.AdjHom u 2, x i e) =
        x i (⟨rfl⟩ : fig2Net.digraph.AdjHom 1 2) := by
      rw [Finset.sum_eq_single (1 : Fin 5)]
      · rw [Finset.sum_eq_single (⟨rfl⟩ : fig2Net.digraph.AdjHom 1 2)]
        · intro b _ hb; exact absurd (Subsingleton.elim b ⟨rfl⟩) hb
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u _ hu
        exact Finset.sum_eq_zero fun e _ ↦
          absurd e.down ((by decide : ∀ a : Fin 5, a ≠ 1 → fig2Adj a 2 ≠ true) u hu)
      · intro h; exact absurd (Finset.mem_univ _) h
    have hout : (∑ w : Fin 5, ∑ e : fig2Net.digraph.AdjHom 2 w, x i e) =
        x i (⟨rfl⟩ : fig2Net.digraph.AdjHom 2 3) := by
      rw [Finset.sum_eq_single (3 : Fin 5)]
      · rw [Finset.sum_eq_single (⟨rfl⟩ : fig2Net.digraph.AdjHom 2 3)]
        · intro b _ hb; exact absurd (Subsingleton.elim b ⟨rfl⟩) hb
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro w _ hw
        exact Finset.sum_eq_zero fun e _ ↦
          absurd e.down ((by decide : ∀ a : Fin 5, a ≠ 3 → fig2Adj 2 a ≠ true) w hw)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hin, hout]
  have h3_val : excessAt (x i) 3 =
      x i (⟨rfl⟩ : fig2Net.digraph.AdjHom 2 3) - x i (⟨rfl⟩ : fig2Net.digraph.AdjHom 3 1) := by
    rw [excessAt_def]
    have hin : (∑ u : Fin 5, ∑ e : fig2Net.digraph.AdjHom u 3, x i e) =
        x i (⟨rfl⟩ : fig2Net.digraph.AdjHom 2 3) := by
      rw [Finset.sum_eq_single (2 : Fin 5)]
      · rw [Finset.sum_eq_single (⟨rfl⟩ : fig2Net.digraph.AdjHom 2 3)]
        · intro b _ hb; exact absurd (Subsingleton.elim b ⟨rfl⟩) hb
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u _ hu
        exact Finset.sum_eq_zero fun e _ ↦
          absurd e.down ((by decide : ∀ a : Fin 5, a ≠ 2 → fig2Adj a 3 ≠ true) u hu)
      · intro h; exact absurd (Finset.mem_univ _) h
    have hout : (∑ w : Fin 5, ∑ e : fig2Net.digraph.AdjHom 3 w, x i e) =
        x i (⟨rfl⟩ : fig2Net.digraph.AdjHom 3 1) := by
      rw [Finset.sum_eq_single (1 : Fin 5)]
      · rw [Finset.sum_eq_single (⟨rfl⟩ : fig2Net.digraph.AdjHom 3 1)]
        · intro b _ hb; exact absurd (Subsingleton.elim b ⟨rfl⟩) hb
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro w _ hw
        exact Finset.sum_eq_zero fun e _ ↦
          absurd e.down ((by decide : ∀ a : Fin 5, a ≠ 1 → fig2Adj 3 a ≠ true) w hw)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hin, hout]
  have hx23 : x i (⟨rfl⟩ : fig2Net.digraph.AdjHom 2 3) = 1 := by omega
  have hx31 : x i (⟨rfl⟩ : fig2Net.digraph.AdjHom 3 1) = 1 := by omega
  have hs12 := hseq i (⟨rfl⟩ : fig2Net.digraph.AdjHom 1 2)
  have hs23 := hseq i (⟨rfl⟩ : fig2Net.digraph.AdjHom 2 3)
  have hs31 := hseq i (⟨rfl⟩ : fig2Net.digraph.AdjHom 3 1)
  rw [hx12, sub_self, mul_zero, add_zero] at hs12
  rw [hx23, sub_self, mul_zero, add_zero] at hs23
  rw [hx31, sub_self, mul_zero, add_zero] at hs31
  omega

/-- **Discrepancy 2 (`PaperModPC_NoMinusC`)**: even though `HasFDPC fig2Net 2` holds, omitting
`- c_{vi}` from the sequential inequality makes `PaperModPC_NoMinusC fig2Net k` infeasible
for every `k : ℕ`. -/
theorem errata_modPC_noMinusC_infeasible (k : ℕ)
    (x : Fin k → Assignment fig2Net.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment fig2Net.digraph.AdjHom ℤ) (c d : Fin k → Fin 5 → ℤ) :
    ¬ PaperModPC_NoMinusC fig2Net k x w pi c d := by
  intro h
  rw [paperModPC_NoMinusC_iff] at h
  exact fig2_noMinusC_core (fun _ ↦ (fig2Net.maxEdgeFlow : ℤ)) x w pi d
    (fun i ↦ (h.1 i).2.2.2.1) (fun i _ _ e ↦ (h.1 i).2.2.2.2.2.1 e)
    (fun i ↦ h.2.2.1 i (⟨rfl⟩ : fig2Net.digraph.AdjHom 1 2))
    (fun i ↦ h.2.2.2.1 i (⟨rfl⟩ : fig2Net.digraph.AdjHom 1 2))
    (h.2.2.2.2 (⟨rfl⟩ : fig2Net.digraph.AdjHom 1 2))

/-- **Discrepancy 2 (`PaperLiteralModPC`, `main.tex:816`)**: `PaperLiteralModPC fig2Net k` is
infeasible for every `k : ℕ` while `HasFDPC fig2Net 2` holds. -/
theorem errata_literalModPC_infeasible (k : ℕ)
    (x : Fin k → Assignment fig2Net.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment fig2Net.digraph.AdjHom ℤ) (c d : Fin k → Fin 5 → ℤ) :
    ¬ PaperLiteralModPC fig2Net k x w pi c d := by
  intro h
  rw [paperLiteralModPC_iff] at h
  exact fig2_noMinusC_core (fun e ↦ (fig2Net.flow e : ℤ)) x w pi d
    (fun i ↦ (h.1 i).2.2.1) (fun i _ _ e ↦ (h.1 i).2.2.2.2.1 e)
    (fun i ↦ h.2.2.1 i (⟨rfl⟩ : fig2Net.digraph.AdjHom 1 2))
    (fun i ↦ h.2.2.2.1 i (⟨rfl⟩ : fig2Net.digraph.AdjHom 1 2))
    (h.2.2.2.2 (⟨rfl⟩ : fig2Net.digraph.AdjHom 1 2))

end Discrepancy2NoMinusC

section Discrepancy3FlowBigM

/-- **Discrepancy 3 (scalar big-`M`, `main.tex:287`)**: `SatisfiesProdLin M 0 w π` with
`0 ≤ π` fails whenever `w > M`, so `M = f_{uv}` is invalid when `f_{uv} = 1 < 2 = w_i`. -/
theorem errata_prodLin_flow_infeasible :
    ¬ ∃ pi : ℤ, 0 ≤ pi ∧ SatisfiesProdLin 1 0 2 pi := by
  rintro ⟨pi, h0, hlin⟩
  rw [satisfiesProdLin_iff] at hlin
  omega

/-- Adjacency matrix of the 4-vertex parallel-branch network (`0=s, 1=a, 2=b, 3=t`). -/
@[expose] def fourVertexAdj (u v : Fin 4) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 3) || (u == 0 && v == 2) || (u == 2 && v == 3)

/-- Flow values of `fourVertexNet`: `(0,1), (1,3)` carry flow `1`; `(0,2), (2,3)` carry `2`. -/
@[expose] def fourVertexFlow (u v : Fin 4) : ℕ :=
  if (u == 0 && v == 1) || (u == 1 && v == 3) then 1 else
  if (u == 0 && v == 2) || (u == 2 && v == 3) then 2 else 0

/-- Spanning-tree parent map for `fourVertexNet`. -/
@[expose] def fourVertexParent : Fin 4 → Fin 4
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1

/-- 4-vertex flow network with unique decomposition weights `1` and `2`, witnessing infeasibility of
`M = f_{uv}` in Models 1–3 (`main.tex:813, 815, 836, 838, 858, 860`) and `d_{vi} ∈ ℤ^+`
(`main.tex:874`). -/
@[expose] def fourVertexNet : FlowNetwork (Fin 4) :=
  mkFinFlowNetwork fourVertexAdj 0 3 fourVertexParent fourVertexFlow rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `fourVertexNet` admits a 2-FDT (and hence 2-FDPC): `[0, 1, 3]` (weight `1`) and `[0, 2, 3]`
(weight `2`). -/
theorem fourVertex_hasFDT_2 : HasFDT fourVertexNet 2 := by
  let p0 := mkFinWalk fourVertexAdj (u := 0) (v := 3) [0, 1, 3] (by decide)
  let p1 := mkFinWalk fourVertexAdj (u := 0) (v := 3) [0, 2, 3] (by decide)
  have ht0 : IsTrail p0 := isTrail_of_nodup_map_pairs p0 (by rw [mkFinWalk_map_pairs]; decide)
  have ht1 : IsTrail p1 := isTrail_of_nodup_map_pairs p1 (by rw [mkFinWalk_map_pairs]; decide)
  let walks : Fin 2 → Σ a b : Fin 4, ArrowWalk (finDigraph fourVertexAdj).AdjHom a b :=
    ![⟨0, 3, p0⟩, ⟨0, 3, p1⟩]
  let weights : Fin 2 → ℕ := ![1, 2]
  have hsum : (∑ i : Fin 2, walkAssignment (walks i).2.2 (weights i : ℤ)) =
      fourVertexNet.intFlow := by
    ext u v e
    rw [assignment_fin_sum_apply, Fin.sum_univ_two]
    simp only [walks, weights, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [walkAssignment_mkFinWalk, walkAssignment_mkFinWalk]
    have he : fourVertexAdj u v = true := e.down
    rw [show fourVertexNet.intFlow e = (fourVertexFlow u v : ℤ) from rfl]
    revert u v he; decide
  refine ⟨2, le_rfl, ⟨walks, weights, fun i ↦ by fin_cases i <;> decide, hsum⟩, fun i ↦ ?_⟩
  rw [show fourVertexNet.source = 0 from rfl, show fourVertexNet.sink = 3 from rfl]
  fin_cases i
  · exact ⟨rfl, rfl, ht0⟩
  · exact ⟨rfl, rfl, ht1⟩

/-- `fourVertexNet` admits a 2-FDPC: `[0, 1, 3]` (weight `1`) and `[0, 2, 3]` (weight `2`). -/
theorem fourVertex_hasFDPC_2 : HasFDPC fourVertexNet 2 := by
  let p0 := mkFinWalk fourVertexAdj (u := 0) (v := 3) [0, 1, 3] (by decide)
  let p1 := mkFinWalk fourVertexAdj (u := 0) (v := 3) [0, 2, 3] (by decide)
  have hp0 : p0.IsPath := isPath_of_vertices_nodup (by rw [mkFinWalk_vertices]; decide)
  have hp1 : p1.IsPath := isPath_of_vertices_nodup (by rw [mkFinWalk_vertices]; decide)
  let walks : Fin 2 → Σ a b : Fin 4, ArrowWalk (finDigraph fourVertexAdj).AdjHom a b :=
    ![⟨0, 3, p0⟩, ⟨0, 3, p1⟩]
  let weights : Fin 2 → ℕ := ![1, 2]
  have hsum : (∑ i : Fin 2, walkAssignment (walks i).2.2 (weights i : ℤ)) =
      fourVertexNet.intFlow := by
    ext u v e
    rw [assignment_fin_sum_apply, Fin.sum_univ_two]
    simp only [walks, weights, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [walkAssignment_mkFinWalk, walkAssignment_mkFinWalk]
    have he : fourVertexAdj u v = true := e.down
    rw [show fourVertexNet.intFlow e = (fourVertexFlow u v : ℤ) from rfl]
    revert u v he; decide
  refine ⟨2, le_rfl, ⟨walks, weights, fun i ↦ by fin_cases i <;> decide, hsum⟩, fun i ↦ ?_⟩
  rw [show fourVertexNet.source = 0 from rfl, show fourVertexNet.sink = 3 from rfl]
  fin_cases i
  · exact .inl ⟨rfl, rfl, hp0⟩
  · exact .inl ⟨rfl, rfl, hp1⟩

private lemma fourVertex_sum_out_source (f : Assignment fourVertexNet.digraph.AdjHom ℤ) :
    (∑ v : Fin 4, ∑ e : fourVertexNet.digraph.AdjHom 0 v, f e) =
      f (⟨rfl⟩ : fourVertexNet.digraph.AdjHom 0 1) +
        f (⟨rfl⟩ : fourVertexNet.digraph.AdjHom 0 2) := by
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  rw [← Finset.add_sum_erase Finset.univ
    (fun v ↦ ∑ e : fourVertexNet.digraph.AdjHom 0 v, f e) (Finset.mem_univ (1 : Fin 4))]
  rw [← Finset.add_sum_erase (Finset.univ.erase (1 : Fin 4))
    (fun v ↦ ∑ e : fourVertexNet.digraph.AdjHom 0 v, f e)
    (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ (2 : Fin 4)⟩)]
  have h0 : ∑ v ∈ (Finset.univ.erase (1 : Fin 4)).erase (2 : Fin 4),
      ∑ e : fourVertexNet.digraph.AdjHom 0 v, f e = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ Finset.sum_eq_zero fun e _ ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hv
    exact absurd e.down
      ((by decide : ∀ a : Fin 4, a ≠ 2 → a ≠ 1 → fourVertexAdj 0 a ≠ true) v hv.1 hv.2.1)
  have s1 : (∑ e : fourVertexNet.digraph.AdjHom 0 1, f e) =
      f (⟨rfl⟩ : fourVertexNet.digraph.AdjHom 0 1) := by
    rw [Finset.sum_eq_single (⟨rfl⟩ : fourVertexNet.digraph.AdjHom 0 1)]
    · intro b _ hb; exact absurd (Subsingleton.elim b ⟨rfl⟩) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  have s2 : (∑ e : fourVertexNet.digraph.AdjHom 0 2, f e) =
      f (⟨rfl⟩ : fourVertexNet.digraph.AdjHom 0 2) := by
    rw [Finset.sum_eq_single (⟨rfl⟩ : fourVertexNet.digraph.AdjHom 0 2)]
    · intro b _ hb; exact absurd (Subsingleton.elim b ⟨rfl⟩) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h0, add_zero, s1, s2]

private lemma fourVertex_flowBigM_core
    (x : Fin 2 → Assignment fourVertexNet.digraph.AdjHom ℤ) (w : Fin 2 → ℤ)
    (pi : Fin 2 → Assignment fourVertexNet.digraph.AdjHom ℤ)
    (hout : ∀ i : Fin 2, (∑ v : Fin 4, ∑ e : fourVertexNet.digraph.AdjHom 0 v, x i e) ≤ 1)
    (hpi_nn : ∀ i : Fin 2, ∀ ⦃u v : Fin 4⦄ (e : fourVertexNet.digraph.AdjHom u v), 0 ≤ pi i e)
    (hprod : ∀ i : Fin 2, ∀ ⦃u v : Fin 4⦄ (e : fourVertexNet.digraph.AdjHom u v),
      SatisfiesProdLin (fourVertexNet.flow e : ℤ) (x i e) (w i) (pi i e))
    (hflow : ∀ ⦃u v : Fin 4⦄ (e : fourVertexNet.digraph.AdjHom u v),
      (fourVertexNet.flow e : ℤ) = ∑ i : Fin 2, pi i e) : False := by
  let e01 : fourVertexNet.digraph.AdjHom 0 1 := ⟨rfl⟩
  let e02 : fourVertexNet.digraph.AdjHom 0 2 := ⟨rfl⟩
  have he01 : (⟨rfl⟩ : fourVertexNet.digraph.AdjHom 0 1) = e01 := Subsingleton.elim _ _
  have he02 : (⟨rfl⟩ : fourVertexNet.digraph.AdjHom 0 2) = e02 := Subsingleton.elim _ _
  have ho0 := hout 0; have ho1 := hout 1
  rw [fourVertex_sum_out_source, he01, he02] at ho0 ho1
  have h1 := hflow e01; have h2 := hflow e02
  rw [Fin.sum_univ_two] at h1 h2
  have hf1 : (fourVertexNet.flow e01 : ℤ) = 1 := rfl
  have hf2 : (fourVertexNet.flow e02 : ℤ) = 2 := rfl
  rw [hf1] at h1; rw [hf2] at h2
  have p01 := (satisfiesProdLin_iff _ _ _ _).mp (hprod 0 e01)
  have p11 := (satisfiesProdLin_iff _ _ _ _).mp (hprod 1 e01)
  have p02 := (satisfiesProdLin_iff _ _ _ _).mp (hprod 0 e02)
  have p12 := (satisfiesProdLin_iff _ _ _ _).mp (hprod 1 e02)
  rw [hf1] at p01 p11; rw [hf2] at p02 p12
  have nn01 := hpi_nn 0 e01; have nn11 := hpi_nn 1 e01
  have nn02 := hpi_nn 0 e02; have nn12 := hpi_nn 1 e02
  rcases int_isBinary_iff.mp p01.1 with hx01 | hx01 <;>
    rcases int_isBinary_iff.mp p11.1 with hx11 | hx11 <;>
    rcases int_isBinary_iff.mp p02.1 with hx02 | hx02 <;>
    rcases int_isBinary_iff.mp p12.1 with hx12 | hx12 <;>
    rw [hx01] at p01 ho0 <;> rw [hx11] at p11 ho1 <;>
    rw [hx02] at p02 ho0 <;> rw [hx12] at p12 ho1 <;> omega

/-- **Discrepancy 3 (`PaperModPC_WithFlowBigM`)**: `HasFDPC fourVertexNet 2` holds, yet
`PaperModPC_WithFlowBigM fourVertexNet 2` is infeasible. -/
theorem errata_modPC_withFlowBigM_infeasible
    (x : Fin 2 → Assignment fourVertexNet.digraph.AdjHom ℤ) (w : Fin 2 → ℤ)
    (pi : Fin 2 → Assignment fourVertexNet.digraph.AdjHom ℤ) (c d : Fin 2 → Fin 4 → ℤ) :
    ¬ PaperModPC_WithFlowBigM fourVertexNet 2 x w pi c d := by
  intro h
  rw [paperModPC_WithFlowBigM_iff] at h
  have hout : ∀ i : Fin 2,
      (∑ v : Fin 4, ∑ e : fourVertexNet.digraph.AdjHom 0 v, x i e) ≤ 1 := fun i ↦ by
    have hp := (satisfiesPathCycleElement_iff _ _ _ _).mp (h.1 i)
    have hcnn : 0 ≤ ∑ v : Fin 4, c i v := Finset.sum_nonneg fun v _ ↦ by
      rcases int_isBinary_iff.mp (hp.2.1 v) with h0 | h1 <;> omega
    have hs := hp.2.2.2.2.2.2
    rw [show fourVertexNet.source = 0 from rfl] at hs
    omega
  exact fourVertex_flowBigM_core x w pi hout h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- **Discrepancy 3 (`PaperModPT_WithFlowBigM`, `main.tex:836, 838`)**: `HasFDT fourVertexNet 2`
holds, yet `PaperModPT_WithFlowBigM fourVertexNet 2` is infeasible for every `Cset`. -/
theorem errata_modPT_withFlowBigM_infeasible (Cset : Finset (SCSubgraph fourVertexNet.digraph))
    (x : Fin 2 → Assignment fourVertexNet.digraph.AdjHom ℤ) (w : Fin 2 → ℤ)
    (pi : Fin 2 → Assignment fourVertexNet.digraph.AdjHom ℤ)
    (beta : SCSubgraph fourVertexNet.digraph → Fin 2 → ℤ) :
    ¬ PaperModPT_WithFlowBigM fourVertexNet 2 Cset x w pi beta := by
  intro h
  rw [paperModPT_WithFlowBigM_iff] at h
  exact fourVertex_flowBigM_core x w pi
    (fun i ↦ by
      have hs := ((satisfiesTrailCons_iff _ _).mp h.1).2.1 i
      rw [show fourVertexNet.source = 0 from rfl] at hs
      exact hs)
    h.2.2.1 h.2.2.2.2.1 fun u v e ↦ (fourVertexNet.intFlow_apply e).symm.trans (h.2.2.2.1 u v e)

end Discrepancy3FlowBigM

section Discrepancy4ExactKPC

/-- Adjacency matrix of the 2-vertex single-edge network (`0=s, 1=t`). -/
@[expose] def twoNodeAdj (u v : Fin 2) : Bool := (u == 0 && v == 1)

/-- Unit flow on `0 → 1`. -/
@[expose] def twoNodeFlow (u v : Fin 2) : ℕ := if u == 0 && v == 1 then 1 else 0

/-- Spanning-tree parent map for `twoNodeNet`. -/
@[expose] def twoNodeParent : Fin 2 → Fin 2
  | 0 => 0 | 1 => 0

/-- Minimal 2-vertex flow network with unique path `[0, 1]` of weight `1`. -/
@[expose] def twoNodeNet : FlowNetwork (Fin 2) :=
  mkFinFlowNetwork twoNodeAdj 0 1 twoNodeParent twoNodeFlow rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `twoNodeNet` admits no exact 2-element FDPC (`HasExactFDPC twoNodeNet 2` is false). -/
theorem twoNodeNet_not_hasExactFDPC_2 : ¬ HasExactFDPC twoNodeNet 2 := by
  rintro ⟨D, hD⟩
  have h1 : ∀ i : Fin 2,
      walkAssignment (D.walks i).2.2 (1 : ℤ) (⟨rfl⟩ : twoNodeNet.digraph.AdjHom 0 1) = 1 := by
    intro i
    rcases hwi : D.walks i with ⟨a, b, w⟩
    have hkind := hD i
    rw [hwi] at hkind
    rcases hkind with ⟨rfl, rfl, hp⟩ | ⟨rfl, hc⟩
    · have hsum := sum_out_source_walk_eq_one twoNodeNet
        (by decide : twoNodeNet.source ≠ twoNodeNet.sink) w
      change (∑ v : Fin 2, ∑ e : twoNodeNet.digraph.AdjHom 0 v,
        walkAssignment w (1 : ℤ) e) = 1 at hsum
      have hcol : (∑ v : Fin 2, ∑ e : twoNodeNet.digraph.AdjHom 0 v,
            walkAssignment w (1 : ℤ) e) =
          walkAssignment w (1 : ℤ) (⟨rfl⟩ : twoNodeNet.digraph.AdjHom 0 1) := by
        rw [Finset.sum_eq_single (1 : Fin 2)]
        · rw [Finset.sum_eq_single (⟨rfl⟩ : twoNodeNet.digraph.AdjHom 0 1)]
          · intro b _ hb; exact absurd (Subsingleton.elim b ⟨rfl⟩) hb
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro v _ hv
          exact Finset.sum_eq_zero fun e _ ↦
            absurd e.down ((by decide : ∀ a : Fin 2, a ≠ 1 → twoNodeAdj 0 a ≠ true) v hv)
        · intro h; exact absurd (Finset.mem_univ _) h
      rwa [hcol] at hsum
    · exfalso
      dsimp only at hc
      cases w with
      | nil => exact absurd ((ArrowWalk.isCycle_def _).mp hc).1 (by simp)
      | @cons u _ q e =>
        change ArrowWalk twoNodeNet.digraph.AdjHom a u at q
        change twoNodeNet.digraph.AdjHom u a at e
        have ha1 : u = 0 ∧ a = 1 :=
          (by decide : ∀ x y : Fin 2, twoNodeAdj x y = true → x = 0 ∧ y = 1) u a e.down
        have hlen := ((ArrowWalk.isCycle_def (q.cons e)).mp hc).1
        rcases ha1 with ⟨rfl, rfl⟩
        have hadj : ∀ x y : Fin 2, twoNodeNet.digraph.Adj x y → y = 1 := fun x y h ↦
          (by decide : ∀ x y : Fin 2, twoNodeAdj x y = true → y = 1) x y h
        have hreach : ReflTransGen twoNodeNet.digraph.Adj 1 0 :=
          Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q⟩
        rcases Relation.ReflTransGen.cases_tail hreach with heq | ⟨z, _, hz0⟩
        · revert heq; decide
        · exact absurd (hadj z 0 hz0) (by decide)
  have hsum := congrFun (congrFun (congrFun D.sum_eq 0) 1) ⟨rfl⟩
  rw [assignment_fin_sum_apply, Fin.sum_univ_two, twoNodeNet.intFlow_apply,
    show (twoNodeNet.flow (⟨rfl⟩ : twoNodeNet.digraph.AdjHom 0 1) : ℤ) = 1 from rfl] at hsum
  simp_rw [walkAssignment_natCast, h1, mul_one] at hsum
  have hw0 := D.weights_pos 0
  have hw1 := D.weights_pos 1
  omega

/-- **Discrepancy 4 (`eq:paths+cycles-together2`, `main.tex:345`)**: `¬ HasExactFDPC twoNodeNet 2`,
yet the literal exact-`k` modification `PaperPC_ExactK_Literal twoNodeNet 2` is satisfiable (because
an empty slot `x₁ = 0` can set `c_{s,1} = 1`). -/
theorem errata_exactK_pc_literal_feasible_2 :
    ¬ HasExactFDPC twoNodeNet 2 ∧
    ∃ (x : Fin 2 → Assignment twoNodeNet.digraph.AdjHom ℤ) (w : Fin 2 → ℤ)
      (pi : Fin 2 → Assignment twoNodeNet.digraph.AdjHom ℤ) (c d : Fin 2 → Fin 2 → ℤ),
      PaperPC_ExactK_Literal twoNodeNet 2 x w pi c d := by
  let p0 := mkFinWalk twoNodeAdj (u := 0) (v := 1) [0, 1] (by decide)
  have hp0 : p0.IsPath := isPath_of_vertices_nodup (by rw [mkFinWalk_vertices]; decide)
  have h1 : HasFDPC twoNodeNet 1 := by
    let walks : Fin 1 → Σ a b : Fin 2, ArrowWalk (finDigraph twoNodeAdj).AdjHom a b := ![⟨0, 1, p0⟩]
    let weights : Fin 1 → ℕ := ![1]
    have hsum : (∑ i : Fin 1, walkAssignment (walks i).2.2 (weights i : ℤ)) =
        twoNodeNet.intFlow := by
      ext u v e
      rw [assignment_fin_sum_apply, Fin.sum_univ_one]
      simp only [walks, weights, Matrix.cons_val_zero]
      rw [walkAssignment_mkFinWalk]
      have he : twoNodeAdj u v = true := e.down
      rw [show twoNodeNet.intFlow e = (twoNodeFlow u v : ℤ) from rfl]
      revert u v he; decide
    refine ⟨1, le_rfl, ⟨walks, weights, fun i ↦ by fin_cases i; decide, hsum⟩, fun i ↦ ?_⟩
    rw [show twoNodeNet.source = 0 from rfl, show twoNodeNet.sink = 1 from rfl]
    fin_cases i; exact .inl ⟨rfl, rfl, hp0⟩
  exact ⟨twoNodeNet_not_hasExactFDPC_2,
    (hasFDPC_iff_exists_paperPC_exactK_literal twoNodeNet 2).mp (h1.mono (by decide))⟩

end Discrepancy4ExactKPC

section Discrepancy5Tarjan

/-- **Discrepancy 5 (`main.tex:441`)**: on `fig5Net` with the valid trail `fig5W3` (skipping vertex
`a = 1`), `tarjanAuxDigraph` induced on `activeTerminalSet` is strongly connected, whereas the
unrestricted `tarjanAuxDigraph` on all of `V` is not strongly connected. -/
theorem errata_tarjan_unvisited_not_sc :
    ((tarjanAuxDigraph fig5Net.digraph 0 9 (fig5W3 : Set _)).induce
      (activeTerminalSet fig5Net.digraph 0 9 (fig5W3 : Set _))).IsStronglyConnected ∧
    ¬ (tarjanAuxDigraph fig5Net.digraph 0 9 (fig5W3 : Set _)).IsStronglyConnected := by
  refine ⟨fig5_iter3_spec.2.2.2.2.2,
    not_isStronglyConnected_tarjanAux_of_exists_notMem_activeTerminalSet fig5Net.digraph
      (fig5W3 : Set _) ⟨1, ?_⟩⟩
  rw [mem_activeTerminalSet]
  rintro (⟨w, h1w | hw1⟩ | h0 | h9)
  · obtain ⟨_, he⟩ := (edgeSetDigraph_adj fig5Net.digraph _ 1 w).mp h1w
    rw [Finset.mem_coe, mem_fig5W3] at he
    exact (by decide : ∀ a : Fin 10, fig5W3Mask 1 a ≠ true) w he
  · obtain ⟨_, he⟩ := (edgeSetDigraph_adj fig5Net.digraph _ w 1).mp hw1
    rw [Finset.mem_coe, mem_fig5W3] at he
    exact (by decide : ∀ a : Fin 10, fig5W3Mask a 1 ≠ true) w he
  · revert h0; decide
  · revert h9; decide

end Discrepancy5Tarjan

section Discrepancy6OmitNInReach1

/-- Adjacency matrix of the 3-vertex directed path `0 → 1 → 2`. -/
@[expose] def path3Adj (u v : Fin 3) : Bool := (u == 0 && v == 1) || (u == 1 && v == 2)

/-- Unit flow on `0 → 1` and `1 → 2`. -/
@[expose] def path3Flow (u v : Fin 3) : ℕ := if path3Adj u v then 1 else 0

/-- Spanning-tree parent map for `path3Net`. -/
@[expose] def path3Parent : Fin 3 → Fin 3
  | 0 => 0 | 1 => 0 | 2 => 1

/-- 3-vertex path flow network (`0 → 1 → 2`, unit flow). -/
@[expose] def path3Net : FlowNetwork (Fin 3) :=
  mkFinFlowNetwork path3Adj 0 2 path3Parent path3Flow rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `path3Net` admits a 1-FDT via `[0, 1, 2]` of weight `1`. -/
theorem path3Net_hasFDT_1 : HasFDT path3Net 1 := by
  let p := mkFinWalk path3Adj (u := 0) (v := 2) [0, 1, 2] (by decide)
  have hp : IsTrail p := isTrail_of_nodup_map_pairs p (by rw [mkFinWalk_map_pairs]; decide)
  let walks : Fin 1 → Σ a b : Fin 3, ArrowWalk (finDigraph path3Adj).AdjHom a b := ![⟨0, 2, p⟩]
  let weights : Fin 1 → ℕ := ![1]
  have hsum : (∑ i : Fin 1, walkAssignment (walks i).2.2 (weights i : ℤ)) = path3Net.intFlow := by
    ext u v e
    rw [assignment_fin_sum_apply, Fin.sum_univ_one]
    simp only [walks, weights, Matrix.cons_val_zero]
    rw [walkAssignment_mkFinWalk]
    have he : path3Adj u v = true := e.down
    rw [show path3Net.intFlow e = (path3Flow u v : ℤ) from rfl]
    revert u v he; decide
  refine ⟨1, le_rfl, ⟨walks, weights, fun i ↦ by fin_cases i; decide, hsum⟩, fun i ↦ ?_⟩
  rw [show path3Net.source = 0 from rfl, show path3Net.sink = 2 from rfl]
  fin_cases i; exact ⟨rfl, rfl, hp⟩

private lemma path3_in_one_eq {α : Type*} [AddCommMonoid α]
    (f : Assignment path3Net.digraph.AdjHom α) :
    (∑ u : Fin 3, ∑ e : path3Net.digraph.AdjHom u 1, f e) =
      f (⟨rfl⟩ : path3Net.digraph.AdjHom 0 1) := by
  rw [Finset.sum_eq_single (0 : Fin 3)]
  · rw [Finset.sum_eq_single (⟨rfl⟩ : path3Net.digraph.AdjHom 0 1)]
    · intro b _ hb; exact absurd (Subsingleton.elim b ⟨rfl⟩) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu
    exact Finset.sum_eq_zero fun e _ ↦
      absurd e.down ((by decide : ∀ a : Fin 3, a ≠ 0 → path3Adj a 1 ≠ true) u hu)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Discrepancy 6 (`PaperPW_OmitNInReach1`, `main.tex:601, 861, 894`)**: for any `0 < M_in`, the
unique 1-FDT indicator `x = 1` on `path3Net` (`0 → 1 → 2`) fails `PaperPW_OmitNInReach1`. -/
theorem errata_omitNInReach1_infeasible (M_in : ℤ) (hMin : 0 < M_in)
    (d : Fin 3 → ℕ) (y phi : Assignment path3Net.digraph.AdjHom ℤ) :
    ¬ PaperPW_OmitNInReach1 path3Net.digraph 0 2 M_in (fun ⦃_ _⦄ _ ↦ 1) d y phi := by
  intro h
  rw [paperPW_omitNInReach1_iff] at h
  rcases h with ⟨_, _, hd0, hdle, hreach1, hy_bin, hy_x, hphi_in, hy_in, _, hsigned⟩
  let e01 : path3Net.digraph.AdjHom 0 1 := ⟨rfl⟩
  have he01 : (⟨rfl⟩ : path3Net.digraph.AdjHom 0 1) = e01 := Subsingleton.elim _ _
  have hr1 := hreach1 1 (by decide)
  have hphi1 := hphi_in 1 (by decide)
  have hy1 := hy_in 1 (by decide)
  change (∑ u : Fin 3, ∑ e : path3Net.digraph.AdjHom u 1, (1 : ℤ)) ≥ (d 1 : ℤ) at hr1
  change (∑ u : Fin 3, ∑ e : path3Net.digraph.AdjHom u 1, (1 : ℤ)) ≤
    M_in * ∑ u : Fin 3, ∑ e : path3Net.digraph.AdjHom u 1, phi e at hphi1
  change (∑ u : Fin 3, ∑ e : path3Net.digraph.AdjHom u 1, (1 : ℤ)) ≤
    M_in * ∑ u : Fin 3, ∑ e : path3Net.digraph.AdjHom u 1, y e at hy1
  rw [path3_in_one_eq (fun ⦃_ _⦄ _ ↦ (1 : ℤ))] at hr1 hphi1 hy1
  rw [path3_in_one_eq phi, he01] at hphi1
  rw [path3_in_one_eq y, he01] at hy1
  have hy01_eq : y e01 = 1 := by
    rcases int_isBinary_iff.mp (hy_bin e01) with h0 | h1
    · rw [h0, mul_zero] at hy1; omega
    · exact h1
  have hs01 := (satisfiesSignedProdLin_iff _ _ _ _).mp (hsigned e01)
  rw [hy01_eq] at hs01
  have hphi_le : phi e01 ≤ 0 := by omega
  have hle0 : M_in * phi e01 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hMin.le hphi_le
  omega

/-- **Discrepancy 6 (`PaperLiteralModPW`, `main.tex:861`)**: `HasFDT path3Net 1` holds, yet
`PaperLiteralModPW path3Net 1` is infeasible. -/
theorem errata_literalModPW_path3_infeasible
    (x : Fin 1 → Assignment path3Net.digraph.AdjHom ℕ) (w : Fin 1 → ℤ) (d : Fin 1 → Fin 3 → ℕ)
    (y pi phi : Fin 1 → Assignment path3Net.digraph.AdjHom ℤ) :
    ¬ PaperLiteralModPW path3Net 1 x w d y pi phi := by
  intro h
  rw [paperLiteralModPW_iff] at h
  rcases h with ⟨_, _, hflow, hpi_nn, hprod, hreach1, _, hphi_in, hy_in, _, hd0, hsigned,
    hw_pos, hx_le1, _⟩
  let e01 : path3Net.digraph.AdjHom 0 1 := ⟨rfl⟩
  have he01 : (⟨rfl⟩ : path3Net.digraph.AdjHom 0 1) = e01 := Subsingleton.elim _ _
  have hfl := hflow e01
  rw [Fin.sum_univ_one] at hfl
  have hf01 : (path3Net.flow e01 : ℤ) = 1 := rfl
  rw [hf01] at hfl
  have hp := (satisfiesProdLin_iff _ _ _ _).mp (hprod 0 e01)
  have hx_eq : x 0 e01 = 1 := by
    have hx_le := hx_le1 0 e01
    have hnn := hpi_nn 0 e01
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx_le with h0 | h1
    · rw [h0, Nat.cast_zero, mul_zero] at hp; omega
    · exact h1
  have hr1 := hreach1 0 1 (by decide)
  have hphi1 := hphi_in 0 1 (by decide)
  have hy1 := hy_in 0 1 (by decide)
  rw [show path3Net.source = 0 from rfl] at hd0
  have hd0_val : d 0 0 = 1 := hd0 0
  rw [path3_in_one_eq (fun ⦃_ _⦄ e ↦ (x 0 e : ℤ)), he01, hx_eq, Nat.cast_one] at hr1 hphi1 hy1
  rw [path3_in_one_eq (phi 0), he01] at hphi1
  rw [path3_in_one_eq (y 0), he01] at hy1
  have hs01 := (satisfiesSignedProdLin_iff _ _ _ _).mp (hsigned 0 e01)
  have hy_bin := hs01.1
  rcases int_isBinary_iff.mp hy_bin with hy0 | hy1v
  · rw [hy0] at hy1 hs01; simp at hy1
  · rw [hy1v] at hy1 hs01; simp at hs01; omega

end Discrepancy6OmitNInReach1

section Discrepancy7And8Loop4

/-- Adjacency matrix of the 4-vertex multi-loop network (`0=s, 1=a, 2=b, 3=t`):
edges `(0,1), (1,2), (2,1), (1,3)`. -/
@[expose] def loop4Adj (u v : Fin 4) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 1) || (u == 1 && v == 3)

/-- Flow values on `loop4Adj`: `(0,1):1, (1,3):1, (1,2):5, (2,1):5` (`|E| = 4`, incoming sum at
vertex `1` is `6`). -/
@[expose] def loop4Flow (u v : Fin 4) : ℕ :=
  if (u == 0 && v == 1) || (u == 1 && v == 3) then 1 else
  if (u == 1 && v == 2) || (u == 2 && v == 1) then 5 else 0

/-- Spanning-tree parent map for `loop4Net`. -/
@[expose] def loop4Parent : Fin 4 → Fin 4
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1

/-- 4-vertex flow network (`|E| = 4 < 6 = in(1)`) admitting a `1`-FDW while falsifying
`\eqref{eq:walks-lin-3}` (`M_in` omitted) and `\eqref{eq:walks-lin-2a}` (`|E|` instead of
`totalEdgeFlow`). -/
@[expose] def loop4Net : FlowNetwork (Fin 4) :=
  mkFinFlowNetwork loop4Adj 0 3 loop4Parent loop4Flow rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `loop4Net` admits a `1`-FDW: single walk looping `5` times around `(1,2,1)` before exiting to
`3`. -/
theorem loop4Net_hasFDW_1 : HasFDW loop4Net 1 := by
  let w0 := mkFinWalk loop4Adj (u := 0) (v := 3)
    [0, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 3] (by decide)
  let walks : Fin 1 → Σ a b : Fin 4, ArrowWalk (finDigraph loop4Adj).AdjHom a b := ![⟨0, 3, w0⟩]
  let weights : Fin 1 → ℕ := ![1]
  have hsum : (∑ i : Fin 1, walkAssignment (walks i).2.2 (weights i : ℤ)) = loop4Net.intFlow := by
    ext u v e
    rw [assignment_fin_sum_apply, Fin.sum_univ_one]
    simp only [walks, weights, Matrix.cons_val_zero]
    rw [walkAssignment_mkFinWalk]
    have he : loop4Adj u v = true := e.down
    rw [show loop4Net.intFlow e = (loop4Flow u v : ℤ) from rfl]
    revert u v he; decide
  refine ⟨1, le_rfl, ⟨walks, weights, fun i ↦ by fin_cases i; decide, hsum⟩, fun i ↦ ?_⟩
  rw [show loop4Net.source = 0 from rfl, show loop4Net.sink = 3 from rfl]
  fin_cases i; exact ⟨rfl, rfl⟩

private lemma loop4_in_one_eq {α : Type*} [AddCommMonoid α]
    (f : Assignment loop4Net.digraph.AdjHom α) :
    (∑ u : Fin 4, ∑ e : loop4Net.digraph.AdjHom u 1, f e) =
      f (⟨rfl⟩ : loop4Net.digraph.AdjHom 0 1) + f (⟨rfl⟩ : loop4Net.digraph.AdjHom 2 1) := by
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  rw [← Finset.add_sum_erase Finset.univ
    (fun u ↦ ∑ e : loop4Net.digraph.AdjHom u 1, f e) (Finset.mem_univ (0 : Fin 4))]
  rw [← Finset.add_sum_erase (Finset.univ.erase (0 : Fin 4))
    (fun u ↦ ∑ e : loop4Net.digraph.AdjHom u 1, f e)
    (Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ (2 : Fin 4)⟩)]
  have h0 : ∑ u ∈ (Finset.univ.erase (0 : Fin 4)).erase (2 : Fin 4),
      ∑ e : loop4Net.digraph.AdjHom u 1, f e = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun e _ ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hu
    exact absurd e.down
      ((by decide : ∀ a : Fin 4, a ≠ 2 → a ≠ 0 → loop4Adj a 1 ≠ true) u hu.1 hu.2.1)
  have s0 : (∑ e : loop4Net.digraph.AdjHom 0 1, f e) =
      f (⟨rfl⟩ : loop4Net.digraph.AdjHom 0 1) := by
    rw [Finset.sum_eq_single (⟨rfl⟩ : loop4Net.digraph.AdjHom 0 1)]
    · intro b _ hb; exact absurd (Subsingleton.elim b ⟨rfl⟩) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  have s2 : (∑ e : loop4Net.digraph.AdjHom 2 1, f e) =
      f (⟨rfl⟩ : loop4Net.digraph.AdjHom 2 1) := by
    rw [Finset.sum_eq_single (⟨rfl⟩ : loop4Net.digraph.AdjHom 2 1)]
    · intro b _ hb; exact absurd (Subsingleton.elim b ⟨rfl⟩) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h0, add_zero, s0, s2]

private lemma loop4_card_edges :
    Fintype.card (Σ u v : Fin 4, loop4Net.digraph.AdjHom u v) = 4 := by
  rw [Fintype.card_sigma]
  have hsub : ∀ u v : Fin 4,
      Fintype.card (loop4Net.digraph.AdjHom u v) = if loop4Adj u v then 1 else 0 := fun u v ↦ by
    by_cases h : loop4Adj u v = true
    · simp only [h, ↓reduceIte]
      exact Fintype.card_eq_one_iff.mpr ⟨⟨h⟩, fun ⟨_⟩ ↦ rfl⟩
    · have hemp : IsEmpty (loop4Net.digraph.AdjHom u v) := ⟨fun ⟨e⟩ ↦ h e⟩
      simp [h, Fintype.card_eq_zero]
  simp only [Fintype.card_sigma, hsub]
  decide

/-- **Discrepancy 7 (`PaperPW_OmitMInEq3`, `main.tex:607, 863, 896`)**: on `loop4Net` with the
`1`-FDW assignment `loop4Net.flow` (`in_x(1) = 6`), `PaperPW_OmitMInEq3` is infeasible for every
`M_in d y phi` (even though `HasFDW loop4Net 1` holds). -/
theorem errata_omitMInEq3_infeasible (M_in : ℤ)
    (d : Fin 4 → ℕ) (y phi : Assignment loop4Net.digraph.AdjHom ℤ) :
    ¬ PaperPW_OmitMInEq3 loop4Net.digraph 0 3 M_in loop4Net.flow d y phi := by
  intro h
  rw [paperPW_omitMInEq3_iff] at h
  rcases h with ⟨_, _, _, hdle, _, hy_bin, _, hphi_in, _, hy_sum, hsigned⟩
  let e01 : loop4Net.digraph.AdjHom 0 1 := ⟨rfl⟩
  let e21 : loop4Net.digraph.AdjHom 2 1 := ⟨rfl⟩
  have he01 : (⟨rfl⟩ : loop4Net.digraph.AdjHom 0 1) = e01 := Subsingleton.elim _ _
  have he21 : (⟨rfl⟩ : loop4Net.digraph.AdjHom 2 1) = e21 := Subsingleton.elim _ _
  have hp1 := hphi_in 1 (by decide)
  have hys1 := hy_sum 1 (by decide)
  rw [loop4_in_one_eq (fun ⦃_ _⦄ e ↦ (loop4Net.flow e : ℤ)),
    show (loop4Net.flow (⟨rfl⟩ : loop4Net.digraph.AdjHom 0 1) : ℤ) = 1 from rfl,
    show (loop4Net.flow (⟨rfl⟩ : loop4Net.digraph.AdjHom 2 1) : ℤ) = 5 from rfl] at hp1
  rw [loop4_in_one_eq phi, he01, he21] at hp1
  rw [loop4_in_one_eq y, he01, he21] at hys1
  have d0 := hdle 0; have d1 := hdle 1; have d2 := hdle 2
  have hcard4 : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have hs01 := ((satisfiesSignedProdLin_iff_eq_mul (by omega)
    (by omega)).mp (hsigned e01)).2
  have hs21 := ((satisfiesSignedProdLin_iff_eq_mul (by omega)
    (by omega)).mp (hsigned e21)).2
  rw [hcard4] at d0 d1 d2
  rcases int_isBinary_iff.mp (hy_bin e01) with h01 | h01 <;>
    rcases int_isBinary_iff.mp (hy_bin e21) with h21 | h21 <;>
    rw [h01] at hs01 hys1 <;> rw [h21] at hs21 hys1 <;> omega

/-- **Discrepancy 8 (`PaperPW_CardEdgesInEq2a`, `main.tex:613, 897`)**: on `loop4Net` with
`loop4Net.flow` (`|E| = 4 < 6 = in_x(1)`), `PaperPW_CardEdgesInEq2a` is infeasible for every
`M_in d y phi`. -/
theorem errata_cardEdgesInEq2a_infeasible (M_in : ℤ)
    (d : Fin 4 → ℕ) (y phi : Assignment loop4Net.digraph.AdjHom ℤ) :
    ¬ PaperPW_CardEdgesInEq2a loop4Net.digraph 0 3 M_in loop4Net.flow d y phi := by
  intro h
  rw [paperPW_cardEdgesInEq2a_iff] at h
  rcases h with ⟨_, _, _, _, _, hy_bin, _, _, h2a, hy_sum, _⟩
  let e01 : loop4Net.digraph.AdjHom 0 1 := ⟨rfl⟩
  let e21 : loop4Net.digraph.AdjHom 2 1 := ⟨rfl⟩
  have he01 : (⟨rfl⟩ : loop4Net.digraph.AdjHom 0 1) = e01 := Subsingleton.elim _ _
  have he21 : (⟨rfl⟩ : loop4Net.digraph.AdjHom 2 1) = e21 := Subsingleton.elim _ _
  have h2a1 := h2a 1 (by decide)
  have hys1 := hy_sum 1 (by decide)
  rw [loop4_card_edges] at h2a1
  rw [loop4_in_one_eq (fun ⦃_ _⦄ e ↦ (loop4Net.flow e : ℤ)),
    show (loop4Net.flow (⟨rfl⟩ : loop4Net.digraph.AdjHom 0 1) : ℤ) = 1 from rfl,
    show (loop4Net.flow (⟨rfl⟩ : loop4Net.digraph.AdjHom 2 1) : ℤ) = 5 from rfl] at h2a1
  rw [loop4_in_one_eq y, he01, he21] at h2a1 hys1
  rcases int_isBinary_iff.mp (hy_bin e01) with h01 | h01 <;>
    rcases int_isBinary_iff.mp (hy_bin e21) with h21 | h21 <;>
    rw [h01] at h2a1 hys1 <;> rw [h21] at h2a1 hys1 <;> omega

/-- **Discrepancies 7 & 8 (`PaperLiteralModPWII`, `main.tex:896, 897`)**: `HasFDW loop4Net 1`
holds, yet the full literal Model 4 `PaperLiteralModPWII loop4Net 1` is infeasible. -/
theorem errata_literalModPWII_loop4_infeasible
    (x : Fin 1 → Assignment loop4Net.digraph.AdjHom ℕ) (w : Fin 1 → ℤ) (d : Fin 1 → Fin 4 → ℕ)
    (y : Fin 1 → Assignment loop4Net.digraph.AdjHom ℤ)
    (zeta : Fin 1 → Fin (Nat.log 2 loop4Net.maxEdgeFlow + 1) → ℤ)
    (varphi : Fin 1 → Fin (Nat.log 2 loop4Net.maxEdgeFlow + 1) →
      Assignment loop4Net.digraph.AdjHom ℤ)
    (phi : Fin 1 → Assignment loop4Net.digraph.AdjHom ℤ) :
    ¬ PaperLiteralModPWII loop4Net 1 x w d y zeta varphi phi := by
  intro h
  rw [paperLiteralModPWII_iff] at h
  rcases h with ⟨_, _, hw_eq, hflow, hvp_nn, hprod, _, _, _, h2a, hysum, _, hsigned, hw_pos, hzb⟩
  let e01 : loop4Net.digraph.AdjHom 0 1 := ⟨rfl⟩
  let e21 : loop4Net.digraph.AdjHom 2 1 := ⟨rfl⟩
  have he01 : (⟨rfl⟩ : loop4Net.digraph.AdjHom 0 1) = e01 := Subsingleton.elim _ _
  have he21 : (⟨rfl⟩ : loop4Net.digraph.AdjHom 2 1) = e21 := Subsingleton.elim _ _
  have hvp_mul : ∀ ⦃u v : Fin 4⦄ (e : loop4Net.digraph.AdjHom u v) j,
      varphi 0 j e = zeta 0 j * (x 0 e : ℤ) := by
    intro u v e j
    have hp := (satisfiesProdLin_iff _ _ _ _).mp (hprod 0 j e)
    have hnn := hvp_nn 0 j e
    rcases int_isBinary_iff.mp (hzb 0 j) with h0 | h1
    · rw [h0] at hp ⊢; omega
    · rw [h1] at hp ⊢; simp only [sub_self, zero_mul, sub_zero] at hp; omega
  have hflow_mul : ∀ ⦃u v : Fin 4⦄ (e : loop4Net.digraph.AdjHom u v),
      (loop4Net.flow e : ℤ) = w 0 * (x 0 e : ℤ) := by
    intro u v e
    have hfl := hflow e
    rw [Fin.sum_univ_one] at hfl
    simp_rw [hvp_mul e] at hfl
    rw [hfl, hw_eq 0, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hf01 := hflow_mul e01
  have hf21 := hflow_mul e21
  rw [show (loop4Net.flow e01 : ℤ) = 1 from rfl] at hf01
  rw [show (loop4Net.flow e21 : ℤ) = 5 from rfl] at hf21
  have hw0_pos := hw_pos 0
  have hx01_eq : (x 0 e01 : ℤ) = 1 := by
    have hpos : 0 ≤ (x 0 e01 : ℤ) := Int.natCast_nonneg _
    rcases Nat.lt_trichotomy (x 0 e01) 1 with hlt | heq | hgt
    · have : x 0 e01 = 0 := by omega
      rw [this, Nat.cast_zero, mul_zero] at hf01; omega
    · exact_mod_cast heq
    · have hge2 : (2 : ℤ) ≤ w 0 * (x 0 e01 : ℤ) := by nlinarith
      omega
  have hw0_eq : w 0 = 1 := by rw [hx01_eq, mul_one] at hf01; exact hf01.symm
  have hx21_eq : (x 0 e21 : ℤ) = 5 := by rw [hw0_eq, one_mul] at hf21; exact hf21.symm
  have h2a1 := h2a 0 1 (by decide)
  have hys1 := hysum 0 1 (by decide)
  rw [loop4_card_edges] at h2a1
  rw [loop4_in_one_eq (fun ⦃_ _⦄ e ↦ (x 0 e : ℤ)), he01, he21, hx01_eq, hx21_eq] at h2a1
  rw [loop4_in_one_eq (y 0), he01, he21] at h2a1 hys1
  have hy01_bin := ((satisfiesSignedProdLin_iff _ _ _ _).mp (hsigned 0 e01)).1
  have hy21_bin := ((satisfiesSignedProdLin_iff _ _ _ _).mp (hsigned 0 e21)).1
  rcases int_isBinary_iff.mp hy01_bin with hy01 | hy01 <;>
    rcases int_isBinary_iff.mp hy21_bin with hy21 | hy21 <;>
    rw [hy01] at h2a1 hys1 <;> rw [hy21] at h2a1 hys1 <;> omega

end Discrepancy7And8Loop4

section Discrepancy9PosD

private lemma fig5_in_one_zero :
    (∑ u : Fin 10, ∑ e : fig5Net.digraph.AdjHom u 1, (fig5X3_nat e : ℤ)) = 0 := by
  refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
  rw [fig5X3_nat_apply]
  have hfalse : fig5W3Mask u 1 = false :=
    (by decide : ∀ a : Fin 10, fig5Adj a 1 = true → fig5W3Mask a 1 = false) u e.down
  simp [hfalse]

/-- **Discrepancy 9 (`PaperPW_PosD` on `fig5Net`, `main.tex:874`)**: on Figure 5/6 with
`fig5X3_nat`, imposing `1 ≤ d v` (`d_{vi} ∈ ℤ^+`) makes the reachability constraints infeasible at
unvisited vertex `a = 1`. -/
theorem errata_posD_fig5_infeasible (M_in : ℤ)
    (d : Fin 10 → ℕ) (y phi : Assignment fig5Net.digraph.AdjHom ℤ) :
    ¬ PaperPW_PosD fig5Net.digraph 0 9 M_in fig5X3_nat d y phi := by
  intro h
  rw [paperPW_posD_iff, satisfiesRepairedWalkReachLin_iff] at h
  have hr1 := h.1.2.2.2.2.1 1 (by decide)
  rw [fig5_in_one_zero, mul_zero] at hr1
  have hd1 := h.2 1
  omega

private lemma fourVertex_in_one_eq {α : Type*} [AddCommMonoid α]
    (f : Assignment fourVertexNet.digraph.AdjHom α) :
    (∑ u : Fin 4, ∑ e : fourVertexNet.digraph.AdjHom u 1, f e) =
      f (⟨rfl⟩ : fourVertexNet.digraph.AdjHom 0 1) := by
  rw [Finset.sum_eq_single (0 : Fin 4)]
  · rw [Finset.sum_eq_single (⟨rfl⟩ : fourVertexNet.digraph.AdjHom 0 1)]
    · intro b _ hb; exact absurd (Subsingleton.elim b ⟨rfl⟩) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu
    exact Finset.sum_eq_zero fun e _ ↦
      absurd e.down ((by decide : ∀ a : Fin 4, a ≠ 0 → fourVertexAdj a 1 ≠ true) u hu)
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma fourVertex_posD_core
    (x : Fin 2 → Assignment fourVertexNet.digraph.AdjHom ℕ) (w : Fin 2 → ℤ) (d : Fin 2 → Fin 4 → ℕ)
    (pi : Fin 2 → Assignment fourVertexNet.digraph.AdjHom ℤ)
    (hout : ∀ i : Fin 2, (∑ v : Fin 4, ∑ e : fourVertexNet.digraph.AdjHom 0 v, (x i e : ℤ)) ≤ 1)
    (hx_le1 : ∀ i : Fin 2, ⦃u v : Fin 4⦄ → (e : fourVertexNet.digraph.AdjHom u v) → x i e ≤ 1)
    (hpi_nn : ∀ i : Fin 2, ∀ ⦃u v : Fin 4⦄ (e : fourVertexNet.digraph.AdjHom u v), 0 ≤ pi i e)
    (hprod : ∀ i : Fin 2, ⦃u v : Fin 4⦄ → (e : fourVertexNet.digraph.AdjHom u v) →
      ∃ M : ℤ, SatisfiesProdLin M (x i e : ℤ) (w i) (pi i e))
    (hflow : ∀ ⦃u v : Fin 4⦄ (e : fourVertexNet.digraph.AdjHom u v),
      (fourVertexNet.flow e : ℤ) = ∑ i : Fin 2, pi i e)
    (hreach1 : ∀ i : Fin 2, (d i 1 : ℤ) ≤
      4 * ∑ u : Fin 4, ∑ e : fourVertexNet.digraph.AdjHom u 1, (x i e : ℤ))
    (hd_pos : ∀ i : Fin 2, 1 ≤ d i 1) : False := by
  let e01 : fourVertexNet.digraph.AdjHom 0 1 := ⟨rfl⟩
  let e02 : fourVertexNet.digraph.AdjHom 0 2 := ⟨rfl⟩
  have he01 : (⟨rfl⟩ : fourVertexNet.digraph.AdjHom 0 1) = e01 := Subsingleton.elim _ _
  have he02 : (⟨rfl⟩ : fourVertexNet.digraph.AdjHom 0 2) = e02 := Subsingleton.elim _ _
  have h10 : x 0 e01 = 1 := by
    have := hreach1 0
    rw [fourVertex_in_one_eq (fun ⦃_ _⦄ e ↦ (x 0 e : ℤ)), he01] at this
    have := hd_pos 0; have := hx_le1 0 e01; omega
  have h11 : x 1 e01 = 1 := by
    have := hreach1 1
    rw [fourVertex_in_one_eq (fun ⦃_ _⦄ e ↦ (x 1 e : ℤ)), he01] at this
    have := hd_pos 1; have := hx_le1 1 e01; omega
  have ho0 := hout 0; have ho1 := hout 1
  rw [fourVertex_sum_out_source (fun ⦃_ _⦄ e ↦ (x 0 e : ℤ)), he01, he02, h10] at ho0
  rw [fourVertex_sum_out_source (fun ⦃_ _⦄ e ↦ (x 1 e : ℤ)), he01, he02, h11] at ho1
  have h20 : x 0 e02 = 0 := by omega
  have h21 : x 1 e02 = 0 := by omega
  obtain ⟨_, hp02⟩ := hprod 0 e02
  obtain ⟨_, hp12⟩ := hprod 1 e02
  rw [satisfiesProdLin_iff] at hp02 hp12
  rw [h20, Nat.cast_zero, mul_zero] at hp02
  rw [h21, Nat.cast_zero, mul_zero] at hp12
  have hf := hflow e02
  rw [Fin.sum_univ_two, show (fourVertexNet.flow e02 : ℤ) = 2 from rfl] at hf
  have := hpi_nn 0 e02; have := hpi_nn 1 e02
  omega

/-- **Discrepancy 9 (repaired Model 3 + `1 ≤ d_{vi}`, `main.tex:874`)**: `HasFDT fourVertexNet 2`
holds, yet adding `1 ≤ d i v` makes `SatisfiesRepairedModPW fourVertexNet 2` infeasible. -/
theorem errata_posD_modPW_fourVertex_infeasible
    (x : Fin 2 → Assignment fourVertexNet.digraph.AdjHom ℕ) (w : Fin 2 → ℤ) (d : Fin 2 → Fin 4 → ℕ)
    (y pi phi : Fin 2 → Assignment fourVertexNet.digraph.AdjHom ℤ) :
    ¬ (SatisfiesRepairedModPW fourVertexNet 2 x w d y pi phi ∧ ∀ i v, 1 ≤ d i v) := by
  rintro ⟨hmod, hd_pos⟩
  rw [satisfiesRepairedModPW_iff] at hmod
  rcases hmod with ⟨hx_le1, hreach, _, hpi_nn, hprod, hsum⟩
  exact fourVertex_posD_core x w d pi
    (fun i ↦ by
      have hi := (satisfiesRepairedWalkReachLin_iff _ _ _ _ _ _ _ _).mp (hreach i)
      rw [show fourVertexNet.source = 0 from rfl] at hi
      exact hi.1)
    (fun i u v e ↦ hx_le1 i e)
    hpi_nn
    (fun i u v e ↦ ⟨(fourVertexNet.maxEdgeFlow : ℤ), hprod i e⟩)
    (fun u v e ↦ (hsum e).symm)
    (fun i ↦ by
      have hi := (satisfiesRepairedWalkReachLin_iff _ _ _ _ _ _ _ _).mp (hreach i)
      have hcard : (Fintype.card (Fin 4) : ℤ) = 4 := by simp
      have h1 := hi.2.2.2.2.1 1 (by decide)
      rw [hcard] at h1
      exact h1)
    (fun i ↦ hd_pos i 1)

/-- **Discrepancy 9 (`PaperLiteralModPW`, `main.tex:874`)**: `HasFDT fourVertexNet 2` holds, yet
`PaperLiteralModPW fourVertexNet 2` is infeasible. -/
theorem errata_literalModPW_fourVertex_infeasible
    (x : Fin 2 → Assignment fourVertexNet.digraph.AdjHom ℕ) (w : Fin 2 → ℤ) (d : Fin 2 → Fin 4 → ℕ)
    (y pi phi : Fin 2 → Assignment fourVertexNet.digraph.AdjHom ℤ) :
    ¬ PaperLiteralModPW fourVertexNet 2 x w d y pi phi := by
  intro h
  rw [paperLiteralModPW_iff] at h
  rcases h with ⟨hout, _, hflow, hpi_nn, hprod, hreach1, _, _, _, _, _, _, _, hx_le1, hd_pos⟩
  exact fourVertex_posD_core x w d pi
    (fun i ↦ by have hi := hout i; rw [show fourVertexNet.source = 0 from rfl] at hi; exact hi)
    (fun i u v e ↦ hx_le1 i e)
    hpi_nn
    (fun i u v e ↦ ⟨(fourVertexNet.flow e : ℤ), hprod i e⟩)
    hflow
    (fun i ↦ by
      have h1 := hreach1 i 1 (by decide)
      have hnn : 0 ≤ ∑ u : Fin 4, ∑ e : fourVertexNet.digraph.AdjHom u 1, (x i e : ℤ) :=
        Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun e _ ↦ Int.natCast_nonneg _
      omega)
    (fun i ↦ hd_pos i 1)

end Discrepancy9PosD

end Papers.arxiv_2209_00042
