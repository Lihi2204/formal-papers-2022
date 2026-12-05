module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran R. Bhutani, Ravi Kalpathy, Hosam
   Mahmoud, "Random multi-hooking networks", arXiv:2205.01148 (v1),
   https://arxiv.org/abs/2205.01148v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01148.RandomHookingModel

/-!
# Trajectory Eccentricity, Diameter, and Multi-Hooking Network Benchmarks

This module completes the asymptotic order-ratio analysis (Section 3.2), trajectory-level vertex
eccentricity and graph diameter transitions (Sections 6 and 7), and the explicit four-stage
illustrative multi-hooking network realization and metric benchmarks (Figure 1 and Sections 3,
4.3, 5, 6, and 7) of Bhutani, Kalpathy, and Mahmoud, *Random multi-hooking networks*
(`arXiv:2205.01148v1`):

* divergence of $\tau_{n+1} / k_n$ and $\tau_n / k_{n-1}$ to $+\infty$ whenever a building
  sequence has asymptotic tail-to-sum ratio $a = 0$, together with a concrete witness on
  $\tau_0 = 2$, $k_n = 1$ ruling out any finite real limit $\gamma$;
* unified step eccentricity `natEccent_hookStep_fuseVertex` across all seed vertices
  $v \in V(G_0)$ (including both $v = h$ and $v \ne h$), plus trajectory-level `HookingState`
  formulations of Theorem 6.1, Remark 6.1, and Theorem 7.1 with no external nonemptiness or
  diameter-comparison assumptions;
* complete construction of the Figure 1 multigraph trajectory
  $G_0, G_1, G_2, G_3$ under $k_n = n + 1$ (and its `HookingState` witness `fig1State3`),
  verifying all 16 stated invariants ($X_0..X_3 = 1, 2, 3, 3$; $T_0..T_3 = 3, 6, 18, 45$;
  $C_0(h)..C_3(h) = 2, 2, 4, 6$; $D_0..D_3 = 2, 4, 6, 10$) and the alternative step-3 latch
  selection of Section 7 Footnote 2 preserving diameter $6$.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `IsBuildingSequence.tendsto_hookingOrder_succ_div_seq_atTop_of_eq_zero`,
  `IsBuildingSequence.tendsto_hookingOrder_div_pred_seq_atTop_of_eq_zero`,
  `not_exists_tendsto_hookingOrder_div_pred_seq_const_one`: $\tau_n / k_{n-1} \to +\infty$ for
  $a = 0$ and non-existence of a finite real limit $\gamma$.
* `natEccent_hookStep_fuseVertex`, `natEccent_stateGraph_step_inl`,
  `natEccent_stateGraph_step_inr`, `natEccent_stateGraph_step_fuseVertex`,
  `natEccent_stateGraph_step_latch`, `natEccent_stateGraph_step_latch_of_eq_one`,
  `graphDiam_seed_le_stateGraph`, `graphDiam_stateGraph_step`: unified copy-vertex eccentricity
  and trajectory-level `HookingState` eccentricity and diameter transitions.
* `fig1Seed_connected`, `fig1Seed_nodeDepth_zero`, `fig1Seed_totalPathLength_zero`,
  `fig1Seed_natEccent_zero`..`two`, `fig1Seed_graphDiam`, `fig1LatchSeq`, `fig1Graph`,
  `fig1State3`, `fig1Graph_degCount_zero`..`three`, `fig1Graph_totalPathLength_zero`..`three`,
  `fig1Graph_natEccent_zero`..`three`, `fig1Graph_graphDiam_zero`..`three`, `fig1AltLatches2`,
  `fig1Graph_altStep3_graphDiam_eq`: Figure 1 trajectory, all 16 benchmarks, and Footnote 2.

## Source correspondence

* Section 3.2 (`\label{Subsec:useful}`, lines 392--399): `tendsto_hookingOrder_*_of_eq_zero`,
  `not_exists_tendsto_hookingOrder_div_pred_seq_const_one`.
* Section 6 (`\label{Theo:eccentricity}`, Remark 6.1, lines 908--993):
  `natEccent_hookStep_fuseVertex`, `natEccent_stateGraph_step_*`, `fig1Graph_natEccent_*`.
* Section 7 (`\label{Theo:diameter}`, Footnote 2, lines 1001--1050):
  `graphDiam_seed_le_stateGraph`, `graphDiam_stateGraph_step`, `fig1Graph_graphDiam_*`,
  `fig1AltLatches2`, `fig1Graph_altStep3_graphDiam`, `fig1Graph_altStep3_graphDiam_eq`.
* Section 3 Figure 1 (`\label{Fig:network}`, lines 185--355), Section 4.3 (lines 521--523), and
  Section 5 (lines 703--705): `fig1LatchSeq`, `fig1Graph`, `fig1State3`,
  `fig1Graph_degCount_*`, `fig1Graph_totalPathLength_*`.

## Formalization Notes

* Section 3.2 (lines 392--399): when $a = 0$ (e.g., $k_n = 1$ or $k_n = n + 1$), the ratio
  $\tau_n / k_{n-1}$ diverges to $+\infty$ rather than converging to a finite real limit $\gamma$
  (`IsBuildingSequence.tendsto_hookingOrder_div_pred_seq_atTop_of_eq_zero`,
  `not_exists_tendsto_hookingOrder_div_pred_seq_const_one`).
-/

public section

open Filter Finset Set
open scoped Topology Graph

namespace Papers.arxiv_2205_01148

universe u v

/-! ### Divergence of `τ_n / k_{n - 1}` when `a = 0` -/

private lemma tendsto_inv_atTop_of_pos_tendsto_zero {f : ℕ → ℝ}
    (hpos : ∀ n, 0 < f n) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n ↦ (f n)⁻¹) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let M : ℝ := max B 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hMinv : 0 < M⁻¹ := inv_pos.mpr hM
  filter_upwards [(Metric.tendsto_nhds.mp hf) M⁻¹ hMinv] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (hpos n)] at hn
  have hMf : M * f n < 1 := by
    have hmul := mul_lt_mul_of_pos_left hn hM
    rwa [mul_inv_cancel₀ hM.ne'] at hmul
  have hle : M ≤ (f n)⁻¹ := by
    rw [← one_div, le_div_iff₀ (hpos n)]
    exact hMf.le
  exact (le_max_left B 1).trans hle

private lemma tendsto_pred_of_tendsto_succ_atTop {f : ℕ → ℕ → ℝ}
    (hf : Tendsto (fun n ↦ f n (n + 1)) atTop atTop) :
    Tendsto (fun n ↦ f (n - 1) n) atTop atTop := by
  have hsub : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m ↦ ⟨m + 1, fun n hn ↦ by omega⟩
  refine (hf.comp hsub).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  dsimp only [Function.comp_def]
  rw [Nat.sub_add_cancel hn]

/-- When a building sequence has asymptotic tail-to-sum ratio `a = 0`, the ratio
`τ_{n + 1} / k_n` diverges to `atTop`. -/
theorem IsBuildingSequence.tendsto_hookingOrder_succ_div_seq_atTop_of_eq_zero
    {τ₀ : ℕ} {k : ℕ → ℕ} {b : ℝ} (h : IsBuildingSequence τ₀ k 0 b) :
    Tendsto (fun n ↦ (hookingOrder τ₀ k (n + 1) : ℝ) / (k n : ℝ)) atTop atTop := by
  have hinv : Tendsto (fun n ↦ (∑ i ∈ Finset.range (n + 1), (k i : ℝ)) / (k n : ℝ))
      atTop atTop := by
    have hpos : ∀ n, 0 < (k n : ℝ) / ∑ i ∈ Finset.range (n + 1), (k i : ℝ) :=
      fun n ↦ div_pos (h.seq_cast_pos n) (h.sum_seq_cast_pos n)
    simpa only [inv_div] using tendsto_inv_atTop_of_pos_tendsto_zero hpos h.tendsto_ratio
  refine tendsto_atTop_mono (fun n ↦ ?_) hinv
  have hk_pos : 0 < (k n : ℝ) := h.seq_cast_pos n
  have hsum_nn : 0 ≤ (∑ i ∈ Finset.range (n + 1), (k i : ℝ)) / (k n : ℝ) :=
    div_nonneg (h.sum_seq_cast_pos n).le hk_pos.le
  have hseed_nn : 0 ≤ (τ₀ : ℝ) / (k n : ℝ) := div_nonneg (Nat.cast_nonneg τ₀) hk_pos.le
  have hdecomp : (hookingOrder τ₀ k (n + 1) : ℝ) / (k n : ℝ) =
      ((τ₀ : ℝ) - 1) * ((∑ i ∈ Finset.range (n + 1), (k i : ℝ)) / (k n : ℝ)) +
        (τ₀ : ℝ) / (k n : ℝ) := by
    rw [hookingOrder_cast_eq_sum h.one_le_seed k (n + 1), add_div, mul_div_assoc]
  rw [hdecomp]
  nlinarith [h.one_le_seed_sub_one]

/-- Shifted-index divergence `τ_n / k_{n - 1} → atTop` when `a = 0`. -/
theorem IsBuildingSequence.tendsto_hookingOrder_div_pred_seq_atTop_of_eq_zero
    {τ₀ : ℕ} {k : ℕ → ℕ} {b : ℝ} (h : IsBuildingSequence τ₀ k 0 b) :
    Tendsto (fun n ↦ (hookingOrder τ₀ k n : ℝ) / (k (n - 1) : ℝ)) atTop atTop :=
  tendsto_pred_of_tendsto_succ_atTop (f := fun m r ↦ (hookingOrder τ₀ k r : ℝ) / (k m : ℝ))
    h.tendsto_hookingOrder_succ_div_seq_atTop_of_eq_zero

/-- Concrete witness on seed order `τ₀ = 2` and unit building sequence `k_n = 1` (`a = 0`)
showing that `τ_n / k_{n - 1}` admits no finite real limit `γ`. -/
theorem not_exists_tendsto_hookingOrder_div_pred_seq_const_one :
    ¬ ∃ γ : ℝ,
      Tendsto (fun n ↦ (hookingOrder 2 (fun _ ↦ 1) n : ℝ) / ((fun _ : ℕ ↦ 1) (n - 1) : ℝ))
        atTop (𝓝 γ) := by
  rintro ⟨γ, hγ⟩
  have hbs : IsBuildingSequence 2 (fun _ ↦ 1) 0 (2 : ℝ) := isBuildingSequence_one le_rfl
  exact not_tendsto_nhds_of_tendsto_atTop
    hbs.tendsto_hookingOrder_div_pred_seq_atTop_of_eq_zero γ (by simpa using hγ)

/-! ### Unified `fuseVertex` eccentricity and trajectory-level metric transitions -/

/-- Unified step eccentricity formula for `fuseVertex h ℓ v` in `hookStep G G₀ h L`, valid for
every seed vertex `v ∈ V(G₀)` (both `v ≠ h` and the fused hook `v = h`). -/
theorem natEccent_hookStep_fuseVertex {α β α₀ β₀ : Type*}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {L : Set α}
    (hV : V(G).Finite) (hV₀ : V(G₀).Finite)
    (hG : G.toSimpleGraph.Connected) (hG₀ : G₀.toSimpleGraph.Connected)
    (hh : h ∈ V(G₀)) (hL : L ⊆ V(G)) {ℓ : α} (hℓ : ℓ ∈ L) {v : α₀} (hv : v ∈ V(G₀)) :
    natEccent (hookStep G G₀ h L) (fuseVertex h ℓ v) =
      max (nodeDepth G₀ v h + natEccent G ℓ)
        (max (natEccent G₀ v)
          (if 1 < L.ncard then
            nodeDepth G₀ v h + maxDistToLatches G L ℓ + natEccent G₀ h
          else 0)) := by
  by_cases hvh : v = h
  · subst hvh
    rw [fuseVertex_hook, natEccent_hookStep_latch hV hV₀ hG hG₀ hh hL hℓ, nodeDepth_self,
      zero_add, zero_add]
    split_ifs with hgt
    · have hle : natEccent G₀ v ≤ maxDistToLatches G L ℓ + natEccent G₀ v :=
        Nat.le_add_left _ _
      rw [max_eq_right hle]
    · have hL_fin : L.Finite := hV.subset hL
      have hpos : 0 < L.ncard := (Set.ncard_pos hL_fin).mpr ⟨ℓ, hℓ⟩
      have hcard1 : L.ncard = 1 := by omega
      rw [maxDistToLatches_of_ncard_eq_one G hℓ hcard1, zero_add, Nat.max_zero]
  · rw [fuseVertex_of_ne hvh ℓ]
    exact natEccent_hookStep_inr hV hV₀ hG hG₀ hh hL hℓ hv hvh

section StateTrajectoryMetrics

variable {α₀ : Type u} {β₀ : Type v}
variable {G₀ : Graph α₀ β₀} {h : α₀} {k : ℕ → ℕ} {a b : ℝ}

private lemma latchSample_coe_ncard {n : ℕ} {s : HookingState G₀ h k n} (L : LatchSample s) :
    (L.1 : Set (HookingVert α₀ n)).ncard = k n := by
  rw [Set.ncard_coe_finset, L.2.2]

private lemma latchSample_coe_nonempty {n : ℕ}
    (hk : IsBuildingSequence V(G₀).ncard k a b)
    {s : HookingState G₀ h k n} (L : LatchSample s) :
    (L.1 : Set (HookingVert α₀ n)).Nonempty := by
  have hpos : 0 < L.1.card := by
    rw [L.2.2]
    exact hk.one_le_seq n
  exact Finset.coe_nonempty.mpr (Finset.card_pos.mp hpos)

/-- Trajectory-level eccentricity update for an existing vertex `Sum.inl v`
(`v ∈ V(stateGraph s)`) under `HookingState.step s L`. -/
theorem natEccent_stateGraph_step_inl {n : ℕ}
    (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀))
    (hk : IsBuildingSequence V(G₀).ncard k a b)
    (s : HookingState G₀ h k n) (L : LatchSample s)
    {v : HookingVert α₀ n} (hv : v ∈ V(stateGraph s)) :
    natEccent (stateGraph (HookingState.step s L)) (Sum.inl v) =
      max (natEccent (stateGraph s) v)
        (maxDistToLatches (stateGraph s) (L.1 : Set (HookingVert α₀ n)) v + natEccent G₀ h) := by
  rw [stateGraph_step]
  exact natEccent_hookStep_inl (finite_vertexSet_stateGraph hV₀ s) hV₀
    (connected_toSimpleGraph_stateGraph hG₀ hh s) hG₀ hh L.2.1
    (latchSample_coe_nonempty hk L) hv

/-- Trajectory-level eccentricity update for a newly attached non-hook copy vertex
`Sum.inr (ℓ, v)` (`ℓ ∈ L.1`, `v ∈ V(G₀)`, `v ≠ h`) under `HookingState.step s L`. -/
theorem natEccent_stateGraph_step_inr {n : ℕ}
    (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀))
    (s : HookingState G₀ h k n) (L : LatchSample s)
    {ℓ : HookingVert α₀ n} (hℓ : ℓ ∈ L.1) {v : α₀} (hv : v ∈ V(G₀)) (hvh : v ≠ h) :
    natEccent (stateGraph (HookingState.step s L)) (Sum.inr (ℓ, v)) =
      max (nodeDepth G₀ v h + natEccent (stateGraph s) ℓ)
        (max (natEccent G₀ v)
          (if 1 < k n then
            nodeDepth G₀ v h +
              maxDistToLatches (stateGraph s) (L.1 : Set (HookingVert α₀ n)) ℓ +
              natEccent G₀ h
          else 0)) := by
  rw [stateGraph_step,
    natEccent_hookStep_inr (finite_vertexSet_stateGraph hV₀ s) hV₀
      (connected_toSimpleGraph_stateGraph hG₀ hh s) hG₀ hh L.2.1
      (Finset.mem_coe.mpr hℓ) hv hvh,
    latchSample_coe_ncard L]

/-- Trajectory-level unified eccentricity update for any vertex `fuseVertex h ℓ v` (`ℓ ∈ L.1`,
`v ∈ V(G₀)`) in an attached seed copy under `HookingState.step s L`. -/
theorem natEccent_stateGraph_step_fuseVertex {n : ℕ}
    (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀))
    (s : HookingState G₀ h k n) (L : LatchSample s)
    {ℓ : HookingVert α₀ n} (hℓ : ℓ ∈ L.1) {v : α₀} (hv : v ∈ V(G₀)) :
    natEccent (stateGraph (HookingState.step s L)) (fuseVertex h ℓ v) =
      max (nodeDepth G₀ v h + natEccent (stateGraph s) ℓ)
        (max (natEccent G₀ v)
          (if 1 < k n then
            nodeDepth G₀ v h +
              maxDistToLatches (stateGraph s) (L.1 : Set (HookingVert α₀ n)) ℓ +
              natEccent G₀ h
          else 0)) := by
  rw [stateGraph_step,
    natEccent_hookStep_fuseVertex (finite_vertexSet_stateGraph hV₀ s) hV₀
      (connected_toSimpleGraph_stateGraph hG₀ hh s) hG₀ hh L.2.1
      (Finset.mem_coe.mpr hℓ) hv,
    latchSample_coe_ncard L]

/-- Trajectory-level eccentricity update for a selected latch `ℓ ∈ L.1` under
`HookingState.step s L`. -/
theorem natEccent_stateGraph_step_latch {n : ℕ}
    (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀))
    (s : HookingState G₀ h k n) (L : LatchSample s)
    {ℓ : HookingVert α₀ n} (hℓ : ℓ ∈ L.1) :
    natEccent (stateGraph (HookingState.step s L)) (Sum.inl ℓ) =
      max (natEccent (stateGraph s) ℓ)
        (maxDistToLatches (stateGraph s) (L.1 : Set (HookingVert α₀ n)) ℓ + natEccent G₀ h) := by
  rw [stateGraph_step]
  exact natEccent_hookStep_latch (finite_vertexSet_stateGraph hV₀ s) hV₀
    (connected_toSimpleGraph_stateGraph hG₀ hh s) hG₀ hh L.2.1 (Finset.mem_coe.mpr hℓ)

/-- Single-latch trajectory specialization (`k n = 1`): when `ℓ ∈ L.1` is the sole latch at step
`n`, `natEccent (stateGraph (HookingState.step s L)) (Sum.inl ℓ)` equals
`max (natEccent (stateGraph s) ℓ) (natEccent G₀ h)`. -/
theorem natEccent_stateGraph_step_latch_of_eq_one {n : ℕ}
    (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀))
    (s : HookingState G₀ h k n) (L : LatchSample s)
    {ℓ : HookingVert α₀ n} (hℓ : ℓ ∈ L.1) (hk1 : k n = 1) :
    natEccent (stateGraph (HookingState.step s L)) (Sum.inl ℓ) =
      max (natEccent (stateGraph s) ℓ) (natEccent G₀ h) := by
  rw [stateGraph_step]
  exact natEccent_hookStep_latch_of_ncard_eq_one (finite_vertexSet_stateGraph hV₀ s) hV₀
    (connected_toSimpleGraph_stateGraph hG₀ hh s) hG₀ hh L.2.1 (Finset.mem_coe.mpr hℓ)
    ((latchSample_coe_ncard L).trans hk1)

/-- At every step `n` of a building-sequence trajectory `s : HookingState G₀ h k n`, the realized
network diameter is at least the seed diameter `graphDiam G₀`. -/
theorem graphDiam_seed_le_stateGraph
    (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀))
    (hk : IsBuildingSequence V(G₀).ncard k a b) :
    ∀ {n : ℕ} (s : HookingState G₀ h k n), graphDiam G₀ ≤ graphDiam (stateGraph s)
  | 0, s => by simp [stateGraph_zero]
  | n + 1, s' => by
    let s : HookingState G₀ h k n := s'.1
    let L : LatchSample s := s'.2
    change graphDiam G₀ ≤ graphDiam (hookStep (stateGraph s) G₀ h (L.1 : Set (HookingVert α₀ n)))
    rw [graphDiam_hookStep_general (finite_vertexSet_stateGraph hV₀ s) hV₀
      (connected_toSimpleGraph_stateGraph hG₀ hh s) hG₀ hh L.2.1 (latchSample_coe_nonempty hk L)]
    exact (le_max_right _ _).trans (le_max_left _ _)

/-- Trajectory-level conditional step diameter formula for `HookingState.step s L` along any
building sequence `hk : IsBuildingSequence V(G₀).ncard k a b`. -/
theorem graphDiam_stateGraph_step {n : ℕ}
    (hV₀ : V(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected) (hh : h ∈ V(G₀))
    (hk : IsBuildingSequence V(G₀).ncard k a b)
    (s : HookingState G₀ h k n) (L : LatchSample s) :
    graphDiam (stateGraph (HookingState.step s L)) =
      max (graphDiam (stateGraph s))
        (max (if 1 < k n then
            2 * natEccent G₀ h + latchPairDiam (stateGraph s) (L.1 : Set (HookingVert α₀ n))
          else 0)
          (natEccent G₀ h + latchMaxEccent (stateGraph s) (L.1 : Set (HookingVert α₀ n)))) := by
  rw [stateGraph_step,
    graphDiam_hookStep (finite_vertexSet_stateGraph hV₀ s) hV₀
      (connected_toSimpleGraph_stateGraph hG₀ hh s) hG₀ hh L.2.1
      (latchSample_coe_nonempty hk L) (graphDiam_seed_le_stateGraph hV₀ hG₀ hh hk s),
    latchSample_coe_ncard L]

end StateTrajectoryMetrics

/-! ### Shortest-path metric invariants of `fig1Seed` -/

private lemma fig1Seed_adj_zero_one :
    fig1Seed.toSimpleGraph.Adj ⟨0, Set.mem_univ _⟩ ⟨1, Set.mem_univ _⟩ :=
  ⟨by decide, 1, Or.inl ⟨rfl, rfl⟩⟩

private lemma fig1Seed_adj_one_two :
    fig1Seed.toSimpleGraph.Adj ⟨1, Set.mem_univ _⟩ ⟨2, Set.mem_univ _⟩ :=
  ⟨by decide, 2, Or.inl ⟨rfl, rfl⟩⟩

private lemma fig1Seed_not_adj_zero_two :
    ¬ fig1Seed.toSimpleGraph.Adj ⟨0, Set.mem_univ _⟩ ⟨2, Set.mem_univ _⟩ := by
  rintro ⟨_, e, he⟩
  fin_cases e
  · exact absurd he.2 (by decide)
  all_goals rcases he with ⟨h1, h2⟩ | ⟨h1, _⟩ <;>
    first | exact absurd h1 (by decide) | exact absurd h2 (by decide)

/-- The underlying simple graph of `fig1Seed` is connected. -/
theorem fig1Seed_connected : fig1Seed.toSimpleGraph.Connected := by
  have h0 : ∀ u : V(fig1Seed), fig1Seed.toSimpleGraph.Reachable ⟨0, Set.mem_univ _⟩ u := by
    rintro ⟨u, _⟩; fin_cases u
    · exact .refl _
    · exact fig1Seed_adj_zero_one.reachable
    · exact fig1Seed_adj_zero_one.reachable.trans fig1Seed_adj_one_two.reachable
  exact { preconnected := fun u v ↦ (h0 u).symm.trans (h0 v), nonempty := ⟨⟨0, Set.mem_univ _⟩⟩ }

/-- Shortest-path distance between `0` and `1` in `fig1Seed` is `1`. -/
@[simp]
theorem fig1Seed_nodeDepth_zero_one : nodeDepth fig1Seed 0 1 = 1 := by
  rw [nodeDepth_of_mem (Set.mem_univ _) (Set.mem_univ _)]
  exact SimpleGraph.dist_eq_one_iff_adj.mpr fig1Seed_adj_zero_one

/-- Shortest-path distance between `1` and `2` in `fig1Seed` is `1`. -/
@[simp]
theorem fig1Seed_nodeDepth_one_two : nodeDepth fig1Seed 1 2 = 1 := by
  rw [nodeDepth_of_mem (Set.mem_univ _) (Set.mem_univ _)]
  exact SimpleGraph.dist_eq_one_iff_adj.mpr fig1Seed_adj_one_two

/-- Shortest-path distance between `0` and `2` in `fig1Seed` is `2`. -/
@[simp]
theorem fig1Seed_nodeDepth_zero_two : nodeDepth fig1Seed 0 2 = 2 := by
  have hle : nodeDepth fig1Seed 0 2 ≤ 2 := by
    have htri := nodeDepth_triangle fig1Seed_connected
      (Set.mem_univ (0 : Fin 3)) (Set.mem_univ (1 : Fin 3)) (Set.mem_univ (2 : Fin 3))
    rwa [fig1Seed_nodeDepth_zero_one, fig1Seed_nodeDepth_one_two] at htri
  have hpos : 0 < nodeDepth fig1Seed 0 2 :=
    nodeDepth_pos_of_ne fig1Seed_connected (Set.mem_univ _) (Set.mem_univ _) (by decide)
  have hne1 : nodeDepth fig1Seed 0 2 ≠ 1 := by
    rw [nodeDepth_of_mem (Set.mem_univ _) (Set.mem_univ _)]
    exact fun h1 ↦ fig1Seed_not_adj_zero_two (SimpleGraph.dist_eq_one_iff_adj.mp h1)
  omega

/-- Shortest-path depth from the hook `0` to any vertex `v : Fin 3` in `fig1Seed` equals `v.val`
(`0 ↦ 0`, `1 ↦ 1`, `2 ↦ 2`). -/
theorem fig1Seed_nodeDepth_zero (v : Fin 3) : nodeDepth fig1Seed 0 v = v.val := by
  fin_cases v <;> simp

@[simp] private lemma fig1Seed_nodeDepth_one_zero : nodeDepth fig1Seed 1 0 = 1 := by
  rw [nodeDepth_comm, fig1Seed_nodeDepth_zero_one]

@[simp] private lemma fig1Seed_nodeDepth_two_zero : nodeDepth fig1Seed 2 0 = 2 := by
  rw [nodeDepth_comm, fig1Seed_nodeDepth_zero_two]

@[simp] private lemma fig1Seed_nodeDepth_two_one : nodeDepth fig1Seed 2 1 = 1 := by
  rw [nodeDepth_comm, fig1Seed_nodeDepth_one_two]

/-- The total path length of `fig1Seed` rooted at hook `0` is `3`. -/
theorem fig1Seed_totalPathLength_zero (hV : V(fig1Seed).Finite) :
    totalPathLength fig1Seed hV 0 = 3 := by
  have hfin : hV.toFinset = (Finset.univ : Finset (Fin 3)) := by ext; simp
  rw [totalPathLength_def, hfin, Fin.sum_univ_three,
    nodeDepth_self, fig1Seed_nodeDepth_zero_one, fig1Seed_nodeDepth_zero_two]

/-- The eccentricity of hook `0` in `fig1Seed` is `2`. -/
@[simp]
theorem fig1Seed_natEccent_zero : natEccent fig1Seed 0 = 2 := by
  refine le_antisymm
    ((natEccent_le_iff (Set.toFinite _) fig1Seed_connected (Set.mem_univ _) 2).mpr
      fun u _ ↦ by fin_cases u <;> simp) ?_
  simpa using nodeDepth_le_natEccent (Set.toFinite _) fig1Seed_connected
    (Set.mem_univ (0 : Fin 3)) (Set.mem_univ (2 : Fin 3))

/-- The eccentricity of the middle vertex `1` in `fig1Seed` is `1`. -/
@[simp]
theorem fig1Seed_natEccent_one : natEccent fig1Seed 1 = 1 := by
  refine le_antisymm
    ((natEccent_le_iff (Set.toFinite _) fig1Seed_connected (Set.mem_univ _) 1).mpr
      fun u _ ↦ by fin_cases u <;> simp) ?_
  simpa using nodeDepth_le_natEccent (Set.toFinite _) fig1Seed_connected
    (Set.mem_univ (1 : Fin 3)) (Set.mem_univ (0 : Fin 3))

/-- The eccentricity of the leaf-pair vertex `2` in `fig1Seed` is `2`. -/
@[simp]
theorem fig1Seed_natEccent_two : natEccent fig1Seed 2 = 2 := by
  refine le_antisymm
    ((natEccent_le_iff (Set.toFinite _) fig1Seed_connected (Set.mem_univ _) 2).mpr
      fun u _ ↦ by fin_cases u <;> simp) ?_
  simpa using nodeDepth_le_natEccent (Set.toFinite _) fig1Seed_connected
    (Set.mem_univ (2 : Fin 3)) (Set.mem_univ (0 : Fin 3))

/-- The diameter of `fig1Seed` is `2`. -/
@[simp]
theorem fig1Seed_graphDiam : graphDiam fig1Seed = 2 := by
  refine le_antisymm ((graphDiam_le_iff (Set.toFinite _) fig1Seed_connected 2).mpr
    fun u _ v _ ↦ by fin_cases u <;> fin_cases v <;> simp) ?_
  simpa using nodeDepth_le_graphDiam (Set.toFinite _) fig1Seed_connected
    (Set.mem_univ (0 : Fin 3)) (Set.mem_univ (2 : Fin 3))

/-! ### Four-stage multi-hooking network realization and benchmark invariants -/

/-- Top degree-`2` tip vertex `Sum.inl (Sum.inr (0, 2))` in step `2` of the illustrative
multi-hooking network. -/
abbrev fig1TopTip2 : HookingVert (Fin 3) 2 := Sum.inl (Sum.inr (0, 2))

/-- Middle-branch degree-`2` tip vertex `Sum.inr (Sum.inl 1, 2)` in step `2` of the illustrative
multi-hooking network. -/
abbrev fig1MidTip2 : HookingVert (Fin 3) 2 := Sum.inr (Sum.inl 1, 2)

/-- Bottom-branch degree-`2` tip vertex `Sum.inr (Sum.inl 2, 2)` in step `2` of the illustrative
multi-hooking network. -/
abbrev fig1BotTip2 : HookingVert (Fin 3) 2 := Sum.inr (Sum.inl 2, 2)

private def fig1LatchFinset0 : Finset (HookingVert (Fin 3) 0) := {0}
private def fig1LatchFinset1 : Finset (HookingVert (Fin 3) 1) := {Sum.inl 1, Sum.inl 2}
private def fig1LatchFinset2 : Finset (HookingVert (Fin 3) 2) :=
  {fig1TopTip2, fig1MidTip2, fig1BotTip2}

/-- Explicit latch-set sequence generating the illustrative multi-hooking network stages under
`k_n = n + 1` for steps `0, 1, 2`. -/
def fig1LatchSeq : ∀ n, Set (HookingVert (Fin 3) n)
  | 0 => (fig1LatchFinset0 : Set (HookingVert (Fin 3) 0))
  | 1 => (fig1LatchFinset1 : Set (HookingVert (Fin 3) 1))
  | 2 => (fig1LatchFinset2 : Set (HookingVert (Fin 3) 2))
  | n + 3 => {embedSeedVert (n + 3) 0}

/-- At step `0`, `fig1LatchSeq 0` selects the seed hook `{0}`. -/
@[simp]
theorem fig1LatchSeq_zero : fig1LatchSeq 0 = ({0} : Set (Fin 3)) := by
  simp [fig1LatchSeq, fig1LatchFinset0]

/-- At step `1`, `fig1LatchSeq 1` selects `{Sum.inl 1, Sum.inl 2}`. -/
@[simp]
theorem fig1LatchSeq_one :
    fig1LatchSeq 1 = ({Sum.inl 1, Sum.inl 2} : Set (HookingVert (Fin 3) 1)) := by
  simp [fig1LatchSeq, fig1LatchFinset1]

/-- At step `2`, `fig1LatchSeq 2` selects `{fig1TopTip2, fig1MidTip2, fig1BotTip2}`. -/
@[simp]
theorem fig1LatchSeq_two :
    fig1LatchSeq 2 = ({fig1TopTip2, fig1MidTip2, fig1BotTip2} : Set (HookingVert (Fin 3) 2)) := by
  simp [fig1LatchSeq, fig1LatchFinset2]

/-- The `n`-th multigraph stage generated from `fig1Seed` (hook `0`) along `fig1LatchSeq`. -/
noncomputable def fig1Graph (n : ℕ) :
    Graph (HookingVert (Fin 3) n) (HookingEdge (Fin 3) (Fin 4) n) :=
  hookingGraph fig1Seed 0 fig1LatchSeq n

/-- Unfolded definition of `fig1Graph`. -/
theorem fig1Graph_def (n : ℕ) : fig1Graph n = hookingGraph fig1Seed 0 fig1LatchSeq n := by rfl

/-- Initial stage `fig1Graph 0` equals `uliftEdgeGraph fig1Seed`. -/
@[simp]
theorem fig1Graph_zero : fig1Graph 0 = uliftEdgeGraph.{0, 0, 0} fig1Seed := by rfl

/-- Stepwise transition `fig1Graph (n + 1) = hookStep (fig1Graph n) fig1Seed 0 (fig1LatchSeq n)`.
-/
@[simp]
theorem fig1Graph_succ (n : ℕ) :
    fig1Graph (n + 1) = hookStep (fig1Graph n) fig1Seed 0 (fig1LatchSeq n) := by rfl

private lemma fig1Top1_mem : (Sum.inr (0, 2) : HookingVert (Fin 3) 1) ∈ V(fig1Graph 1) :=
  mem_vertexSet_hookStep_inr.mpr ⟨⟨by simp, Set.mem_univ _⟩, Set.mem_univ _, by decide⟩

private lemma fig1LatchFinset0_sub :
    (fig1LatchFinset0 : Set (HookingVert (Fin 3) 0)) ⊆ V(fig1Graph 0) :=
  fun x _ ↦ Set.mem_univ x

private lemma fig1LatchFinset1_sub :
    (fig1LatchFinset1 : Set (HookingVert (Fin 3) 1)) ⊆ V(fig1Graph 1) := by
  intro x hx
  simp only [fig1LatchFinset1, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> exact mem_vertexSet_hookStep_inl.mpr (Set.mem_univ _)

private lemma fig1LatchFinset2_sub :
    (fig1LatchFinset2 : Set (HookingVert (Fin 3) 2)) ⊆ V(fig1Graph 2) := by
  intro x hx
  simp only [fig1LatchFinset2, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx
  rcases hx with rfl | hmidbot
  · exact mem_vertexSet_hookStep_inl.mpr fig1Top1_mem
  · rcases hmidbot with rfl | rfl <;> exact mem_vertexSet_hookStep_inr.mpr
      ⟨⟨by simp, mem_vertexSet_hookStep_inl.mpr (Set.mem_univ _)⟩, Set.mem_univ _, by decide⟩

private lemma fig1LatchSeq_sub : ∀ m ≤ 2, fig1LatchSeq m ⊆ V(fig1Graph m) := by
  intro m hm; interval_cases m
  · exact fig1LatchFinset0_sub
  · exact fig1LatchFinset1_sub
  · exact fig1LatchFinset2_sub

private lemma fig1LatchSeq_ncard {m : ℕ} (hm : m ≤ 2) : (fig1LatchSeq m).ncard = m + 1 := by
  interval_cases m
  · exact (Set.ncard_coe_finset fig1LatchFinset0).trans (by decide)
  · exact (Set.ncard_coe_finset fig1LatchFinset1).trans (by decide)
  · exact (Set.ncard_coe_finset fig1LatchFinset2).trans (by decide)

private lemma fig1LatchSeq_nonempty : ∀ m ≤ 2, (fig1LatchSeq m).Nonempty := by
  intro m hm; interval_cases m
  · exact ⟨0, by simp⟩
  · exact ⟨Sum.inl 1, by simp⟩
  · exact ⟨fig1TopTip2, by simp⟩

/-- Canonical `HookingState` witness for the three-step trajectory `G₀ → G₁ → G₂ → G₃` grown
from `fig1Seed` (hook `0`) under the linear building sequence `k_n = n + 1`. -/
noncomputable def fig1State3 : HookingState fig1Seed 0 (fun n ↦ n + 1) 3 :=
  let s0 : HookingState fig1Seed 0 (fun n ↦ n + 1) 0 := PUnit.unit
  let s1 := HookingState.step s0 ⟨fig1LatchFinset0, ⟨fig1LatchFinset0_sub, by decide⟩⟩
  let s2 := HookingState.step s1 ⟨fig1LatchFinset1, ⟨fig1LatchFinset1_sub, by decide⟩⟩
  HookingState.step s2 ⟨fig1LatchFinset2, ⟨fig1LatchFinset2_sub, by decide⟩⟩

/-- The realized multigraph of `fig1State3` coincides with `fig1Graph 3`. -/
@[simp]
theorem stateGraph_fig1State3 : stateGraph fig1State3 = fig1Graph 3 := by rfl

/-! #### Benchmark 1: Smallest-degree (`d* = 2`) vertex counts `X_0..X_3 = 1, 2, 3, 3` -/

private lemma fig1Graph_finite_V (n : ℕ) : V(fig1Graph n).Finite :=
  finite_vertexSet_hookingGraph 0 fig1LatchSeq (Set.toFinite _) n

private lemma fig1Graph_finite_E (n : ℕ) : E(fig1Graph n).Finite :=
  finite_edgeSet_hookingGraph (G₀ := fig1Seed) 0 fig1LatchSeq (Set.toFinite _) (Set.toFinite _) n

private lemma fig1Graph_connected (n : ℕ) : (fig1Graph n).toSimpleGraph.Connected :=
  connected_toSimpleGraph_hookingGraph fig1Seed_connected (Set.mem_univ _) fig1LatchSeq n

private lemma fig1Graph_two_le_deg (n : ℕ) :
    ∀ z ∈ V(fig1Graph n), 2 ≤ (fig1Graph n).degree z := by
  rw [fig1Graph_def]
  simpa only [fig1Seed_minDeg] using
    minDeg_le_degree_hookingGraph (G₀ := fig1Seed) 0 fig1LatchSeq
      (Set.toFinite _) (Set.toFinite _) n

private lemma fig1Seed_hookHasDeg_two : hookHasDeg fig1Seed 0 2 = 0 := by
  rw [hookHasDeg_of_ne]; rw [fig1Seed_degree_zero]; decide

private lemma fig1Seed_degCount_two : degCount fig1Seed 2 = 1 := by
  simpa only [fig1Seed_minDeg] using fig1Seed_degCount_minDeg

private lemma fig1Graph_degCount_succ {n : ℕ} (hn : n ≤ 2) :
    degCount (fig1Graph (n + 1)) 2 =
      (degCount (fig1Graph n) 2 - (fig1LatchSeq n ∩ degVerts (fig1Graph n) 2).ncard) +
        (n + 1) := by
  rw [fig1Graph_succ, degCount_hookStep (fig1Graph_finite_V n) (Set.toFinite _)
      (fig1Graph_finite_E n) (Set.toFinite _) (Set.mem_univ _)
      (by rw [fig1Seed_degree_zero]; decide) (fig1LatchSeq_sub n hn)
      (fig1Graph_two_le_deg n),
    fig1Seed_degCount_two, fig1Seed_hookHasDeg_two, Nat.sub_zero, mul_one, fig1LatchSeq_ncard hn]

/-- In `fig1Graph 0`, there is `1` vertex of smallest degree `2`. -/
theorem fig1Graph_degCount_zero : degCount (fig1Graph 0) 2 = 1 := by
  rw [fig1Graph_zero, degCount_uliftEdgeGraph, fig1Seed_degCount_two]

/-- In `fig1Graph 1`, there are `2` vertices of smallest degree `2`. -/
theorem fig1Graph_degCount_one : degCount (fig1Graph 1) 2 = 2 := by
  have hinter : fig1LatchSeq 0 ∩ degVerts (fig1Graph 0) 2 = ∅ := by
    ext x
    simp only [fig1LatchSeq_zero, fig1Graph_zero, degVerts_uliftEdgeGraph, Set.mem_inter_iff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl hmem
    have hdeg : fig1Seed.degree 0 = 2 := (mem_degVerts.mp hmem).2
    rw [fig1Seed_degree_zero] at hdeg; omega
  rw [fig1Graph_degCount_succ (by decide), fig1Graph_degCount_zero, hinter, Set.ncard_empty]

/-- In `fig1Graph 2`, there are `3` vertices of smallest degree `2`. -/
theorem fig1Graph_degCount_two : degCount (fig1Graph 2) 2 = 3 := by
  classical
  have hinter : fig1LatchSeq 1 ∩ degVerts (fig1Graph 1) 2 =
      ({Sum.inl 2} : Set (HookingVert (Fin 3) 1)) := by
    ext x
    simp only [fig1LatchSeq_one, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      mem_degVerts]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl, _, hdeg⟩
      · rw [fig1Graph_succ, degree_hookStep_inl (fig1Graph_finite_E 0) (Set.toFinite _),
          fig1Graph_zero, degree_uliftEdgeGraph, fig1Seed_degree_one] at hdeg
        omega
      · rfl
    · rintro rfl
      refine ⟨Or.inr rfl, mem_vertexSet_hookStep_inl.mpr (Set.mem_univ _), ?_⟩
      have hnot : (2 : Fin 3) ∉ fig1LatchSeq 0 ∩ V(fig1Graph 0) := by simp
      rw [fig1Graph_succ, degree_hookStep_inl (fig1Graph_finite_E 0) (Set.toFinite _),
        ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot, add_zero, fig1Graph_zero,
        degree_uliftEdgeGraph, fig1Seed_degree_two]
  rw [fig1Graph_degCount_succ (by decide), fig1Graph_degCount_one, hinter, Set.ncard_singleton]

/-- In `fig1Graph 3`, there are `3` vertices of smallest degree `2`. -/
theorem fig1Graph_degCount_three : degCount (fig1Graph 3) 2 = 3 := by
  classical
  have hsub_deg : fig1LatchSeq 2 ⊆ degVerts (fig1Graph 2) 2 := by
    intro x hx
    rw [mem_degVerts]
    refine ⟨fig1LatchSeq_sub 2 le_rfl hx, ?_⟩
    simp only [fig1LatchSeq_two, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | hmidbot
    · have hnot : (Sum.inr (0, 2) : HookingVert (Fin 3) 1) ∉ fig1LatchSeq 1 ∩ V(fig1Graph 1) := by
        simp
      have hmem0 : (0 : Fin 3) ∈ fig1LatchSeq 0 ∩ V(fig1Graph 0) := by simp
      rw [fig1Graph_succ, degree_hookStep_inl (fig1Graph_finite_E 1) (Set.toFinite _),
        ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot, add_zero, fig1Graph_succ,
        degree_hookStep_inr hmem0 (by decide), fig1Seed_degree_two]
    · rcases hmidbot with rfl | rfl
      · have hmem1 : (Sum.inl 1 : HookingVert (Fin 3) 1) ∈ fig1LatchSeq 1 ∩ V(fig1Graph 1) :=
          ⟨by simp, mem_vertexSet_hookStep_inl.mpr (Set.mem_univ _)⟩
        rw [fig1Graph_succ, degree_hookStep_inr hmem1 (by decide),
          fig1Seed_degree_two]
      · have hmem2 : (Sum.inl 2 : HookingVert (Fin 3) 1) ∈ fig1LatchSeq 1 ∩ V(fig1Graph 1) :=
          ⟨by simp, mem_vertexSet_hookStep_inl.mpr (Set.mem_univ _)⟩
        rw [fig1Graph_succ, degree_hookStep_inr hmem2 (by decide),
          fig1Seed_degree_two]
  rw [fig1Graph_degCount_succ le_rfl, fig1Graph_degCount_two, Set.inter_eq_left.mpr hsub_deg,
    fig1LatchSeq_ncard le_rfl]

/-! #### Depths in `fig1Graph 1` and `fig1Graph 2` and Benchmark 2: `T_0..T_3 = 3, 6, 18, 45` -/

private lemma fig1Graph_dist_succ_inl_inl {n : ℕ} {u v : HookingVert (Fin 3) n}
    (hu : u ∈ V(fig1Graph n)) (hv : v ∈ V(fig1Graph n)) :
    nodeDepth (fig1Graph (n + 1)) (Sum.inl u) (Sum.inl v) = nodeDepth (fig1Graph n) u v :=
  dist_hookStep_inl_inl (fig1Graph_connected n) hu hv

private lemma fig1Graph_dist_succ_inl_inr {n : ℕ} (hn : n ≤ 2) {v ℓ : HookingVert (Fin 3) n}
    (hv : v ∈ V(fig1Graph n)) (hℓ : ℓ ∈ fig1LatchSeq n) :
    nodeDepth (fig1Graph (n + 1)) (Sum.inl v) (Sum.inr (ℓ, (2 : Fin 3))) =
      nodeDepth (fig1Graph n) v ℓ + 2 := by
  rw [fig1Graph_succ, ← fuseVertex_of_ne (by decide : (2 : Fin 3) ≠ 0) ℓ,
    dist_hookStep_inl_inr (fig1Graph_connected n) fig1Seed_connected (Set.mem_univ _)
      (fig1LatchSeq_sub n hn) hv hℓ (Set.mem_univ _),
    fig1Seed_nodeDepth_zero_two]

private lemma fig1Graph_one_depth_inl (v : Fin 3) :
    nodeDepth (fig1Graph 1) (embedSeedVert 1 0) (Sum.inl v) = v.val := by
  rw [embedSeedVert_succ, embedSeedVert_zero,
    fig1Graph_dist_succ_inl_inl (Set.mem_univ _) (Set.mem_univ _),
    fig1Graph_zero, nodeDepth_uliftEdgeGraph, fig1Seed_nodeDepth_zero]

private lemma fig1Graph_one_depth_top :
    nodeDepth (fig1Graph 1) (embedSeedVert 1 0) (Sum.inr (0, 2)) = 2 := by
  rw [embedSeedVert_succ, embedSeedVert_zero,
    fig1Graph_dist_succ_inl_inr (by decide) (Set.mem_univ _) (by simp),
    fig1Graph_zero, nodeDepth_uliftEdgeGraph, nodeDepth_self, zero_add]

private lemma fig1Graph_two_depth_top :
    nodeDepth (fig1Graph 2) (embedSeedVert 2 0) fig1TopTip2 = 2 := by
  rw [embedSeedVert_succ, fig1Graph_dist_succ_inl_inl
      (embedSeedVert_mem_vertexSet 0 fig1LatchSeq (Set.mem_univ _) 1) fig1Top1_mem,
    fig1Graph_one_depth_top]

private lemma fig1Graph_two_depth_mid :
    nodeDepth (fig1Graph 2) (embedSeedVert 2 0) fig1MidTip2 = 3 := by
  rw [embedSeedVert_succ, fig1Graph_dist_succ_inl_inr (by decide)
      (embedSeedVert_mem_vertexSet 0 fig1LatchSeq (Set.mem_univ _) 1) (by simp),
    fig1Graph_one_depth_inl 1]; decide

private lemma fig1Graph_two_depth_bot :
    nodeDepth (fig1Graph 2) (embedSeedVert 2 0) fig1BotTip2 = 4 := by
  rw [embedSeedVert_succ, fig1Graph_dist_succ_inl_inr (by decide)
      (embedSeedVert_mem_vertexSet 0 fig1LatchSeq (Set.mem_univ _) 1) (by simp),
    fig1Graph_one_depth_inl 2]; decide

/-- The total path length of `fig1Graph 0` relative to `embedSeedVert 0 0` is `3`. -/
theorem fig1Graph_totalPathLength_zero (hV : V(fig1Graph 0).Finite) :
    totalPathLength (fig1Graph 0) hV (embedSeedVert 0 0) = 3 := by
  have hfin : hV.toFinset = (Finset.univ : Finset (Fin 3)) := by ext; simp
  rw [totalPathLength_def, hfin, embedSeedVert_zero, fig1Graph_zero]
  simp [Fin.sum_univ_three]

private lemma fig1Graph_totalPathLength_succ {n : ℕ} (hn : n ≤ 2)
    (hV : V(fig1Graph (n + 1)).Finite) (S : Finset (HookingVert (Fin 3) n))
    (hS : fig1LatchSeq n = (S : Set (HookingVert (Fin 3) n))) :
    totalPathLength (fig1Graph (n + 1)) hV (embedSeedVert (n + 1) 0) =
      totalPathLength (fig1Graph n) (fig1Graph_finite_V n) (embedSeedVert n 0) +
        (n + 1) * 3 + 2 * ∑ ℓ ∈ S, nodeDepth (fig1Graph n) (embedSeedVert n 0) ℓ := by
  have hfin : ((fig1Graph_finite_V n).subset (fig1LatchSeq_sub n hn)).toFinset = S := by
    ext x; simp [hS]
  change totalPathLength (hookStep (fig1Graph n) fig1Seed 0 (fig1LatchSeq n))
      (finite_vertexSet_hookStep (fig1Graph_finite_V n) (Set.toFinite _))
      (Sum.inl (embedSeedVert n 0)) = _
  rw [totalPathLength_hookStep (fig1Graph_finite_V n) (Set.toFinite _)
      (fig1Graph_connected n) fig1Seed_connected (Set.mem_univ _)
      (fig1LatchSeq_sub n hn) (embedSeedVert_mem_vertexSet 0 fig1LatchSeq (Set.mem_univ _) n),
    fig1Seed_totalPathLength_zero, fig1LatchSeq_ncard hn, fig1Seed_ncard_vertexSet, hfin]

/-- The total path length of `fig1Graph 1` relative to `embedSeedVert 1 0` is `6`. -/
theorem fig1Graph_totalPathLength_one (hV : V(fig1Graph 1).Finite) :
    totalPathLength (fig1Graph 1) hV (embedSeedVert 1 0) = 6 := by
  rw [fig1Graph_totalPathLength_succ (by decide) hV fig1LatchFinset0 rfl,
    fig1Graph_totalPathLength_zero]; simp [fig1LatchFinset0]

/-- The total path length of `fig1Graph 2` relative to `embedSeedVert 2 0` is `18`. -/
theorem fig1Graph_totalPathLength_two (hV : V(fig1Graph 2).Finite) :
    totalPathLength (fig1Graph 2) hV (embedSeedVert 2 0) = 18 := by
  rw [fig1Graph_totalPathLength_succ (by decide) hV fig1LatchFinset1 rfl,
    fig1Graph_totalPathLength_one, show fig1LatchFinset1 = {Sum.inl 1, Sum.inl 2} from rfl,
    Finset.sum_pair (by decide), fig1Graph_one_depth_inl 1, fig1Graph_one_depth_inl 2]; decide

/-- The total path length of `fig1Graph 3` relative to `embedSeedVert 3 0` is `45`. -/
theorem fig1Graph_totalPathLength_three (hV : V(fig1Graph 3).Finite) :
    totalPathLength (fig1Graph 3) hV (embedSeedVert 3 0) = 45 := by
  rw [fig1Graph_totalPathLength_succ le_rfl hV fig1LatchFinset2 rfl,
    fig1Graph_totalPathLength_two,
    show fig1LatchFinset2 = {fig1TopTip2, fig1MidTip2, fig1BotTip2} from rfl,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    fig1Graph_two_depth_top, fig1Graph_two_depth_mid, fig1Graph_two_depth_bot]; decide

/-! #### Set-image `sSup` helpers and Benchmark 3 & 4: Eccentricities and Diameters -/

private lemma csSup_image_singleton {α : Type*} (a : α) (f : α → ℕ) :
    sSup (f '' ({a} : Set α)) = f a := by
  rw [Set.image_singleton, csSup_singleton]

private lemma csSup_image_pair {α : Type*} (a b : α) (f : α → ℕ) :
    sSup (f '' ({a, b} : Set α)) = max (f a) (f b) := by
  rw [Set.image_insert_eq, Set.image_singleton,
    csSup_insert (Set.finite_singleton _).bddAbove (Set.singleton_nonempty _), csSup_singleton]

private lemma csSup_image_triple {α : Type*} (a b c : α) (f : α → ℕ) :
    sSup (f '' ({a, b, c} : Set α)) = max (f a) (max (f b) (f c)) := by
  rw [Set.image_insert_eq,
    csSup_insert ((Set.toFinite _).image f).bddAbove ⟨f b, Set.mem_image_of_mem f (by simp)⟩,
    csSup_image_pair]

private lemma fig1Graph_natEccent_succ_inl {n : ℕ} (hn : n ≤ 2) {v : HookingVert (Fin 3) n}
    (hv : v ∈ V(fig1Graph n)) :
    natEccent (fig1Graph (n + 1)) (Sum.inl v) =
      max (natEccent (fig1Graph n) v)
        (maxDistToLatches (fig1Graph n) (fig1LatchSeq n) v + 2) := by
  rw [fig1Graph_succ,
    natEccent_hookStep_inl (fig1Graph_finite_V n) (Set.toFinite _)
      (fig1Graph_connected n) fig1Seed_connected (Set.mem_univ _)
      (fig1LatchSeq_sub n hn) (fig1LatchSeq_nonempty n hn) hv,
    fig1Seed_natEccent_zero]

/-- The eccentricity of the reference vertex `embedSeedVert 0 0` in `fig1Graph 0` is `2`. -/
theorem fig1Graph_natEccent_zero : natEccent (fig1Graph 0) (embedSeedVert 0 0) = 2 := by
  rw [fig1Graph_zero, embedSeedVert_zero, natEccent_uliftEdgeGraph, fig1Seed_natEccent_zero]

/-- The eccentricity of the reference vertex `embedSeedVert 1 0` in `fig1Graph 1` is `2`. -/
theorem fig1Graph_natEccent_one : natEccent (fig1Graph 1) (embedSeedVert 1 0) = 2 := by
  rw [embedSeedVert_succ,
    fig1Graph_natEccent_succ_inl (by decide)
      (embedSeedVert_mem_vertexSet 0 fig1LatchSeq (Set.mem_univ _) 0),
    fig1Graph_natEccent_zero, fig1LatchSeq_zero, maxDistToLatches_def, csSup_image_singleton,
    embedSeedVert_zero, nodeDepth_self]; decide

/-- The eccentricity of the reference vertex `embedSeedVert 2 0` in `fig1Graph 2` is `4`. -/
theorem fig1Graph_natEccent_two : natEccent (fig1Graph 2) (embedSeedVert 2 0) = 4 := by
  rw [embedSeedVert_succ,
    fig1Graph_natEccent_succ_inl (by decide)
      (embedSeedVert_mem_vertexSet 0 fig1LatchSeq (Set.mem_univ _) 1),
    fig1Graph_natEccent_one, fig1LatchSeq_one, maxDistToLatches_def, csSup_image_pair,
    fig1Graph_one_depth_inl 1, fig1Graph_one_depth_inl 2]; decide

/-- The eccentricity of the reference vertex `embedSeedVert 3 0` in `fig1Graph 3` is `6`. -/
theorem fig1Graph_natEccent_three : natEccent (fig1Graph 3) (embedSeedVert 3 0) = 6 := by
  rw [embedSeedVert_succ,
    fig1Graph_natEccent_succ_inl le_rfl
      (embedSeedVert_mem_vertexSet 0 fig1LatchSeq (Set.mem_univ _) 2),
    fig1Graph_natEccent_two, fig1LatchSeq_two, maxDistToLatches_def, csSup_image_triple,
    fig1Graph_two_depth_top, fig1Graph_two_depth_mid, fig1Graph_two_depth_bot]; decide

private lemma fig1Graph_one_natEccent_inl (v : Fin 3) :
    natEccent (fig1Graph 1) (Sum.inl v) =
      max (natEccent fig1Seed v) (nodeDepth fig1Seed v 0 + 2) := by
  rw [fig1Graph_natEccent_succ_inl (by decide) (Set.mem_univ _), fig1Graph_zero,
    natEccent_uliftEdgeGraph, fig1LatchSeq_zero, maxDistToLatches_def, csSup_image_singleton,
    nodeDepth_uliftEdgeGraph]

private lemma fig1Graph_one_dist_inl (u v : Fin 3) :
    nodeDepth (fig1Graph 1) (Sum.inl u) (Sum.inl v) = nodeDepth fig1Seed u v := by
  rw [fig1Graph_dist_succ_inl_inl (Set.mem_univ _) (Set.mem_univ _),
    fig1Graph_zero, nodeDepth_uliftEdgeGraph]

private lemma fig1Graph_one_dist_top_inl (v : Fin 3) :
    nodeDepth (fig1Graph 1) (Sum.inr (0, 2)) (Sum.inl v) = 2 + v.val := by
  rw [nodeDepth_comm, fig1Graph_dist_succ_inl_inr (by decide) (Set.mem_univ _) (by simp),
    fig1Graph_zero, nodeDepth_uliftEdgeGraph, nodeDepth_comm, fig1Seed_nodeDepth_zero, add_comm]

private lemma fig1Graph_two_dist_top_mid :
    nodeDepth (fig1Graph 2) fig1TopTip2 fig1MidTip2 = 5 := by
  rw [fig1Graph_dist_succ_inl_inr (by decide) fig1Top1_mem (by simp),
    fig1Graph_one_dist_top_inl 1]; decide

private lemma fig1Graph_two_dist_top_bot :
    nodeDepth (fig1Graph 2) fig1TopTip2 fig1BotTip2 = 6 := by
  rw [fig1Graph_dist_succ_inl_inr (by decide) fig1Top1_mem (by simp),
    fig1Graph_one_dist_top_inl 2]; decide

private lemma fig1Graph_two_dist_mid_bot :
    nodeDepth (fig1Graph 2) fig1MidTip2 fig1BotTip2 = 5 := by
  dsimp only [fig1MidTip2, fig1BotTip2]
  rw [fig1Graph_succ,
    dist_hookStep_inr_inr_ne (fig1Graph_connected 1) fig1Seed_connected (Set.mem_univ _)
      (fig1LatchSeq_sub 1 (by decide)) (by simp) (by simp) (by decide)
      ⟨Set.mem_univ _, by decide⟩ ⟨Set.mem_univ _, by decide⟩,
    fig1Seed_nodeDepth_two_zero, fig1Graph_one_dist_inl 1 2, fig1Seed_nodeDepth_one_two,
    fig1Seed_nodeDepth_zero_two]

private lemma fig1Graph_graphDiam_succ {n : ℕ} (hn : n ≤ 2) :
    graphDiam (fig1Graph (n + 1)) =
      max (graphDiam (fig1Graph n))
        (max (if 1 < n + 1 then
            4 + latchPairDiam (fig1Graph n) (fig1LatchSeq n)
          else 0)
          (2 + latchMaxEccent (fig1Graph n) (fig1LatchSeq n))) := by
  rw [fig1Graph_def,
    graphDiam_hookingGraph_succ (Set.toFinite _) fig1Seed_connected (Set.mem_univ _) n
      (fun m hm ↦ fig1LatchSeq_sub m (hm.trans hn))
      (fun m hm ↦ fig1LatchSeq_nonempty m (hm.trans hn)),
    ← fig1Graph_def, fig1Seed_natEccent_zero, fig1LatchSeq_ncard hn]

/-- The diameter of `fig1Graph 0` is `2`. -/
theorem fig1Graph_graphDiam_zero : graphDiam (fig1Graph 0) = 2 := by
  rw [fig1Graph_zero, graphDiam_uliftEdgeGraph, fig1Seed_graphDiam]

/-- The diameter of `fig1Graph 1` is `4`. -/
theorem fig1Graph_graphDiam_one : graphDiam (fig1Graph 1) = 4 := by
  rw [fig1Graph_graphDiam_succ (by decide), fig1Graph_graphDiam_zero, fig1LatchSeq_zero,
    latchMaxEccent_def, csSup_image_singleton, fig1Graph_zero, natEccent_uliftEdgeGraph,
    fig1Seed_natEccent_zero]; decide

/-- The diameter of `fig1Graph 2` is `6`. -/
theorem fig1Graph_graphDiam_two : graphDiam (fig1Graph 2) = 6 := by
  have hpair1 : latchPairDiam (fig1Graph 1) (fig1LatchSeq 1) = 1 := by
    rw [fig1LatchSeq_one, latchPairDiam_eq_maxDistToLatches _ (by simp), csSup_image_pair,
      maxDistToLatches_def, csSup_image_pair, maxDistToLatches_def, csSup_image_pair]
    repeat rw [fig1Graph_one_dist_inl]
    simp
  have hmax1 : latchMaxEccent (fig1Graph 1) (fig1LatchSeq 1) = 4 := by
    rw [fig1LatchSeq_one, latchMaxEccent_def, csSup_image_pair,
      fig1Graph_one_natEccent_inl 1, fig1Graph_one_natEccent_inl 2]; simp
  rw [fig1Graph_graphDiam_succ (by decide), fig1Graph_graphDiam_one, hpair1, hmax1]; decide

/-- The diameter of `fig1Graph 3` is `10`. -/
theorem fig1Graph_graphDiam_three : graphDiam (fig1Graph 3) = 10 := by
  have hpair2 : latchPairDiam (fig1Graph 2) (fig1LatchSeq 2) = 6 := by
    rw [fig1LatchSeq_two, latchPairDiam_eq_maxDistToLatches _ (by simp), csSup_image_triple,
      maxDistToLatches_def, csSup_image_triple, maxDistToLatches_def, csSup_image_triple,
      maxDistToLatches_def, csSup_image_triple, nodeDepth_self, nodeDepth_self, nodeDepth_self,
      nodeDepth_comm (fig1Graph 2) fig1MidTip2 fig1TopTip2,
      nodeDepth_comm (fig1Graph 2) fig1BotTip2 fig1TopTip2,
      nodeDepth_comm (fig1Graph 2) fig1BotTip2 fig1MidTip2,
      fig1Graph_two_dist_top_mid, fig1Graph_two_dist_top_bot, fig1Graph_two_dist_mid_bot]; decide
  have hα_le : latchMaxEccent (fig1Graph 2) (fig1LatchSeq 2) ≤ 6 := by
    obtain ⟨ℓ, hℓ, heq⟩ := exists_mem_natEccent_eq_latchMaxEccent
      (G := fig1Graph 2) ((fig1Graph_finite_V 2).subset (fig1LatchSeq_sub 2 le_rfl))
      (fig1LatchSeq_nonempty 2 le_rfl)
    rw [← heq, ← fig1Graph_graphDiam_two]
    exact natEccent_le_graphDiam (fig1Graph_finite_V 2) (fig1Graph_connected 2)
      (fig1LatchSeq_sub 2 le_rfl hℓ)
  rw [fig1Graph_graphDiam_succ le_rfl, fig1Graph_graphDiam_two, hpair2,
    ite_eq_left_iff.mpr (by decide)]; omega

/-! ### Alternative step-3 latch selection preserving diameter `6` -/

/-- Alternative 3-latch subset `{Sum.inl (Sum.inl 0), Sum.inl (Sum.inl 1), Sum.inl (Sum.inl 2)}`
in `fig1Graph 2` situated at shortest-path distances `2, 3, 4` from the top tip `fig1TopTip2`. -/
def fig1AltLatches2 : Set (HookingVert (Fin 3) 2) :=
  {Sum.inl (Sum.inl 0), Sum.inl (Sum.inl 1), Sum.inl (Sum.inl 2)}

/-- Unfolded definition of `fig1AltLatches2`. -/
theorem fig1AltLatches2_def :
    fig1AltLatches2 =
      ({Sum.inl (Sum.inl 0), Sum.inl (Sum.inl 1), Sum.inl (Sum.inl 2)} :
        Set (HookingVert (Fin 3) 2)) := by rfl

/-- Shortest-path distance in `fig1Graph 2` from `fig1TopTip2` to `Sum.inl (Sum.inl v)` equals
`2 + v.val` (yielding distances `2, 3, 4` for `v = 0, 1, 2`). -/
theorem fig1Graph_two_dist_topTip_inl_inl (v : Fin 3) :
    nodeDepth (fig1Graph 2) fig1TopTip2 (Sum.inl (Sum.inl v)) = 2 + v.val := by
  rw [fig1Graph_dist_succ_inl_inl fig1Top1_mem (mem_vertexSet_hookStep_inl.mpr (Set.mem_univ _)),
    fig1Graph_one_dist_top_inl]

private lemma fig1AltLatches2_sub : fig1AltLatches2 ⊆ V(fig1Graph 2) := by
  intro x hx
  simp only [fig1AltLatches2_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;>
    exact mem_vertexSet_hookStep_inl.mpr (mem_vertexSet_hookStep_inl.mpr (Set.mem_univ _))

private lemma fig1AltLatches2_ncard : fig1AltLatches2.ncard = 3 := by
  let S : Finset (HookingVert (Fin 3) 2) :=
    {Sum.inl (Sum.inl 0), Sum.inl (Sum.inl 1), Sum.inl (Sum.inl 2)}
  have hfin : fig1AltLatches2 = (S : Set (HookingVert (Fin 3) 2)) := by
    simp [fig1AltLatches2_def, S]
  rw [hfin, Set.ncard_coe_finset S]; decide

private lemma fig1Graph_two_dist_inl_inl (u v : HookingVert (Fin 3) 0) :
    nodeDepth (fig1Graph 2) (Sum.inl (Sum.inl u)) (Sum.inl (Sum.inl v)) =
      nodeDepth fig1Seed u v := by
  rw [fig1Graph_dist_succ_inl_inl (mem_vertexSet_hookStep_inl.mpr (Set.mem_univ _))
      (mem_vertexSet_hookStep_inl.mpr (Set.mem_univ _)), fig1Graph_one_dist_inl]

private lemma fig1Graph_two_natEccent_inl_inl (v : Fin 3) :
    natEccent (fig1Graph 2) (Sum.inl (Sum.inl v)) =
      max (natEccent (fig1Graph 1) (Sum.inl v))
        (max (nodeDepth fig1Seed v 1) (nodeDepth fig1Seed v 2) + 2) := by
  rw [fig1Graph_natEccent_succ_inl (by decide) (mem_vertexSet_hookStep_inl.mpr (Set.mem_univ _)),
    fig1LatchSeq_one, maxDistToLatches_def, csSup_image_pair,
    fig1Graph_one_dist_inl, fig1Graph_one_dist_inl]

/-- Attaching three copies of `fig1Seed` to `fig1Graph 2` at the three latches `fig1AltLatches2`
(at distances `2, 3, 4` from `fig1TopTip2`) yields a step-3 multigraph of diameter `6`. -/
theorem fig1Graph_altStep3_graphDiam :
    graphDiam (hookStep (fig1Graph 2) fig1Seed 0 fig1AltLatches2) = 6 := by
  have hne : fig1AltLatches2.Nonempty := ⟨Sum.inl (Sum.inl 0), by simp [fig1AltLatches2_def]⟩
  have hpair : latchPairDiam (fig1Graph 2) fig1AltLatches2 = 2 := by
    rw [fig1AltLatches2_def, latchPairDiam_eq_maxDistToLatches _ (by simp), csSup_image_triple,
      maxDistToLatches_def, csSup_image_triple, maxDistToLatches_def, csSup_image_triple,
      maxDistToLatches_def, csSup_image_triple]
    repeat rw [fig1Graph_two_dist_inl_inl]
    simp
  have hmax : latchMaxEccent (fig1Graph 2) fig1AltLatches2 = 4 := by
    rw [fig1AltLatches2_def, latchMaxEccent_def, csSup_image_triple,
      fig1Graph_two_natEccent_inl_inl 0, fig1Graph_two_natEccent_inl_inl 1,
      fig1Graph_two_natEccent_inl_inl 2, fig1Graph_one_natEccent_inl 0,
      fig1Graph_one_natEccent_inl 1, fig1Graph_one_natEccent_inl 2]; simp
  rw [graphDiam_hookStep (fig1Graph_finite_V 2) (Set.toFinite _)
      (fig1Graph_connected 2) fig1Seed_connected (Set.mem_univ _)
      fig1AltLatches2_sub hne (by rw [fig1Seed_graphDiam, fig1Graph_graphDiam_two]; decide),
    fig1Graph_graphDiam_two, fig1AltLatches2_ncard, hpair, hmax, fig1Seed_natEccent_zero]; decide

/-- Under the alternative step-3 latch selection `fig1AltLatches2`, the diameter of the resulting
step-3 network equals `graphDiam (fig1Graph 2)`. -/
theorem fig1Graph_altStep3_graphDiam_eq :
    graphDiam (hookStep (fig1Graph 2) fig1Seed 0 fig1AltLatches2) = graphDiam (fig1Graph 2) := by
  rw [fig1Graph_altStep3_graphDiam, fig1Graph_graphDiam_two]

end Papers.arxiv_2205_01148
