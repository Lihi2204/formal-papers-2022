/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zequn Lv, Ervin Győri, Zhen He, Nika Salia,
   Casey Tompkins, Xiutao Zhu, "The maximum number of copies of an even cycle in a planar
   graph", arXiv:2205.15810, https://arxiv.org/abs/2205.15810, DOI:
   https://doi.org/10.1016/j.jctb.2024.01.005. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PlanarExtremal.CycleReduction
public import PaperLib.Combinatorics.PlanarExtremal.EdgeWeights
public import PaperLib.Combinatorics.PlanarExtremal.PlanarCopyCount
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2205_15810.EqualityCharacterization
public import Papers.arxiv_2205_15810.ExtremalCycleWeight

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Asymptotic Theorem for Even Cycles in Planar Graphs (`arXiv:2205.15810v1`)

Formalizes Lemma 1 (`\ref{redlemma}`) and Theorem 1 (`\ref{mainconj}`) of Zequn Lv, Ervin Győri,
Zhen He, Nika Salia, Casey Tompkins, and Xiutao Zhu (`arXiv:2205.15810v1`, Sections 1–2):
- `Papers.arxiv_2205_15810.coxMartin_cycle_reduction_planar` and
  `Papers.arxiv_2205_15810.planarMaxCopyCount_cycleGraph_le_cycleWeightSup`: 1-to-1 recalls of
  Cox and Martin's reduction lemma (`\ref{redlemma}`).
- `Papers.arxiv_2205_15810.planarMaxCopyCount_cycleGraph_asymptotic`: two-sided asymptotic bounds
  $(n/k - 2)^k \le \mathrm{ex}_{\mathcal{P}}(n, C_{2k}) \le (1/k^k + \varepsilon) n^k$.
- `Papers.arxiv_2205_15810.tendsto_planarMaxCopyCount_cycleGraph_div_pow`: exact limit
  $\lim_{n \to \infty} \mathrm{ex}_{\mathcal{P}}(n, C_{2k}) / n^k = 1/k^k$.
- `Papers.arxiv_2205_15810.planarMaxCopyCount_cycleGraph_sub_isLittleO`: literal little-$o$
  asymptotic formula $\mathrm{ex}_{\mathcal{P}}(n, C_{2k}) - n^k / k^k = o(n^k)$.
- `Papers.arxiv_2205_15810.isTopologicallyPlanar_copyCount_cycleGraph_le`: uniform upper bound
  $\mathrm{copy}(C_{2k}, G) \le (1/k^k + \varepsilon) n^k$ for every $n$-vertex
  topologically planar graph $G$.
- `Papers.arxiv_2205_15810.exists_nondegenerate_planar_cycle_six` and
  `Papers.arxiv_2205_15810.exists_nondegenerate_cycleWeightMaximizer_three`: unconditional
  non-degenerate joint-hypothesis witnesses.
-/

@[expose] public section

namespace Papers.arxiv_2205_15810

open Filter SimpleGraph
open scoped Topology

section MainAsymptoticTheorem

/-- **Lemma 1 (`\ref{redlemma}` in `arXiv:2205.15810v1`, Cox and Martin)**: for all `k ≥ 3` and
`ε > 0`, every sufficiently large `n`-vertex topologically planar simple graph `G` contains at most
`(cycleWeightSup k + ε) * n ^ k` unlabelled copies of `C_{2k}`. -/
theorem coxMartin_cycle_reduction_planar {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.IsTopologicallyPlanar →
      (G.copyCount (cycleGraph (2 * k)) : ℝ) ≤ (cycleWeightSup k + ε) * (n : ℝ) ^ k :=
  coxMartin_cycle_reduction hk hε

/-- **Lemma 1 (`\ref{redlemma}` in `arXiv:2205.15810v1`, Cox and Martin) — extremal copy form**:
for all `k ≥ 3` and `ε > 0`, for all sufficiently large `n`,
`planarMaxCopyCount n (cycleGraph (2 * k)) ≤ (cycleWeightSup k + ε) * n ^ k`. -/
theorem planarMaxCopyCount_cycleGraph_le_cycleWeightSup {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (planarMaxCopyCount n (cycleGraph (2 * k)) : ℝ) ≤ (cycleWeightSup k + ε) * (n : ℝ) ^ k := by
  filter_upwards [coxMartin_cycle_reduction_planar hk hε] with n hn_ub
  obtain ⟨G, hG_pl, hG_cnt⟩ :=
    exists_isTopologicallyPlanar_copyCount_eq_planarMaxCopyCount n (cycleGraph (2 * k))
  rw [← hG_cnt]
  exact hn_ub (Fin n) G (Fintype.card_fin n) hG_pl

/-- **Theorem 1 (`\ref{mainconj}` in `arXiv:2205.15810v1`) — two-sided asymptotic bounds**:
for every `k ≥ 3` and every `ε > 0`, for all sufficiently large `n`, the maximum number of copies
of `C_{2k}` in an `n`-vertex topologically planar graph satisfies
`(n / k - 2) ^ k ≤ planarMaxCopyCount n (cycleGraph (2 * k)) ≤ (1 / k ^ k + ε) * n ^ k`. -/
theorem planarMaxCopyCount_cycleGraph_asymptotic {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) / (k : ℝ) - 2) ^ k ≤ (planarMaxCopyCount n (cycleGraph (2 * k)) : ℝ) ∧
        (planarMaxCopyCount n (cycleGraph (2 * k)) : ℝ) ≤
          (1 / (k : ℝ) ^ k + ε) * (n : ℝ) ^ k := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hred := coxMartin_cycle_reduction hk hε
  rw [cycleWeightSup_eq_inv_pow hk] at hred
  filter_upwards [hred, eventually_ge_atTop (2 * k)] with n hn_ub hn2k
  have hkn : k ≤ n := by omega
  refine ⟨?_, ?_⟩
  · have hnat := div_pow_le_planarMaxCopyCount_cycleGraph (n := n) hk hkn
    have hreal : (((n - k) / k : ℕ) : ℝ) ^ k ≤ (planarMaxCopyCount n (cycleGraph (2 * k)) : ℝ) := by
      exact_mod_cast hnat
    have hdiv_le : (n : ℝ) / (k : ℝ) - 2 ≤ (((n - k) / k : ℕ) : ℝ) := by
      have hdiv_mod : k * ((n - k) / k) + (n - k) % k = n - k := Nat.div_add_mod (n - k) k
      have hmod_lt : (n - k) % k < k := Nat.mod_lt (n - k) (by omega)
      have hnat_bound : n - k < k * ((n - k) / k) + k := by omega
      have hreal_bound : (n : ℝ) - (k : ℝ) < (k : ℝ) * (((n - k) / k : ℕ) : ℝ) + (k : ℝ) := by
        have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
        have hcast : ((n - k : ℕ) : ℝ) < (k : ℝ) * (((n - k) / k : ℕ) : ℝ) + (k : ℝ) := by
          exact_mod_cast hnat_bound
        linarith
      rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]
      ring_nf at hreal_bound ⊢
      linarith
    have hnonneg_lhs : 0 ≤ (n : ℝ) / (k : ℝ) - 2 := by
      rw [sub_nonneg, le_div_iff₀ hk_pos]
      have : 2 * (k : ℝ) ≤ n := by exact_mod_cast hn2k
      linarith
    exact (pow_le_pow_left₀ hnonneg_lhs hdiv_le k).trans hreal
  · obtain ⟨G, hG_pl, hG_cnt⟩ :=
      exists_isTopologicallyPlanar_copyCount_eq_planarMaxCopyCount n (cycleGraph (2 * k))
    rw [← hG_cnt]
    exact hn_ub (Fin n) G (Fintype.card_fin n) hG_pl

/-- **Theorem 1 (`\ref{mainconj}` in `arXiv:2205.15810v1`) — normalized limit**:
for every `k ≥ 3`,
$\lim_{n \to \infty} \frac{\mathrm{ex}_{\mathcal{P}}(n, C_{2k})}{n^k} = \frac{1}{k^k}$. -/
theorem tendsto_planarMaxCopyCount_cycleGraph_div_pow {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun n : ℕ ↦ (planarMaxCopyCount n (cycleGraph (2 * k)) : ℝ) / (n : ℝ) ^ k)
      atTop (𝓝 (1 / (k : ℝ) ^ k)) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlower :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) / (k : ℝ) - 2) ^ k / (n : ℝ) ^ k)
        atTop (𝓝 (1 / (k : ℝ) ^ k)) := by
    have h_inv : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h_base : Tendsto (fun n : ℕ ↦ (1 / (k : ℝ) - (2 : ℝ) / (n : ℝ)) ^ k)
        atTop (𝓝 (1 / (k : ℝ) ^ k)) := by
      have h1 := ((tendsto_const_nhds (x := 1 / (k : ℝ))).sub h_inv).pow k
      simpa [one_div_pow] using h1
    refine h_base.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [← div_pow]
    congr 1
    field_simp [hk_pos.ne', hn_pos.ne']
  rw [Metric.tendsto_atTop] at hlower ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hlower (ε / 2) (by positivity)
  have hasymp := planarMaxCopyCount_cycleGraph_asymptotic hk (show 0 < ε / 2 by positivity)
  rw [eventually_atTop] at hasymp
  obtain ⟨N₂, hN₂⟩ := hasymp
  refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨hlb, hub⟩ := hN₂ n hnN₂
  have hdist₁ := hN₁ n hnN₁
  rw [Real.dist_eq, abs_lt] at hdist₁ ⊢
  have hdiv_lb : ((n : ℝ) / (k : ℝ) - 2) ^ k / (n : ℝ) ^ k ≤
      (planarMaxCopyCount n (cycleGraph (2 * k)) : ℝ) / (n : ℝ) ^ k :=
    div_le_div_of_nonneg_right hlb (by positivity)
  have hdiv_ub : (planarMaxCopyCount n (cycleGraph (2 * k)) : ℝ) / (n : ℝ) ^ k ≤
      1 / (k : ℝ) ^ k + ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    exact hub
  constructor <;> linarith

/-- **Theorem 1 (`\ref{mainconj}` in `arXiv:2205.15810v1`) — little-$o$ asymptotic**:
for every `k ≥ 3`,
$\mathrm{ex}_{\mathcal{P}}(n, C_{2k}) - \frac{n^k}{k^k} = o(n^k)$ as $n \to \infty$. -/
theorem planarMaxCopyCount_cycleGraph_sub_isLittleO {k : ℕ} (hk : 3 ≤ k) :
    (fun n : ℕ ↦ (planarMaxCopyCount n (cycleGraph (2 * k)) : ℝ) - (n : ℝ) ^ k / (k : ℝ) ^ k)
      =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ k := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have htend := (Metric.tendsto_atTop.mp (tendsto_planarMaxCopyCount_cycleGraph_div_pow hk)) c hc
  obtain ⟨N, hN⟩ := htend
  refine eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ k := by positivity
  have hdist := hN n hnN
  rw [Real.dist_eq] at hdist
  have hdiff :
      (planarMaxCopyCount n (cycleGraph (2 * k)) : ℝ) - (n : ℝ) ^ k / (k : ℝ) ^ k =
        ((planarMaxCopyCount n (cycleGraph (2 * k)) : ℝ) / (n : ℝ) ^ k - 1 / (k : ℝ) ^ k) *
          (n : ℝ) ^ k := by
    field_simp [hn_pow_pos.ne']
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff, abs_mul, abs_of_pos hn_pow_pos]
  exact mul_le_mul_of_nonneg_right hdist.le hn_pow_pos.le

/-- **Theorem 1 (`\ref{mainconj}` in `arXiv:2205.15810v1`) — uniform planar graph bound**:
for every `k ≥ 3` and every `ε > 0`, for all sufficiently large `n`, every `n`-vertex
topologically planar simple graph `G` contains at most `(1 / k ^ k + ε) * n ^ k` unlabelled
copies of `C_{2k}`. -/
theorem isTopologicallyPlanar_copyCount_cycleGraph_le {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.IsTopologicallyPlanar →
      (G.copyCount (cycleGraph (2 * k)) : ℝ) ≤ (1 / (k : ℝ) ^ k + ε) * (n : ℝ) ^ k := by
  have hred := coxMartin_cycle_reduction hk hε
  rwa [cycleWeightSup_eq_inv_pow hk] at hred

/-- Unconditional non-degenerate planar witness for `k = 3`: there exists a topologically planar
graph on `6` vertices containing at least one unlabelled copy of `C_6`. -/
theorem exists_nondegenerate_planar_cycle_six :
    ∃ G : SimpleGraph (Fin 6), G.IsTopologicallyPlanar ∧ 1 ≤ G.copyCount (cycleGraph 6) := by
  obtain ⟨G, hG_pl, hG_cnt⟩ :=
    exists_isTopologicallyPlanar_copyCount_eq_planarMaxCopyCount 6 (cycleGraph 6)
  refine ⟨G, hG_pl, ?_⟩
  rw [hG_cnt]
  exact one_le_planarMaxCopyCount_six_cycleGraph_six

/-- Unconditional non-degenerate witness for the extremal cycle-weight maximizer predicates:
the uniform `1 / 3` weighting on `K_3` is a `3`-cycle maximizer achieving `1 / 27 > 0` with
distinct positive-weight non-diagonal edges. -/
theorem exists_nondegenerate_cycleWeightMaximizer_three :
    ∃ (w : Sym2 (Fin 3) → ℝ) (e₁ e₂ : Sym2 (Fin 3)),
      IsCycleWeightMaximizer 3 3 w ∧
      0 < weightedCopySum (⊤ : SimpleGraph (Fin 3)) w (cycleGraph 3) ∧
      ¬e₁.IsDiag ∧ ¬e₂.IsDiag ∧ e₁ ≠ e₂ ∧ 0 < w e₁ ∧ 0 < w e₂ ∧
      weightedCopySum (⊤ : SimpleGraph (Fin 3)) w (cycleGraph 3) = 1 / (3 : ℝ) ^ 3 := by
  let w : Sym2 (Fin 3) → ℝ := fun _ ↦ 1 / (3 : ℝ)
  have hE3 : (⊤ : SimpleGraph (Fin 3)).edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by decide
  have hw_prob : IsProbabilityEdgeWeight (⊤ : SimpleGraph (Fin 3)) w := by
    refine ⟨fun _ _ ↦ by dsimp [w]; positivity, ?_⟩
    rw [totalEdgeWeight_eq_sum_edgeFinset, hE3,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp [w]
    norm_num
  let iso : cycleGraph 3 ≃g (⊤ : (⊤ : SimpleGraph (Fin 3)).Subgraph).coe :=
    { toFun := fun i ↦ ⟨i, trivial⟩
      invFun := fun i ↦ i.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := by
        intro a b
        fin_cases a <;> fin_cases b <;>
          simp only [Subgraph.coe_adj, Subgraph.top_adj, top_adj] <;> decide }
  have hw_eq : weightedCopySum (⊤ : SimpleGraph (Fin 3)) w (cycleGraph 3) = 1 / (3 : ℝ) ^ 3 := by
    have hinv : (1 : ℝ) / ((3 : ℕ) : ℝ) ^ 3 = 1 / (3 : ℝ) ^ 3 := by norm_num
    rw [← hinv, weightedCopySum_cycleGraph_eq_inv_pow_iff (by omega : 3 ≤ 3) hw_prob]
    refine ⟨⊤, ⟨iso⟩, fun _ _ ↦ rfl, fun e he hnot ↦ ?_⟩
    exact False.elim (hnot (by simpa [Subgraph.edgeSet_top] using he))
  have hw_max : IsCycleWeightMaximizer 3 3 w :=
    ⟨hw_prob, fun w' hw' ↦ by
      rw [hw_eq]
      exact (weightedCopySum_cycleGraph_le_inv_pow (by omega : 3 ≤ 3) hw').trans_eq (by norm_num)⟩
  refine ⟨w, s(0, 1), s(1, 2), hw_max, ?_, by decide, by decide, by decide, ?_, ?_, hw_eq⟩
  · rw [hw_eq]; positivity
  · dsimp [w]; norm_num
  · dsimp [w]; norm_num

end MainAsymptoticTheorem

end Papers.arxiv_2205_15810
