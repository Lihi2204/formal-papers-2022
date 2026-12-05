module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Gokce Dogan, Martina Cardone,
   Christina Fragouli, "Proactive Resilient Transmission and Scheduling Mechanisms for mmWave
   Networks", arXiv:2211.09307 (v1), https://arxiv.org/abs/2211.09307. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09307.OverlappingAndExamples

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Remark 6: Unbounded Overlapping-Path Gain via Capacity Scaling

Proves the headline claims of Remark 6 (`bare_jrnl_new_sample4.tex:364-368`, `arXiv:2211.09307v1`):
both the worst-case and average-case additive gains of overlapping-path schedules over all
edge-disjoint feasible schedules can be made arbitrarily large by uniform capacity scaling
(`scaleCapNet`) of the Fig. 5 network.
-/

public section

namespace Papers.arxiv_2211_09307

open scoped Papers.arxiv_2211_09307

universe u

/-- Capacity-scaled FD 1-2-1 network multiplying every link capacity of `G` by `α > 0`. -/
@[expose] noncomputable def scaleCapNet {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (α : ℝ) (hα : 0 < α) : FD121Network Q where
  cap {_ _} e := α * G.cap e
  cap_pos {_ _} e := mul_pos hα (G.cap_pos e)
  blockProb {_ _} e := G.blockProb e
  blockProb_nonneg {_ _} e := G.blockProb_nonneg e
  blockProb_le_one {_ _} e := G.blockProb_le_one e

private theorem pathCap_scaleCapNet {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) {α : ℝ} (hα : 0 < α) (p : SimplePath Q) :
    pathCap (scaleCapNet G α hα) p = α * pathCap G p := by
  refine le_antisymm ?_ ((le_pathCap_iff _ p).2 fun a ha ↦
    mul_le_mul_of_nonneg_left (pathCap_le_cap G p ha) hα.le)
  have hle : pathCap (scaleCapNet G α hα) p / α ≤ pathCap G p :=
    (le_pathCap_iff G p).2 fun a ha ↦ (div_le_iff₀ hα).2 (by
      have h : pathCap (scaleCapNet G α hα) p ≤ α * G.cap a.2.2 :=
        pathCap_le_cap (scaleCapNet G α hα) p ha
      linarith)
  exact (div_le_iff₀ hα).1 hle |> fun h ↦ by linarith

private theorem isFeasibleSchedule_scaleCapNet_iff {N : ℕ}
    {Q : Fin (N + 2) → Fin (N + 2) → Type u} [∀ u v, Finite (Q u v)]
    (G : FD121Network Q) {α : ℝ} (hα : 0 < α) (x : SimplePath Q → ℝ) :
    IsFeasibleSchedule (scaleCapNet G α hα) x ↔ IsFeasibleSchedule G x := by
  have htx : ∀ i p, txCoeff (scaleCapNet G α hα) i p = txCoeff G i p := fun i p ↦ by
    rw [txCoeff_def, txCoeff_def, pathCap_scaleCapNet]
    simp only [scaleCapNet, mul_div_mul_left _ _ hα.ne']
  have hrx : ∀ i p, rxCoeff (scaleCapNet G α hα) i p = rxCoeff G i p := fun i p ↦ by
    rw [rxCoeff_def, rxCoeff_def, pathCap_scaleCapNet]
    simp only [scaleCapNet, mul_div_mul_left _ _ hα.ne']
  simp only [isFeasibleSchedule_iff, htx, hrx]

private theorem worstCaseRateObj_scaleCapNet {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    [∀ u v, Finite (Q u v)] (G : FD121Network Q) {α : ℝ} (hα : 0 < α) (k : ℕ)
    (x : SimplePath Q → ℝ) :
    worstCaseRateObj (scaleCapNet G α hα) k x = α * worstCaseRateObj G k x := by
  have hun : ∀ a : Finset (Edge Q),
      unblockedRate (scaleCapNet G α hα) a x = α * unblockedRate G a x := fun a ↦ by
    simp only [unblockedRate_def, pathCap_scaleCapNet, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [worstCaseRateObj_def, worstCaseRateObj_def]
  split_ifs with hne
  · refine le_antisymm ?_ (Finset.le_inf' _ _ fun a ha ↦ by
      rw [hun]; exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ ha) hα.le)
    obtain ⟨a, ha, hEq⟩ := Finset.exists_mem_eq_inf' hne (fun a ↦ unblockedRate G a x)
    rw [hEq, ← hun]; exact Finset.inf'_le _ ha
  · ring

private theorem avgRateObj_scaleCapNet {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    [∀ u v, Finite (Q u v)] (G : FD121Network Q) {α : ℝ} (hα : 0 < α) (x : SimplePath Q → ℝ) :
    avgRateObj (scaleCapNet G α hα) x = α * avgRateObj G x := by
  rw [avgRateObj_def, avgRateObj_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [pathCap_scaleCapNet, pathSuccessProb_def, pathSuccessProb_def]
  dsimp only [scaleCapNet]
  ring

/-- Remark 6 (arbitrarily large worst-case overlapping gain): for every `B : ℝ`, there exists an
FD 1-2-1 network on `fig5Q` whose optimal worst-case packet rate (`k_ℓ = 1`) exceeds every
edge-disjoint feasible schedule by at least `B`. -/
theorem remark6_worstCase_gain_unbounded (B : ℝ) :
    ∃ (G : FD121Network fig5Q) (x : SimplePath fig5Q → ℝ),
      IsOptimalWorstCaseRate G 1 x ∧
      ¬ IsEdgeDisjointSchedule x ∧
      ∀ y, IsFeasibleSchedule G y → IsEdgeDisjointSchedule y →
        B ≤ worstCaseRateObj G 1 x - worstCaseRateObj G 1 y := by
  let α : ℝ := max (5 * B) 1
  have hα : 0 < α := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨scaleCapNet fig5WorstNet α hα, fig5WorstOptSched, ?_,
    not_isEdgeDisjointSchedule_fig5WorstOptSched, fun y hy hed ↦ ?_⟩
  · refine ⟨(isFeasibleSchedule_scaleCapNet_iff fig5WorstNet hα _).2
      isFeasibleSchedule_fig5WorstOptSched, fun y hy ↦ ?_⟩
    rw [worstCaseRateObj_scaleCapNet, worstCaseRateObj_scaleCapNet]
    exact mul_le_mul_of_nonneg_left
      (isOptimalWorstCaseRate_fig5WorstOptSched.2 y
        ((isFeasibleSchedule_scaleCapNet_iff fig5WorstNet hα _).1 hy)) hα.le
  · rw [worstCaseRateObj_scaleCapNet, worstCaseRateObj_scaleCapNet,
      worstCaseRateObj_fig5WorstOptSched]
    have hy1 := worstCaseRateObj_fig5WorstNet_le_one_of_edgeDisjoint
      ((isFeasibleSchedule_scaleCapNet_iff fig5WorstNet hα _).1 hy) hed
    have hαB : 5 * B ≤ α := le_max_left _ _
    nlinarith

/-- Remark 6 (arbitrarily large average-case overlapping gain): for every `B : ℝ`, there exists an
FD 1-2-1 network on `fig5Q` whose optimal average packet rate exceeds every edge-disjoint feasible
schedule by at least `B`. -/
theorem remark6_avgCase_gain_unbounded (B : ℝ) :
    ∃ (G : FD121Network fig5Q) (x : SimplePath fig5Q → ℝ),
      IsOptimalAvgRate G x ∧
      ¬ IsEdgeDisjointSchedule x ∧
      ∀ y, IsFeasibleSchedule G y → IsEdgeDisjointSchedule y →
        B ≤ avgRateObj G x - avgRateObj G y := by
  let α : ℝ := max (16 * B) 1
  have hα : 0 < α := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨scaleCapNet fig5AvgNet α hα, fig5AvgOptSched, ?_,
    not_isEdgeDisjointSchedule_fig5AvgOptSched, fun y hy hed ↦ ?_⟩
  · refine ⟨(isFeasibleSchedule_scaleCapNet_iff fig5AvgNet hα _).2
      isFeasibleSchedule_fig5AvgOptSched, fun y hy ↦ ?_⟩
    rw [avgRateObj_scaleCapNet, avgRateObj_scaleCapNet]
    exact mul_le_mul_of_nonneg_left
      (isOptimalAvgRate_fig5AvgOptSched.2 y
        ((isFeasibleSchedule_scaleCapNet_iff fig5AvgNet hα _).1 hy)) hα.le
  · rw [avgRateObj_scaleCapNet, avgRateObj_scaleCapNet, avgRateObj_fig5AvgOptSched]
    have hy1 := avgRateObj_fig5AvgNet_le_of_edgeDisjoint
      ((isFeasibleSchedule_scaleCapNet_iff fig5AvgNet hα _).1 hy) hed
    have hαB : 16 * B ≤ α := le_max_left _ _
    nlinarith

end Papers.arxiv_2211_09307
