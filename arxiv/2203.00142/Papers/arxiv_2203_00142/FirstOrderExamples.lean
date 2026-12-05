module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuchen Li, Hansol Park, "Mean field
   Kuramoto models on graphs", arXiv:2203.00142v1, https://arxiv.org/abs/2203.00142. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00142.FirstOrderGraph
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# General-Graph First-Order Kuramoto Counterexamples and Structural Examples

Formalization of the square-graph `C_4` bipolar counterexample to `\eqref{F-15}` (Section 3.2,
lines 648–679) and the six-vertex structural graph examples in Section 5.2 (Examples 5.1–5.3,
Figures 4–6) of `arXiv:2203.00142v1` (*Mean field Kuramoto models on graphs* by Wuchen Li and
Hansol Park) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_00142.c4_bipolar_convergence`,
  `Papers.arxiv_2203_00142.c4_bipolar_nonvacuity`: `C_4` bipolar convergence to
  `(ρ_A^∞, 0, ρ_C^∞, 0)` disproving `\eqref{F-15}` on non-complete graphs and global
  existence witness.
* `Papers.arxiv_2203_00142.ribbonGraph`,
  `Papers.arxiv_2203_00142.ribbonGraph_adj_iff`,
  `Papers.arxiv_2203_00142.pathGraph_six_eq_cycleGraph_deleteEdge`: six-vertex ribbon graph
  (Figure 6) and deletion characterization of `pathGraph 6` from `cycleGraph 6` (Figure 5).
* `Papers.arxiv_2203_00142.e4_1_equilibrium`,
  `Papers.arxiv_2203_00142.e4_2_equilibrium`,
  `Papers.arxiv_2203_00142.e4_3_equilibrium`: equilibrium verification and non-adjacent support
  structure for Examples 5.1–5.3.
* `Papers.arxiv_2203_00142.e4_1_cycle6_symmetry_and_deriv0`,
  `Papers.arxiv_2203_00142.e4_2_path6_deriv0`,
  `Papers.arxiv_2203_00142.e4_3_ribbon_deriv0`,
  `Papers.arxiv_2203_00142.section52_examples_nonvacuity`: reflection symmetry on
  `cycleGraph 6`, initial velocities at `t = 0`, and global ODE existence witnesses for
  Examples 5.1–5.3.
-/

public section

namespace Papers.arxiv_2203_00142

open Set Filter Topology ProbabilityTheory
open scoped BigOperators

private lemma min_lip_sub {x y z : ℝ} : |min x z - min y z| ≤ |x - y| := by
  have hnn : 0 ≤ |x - y| := abs_nonneg _
  rw [abs_sub_le_iff]
  constructor
  · have := le_abs_self (x - y)
    rcases le_total x z with hxz | hzx <;> rcases le_total y z with hyz | hzy <;>
      simp only [min_eq_left, min_eq_right, *] <;> linarith
  · have := neg_le_abs (x - y)
    rcases le_total x z with hxz | hzx <;> rcases le_total y z with hyz | hzy <;>
      simp only [min_eq_left, min_eq_right, *] <;> linarith

private lemma min_mul_sub_lip {x y z : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    |min x z * (x - z) - min y z * (y - z)| ≤ 2 * |x - y| := by
  have h1 : min x z * (x - z) - min y z * (y - z) =
      min x z * (x - y) + (min x z - min y z) * (y - z) := by ring
  rw [h1]
  have hm : |min x z| ≤ 1 := by
    rw [abs_of_nonneg (le_min hx hz)]; exact (min_le_left x z).trans hx1
  have hyz : |y - z| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc |min x z * (x - y) + (min x z - min y z) * (y - z)|
      ≤ |min x z * (x - y)| + |(min x z - min y z) * (y - z)| := abs_add_le _ _
    _ = |min x z| * |x - y| + |min x z - min y z| * |y - z| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |x - y| + |x - y| * 1 :=
        add_le_add (mul_le_mul_of_nonneg_right hm (abs_nonneg _))
          (mul_le_mul min_lip_sub hyz (abs_nonneg _) (abs_nonneg _))
    _ = 2 * |x - y| := by ring

section C4BipolarCounterexample

private lemma c4_neighborFinset_0 :
    (SimpleGraph.cycleGraph 4).neighborFinset 0 = {3, 1} := by
  ext x; fin_cases x <;> decide

private lemma c4_neighborFinset_1 :
    (SimpleGraph.cycleGraph 4).neighborFinset 1 = {0, 2} := by
  ext x; fin_cases x <;> decide

private lemma c4_neighborFinset_2 :
    (SimpleGraph.cycleGraph 4).neighborFinset 2 = {1, 3} := by
  ext x; fin_cases x <;> decide

private lemma c4_neighborFinset_3 :
    (SimpleGraph.cycleGraph 4).neighborFinset 3 = {2, 0} := by
  ext x; fin_cases x <;> decide

/-- `C_4` bipolar convergence counterexample to `\eqref{F-15}` (L648–679):
on `SimpleGraph.cycleGraph 4` (`A = 0, B = 1, C = 2, D = 3`) with `κ > 0`, `θ = minPowWeight 1`,
and `ρ 0 = ![0.6, 0.1, 0.2, 0.1]`:
1. Symmetry `ρ t 1 = ρ t 3` holds for all `t ≥ 0`.
2. `0 < ρ t 1 ≤ 0.1`, `0.6 ≤ ρ t 0`, and `0.2 ≤ ρ t 2` for all `t ≥ 0`, with `ρ · 0` and `ρ · 2`
   strictly increasing and `ρ · 1`, `ρ · 3` strictly decreasing on `[0, ∞)`.
3. `ρ` converges to a bipolar equilibrium `(ρ_inf 0, 0, ρ_inf 2, 0)` with `0.6 < ρ_inf 0`,
   `0.2 < ρ_inf 2`, and `ρ_inf 0 + ρ_inf 2 = 1`, hence `ρ` does not converge to any Dirac
   consensus `Pi.single i 1`. -/
theorem c4_bipolar_convergence {κ : ℝ} (hκ : 0 < κ) {ρ : ℝ → Fin 4 → ℝ}
    (hsol : SolvesGraphFirstOrder (SimpleGraph.cycleGraph 4) κ (minPowWeight 1) ρ)
    (hinit : ρ 0 = ![0.6, 0.1, 0.2, 0.1]) :
    (∀ t ≥ 0, ρ t 1 = ρ t 3) ∧
      (∀ t ≥ 0, 0 < ρ t 1 ∧ ρ t 1 ≤ 0.1 ∧ 0.6 ≤ ρ t 0 ∧ 0.2 ≤ ρ t 2) ∧
      StrictMonoOn (fun t ↦ ρ t 0) (Ici 0) ∧
      StrictMonoOn (fun t ↦ ρ t 2) (Ici 0) ∧
      StrictAntiOn (fun t ↦ ρ t 1) (Ici 0) ∧
      (∃ ρ_inf : Fin 4 → ℝ, ρ_inf ∈ graphEquilibriumSet (SimpleGraph.cycleGraph 4) ∧
        Tendsto ρ atTop (𝓝 ρ_inf) ∧
        0.6 < ρ_inf 0 ∧ 0.2 < ρ_inf 2 ∧ ρ_inf 1 = 0 ∧ ρ_inf 3 = 0 ∧
        ρ_inf 0 + ρ_inf 2 = 1) ∧
      (∀ i : Fin 4, ¬ Tendsto ρ atTop (𝓝 (Pi.single i (1 : ℝ)))) := by
  have hθ := isMinIncreasingWeight_min.toIsEdgeWeight
  have hsym13 : ∀ t ≥ 0, ρ t 1 = ρ t 3 := by
    intro T hT
    let g : ℝ → ℝ := fun t ↦ ρ t 1 - ρ t 3
    let g' : ℝ → ℝ := fun t ↦
      κ * ∑ l ∈ (SimpleGraph.cycleGraph 4).neighborFinset 1,
          minPowWeight 1 (ρ t 1) (ρ t l) * (ρ t 1 - ρ t l) -
        κ * ∑ l ∈ (SimpleGraph.cycleGraph 4).neighborFinset 3,
          minPowWeight 1 (ρ t 3) (ρ t l) * (ρ t 3 - ρ t l)
    have hg_deriv : ∀ t ≥ 0, HasDerivAt g (g' t) t :=
      fun t ht ↦ (hsol.deriv t ht 1).sub (hsol.deriv t ht 3)
    have hg_cont : ContinuousOn g (Icc 0 T) :=
      fun t ht ↦ (hg_deriv t ht.1).continuousAt.continuousWithinAt
    have hbd : ∀ t ∈ Ico 0 T, ‖g' t‖ ≤ (6 * κ) * ‖g t‖ := by
      intro t ht
      have hprob := hsol.prob t ht.1
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      dsimp [g', g]
      rw [c4_neighborFinset_1, c4_neighborFinset_3,
        Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2),
        Finset.sum_pair (by decide : (2 : Fin 4) ≠ 0),
        add_comm (minPowWeight 1 (ρ t 3) (ρ t 2) * _)]
      simp only [minPowWeight_one_of_nonneg (hprob.nonneg _) (hprob.nonneg _)]
      have hdiff0 := min_mul_sub_lip (hprob.nonneg 1) (hprob.le_one 1)
        (hprob.nonneg 3) (hprob.le_one 3) (hprob.nonneg 0) (hprob.le_one 0)
      have hdiff2 := min_mul_sub_lip (hprob.nonneg 1) (hprob.le_one 1)
        (hprob.nonneg 3) (hprob.le_one 3) (hprob.nonneg 2) (hprob.le_one 2)
      have hrew : κ * (min (ρ t 1) (ρ t 0) * (ρ t 1 - ρ t 0) +
            min (ρ t 1) (ρ t 2) * (ρ t 1 - ρ t 2)) -
          κ * (min (ρ t 3) (ρ t 0) * (ρ t 3 - ρ t 0) +
            min (ρ t 3) (ρ t 2) * (ρ t 3 - ρ t 2)) =
          κ * ((min (ρ t 1) (ρ t 0) * (ρ t 1 - ρ t 0) -
              min (ρ t 3) (ρ t 0) * (ρ t 3 - ρ t 0)) +
            (min (ρ t 1) (ρ t 2) * (ρ t 1 - ρ t 2) -
              min (ρ t 3) (ρ t 2) * (ρ t 3 - ρ t 2))) := by ring
      rw [hrew, abs_mul, abs_of_pos hκ]
      calc κ * |(min (ρ t 1) (ρ t 0) * (ρ t 1 - ρ t 0) -
              min (ρ t 3) (ρ t 0) * (ρ t 3 - ρ t 0)) +
            (min (ρ t 1) (ρ t 2) * (ρ t 1 - ρ t 2) -
              min (ρ t 3) (ρ t 2) * (ρ t 3 - ρ t 2))|
          ≤ κ * (|min (ρ t 1) (ρ t 0) * (ρ t 1 - ρ t 0) -
                min (ρ t 3) (ρ t 0) * (ρ t 3 - ρ t 0)| +
              |min (ρ t 1) (ρ t 2) * (ρ t 1 - ρ t 2) -
                min (ρ t 3) (ρ t 2) * (ρ t 3 - ρ t 2)|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) hκ.le
        _ ≤ κ * (2 * |ρ t 1 - ρ t 3| + 2 * |ρ t 1 - ρ t 3|) :=
            mul_le_mul_of_nonneg_left (add_le_add hdiff0 hdiff2) hκ.le
        _ = (4 * κ) * |ρ t 1 - ρ t 3| := by ring
        _ ≤ (6 * κ) * |ρ t 1 - ρ t 3| := by gcongr; norm_num
    have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 6 * κ)
      (a := 0) (b := T) hg_cont (fun t ht ↦ (hg_deriv t ht.1).hasDerivWithinAt)
      (by simp [g, hinit]) hbd T ⟨hT, le_rfl⟩
    exact sub_eq_zero.mp hzero
  have hderiv0 : ∀ t ≥ 0, HasDerivAt (fun s ↦ ρ s 0)
      (2 * κ * min (ρ t 0) (ρ t 1) * (ρ t 0 - ρ t 1)) t := fun t ht ↦ by
    have hprob := hsol.prob t ht
    refine (hsol.deriv t ht 0).congr_deriv ?_
    rw [c4_neighborFinset_0, Finset.sum_pair (by decide : (3 : Fin 4) ≠ 1), ← hsym13 t ht]
    simp only [minPowWeight_one_of_nonneg (hprob.nonneg _) (hprob.nonneg _)]
    ring
  have hderiv2 : ∀ t ≥ 0, HasDerivAt (fun s ↦ ρ s 2)
      (2 * κ * min (ρ t 2) (ρ t 1) * (ρ t 2 - ρ t 1)) t := fun t ht ↦ by
    have hprob := hsol.prob t ht
    refine (hsol.deriv t ht 2).congr_deriv ?_
    rw [c4_neighborFinset_2, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3), ← hsym13 t ht]
    simp only [minPowWeight_one_of_nonneg (hprob.nonneg _) (hprob.nonneg _)]
    ring
  have hderiv1 : ∀ t ≥ 0, HasDerivAt (fun s ↦ ρ s 1)
      (κ * (min (ρ t 1) (ρ t 0) * (ρ t 1 - ρ t 0) +
        min (ρ t 1) (ρ t 2) * (ρ t 1 - ρ t 2))) t := fun t ht ↦ by
    have hprob := hsol.prob t ht
    refine (hsol.deriv t ht 1).congr_deriv ?_
    rw [c4_neighborFinset_1, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2)]
    simp only [minPowWeight_one_of_nonneg (hprob.nonneg _) (hprob.nonneg _)]
  have hord : ∀ t ≥ 0, ρ t 1 < ρ t 0 ∧ ρ t 1 < ρ t 2 := by
    intro T hT
    by_contra hnot
    let S : Set ℝ := {t ∈ Icc 0 T | ρ t 0 ≤ ρ t 1 ∨ ρ t 2 ≤ ρ t 1}
    have hcont0 : ContinuousOn (fun t ↦ ρ t 0) (Icc 0 T) :=
      fun t ht ↦ (hsol.deriv t ht.1 0).continuousAt.continuousWithinAt
    have hcont1 : ContinuousOn (fun t ↦ ρ t 1) (Icc 0 T) :=
      fun t ht ↦ (hsol.deriv t ht.1 1).continuousAt.continuousWithinAt
    have hcont2 : ContinuousOn (fun t ↦ ρ t 2) (Icc 0 T) :=
      fun t ht ↦ (hsol.deriv t ht.1 2).continuousAt.continuousWithinAt
    let fmin : ℝ → ℝ := fun t ↦ min (ρ t 0 - ρ t 1) (ρ t 2 - ρ t 1)
    have hfmin_cont : ContinuousOn fmin (Icc 0 T) :=
      ContinuousOn.inf (fun t ht ↦ (hcont0 t ht).sub (hcont1 t ht))
        (fun t ht ↦ (hcont2 t ht).sub (hcont1 t ht))
    have hS_eq : S = {t ∈ Icc 0 T | fmin t ≤ 0} := by
      ext t; simp [S, fmin, min_le_iff]; tauto
    have hS_closed : IsClosed S := by
      rw [hS_eq]
      exact hfmin_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_ne : S.Nonempty := ⟨T, ⟨hT, le_rfl⟩, not_and_or.mp hnot |>.imp not_lt.mp not_lt.mp⟩
    let t₀ : ℝ := sInf S
    have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne ⟨0, fun _ ht ↦ ht.1.1⟩
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦ by
      have h0_mem := ht₀_mem.2
      rw [← h0, hinit] at h0_mem
      norm_num at h0_mem
    have hbefore : ∀ s ∈ Ico 0 t₀, ρ s 1 < ρ s 0 ∧ ρ s 1 < ρ s 2 := fun s hs ↦ by
      by_contra hbad
      have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans ht₀_mem.1.2⟩,
        not_and_or.mp hbad |>.imp not_lt.mp not_lt.mp⟩
      exact (not_le_of_gt hs.2) (csInf_le ⟨0, fun _ ht ↦ ht.1.1⟩ hsS)
    have hmono0_Icc : MonotoneOn (fun s ↦ ρ s 0) (Icc 0 t₀) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t₀)
        (fun s hs ↦ (hderiv0 s hs.1).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hderiv0 s (interior_subset hs).1).hasDerivWithinAt)
        (fun s hs ↦ by
          have hsoo : s ∈ Ioo 0 t₀ := by rwa [interior_Icc] at hs
          have hsIco : s ∈ Ico 0 t₀ := ⟨hsoo.1.le, hsoo.2⟩
          have hprob := hsol.prob s hsIco.1
          have hlt0 := (hbefore s hsIco).1
          exact mul_nonneg (mul_nonneg (by positivity)
            (le_min (hprob.nonneg 0) (hprob.nonneg 1))) (sub_nonneg.mpr hlt0.le))
    have hmono2_Icc : MonotoneOn (fun s ↦ ρ s 2) (Icc 0 t₀) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t₀)
        (fun s hs ↦ (hderiv2 s hs.1).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hderiv2 s (interior_subset hs).1).hasDerivWithinAt)
        (fun s hs ↦ by
          have hsoo : s ∈ Ioo 0 t₀ := by rwa [interior_Icc] at hs
          have hsIco : s ∈ Ico 0 t₀ := ⟨hsoo.1.le, hsoo.2⟩
          have hprob := hsol.prob s hsIco.1
          have hlt2 := (hbefore s hsIco).2
          exact mul_nonneg (mul_nonneg (by positivity)
            (le_min (hprob.nonneg 2) (hprob.nonneg 1))) (sub_nonneg.mpr hlt2.le))
    have hanti1_Icc : AntitoneOn (fun s ↦ ρ s 1) (Icc 0 t₀) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t₀)
        (fun s hs ↦ (hderiv1 s hs.1).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hderiv1 s (interior_subset hs).1).hasDerivWithinAt)
        (fun s hs ↦ by
          have hsoo : s ∈ Ioo 0 t₀ := by rwa [interior_Icc] at hs
          have hsIco : s ∈ Ico 0 t₀ := ⟨hsoo.1.le, hsoo.2⟩
          have hprob := hsol.prob s hsIco.1
          have hord_s := hbefore s hsIco
          have h1 : min (ρ s 1) (ρ s 0) * (ρ s 1 - ρ s 0) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_min (hprob.nonneg 1) (hprob.nonneg 0))
              (sub_nonpos.mpr hord_s.1.le)
          have h2 : min (ρ s 1) (ρ s 2) * (ρ s 1 - ρ s 2) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_min (hprob.nonneg 1) (hprob.nonneg 2))
              (sub_nonpos.mpr hord_s.2.le)
          exact mul_nonpos_of_nonneg_of_nonpos hκ.le (add_nonpos h1 h2))
    have h0_ge : 0.6 ≤ ρ t₀ 0 := by
      have := hmono0_Icc ⟨le_rfl, ht₀_pos.le⟩ ⟨ht₀_pos.le, le_rfl⟩ ht₀_pos.le
      dsimp only at this; rw [hinit] at this; exact this
    have h2_ge : 0.2 ≤ ρ t₀ 2 := by
      have := hmono2_Icc ⟨le_rfl, ht₀_pos.le⟩ ⟨ht₀_pos.le, le_rfl⟩ ht₀_pos.le
      dsimp only at this; rw [hinit] at this; exact this
    have h1_le : ρ t₀ 1 ≤ 0.1 := by
      have := hanti1_Icc ⟨le_rfl, ht₀_pos.le⟩ ⟨ht₀_pos.le, le_rfl⟩ ht₀_pos.le
      dsimp only at this; rw [hinit] at this; exact this
    rcases ht₀_mem.2 with hbad0 | hbad2 <;> linarith
  have hpos1 : ∀ t ≥ 0, 0 < ρ t 1 := fun T hT ↦ by
    let h : ℝ → ℝ := fun s ↦ Real.exp (2 * κ * s) * ρ s 1
    have hh_deriv : ∀ s ≥ 0, HasDerivAt h (Real.exp (2 * κ * s) *
        (2 * κ * ρ s 1 + κ * (min (ρ s 1) (ρ s 0) * (ρ s 1 - ρ s 0) +
          min (ρ s 1) (ρ s 2) * (ρ s 1 - ρ s 2)))) s := fun s hs ↦ by
      have hexp : HasDerivAt (fun u ↦ Real.exp (2 * κ * u))
          (2 * κ * Real.exp (2 * κ * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (2 * κ)).exp
      exact (hexp.mul (hderiv1 s hs)).congr_deriv (by ring)
    have hh_mono : MonotoneOn h (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s hs ↦ (hh_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hh_deriv s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ by
        have hhs := interior_subset hs
        have hprob := hsol.prob s hhs
        have hord_s := hord s hhs
        have h10 : ρ s 1 - ρ s 0 ≥ -1 := by linarith [hprob.nonneg 1, hprob.le_one 0]
        have h12 : ρ s 1 - ρ s 2 ≥ -1 := by linarith [hprob.nonneg 1, hprob.le_one 2]
        rw [min_eq_left hord_s.1.le, min_eq_left hord_s.2.le]
        have hfac : 0 ≤ 2 * ρ s 1 + (ρ s 1 * (ρ s 1 - ρ s 0) + ρ s 1 * (ρ s 1 - ρ s 2)) := by
          nlinarith [hprob.nonneg 1]
        have heq : 2 * κ * ρ s 1 + κ * (ρ s 1 * (ρ s 1 - ρ s 0) + ρ s 1 * (ρ s 1 - ρ s 2)) =
            κ * (2 * ρ s 1 + (ρ s 1 * (ρ s 1 - ρ s 0) + ρ s 1 * (ρ s 1 - ρ s 2))) := by ring
        rw [heq]
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hκ.le hfac))
    have h0_pos : 0 < h 0 := by simp [h, hinit]; norm_num
    have hT_pos : 0 < Real.exp (2 * κ * T) * ρ T 1 :=
      h0_pos.trans_le (hh_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hT hT)
    by_contra hle
    exact absurd hT_pos (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos
      (Real.exp_pos _).le (not_lt.mp hle)))
  have hmono0 : StrictMonoOn (fun t ↦ ρ t 0) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t ht ↦ (hderiv0 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have hht : 0 ≤ t := interior_subset ht
        have hord_t := hord t hht
        have hprob := hsol.prob t hht
        rw [(hderiv0 t hht).deriv, min_eq_right hord_t.1.le]
        exact mul_pos (mul_pos (by positivity) (hpos1 t hht)) (sub_pos.mpr hord_t.1))
  have hmono2 : StrictMonoOn (fun t ↦ ρ t 2) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t ht ↦ (hderiv2 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have hht : 0 ≤ t := interior_subset ht
        have hord_t := hord t hht
        have hprob := hsol.prob t hht
        rw [(hderiv2 t hht).deriv, min_eq_right hord_t.2.le]
        exact mul_pos (mul_pos (by positivity) (hpos1 t hht)) (sub_pos.mpr hord_t.2))
  have hanti1 : StrictAntiOn (fun t ↦ ρ t 1) (Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun t ht ↦ (hderiv1 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have hht : 0 ≤ t := interior_subset ht
        have hord_t := hord t hht
        rw [(hderiv1 t hht).deriv, min_eq_left hord_t.1.le, min_eq_left hord_t.2.le]
        have h1 : ρ t 1 * (ρ t 1 - ρ t 0) < 0 :=
          mul_neg_of_pos_of_neg (hpos1 t hht) (sub_neg.mpr hord_t.1)
        have h2 : ρ t 1 * (ρ t 1 - ρ t 2) < 0 :=
          mul_neg_of_pos_of_neg (hpos1 t hht) (sub_neg.mpr hord_t.2)
        exact mul_neg_of_pos_of_neg hκ (add_neg h1 h2))
  have hbounds : ∀ t ≥ 0, 0 < ρ t 1 ∧ ρ t 1 ≤ 0.1 ∧ 0.6 ≤ ρ t 0 ∧ 0.2 ≤ ρ t 2 := fun t ht ↦
    ⟨hpos1 t ht, by simpa [hinit] using hanti1.antitoneOn (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht,
      by simpa [hinit] using hmono0.monotoneOn (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht,
      by simpa [hinit] using hmono2.monotoneOn (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht⟩
  have hlim0 : ∃ L₀ : ℝ, Tendsto (fun t ↦ ρ t 0) atTop (𝓝 L₀) ∧ 0.6 < L₀ := by
    let S0 := (fun t ↦ ρ t 0) '' Ici 0
    have hS0_ne : S0.Nonempty := ⟨ρ 0 0, 0, le_rfl, rfl⟩
    have hS0_bdd : BddAbove S0 := ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (hsol.prob t ht).le_one 0⟩
    have hlim : Tendsto (fun t ↦ ρ t 0) atTop (𝓝 (sSup S0)) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨_, ⟨T, hT, rfl⟩, hTL⟩ := exists_lt_of_lt_csSup hS0_ne (sub_lt_self (sSup S0) hε)
        refine ⟨max T 0, fun t ht ↦ ?_⟩
        have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
        have hle : ρ t 0 ≤ sSup S0 := le_csSup hS0_bdd ⟨t, ht0, rfl⟩
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hmono0.monotoneOn hT ht0 ((le_max_left T 0).trans ht)]
    have hgt : 0.6 < sSup S0 := by
      have h01 : ρ 0 0 < ρ 1 0 := hmono0 (le_rfl : (0 : ℝ) ∈ Ici 0) (by norm_num) zero_lt_one
      rw [hinit] at h01
      exact h01.trans_le (le_csSup hS0_bdd ⟨1, by norm_num, rfl⟩)
    exact ⟨sSup S0, hlim, hgt⟩
  have hlim2 : ∃ L₂ : ℝ, Tendsto (fun t ↦ ρ t 2) atTop (𝓝 L₂) ∧ 0.2 < L₂ := by
    let S2 := (fun t ↦ ρ t 2) '' Ici 0
    have hS2_ne : S2.Nonempty := ⟨ρ 0 2, 0, le_rfl, rfl⟩
    have hS2_bdd : BddAbove S2 := ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (hsol.prob t ht).le_one 2⟩
    have hlim : Tendsto (fun t ↦ ρ t 2) atTop (𝓝 (sSup S2)) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨_, ⟨T, hT, rfl⟩, hTL⟩ := exists_lt_of_lt_csSup hS2_ne (sub_lt_self (sSup S2) hε)
        refine ⟨max T 0, fun t ht ↦ ?_⟩
        have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
        have hle : ρ t 2 ≤ sSup S2 := le_csSup hS2_bdd ⟨t, ht0, rfl⟩
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hmono2.monotoneOn hT ht0 ((le_max_left T 0).trans ht)]
    have hgt : 0.2 < sSup S2 := by
      have h01 : ρ 0 2 < ρ 1 2 := hmono2 (le_rfl : (0 : ℝ) ∈ Ici 0) (by norm_num) zero_lt_one
      rw [hinit] at h01
      exact h01.trans_le (le_csSup hS2_bdd ⟨1, by norm_num, rfl⟩)
    exact ⟨sSup S2, hlim, hgt⟩
  have hlim1 : ∃ L₁ : ℝ, Tendsto (fun t ↦ ρ t 1) atTop (𝓝 L₁) := by
    let S1 := (fun t ↦ ρ t 1) '' Ici 0
    have hS1_ne : S1.Nonempty := ⟨ρ 0 1, 0, le_rfl, rfl⟩
    have hS1_bdd : BddBelow S1 := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (hsol.prob t ht).nonneg 1⟩
    refine ⟨sInf S1, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨_, ⟨T, hT, rfl⟩, hTL⟩ := exists_lt_of_csInf_lt hS1_ne (lt_add_of_pos_right (sInf S1) hε)
    refine ⟨max T 0, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
    have hle : sInf S1 ≤ ρ t 1 := csInf_le hS1_bdd ⟨t, ht0, rfl⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith [hanti1.antitoneOn hT ht0 ((le_max_left T 0).trans ht)]
  rcases hlim0 with ⟨L₀, hL₀, hL₀_gt⟩
  rcases hlim2 with ⟨L₂, hL₂, hL₂_gt⟩
  rcases hlim1 with ⟨L₁, hL₁⟩
  have hL₃ : Tendsto (fun t ↦ ρ t 3) atTop (𝓝 L₁) :=
    hL₁.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hsym13 t ht)
  let ρ_inf : Fin 4 → ℝ := ![L₀, L₁, L₂, L₁]
  have hρ_lim : Tendsto ρ atTop (𝓝 ρ_inf) := by
    rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · simpa [ρ_inf] using hL₀
    · simpa [ρ_inf] using hL₁
    · simpa [ρ_inf] using hL₂
    · simpa [ρ_inf] using hL₃
  have hlim_eq := (limit_mem_graphEquilibriumSet (SimpleGraph.cycleGraph 4) hκ hθ hsol).2 hρ_lim
  have hL₁_le : L₁ ≤ 0.1 :=
    le_of_tendsto hL₁ ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hbounds t ht).2.1)
  have hL₁_0 : L₁ = 0 := by
    have hadj01 : (SimpleGraph.cycleGraph 4).Adj 0 1 := by decide
    have hmem := hlim_eq.1; rw [graphEquilibriumSet_def] at hmem
    rcases hmem.2 0 1 hadj01 with heq | hmin
    · exfalso; simp only [ρ_inf, Matrix.cons_val_zero, Matrix.cons_val_one] at heq; linarith
    · simp only [ρ_inf, Matrix.cons_val_zero, Matrix.cons_val_one] at hmin
      rwa [min_eq_right (by linarith)] at hmin
  have hsum_1 : L₀ + L₂ = 1 := by
    have hmem := hlim_eq.1; rw [graphEquilibriumSet_def] at hmem
    have hsum := hmem.1.sum_eq_one
    rw [Fin.sum_univ_four] at hsum
    simpa [ρ_inf, hL₁_0] using hsum
  refine ⟨hsym13, hbounds, hmono0, hmono2, hanti1,
    ⟨ρ_inf, hlim_eq.1, hρ_lim, hL₀_gt, hL₂_gt, by simp [ρ_inf, hL₁_0], by simp [ρ_inf, hL₁_0],
      hsum_1⟩,
    fun i hdirac ↦ ?_⟩
  have heq : ρ_inf = Pi.single i (1 : ℝ) := tendsto_nhds_unique hρ_lim hdirac
  by_cases hi0 : i = 0
  · subst hi0
    have hval2 : L₂ = 0 := by
      calc L₂ = ρ_inf 2 := rfl
        _ = (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) 2 := congr_fun heq 2
        _ = 0 := Pi.single_eq_of_ne (by decide) _
    linarith
  · have hval0 : L₀ = 0 := by
      calc L₀ = ρ_inf 0 := rfl
        _ = (Pi.single i (1 : ℝ) : Fin 4 → ℝ) 0 := congr_fun heq 0
        _ = 0 := Pi.single_eq_of_ne (Ne.symm hi0) _
    linarith

/-- Global-in-time non-vacuity witness for `c4_bipolar_convergence`: for any `κ > 0`, there
exists a global solution `ρ` on `cycleGraph 4` starting at `![0.6, 0.1, 0.2, 0.1]` and
satisfying all bipolar convergence conclusions of `c4_bipolar_convergence`. -/
theorem c4_bipolar_nonvacuity {κ : ℝ} (hκ : 0 < κ) :
    ∃ ρ : ℝ → Fin 4 → ℝ,
      SolvesGraphFirstOrder (SimpleGraph.cycleGraph 4) κ (minPowWeight 1) ρ ∧
        ρ 0 = ![0.6, 0.1, 0.2, 0.1] ∧
        (∀ t ≥ 0, ρ t 1 = ρ t 3) ∧
        (∀ t ≥ 0, 0 < ρ t 1 ∧ ρ t 1 ≤ 0.1 ∧ 0.6 ≤ ρ t 0 ∧ 0.2 ≤ ρ t 2) ∧
        StrictMonoOn (fun t ↦ ρ t 0) (Ici 0) ∧
        StrictMonoOn (fun t ↦ ρ t 2) (Ici 0) ∧
        StrictAntiOn (fun t ↦ ρ t 1) (Ici 0) ∧
        (∃ ρ_inf : Fin 4 → ℝ, ρ_inf ∈ graphEquilibriumSet (SimpleGraph.cycleGraph 4) ∧
          Tendsto ρ atTop (𝓝 ρ_inf) ∧
          0.6 < ρ_inf 0 ∧ 0.2 < ρ_inf 2 ∧ ρ_inf 1 = 0 ∧ ρ_inf 3 = 0 ∧
          ρ_inf 0 + ρ_inf 2 = 1) ∧
        (∀ i : Fin 4, ¬ Tendsto ρ atTop (𝓝 (Pi.single i (1 : ℝ)))) := by
  have hρ₀ : IsProbDist (![(0.6 : ℝ), 0.1, 0.2, 0.1]) := by
    rw [isProbDist_iff, Fin.sum_univ_four]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩
  obtain ⟨ρ, hsol, h0⟩ := exists_solvesGraphFirstOrder
    (SimpleGraph.cycleGraph 4) κ isMinIncreasingWeight_min.toIsEdgeWeight hρ₀
  exact ⟨ρ, hsol, h0, c4_bipolar_convergence hκ hsol h0⟩

end C4BipolarCounterexample

section Section52Examples

/-- Ribbon-shaped 6-vertex graph from Figure 6 (L1390–1408): two triangles `{A, B, C}` (`{0, 1, 2}`)
and `{D, E, F}` (`{3, 4, 5}`) joined by the single bridge edge `C–D` (`2–3`). -/
def ribbonGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u ≠ v ∧ u.1 < 3 ∧ v.1 < 3) ∨
    (u ≠ v ∧ 3 ≤ u.1 ∧ 3 ≤ v.1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hne, hu, hv⟩ | ⟨hne, hu, hv⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hne.symm, hv, hu⟩
    · exact Or.inr (Or.inl ⟨hne.symm, hv, hu⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hne, _⟩ | ⟨hne, _⟩ | ⟨h2, h3⟩ | ⟨h3, h2⟩
    · exact hne rfl
    · exact hne rfl
    · exact absurd (h2.symm.trans h3) (by decide)
    · exact absurd (h3.symm.trans h2) (by decide)⟩

lemma ribbonGraph_adj_iff (u v : Fin 6) :
    ribbonGraph.Adj u v ↔
      (u ≠ v ∧ u.1 < 3 ∧ v.1 < 3) ∨
      (u ≠ v ∧ 3 ≤ u.1 ∧ 3 ≤ v.1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := Iff.rfl

instance : DecidableRel ribbonGraph.Adj := fun u v ↦
  decidable_of_iff _ (ribbonGraph_adj_iff u v).symm

/-- Deleting edge `{0, 5}` (`A–F`) from `SimpleGraph.cycleGraph 6` produces
`SimpleGraph.pathGraph 6` (Example 5.2 / Figure 5, L1420). -/
theorem pathGraph_six_eq_cycleGraph_deleteEdge :
    SimpleGraph.pathGraph 6 = (SimpleGraph.cycleGraph 6).deleteEdges {s(0, 5)} := by
  ext u v
  fin_cases u <;> fin_cases v <;> decide

/-- Example 5.1 (L1411–1417): observed limit `ρ^∞ = (0.7398, 0, 0, 0.2602, 0, 0)` lies in
`graphEquilibriumSet (SimpleGraph.cycleGraph 6)` and `{0, 3}` (`A, D`) is non-adjacent. -/
theorem e4_1_equilibrium :
    let ρ_inf : Fin 6 → ℝ := ![0.7398, 0, 0, 0.2602, 0, 0]
    ρ_inf ∈ graphEquilibriumSet (SimpleGraph.cycleGraph 6) ∧
      ¬ (SimpleGraph.cycleGraph 6).Adj 0 3 := by
  intro ρ_inf
  rw [graphEquilibriumSet_def]
  refine ⟨⟨?_, fun j l hadj ↦ ?_⟩, by decide⟩
  · rw [isProbDist_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [ρ_inf], ?_⟩
    rw [Fin.sum_univ_six]; norm_num [ρ_inf]
  · fin_cases j <;> fin_cases l <;>
      solve
      | exact absurd hadj (by decide)
      | (left; simp [ρ_inf])
      | (right; simp [ρ_inf]; norm_num)

/-- Example 5.2 (L1419–1425): observed limit `ρ^∞ = (0.5274, 0, 0, 0.1958, 0, 0.2768)` lies in
`graphEquilibriumSet (SimpleGraph.pathGraph 6)` and `{0, 3, 5}` (`A, D, F`) is pairwise
non-adjacent. -/
theorem e4_2_equilibrium :
    let ρ_inf : Fin 6 → ℝ := ![0.5274, 0, 0, 0.1958, 0, 0.2768]
    ρ_inf ∈ graphEquilibriumSet (SimpleGraph.pathGraph 6) ∧
      ¬ (SimpleGraph.pathGraph 6).Adj 0 3 ∧
      ¬ (SimpleGraph.pathGraph 6).Adj 0 5 ∧
      ¬ (SimpleGraph.pathGraph 6).Adj 3 5 := by
  intro ρ_inf
  rw [graphEquilibriumSet_def]
  refine ⟨⟨?_, fun j l hadj ↦ ?_⟩, by decide, by decide, by decide⟩
  · rw [isProbDist_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [ρ_inf], ?_⟩
    rw [Fin.sum_univ_six]; norm_num [ρ_inf]
  · fin_cases j <;> fin_cases l <;>
      solve
      | exact absurd hadj (by decide)
      | (left; simp [ρ_inf])
      | (right; simp [ρ_inf]; norm_num)

/-- Example 5.3 (L1428–1434): observed limit `ρ^∞ = (0.5948, 0, 0, 0, 0, 0.4052)` lies in
`graphEquilibriumSet ribbonGraph` and its support `{0, 5}` (`A, F`) is non-adjacent. -/
theorem e4_3_equilibrium :
    let ρ_inf : Fin 6 → ℝ := ![0.5948, 0, 0, 0, 0, 0.4052]
    ρ_inf ∈ graphEquilibriumSet ribbonGraph ∧ ¬ ribbonGraph.Adj 0 5 := by
  intro ρ_inf
  rw [graphEquilibriumSet_def]
  refine ⟨⟨?_, fun j l hadj ↦ ?_⟩, by rw [ribbonGraph_adj_iff]; decide⟩
  · rw [isProbDist_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [ρ_inf], ?_⟩
    rw [Fin.sum_univ_six]; norm_num [ρ_inf]
  · fin_cases j <;> fin_cases l <;>
      solve
      | exact absurd hadj (by rw [ribbonGraph_adj_iff]; decide)
      | (left; simp [ρ_inf])
      | (right; simp [ρ_inf]; norm_num)

/-- Example 5.1 (`cycleGraph 6`, `κ = 1`, `θ = minPowWeight 1`,
`ρ 0 = ![0.3, 0.2, 0.1, 0.1, 0.1, 0.2]`): dihedral reflection symmetry `ρ t 1 = ρ t 5` and
`ρ t 2 = ρ t 4` holds for all `t ≥ 0`, and at `t = 0` we have `dρ_A/dt(0) = 0.04` and
`dρ_D/dt(0) = 0`. -/
theorem e4_1_cycle6_symmetry_and_deriv0 {ρ : ℝ → Fin 6 → ℝ}
    (hsol : SolvesGraphFirstOrder (SimpleGraph.cycleGraph 6) 1 (minPowWeight 1) ρ)
    (hinit : ρ 0 = ![0.3, 0.2, 0.1, 0.1, 0.1, 0.2]) :
    (∀ t ≥ 0, ρ t 1 = ρ t 5 ∧ ρ t 2 = ρ t 4) ∧
      HasDerivAt (fun s ↦ ρ s 0) (0.04 : ℝ) 0 ∧
      HasDerivAt (fun s ↦ ρ s 3) (0 : ℝ) 0 := by
  have hsym : ∀ t ≥ 0, ρ t 1 = ρ t 5 ∧ ρ t 2 = ρ t 4 := by
    intro T hT
    let f : ℝ → Fin 2 → ℝ := fun t ↦ ![ρ t 1 - ρ t 5, ρ t 2 - ρ t 4]
    let f' : ℝ → Fin 2 → ℝ := fun t ↦ ![
      (∑ l ∈ (SimpleGraph.cycleGraph 6).neighborFinset 1,
        minPowWeight 1 (ρ t 1) (ρ t l) * (ρ t 1 - ρ t l)) -
      (∑ l ∈ (SimpleGraph.cycleGraph 6).neighborFinset 5,
        minPowWeight 1 (ρ t 5) (ρ t l) * (ρ t 5 - ρ t l)),
      (∑ l ∈ (SimpleGraph.cycleGraph 6).neighborFinset 2,
        minPowWeight 1 (ρ t 2) (ρ t l) * (ρ t 2 - ρ t l)) -
      (∑ l ∈ (SimpleGraph.cycleGraph 6).neighborFinset 4,
        minPowWeight 1 (ρ t 4) (ρ t l) * (ρ t 4 - ρ t l))]
    have hf_deriv : ∀ t ≥ 0, HasDerivAt f (f' t) t := fun t ht ↦ by
      rw [hasDerivAt_pi]; intro k; fin_cases k
      · dsimp [f, f']
        convert (hsol.deriv t ht 1).sub (hsol.deriv t ht 5) using 1
        simp [one_mul]
      · dsimp [f, f']
        convert (hsol.deriv t ht 2).sub (hsol.deriv t ht 4) using 1
        simp [one_mul]
    have hf_cont : ContinuousOn f (Icc 0 T) := fun t ht ↦
      (hf_deriv t ht.1).continuousAt.continuousWithinAt
    have hn1 : (SimpleGraph.cycleGraph 6).neighborFinset 1 = {0, 2} := by
      ext x; fin_cases x <;> decide
    have hn5 : (SimpleGraph.cycleGraph 6).neighborFinset 5 = {4, 0} := by
      ext x; fin_cases x <;> decide
    have hn2 : (SimpleGraph.cycleGraph 6).neighborFinset 2 = {1, 3} := by
      ext x; fin_cases x <;> decide
    have hn4 : (SimpleGraph.cycleGraph 6).neighborFinset 4 = {3, 5} := by
      ext x; fin_cases x <;> decide
    have htri : ∀ a b c d : ℝ, |(a + b) - (c + d)| ≤ |a - c| + |b - d| := fun a b c d ↦ by
      rw [show (a + b) - (c + d) = (a - c) + (b - d) by ring]
      exact abs_add_le _ _
    have hbd : ∀ t ∈ Ico 0 T, ‖f' t‖ ≤ (6 : ℝ) * ‖f t‖ := fun t ht ↦ by
      have hprob := hsol.prob t ht.1
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))]
      have h15_le : |ρ t 1 - ρ t 5| ≤ ‖f t‖ := by
        simpa [f] using norm_le_pi_norm (f t) 0
      have h24_le : |ρ t 2 - ρ t 4| ≤ ‖f t‖ := by
        simpa [f] using norm_le_pi_norm (f t) 1
      have hm_sub : ∀ x y z w : ℝ,
          0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 → 0 ≤ w → w ≤ 1 →
          |min x z * (x - z) - min y w * (y - w)| ≤ 2 * |x - y| + 2 * |z - w| := by
        intro x y z w hx hx1 hy hy1 hz hz1 hw hw1
        calc |min x z * (x - z) - min y w * (y - w)|
            = |(min x z * (x - z) - min y z * (y - z)) +
                (min z y * (z - y) - min w y * (w - y)) * (-1)| := by
                congr 1; rw [min_comm z y, min_comm w y]; ring
          _ ≤ |min x z * (x - z) - min y z * (y - z)| +
                |(min z y * (z - y) - min w y * (w - y)) * (-1)| := abs_add_le _ _
          _ = |min x z * (x - z) - min y z * (y - z)| +
                |min z y * (z - y) - min w y * (w - y)| := by
                rw [abs_mul, abs_neg, abs_one, mul_one]
          _ ≤ 2 * |x - y| + 2 * |z - w| :=
              add_le_add (min_mul_sub_lip hx hx1 hy hy1 hz hz1)
                (min_mul_sub_lip hz hz1 hw hw1 hy hy1)
      intro k; fin_cases k
      · rw [Real.norm_eq_abs]; dsimp [f']
        rw [hn1, hn5, Finset.sum_pair (by decide : (0 : Fin 6) ≠ 2),
          Finset.sum_pair (by decide : (4 : Fin 6) ≠ 0),
          add_comm (minPowWeight 1 (ρ t 5) (ρ t 4) * _)]
        simp only [minPowWeight_one_of_nonneg (hprob.nonneg _) (hprob.nonneg _)]
        have hA := min_mul_sub_lip (hprob.nonneg 1) (hprob.le_one 1) (hprob.nonneg 5)
          (hprob.le_one 5) (hprob.nonneg 0) (hprob.le_one 0)
        have hB := hm_sub (ρ t 1) (ρ t 5) (ρ t 2) (ρ t 4)
          (hprob.nonneg 1) (hprob.le_one 1) (hprob.nonneg 5) (hprob.le_one 5)
          (hprob.nonneg 2) (hprob.le_one 2) (hprob.nonneg 4) (hprob.le_one 4)
        calc |(min (ρ t 1) (ρ t 0) * (ρ t 1 - ρ t 0) +
                min (ρ t 1) (ρ t 2) * (ρ t 1 - ρ t 2)) -
              (min (ρ t 5) (ρ t 0) * (ρ t 5 - ρ t 0) +
                min (ρ t 5) (ρ t 4) * (ρ t 5 - ρ t 4))|
            ≤ |min (ρ t 1) (ρ t 0) * (ρ t 1 - ρ t 0) -
                min (ρ t 5) (ρ t 0) * (ρ t 5 - ρ t 0)| +
              |min (ρ t 1) (ρ t 2) * (ρ t 1 - ρ t 2) -
                min (ρ t 5) (ρ t 4) * (ρ t 5 - ρ t 4)| := htri _ _ _ _
          _ ≤ 2 * |ρ t 1 - ρ t 5| + (2 * |ρ t 1 - ρ t 5| + 2 * |ρ t 2 - ρ t 4|) :=
              add_le_add hA hB
          _ ≤ 2 * ‖f t‖ + (2 * ‖f t‖ + 2 * ‖f t‖) := by gcongr
          _ = 6 * ‖f t‖ := by ring
      · rw [Real.norm_eq_abs]; dsimp [f']
        rw [hn2, hn4, Finset.sum_pair (by decide : (1 : Fin 6) ≠ 3),
          Finset.sum_pair (by decide : (3 : Fin 6) ≠ 5),
          add_comm (minPowWeight 1 (ρ t 4) (ρ t 3) * _)]
        simp only [minPowWeight_one_of_nonneg (hprob.nonneg _) (hprob.nonneg _)]
        have hA := hm_sub (ρ t 2) (ρ t 4) (ρ t 1) (ρ t 5)
          (hprob.nonneg 2) (hprob.le_one 2) (hprob.nonneg 4) (hprob.le_one 4)
          (hprob.nonneg 1) (hprob.le_one 1) (hprob.nonneg 5) (hprob.le_one 5)
        have hB := min_mul_sub_lip (hprob.nonneg 2) (hprob.le_one 2) (hprob.nonneg 4)
          (hprob.le_one 4) (hprob.nonneg 3) (hprob.le_one 3)
        calc |(min (ρ t 2) (ρ t 1) * (ρ t 2 - ρ t 1) +
                min (ρ t 2) (ρ t 3) * (ρ t 2 - ρ t 3)) -
              (min (ρ t 4) (ρ t 5) * (ρ t 4 - ρ t 5) +
                min (ρ t 4) (ρ t 3) * (ρ t 4 - ρ t 3))|
            ≤ |min (ρ t 2) (ρ t 1) * (ρ t 2 - ρ t 1) -
                min (ρ t 4) (ρ t 5) * (ρ t 4 - ρ t 5)| +
              |min (ρ t 2) (ρ t 3) * (ρ t 2 - ρ t 3) -
                min (ρ t 4) (ρ t 3) * (ρ t 4 - ρ t 3)| := htri _ _ _ _
          _ ≤ (2 * |ρ t 2 - ρ t 4| + 2 * |ρ t 1 - ρ t 5|) + 2 * |ρ t 2 - ρ t 4| :=
              add_le_add hA hB
          _ ≤ (2 * ‖f t‖ + 2 * ‖f t‖) + 2 * ‖f t‖ := by gcongr
          _ = 6 * ‖f t‖ := by ring
    have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 6)
      (a := 0) (b := T) hf_cont (fun t ht ↦ (hf_deriv t ht.1).hasDerivWithinAt)
      (by ext k; fin_cases k <;> simp [f, hinit]) hbd T ⟨hT, le_rfl⟩
    exact ⟨sub_eq_zero.mp (by simpa [f] using congr_fun hzero 0),
      sub_eq_zero.mp (by simpa [f] using congr_fun hzero 1)⟩
  refine ⟨hsym, ?_, ?_⟩
  · have hn0 : (SimpleGraph.cycleGraph 6).neighborFinset 0 = {5, 1} := by
      ext x; fin_cases x <;> decide
    refine (hsol.deriv 0 le_rfl 0).congr_deriv ?_
    rw [hn0, Finset.sum_pair (by decide : (5 : Fin 6) ≠ 1), hinit]
    norm_num [minPowWeight_one_of_nonneg]
  · have hn3 : (SimpleGraph.cycleGraph 6).neighborFinset 3 = {2, 4} := by
      ext x; fin_cases x <;> decide
    refine (hsol.deriv 0 le_rfl 3).congr_deriv ?_
    rw [hn3, Finset.sum_pair (by decide : (2 : Fin 6) ≠ 4), hinit]
    norm_num [minPowWeight_one_of_nonneg]

/-- Example 5.2 (`pathGraph 6`, `κ = 1`, `θ = minPowWeight 1`,
`ρ 0 = ![0.3, 0.2, 0.1, 0.1, 0.1, 0.2]`): initial derivatives at `0, 3, 5` (`A, D, F`). -/
theorem e4_2_path6_deriv0 {ρ : ℝ → Fin 6 → ℝ}
    (hsol : SolvesGraphFirstOrder (SimpleGraph.pathGraph 6) 1 (minPowWeight 1) ρ)
    (hinit : ρ 0 = ![0.3, 0.2, 0.1, 0.1, 0.1, 0.2]) :
    HasDerivAt (fun s ↦ ρ s 0) (0.02 : ℝ) 0 ∧
      HasDerivAt (fun s ↦ ρ s 3) (0 : ℝ) 0 ∧
      HasDerivAt (fun s ↦ ρ s 5) (0.01 : ℝ) 0 := by
  have hn0 : (SimpleGraph.pathGraph 6).neighborFinset 0 = {1} := by
    ext x; fin_cases x <;> decide
  have hn3 : (SimpleGraph.pathGraph 6).neighborFinset 3 = {2, 4} := by
    ext x; fin_cases x <;> decide
  have hn5 : (SimpleGraph.pathGraph 6).neighborFinset 5 = {4} := by
    ext x; fin_cases x <;> decide
  refine ⟨(hsol.deriv 0 le_rfl 0).congr_deriv ?_,
    (hsol.deriv 0 le_rfl 3).congr_deriv ?_,
    (hsol.deriv 0 le_rfl 5).congr_deriv ?_⟩
  · rw [hn0, Finset.sum_singleton, hinit]; norm_num [minPowWeight_one_of_nonneg]
  · rw [hn3, Finset.sum_pair (by decide : (2 : Fin 6) ≠ 4), hinit]
    norm_num [minPowWeight_one_of_nonneg]
  · rw [hn5, Finset.sum_singleton, hinit]; norm_num [minPowWeight_one_of_nonneg]

/-- Example 5.3 (`ribbonGraph`, `κ = 1`, `θ = minPowWeight 1`,
`ρ 0 = ![0.3, 0.2, 0.1, 0.1, 0.1, 0.2]`): initial derivatives at `0, 5` (`A, F`) and `3` (`D`). -/
theorem e4_3_ribbon_deriv0 {ρ : ℝ → Fin 6 → ℝ}
    (hsol : SolvesGraphFirstOrder ribbonGraph 1 (minPowWeight 1) ρ)
    (hinit : ρ 0 = ![0.3, 0.2, 0.1, 0.1, 0.1, 0.2]) :
    HasDerivAt (fun s ↦ ρ s 0) (0.04 : ℝ) 0 ∧
      HasDerivAt (fun s ↦ ρ s 3) (-0.01 : ℝ) 0 ∧
      HasDerivAt (fun s ↦ ρ s 5) (0.02 : ℝ) 0 := by
  have hn0 : ribbonGraph.neighborFinset 0 = {1, 2} := by
    ext v; fin_cases v <;> simp [SimpleGraph.mem_neighborFinset, ribbonGraph_adj_iff]
  have hn3 : ribbonGraph.neighborFinset 3 = {2, 4, 5} := by
    ext v; fin_cases v <;> simp [SimpleGraph.mem_neighborFinset, ribbonGraph_adj_iff]
  have hn5 : ribbonGraph.neighborFinset 5 = {3, 4} := by
    ext v; fin_cases v <;> simp [SimpleGraph.mem_neighborFinset, ribbonGraph_adj_iff]
  refine ⟨(hsol.deriv 0 le_rfl 0).congr_deriv ?_,
    (hsol.deriv 0 le_rfl 3).congr_deriv ?_,
    (hsol.deriv 0 le_rfl 5).congr_deriv ?_⟩
  · rw [hn0, Finset.sum_pair (by decide : (1 : Fin 6) ≠ 2), hinit]
    norm_num [minPowWeight_one_of_nonneg]
  · rw [hn3, Finset.sum_insert (by decide : (2 : Fin 6) ∉ ({4, 5} : Finset (Fin 6))),
      Finset.sum_pair (by decide : (4 : Fin 6) ≠ 5), hinit]
    norm_num [minPowWeight_one_of_nonneg]
  · rw [hn5, Finset.sum_pair (by decide : (3 : Fin 6) ≠ 4), hinit]
    norm_num [minPowWeight_one_of_nonneg]

/-- Global-in-time non-vacuity witness for Examples 5.1–5.3 (`e4_1_cycle6_symmetry_and_deriv0`,
`e4_2_path6_deriv0`, `e4_3_ribbon_deriv0`): global solutions on `cycleGraph 6`, `pathGraph 6`,
and `ribbonGraph` starting at `![0.3, 0.2, 0.1, 0.1, 0.1, 0.2]` exist for all `t ≥ 0` and
satisfy the stated symmetry and initial-velocity identities. -/
theorem section52_examples_nonvacuity :
    let ρ₀ : Fin 6 → ℝ := ![0.3, 0.2, 0.1, 0.1, 0.1, 0.2]
    ∃ ρ₁ ρ₂ ρ₃ : ℝ → Fin 6 → ℝ,
      SolvesGraphFirstOrder (SimpleGraph.cycleGraph 6) 1 (minPowWeight 1) ρ₁ ∧
      SolvesGraphFirstOrder (SimpleGraph.pathGraph 6) 1 (minPowWeight 1) ρ₂ ∧
      SolvesGraphFirstOrder ribbonGraph 1 (minPowWeight 1) ρ₃ ∧
      ρ₁ 0 = ρ₀ ∧ ρ₂ 0 = ρ₀ ∧ ρ₃ 0 = ρ₀ ∧
      (∀ t ≥ 0, ρ₁ t 1 = ρ₁ t 5 ∧ ρ₁ t 2 = ρ₁ t 4) ∧
      HasDerivAt (fun s ↦ ρ₁ s 0) (0.04 : ℝ) 0 ∧
      HasDerivAt (fun s ↦ ρ₁ s 3) (0 : ℝ) 0 ∧
      HasDerivAt (fun s ↦ ρ₂ s 0) (0.02 : ℝ) 0 ∧
      HasDerivAt (fun s ↦ ρ₂ s 3) (0 : ℝ) 0 ∧
      HasDerivAt (fun s ↦ ρ₂ s 5) (0.01 : ℝ) 0 ∧
      HasDerivAt (fun s ↦ ρ₃ s 0) (0.04 : ℝ) 0 ∧
      HasDerivAt (fun s ↦ ρ₃ s 3) (-0.01 : ℝ) 0 ∧
      HasDerivAt (fun s ↦ ρ₃ s 5) (0.02 : ℝ) 0 := by
  intro ρ₀
  have hρ₀ : IsProbDist ρ₀ := by
    rw [isProbDist_iff, Fin.sum_univ_six]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [ρ₀], by norm_num [ρ₀]⟩
  have hθ := isMinIncreasingWeight_min.toIsEdgeWeight
  obtain ⟨ρ₁, hsol₁, h0₁⟩ := exists_solvesGraphFirstOrder (SimpleGraph.cycleGraph 6) 1 hθ hρ₀
  obtain ⟨ρ₂, hsol₂, h0₂⟩ := exists_solvesGraphFirstOrder (SimpleGraph.pathGraph 6) 1 hθ hρ₀
  obtain ⟨ρ₃, hsol₃, h0₃⟩ := exists_solvesGraphFirstOrder ribbonGraph 1 hθ hρ₀
  obtain ⟨hsym, hd₁0, hd₁3⟩ := e4_1_cycle6_symmetry_and_deriv0 hsol₁ h0₁
  obtain ⟨hd₂0, hd₂3, hd₂5⟩ := e4_2_path6_deriv0 hsol₂ h0₂
  obtain ⟨hd₃0, hd₃3, hd₃5⟩ := e4_3_ribbon_deriv0 hsol₃ h0₃
  exact ⟨ρ₁, ρ₂, ρ₃, hsol₁, hsol₂, hsol₃, h0₁, h0₂, h0₃,
    hsym, hd₁0, hd₁3, hd₂0, hd₂3, hd₂5, hd₃0, hd₃3, hd₃5⟩

end Section52Examples

end Papers.arxiv_2203_00142
