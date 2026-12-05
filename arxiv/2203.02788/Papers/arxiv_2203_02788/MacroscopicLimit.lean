module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iasson Karafyllis, Dionysis Theodosis,
   Markos Papageorgiou, "Constructing Artificial Traffic Fluids by Designing Cruise
   Controllers", arXiv:2203.02788 (v1), https://arxiv.org/abs/2203.02788. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02788.MacroscopicEstimates

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Compact

/-!
# Continuum PDE Limits for PRCC and NCC Traffic Models (`arXiv:2203.02788`)

Formalizes the $n \to \infty$ passage from sequences of 1D longitudinal microscopic PRCC and NCC
solutions (`IsMicroLinePRCCSol`, `IsMicroLineNCCSol`) with smooth interpolating profiles
`(ρ, v)` (and continuous interpolating interaction force `G` for NCC) to the full macroscopic
fluid PDE systems `SatisfiesMacroPRCC` (`\eqref{GrindEQ__4_3_}`–`\eqref{GrindEQ__4_4_}`) and
`SatisfiesMacroNCC` (`\eqref{GrindEQ__4_3_}`, `\eqref{GrindEQ__4_6_}`) on the induced traffic fluid
`(inducedViscosity m K, inducedPressure m z Φ)`, all under standard Lean axioms.

## Main declarations

In `namespace Papers.arxiv_2203_02788`:
* `tendsto_macroPRCC_of_interp`: continuum limit from `IsMicroLinePRCCSol` solutions to
  `SatisfiesMacroPRCC (m / L) vMax vStar (inducedViscosity m K) (inducedPressure m z Φ) f g ρ v I`.
* `tendsto_macroNCC_of_interp`: continuum limit from `IsMicroLineNCCSol` solutions (with
  $\mathbb{R}$-valued continuous interpolating force `G`) to
  `SatisfiesMacroNCC (m / L) vMax vStar γ (inducedViscosity m K) (inducedPressure m z Φ) r g ρ v I`.
* `macro_continuum_limit_joint_nonvacuity`: concrete joint non-vacuity witness on a nonempty
  moving spatial interval `I t = Ioo (2 * t - 2) (2 * t)` for all three continuum limit theorems.

## Source correspondence & errata

From `2-D_ACC_SCL.tex` (`arXiv:2203.02788v1`, 2022), Section 4
and Appendix:
* `\eqref{A.1}`–`\eqref{A.22}`, `\eqref{GrindEQ__4_3_}`–`\eqref{GrindEQ__4_4_}`:
  `tendsto_macroPRCC_of_interp`.
* `\eqref{A.23}`–`\eqref{A.31}`, `\eqref{GrindEQ__4_3_}`, `\eqref{GrindEQ__4_6_}`:
  `tendsto_macroNCC_of_interp`.
* Source discrepancies: uses repaired `viscAuxPhi K s = s K s` (`\eqref{A.14}`), $\mathbb{R}$-valued
  `G` (`\eqref{A.28}`), and indexes approximating particle sequences over $n \ge 3$ at `(t, x)`
  with `t > 0`, `x ∈ I t`.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_02788

open Filter Set Topology

/-! ### 1. Spatial Pointwise Continuity, Compactness Bounds, and Force Localization -/

section ContinuityLocalization

private lemma continuousAt_expanded_force {m L : ℝ} (hL : 0 < L)
    {Φ K g : ℝ → ℝ} {ρ v : ℝ → ℝ → ℝ} {U : Set ℝ} {t x : ℝ}
    (hU : IsOpen U) (hx : x ∈ U) (hρ_mem : ∀ ξ ∈ U, ρ t ξ ∈ Ioo 0 (m / L))
    (hρ_reg : ContDiffOn ℝ 2 (ρ t) U) (hw_reg : ContDiffOn ℝ 2 (fun ξ ↦ g (v t ξ)) U)
    (hΦ_reg : ContDiffOn ℝ 3 Φ (Ioi L)) (hK_reg : ContDiffOn ℝ 2 K (Ioi L)) :
    let w : ℝ → ℝ → ℝ := fun τ ξ ↦ g (v τ ξ)
    ContinuousAt (fun y ↦
      -deriv (deriv Φ) (m / ρ t y) * (m ^ 2 / ρ t y ^ 3) * deriv (ρ t) y -
      deriv (viscAuxPhi K) (m / ρ t y) * (m ^ 2 / ρ t y ^ 3) *
        deriv (w t) y * deriv (ρ t) y +
      viscAuxTheta K (m / ρ t y) * deriv (deriv (w t)) y) x := by
  intro w
  have hmρ_gt : ∀ ξ ∈ U, L < m / ρ t ξ := fun ξ hξ ↦ by
    rw [lt_div_iff₀ (hρ_mem ξ hξ).1]
    have := (lt_div_iff₀ hL).mp (hρ_mem ξ hξ).2; linarith
  have hρ_cont : ContinuousAt (ρ t) x := (hρ_reg.continuousOn x hx).continuousAt (hU.mem_nhds hx)
  have hρ_ne : ρ t x ≠ 0 := (hρ_mem x hx).1.ne'
  have hmρ_cont : ContinuousAt (fun y ↦ m / ρ t y) x := continuousAt_const.div hρ_cont hρ_ne
  have hmρ_mem : m / ρ t x ∈ Ioi L := hmρ_gt x hx
  have hΦ2_cont : ContinuousAt (fun y ↦ deriv (deriv Φ) (m / ρ t y)) x := by
    have h1 : ContDiffOn ℝ 2 (deriv Φ) (Ioi L) :=
      hΦ_reg.deriv_of_isOpen isOpen_Ioi (m := 2) (by norm_num)
    have h2 : ContDiffOn ℝ 1 (deriv (deriv Φ)) (Ioi L) :=
      h1.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)
    exact ContinuousAt.comp (g := deriv (deriv Φ)) (f := fun y ↦ m / ρ t y)
      ((h2.continuousOn (m / ρ t x) hmρ_mem).continuousAt (isOpen_Ioi.mem_nhds hmρ_mem))
      hmρ_cont
  have hφ_cd : ContDiffOn ℝ 2 (viscAuxPhi K) (Ioi L) := by
    rw [viscAuxPhi_def]; exact contDiffOn_id.mul hK_reg
  have hφ1_cont : ContinuousAt (fun y ↦ deriv (viscAuxPhi K) (m / ρ t y)) x :=
    ContinuousAt.comp (g := deriv (viscAuxPhi K)) (f := fun y ↦ m / ρ t y)
      (((hφ_cd.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).continuousOn (m / ρ t x)
        hmρ_mem).continuousAt (isOpen_Ioi.mem_nhds hmρ_mem)) hmρ_cont
  have hθ_cd : ContDiffOn ℝ 2 (viscAuxTheta K) (Ioi L) := by
    rw [viscAuxTheta_def]; exact (contDiffOn_id.pow 2).mul hK_reg
  have hθ_cont : ContinuousAt (fun y ↦ viscAuxTheta K (m / ρ t y)) x :=
    ContinuousAt.comp (g := viscAuxTheta K) (f := fun y ↦ m / ρ t y)
      ((hθ_cd.continuousOn (m / ρ t x) hmρ_mem).continuousAt (isOpen_Ioi.mem_nhds hmρ_mem))
      hmρ_cont
  have hρ1_cont : ContinuousAt (deriv (ρ t)) x :=
    ((hρ_reg.deriv_of_isOpen hU (m := 1) (by norm_num)).continuousOn x hx).continuousAt
      (hU.mem_nhds hx)
  have hw1_cd : ContDiffOn ℝ 1 (deriv (w t)) U :=
    hw_reg.deriv_of_isOpen hU (m := 1) (by norm_num)
  have hw1_cont : ContinuousAt (deriv (w t)) x :=
    (hw1_cd.continuousOn x hx).continuousAt (hU.mem_nhds hx)
  have hw2_cont : ContinuousAt (deriv (deriv (w t))) x :=
    ((hw1_cd.deriv_of_isOpen hU (m := 0) (by norm_num)).continuousOn x hx).continuousAt
      (hU.mem_nhds hx)
  have hcub_cont : ContinuousAt (fun y ↦ m ^ 2 / ρ t y ^ 3) x :=
    continuousAt_const.div (hρ_cont.pow 3) (pow_ne_zero 3 hρ_ne)
  exact ((((hΦ2_cont.neg.mul hcub_cont).mul hρ1_cont).sub
    (((hφ1_cont.mul hcub_cont).mul hw1_cont).mul hρ1_cont)).add (hθ_cont.mul hw2_cont))

private lemma exists_uIcc_local_bounds {m L : ℝ} (hL : 0 < L)
    {Φ K g : ℝ → ℝ} {ρ v : ℝ → ℝ → ℝ} {U : Set ℝ} {t x : ℝ}
    (hU : IsOpen U) (hx : x ∈ U) (hρ_mem : ∀ ξ ∈ U, ρ t ξ ∈ Ioo 0 (m / L))
    (hρ_reg : ContDiffOn ℝ 2 (ρ t) U) (hw_reg : ContDiffOn ℝ 3 (fun ξ ↦ g (v t ξ)) U)
    (hΦ_reg : ContDiffOn ℝ 3 Φ (Ioi L)) (hK_reg : ContDiffOn ℝ 2 K (Ioi L)) :
    ∃ r > 0, Metric.ball x (2 * r) ⊆ U ∧
      ∃ M_inv M_r1 M_r2 M_P2 M_P3 M_K0 M_p1 M_p2 M_t1 M_w1 M_w2 M_w3 : ℝ,
        0 ≤ M_inv ∧ 0 ≤ M_r1 ∧ 0 ≤ M_r2 ∧ 0 ≤ M_P2 ∧ 0 ≤ M_P3 ∧ 0 ≤ M_K0 ∧
        0 ≤ M_p1 ∧ 0 ≤ M_p2 ∧ 0 ≤ M_t1 ∧ 0 ≤ M_w1 ∧ 0 ≤ M_w2 ∧ 0 ≤ M_w3 ∧
        (∀ ξ ∈ Metric.ball x (2 * r), 1 / ρ t ξ ≤ M_inv) ∧
        (∀ ξ ∈ Metric.ball x (2 * r), |deriv (ρ t) ξ| ≤ M_r1) ∧
        (∀ ξ ∈ Metric.ball x (2 * r), |deriv (deriv (ρ t)) ξ| ≤ M_r2) ∧
        (∀ ξ ∈ Metric.ball x (2 * r), |deriv (deriv Φ) (m / ρ t ξ)| ≤ M_P2) ∧
        (∀ ξ ∈ Metric.ball x (2 * r), |deriv (deriv (deriv Φ)) (m / ρ t ξ)| ≤ M_P3) ∧
        (∀ ξ ∈ Metric.ball x (2 * r), |K (m / ρ t ξ)| ≤ M_K0) ∧
        (∀ ξ ∈ Metric.ball x (2 * r), |deriv (viscAuxPhi K) (m / ρ t ξ)| ≤ M_p1) ∧
        (∀ ξ ∈ Metric.ball x (2 * r), |deriv (deriv (viscAuxPhi K)) (m / ρ t ξ)| ≤ M_p2) ∧
        (∀ ξ ∈ Metric.ball x (2 * r), |deriv (viscAuxTheta K) (m / ρ t ξ)| ≤ M_t1) ∧
        (∀ ξ ∈ Metric.ball x (2 * r), |deriv (fun ξ' ↦ g (v t ξ')) ξ| ≤ M_w1) ∧
        (∀ ξ ∈ Metric.ball x (2 * r), |deriv (deriv (fun ξ' ↦ g (v t ξ'))) ξ| ≤ M_w2) ∧
        (∀ ξ ∈ Metric.ball x (2 * r),
          |deriv (deriv (deriv (fun ξ' ↦ g (v t ξ')))) ξ| ≤ M_w3) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hr_pos : 0 < ε / 4 := by positivity
  let S : Set ℝ := Metric.closedBall x (ε / 2)
  have hS_sub : S ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hball_sub_S : Metric.ball x (2 * (ε / 4)) ⊆ S := by
    rw [show 2 * (ε / 4) = ε / 2 by ring]; exact Metric.ball_subset_closedBall
  have hball_sub_U : Metric.ball x (2 * (ε / 4)) ⊆ U := hball_sub_S.trans hS_sub
  have hS_ne : S.Nonempty := ⟨x, Metric.mem_closedBall_self (half_pos hε).le⟩
  have hS_cpt : IsCompact S := isCompact_closedBall x (ε / 2)
  have hmρ_gt : ∀ ξ ∈ U, L < m / ρ t ξ := fun ξ hξ ↦ by
    rw [lt_div_iff₀ (hρ_mem ξ hξ).1]
    have := (lt_div_iff₀ hL).mp (hρ_mem ξ hξ).2; linarith
  have h_bd : ∀ {f : ℝ → ℝ}, ContinuousOn f S →
      ∃ M ≥ 0, ∀ ξ ∈ S, |f ξ| ≤ M := fun {f} hc ↦ by
    obtain ⟨ξ₀, _, hmax⟩ := hS_cpt.exists_isMaxOn hS_ne hc.abs
    exact ⟨|f ξ₀|, abs_nonneg _, fun ξ hξ ↦ hmax hξ⟩
  have hmρ_cont : ContinuousOn (fun ξ ↦ m / ρ t ξ) S :=
    continuousOn_const.div (hρ_reg.continuousOn.mono hS_sub) fun ξ hξ ↦
      (hρ_mem ξ (hS_sub hξ)).1.ne'
  have hmρ_into : MapsTo (fun ξ ↦ m / ρ t ξ) S (Ioi L) := fun ξ hξ ↦ hmρ_gt ξ (hS_sub hξ)
  have hΦ1 : ContDiffOn ℝ 2 (deriv Φ) (Ioi L) :=
    hΦ_reg.deriv_of_isOpen isOpen_Ioi (m := 2) (by norm_num)
  have hΦ2 : ContDiffOn ℝ 1 (deriv (deriv Φ)) (Ioi L) :=
    hΦ1.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)
  have hΦ3 : ContDiffOn ℝ 0 (deriv (deriv (deriv Φ))) (Ioi L) :=
    hΦ2.deriv_of_isOpen isOpen_Ioi (m := 0) (by norm_num)
  have hφ_cd : ContDiffOn ℝ 2 (viscAuxPhi K) (Ioi L) := by
    rw [viscAuxPhi_def]; exact contDiffOn_id.mul hK_reg
  have hφ1 : ContDiffOn ℝ 1 (deriv (viscAuxPhi K)) (Ioi L) :=
    hφ_cd.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)
  have hφ2 : ContDiffOn ℝ 0 (deriv (deriv (viscAuxPhi K))) (Ioi L) :=
    hφ1.deriv_of_isOpen isOpen_Ioi (m := 0) (by norm_num)
  have hθ_cd : ContDiffOn ℝ 2 (viscAuxTheta K) (Ioi L) := by
    rw [viscAuxTheta_def]; exact (contDiffOn_id.pow 2).mul hK_reg
  have hθ1 : ContDiffOn ℝ 1 (deriv (viscAuxTheta K)) (Ioi L) :=
    hθ_cd.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)
  have hρ1 : ContDiffOn ℝ 1 (deriv (ρ t)) U :=
    hρ_reg.deriv_of_isOpen hU (m := 1) (by norm_num)
  have hρ2 : ContDiffOn ℝ 0 (deriv (deriv (ρ t))) U :=
    hρ1.deriv_of_isOpen hU (m := 0) (by norm_num)
  have hw1 : ContDiffOn ℝ 2 (deriv (fun ξ ↦ g (v t ξ))) U :=
    hw_reg.deriv_of_isOpen hU (m := 2) (by norm_num)
  have hw2 : ContDiffOn ℝ 1 (deriv (deriv (fun ξ ↦ g (v t ξ)))) U :=
    hw1.deriv_of_isOpen hU (m := 1) (by norm_num)
  have hw3 : ContDiffOn ℝ 0 (deriv (deriv (deriv (fun ξ ↦ g (v t ξ))))) U :=
    hw2.deriv_of_isOpen hU (m := 0) (by norm_num)
  obtain ⟨M_inv, hMinv, hb_inv⟩ := h_bd
    (continuousOn_const.div (hρ_reg.continuousOn.mono hS_sub)
      fun ξ hξ ↦ (hρ_mem ξ (hS_sub hξ)).1.ne')
  obtain ⟨M_r1, hMr1, hb_r1⟩ := h_bd (hρ1.continuousOn.mono hS_sub)
  obtain ⟨M_r2, hMr2, hb_r2⟩ := h_bd (hρ2.continuousOn.mono hS_sub)
  obtain ⟨M_P2, hMP2, hb_P2⟩ := h_bd (hΦ2.continuousOn.comp hmρ_cont hmρ_into)
  obtain ⟨M_P3, hMP3, hb_P3⟩ := h_bd (hΦ3.continuousOn.comp hmρ_cont hmρ_into)
  obtain ⟨M_K0, hMK0, hb_K0⟩ := h_bd (hK_reg.continuousOn.comp hmρ_cont hmρ_into)
  obtain ⟨M_p1, hMp1, hb_p1⟩ := h_bd (hφ1.continuousOn.comp hmρ_cont hmρ_into)
  obtain ⟨M_p2, hMp2, hb_p2⟩ := h_bd (hφ2.continuousOn.comp hmρ_cont hmρ_into)
  obtain ⟨M_t1, hMt1, hb_t1⟩ := h_bd (hθ1.continuousOn.comp hmρ_cont hmρ_into)
  obtain ⟨M_w1, hMw1, hb_w1⟩ := h_bd (hw1.continuousOn.mono hS_sub)
  obtain ⟨M_w2, hMw2, hb_w2⟩ := h_bd (hw2.continuousOn.mono hS_sub)
  obtain ⟨M_w3, hMw3, hb_w3⟩ := h_bd (hw3.continuousOn.mono hS_sub)
  refine ⟨ε / 4, hr_pos, hball_sub_U, M_inv, M_r1, M_r2, M_P2, M_P3, M_K0, M_p1, M_p2, M_t1,
    M_w1, M_w2, M_w3, hMinv, hMr1, hMr2, hMP2, hMP3, hMK0, hMp1, hMp2, hMt1, hMw1, hMw2, hMw3,
    fun ξ hξ ↦ (le_abs_self _).trans (hb_inv ξ (hball_sub_S hξ)),
    fun ξ hξ ↦ hb_r1 ξ (hball_sub_S hξ), fun ξ hξ ↦ hb_r2 ξ (hball_sub_S hξ),
    fun ξ hξ ↦ hb_P2 ξ (hball_sub_S hξ), fun ξ hξ ↦ hb_P3 ξ (hball_sub_S hξ),
    fun ξ hξ ↦ hb_K0 ξ (hball_sub_S hξ), fun ξ hξ ↦ hb_p1 ξ (hball_sub_S hξ),
    fun ξ hξ ↦ hb_p2 ξ (hball_sub_S hξ), fun ξ hξ ↦ hb_t1 ξ (hball_sub_S hξ),
    fun ξ hξ ↦ hb_w1 ξ (hball_sub_S hξ), fun ξ hξ ↦ hb_w2 ξ (hball_sub_S hξ),
    fun ξ hξ ↦ hb_w3 ξ (hball_sub_S hξ)⟩

private lemma tendsto_subtype3_cast_atTop :
    Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ (n.1 : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp
    (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨⟨max 3 N, le_max_left _ _⟩, fun _ hn ↦
      le_trans (le_max_right _ _) hn⟩)

private lemma eventually_neighbor_mem_ball {L vMax t M_s x r : ℝ} (hL : 0 ≤ L) (ht : 0 < t)
    (hr : 0 < r) {x_seq v_seq : (n : ℕ) → ℝ → Fin n → ℝ}
    (hdom : ∀ n ≥ 3, ∀ τ > 0, (x_seq n τ, v_seq n τ) ∈ lineDomain n L vMax)
    (hs_bd : ∀ n ≥ 3, ∀ (k : Fin n) (hk : 0 < k.val),
      (n : ℝ) * interSpacing (x_seq n t) k hk ≤ M_s)
    {j_seq : (n : ℕ) → 3 ≤ n → {j : Fin n // 0 < j.val ∧ j.val + 1 < n}}
    (hj_tend : Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ x_seq n.1 t (j_seq n.1 n.2).1)
      atTop (𝓝 x)) :
    ∀ᶠ n : {n : ℕ // 3 ≤ n} in atTop,
      x_seq n.1 t (j_seq n.1 n.2).1 ∈ Metric.ball x (2 * r) ∧
      x_seq n.1 t ⟨(j_seq n.1 n.2).1.val - 1,
        by have := (j_seq n.1 n.2).1.isLt; omega⟩ ∈ Metric.ball x (2 * r) ∧
      x_seq n.1 t ⟨(j_seq n.1 n.2).1.val + 1,
        (j_seq n.1 n.2).2.2⟩ ∈ Metric.ball x (2 * r) := by
  have hev_ball : ∀ᶠ n : {n : ℕ // 3 ≤ n} in atTop,
      |x_seq n.1 t (j_seq n.1 n.2).1 - x| < r / 2 :=
    (hj_tend.eventually (Metric.ball_mem_nhds x (half_pos hr))).mono fun n hn ↦ by
      simpa [Metric.mem_ball, Real.dist_eq] using hn
  let N₀ : {n : ℕ // 3 ≤ n} := ⟨max 3 (Nat.ceil (2 * max M_s 0 / r) + 1), le_max_left _ _⟩
  refine (hev_ball.and (eventually_ge_atTop N₀)).mono fun n ⟨hj_dist, hnN⟩ ↦ ?_
  have hn3 : 3 ≤ n.1 := n.2
  have hn_ceil : Nat.ceil (2 * max M_s 0 / r) + 1 ≤ n.1 := le_trans (le_max_right _ _) hnN
  let j := (j_seq n.1 hn3).1
  have hjL : 0 < j.val := (j_seq n.1 hn3).2.1
  have hjR : j.val + 1 < n.1 := (j_seq n.1 hn3).2.2
  have hn_pos : (0 : ℝ) < n.1 := by exact_mod_cast (by omega : 0 < n.1)
  have hMs_over : max M_s 0 / n.1 ≤ r / 2 := by
    have hceil : 2 * max M_s 0 / r < n.1 := by
      have h1 : (Nat.ceil (2 * max M_s 0 / r) : ℝ) + 1 ≤ n.1 := by exact_mod_cast hn_ceil
      linarith [Nat.le_ceil (2 * max M_s 0 / r)]
    rw [div_le_iff₀ hn_pos]
    have hmul := (div_lt_iff₀ hr).mp hceil
    linarith
  have hsj_pos := interSpacing_pos_of_mem_lineDomain hL (hdom n.1 hn3 t ht) j hjL
  have hsj_le : interSpacing (x_seq n.1 t) j hjL ≤ max M_s 0 / n.1 := by
    rw [le_div_iff₀ hn_pos, mul_comm]
    exact (hs_bd n.1 hn3 j hjL).trans (le_max_left _ _)
  have hsnext_pos := interSpacing_pos_of_mem_lineDomain hL (hdom n.1 hn3 t ht)
    ⟨j.val + 1, hjR⟩ (Nat.zero_lt_succ j.val)
  have hsnext_le : interSpacing (x_seq n.1 t) ⟨j.val + 1, hjR⟩ (Nat.zero_lt_succ j.val) ≤
      max M_s 0 / n.1 := by
    rw [le_div_iff₀ hn_pos, mul_comm]
    exact (hs_bd n.1 hn3 ⟨j.val + 1, hjR⟩ (Nat.zero_lt_succ j.val)).trans (le_max_left _ _)
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq]; linarith
  · rw [Metric.mem_ball, Real.dist_eq]
    have hprev : x_seq n.1 t ⟨j.val - 1, by have := j.isLt; omega⟩ - x =
        (x_seq n.1 t j - x) + interSpacing (x_seq n.1 t) j hjL := by simp
    rw [hprev]
    calc |(x_seq n.1 t j - x) + interSpacing (x_seq n.1 t) j hjL|
        ≤ |x_seq n.1 t j - x| + |interSpacing (x_seq n.1 t) j hjL| := abs_add_le _ _
      _ = |x_seq n.1 t j - x| + interSpacing (x_seq n.1 t) j hjL := by rw [abs_of_pos hsj_pos]
      _ < r / 2 + max M_s 0 / n.1 := add_lt_add_of_lt_of_le hj_dist hsj_le
      _ ≤ r / 2 + r / 2 := add_le_add le_rfl hMs_over
      _ < 2 * r := by linarith
  · rw [Metric.mem_ball, Real.dist_eq]
    have hnext : x_seq n.1 t ⟨j.val + 1, hjR⟩ - x =
        (x_seq n.1 t j - x) -
          interSpacing (x_seq n.1 t) ⟨j.val + 1, hjR⟩ (Nat.zero_lt_succ j.val) := by simp
    rw [hnext]
    calc |(x_seq n.1 t j - x) -
            interSpacing (x_seq n.1 t) ⟨j.val + 1, hjR⟩ (Nat.zero_lt_succ j.val)|
        ≤ |x_seq n.1 t j - x| +
            |interSpacing (x_seq n.1 t) ⟨j.val + 1, hjR⟩ (Nat.zero_lt_succ j.val)| := by
          rw [sub_eq_add_neg]
          exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      _ = |x_seq n.1 t j - x| +
            interSpacing (x_seq n.1 t) ⟨j.val + 1, hjR⟩ (Nat.zero_lt_succ j.val) :=
          by rw [abs_of_pos hsnext_pos]
      _ < r / 2 + max M_s 0 / n.1 := add_lt_add_of_lt_of_le hj_dist hsnext_le
      _ ≤ r / 2 + r / 2 := add_le_add le_rfl hMs_over
      _ < 2 * r := by linarith

private lemma tendsto_zero_of_eventually_inv_bound {C : ℝ} {a : {n : ℕ // 3 ≤ n} → ℝ}
    (hbd : ∀ᶠ n : {n : ℕ // 3 ≤ n} in atTop, |a n| ≤ C * (n.1 : ℝ) ^ (-1 : ℝ)) :
    Tendsto a atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ C * (n.1 : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_subtype3_cast_atTop).const_mul C
  have hneg :
      Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ -(C * (n.1 : ℝ) ^ (-1 : ℝ))) atTop (𝓝 0) := by
    simpa using hpow.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hpow
    (hbd.mono fun n hn ↦ (abs_le.mp hn).1)
    (hbd.mono fun n hn ↦ (abs_le.mp hn).2)

private lemma force_ball_localization_bound {m L t M_inv M_r1 M_r2 M_P2 M_P3 M_K0 M_p1
    M_p2 M_t1 M_w1 M_w2 M_w3 M_s x r : ℝ} (hm : 0 < m) (hL : 0 < L)
    (hMinv : 0 ≤ M_inv) (hMr1 : 0 ≤ M_r1) (hMr2 : 0 ≤ M_r2) (hMP2 : 0 ≤ M_P2)
    (hMP3 : 0 ≤ M_P3) (hMK0 : 0 ≤ M_K0) (hMp1 : 0 ≤ M_p1) (hMp2 : 0 ≤ M_p2)
    (hMt1 : 0 ≤ M_t1) (hMw1 : 0 ≤ M_w1) (hMw2 : 0 ≤ M_w2) (hMw3 : 0 ≤ M_w3)
    {Φ K g : ℝ → ℝ} {ρ v : ℝ → ℝ → ℝ} {U : Set ℝ}
    (hball_sub : Metric.ball x (2 * r) ⊆ U) (hρ_range : ∀ ξ ∈ U, ρ t ξ ∈ Ioo 0 (m / L))
    (hρ_reg : ContDiffOn ℝ 2 (ρ t) U) (hw_reg : ContDiffOn ℝ 3 (fun ξ ↦ g (v t ξ)) U)
    (hΦ_reg : ContDiffOn ℝ 3 Φ (Ioi L)) (hK_reg : ContDiffOn ℝ 2 K (Ioi L))
    (hb_inv : ∀ ξ ∈ Metric.ball x (2 * r), 1 / ρ t ξ ≤ M_inv)
    (hb_r1 : ∀ ξ ∈ Metric.ball x (2 * r), |deriv (ρ t) ξ| ≤ M_r1)
    (hb_r2 : ∀ ξ ∈ Metric.ball x (2 * r), |deriv (deriv (ρ t)) ξ| ≤ M_r2)
    (hb_P2 : ∀ ξ ∈ Metric.ball x (2 * r), |deriv (deriv Φ) (m / ρ t ξ)| ≤ M_P2)
    (hb_P3 : ∀ ξ ∈ Metric.ball x (2 * r), |deriv (deriv (deriv Φ)) (m / ρ t ξ)| ≤ M_P3)
    (hb_K0 : ∀ ξ ∈ Metric.ball x (2 * r), |K (m / ρ t ξ)| ≤ M_K0)
    (hb_p1 : ∀ ξ ∈ Metric.ball x (2 * r), |deriv (viscAuxPhi K) (m / ρ t ξ)| ≤ M_p1)
    (hb_p2 : ∀ ξ ∈ Metric.ball x (2 * r), |deriv (deriv (viscAuxPhi K)) (m / ρ t ξ)| ≤ M_p2)
    (hb_t1 : ∀ ξ ∈ Metric.ball x (2 * r), |deriv (viscAuxTheta K) (m / ρ t ξ)| ≤ M_t1)
    (hb_w1 : ∀ ξ ∈ Metric.ball x (2 * r), |deriv (fun ξ' ↦ g (v t ξ')) ξ| ≤ M_w1)
    (hb_w2 : ∀ ξ ∈ Metric.ball x (2 * r), |deriv (deriv (fun ξ' ↦ g (v t ξ'))) ξ| ≤ M_w2)
    (hb_w3 : ∀ ξ ∈ Metric.ball x (2 * r),
      |deriv (deriv (deriv (fun ξ' ↦ g (v t ξ')))) ξ| ≤ M_w3)
    {n : ℕ} {vMax : ℝ} {x_n v_n : ℝ → Fin n → ℝ}
    (hdom : (x_n t, v_n t) ∈ lineDomain n L vMax)
    (j : Fin n) (hjL : 0 < j.val) (hjR : j.val + 1 < n)
    (hρ_cur : ρ t (x_n t j) = m / ((n : ℝ) * interSpacing (x_n t) j hjL))
    (hρ_next : ρ t (x_n t ⟨j.val + 1, hjR⟩) =
      m / ((n : ℝ) * interSpacing (x_n t) ⟨j.val + 1, hjR⟩ (Nat.zero_lt_succ j.val)))
    (hv_prev : v t (x_n t ⟨j.val - 1, by have := j.isLt; omega⟩) =
      v_n t ⟨j.val - 1, by have := j.isLt; omega⟩)
    (hv_cur : v t (x_n t j) = v_n t j)
    (hv_next : v t (x_n t ⟨j.val + 1, hjR⟩) = v_n t ⟨j.val + 1, hjR⟩)
    (hs_i : (n : ℝ) * interSpacing (x_n t) j hjL ≤ M_s)
    (hs_next : (n : ℝ) * interSpacing (x_n t) ⟨j.val + 1, hjR⟩ (Nat.zero_lt_succ j.val) ≤ M_s)
    (hj_ball : x_n t j ∈ Metric.ball x (2 * r))
    (hprev_ball : x_n t ⟨j.val - 1, by have := j.isLt; omega⟩ ∈ Metric.ball x (2 * r))
    (hnext_ball : x_n t ⟨j.val + 1, hjR⟩ ∈ Metric.ball x (2 * r)) :
    let w : ℝ → ℝ → ℝ := fun τ ξ ↦ g (v τ ξ)
    let C_s := m ^ 2 * M_inv ^ 3 * M_r1 +
      (m / 2 * M_inv ^ 2 * M_r2 + m * M_inv ^ 3 * M_r1 ^ 2) * M_s ^ 2
    let C_rem := (m / 2 * M_inv ^ 2 * M_r2 + m * M_inv ^ 3 * M_r1 ^ 2) * M_s ^ 2
    let C_force := (M_P2 * C_rem + (1 / 2 : ℝ) * M_P3 * C_s ^ 2) +
      (M_w1 * M_p1 * C_rem + (1 / 3 : ℝ) * M_K0 * M_w3 * M_s ^ 3 +
        (1 / 2 : ℝ) * M_w1 * M_p2 * C_s ^ 2 + (1 / 2 : ℝ) * M_w2 * M_t1 * C_s)
    let C_loc := (M_P2 + M_p1 * M_w1) * M_r1 * (m ^ 2 * M_inv ^ 4 * M_r1 * M_s)
    let target :=
      -deriv (deriv Φ) (m / ρ t (x_n t j)) * (m ^ 2 / ρ t (x_n t j) ^ 3) *
        deriv (ρ t) (x_n t j) -
      deriv (viscAuxPhi K) (m / ρ t (x_n t j)) * (m ^ 2 / ρ t (x_n t j) ^ 3) *
        deriv (w t) (x_n t j) * deriv (ρ t) (x_n t j) +
      viscAuxTheta K (m / ρ t (x_n t j)) * deriv (deriv (w t)) (x_n t j)
    |microLineForce Φ K g (x_n t) (v_n t) j - target| ≤
      (C_force + C_loc) * (n : ℝ) ^ (-1 : ℝ) := by
  intro w C_s C_rem C_force C_loc target
  let j_prev : Fin n := ⟨j.val - 1, by have := j.isLt; omega⟩
  let j_next : Fin n := ⟨j.val + 1, hjR⟩
  have hseg_prev : uIcc (x_n t j) (x_n t j + interSpacing (x_n t) j hjL) ⊆
      Metric.ball x (2 * r) := by
    have hadd : x_n t j + interSpacing (x_n t) j hjL = x_n t j_prev := by simp [j_prev]
    rw [hadd, ← segment_eq_uIcc]
    exact (convex_ball x (2 * r)).segment_subset hj_ball hprev_ball
  have hseg_next : uIcc (x_n t j)
      (x_n t j - interSpacing (x_n t) j_next (Nat.zero_lt_succ j.val)) ⊆
      Metric.ball x (2 * r) := by
    have hsub : x_n t j - interSpacing (x_n t) j_next (Nat.zero_lt_succ j.val) =
        x_n t j_next := by simp [j_next]
    rw [hsub, ← segment_eq_uIcc]
    exact (convex_ball x (2 * r)).segment_subset hj_ball hnext_ball
  have hsub_K : uIcc ((n : ℝ) * interSpacing (x_n t) j_next (Nat.zero_lt_succ j.val))
      ((n : ℝ) * interSpacing (x_n t) j hjL) ⊆ Ioi L := fun d hd ↦ by
    rcases le_total ((n : ℝ) * interSpacing (x_n t) j_next (Nat.zero_lt_succ j.val))
        ((n : ℝ) * interSpacing (x_n t) j hjL) with hle | hge
    · rw [Set.uIcc_of_le hle] at hd
      exact ((mem_lineDomain_iff.mp hdom).2 j_next (Nat.zero_lt_succ j.val)).trans_le hd.1
    · rw [Set.uIcc_of_ge hge] at hd
      exact ((mem_lineDomain_iff.mp hdom).2 j hjL).trans_le hd.1
  have hρ_pos_B : ∀ ξ ∈ Metric.ball x (2 * r), 0 < ρ t ξ :=
    fun ξ hξ ↦ (hρ_range ξ (hball_sub hξ)).1
  have hforce_bd := interp_ncc_force_bound hm hL.le hMinv hMr1 hMr2 hMP2 hMP3 hMK0 hMp1 hMp2
    hMt1 hMw1 hMw2 hMw3 hdom j hjL hjR hρ_cur hρ_next hv_prev hv_cur hv_next
    Metric.isOpen_ball hseg_prev hseg_next (hρ_reg.mono hball_sub) hρ_pos_B
    (hw_reg.mono hball_sub) isOpen_Ioi hsub_K hΦ_reg hK_reg hs_i hs_next
    hb_inv hb_r1 hb_r2 hb_P2 hb_P3 hb_w1 hb_w2 hb_w3 hb_K0 hb_p1 hb_p2 hb_t1
  have hcube_bd := interp_force_inv_cube_diff_bound hm hL.le hMinv hMr1 hdom j hjL hjR
    Metric.isOpen_ball hseg_next (hρ_reg.mono hball_sub) hρ_pos_B hs_next hb_inv hb_r1
  let target₀ :=
    -deriv (deriv Φ) (m / ρ t (x_n t j)) *
        (m ^ 2 / (ρ t (x_n t j_next) * ρ t (x_n t j) ^ 2)) * deriv (ρ t) (x_n t j) -
      deriv (viscAuxPhi K) (m / ρ t (x_n t j)) *
        (m ^ 2 / (ρ t (x_n t j_next) * ρ t (x_n t j) ^ 2)) *
        deriv (w t) (x_n t j) * deriv (ρ t) (x_n t j) +
      viscAuxTheta K (m / ρ t (x_n t j)) * deriv (deriv (w t)) (x_n t j)
  have hdiff_t : target₀ - target =
      -(deriv (deriv Φ) (m / ρ t (x_n t j)) +
          deriv (viscAuxPhi K) (m / ρ t (x_n t j)) * deriv (w t) (x_n t j)) *
        deriv (ρ t) (x_n t j) *
        (m ^ 2 / (ρ t (x_n t j_next) * ρ t (x_n t j) ^ 2) - m ^ 2 / ρ t (x_n t j) ^ 3) := by
    dsimp [target₀, target]; ring
  have hcoeff_bd : |-(deriv (deriv Φ) (m / ρ t (x_n t j)) +
      deriv (viscAuxPhi K) (m / ρ t (x_n t j)) * deriv (w t) (x_n t j)) *
      deriv (ρ t) (x_n t j)| ≤ (M_P2 + M_p1 * M_w1) * M_r1 := by
    rw [abs_mul, abs_neg]
    have hsum : |deriv (deriv Φ) (m / ρ t (x_n t j)) +
        deriv (viscAuxPhi K) (m / ρ t (x_n t j)) * deriv (w t) (x_n t j)| ≤
        M_P2 + M_p1 * M_w1 := by
      calc |deriv (deriv Φ) (m / ρ t (x_n t j)) +
              deriv (viscAuxPhi K) (m / ρ t (x_n t j)) * deriv (w t) (x_n t j)|
          ≤ |deriv (deriv Φ) (m / ρ t (x_n t j))| +
              |deriv (viscAuxPhi K) (m / ρ t (x_n t j))| * |deriv (w t) (x_n t j)| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ M_P2 + M_p1 * M_w1 :=
            add_le_add (hb_P2 _ hj_ball)
              (mul_le_mul (hb_p1 _ hj_ball) (hb_w1 _ hj_ball) (abs_nonneg _) hMp1)
    exact mul_le_mul hsum (hb_r1 _ hj_ball) (abs_nonneg _) (by positivity)
  have hloc_bd : |target₀ - target| ≤ C_loc * (n : ℝ) ^ (-1 : ℝ) := by
    rw [hdiff_t, abs_mul]
    calc |-(deriv (deriv Φ) (m / ρ t (x_n t j)) +
              deriv (viscAuxPhi K) (m / ρ t (x_n t j)) * deriv (w t) (x_n t j)) *
            deriv (ρ t) (x_n t j)| *
          |m ^ 2 / (ρ t (x_n t j_next) * ρ t (x_n t j) ^ 2) - m ^ 2 / ρ t (x_n t j) ^ 3|
        ≤ ((M_P2 + M_p1 * M_w1) * M_r1) *
            ((m ^ 2 * M_inv ^ 4 * M_r1 * M_s) * (n : ℝ) ^ (-1 : ℝ)) :=
          mul_le_mul hcoeff_bd hcube_bd (abs_nonneg _) (by positivity)
      _ = C_loc * (n : ℝ) ^ (-1 : ℝ) := by dsimp [C_loc]; ring
  have hsplit : microLineForce Φ K g (x_n t) (v_n t) j - target =
      (microLineForce Φ K g (x_n t) (v_n t) j - target₀) + (target₀ - target) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans
    ((add_le_add hforce_bd hloc_bd).trans_eq (by dsimp [C_force, C_loc]; ring))

end ContinuityLocalization

/-! ### 2. Passage to the PRCC Macroscopic PDE System (`(4.3)`–`(4.4)`) -/

section PRCCLimit

/-- Passage to the limit `n → ∞` yielding `SatisfiesMacroPRCC` (`\eqref{GrindEQ__4_3_}`–
`\eqref{GrindEQ__4_4_}`) on the induced traffic fluid
`(inducedViscosity m K, inducedPressure m z Φ)`
from sequences of 1D longitudinal PRCC solutions `IsMicroLinePRCCSol`. -/
theorem tendsto_macroPRCC_of_interp {m z L vMax vStar : ℝ} (hm : 0 < m) (hL : 0 < L)
    {Φ K f g : ℝ → ℝ} {x_seq v_seq : (n : ℕ) → ℝ → Fin n → ℝ} {ρ v : ℝ → ℝ → ℝ}
    {I U : ℝ → Set ℝ}
    (hsol : ∀ n ≥ 3, IsMicroLinePRCCSol L vMax vStar Φ K f g (x_seq n) (v_seq n))
    (hρ_interp : ∀ n ≥ 3, ∀ t > 0, ∀ (i : Fin n) (hi : 0 < i.val),
      ρ t (x_seq n t i) = m / ((n : ℝ) * interSpacing (x_seq n t) i hi))
    (hv_interp : ∀ n ≥ 3, ∀ t > 0, ∀ i : Fin n, v t (x_seq n t i) = v_seq n t i)
    (hU_open : ∀ t > 0, IsOpen (U t))
    (hU_sub : ∀ n ≥ 3, ∀ t > 0, ∀ i : Fin n, x_seq n t i ∈ U t)
    (hU_conv : ∀ t > 0, Convex ℝ (U t))
    (hI_sub : ∀ t > 0, I t ⊆ U t)
    (hρ_range : ∀ t > 0, ∀ x ∈ U t, ρ t x ∈ Ioo 0 (m / L))
    (hv_range : ∀ t > 0, ∀ x ∈ I t, v t x ∈ Ioo 0 vMax)
    (hρ_diff_t : ∀ t > 0, ∀ x ∈ U t, DifferentiableAt ℝ (Function.uncurry ρ) (t, x))
    (hv_diff_t : ∀ t > 0, ∀ x ∈ U t, DifferentiableAt ℝ (Function.uncurry v) (t, x))
    (hρ_reg_x : ∀ t > 0, ContDiffOn ℝ 2 (ρ t) (U t))
    (hρ_cont_t : ∀ t > 0, ContinuousOn (fun x ↦ deriv (fun τ ↦ ρ τ x) t) (U t))
    (hv_reg_x : ∀ t > 0, ContDiffOn ℝ 2 (v t) (U t))
    (hv_cont_t : ∀ t > 0, ContinuousOn (fun x ↦ deriv (fun τ ↦ v τ x) t) (U t))
    (hg_reg : ContDiff ℝ 1 g)
    (hw_reg_x : ∀ t > 0, ContDiffOn ℝ 3 (fun ξ ↦ g (v t ξ)) (U t))
    (hΦ_reg : ContDiffOn ℝ 3 Φ (Ioi L)) (hK_reg : ContDiffOn ℝ 2 K (Ioi L))
    (hf_cont : Continuous f)
    (hs_bd : ∀ t > 0, ∃ M_s, ∀ n ≥ 3, ∀ (i : Fin n) (hi : 0 < i.val),
      (n : ℝ) * interSpacing (x_seq n t) i hi ≤ M_s)
    (hv2_bd : ∀ t > 0, ∃ M_v2 ≥ 0, ∀ x ∈ U t, |deriv (deriv (v t)) x| ≤ M_v2)
    (happrox : ∀ t > 0, ∀ x ∈ I t, ∃ i_seq : (n : ℕ) → 3 ≤ n → Fin n,
      Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ x_seq n.1 t (i_seq n.1 n.2)) atTop (𝓝 x)) :
    SatisfiesMacroPRCC (m / L) vMax vStar (inducedViscosity m K) (inducedPressure m z Φ)
      f g ρ v I := by
  have hdom : ∀ n ≥ 3, ∀ t > 0, (x_seq n t, v_seq n t) ∈ lineDomain n L vMax :=
    fun n hn t ht ↦ ((isMicroLinePRCCSol_iff L vMax vStar Φ K f g (x_seq n) (v_seq n)).mp
      (hsol n hn)).1 t ht
  have hx_der : ∀ n ≥ 3, ∀ t > 0, ∀ i : Fin n,
      HasDerivAt (fun τ ↦ x_seq n τ i) (v_seq n t i) t :=
    fun n hn t ht i ↦ ((isMicroLinePRCCSol_iff L vMax vStar Φ K f g (x_seq n) (v_seq n)).mp
      (hsol n hn)).2.1 t ht i
  have hcont_pde := tendsto_continuityPDE_of_interp hm hL.le hdom hx_der hρ_interp hv_interp
    hU_open hU_sub hU_conv hI_sub hρ_diff_t hρ_reg_x hρ_cont_t hv_reg_x hs_bd hv2_bd happrox
  rw [satisfiesMacroPRCC_iff]
  refine ⟨fun t ht x hx ↦ ⟨hρ_range t ht x (hI_sub t ht hx), hv_range t ht x hx⟩,
    hcont_pde, fun t ht x hx ↦ ?_⟩
  obtain ⟨i_seq, hi_tend⟩ := happrox t ht x hx
  obtain ⟨M_s, hMs⟩ := hs_bd t ht
  obtain ⟨j_seq, hj_tend⟩ := tendsto_shifted_interior_seq hL.le hdom ht hMs hi_tend
  obtain ⟨r, hr_pos, hball_sub, M_inv, M_r1, M_r2, M_P2, M_P3, M_K0, M_p1, M_p2, M_t1, M_w1,
      M_w2, M_w3, hMinv, hMr1, hMr2, hMP2, hMP3, hMK0, hMp1, hMp2, hMt1, hMw1, hMw2, hMw3,
      hb_inv, hb_r1, hb_r2, hb_P2, hb_P3, hb_K0, hb_p1, hb_p2, hb_t1, hb_w1, hb_w2, hb_w3⟩ :=
    exists_uIcc_local_bounds hL (hU_open t ht) (hI_sub t ht hx) (hρ_range t ht)
      (hρ_reg_x t ht) (hw_reg_x t ht) hΦ_reg hK_reg
  let x_eval : {n : ℕ // 3 ≤ n} → ℝ := fun n ↦ x_seq n.1 t (j_seq n.1 n.2).1
  let L_op : ℝ → ℝ := fun y ↦
    macroQ vMax vStar (v t y) * deriv (fun τ ↦ v τ y) t +
      macroQ vMax vStar (v t y) * v t y * deriv (v t) y
  let R_op : ℝ → ℝ := fun y ↦
    -f (v t y - vStar) +
      (-deriv (deriv Φ) (m / ρ t y) * (m ^ 2 / ρ t y ^ 3) * deriv (ρ t) y -
        deriv (viscAuxPhi K) (m / ρ t y) * (m ^ 2 / ρ t y ^ 3) *
          deriv (fun ξ ↦ g (v t ξ)) y * deriv (ρ t) y +
        viscAuxTheta K (m / ρ t y) * deriv (deriv (fun ξ ↦ g (v t ξ))) y)
  have hL_cont : ContinuousAt L_op x := by
    have hv_x_cont : ContinuousAt (v t) x :=
      ((hv_reg_x t ht).continuousOn x (hI_sub t ht hx)).continuousAt
        ((hU_open t ht).mem_nhds (hI_sub t ht hx))
    have hq_cont : ContinuousAt (fun y ↦ macroQ vMax vStar (v t y)) x :=
      ((contDiffOn_macroQ vMax vStar).continuousOn (v t x) (hv_range t ht x hx)).continuousAt
        (isOpen_Ioo.mem_nhds (hv_range t ht x hx)) |>.comp hv_x_cont
    have hvt_cont : ContinuousAt (fun y ↦ deriv (fun τ ↦ v τ y) t) x :=
      (hv_cont_t t ht x (hI_sub t ht hx)).continuousAt ((hU_open t ht).mem_nhds (hI_sub t ht hx))
    have hvx_cont : ContinuousAt (deriv (v t)) x :=
      (((hv_reg_x t ht).deriv_of_isOpen (hU_open t ht) (m := 1) (by norm_num)).continuousOn x
        (hI_sub t ht hx)).continuousAt ((hU_open t ht).mem_nhds (hI_sub t ht hx))
    exact (hq_cont.mul hvt_cont).add ((hq_cont.mul hv_x_cont).mul hvx_cont)
  have hR_cont : ContinuousAt R_op x := by
    have hv_x_cont : ContinuousAt (v t) x :=
      ((hv_reg_x t ht).continuousOn x (hI_sub t ht hx)).continuousAt
        ((hU_open t ht).mem_nhds (hI_sub t ht hx))
    have hf_c : ContinuousAt (fun y ↦ -f (v t y - vStar)) x :=
      (hf_cont.continuousAt.comp (hv_x_cont.sub continuousAt_const)).neg
    have hF_c := continuousAt_expanded_force hL (hU_open t ht) (hI_sub t ht hx) (hρ_range t ht)
      (hρ_reg_x t ht) ((hw_reg_x t ht).of_le (by norm_num)) hΦ_reg hK_reg
    exact hf_c.add hF_c
  let C_s : ℝ := m ^ 2 * M_inv ^ 3 * M_r1 +
    (m / 2 * M_inv ^ 2 * M_r2 + m * M_inv ^ 3 * M_r1 ^ 2) * M_s ^ 2
  let C_rem : ℝ := (m / 2 * M_inv ^ 2 * M_r2 + m * M_inv ^ 3 * M_r1 ^ 2) * M_s ^ 2
  let C_force : ℝ := (M_P2 * C_rem + (1 / 2 : ℝ) * M_P3 * C_s ^ 2) +
    (M_w1 * M_p1 * C_rem + (1 / 3 : ℝ) * M_K0 * M_w3 * M_s ^ 3 +
      (1 / 2 : ℝ) * M_w1 * M_p2 * C_s ^ 2 + (1 / 2 : ℝ) * M_w2 * M_t1 * C_s)
  let C_loc : ℝ := (M_P2 + M_p1 * M_w1) * M_r1 * (m ^ 2 * M_inv ^ 4 * M_r1 * M_s)
  have hev_mem := eventually_neighbor_mem_ball hL.le ht hr_pos hdom hMs hj_tend
  have hdiff_zero :
      Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ L_op (x_eval n) - R_op (x_eval n)) atTop (𝓝 0) := by
    refine tendsto_zero_of_eventually_inv_bound (C := C_force + C_loc)
      (hev_mem.mono fun n hmem ↦ ?_)
    rcases hmem with ⟨hj_ball, hprev_ball, hnext_ball⟩
    have hn3 := n.2
    let j := (j_seq n.1 hn3).1
    have hjL : 0 < j.val := (j_seq n.1 hn3).2.1
    have hjR : j.val + 1 < n.1 := (j_seq n.1 hn3).2.2
    let j_prev : Fin n.1 := ⟨j.val - 1, by have := j.isLt; omega⟩
    let j_next : Fin n.1 := ⟨j.val + 1, hjR⟩
    have hconv := interp_prcc_convective_identity (hsol n.1 hn3) ht j hjL hjR
      (hv_diff_t t ht _ (hU_sub n.1 hn3 t ht j)) fun τ hτ ↦ hv_interp n.1 hn3 τ hτ j
    have hconv' : L_op (x_seq n.1 t j) =
        -f (v t (x_seq n.1 t j) - vStar) +
          microLineForce Φ K g (x_seq n.1 t) (v_seq n.1 t) j := by
      rw [microLineForce_interior Φ K g (x_seq n.1 t) (v_seq n.1 t) j hjL hjR]
      dsimp [L_op]; linear_combination hconv
    have hloc := force_ball_localization_bound hm hL hMinv hMr1 hMr2 hMP2 hMP3 hMK0 hMp1 hMp2
      hMt1 hMw1 hMw2 hMw3 hball_sub (hρ_range t ht) (hρ_reg_x t ht) (hw_reg_x t ht) hΦ_reg
      hK_reg hb_inv hb_r1 hb_r2 hb_P2 hb_P3 hb_K0 hb_p1 hb_p2 hb_t1 hb_w1 hb_w2 hb_w3
      (hdom n.1 hn3 t ht) j hjL hjR (hρ_interp n.1 hn3 t ht j hjL)
      (hρ_interp n.1 hn3 t ht j_next (Nat.zero_lt_succ j.val))
      (hv_interp n.1 hn3 t ht j_prev) (hv_interp n.1 hn3 t ht j)
      (hv_interp n.1 hn3 t ht j_next) (hMs n.1 hn3 j hjL)
      (hMs n.1 hn3 j_next (Nat.zero_lt_succ j.val)) hj_ball hprev_ball hnext_ball
    have hgoal_eq :
        (-f (v t (x_seq n.1 t j) - vStar) +
            microLineForce Φ K g (x_seq n.1 t) (v_seq n.1 t) j) -
          R_op (x_seq n.1 t j) =
        microLineForce Φ K g (x_seq n.1 t) (v_seq n.1 t) j -
          (-deriv (deriv Φ) (m / ρ t (x_seq n.1 t j)) * (m ^ 2 / ρ t (x_seq n.1 t j) ^ 3) *
              deriv (ρ t) (x_seq n.1 t j) -
            deriv (viscAuxPhi K) (m / ρ t (x_seq n.1 t j)) *
              (m ^ 2 / ρ t (x_seq n.1 t j) ^ 3) *
              deriv (fun ξ ↦ g (v t ξ)) (x_seq n.1 t j) * deriv (ρ t) (x_seq n.1 t j) +
            viscAuxTheta K (m / ρ t (x_seq n.1 t j)) *
              deriv (deriv (fun ξ ↦ g (v t ξ))) (x_seq n.1 t j)) := by
      dsimp [R_op]; ring
    change |L_op (x_seq n.1 t j) - R_op (x_seq n.1 t j)| ≤ (C_force + C_loc) * (n.1 : ℝ) ^ (-1 : ℝ)
    rw [hconv', hgoal_eq]
    exact hloc
  have hlim_eq : L_op x = R_op x := by
    have hL_lim : Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ L_op (x_eval n)) atTop (𝓝 (L_op x)) :=
      hL_cont.tendsto.comp hj_tend
    have hR_lim : Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ R_op (x_eval n)) atTop (𝓝 (R_op x)) :=
      hR_cont.tendsto.comp hj_tend
    have hsub := hL_lim.sub hR_lim
    have h0 := tendsto_nhds_unique hsub hdiff_zero
    linarith
  have hexp := macroForceTerm_eq_expanded (z := z) hm hL (hU_open t ht) (hI_sub t ht hx)
    (hρ_range t ht) (hρ_reg_x t ht) (hv_reg_x t ht) hg_reg ((hw_reg_x t ht).of_le (by norm_num))
    hΦ_reg hK_reg
  rw [macroForceTerm_def] at hexp
  have hgoal := hlim_eq
  dsimp [L_op, R_op] at hgoal
  linear_combination hgoal - hexp

end PRCCLimit

/-! ### 3. Passage to the NCC Macroscopic PDE System (`(4.3)`, `(4.6)`, `(A.28)`–`(A.31)`) -/

section NCCLimit

/-- Passage to the limit `n → ∞` yielding `SatisfiesMacroNCC` (`\eqref{GrindEQ__4_3_}`,
`\eqref{GrindEQ__4_6_}`) on the induced traffic fluid
`(inducedViscosity m K, inducedPressure m z Φ)`
from sequences of 1D longitudinal NCC solutions `IsMicroLineNCCSol` and an $\mathbb{R}$-valued
spatially continuous interpolating interaction force `G` (`\eqref{A.28}`). -/
theorem tendsto_macroNCC_of_interp {m z L vMax vStar γ : ℝ} (hm : 0 < m) (hL : 0 < L)
    {Φ K r g : ℝ → ℝ} {x_seq v_seq : (n : ℕ) → ℝ → Fin n → ℝ} {ρ v G : ℝ → ℝ → ℝ}
    {I U : ℝ → Set ℝ}
    (hsol : ∀ n ≥ 3, IsMicroLineNCCSol L vMax vStar γ Φ K r g (x_seq n) (v_seq n))
    (hρ_interp : ∀ n ≥ 3, ∀ t > 0, ∀ (i : Fin n) (hi : 0 < i.val),
      ρ t (x_seq n t i) = m / ((n : ℝ) * interSpacing (x_seq n t) i hi))
    (hv_interp : ∀ n ≥ 3, ∀ t > 0, ∀ i : Fin n, v t (x_seq n t i) = v_seq n t i)
    (hG_interp : ∀ n ≥ 3, ∀ t > 0, ∀ i : Fin n,
      G t (x_seq n t i) = microLineForce Φ K g (x_seq n t) (v_seq n t) i)
    (hU_open : ∀ t > 0, IsOpen (U t))
    (hU_sub : ∀ n ≥ 3, ∀ t > 0, ∀ i : Fin n, x_seq n t i ∈ U t)
    (hU_conv : ∀ t > 0, Convex ℝ (U t))
    (hI_sub : ∀ t > 0, I t ⊆ U t)
    (hρ_range : ∀ t > 0, ∀ x ∈ U t, ρ t x ∈ Ioo 0 (m / L))
    (hv_range : ∀ t > 0, ∀ x ∈ I t, v t x ∈ Ioo 0 vMax)
    (hρ_diff_t : ∀ t > 0, ∀ x ∈ U t, DifferentiableAt ℝ (Function.uncurry ρ) (t, x))
    (hv_diff_t : ∀ t > 0, ∀ x ∈ U t, DifferentiableAt ℝ (Function.uncurry v) (t, x))
    (hρ_reg_x : ∀ t > 0, ContDiffOn ℝ 2 (ρ t) (U t))
    (hρ_cont_t : ∀ t > 0, ContinuousOn (fun x ↦ deriv (fun τ ↦ ρ τ x) t) (U t))
    (hv_reg_x : ∀ t > 0, ContDiffOn ℝ 2 (v t) (U t))
    (hv_cont_t : ∀ t > 0, ContinuousOn (fun x ↦ deriv (fun τ ↦ v τ x) t) (U t))
    (hG_cont_x : ∀ t > 0, ContinuousOn (G t) (U t))
    (hg_reg : ContDiff ℝ 1 g)
    (hw_reg_x : ∀ t > 0, ContDiffOn ℝ 3 (fun ξ ↦ g (v t ξ)) (U t))
    (hΦ_reg : ContDiffOn ℝ 3 Φ (Ioi L)) (hK_reg : ContDiffOn ℝ 2 K (Ioi L))
    (hr_cont : Continuous r)
    (hs_bd : ∀ t > 0, ∃ M_s, ∀ n ≥ 3, ∀ (i : Fin n) (hi : 0 < i.val),
      (n : ℝ) * interSpacing (x_seq n t) i hi ≤ M_s)
    (hv2_bd : ∀ t > 0, ∃ M_v2 ≥ 0, ∀ x ∈ U t, |deriv (deriv (v t)) x| ≤ M_v2)
    (happrox : ∀ t > 0, ∀ x ∈ I t, ∃ i_seq : (n : ℕ) → 3 ≤ n → Fin n,
      Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ x_seq n.1 t (i_seq n.1 n.2)) atTop (𝓝 x)) :
    SatisfiesMacroNCC (m / L) vMax vStar γ (inducedViscosity m K) (inducedPressure m z Φ)
      r g ρ v I := by
  have hdom : ∀ n ≥ 3, ∀ t > 0, (x_seq n t, v_seq n t) ∈ lineDomain n L vMax :=
    fun n hn t ht ↦ ((isMicroLineNCCSol_iff L vMax vStar γ Φ K r g (x_seq n) (v_seq n)).mp
      (hsol n hn)).1 t ht
  have hx_der : ∀ n ≥ 3, ∀ t > 0, ∀ i : Fin n,
      HasDerivAt (fun τ ↦ x_seq n τ i) (v_seq n t i) t :=
    fun n hn t ht i ↦ ((isMicroLineNCCSol_iff L vMax vStar γ Φ K r g (x_seq n) (v_seq n)).mp
      (hsol n hn)).2.1 t ht i
  have hcont_pde := tendsto_continuityPDE_of_interp hm hL.le hdom hx_der hρ_interp hv_interp
    hU_open hU_sub hU_conv hI_sub hρ_diff_t hρ_reg_x hρ_cont_t hv_reg_x hs_bd hv2_bd happrox
  rw [satisfiesMacroNCC_iff]
  refine ⟨fun t ht x hx ↦ ⟨hρ_range t ht x (hI_sub t ht hx), hv_range t ht x hx⟩,
    hcont_pde, fun t ht x hx ↦ ?_⟩
  rw [satisfiesMacroNCC_momentum_iff_macroForceTerm]
  obtain ⟨i_seq, hi_tend⟩ := happrox t ht x hx
  obtain ⟨M_s, hMs⟩ := hs_bd t ht
  obtain ⟨j_seq, hj_tend⟩ := tendsto_shifted_interior_seq hL.le hdom ht hMs hi_tend
  obtain ⟨r₀, hr_pos, hball_sub, M_inv, M_r1, M_r2, M_P2, M_P3, M_K0, M_p1, M_p2, M_t1, M_w1,
      M_w2, M_w3, hMinv, hMr1, hMr2, hMP2, hMP3, hMK0, hMp1, hMp2, hMt1, hMw1, hMw2, hMw3,
      hb_inv, hb_r1, hb_r2, hb_P2, hb_P3, hb_K0, hb_p1, hb_p2, hb_t1, hb_w1, hb_w2, hb_w3⟩ :=
    exists_uIcc_local_bounds hL (hU_open t ht) (hI_sub t ht hx) (hρ_range t ht)
      (hρ_reg_x t ht) (hw_reg_x t ht) hΦ_reg hK_reg
  let x_eval : {n : ℕ // 3 ≤ n} → ℝ := fun n ↦ x_seq n.1 t (j_seq n.1 n.2).1
  let G_exp : ℝ → ℝ := fun y ↦
    -deriv (deriv Φ) (m / ρ t y) * (m ^ 2 / ρ t y ^ 3) * deriv (ρ t) y -
      deriv (viscAuxPhi K) (m / ρ t y) * (m ^ 2 / ρ t y ^ 3) *
        deriv (fun ξ ↦ g (v t ξ)) y * deriv (ρ t) y +
      viscAuxTheta K (m / ρ t y) * deriv (deriv (fun ξ ↦ g (v t ξ))) y
  have hG_exp_cont : ContinuousAt G_exp x :=
    continuousAt_expanded_force hL (hU_open t ht) (hI_sub t ht hx) (hρ_range t ht)
      (hρ_reg_x t ht) ((hw_reg_x t ht).of_le (by norm_num)) hΦ_reg hK_reg
  have hG_cont_at : ContinuousAt (G t) x :=
    (hG_cont_x t ht x (hI_sub t ht hx)).continuousAt ((hU_open t ht).mem_nhds (hI_sub t ht hx))
  let C_s : ℝ := m ^ 2 * M_inv ^ 3 * M_r1 +
    (m / 2 * M_inv ^ 2 * M_r2 + m * M_inv ^ 3 * M_r1 ^ 2) * M_s ^ 2
  let C_rem : ℝ := (m / 2 * M_inv ^ 2 * M_r2 + m * M_inv ^ 3 * M_r1 ^ 2) * M_s ^ 2
  let C_force : ℝ := (M_P2 * C_rem + (1 / 2 : ℝ) * M_P3 * C_s ^ 2) +
    (M_w1 * M_p1 * C_rem + (1 / 3 : ℝ) * M_K0 * M_w3 * M_s ^ 3 +
      (1 / 2 : ℝ) * M_w1 * M_p2 * C_s ^ 2 + (1 / 2 : ℝ) * M_w2 * M_t1 * C_s)
  let C_loc : ℝ := (M_P2 + M_p1 * M_w1) * M_r1 * (m ^ 2 * M_inv ^ 4 * M_r1 * M_s)
  have hev_mem := eventually_neighbor_mem_ball hL.le ht hr_pos hdom hMs hj_tend
  have hG_diff_zero :
      Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ G t (x_eval n) - G_exp (x_eval n)) atTop (𝓝 0) := by
    refine tendsto_zero_of_eventually_inv_bound (C := C_force + C_loc)
      (hev_mem.mono fun n hmem ↦ ?_)
    rcases hmem with ⟨hj_ball, hprev_ball, hnext_ball⟩
    have hn3 := n.2
    let j := (j_seq n.1 hn3).1
    have hjL : 0 < j.val := (j_seq n.1 hn3).2.1
    have hjR : j.val + 1 < n.1 := (j_seq n.1 hn3).2.2
    let j_prev : Fin n.1 := ⟨j.val - 1, by have := j.isLt; omega⟩
    let j_next : Fin n.1 := ⟨j.val + 1, hjR⟩
    have hloc := force_ball_localization_bound hm hL hMinv hMr1 hMr2 hMP2 hMP3 hMK0 hMp1 hMp2
      hMt1 hMw1 hMw2 hMw3 hball_sub (hρ_range t ht) (hρ_reg_x t ht) (hw_reg_x t ht) hΦ_reg
      hK_reg hb_inv hb_r1 hb_r2 hb_P2 hb_P3 hb_K0 hb_p1 hb_p2 hb_t1 hb_w1 hb_w2 hb_w3
      (hdom n.1 hn3 t ht) j hjL hjR (hρ_interp n.1 hn3 t ht j hjL)
      (hρ_interp n.1 hn3 t ht j_next (Nat.zero_lt_succ j.val))
      (hv_interp n.1 hn3 t ht j_prev) (hv_interp n.1 hn3 t ht j)
      (hv_interp n.1 hn3 t ht j_next) (hMs n.1 hn3 j hjL)
      (hMs n.1 hn3 j_next (Nat.zero_lt_succ j.val)) hj_ball hprev_ball hnext_ball
    change |G t (x_seq n.1 t j) - G_exp (x_seq n.1 t j)| ≤ (C_force + C_loc) * (n.1 : ℝ) ^ (-1 : ℝ)
    rw [hG_interp n.1 hn3 t ht j]; exact hloc
  have hG_eq_exp : G t x = G_exp x := by
    have h1 := hG_cont_at.tendsto.comp hj_tend
    have h2 := hG_exp_cont.tendsto.comp hj_tend
    linarith [tendsto_nhds_unique (h1.sub h2) hG_diff_zero]
  have hexp := macroForceTerm_eq_expanded (z := z) hm hL (hU_open t ht) (hI_sub t ht hx)
    (hρ_range t ht) (hρ_reg_x t ht) (hv_reg_x t ht) hg_reg ((hw_reg_x t ht).of_le (by norm_num))
    hΦ_reg hK_reg
  have hG_eq_macro : G t x =
      macroForceTerm (inducedViscosity m K) (inducedPressure m z Φ) g ρ v t x := by
    exact hG_eq_exp.trans hexp.symm
  let L_op : ℝ → ℝ := fun y ↦ deriv (fun τ ↦ v τ y) t + v t y * deriv (v t) y
  let R_op : ℝ → ℝ := fun y ↦
    G t y - (γ + macroRelaxGain vMax vStar r (G t y)) * (v t y - vStar)
  have hL_cont : ContinuousAt L_op x := by
    have hv_x_cont : ContinuousAt (v t) x :=
      ((hv_reg_x t ht).continuousOn x (hI_sub t ht hx)).continuousAt
        ((hU_open t ht).mem_nhds (hI_sub t ht hx))
    have hvt_cont : ContinuousAt (fun y ↦ deriv (fun τ ↦ v τ y) t) x :=
      (hv_cont_t t ht x (hI_sub t ht hx)).continuousAt ((hU_open t ht).mem_nhds (hI_sub t ht hx))
    have hvx_cont : ContinuousAt (deriv (v t)) x :=
      (((hv_reg_x t ht).deriv_of_isOpen (hU_open t ht) (m := 1) (by norm_num)).continuousOn x
        (hI_sub t ht hx)).continuousAt ((hU_open t ht).mem_nhds (hI_sub t ht hx))
    exact hvt_cont.add (hv_x_cont.mul hvx_cont)
  have hR_cont : ContinuousAt R_op x := by
    have hv_x_cont : ContinuousAt (v t) x :=
      ((hv_reg_x t ht).continuousOn x (hI_sub t ht hx)).continuousAt
        ((hU_open t ht).mem_nhds (hI_sub t ht hx))
    have hh_cont : Continuous (macroRelaxGain vMax vStar r) := by
      rw [show macroRelaxGain vMax vStar r =
          fun s ↦ (vMax * r s) / (vStar * (vMax - vStar)) - s / vStar from
        funext (macroRelaxGain_def vMax vStar r)]
      exact ((continuous_const.mul hr_cont).div_const _).sub (continuous_id.div_const _)
    exact hG_cont_at.sub
      ((continuousAt_const.add (hh_cont.continuousAt.comp hG_cont_at)).mul
        (hv_x_cont.sub continuousAt_const))
  have hEq_ev : ∀ᶠ n : {n : ℕ // 3 ≤ n} in atTop, L_op (x_eval n) = R_op (x_eval n) := by
    refine Eventually.of_forall fun n ↦ ?_
    have hn := n.2
    let j := (j_seq n.1 hn).1
    have hjL : 0 < j.val := (j_seq n.1 hn).2.1
    have hconv := interp_ncc_convective_identity (hsol n.1 hn) ht j
      (hv_diff_t t ht _ (hU_sub n.1 hn t ht j)) fun τ hτ ↦ hv_interp n.1 hn τ hτ j
    change L_op (x_seq n.1 t j) = R_op (x_seq n.1 t j)
    dsimp [L_op, R_op]
    rw [hG_interp n.1 hn t ht j]
    exact hconv
  have hlim_L : Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ L_op (x_eval n)) atTop (𝓝 (L_op x)) :=
    hL_cont.tendsto.comp hj_tend
  have hlim_R : Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ R_op (x_eval n)) atTop (𝓝 (R_op x)) :=
    hR_cont.tendsto.comp hj_tend
  have hlim_LR : Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ L_op (x_eval n)) atTop (𝓝 (R_op x)) :=
    hlim_R.congr' (hEq_ev.mono fun _ h ↦ h.symm)
  have hfinal := tendsto_nhds_unique hlim_L hlim_LR
  dsimp [L_op, R_op] at hfinal
  rwa [hG_eq_macro] at hfinal

end NCCLimit

/-! ### 4. Joint Non-Vacuity Witness on a Nonempty Moving Spatial Interval -/

section NonVacuity

private lemma deriv_eq_zero_of_eq_zero_on_Ioi {a d : ℝ} {φ : ℝ → ℝ} (had : a < d)
    (hcut : ∀ y ≥ a, φ y = 0) : deriv φ d = 0 :=
  ((hasDerivAt_const d (0 : ℝ)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds had) fun _ hy ↦
      hcut _ hy.le)).deriv

/-- Concrete joint non-vacuity witness showing that all hypotheses of
`tendsto_continuityPDE_of_interp`, `tendsto_macroPRCC_of_interp`, and
`tendsto_macroNCC_of_interp` hold simultaneously on the nonempty open spatial interval
`I t = Ioo (2 * t - 2) (2 * t)` via uniform traveling trajectories on the admissible fluid
`(artificialFluidPotential 1 (3 / 2), artificialFluidKernel 1 (3 / 2))`. -/
theorem macro_continuum_limit_joint_nonvacuity :
    let Φ := artificialFluidPotential 1 (3 / 2)
    let K := artificialFluidKernel 1 (3 / 2)
    let f : ℝ → ℝ := id
    let r : ℝ → ℝ := fun s ↦ max 0 s
    let g : ℝ → ℝ := id
    let x_seq : (n : ℕ) → ℝ → Fin n → ℝ := fun n t i ↦ 2 * t - (i.val : ℝ) * (2 / n)
    let v_seq : (n : ℕ) → ℝ → Fin n → ℝ := fun _ _ _ ↦ 2
    let ρ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let v : ℝ → ℝ → ℝ := fun _ _ ↦ 2
    let G : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let I : ℝ → Set ℝ := fun t ↦ Ioo (2 * t - 2) (2 * t)
    (∀ n ≥ 3, IsMicroLinePRCCSol 1 4 2 Φ K f g (x_seq n) (v_seq n)) ∧
    (∀ n ≥ 3, IsMicroLineNCCSol 1 4 2 1 Φ K r g (x_seq n) (v_seq n)) ∧
    (∀ n ≥ 3, ∀ t > 0, ∀ i : Fin n,
      G t (x_seq n t i) = microLineForce Φ K g (x_seq n t) (v_seq n t) i) ∧
    (∀ t > 0, (I t).Nonempty) ∧
    SatisfiesContinuityPDE ρ v I ∧
    SatisfiesMacroPRCC (2 / 1) 4 2 (inducedViscosity 2 K) (inducedPressure 2 0 Φ) f g ρ v I ∧
    SatisfiesMacroNCC (2 / 1) 4 2 1 (inducedViscosity 2 K) (inducedPressure 2 0 Φ)
      r g ρ v I := by
  intro Φ K f r g x_seq v_seq ρ v G I
  have hadm := artificialFluid_microscopic_admissible (L := 1) (lam := 3 / 2) (by norm_num)
  have hΦ_reg : ContDiffOn ℝ 3 Φ (Ioi 1) := hadm.1
  have hK_reg : ContDiffOn ℝ 2 K (Ioi 1) := hadm.2.2.2.2.2.1
  have hΦ_deriv2 : deriv Φ 2 = 0 :=
    deriv_eq_zero_of_eq_zero_on_Ioi (a := 3 / 2) (by norm_num) hadm.2.2.2.1
  have hK2 : K 2 = 0 := hadm.2.2.2.2.2.2.2 2 (by norm_num)
  have hspacing : ∀ n ≥ 3, ∀ t (i : Fin n) (hi : 0 < i.val),
      (n : ℝ) * interSpacing (x_seq n t) i hi = 2 := by
    intro n hn t i hi
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 := by
      rw [Nat.cast_sub hi]; norm_num
    rw [interSpacing_apply]
    dsimp [x_seq]
    rw [hcast]
    field_simp [hn_ne]
    ring
  have hdom : ∀ n ≥ 3, ∀ t > 0, (x_seq n t, v_seq n t) ∈ lineDomain n 1 4 := by
    intro n hn t _
    rw [mem_lineDomain_iff]
    refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun i hi ↦ ?_⟩
    rw [hspacing n hn t i hi]; norm_num
  have hx_der : ∀ n ≥ 3, ∀ t > 0, ∀ i : Fin n,
      HasDerivAt (fun τ ↦ x_seq n τ i) (v_seq n t i) t := by
    intro n _ t _ i
    dsimp [x_seq, v_seq]
    exact (((hasDerivAt_id' t).const_mul 2).sub_const _).congr_deriv (by ring)
  have hforce : ∀ n ≥ 3, ∀ t (i : Fin n),
      microLineForce Φ K g (x_seq n t) (v_seq n t) i = 0 := by
    intro n hn t i
    rw [microLineForce_def]; dsimp only
    by_cases hL : 0 < i.val <;> by_cases hR : i.val + 1 < n
    · simp only [hL, hR, ↓reduceDIte, hspacing n hn t i hL,
        hspacing n hn t ⟨i.val + 1, hR⟩ (Nat.zero_lt_succ i.val), hΦ_deriv2, hK2]
      simp [v_seq]
    · simp only [hL, hR, ↓reduceDIte, add_zero, hspacing n hn t i hL,
        hΦ_deriv2, hK2]
      simp [v_seq]
    · simp only [hL, hR, ↓reduceDIte, zero_add,
        hspacing n hn t ⟨i.val + 1, hR⟩ (Nat.zero_lt_succ i.val), hΦ_deriv2, hK2]
      simp [v_seq]
    · simp [hL, hR]
  have hsol_prcc : ∀ n ≥ 3, IsMicroLinePRCCSol 1 4 2 Φ K f g (x_seq n) (v_seq n) := by
    intro n hn
    rw [isMicroLinePRCCSol_iff]
    refine ⟨hdom n hn, hx_der n hn, fun t _ i ↦ ⟨differentiableAt_const _, ?_⟩⟩
    simp [hforce n hn t i, f, v_seq]
  have hsol_ncc : ∀ n ≥ 3, IsMicroLineNCCSol 1 4 2 1 Φ K r g (x_seq n) (v_seq n) := by
    intro n hn
    rw [isMicroLineNCCSol_iff]
    refine ⟨hdom n hn, hx_der n hn, fun t _ i ↦ ?_⟩
    simpa [hforce n hn t i, v_seq] using hasDerivAt_const t (2 : ℝ)
  have hρ_interp : ∀ n ≥ 3, ∀ t > 0, ∀ (i : Fin n) (hi : 0 < i.val),
      ρ t (x_seq n t i) = 2 / ((n : ℝ) * interSpacing (x_seq n t) i hi) := by
    intro n hn t _ i hi; rw [hspacing n hn t i hi]; norm_num
  have hv_interp : ∀ n ≥ 3, ∀ t > 0, ∀ i : Fin n, v t (x_seq n t i) = v_seq n t i :=
    fun _ _ _ _ _ ↦ rfl
  have hG_interp : ∀ n ≥ 3, ∀ t > 0, ∀ i : Fin n,
      G t (x_seq n t i) = microLineForce Φ K g (x_seq n t) (v_seq n t) i :=
    fun n hn t _ i ↦ by simp [hforce n hn t i, G]
  have hU_open : ∀ t : ℝ, 0 < t → IsOpen (univ : Set ℝ) := fun _ _ ↦ isOpen_univ
  have hU_sub : ∀ n ≥ 3, ∀ t > 0, ∀ i : Fin n, x_seq n t i ∈ (univ : Set ℝ) :=
    fun _ _ _ _ _ ↦ mem_univ _
  have hU_conv : ∀ t : ℝ, 0 < t → Convex ℝ (univ : Set ℝ) := fun _ _ ↦ convex_univ
  have hI_sub : ∀ t > 0, I t ⊆ (univ : Set ℝ) := fun _ _ _ _ ↦ mem_univ _
  have hρ_diff_t : ∀ t > 0, ∀ x ∈ (univ : Set ℝ),
      DifferentiableAt ℝ (Function.uncurry ρ) (t, x) :=
    fun _ _ _ _ ↦ differentiableAt_const _
  have hρ_reg_x : ∀ t > 0, ContDiffOn ℝ 2 (ρ t) univ := fun _ _ ↦ contDiffOn_const
  have hρ_cont_t : ∀ t > 0, ContinuousOn (fun x ↦ deriv (fun τ ↦ ρ τ x) t) univ :=
    fun _ _ ↦ by simp only [deriv_const', continuousOn_univ, ρ]; exact continuous_const
  have hv_reg_x : ∀ t > 0, ContDiffOn ℝ 2 (v t) univ := fun _ _ ↦ contDiffOn_const
  have hv_cont_t : ∀ t > 0, ContinuousOn (fun x ↦ deriv (fun τ ↦ v τ x) t) univ :=
    fun _ _ ↦ by simp only [deriv_const', continuousOn_univ, v]; exact continuous_const
  have hs_bd : ∀ t > 0, ∃ M_s, ∀ n ≥ 3, ∀ (i : Fin n) (hi : 0 < i.val),
      (n : ℝ) * interSpacing (x_seq n t) i hi ≤ M_s :=
    fun _ _ ↦ ⟨2, fun n hn i hi ↦ (hspacing n hn _ i hi).le⟩
  have hv2_bd : ∀ t > 0, ∃ M_v2 ≥ 0, ∀ x ∈ (univ : Set ℝ), |deriv (deriv (v t)) x| ≤ M_v2 :=
    fun _ _ ↦ ⟨0, le_rfl, fun _ _ ↦ by simp [v]⟩
  have happrox : ∀ t > 0, ∀ x ∈ I t, ∃ i_seq : (n : ℕ) → 3 ≤ n → Fin n,
      Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ x_seq n.1 t (i_seq n.1 n.2)) atTop (𝓝 x) := by
    intro t _ x hx
    let α : ℝ := (2 * t - x) / 2
    have hα_pos : 0 < α := by have := hx.2; dsimp [α]; linarith
    have hα_lt : α < 1 := by have := hx.1; dsimp [α]; linarith
    let i_seq : (n : ℕ) → 3 ≤ n → Fin n := fun n hn ↦
      ⟨Nat.floor ((n : ℝ) * α), by
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        exact (Nat.floor_lt (mul_nonneg hn_pos.le hα_pos.le)).mpr (by nlinarith)⟩
    refine ⟨i_seq, ?_⟩
    have hbd : ∀ n : {n : ℕ // 3 ≤ n},
        |x_seq n.1 t (i_seq n.1 n.2) - x| ≤ 2 / (n.1 : ℝ) := fun n ↦ by
      have hn3 := n.2
      have hn_pos : (0 : ℝ) < n.1 := by exact_mod_cast (by omega : 0 < n.1)
      have hfl_le : (Nat.floor ((n.1 : ℝ) * α) : ℝ) ≤ (n.1 : ℝ) * α :=
        Nat.floor_le (mul_nonneg hn_pos.le hα_pos.le)
      have hfl_gt : (n.1 : ℝ) * α - 1 < (Nat.floor ((n.1 : ℝ) * α) : ℝ) :=
        Nat.sub_one_lt_floor _
      have h2α : 2 * α = 2 * t - x := by dsimp [α]; ring
      have hlo : x ≤ x_seq n.1 t (i_seq n.1 n.2) := by
        dsimp [x_seq, i_seq]
        have hmul : (Nat.floor ((n.1 : ℝ) * α) : ℝ) * (2 / n.1) ≤ ((n.1 : ℝ) * α) * (2 / n.1) :=
          mul_le_mul_of_nonneg_right hfl_le (div_nonneg zero_le_two hn_pos.le)
        have hsimp : ((n.1 : ℝ) * α) * (2 / n.1) = 2 * α := by field_simp [hn_pos.ne']
        linarith
      have hhi : x_seq n.1 t (i_seq n.1 n.2) ≤ x + 2 / (n.1 : ℝ) := by
        dsimp [x_seq, i_seq]
        have hmul : ((n.1 : ℝ) * α - 1) * (2 / n.1) ≤
            (Nat.floor ((n.1 : ℝ) * α) : ℝ) * (2 / n.1) :=
          mul_le_mul_of_nonneg_right hfl_gt.le (div_nonneg zero_le_two hn_pos.le)
        have hsimp : ((n.1 : ℝ) * α - 1) * (2 / n.1) = 2 * α - 2 / n.1 := by
          field_simp [hn_pos.ne']
        linarith
      rw [abs_le]; constructor <;> linarith
    have hdiv : Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ (2 : ℝ) / n.1) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_subtype3_cast_atTop
    have hneg : Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ -((2 : ℝ) / n.1)) atTop (𝓝 0) := by
      simpa using hdiv.neg
    have hsub0 : Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ x_seq n.1 t (i_seq n.1 n.2) - x)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hdiv
        (Eventually.of_forall fun n ↦ (abs_le.mp (hbd n)).1)
        (Eventually.of_forall fun n ↦ (abs_le.mp (hbd n)).2)
    simpa using hsub0.add_const x
  refine ⟨hsol_prcc, hsol_ncc, hG_interp,
    fun t _ ↦ ⟨2 * t - 1, by dsimp [I]; constructor <;> linarith⟩, ?_, ?_, ?_⟩
  · exact tendsto_continuityPDE_of_interp (m := 2) (L := 1) (vMax := 4) (U := fun _ ↦ univ)
      (by norm_num) (by norm_num) hdom hx_der hρ_interp hv_interp
      hU_open hU_sub hU_conv hI_sub hρ_diff_t hρ_reg_x hρ_cont_t hv_reg_x hs_bd hv2_bd happrox
  · exact tendsto_macroPRCC_of_interp (m := 2) (z := 0) (L := 1) (vMax := 4) (vStar := 2)
      (U := fun _ ↦ univ) (by norm_num) (by norm_num) hsol_prcc hρ_interp hv_interp hU_open hU_sub
      hU_conv hI_sub (fun _ _ _ _ ↦ ⟨by norm_num, by norm_num⟩)
      (fun _ _ _ _ ↦ ⟨by norm_num, by norm_num⟩)
      hρ_diff_t (fun _ _ _ _ ↦ differentiableAt_const _) hρ_reg_x hρ_cont_t hv_reg_x
      hv_cont_t contDiff_id (fun _ _ ↦ contDiffOn_const) hΦ_reg hK_reg continuous_id
      hs_bd hv2_bd happrox
  · exact tendsto_macroNCC_of_interp (m := 2) (z := 0) (L := 1) (vMax := 4) (vStar := 2) (γ := 1)
      (U := fun _ ↦ univ) (by norm_num) (by norm_num) hsol_ncc hρ_interp hv_interp hG_interp
      hU_open hU_sub hU_conv hI_sub (fun _ _ _ _ ↦ ⟨by norm_num, by norm_num⟩)
      (fun _ _ _ _ ↦ ⟨by norm_num, by norm_num⟩)
      hρ_diff_t (fun _ _ _ _ ↦ differentiableAt_const _) hρ_reg_x hρ_cont_t hv_reg_x
      hv_cont_t (fun _ _ ↦ continuousOn_const) contDiff_id (fun _ _ ↦ contDiffOn_const)
      hΦ_reg hK_reg (continuous_const.max continuous_id) hs_bd hv2_bd happrox

end NonVacuity

end Papers.arxiv_2203_02788
