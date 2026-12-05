/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanin Al Jebawy, Abdellatif Elbadia, Faouzi
   Triki, "Inverse moving point source problem for the wave equation", arXiv:2203.07164,
   https://arxiv.org/abs/2203.07164, DOI: https://doi.org/10.1088/1361-6420/ac9999. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07164.Stability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Stability Sharpness Disproof and Joint Intended-Domain Non-Vacuity

This module establishes two verification theorems completing the formalization of
`arXiv:2203.07164`:

1. **Observation-point dependence disproof
   (`erratum2_stability_const_depends_on_obsPoints_disproof`):**
   On the smooth bounded domain $\Omega = B(0, 3) \subset \mathbb{R}^3$ containing
   $\overline{D} = \overline{B(0, 1)}$ with $c = 2$, $c_0 = 1$, $\lambda = 1$, and $T = 4$, no
   constant $C > 0$ independent of the six boundary points
   $\{x_i\}_{1 \le i \le 6} \subset \partial\Omega$
   can make the trajectory stability inequality of  (Section 4,
   lines 445–454) hold uniformly over all invertible boundary configurations $x$ and globally $C^2$
   subsonic trajectories $b, \tilde{b} : [0, T_{\mathrm{obs}}] \to D$. Using the symmetric linear
   trajectories $b(s) = (-s/16, 0, 0)$ and $\tilde{b}(s) = (s/16, 0, 0)$ together with the rational
   sphere family `rationalSphereSixPoints 3 ε`, reflection symmetry across $\{x_0 = 0\}$ forces the
   field differences at $x_2, x_3, x_4, x_5$ to vanish identically and bounds the remaining pair
   differences uniformly by $O(\varepsilon)$, while $\|b - \tilde{b}\|_{L^\infty(0, 4)} \ge 1/4$.
2. **Joint intended-domain non-vacuity (`joint_nonvacuity_movingSource_setup`):**
   Constructs concrete curved $C^2$ subsonic trajectories $b, b_2 : [0, T_{\mathrm{obs}}] \to D$
   with nonzero accelerations $b''(0) \neq 0$, $b_2''(0) \neq 0$, distinct initial points
   $b(0) \neq b_2(0)$, six invertible boundary points on $\partial B(0, 3)$, and causal
   distributional wave solutions $U, U_2$, jointly satisfying every hypothesis of the ODE existence
   and uniqueness result (`existsUnique_isRetardedODESolOn`), uniqueness from six boundary
   observations (`trajectory_eqOn_of_movingSourceField_obsHorizon_eqOn`,
   `trajectory_eqOn_of_waveOpDist_eq`), and all three stability estimates
   (`stability_wavefrontArrivalTime`, `stability_retardedTime`, `stability_trajectory`).

## Main declarations

* `Papers.arxiv_2203_07164.erratum2_stability_const_depends_on_obsPoints_disproof`: disproof
  showing that the stability constant in  must depend on the six
  boundary observation points $\{x_i\}_{1 \le i \le 6}$.
* `Papers.arxiv_2203_07164.joint_nonvacuity_movingSource_setup`: joint non-degenerate curved
  $C^2$ intended-domain witness satisfying the hypotheses of all main theorems simultaneously.

## Source correspondence

* `main.tex` (`arXiv:2203.07164`):
  * Theorem 4.3 (, lines 445–454, 495):
    `erratum2_stability_const_depends_on_obsPoints_disproof`.
  * Standing assumptions (lines 188–200, 233–235, 271–274) and main theorems
    (Proposition 2.2, Theorem 3.1, Theorems 4.1–4.3): `joint_nonvacuity_movingSource_setup`.

## Formalization Notes

* Formalizes the compiling counterexample on genuine intended-domain carriers for the omitted
  observation-point dependence in  (line 453); see
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Distribution Filter LienardWiechert MeasureTheory Metric Set TauCeti TopologicalSpace
  Topology WithLp
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2203_07164

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Spacetime3" => PaperLib.Spacetime 3

/-! ### Shared geometry helpers on `Ω = ball 0 3` and `D = ball 0 1` -/

section ConcreteGeometry

private lemma concrete_domain_setup :
    let Ω : Set E3 := Metric.ball 0 3
    let D : Set E3 := Metric.ball 0 1
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsOpen D ∧ Bornology.IsBounded D ∧
      closure D ⊆ Ω ∧ D.Nonempty ∧ propagationThreshold Ω D 2 < 4 ∧
      obsHorizon Ω D 4 2 ≤ 7 ∧ 4 ≤ obsHorizon Ω D 4 2 := by
  intro Ω D
  have hD_sub : closure D ⊆ Ω := by
    rw [closure_ball (0 : E3) one_ne_zero]
    exact closedBall_subset_ball (by norm_num)
  have hD_ne : D.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hT0_le : propagationThreshold Ω D 2 ≤ 3 := by
    have h1 := propagationThreshold_le_diam_div isOpen_ball isBounded_ball hD_sub hD_ne
      (by norm_num : (0 : ℝ) < 2)
    have hdiam : Metric.diam Ω ≤ 6 :=
      (Metric.diam_ball (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by norm_num)
    linarith
  have hT0_nn : 0 ≤ propagationThreshold Ω D 2 :=
    (propagationThreshold_pos isOpen_ball isBounded_ball hD_sub hD_ne (by norm_num)).le
  refine ⟨isOpen_ball, isBounded_ball, isOpen_ball, isBounded_ball, hD_sub, hD_ne,
    by linarith, ?_, ?_⟩
  · rw [obsHorizon_apply]; linarith
  · rw [obsHorizon_apply]; linarith

private lemma tangentExtendIcc_linear {S : ℝ} (hS : 0 < S) (w : E3) :
    tangentExtendIcc 0 S (fun s : ℝ ↦ s • w) = fun s : ℝ ↦ s • w := by
  have hd : ∀ a ∈ Set.Icc (0 : ℝ) S, derivWithin (fun s : ℝ ↦ s • w) (Set.Icc 0 S) a = w := by
    intro a ha
    have hda : HasDerivAt (fun s : ℝ ↦ s • w) w a := by
      simpa using (hasDerivAt_id a).smul_const w
    exact hda.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hS a ha)
  ext s
  rw [tangentExtendIcc_apply]
  split_ifs with h1 h2
  · rw [hd 0 ⟨le_rfl, hS.le⟩, zero_smul, zero_add, sub_zero]
  · rw [hd S ⟨hS.le, le_rfl⟩, sub_smul, add_sub_cancel]
  · rfl

end ConcreteGeometry

/-! ### Reflection symmetry and small-separation field bound for observation-point sharpness -/

section ReflectionAndSharpness

private def reflectX (u : E3) : E3 := WithLp.toLp 2 ![-u 0, u 1, u 2]

private lemma reflectX_sub (u w : E3) : reflectX (u - w) = reflectX u - reflectX w := by
  ext i
  fin_cases i
  · simp [reflectX, sub_eq_add_neg, add_comm]
  · simp [reflectX]
  · simp [reflectX]

private lemma reflectX_smul (s : ℝ) (u : E3) : reflectX (s • u) = s • reflectX u := by
  ext i; fin_cases i <;> simp [reflectX]

private lemma norm_reflectX (u : E3) : ‖reflectX u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [reflectX]

private lemma inner_reflectX (u w : E3) : ⟪reflectX u, reflectX w⟫ = ⟪u, w⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [reflectX]

private lemma reflectX_rationalSphereSixPoints_zero (R ε : ℝ) :
    reflectX (rationalSphereSixPoints R ε 0) = rationalSphereSixPoints R ε 1 := by
  ext i; fin_cases i <;> simp [reflectX]; ring

private lemma reflectX_rationalSphereSixPoints_one (R ε : ℝ) :
    reflectX (rationalSphereSixPoints R ε 1) = rationalSphereSixPoints R ε 0 := by
  ext i; fin_cases i <;> simp [reflectX]; ring

private lemma reflectX_rationalSphereSixPoints_fixed (R ε : ℝ) {m : Fin 6}
    (hm : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) :
    reflectX (rationalSphereSixPoints R ε m) = rationalSphereSixPoints R ε m := by
  rcases hm with rfl | rfl | rfl | rfl <;> (ext i; fin_cases i <;> simp [reflectX])

private lemma norm_rationalSphereSixPoints_one_sub_zero {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ‖rationalSphereSixPoints R ε 1 - rationalSphereSixPoints R ε 0‖ ≤ 4 * R * ε := by
  have hden_pos : 0 < 1 + ε ^ 2 := by positivity
  have hval : ‖rationalSphereSixPoints R ε 1 - rationalSphereSixPoints R ε 0‖ =
      4 * R * ε / (1 + ε ^ 2) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    simp only [PiLp.sub_apply, rationalSphereSixPoints_one, rationalSphereSixPoints_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, sub_self]
    field_simp [hden_pos.ne']
    ring
  rw [hval]
  exact div_le_self (by positivity) (by nlinarith)

private lemma hasDerivAt_smul_linear (w : E3) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u • w) w s := by
  simpa using (hasDerivAt_id s).smul_const w

private lemma lipschitzWith_smul_linear {w : E3} (hw : ‖w‖ = 1 / 16) :
    LipschitzWith ⟨1 / 16, by norm_num⟩ (fun s : ℝ ↦ s • w) := by
  refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
  rw [dist_eq_norm, ← sub_smul, norm_smul, hw, Real.norm_eq_abs, Real.dist_eq]
  change |s₁ - s₂| * (1 / 16) ≤ (1 / 16) * |s₁ - s₂|
  ring_nf; exact le_rfl

private lemma movingSourceField_linear_reflectX {S : ℝ} (hS : 0 < S) {v : E3} (hv : ‖v‖ = 1 / 16)
    (hrefl_v : reflectX (-v) = v) (p : E3) (t : ℝ) :
    movingSourceField 2 1 S (fun s : ℝ ↦ s • v) (reflectX p) t =
      movingSourceField 2 1 S (fun s : ℝ ↦ s • (-v)) p t := by
  let b : ℝ → E3 := fun s ↦ s • (-v)
  let b₂ : ℝ → E3 := fun s ↦ s • v
  have hlip : LipschitzWith ⟨1 / 16, by norm_num⟩ b :=
    lipschitzWith_smul_linear (w := -v) (by rw [norm_neg, hv])
  have hlip₂ : LipschitzWith ⟨1 / 16, by norm_num⟩ b₂ := lipschitzWith_smul_linear hv
  have hK : ((⟨1 / 16, by norm_num⟩ : ℝ≥0) : ℝ) < 2 := by norm_num
  have hrefl_b : ∀ s : ℝ, reflectX (b s) = b₂ s := fun s ↦ by
    simp only [b, b₂, reflectX_smul, hrefl_v]
  have hr_eq : retardedTime 2 b₂ (reflectX p) t = retardedTime 2 b p t := by
    symm
    rw [eq_retardedTime_iff (by norm_num) hlip₂ hK, ← hrefl_b, ← reflectX_sub, norm_reflectX]
    exact retardedTime_eq_sub_norm_div (by norm_num) hlip hK p t
  have hdb : ∀ s : ℝ, deriv b s = -v := fun s ↦ (hasDerivAt_smul_linear (-v) s).deriv
  have hdb₂ : ∀ s : ℝ, deriv b₂ s = v := fun s ↦ (hasDerivAt_smul_linear v s).deriv
  have hdop_eq : ∀ s : ℝ, dopplerFactor 2 b₂ (reflectX p) s = dopplerFactor 2 b p s := fun s ↦ by
    rw [dopplerFactor_apply, dopplerFactor_apply, hdb, hdb₂, ← hrefl_b, ← reflectX_sub,
      norm_reflectX]
    have hinner : ⟪v, reflectX (p - b s)⟫ = ⟪-v, p - b s⟫ := by
      calc
        ⟪v, reflectX (p - b s)⟫ = ⟪reflectX (-v), reflectX (p - b s)⟫ := by rw [hrefl_v]
        _ = ⟪-v, p - b s⟫ := inner_reflectX (-v) (p - b s)
    rw [hinner]
  rw [movingSourceField_apply, movingSourceField_apply,
    tangentExtendIcc_linear hS v, tangentExtendIcc_linear hS (-v),
    lienardWiechertFun_apply, lienardWiechertFun_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    WithLp.toLp_fst, WithLp.toLp_snd]
  change (if 0 ≤ retardedTime 2 b₂ (reflectX p) t then
      (1 / (4 * Real.pi)) /
        (‖reflectX p - b₂ (retardedTime 2 b₂ (reflectX p) t)‖ *
          dopplerFactor 2 b₂ (reflectX p) (retardedTime 2 b₂ (reflectX p) t))
    else 0) =
    if 0 ≤ retardedTime 2 b p t then
      (1 / (4 * Real.pi)) /
        (‖p - b (retardedTime 2 b p t)‖ * dopplerFactor 2 b p (retardedTime 2 b p t))
    else 0
  rw [hr_eq, hdop_eq, ← hrefl_b, ← reflectX_sub, norm_reflectX]

private lemma abs_movingSourceField_linear_pair_le {S ε : ℝ} (hS : 0 < S) (hS7 : S ≤ 7)
    (hε : 0 < ε) {v : E3} (hv : ‖v‖ = 1 / 16) (t : ℝ) (ht : t ∈ Set.Ioo 0 S) :
    |movingSourceField 2 1 S (fun s : ℝ ↦ s • (-v)) (rationalSphereSixPoints 3 ε 1) t -
      movingSourceField 2 1 S (fun s : ℝ ↦ s • (-v)) (rationalSphereSixPoints 3 ε 0) t| ≤
      (12 / Real.pi) * ε := by
  let b : ℝ → E3 := fun s ↦ s • (-v)
  let p₀ : E3 := rationalSphereSixPoints 3 ε 0
  let p₁ : E3 := rationalSphereSixPoints 3 ε 1
  have hp₀_norm : ‖p₀‖ = 3 := norm_rationalSphereSixPoints (by norm_num) 0
  have hp₁_norm : ‖p₁‖ = 3 := norm_rationalSphereSixPoints (by norm_num) 1
  have hp_diff : ‖p₁ - p₀‖ ≤ 12 * ε := by
    have h := norm_rationalSphereSixPoints_one_sub_zero (R := 3) (by norm_num) hε
    change ‖p₁ - p₀‖ ≤ 4 * 3 * ε at h
    linarith
  have hlip : LipschitzWith ⟨1 / 16, by norm_num⟩ b :=
    lipschitzWith_smul_linear (w := -v) (by rw [norm_neg, hv])
  have hK : ((⟨1 / 16, by norm_num⟩ : ℝ≥0) : ℝ) < 2 := by norm_num
  have hdb : ∀ s : ℝ, deriv b s = -v := fun s ↦ (hasDerivAt_smul_linear (-v) s).deriv
  rw [movingSourceField_apply, movingSourceField_apply, tangentExtendIcc_linear hS (-v)]
  rcases lt_or_ge t (3 / 2) with hlt | hge
  · have hlt₀ : t < ‖p₀ - b 0‖ / 2 := by simpa [b, hp₀_norm] using hlt
    have hlt₁ : t < ‖p₁ - b 0‖ / 2 := by simpa [b, hp₁_norm] using hlt
    rw [lienardWiechertFun_eq_zero_of_lt_wavefront (by norm_num) hlip hK 1 (z := toLp 2 (p₁, t))
        hlt₁,
      lienardWiechertFun_eq_zero_of_lt_wavefront (by norm_num) hlip hK 1 (z := toLp 2 (p₀, t))
        hlt₀,
      sub_self, abs_zero]
    positivity
  · set r₀ := retardedTime 2 b p₀ t
    set r₁ := retardedTime 2 b p₁ t
    set w₀ := p₀ - b r₀
    set w₁ := p₁ - b r₁
    have hr₀_nn : 0 ≤ r₀ :=
      (retardedTime_nonneg_iff (by norm_num) hlip hK).mpr (by simpa [b, hp₀_norm] using hge)
    have hr₁_nn : 0 ≤ r₁ :=
      (retardedTime_nonneg_iff (by norm_num) hlip hK).mpr (by simpa [b, hp₁_norm] using hge)
    have hr₀_le : r₀ ≤ 7 := (retardedTime_le_self (by norm_num) hlip hK p₀ t).trans
      (ht.2.le.trans hS7)
    have hr₁_le : r₁ ≤ 7 := (retardedTime_le_self (by norm_num) hlip hK p₁ t).trans
      (ht.2.le.trans hS7)
    have hb_norm_le : ∀ r : ℝ, 0 ≤ r → r ≤ 7 → ‖b r‖ ≤ 1 := fun r hr0 hr7 ↦ by
      simp only [b, norm_smul, norm_neg, hv, Real.norm_eq_abs, abs_of_nonneg hr0]
      linarith
    have hw₀_ge : 2 ≤ ‖w₀‖ := by
      have htri := norm_sub_norm_le p₀ (b r₀)
      linarith [hp₀_norm, hb_norm_le r₀ hr₀_nn hr₀_le]
    have hw₁_ge : 2 ≤ ‖w₁‖ := by
      have htri := norm_sub_norm_le p₁ (b r₁)
      linarith [hp₁_norm, hb_norm_le r₁ hr₁_nn hr₁_le]
    have hdop_ge : ∀ (p : E3) (r : ℝ), (1 / 2 : ℝ) ≤ dopplerFactor 2 b p r := fun p r ↦ by
      have h := dopplerFactor_ge_of_norm_deriv_le (c := 2) (c₀ := 1) (b := b) (x := p) (r := r)
        (by norm_num) (by rw [hdb, norm_neg, hv]; norm_num)
      linarith
    set D₀ := ‖w₀‖ * dopplerFactor 2 b p₀ r₀
    set D₁ := ‖w₁‖ * dopplerFactor 2 b p₁ r₁
    have hD₀_ge : 1 ≤ D₀ := by nlinarith [hw₀_ge, hdop_ge p₀ r₀]
    have hD₁_ge : 1 ≤ D₁ := by nlinarith [hw₁_ge, hdop_ge p₁ r₁]
    have hD_eq : ∀ (p : E3) (r : ℝ), 0 < ‖p - b r‖ →
        ‖p - b r‖ * dopplerFactor 2 b p r = ‖p - b r‖ - ⟪-v, p - b r⟫ / 2 := fun p r hpos ↦ by
      rw [dopplerFactor_apply, hdb]
      field_simp [hpos.ne']
    have hr_diff : |r₁ - r₀| ≤ 12 * ε := by
      have hsp := abs_retardedTime_sub_le_space (by norm_num) hlip hK p₁ p₀ t
      have hinv : ((2 : ℝ) - ((⟨1 / 16, by norm_num⟩ : ℝ≥0) : ℝ))⁻¹ ≤ 1 := by norm_num
      exact hsp.trans ((mul_le_mul_of_nonneg_right hinv (norm_nonneg _)).trans
        (by simpa using hp_diff))
    have hw_diff : ‖w₁ - w₀‖ ≤ 24 * ε := by
      have heq : w₁ - w₀ = (p₁ - p₀) - (b r₁ - b r₀) := by simp only [w₀, w₁]; abel
      have hb_diff : ‖b r₁ - b r₀‖ ≤ 12 * ε := by
        have h := hlip.dist_le_mul r₁ r₀
        rw [dist_eq_norm, Real.dist_eq] at h
        have h16 : ((⟨1 / 16, by norm_num⟩ : ℝ≥0) : ℝ) * |r₁ - r₀| ≤ |r₁ - r₀| := by
          change (1 / 16 : ℝ) * |r₁ - r₀| ≤ |r₁ - r₀|
          linarith [abs_nonneg (r₁ - r₀)]
        exact (h.trans h16).trans hr_diff
      calc
        ‖w₁ - w₀‖ = ‖(p₁ - p₀) - (b r₁ - b r₀)‖ := by rw [heq]
        _ ≤ ‖p₁ - p₀‖ + ‖b r₁ - b r₀‖ := norm_sub_le _ _
        _ ≤ 12 * ε + 12 * ε := add_le_add hp_diff hb_diff
        _ = 24 * ε := by ring
    have hD_diff : |D₀ - D₁| ≤ 48 * ε := by
      have hD₀_eq : D₀ = ‖w₀‖ - ⟪-v, w₀⟫ / 2 := hD_eq p₀ r₀ (by linarith)
      have hD₁_eq : D₁ = ‖w₁‖ - ⟪-v, w₁⟫ / 2 := hD_eq p₁ r₁ (by linarith)
      rw [hD₀_eq, hD₁_eq]
      have hrew : (‖w₀‖ - ⟪-v, w₀⟫ / 2) - (‖w₁‖ - ⟪-v, w₁⟫ / 2) =
          (‖w₀‖ - ‖w₁‖) + ⟪-v, w₁ - w₀⟫ / 2 := by
        rw [inner_sub_right (-v) w₁ w₀]; ring
      rw [hrew]
      have hcs : |⟪-v, w₁ - w₀⟫| ≤ ‖w₁ - w₀‖ := by
        calc
          |⟪-v, w₁ - w₀⟫| ≤ ‖-v‖ * ‖w₁ - w₀‖ := abs_real_inner_le_norm (-v) (w₁ - w₀)
          _ = (1 / 16 : ℝ) * ‖w₁ - w₀‖ := by rw [norm_neg, hv]
          _ ≤ ‖w₁ - w₀‖ := by linarith [norm_nonneg (w₁ - w₀)]
      calc
        |(‖w₀‖ - ‖w₁‖) + ⟪-v, w₁ - w₀⟫ / 2|
            ≤ |‖w₀‖ - ‖w₁‖| + |⟪-v, w₁ - w₀⟫ / 2| := abs_add_le _ _
        _ ≤ ‖w₀ - w₁‖ + ‖w₁ - w₀‖ / 2 := by
            gcongr
            · exact abs_norm_sub_norm_le w₀ w₁
            · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        _ = (3 / 2 : ℝ) * ‖w₁ - w₀‖ := by rw [norm_sub_rev w₀ w₁]; ring
        _ ≤ 2 * ‖w₁ - w₀‖ := by linarith [norm_nonneg (w₁ - w₀)]
        _ ≤ 48 * ε := by linarith
    rw [lienardWiechertFun_apply, lienardWiechertFun_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      WithLp.toLp_fst, WithLp.toLp_snd]
    change |(if 0 ≤ r₁ then (1 / (4 * Real.pi)) / D₁ else 0) -
        (if 0 ≤ r₀ then (1 / (4 * Real.pi)) / D₀ else 0)| ≤ (12 / Real.pi) * ε
    simp only [hr₁_nn, hr₀_nn, ↓reduceIte]
    have hsub_eq : (1 / (4 * Real.pi)) / D₁ - (1 / (4 * Real.pi)) / D₀ =
        (D₀ - D₁) / (4 * Real.pi * (D₁ * D₀)) := by
      field_simp [Real.pi_ne_zero, (by linarith : D₀ ≠ 0), (by linarith : D₁ ≠ 0)]
    rw [hsub_eq, abs_div, abs_of_pos (by positivity : 0 < 4 * Real.pi * (D₁ * D₀))]
    have hDD : 1 ≤ D₁ * D₀ := one_le_mul_of_one_le_of_one_le hD₁_ge hD₀_ge
    calc
      |D₀ - D₁| / (4 * Real.pi * (D₁ * D₀))
          ≤ (48 * ε) / (4 * Real.pi * 1) := by
            gcongr
      _ = (12 / Real.pi) * ε := by field_simp [Real.pi_ne_zero]; ring

private lemma quarter_le_eLpNorm_linear_diff (v : E3) (hv : ‖v‖ = 1 / 16) :
    (1 / 4 : ℝ) ≤ (eLpNorm (fun τ : ℝ ↦ τ • (-v) - τ • v) ⊤
      (volume.restrict (Set.Ioo (0 : ℝ) 4))).toReal := by
  let g : ℝ → E3 := fun τ ↦ τ • (-v) - τ • v
  have hg_norm : ∀ τ : ℝ, 0 ≤ τ → ‖g τ‖ = τ / 8 := fun τ hτ ↦ by
    have heq : g τ = (-2 * τ) • v := by simp only [g, smul_neg, neg_mul, neg_smul]; module
    rw [heq, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hτ, hv]
    ring
  have hg_mem : MemLp g ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 4)) := by
    refine memLp_top_of_bound (by fun_prop : Continuous g).aestronglyMeasurable (1 / 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    rw [hg_norm τ hτ.1.le]; linarith [hτ.2]
  have hne_top : eLpNorm g ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 4)) ≠ ⊤ := hg_mem.eLpNorm_ne_top
  have hae_sub : ∀ᵐ τ ∂(volume.restrict (Set.Ioo (2 : ℝ) 4)),
      ‖g τ‖ₑ ≤ eLpNorm g ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 4)) := by
    have h0 := ae_le_eLpNormEssSup (f := g) (μ := volume.restrict (Set.Ioo (0 : ℝ) 4))
    rw [← eLpNorm_exponent_top hg_mem.aestronglyMeasurable] at h0
    exact ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo (by norm_num) le_rfl) h0
  have hne0 : (volume.restrict (Set.Ioo (2 : ℝ) 4)) ≠ 0 := by
    intro h0
    have hval := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) h0
    simp only [Measure.restrict_apply_univ, Real.volume_Ioo, FunLike.coe_zero,
      Pi.zero_apply] at hval
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (4 - 2) := ENNReal.ofReal_pos.mpr (by norm_num)
    exact hpos.ne' hval
  have : NeBot (ae (volume.restrict (Set.Ioo (2 : ℝ) 4))) := ae_neBot.mpr hne0
  obtain ⟨τ, hτ_le, hτ_mem⟩ := (hae_sub.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hq : ENNReal.ofReal (1 / 4) ≤ eLpNorm g ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 4)) := by
    refine le_trans ?_ hτ_le
    rw [← ofReal_norm, hg_norm τ (by linarith [hτ_mem.1])]
    exact ENNReal.ofReal_le_ofReal (by linarith [hτ_mem.1])
  have hto := ENNReal.toReal_mono hne_top hq
  rwa [ENNReal.toReal_ofReal (by norm_num)] at hto

private lemma eLpNorm_top_toReal_le_of_memLp_bound {f : ℝ → ℝ} {S M : ℝ} (hM : 0 ≤ M)
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo 0 S))) (hbound : ∀ t ∈ Set.Ioo 0 S, |f t| ≤ M) :
    (eLpNorm f ⊤ (volume.restrict (Set.Ioo 0 S))).toReal ≤ M := by
  have hle : eLpNorm f ⊤ (volume.restrict (Set.Ioo 0 S)) ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]; exact hbound t ht
  exact ENNReal.toReal_le_of_le_ofReal hM hle

/-- Disproof showing that the Lipschitz stability constant in the trajectory stability estimate
must depend on the six boundary observation points `{x_i}_{1 ≤ i ≤ 6}`: on `Ω = ball 0 3`,
`D = ball 0 1`, `c = 2`, `c₀ = 1`, `lam = 1`, `T = 4`, no constant `C > 0` independent of `x`
can bound `‖b - b₂‖_{L^∞(0, T)}` by `C` times the paired boundary field differences uniformly over
all invertible six-point configurations `x` on `frontier Ω` and globally $C^2$ subsonic
trajectories `b, b₂ : [0, T_obs] → D`. -/
theorem erratum2_stability_const_depends_on_obsPoints_disproof :
    let Ω : Set E3 := Metric.ball 0 3
    let D : Set E3 := Metric.ball 0 1
    let c : ℝ := 2
    let c₀ : ℝ := 1
    let lam : ℝ := 1
    let T : ℝ := 4
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsOpen D ∧ Bornology.IsBounded D ∧
      closure D ⊆ Ω ∧ D.Nonempty ∧
      0 < T ∧ propagationThreshold Ω D c < T ∧ 0 < c ∧ 0 < c₀ ∧ c₀ < c ∧ 0 < lam ∧
      ¬ ∃ C : ℝ, 0 < C ∧
        ∀ (x : Fin 6 → E3), (∀ m : Fin 6, x m ∈ frontier Ω) → IsUnit (obsMatrix x) →
        ∀ (b b₂ : ℝ → E3),
          ContDiff ℝ 2 b → Set.MapsTo b (Set.Icc 0 (obsHorizon Ω D T c)) D →
          (∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
            ‖derivWithin b (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀) →
          ContDiff ℝ 2 b₂ → Set.MapsTo b₂ (Set.Icc 0 (obsHorizon Ω D T c)) D →
          (∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
            ‖derivWithin b₂ (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀) →
          (eLpNorm (fun τ ↦ b τ - b₂ τ) ⊤ (volume.restrict (Set.Ioo 0 T))).toReal ≤
            C * Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 3 ↦
              (eLpNorm (fun s ↦
                  movingSourceField c lam (obsHorizon Ω D T c) b₂ (x (obsPairLow k)) s -
                  movingSourceField c lam (obsHorizon Ω D T c) b (x (obsPairLow k)) s)
                ⊤ (volume.restrict (Set.Ioo 0 (obsHorizon Ω D T c)))).toReal +
              (eLpNorm (fun s ↦
                  movingSourceField c lam (obsHorizon Ω D T c) b₂ (x (obsPairHigh k)) s -
                  movingSourceField c lam (obsHorizon Ω D T c) b (x (obsPairHigh k)) s)
                ⊤ (volume.restrict (Set.Ioo 0 (obsHorizon Ω D T c)))).toReal) := by
  intro Ω D c c₀ lam T
  obtain ⟨hΩ_open, hΩ_bdd, hD_open, hD_bdd, hD_sub, hD_ne, hT0_lt, hTobs_le, h4_le_Tobs⟩ :=
    concrete_domain_setup
  refine ⟨hΩ_open, hΩ_bdd, hD_open, hD_bdd, hD_sub, hD_ne, by norm_num, hT0_lt, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨C, hC_pos, hC⟩
  set T_obs := obsHorizon Ω D T c
  have hTobs_pos : 0 < T_obs := by linarith
  let v : E3 := (1 / 16 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  have hv_norm : ‖v‖ = 1 / 16 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16),
      EuclideanSpace.orthonormal_single.1 0, mul_one]
  have hrefl_v : reflectX (-v) = v := by
    ext i; fin_cases i <;> simp [reflectX, v]
  let b : ℝ → E3 := fun s ↦ s • (-v)
  let b₂ : ℝ → E3 := fun s ↦ s • v
  have hb_c2 : ContDiff ℝ 2 b := contDiff_id.smul contDiff_const
  have hb₂_c2 : ContDiff ℝ 2 b₂ := contDiff_id.smul contDiff_const
  have hb_maps : Set.MapsTo b (Set.Icc 0 T_obs) D := fun s hs ↦ by
    rw [mem_ball_zero_iff]
    simp only [b, norm_smul, norm_neg, hv_norm, Real.norm_eq_abs, abs_of_nonneg hs.1]
    linarith [hs.2, hTobs_le]
  have hb₂_maps : Set.MapsTo b₂ (Set.Icc 0 T_obs) D := fun s hs ↦ by
    rw [mem_ball_zero_iff]
    simp only [b₂, norm_smul, hv_norm, Real.norm_eq_abs, abs_of_nonneg hs.1]
    linarith [hs.2, hTobs_le]
  have hb_deriv : ∀ s ∈ Set.Icc 0 T_obs, ‖derivWithin b (Set.Icc 0 T_obs) s‖ ≤ c₀ := fun s hs ↦ by
    rw [(hasDerivAt_smul_linear (-v) s).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hTobs_pos s hs), norm_neg, hv_norm]
    norm_num [c₀]
  have hb₂_deriv : ∀ s ∈ Set.Icc 0 T_obs, ‖derivWithin b₂ (Set.Icc 0 T_obs) s‖ ≤ c₀ :=
    fun s hs ↦ by
      rw [(hasDerivAt_smul_linear v s).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hTobs_pos s hs), hv_norm]
      norm_num [c₀]
  set ε : ℝ := Real.pi / (100 * C)
  have hε_pos : 0 < ε := by positivity
  let x : Fin 6 → E3 := rationalSphereSixPoints 3 ε
  have hx_mem : ∀ m : Fin 6, x m ∈ frontier Ω :=
    rationalSphereSixPoints_mem_frontier_ball (by norm_num)
  have hx_unit : IsUnit (obsMatrix x) :=
    isUnit_obsMatrix_rationalSphereSixPoints (by norm_num) hε_pos
  have hmain := hC x hx_mem hx_unit b b₂ hb_c2 hb_maps hb_deriv hb₂_c2 hb₂_maps hb₂_deriv
  have hlhs : (1 / 4 : ℝ) ≤ (eLpNorm (fun τ ↦ b τ - b₂ τ) ⊤
      (volume.restrict (Set.Ioo 0 T))).toReal :=
    quarter_le_eLpNorm_linear_diff v hv_norm
  have hmem_diff : ∀ m : Fin 6, MemLp (fun s ↦ movingSourceField c lam T_obs b₂ (x m) s -
      movingSourceField c lam T_obs b (x m) s) ⊤ (volume.restrict (Set.Ioo 0 T_obs)) := fun m ↦
    (memLp_top_movingSourceField hΩ_open hΩ_bdd hD_sub hTobs_pos (by norm_num) (by norm_num)
      (by norm_num) (hb₂_c2.contDiffOn.of_le (by norm_num)) hb₂_maps hb₂_deriv (hx_mem m)).1.sub
      (memLp_top_movingSourceField hΩ_open hΩ_bdd hD_sub hTobs_pos (by norm_num) (by norm_num)
        (by norm_num) (hb_c2.contDiffOn.of_le (by norm_num)) hb_maps hb_deriv (hx_mem m)).1
  have hzero_fixed : ∀ {m : Fin 6}, (m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) →
      (eLpNorm (fun s ↦ movingSourceField c lam T_obs b₂ (x m) s -
        movingSourceField c lam T_obs b (x m) s) ⊤ (volume.restrict (Set.Ioo 0 T_obs))).toReal =
        0 := by
    intro m hm
    have hfun : (fun s ↦ movingSourceField c lam T_obs b₂ (x m) s -
        movingSourceField c lam T_obs b (x m) s) = 0 := by
      ext s
      simp only [Pi.zero_apply, sub_eq_zero]
      have hfix := reflectX_rationalSphereSixPoints_fixed 3 ε hm
      calc
        movingSourceField 2 1 T_obs b₂ (x m) s
            = movingSourceField 2 1 T_obs b₂ (reflectX (x m)) s := by rw [hfix]
        _ = movingSourceField 2 1 T_obs b (x m) s :=
            movingSourceField_linear_reflectX hTobs_pos hv_norm hrefl_v (x m) s
    rw [hfun, eLpNorm_zero, ENNReal.toReal_zero]
  have hpair0 : (eLpNorm (fun s ↦ movingSourceField c lam T_obs b₂ (x 0) s -
        movingSourceField c lam T_obs b (x 0) s) ⊤ (volume.restrict (Set.Ioo 0 T_obs))).toReal ≤
        (12 / Real.pi) * ε := by
    refine eLpNorm_top_toReal_le_of_memLp_bound (by positivity) (hmem_diff 0) fun s hs ↦ ?_
    have hrew : movingSourceField 2 1 T_obs b₂ (x 0) s = movingSourceField 2 1 T_obs b (x 1) s := by
      rw [show x 0 = reflectX (x 1) from (reflectX_rationalSphereSixPoints_one 3 ε).symm]
      exact movingSourceField_linear_reflectX hTobs_pos hv_norm hrefl_v (x 1) s
    rw [show movingSourceField c lam T_obs b₂ (x 0) s = movingSourceField 2 1 T_obs b (x 1) s from
      hrew]
    exact abs_movingSourceField_linear_pair_le hTobs_pos hTobs_le hε_pos hv_norm s hs
  have hpair1 : (eLpNorm (fun s ↦ movingSourceField c lam T_obs b₂ (x 1) s -
        movingSourceField c lam T_obs b (x 1) s) ⊤ (volume.restrict (Set.Ioo 0 T_obs))).toReal ≤
        (12 / Real.pi) * ε := by
    refine eLpNorm_top_toReal_le_of_memLp_bound (by positivity) (hmem_diff 1) fun s hs ↦ ?_
    have hrew : movingSourceField 2 1 T_obs b₂ (x 1) s = movingSourceField 2 1 T_obs b (x 0) s := by
      rw [show x 1 = reflectX (x 0) from (reflectX_rationalSphereSixPoints_zero 3 ε).symm]
      exact movingSourceField_linear_reflectX hTobs_pos hv_norm hrefl_v (x 0) s
    rw [show movingSourceField c lam T_obs b₂ (x 1) s = movingSourceField 2 1 T_obs b (x 0) s from
      hrew, abs_sub_comm]
    exact abs_movingSourceField_linear_pair_le hTobs_pos hTobs_le hε_pos hv_norm s hs
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 3 ↦
      (eLpNorm (fun s ↦ movingSourceField c lam T_obs b₂ (x (obsPairLow k)) s -
          movingSourceField c lam T_obs b (x (obsPairLow k)) s)
        ⊤ (volume.restrict (Set.Ioo 0 T_obs))).toReal +
      (eLpNorm (fun s ↦ movingSourceField c lam T_obs b₂ (x (obsPairHigh k)) s -
          movingSourceField c lam T_obs b (x (obsPairHigh k)) s)
        ⊤ (volume.restrict (Set.Ioo 0 T_obs))).toReal) ≤ (24 / Real.pi) * ε := by
    have hnn : 0 ≤ (24 / Real.pi) * ε := by positivity
    refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
    match k with
    | 0 =>
        rw [obsPairLow_zero, obsPairHigh_zero]
        exact (add_le_add hpair0 hpair1).trans_eq (by ring)
    | 1 =>
        rw [obsPairLow_one, obsPairHigh_one,
          hzero_fixed (m := 2) (Or.inl rfl), hzero_fixed (m := 3) (Or.inr (Or.inl rfl))]
        linarith
    | 2 =>
        rw [obsPairLow_two, obsPairHigh_two,
          hzero_fixed (m := 4) (Or.inr (Or.inr (Or.inl rfl))),
          hzero_fixed (m := 5) (Or.inr (Or.inr (Or.inr rfl)))]
        linarith
  have hC_rhs : C * ((24 / Real.pi) * ε) = 24 / 100 := by
    dsimp only [ε]; field_simp [hC_pos.ne', Real.pi_ne_zero]
  have hcontra : (1 / 4 : ℝ) ≤ C * ((24 / Real.pi) * ε) :=
    hlhs.trans (hmain.trans (mul_le_mul_of_nonneg_left hsup_le hC_pos.le))
  linarith

end ReflectionAndSharpness

/-! ### Joint intended-domain non-vacuity witness on curved $C^2$ trajectories -/

section NonVacuity

private lemma norm_lincomb_e3 (a₀ a₁ a₂ : ℝ) :
    ‖a₀ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      a₁ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      a₂ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ ^ 2 =
      a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [PiLp.add_apply, PiLp.smul_apply]

/-- Joint intended-domain non-vacuity witness: concrete smooth bounded domains
`Ω = ball 0 3` and `D = ball 0 1`, wave speed `c = 2`, subsonic bound `c₀ = 1`, intensity
`lam = 1`, horizon `T = 4`, six boundary points `x = rationalSphereSixPoints 3 1` on `frontier Ω`
with invertible `obsMatrix x`, two genuinely curved $C^2$ subsonic trajectories `b, b₂` with
nonzero accelerations `deriv (deriv b) 0 ≠ 0`, `deriv (deriv b₂) 0 ≠ 0` and distinct initial
locations `b 0 ≠ b₂ 0`, and their causal distributional wave solutions `U, U₂` simultaneously
satisfying the hypotheses of ODE existence/uniqueness, six-point uniqueness, and all three
stability theorems. -/
theorem joint_nonvacuity_movingSource_setup :
    let Ω : Set E3 := Metric.ball 0 3
    let D : Set E3 := Metric.ball 0 1
    let c : ℝ := 2
    let c₀ : ℝ := 1
    let lam : ℝ := 1
    let T : ℝ := 4
    let e₀ : E3 := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : E3 := EuclideanSpace.single 1 (1 : ℝ)
    let e₂ : E3 := EuclideanSpace.single 2 (1 : ℝ)
    let b : ℝ → E3 := fun t ↦ (t ^ 2 / 100) • e₀ + (t / 20) • e₁
    let b₂ : ℝ → E3 := fun t ↦ (1 / 5 - t ^ 2 / 100) • e₀ + (t / 25) • e₁ + (t / 50) • e₂
    let x : Fin 6 → E3 := rationalSphereSixPoints 3 1
    let U : 𝓓'((⊤ : Opens Spacetime3), ℂ) := movingSourceDist c lam (obsHorizon Ω D T c) b
    let U₂ : 𝓓'((⊤ : Opens Spacetime3), ℂ) := movingSourceDist c lam (obsHorizon Ω D T c) b₂
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsOpen D ∧ Bornology.IsBounded D ∧
      closure D ⊆ Ω ∧ D.Nonempty ∧
      0 < T ∧ propagationThreshold Ω D c < T ∧ 0 < c ∧ 0 < c₀ ∧ c₀ < c ∧ 0 < lam ∧
      (∀ m : Fin 6, x m ∈ frontier Ω) ∧ IsUnit (obsMatrix x) ∧
      ContDiff ℝ 2 b ∧ ContDiffOn ℝ 1 b (Set.Icc 0 (obsHorizon Ω D T c)) ∧
      Set.MapsTo b (Set.Icc 0 (obsHorizon Ω D T c)) D ∧
      (∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
        ‖derivWithin b (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀) ∧
      ContDiff ℝ 2 b₂ ∧ ContDiffOn ℝ 1 b₂ (Set.Icc 0 (obsHorizon Ω D T c)) ∧
      Set.MapsTo b₂ (Set.Icc 0 (obsHorizon Ω D T c)) D ∧
      (∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
        ‖derivWithin b₂ (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀) ∧
      b 0 ≠ b₂ 0 ∧ deriv (deriv b) 0 ≠ 0 ∧ deriv (deriv b₂) 0 ≠ 0 ∧
      IsVanishingOn U {z : Spacetime3 | z.snd < 0} ∧
      IsVanishingOn (waveOpDist c U -
          movingPointSourceImpulse lam (tangentExtendIcc 0 (obsHorizon Ω D T c) b))
        {z : Spacetime3 | z.snd < obsHorizon Ω D T c} ∧
      IsVanishingOn U₂ {z : Spacetime3 | z.snd < 0} ∧
      IsVanishingOn (waveOpDist c U₂ -
          movingPointSourceImpulse lam (tangentExtendIcc 0 (obsHorizon Ω D T c) b₂))
        {z : Spacetime3 | z.snd < obsHorizon Ω D T c} := by
  intro Ω D c c₀ lam T e₀ e₁ e₂ b b₂ x U U₂
  obtain ⟨hΩ_open, hΩ_bdd, hD_open, hD_bdd, hD_sub, hD_ne, hT0_lt, hTobs_le, h4_le_Tobs⟩ :=
    concrete_domain_setup
  set T_obs := obsHorizon Ω D T c
  have hTobs_pos : 0 < T_obs := by linarith
  have hb_c2 : ContDiff ℝ 2 b :=
    (((contDiff_id.pow 2).div_const 100).smul contDiff_const).add
      ((contDiff_id.div_const 20).smul contDiff_const)
  have hb₂_c2 : ContDiff ℝ 2 b₂ :=
    ((contDiff_const.sub ((contDiff_id.pow 2).div_const 100)).smul contDiff_const).add
      ((contDiff_id.div_const 25).smul contDiff_const) |>.add
        ((contDiff_id.div_const 50).smul contDiff_const)
  have hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 T_obs) := hb_c2.contDiffOn.of_le (by norm_num)
  have hb₂_c1 : ContDiffOn ℝ 1 b₂ (Set.Icc 0 T_obs) := hb₂_c2.contDiffOn.of_le (by norm_num)
  have hb_hasDeriv : ∀ t : ℝ, HasDerivAt b ((t / 50) • e₀ + ((1 : ℝ) / 20) • e₁) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 100) (t / 50) t :=
      ((hasDerivAt_pow 2 t).div_const (100 : ℝ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ s / 20) ((1 : ℝ) / 20) t :=
      (hasDerivAt_id t).div_const (20 : ℝ)
    exact (h1.smul_const e₀).add (h2.smul_const e₁)
  have hb₂_hasDeriv : ∀ t : ℝ,
      HasDerivAt b₂ ((-t / 50) • e₀ + ((1 : ℝ) / 25) • e₁ + ((1 : ℝ) / 50) • e₂) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 / 5 - s ^ 2 / 100) (-t / 50) t :=
      ((hasDerivAt_const t (1 / 5 : ℝ)).sub
        ((hasDerivAt_pow 2 t).div_const (100 : ℝ))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ s / 25) ((1 : ℝ) / 25) t :=
      (hasDerivAt_id t).div_const (25 : ℝ)
    have h3 : HasDerivAt (fun s : ℝ ↦ s / 50) ((1 : ℝ) / 50) t :=
      (hasDerivAt_id t).div_const (50 : ℝ)
    exact ((h1.smul_const e₀).add (h2.smul_const e₁)).add (h3.smul_const e₂)
  have hb_maps : Set.MapsTo b (Set.Icc 0 T_obs) D := fun s hs ↦ by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow]
    have hnorm := norm_lincomb_e3 (s ^ 2 / 100) (s / 20) 0
    simp only [zero_smul, add_zero, zero_pow two_ne_zero] at hnorm
    rw [show b s = (s ^ 2 / 100) • e₀ + (s / 20) • e₁ from rfl, hnorm]
    have hs7 : s ≤ 7 := hs.2.trans hTobs_le
    have hs2 : s ^ 2 ≤ 49 := by nlinarith [hs.1]
    have hterm1 : (s ^ 2 / 100) ^ 2 ≤ (49 / 100 : ℝ) ^ 2 := by nlinarith [sq_nonneg s]
    nlinarith [hs.1]
  have hb₂_maps : Set.MapsTo b₂ (Set.Icc 0 T_obs) D := fun s hs ↦ by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow]
    rw [show b₂ s = (1 / 5 - s ^ 2 / 100) • e₀ + (s / 25) • e₁ + (s / 50) • e₂ from rfl]
    dsimp only [e₀, e₁, e₂]
    rw [norm_lincomb_e3]
    have hs7 : s ≤ 7 := hs.2.trans hTobs_le
    have hs2 : s ^ 2 ≤ 49 := by nlinarith [hs.1]
    have hterm1 : (1 / 5 - s ^ 2 / 100) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg s]
    nlinarith [hs.1]
  have hb_deriv : ∀ s ∈ Set.Icc 0 T_obs, ‖derivWithin b (Set.Icc 0 T_obs) s‖ ≤ c₀ := fun s hs ↦ by
    rw [(hb_hasDeriv s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hTobs_pos s hs),
      ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ c₀)]
    have hnorm := norm_lincomb_e3 (s / 50) ((1 : ℝ) / 20) 0
    simp only [zero_smul, add_zero, zero_pow two_ne_zero] at hnorm
    dsimp only [e₀, e₁]
    rw [hnorm]
    have hs7 : s ≤ 7 := hs.2.trans hTobs_le
    nlinarith [hs.1]
  have hb₂_deriv : ∀ s ∈ Set.Icc 0 T_obs, ‖derivWithin b₂ (Set.Icc 0 T_obs) s‖ ≤ c₀ :=
    fun s hs ↦ by
      rw [(hb₂_hasDeriv s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hTobs_pos s hs),
        ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ c₀)]
      dsimp only [e₀, e₁, e₂]
      rw [norm_lincomb_e3]
      have hs7 : s ≤ 7 := hs.2.trans hTobs_le
      nlinarith [hs.1]
  have hb0_ne : b 0 ≠ b₂ 0 := fun h ↦ by
    have h0 := congrArg (fun u : E3 ↦ u 0) h
    simp [b, b₂, e₀, e₁, e₂] at h0
  have hb_dd : deriv (deriv b) 0 ≠ 0 := by
    have hfun : deriv b = fun t ↦ (t / 50) • e₀ + ((1 : ℝ) / 20) • e₁ :=
      funext fun t ↦ (hb_hasDeriv t).deriv
    have h2 : HasDerivAt (deriv b) (((1 : ℝ) / 50) • e₀) 0 := by
      rw [hfun]
      exact (((hasDerivAt_id (0 : ℝ)).div_const (50 : ℝ)).smul_const e₀).add_const
        (((1 : ℝ) / 20) • e₁)
    rw [h2.deriv]
    intro h0
    have hc0 := congrArg (fun u : E3 ↦ u 0) h0
    simp [e₀] at hc0
  have hb₂_dd : deriv (deriv b₂) 0 ≠ 0 := by
    have hfun : deriv b₂ = fun t ↦ (-t / 50) • e₀ + ((1 : ℝ) / 25) • e₁ + ((1 : ℝ) / 50) • e₂ :=
      funext fun t ↦ (hb₂_hasDeriv t).deriv
    have h2 : HasDerivAt (deriv b₂) (((-1 : ℝ) / 50) • e₀) 0 := by
      rw [hfun]
      have h1 : HasDerivAt (fun t : ℝ ↦ -t / 50) ((-1 : ℝ) / 50) 0 :=
        ((hasDerivAt_id (0 : ℝ)).neg.div_const (50 : ℝ))
      exact ((h1.smul_const e₀).add_const (((1 : ℝ) / 25) • e₁)).add_const (((1 : ℝ) / 50) • e₂)
    rw [h2.deriv]
    intro h0
    have hc0 := congrArg (fun u : E3 ↦ u 0) h0
    simp [e₀] at hc0
  have hU_past : IsVanishingOn U {z : Spacetime3 | z.snd < 0} :=
    isVanishingOn_movingSourceDist_lt_zero hTobs_pos (by norm_num) (by norm_num) hb_c1 hb_deriv lam
  have hU_wave : IsVanishingOn (waveOpDist c U -
      movingPointSourceImpulse lam (tangentExtendIcc 0 T_obs b))
      {z : Spacetime3 | z.snd < T_obs} := by
    rw [waveOpDist_movingSourceDist hTobs_pos (by norm_num) (by norm_num) hb_c1 hb_deriv lam,
      sub_self]
    intro φ _
    simp
  have hU₂_past : IsVanishingOn U₂ {z : Spacetime3 | z.snd < 0} :=
    isVanishingOn_movingSourceDist_lt_zero hTobs_pos (by norm_num) (by norm_num) hb₂_c1 hb₂_deriv
      lam
  have hU₂_wave : IsVanishingOn (waveOpDist c U₂ -
      movingPointSourceImpulse lam (tangentExtendIcc 0 T_obs b₂))
      {z : Spacetime3 | z.snd < T_obs} := by
    rw [waveOpDist_movingSourceDist hTobs_pos (by norm_num) (by norm_num) hb₂_c1 hb₂_deriv lam,
      sub_self]
    intro φ _
    simp
  exact ⟨hΩ_open, hΩ_bdd, hD_open, hD_bdd, hD_sub, hD_ne, by norm_num, hT0_lt, by norm_num,
    by norm_num, by norm_num, by norm_num,
    rationalSphereSixPoints_mem_frontier_ball (by norm_num),
    isUnit_obsMatrix_rationalSphereSixPoints (by norm_num) zero_lt_one,
    hb_c2, hb_c1, hb_maps, hb_deriv, hb₂_c2, hb₂_c1, hb₂_maps, hb₂_deriv,
    hb0_ne, hb_dd, hb₂_dd, hU_past, hU_wave, hU₂_past, hU₂_wave⟩

end NonVacuity

end Papers.arxiv_2203_07164
