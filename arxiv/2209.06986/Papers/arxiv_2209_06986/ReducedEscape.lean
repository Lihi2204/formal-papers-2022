module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Salomón Rebollo-Perdomo,
   "Discrete and continuous dynamics of real $3$-dimensional nilpotent polynomial vector
   fields", arXiv:2209.06986v1, https://arxiv.org/abs/2209.06986v1, DOI:
   https://doi.org/10.1007/s00013-024-02085-8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06986.DisplacementMonotonicity
public import Papers.arxiv_2209_06986.ReducedSystem

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global Escape Outside the Period Annulus for the Reduced System (13)

This file proves that every trajectory of the reduced $3$-dimensional system (13)
$$x' = y - 1, \qquad y' = z, \qquad z' = y(y - 2)$$
from Section 4.1 (Case 3) of Castañeda and Rebollo-Perdomo (`arXiv:2209.06986`) starting outside
the period annulus cylinder `ℝ × 𝒫` escapes to infinity in both forward and backward time.
This includes the invariant lines `L₀ = ℝ × {(0, 0)}` and `L₂ = ℝ × {(2, 0)}`, the unbounded
branches with `c ≤ 4/3` and `y > 2`, the homoclinic loop `Γ` (`c = 4/3`, `y < 2`), and the
supercritical level sets `c > 4/3`. Backward escape is deduced from forward escape via the
time-reversing symmetry `(x, y, z) ↦ (-x, y, -z)`.

All proofs rely solely on standard Lean axioms.
-/

namespace Papers.arxiv_2209_06986

open Set Filter Topology Real

public section

noncomputable section

/-! ### 1. Time-Reversal Symmetry of `Vred` -/

/-- The time-reversing linear involution `(x, y, z) ↦ (-x, y, -z)` for `Vred`. -/
def revRedHomeomorph : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) where
  toFun q := ![-q 0, q 1, -q 2]
  invFun q := ![-q 0, q 1, -q 2]
  left_inv q := by ext i; fin_cases i <;> simp
  right_inv q := by ext i; fin_cases i <;> simp
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_apply 0).neg
    · exact continuous_apply 1
    · exact (continuous_apply 2).neg
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_apply 0).neg
    · exact continuous_apply 1
    · exact (continuous_apply 2).neg

@[simp] theorem revRedHomeomorph_apply_zero (q : Fin 3 → ℝ) :
    revRedHomeomorph q 0 = -q 0 := by unfold revRedHomeomorph; rfl
@[simp] theorem revRedHomeomorph_apply_one (q : Fin 3 → ℝ) :
    revRedHomeomorph q 1 = q 1 := by unfold revRedHomeomorph; rfl
@[simp] theorem revRedHomeomorph_apply_two (q : Fin 3 → ℝ) :
    revRedHomeomorph q 2 = -q 2 := by unfold revRedHomeomorph; rfl

private theorem norm_revRedHomeomorph (q : Fin 3 → ℝ) : ‖revRedHomeomorph q‖ = ‖q‖ := by
  have hle : ∀ r : Fin 3 → ℝ, ‖revRedHomeomorph r‖ ≤ ‖r‖ := fun r => by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg r)]
    intro i; fin_cases i
    · simpa [revRedHomeomorph_apply_zero] using norm_le_pi_norm r 0
    · simpa [revRedHomeomorph_apply_one] using norm_le_pi_norm r 1
    · simpa [revRedHomeomorph_apply_two] using norm_le_pi_norm r 2
  refine le_antisymm (hle q) ?_
  have h2 := hle (revRedHomeomorph q)
  have hinv : revRedHomeomorph (revRedHomeomorph q) = q := by
    ext i; fin_cases i <;> simp
  rwa [hinv] at h2

private theorem hasDerivAt_revRed_comp {γ : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (Vred (γ t)) t) :
    HasDerivAt (fun s => revRedHomeomorph (γ s))
      ((-1 : ℝ) • Vred (revRedHomeomorph (γ t))) t := by
  rw [hasDerivAt_pi] at hγ ⊢
  intro i
  fin_cases i
  · have h := (hγ 0).fun_neg
    simpa [revRedHomeomorph_apply_zero, Vred_apply_zero] using h
  · have h := hγ 1
    simpa [revRedHomeomorph_apply_one, Vred_apply_one] using h
  · have h := (hγ 2).fun_neg
    simpa [revRedHomeomorph_apply_two, Vred_apply_two] using h

/-- Backward escape of `Vred` at `q` is equivalent to forward escape at `revRedHomeomorph q`. -/
theorem escapesToInfinityBackward_Vred_iff_forward_revRed (q : Fin 3 → ℝ) :
    EscapesToInfinityBackward Vred q ↔ EscapesToInfinityForward Vred (revRedHomeomorph q) := by
  have hα : (-1 : ℝ) ≠ 0 := by norm_num
  have hΦ : ∀ (γ : ℝ → Fin 3 → ℝ) (t : ℝ),
      HasDerivAt γ (Vred (γ t)) t →
      HasDerivAt (fun s => revRedHomeomorph (γ s))
        ((-1 : ℝ) • Vred (revRedHomeomorph (γ t))) t := fun _ _ h => hasDerivAt_revRed_comp h
  have hΦinv : ∀ (η : ℝ → Fin 3 → ℝ) (t : ℝ),
      HasDerivAt η (Vred (η t)) t →
      HasDerivAt (fun s => revRedHomeomorph.symm (η s))
        ((-1 : ℝ)⁻¹ • Vred (revRedHomeomorph.symm (η t))) t := fun η t h => by
    have heq : revRedHomeomorph.symm = revRedHomeomorph := by ext r i; fin_cases i <;> rfl
    rw [heq, inv_neg, inv_one]
    exact hasDerivAt_revRed_comp h
  have hI : ∀ t, t ∈ maxInterval Vred q ↔ -t ∈ maxInterval Vred (revRedHomeomorph q) := fun t => by
    simpa using mem_maxInterval_iff_of_timeScaled_diffeo revRedHomeomorph hα hΦ hΦinv q t
  have htr : ∀ t, t ∈ maxInterval Vred q →
      revRedHomeomorph (maxTrajectory Vred q t) = maxTrajectory Vred (revRedHomeomorph q) (-t) :=
    fun t ht => by
      simpa using maxTrajectory_comp_of_timeScaled_diffeo contDiff_Vred revRedHomeomorph hα hΦ q ht
  rw [escapesToInfinityBackward_iff, escapesToInfinityForward_iff]
  constructor
  · intro hb R
    obtain ⟨T, hT, hge⟩ := hb R
    refine ⟨-T, (hI T).mp hT, fun s hs hTs => ?_⟩
    have hns : -s ∈ maxInterval Vred q := (hI (-s)).mpr (by simpa using hs)
    have h1 := hge (-s) hns (by linarith)
    rw [← norm_revRedHomeomorph, htr (-s) hns, neg_neg] at h1
    exact h1
  · intro hf R
    obtain ⟨T, hT, hge⟩ := hf R
    have hnT : -T ∈ maxInterval Vred q := (hI (-T)).mpr (by simpa using hT)
    refine ⟨-T, hnT, fun t ht htT => ?_⟩
    have h1 := hge (-t) ((hI t).mp ht) (by linarith)
    rw [← htr t ht, norm_revRedHomeomorph] at h1
    exact h1

/-! ### 2. Forward Escape Helpers and Uniqueness at the Saddle Line `L₂` -/

private theorem escapesForward_Vred_of_deriv_ge {q : Fin 3 → ℝ}
    (hIci : Ici (0 : ℝ) ⊆ maxInterval Vred q) (i : Fin 3) {t₀ δ : ℝ} (ht₀ : 0 ≤ t₀) (hδ : 0 < δ)
    (hderiv : ∀ t ≥ t₀, δ ≤ Vred (maxTrajectory Vred q t) i) :
    EscapesToInfinityForward Vred q := by
  set f : ℝ → ℝ := fun t => maxTrajectory Vred q t i
  have hf_deriv : ∀ t ≥ t₀, HasDerivAt f (Vred (maxTrajectory Vred q t) i) t := fun t ht =>
    (hasDerivAt_pi.mp (hasDerivAt_maxTrajectory contDiff_Vred q (hIci (le_trans ht₀ ht)))) i
  have hf_ge : ∀ t ≥ t₀, f t₀ + δ * (t - t₀) ≤ f t := fun t ht => by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · linarith
    · have hcont : ContinuousOn f (Icc t₀ t) :=
        fun s hs => (hf_deriv s hs.1).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f
        (fun s => Vred (maxTrajectory Vred q s) i) hlt hcont
        (fun s hs => hf_deriv s (le_of_lt hs.1))
      have hge := hderiv ξ (le_of_lt hξ.1)
      have h1 : δ ≤ (f t - f t₀) / (t - t₀) := by linarith
      have h2 := (le_div_iff₀ (sub_pos.mpr hlt)).mp h1
      linarith
  rw [escapesToInfinityForward_iff]
  intro R
  set T := max t₀ (t₀ + (R - f t₀) / δ)
  refine ⟨T, hIci (le_trans ht₀ (le_max_left _ _)), fun t _ hTt => ?_⟩
  have htt₀ : t₀ ≤ t := le_trans (le_max_left _ _) hTt
  have hlin : R ≤ f t₀ + δ * (t - t₀) := by
    have h1 : (R - f t₀) / δ ≤ t - t₀ := by linarith [le_max_right t₀ (t₀ + (R - f t₀) / δ)]
    have h2 := (div_le_iff₀' hδ).mp h1
    linarith
  have hnorm : |f t| ≤ ‖maxTrajectory Vred q t‖ := by
    simpa [Real.norm_eq_abs, f] using norm_le_pi_norm (maxTrajectory Vred q t) i
  exact le_trans (le_trans hlin (hf_ge t htt₀)) (le_trans (le_abs_self _) hnorm)

private theorem escapesForward_Vred_of_deriv_le {q : Fin 3 → ℝ}
    (hIci : Ici (0 : ℝ) ⊆ maxInterval Vred q) (i : Fin 3) {t₀ δ : ℝ} (ht₀ : 0 ≤ t₀) (hδ : 0 < δ)
    (hderiv : ∀ t ≥ t₀, Vred (maxTrajectory Vred q t) i ≤ -δ) :
    EscapesToInfinityForward Vred q := by
  set f : ℝ → ℝ := fun t => maxTrajectory Vred q t i
  have hf_deriv : ∀ t ≥ t₀, HasDerivAt f (Vred (maxTrajectory Vred q t) i) t := fun t ht =>
    (hasDerivAt_pi.mp (hasDerivAt_maxTrajectory contDiff_Vred q (hIci (le_trans ht₀ ht)))) i
  have hf_le : ∀ t ≥ t₀, f t ≤ f t₀ - δ * (t - t₀) := fun t ht => by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · linarith
    · have hcont : ContinuousOn f (Icc t₀ t) :=
        fun s hs => (hf_deriv s hs.1).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f
        (fun s => Vred (maxTrajectory Vred q s) i) hlt hcont
        (fun s hs => hf_deriv s (le_of_lt hs.1))
      have hle := hderiv ξ (le_of_lt hξ.1)
      have h1 : (f t - f t₀) / (t - t₀) ≤ -δ := by linarith
      have h2 := (div_le_iff₀ (sub_pos.mpr hlt)).mp h1
      linarith
  rw [escapesToInfinityForward_iff]
  intro R
  set T := max t₀ (t₀ + (R + f t₀) / δ)
  refine ⟨T, hIci (le_trans ht₀ (le_max_left _ _)), fun t _ hTt => ?_⟩
  have htt₀ : t₀ ≤ t := le_trans (le_max_left _ _) hTt
  have hlin : f t₀ - δ * (t - t₀) ≤ -R := by
    have h1 : (R + f t₀) / δ ≤ t - t₀ := by linarith [le_max_right t₀ (t₀ + (R + f t₀) / δ)]
    have h2 := (div_le_iff₀' hδ).mp h1
    linarith
  have hnorm : |f t| ≤ ‖maxTrajectory Vred q t‖ := by
    simpa [Real.norm_eq_abs, f] using norm_le_pi_norm (maxTrajectory Vred q t) i
  exact le_trans (by linarith [hf_le t htt₀]) (le_trans (neg_le_abs _) hnorm)

private theorem line_L0_solution (x₀ : ℝ) :
    ∀ t : ℝ, HasDerivAt (fun s : ℝ => ![x₀ - s, (0 : ℝ), 0])
      (Vred ![x₀ - t, (0 : ℝ), 0]) t := fun t => by
  rw [hasDerivAt_pi]
  intro i; fin_cases i
  · simpa [Vred_apply_zero] using (hasDerivAt_const t x₀).fun_sub (hasDerivAt_id t)
  · simpa [Vred_apply_one] using hasDerivAt_const t (0 : ℝ)
  · simpa [Vred_apply_two] using hasDerivAt_const t (0 : ℝ)

private theorem line_L2_solution (x₀ : ℝ) :
    ∀ t : ℝ, HasDerivAt (fun s : ℝ => ![x₀ + s, (2 : ℝ), 0])
      (Vred ![x₀ + t, (2 : ℝ), 0]) t := fun t => by
  rw [hasDerivAt_pi]
  intro i; fin_cases i
  · have h2 : (2 : ℝ) - 1 = 1 := by norm_num
    simpa [h2] using (hasDerivAt_id t).const_add x₀
  · simpa [Vred_apply_one] using hasDerivAt_const t (2 : ℝ)
  · simpa [Vred_apply_two] using hasDerivAt_const t (0 : ℝ)

private theorem continuousOn_traj_coord {q : Fin 3 → ℝ}
    (hIci : Ici (0 : ℝ) ⊆ maxInterval Vred q) (i : Fin 3) :
    ContinuousOn (fun t => maxTrajectory Vred q t i) (Ici 0) := fun _t ht =>
  ((hasDerivAt_pi.mp (hasDerivAt_maxTrajectory contDiff_Vred q (hIci ht))) i).continuousAt
    |>.continuousWithinAt

private theorem hasDerivAt_traj_y {q : Fin 3 → ℝ}
    (hIci : Ici (0 : ℝ) ⊆ maxInterval Vred q) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => maxTrajectory Vred q s 1) (maxTrajectory Vred q t 2) t := by
  simpa only [Vred_apply_one] using
    (hasDerivAt_pi.mp (hasDerivAt_maxTrajectory contDiff_Vred q (hIci ht))) 1

private theorem hasDerivAt_traj_z {q : Fin 3 → ℝ}
    (hIci : Ici (0 : ℝ) ⊆ maxInterval Vred q) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => maxTrajectory Vred q s 2)
      (maxTrajectory Vred q t 1 * (maxTrajectory Vred q t 1 - 2)) t := by
  simpa only [Vred_apply_two] using
    (hasDerivAt_pi.mp (hasDerivAt_maxTrajectory contDiff_Vred q (hIci ht))) 2

/-- Gronwall uniqueness at the saddle line `L₂`: if a trajectory hits `(2, 0)` in the `(y, z)`
plane at some `t₁ ≥ 0`, then it started at `(2, 0)` at `t = 0`. -/
private theorem eq_two_zero_of_hit_L2 {q : Fin 3 → ℝ}
    (hIci : Ici (0 : ℝ) ⊆ maxInterval Vred q) {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hy : maxTrajectory Vred q t₁ 1 = 2) (hz : maxTrajectory Vred q t₁ 2 = 0) :
    q 1 = 2 ∧ q 2 = 0 := by
  set y : ℝ → ℝ := fun t => maxTrajectory Vred q t 1
  set z : ℝ → ℝ := fun t => maxTrajectory Vred q t 2
  have hconty : ContinuousOn y (Icc 0 t₁) :=
    (continuousOn_traj_coord hIci 1).mono fun s hs => hs.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hconty
  set K := |M| + 1
  have hK : 0 < K := by positivity
  set E : ℝ → ℝ := fun t => (y t - 2) ^ 2 + (z t) ^ 2
  set F : ℝ → ℝ := fun t => Real.exp (K * t) * E t
  have hF_deriv : ∀ t ∈ Icc 0 t₁, ∃ d ≥ 0, HasDerivAt F d t := fun t ht => by
    have hd1 : HasDerivAt y (z t) t := hasDerivAt_traj_y hIci ht.1
    have hd2 : HasDerivAt z (y t * (y t - 2)) t := hasDerivAt_traj_z hIci ht.1
    have hE : HasDerivAt E (2 * (1 + y t) * (y t - 2) * z t) t := by
      have ha : HasDerivAt (fun s => (y s - 2) ^ 2) (2 * (y t - 2) ^ (2 - 1) * z t) t :=
        (hd1.sub_const 2).pow 2
      have hb : HasDerivAt (fun s => (z s) ^ 2) (2 * (z t) ^ (2 - 1) * (y t * (y t - 2))) t :=
        hd2.pow 2
      convert ha.add hb using 1; ring
    have hexp : HasDerivAt (fun s => Real.exp (K * s)) (Real.exp (K * t) * K) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul K).exp
    have hF := hexp.mul hE
    refine ⟨Real.exp (K * t) * (K * E t + 2 * (1 + y t) * (y t - 2) * z t), ?_, ?_⟩
    · have hyM : |y t| ≤ M := by simpa [Real.norm_eq_abs] using hM t ht
      have h1y : |1 + y t| ≤ K := by
        have h1 : |1 + y t| ≤ 1 + |y t| := by simpa [abs_one] using abs_add_le (1 : ℝ) (y t)
        linarith [le_abs_self M]
      have hprod : |2 * (1 + y t) * (y t - 2) * z t| ≤ K * E t := by
        have hsq : 2 * |(y t - 2) * z t| ≤ (y t - 2) ^ 2 + (z t) ^ 2 := by
          have : 0 ≤ (|y t - 2| - |z t|) ^ 2 := sq_nonneg _
          rw [abs_mul]
          nlinarith [sq_abs (y t - 2), sq_abs (z t)]
        have habs : |2 * (1 + y t) * (y t - 2) * z t| =
            |1 + y t| * (2 * |(y t - 2) * z t|) := by
          rw [show 2 * (1 + y t) * (y t - 2) * z t =
            (1 + y t) * (2 * ((y t - 2) * z t)) by ring, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [habs]
        exact le_trans (mul_le_mul_of_nonneg_left hsq (abs_nonneg _))
          (mul_le_mul_of_nonneg_right h1y (by positivity))
      have hinner : 0 ≤ K * E t + 2 * (1 + y t) * (y t - 2) * z t := by
        linarith [neg_abs_le (2 * (1 + y t) * (y t - 2) * z t)]
      exact mul_nonneg (le_of_lt (Real.exp_pos _)) hinner
    · convert hF using 1; ring
  have hF0_le : F 0 ≤ F t₁ := by
    rcases eq_or_lt_of_le ht₁ with rfl | hlt
    · exact le_rfl
    · choose d hd_nn hd using hF_deriv
      have hcontF : ContinuousOn F (Icc 0 t₁) :=
        fun s hs => (hd s hs).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F
        (fun s => if hs : s ∈ Icc 0 t₁ then d s hs else 0) hlt hcontF
        (fun s hs => by
          have hmem : s ∈ Icc 0 t₁ := Ioo_subset_Icc_self hs
          simpa [hmem] using hd s hmem)
      have hmem : ξ ∈ Icc 0 t₁ := Ioo_subset_Icc_self hξ
      simp only [hmem, ↓reduceDIte] at hslope
      have hnn : 0 ≤ (F t₁ - F 0) / (t₁ - 0) := by linarith [hd_nn ξ hmem]
      have := (le_div_iff₀ hlt).mp (by simpa using hnn)
      linarith
  have hFt₁ : F t₁ = 0 := by simp [F, E, y, z, hy, hz]
  have hF0 : F 0 = (q 1 - 2) ^ 2 + (q 2) ^ 2 := by simp [F, E, y, z]
  rw [hFt₁, hF0] at hF0_le
  exact ⟨by nlinarith, by nlinarith⟩

private theorem U_sub_four_thirds (y : ℝ) :
    4 / 3 - U y = (2 - y) ^ 2 * (y + 1) / 3 := by
  rw [U_def]; ring

private theorem escape_of_y_gt_two_all {q : Fin 3 → ℝ}
    (hIci : Ici (0 : ℝ) ⊆ maxInterval Vred q)
    (hgt : ∀ t ≥ 0, 2 < maxTrajectory Vred q t 1) :
    EscapesToInfinityForward Vred q :=
  escapesForward_Vred_of_deriv_ge hIci 0 le_rfl zero_lt_one fun t ht => by
    rw [Vred_apply_zero]; linarith [hgt t ht]

private theorem homoclinic_pos_escape {q : Fin 3 → ℝ}
    (hIci : Ici (0 : ℝ) ⊆ maxInterval Vred q)
    (hH : Hred q = 4 / 3) (hylt : ∀ t ≥ 0, maxTrajectory Vred q t 1 < 2)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hy0 : 0 ≤ maxTrajectory Vred q t₀ 1)
    (hz0 : 0 < maxTrajectory Vred q t₀ 2) :
    EscapesToInfinityForward Vred q := by
  set y : ℝ → ℝ := fun t => maxTrajectory Vred q t 1
  set z : ℝ → ℝ := fun t => maxTrajectory Vred q t 2
  have hy_deriv : ∀ t ≥ 0, HasDerivAt y (z t) t := fun _ ht => hasDerivAt_traj_y hIci ht
  have hz_deriv : ∀ t ≥ 0, HasDerivAt z (y t * (y t - 2)) t := fun _ ht => hasDerivAt_traj_z hIci ht
  have hz_sq : ∀ t ≥ 0, (z t) ^ 2 = (2 / 3) * (2 - y t) ^ 2 * (y t + 1) := fun t ht => by
    have hE := Hred_const_along_maxTrajectory q (hIci ht)
    rw [hH, Hred_def, Gred_def] at hE
    have hU := U_sub_four_thirds (y t)
    change U (y t) + (z t) ^ 2 / 2 = 4 / 3 at hE
    linarith
  have hz_pos_all : ∀ t ≥ t₀, 0 < z t := by
    by_contra hnot; push Not at hnot
    obtain ⟨t₁, ht₁, hzt₁⟩ := hnot
    set S := {t ∈ Icc t₀ t₁ | z t ≤ 0}
    have hSne : S.Nonempty := ⟨t₁, ⟨ht₁, le_rfl⟩, hzt₁⟩
    have hSbdd : BddBelow S := ⟨t₀, fun t ht => ht.1.1⟩
    set s := sInf S
    have ht₀s : t₀ ≤ s := le_csInf hSne fun t ht => ht.1.1
    have hst₁ : s ≤ t₁ := csInf_le hSbdd ⟨⟨ht₁, le_rfl⟩, hzt₁⟩
    have hs0 : 0 ≤ s := le_trans ht₀ ht₀s
    have hzs_le : z s ≤ 0 := by
      by_contra hpos; push Not at hpos
      have hcont := (hz_deriv s hs0).continuousAt
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (z s) hpos
      obtain ⟨u, huS, hlt⟩ := exists_lt_of_csInf_lt hSne (by linarith : s < s + δ)
      have hsu : s ≤ u := csInf_le hSbdd huS
      have hdist : dist u s < δ := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
      have hzdist : |z u - z s| < z s := by simpa [Real.dist_eq] using hball hdist
      linarith [(abs_lt.mp hzdist).1, huS.2]
    have ht₀_lt_s : t₀ < s := lt_of_le_of_ne ht₀s fun heq => by rw [← heq] at hzs_le; linarith
    have hz_pos_Ico : ∀ u ∈ Ico t₀ s, 0 < z u := fun u hu => by
      by_contra hle; push Not at hle
      have huS : u ∈ S := ⟨⟨hu.1, le_trans (le_of_lt hu.2) hst₁⟩, hle⟩
      linarith [csInf_le hSbdd huS, hu.2]
    have hy_strict : y t₀ < y s := by
      have hcont : ContinuousOn y (Icc t₀ s) :=
        fun u hu => (hy_deriv u (le_trans ht₀ hu.1)).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y z ht₀_lt_s hcont
        (fun u hu => hy_deriv u (le_trans ht₀ (le_of_lt hu.1)))
      have hzξ : 0 < z ξ := hz_pos_Ico ξ ⟨le_of_lt hξ.1, hξ.2⟩
      have h1 : 0 < (y s - y t₀) / (s - t₀) := by linarith
      have h2 := (lt_div_iff₀ (sub_pos.mpr ht₀_lt_s)).mp h1
      linarith
    have hzs_eq : z s = 0 := by
      refine le_antisymm hzs_le ?_
      by_contra hneg; push Not at hneg
      have hcont := (hz_deriv s hs0).continuousAt
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (-z s) (by linarith)
      set u := max t₀ (s - δ / 2)
      have huIco : u ∈ Ico t₀ s := ⟨le_max_left _ _, max_lt ht₀_lt_s (by linarith)⟩
      have hdist : dist u s < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr huIco.2)]
        linarith [le_max_right t₀ (s - δ / 2)]
      have hzdist : |z u - z s| < -z s := by simpa [Real.dist_eq] using hball hdist
      linarith [(abs_lt.mp hzdist).2, hz_pos_Ico u huIco]
    have hsq := hz_sq s hs0
    rw [hzs_eq] at hsq
    have hpos_rhs : 0 < (2 / 3) * (2 - y s) ^ 2 * (y s + 1) := by
      have h1 : 0 < 2 - y s := by linarith [hylt s hs0]
      have h2 : 0 < y s + 1 := by linarith
      positivity
    linarith
  have hy_mono : ∀ ⦃a b : ℝ⦄, t₀ ≤ a → a ≤ b → y a ≤ y b := fun a b ha hab => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hcont : ContinuousOn y (Icc a b) :=
        fun u hu => (hy_deriv u (le_trans ht₀ (le_trans ha hu.1))).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y z hlt hcont
        (fun u hu => hy_deriv u (le_trans ht₀ (le_trans ha (le_of_lt hu.1))))
      have hzξ : 0 < z ξ := hz_pos_all ξ (le_trans ha (le_of_lt hξ.1))
      have := (lt_div_iff₀ (sub_pos.mpr hlt)).mp (by linarith : 0 < (y b - y a) / (b - a))
      linarith
  have hexists_ge : ∃ t₃ ≥ t₀, (3 / 2 : ℝ) ≤ y t₃ := by
    by_contra hnot; push Not at hnot
    set δ := Real.sqrt (1 / 6)
    have hδ : 0 < δ := Real.sqrt_pos.mpr (by norm_num)
    have hz_lb : ∀ t ≥ t₀, δ ≤ z t := fun t ht => by
      have h1 : 1 / 2 < 2 - y t := by linarith [hnot t ht]
      have h2 : 1 ≤ y t + 1 := by linarith [hy_mono le_rfl ht]
      have hsq_ge : 1 / 6 ≤ (z t) ^ 2 := by
        rw [hz_sq t (le_trans ht₀ ht)]
        have : (1 / 2 : ℝ) ^ 2 ≤ (2 - y t) ^ 2 := by nlinarith
        nlinarith
      have hsq_δ : δ ^ 2 = 1 / 6 := Real.sq_sqrt (by norm_num)
      have hz_pos := hz_pos_all t ht
      nlinarith
    have hy_lin : ∀ t ≥ t₀, y t₀ + δ * (t - t₀) ≤ y t := fun t ht => by
      rcases eq_or_lt_of_le ht with rfl | hlt
      · linarith
      · have hcont : ContinuousOn y (Icc t₀ t) :=
          fun u hu => (hy_deriv u (le_trans ht₀ hu.1)).continuousAt.continuousWithinAt
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y z hlt hcont
          (fun u hu => hy_deriv u (le_trans ht₀ (le_of_lt hu.1)))
        have h1 : δ ≤ (y t - y t₀) / (t - t₀) := by linarith [hz_lb ξ (le_of_lt hξ.1)]
        have h2 := (le_div_iff₀ (sub_pos.mpr hlt)).mp h1
        linarith
    have hbig := hy_lin (t₀ + 2 / δ) (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hδ])
    have hmul : δ * (t₀ + 2 / δ - t₀) = 2 := by field_simp [ne_of_gt hδ]; ring
    rw [hmul] at hbig
    linarith [hnot (t₀ + 2 / δ) (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hδ])]
  obtain ⟨t₃, ht₃, hy₃⟩ := hexists_ge
  exact escapesForward_Vred_of_deriv_ge hIci 0 (le_trans ht₀ ht₃) (by norm_num : (0 : ℝ) < 1 / 2)
    fun t ht => by rw [Vred_apply_zero]; linarith [hy_mono ht₃ ht]

private theorem exists_upward_zero_crossing {q : Fin 3 → ℝ}
    (hIci : Ici (0 : ℝ) ⊆ maxInterval Vred q) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ < t₂)
    (hy₁ : maxTrajectory Vred q t₁ 1 ≤ 0) (hy₂ : 0 < maxTrajectory Vred q t₂ 1) :
    ∃ tstar ∈ Ico t₁ t₂,
      maxTrajectory Vred q tstar 1 = 0 ∧ 0 ≤ maxTrajectory Vred q tstar 2 := by
  set y : ℝ → ℝ := fun t => maxTrajectory Vred q t 1
  set z : ℝ → ℝ := fun t => maxTrajectory Vred q t 2
  have hy_deriv : ∀ t ≥ 0, HasDerivAt y (z t) t := fun _ ht => hasDerivAt_traj_y hIci ht
  set S := {t ∈ Icc t₁ t₂ | y t ≤ 0}
  have hSne : S.Nonempty := ⟨t₁, ⟨le_rfl, le_of_lt ht₁₂⟩, hy₁⟩
  have hSbdd : BddAbove S := ⟨t₂, fun t ht => ht.1.2⟩
  set tstar := sSup S
  have ht₁_le : t₁ ≤ tstar := le_csSup hSbdd ⟨⟨le_rfl, le_of_lt ht₁₂⟩, hy₁⟩
  have htstar_le : tstar ≤ t₂ := csSup_le hSne fun t ht => ht.1.2
  have htstar0 : 0 ≤ tstar := le_trans ht₁ ht₁_le
  have hyt_le : y tstar ≤ 0 := by
    by_contra hpos; push Not at hpos
    have hcont := (hy_deriv tstar htstar0).continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (y tstar) hpos
    obtain ⟨u, huS, hlt⟩ := exists_lt_of_lt_csSup hSne (by linarith : tstar - δ < tstar)
    have hule : u ≤ tstar := le_csSup hSbdd huS
    have hdist : dist u tstar < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
    have hydist : |y u - y tstar| < y tstar := by simpa [Real.dist_eq] using hball hdist
    linarith [(abs_lt.mp hydist).1, huS.2]
  have htstar_lt : tstar < t₂ := lt_of_le_of_ne htstar_le fun heq => by rw [heq] at hyt_le; linarith
  have hy_pos_Ioc : ∀ u ∈ Ioc tstar t₂, 0 < y u := fun u hu => by
    by_contra hle; push Not at hle
    have huS : u ∈ S := ⟨⟨le_trans ht₁_le (le_of_lt hu.1), hu.2⟩, hle⟩
    linarith [le_csSup hSbdd huS, hu.1]
  have hyt_eq : y tstar = 0 := by
    refine le_antisymm hyt_le ?_
    by_contra hneg; push Not at hneg
    have hcont := (hy_deriv tstar htstar0).continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (-y tstar) (by linarith)
    set u := min t₂ (tstar + δ / 2)
    have huIoc : u ∈ Ioc tstar t₂ := ⟨lt_min htstar_lt (by linarith), min_le_left _ _⟩
    have hdist : dist u tstar < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr huIoc.1)]
      linarith [min_le_right t₂ (tstar + δ / 2)]
    have hydist : |y u - y tstar| < -y tstar := by simpa [Real.dist_eq] using hball hdist
    linarith [(abs_lt.mp hydist).2, hy_pos_Ioc u huIoc]
  have hzt_nn : 0 ≤ z tstar := by
    by_contra hneg; push Not at hneg
    have hcont := ((hasDerivAt_pi.mp (hasDerivAt_maxTrajectory contDiff_Vred q
      (hIci htstar0))) 2).continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (-z tstar) (by linarith)
    set u := min t₂ (tstar + δ / 2)
    have hu_gt : tstar < u := lt_min htstar_lt (by linarith)
    have hu_le : u ≤ t₂ := min_le_left _ _
    have hconty : ContinuousOn y (Icc tstar u) :=
      fun s hs => (hy_deriv s (le_trans htstar0 hs.1)).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y z hu_gt hconty
      (fun s hs => hy_deriv s (le_trans htstar0 (le_of_lt hs.1)))
    have hdist : dist ξ tstar < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
      linarith [hξ.2, min_le_right t₂ (tstar + δ / 2)]
    have hzdist : |z ξ - z tstar| < -z tstar := by simpa [Real.dist_eq] using hball hdist
    have hzξ_neg : z ξ < 0 := by linarith [(abs_lt.mp hzdist).2]
    have hyu_pos : 0 < y u := hy_pos_Ioc u ⟨hu_gt, hu_le⟩
    have hslope_pos : 0 < (y u - y tstar) / (u - tstar) :=
      div_pos (by linarith) (sub_pos.mpr hu_gt)
    linarith
  exact ⟨tstar, ⟨ht₁_le, htstar_lt⟩, hyt_eq, hzt_nn⟩

private theorem homoclinic_nonpos_escape {q : Fin 3 → ℝ}
    (hIci : Ici (0 : ℝ) ⊆ maxInterval Vred q)
    (hH : Hred q = 4 / 3) (hylt : ∀ t ≥ 0, maxTrajectory Vred q t 1 < 2)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hy₁ : maxTrajectory Vred q t₁ 1 ≤ 0) :
    EscapesToInfinityForward Vred q := by
  by_cases hall : ∀ t ≥ t₁, maxTrajectory Vred q t 1 ≤ 0
  · exact escapesForward_Vred_of_deriv_le hIci 0 ht₁ zero_lt_one fun t ht => by
      rw [Vred_apply_zero]; linarith [hall t ht]
  · push Not at hall
    obtain ⟨t₂, ht₂, hy₂⟩ := hall
    have ht₁₂ : t₁ < t₂ := lt_of_le_of_ne ht₂ fun heq => by rw [← heq] at hy₂; linarith
    obtain ⟨tstar, htstar, hyt, hzt_nn⟩ := exists_upward_zero_crossing hIci ht₁ ht₁₂ hy₁ hy₂
    have htstar0 : 0 ≤ tstar := le_trans ht₁ htstar.1
    have hE := Hred_const_along_maxTrajectory q (hIci htstar0)
    rw [hH, Hred_def, Gred_def, hyt, U_zero, zero_add] at hE
    have hzt_pos : 0 < maxTrajectory Vred q tstar 2 := by
      rcases eq_or_lt_of_le hzt_nn with h0 | hpos
      · rw [← h0] at hE; norm_num at hE
      · exact hpos
    exact homoclinic_pos_escape hIci hH hylt htstar0 (le_of_eq hyt.symm) hzt_pos

private theorem above_pos_escape {q : Fin 3 → ℝ}
    (hIci : Ici (0 : ℝ) ⊆ maxInterval Vred q) {c : ℝ} (hc : 4 / 3 < c) (hH : Hred q = c)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hy0 : 0 ≤ maxTrajectory Vred q t₀ 1)
    (hz0 : 0 < maxTrajectory Vred q t₀ 2) :
    EscapesToInfinityForward Vred q := by
  set y : ℝ → ℝ := fun t => maxTrajectory Vred q t 1
  set z : ℝ → ℝ := fun t => maxTrajectory Vred q t 2
  set ε := Real.sqrt (2 * (c - 4 / 3))
  have hε : 0 < ε := Real.sqrt_pos.mpr (by linarith)
  have hε_sq : ε ^ 2 = 2 * (c - 4 / 3) := Real.sq_sqrt (by linarith)
  have hy_deriv : ∀ t ≥ 0, HasDerivAt y (z t) t := fun _ ht => hasDerivAt_traj_y hIci ht
  have hz_deriv : ∀ t ≥ 0, HasDerivAt z (y t * (y t - 2)) t := fun _ ht => hasDerivAt_traj_z hIci ht
  have hz_abs_ge : ∀ t ≥ 0, 0 ≤ y t → ε ≤ |z t| := fun t ht hy_nn => by
    have hE := Hred_const_along_maxTrajectory q (hIci ht)
    rw [hH, Hred_def, Gred_def] at hE
    have hUle : U (y t) ≤ 4 / 3 := by
      have h1 := U_sub_four_thirds (y t)
      have h2 : 0 ≤ (2 - y t) ^ 2 * (y t + 1) / 3 := by positivity
      linarith
    have hsq : ε ^ 2 ≤ |z t| ^ 2 := by
      rw [sq_abs]
      change U (y t) + (z t) ^ 2 / 2 = c at hE
      linarith
    nlinarith [abs_nonneg (z t)]
  have hz_pos_all : ∀ t ≥ t₀, 0 < z t ∧ 0 ≤ y t := by
    have hpos : ∀ t ≥ t₀, 0 < z t := by
      by_contra hnot; push Not at hnot
      obtain ⟨t₁, ht₁, hzt₁⟩ := hnot
      set S := {t ∈ Icc t₀ t₁ | z t ≤ 0}
      have hSne : S.Nonempty := ⟨t₁, ⟨ht₁, le_rfl⟩, hzt₁⟩
      have hSbdd : BddBelow S := ⟨t₀, fun t ht => ht.1.1⟩
      set s := sInf S
      have ht₀s : t₀ ≤ s := le_csInf hSne fun t ht => ht.1.1
      have hst₁ : s ≤ t₁ := csInf_le hSbdd ⟨⟨ht₁, le_rfl⟩, hzt₁⟩
      have hs0 : 0 ≤ s := le_trans ht₀ ht₀s
      have hzs_le : z s ≤ 0 := by
        by_contra hpos; push Not at hpos
        have hcont := (hz_deriv s hs0).continuousAt
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (z s) hpos
        obtain ⟨u, huS, hlt⟩ := exists_lt_of_csInf_lt hSne (by linarith : s < s + δ)
        have hsu : s ≤ u := csInf_le hSbdd huS
        have hdist : dist u s < δ := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
        have hzdist : |z u - z s| < z s := by simpa [Real.dist_eq] using hball hdist
        linarith [(abs_lt.mp hzdist).1, huS.2]
      have ht₀_lt_s : t₀ < s := lt_of_le_of_ne ht₀s fun heq => by rw [← heq] at hzs_le; linarith
      have hz_pos_Ico : ∀ u ∈ Ico t₀ s, 0 < z u := fun u hu => by
        by_contra hle; push Not at hle
        have huS : u ∈ S := ⟨⟨hu.1, le_trans (le_of_lt hu.2) hst₁⟩, hle⟩
        linarith [csInf_le hSbdd huS, hu.2]
      have hy_gt : y t₀ < y s := by
        have hcont : ContinuousOn y (Icc t₀ s) :=
          fun u hu => (hy_deriv u (le_trans ht₀ hu.1)).continuousAt.continuousWithinAt
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y z ht₀_lt_s hcont
          (fun u hu => hy_deriv u (le_trans ht₀ (le_of_lt hu.1)))
        have hzξ : 0 < z ξ := hz_pos_Ico ξ ⟨le_of_lt hξ.1, hξ.2⟩
        have := (lt_div_iff₀ (sub_pos.mpr ht₀_lt_s)).mp (by linarith : 0 < (y s - y t₀) / (s - t₀))
        linarith
      have hzs_eq : z s = 0 := by
        refine le_antisymm hzs_le ?_
        by_contra hneg; push Not at hneg
        have hcont := (hz_deriv s hs0).continuousAt
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (-z s) (by linarith)
        set u := max t₀ (s - δ / 2)
        have huIco : u ∈ Ico t₀ s := ⟨le_max_left _ _, max_lt ht₀_lt_s (by linarith)⟩
        have hdist : dist u s < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr huIco.2)]
          linarith [le_max_right t₀ (s - δ / 2)]
        have hzdist : |z u - z s| < -z s := by simpa [Real.dist_eq] using hball hdist
        linarith [(abs_lt.mp hzdist).2, hz_pos_Ico u huIco]
      have habs := hz_abs_ge s hs0 (by linarith)
      rw [hzs_eq, abs_zero] at habs
      linarith
    intro t ht
    refine ⟨hpos t ht, ?_⟩
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact hy0
    · have hcont : ContinuousOn y (Icc t₀ t) :=
        fun u hu => (hy_deriv u (le_trans ht₀ hu.1)).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y z hlt hcont
        (fun u hu => hy_deriv u (le_trans ht₀ (le_of_lt hu.1)))
      have hzξ := hpos ξ (le_of_lt hξ.1)
      have := (lt_div_iff₀ (sub_pos.mpr hlt)).mp (by linarith : 0 < (y t - y t₀) / (t - t₀))
      linarith
  exact escapesForward_Vred_of_deriv_ge hIci 1 ht₀ hε fun t ht => by
    obtain ⟨hzp, hyn⟩ := hz_pos_all t ht
    have habs := hz_abs_ge t (le_trans ht₀ ht) hyn
    rw [abs_of_pos hzp] at habs
    simpa [Vred_apply_one] using habs

private theorem above_nonpos_escape {q : Fin 3 → ℝ}
    (hIci : Ici (0 : ℝ) ⊆ maxInterval Vred q) {c : ℝ} (hc : 4 / 3 < c) (hH : Hred q = c)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hy₁ : maxTrajectory Vred q t₁ 1 ≤ 0) :
    EscapesToInfinityForward Vred q := by
  by_cases hall : ∀ t ≥ t₁, maxTrajectory Vred q t 1 ≤ 0
  · exact escapesForward_Vred_of_deriv_le hIci 0 ht₁ zero_lt_one fun t ht => by
      rw [Vred_apply_zero]; linarith [hall t ht]
  · push Not at hall
    obtain ⟨t₂, ht₂, hy₂⟩ := hall
    have ht₁₂ : t₁ < t₂ := lt_of_le_of_ne ht₂ fun heq => by rw [← heq] at hy₂; linarith
    obtain ⟨tstar, htstar, hyt, hzt_nn⟩ := exists_upward_zero_crossing hIci ht₁ ht₁₂ hy₁ hy₂
    have htstar0 : 0 ≤ tstar := le_trans ht₁ htstar.1
    have hE := Hred_const_along_maxTrajectory q (hIci htstar0)
    rw [hH, Hred_def, Gred_def, hyt, U_zero, zero_add] at hE
    have hzt_pos : 0 < maxTrajectory Vred q tstar 2 := by
      rcases eq_or_lt_of_le hzt_nn with h0 | hpos
      · rw [← h0] at hE; linarith
      · exact hpos
    exact above_pos_escape hIci hc hH htstar0 (le_of_eq hyt.symm) hzt_pos

private theorem escapesToInfinityForward_Vred_of_notMem_periodAnnulus {q : Fin 3 → ℝ}
    (hq : (q 1, q 2) ∉ periodAnnulus) :
    EscapesToInfinityForward Vred q := by
  by_cases hL0 : q 1 = 0 ∧ q 2 = 0
  · have hqeq : q = ![q 0 - 0, (0 : ℝ), 0] := by
      ext i; fin_cases i
      · simp
      · simpa using hL0.1
      · simpa using hL0.2
    have hI : maxInterval Vred q = univ :=
      maxInterval_eq_univ_of_global hqeq.symm (line_L0_solution (q 0))
    have htr : ∀ t, maxTrajectory Vred q t = ![q 0 - t, (0 : ℝ), 0] := fun t => by
      conv_lhs => rw [hqeq]
      exact maxTrajectory_eq_of_global contDiff_Vred (line_L0_solution (q 0)) t
    rw [escapesToInfinityForward_iff]
    intro R
    refine ⟨max 0 (R + q 0), hI ▸ mem_univ _, fun t _ ht => ?_⟩
    have hnorm : |maxTrajectory Vred q t 0| ≤ ‖maxTrajectory Vred q t‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (maxTrajectory Vred q t) 0
    have h0 : maxTrajectory Vred q t 0 = q 0 - t := by rw [htr t]; rfl
    rw [h0] at hnorm
    have h1 : R ≤ -(q 0 - t) := by linarith [le_max_right 0 (R + q 0)]
    exact le_trans h1 (le_trans (neg_le_abs _) hnorm)
  by_cases hL2 : q 1 = 2 ∧ q 2 = 0
  · have hqeq : q = ![q 0 + 0, (2 : ℝ), 0] := by
      ext i; fin_cases i
      · simp
      · simpa using hL2.1
      · simpa using hL2.2
    have hI : maxInterval Vred q = univ :=
      maxInterval_eq_univ_of_global hqeq.symm (line_L2_solution (q 0))
    have htr : ∀ t, maxTrajectory Vred q t = ![q 0 + t, (2 : ℝ), 0] := fun t => by
      conv_lhs => rw [hqeq]
      exact maxTrajectory_eq_of_global contDiff_Vred (line_L2_solution (q 0)) t
    rw [escapesToInfinityForward_iff]
    intro R
    refine ⟨max 0 (R - q 0), hI ▸ mem_univ _, fun t _ ht => ?_⟩
    have hnorm : |maxTrajectory Vred q t 0| ≤ ‖maxTrajectory Vred q t‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (maxTrajectory Vred q t) 0
    have h0 : maxTrajectory Vred q t 0 = q 0 + t := by rw [htr t]; rfl
    rw [h0] at hnorm
    have h1 : R ≤ q 0 + t := by linarith [le_max_right 0 (R - q 0)]
    exact le_trans h1 (le_trans (le_abs_self _) hnorm)
  by_cases hbdd : BddAbove (maxInterval Vred q)
  · exact escapesToInfinityForward_of_bddAbove contDiff_Vred hbdd
  have hIci : Ici (0 : ℝ) ⊆ maxInterval Vred q :=
    Ici_zero_subset_maxInterval_of_not_bddAbove contDiff_Vred hbdd
  set c := Hred q with hc_def
  rcases lt_trichotomy c (4 / 3) with hclt | hceq | hcgt
  · have hq1_gt : 2 < q 1 := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with h2 | hlt2
      · have hE : c = U 2 + (q 2) ^ 2 / 2 := by rw [hc_def, Hred_def, Gred_def, h2]
        rw [U_two] at hE
        linarith [sq_nonneg (q 2)]
      · have hpos : 0 < c := by
          rw [hc_def, Hred_def, Gred_def, U_def]
          have h2 : (q 1) ^ 2 - (q 1) ^ 3 / 3 = (q 1) ^ 2 * (3 - q 1) / 3 := by ring
          rw [h2]
          by_cases hq10 : q 1 = 0
          · have hq20 : q 2 ≠ 0 := fun h => hL0 ⟨hq10, h⟩
            have hsq : 0 < (q 2) ^ 2 / 2 := by positivity
            rw [hq10]; linarith
          · have : 0 < (q 1) ^ 2 * (3 - q 1) / 3 := by
              have : 0 < 3 - q 1 := by linarith
              have : 0 < (q 1) ^ 2 := sq_pos_of_ne_zero hq10
              positivity
            linarith [sq_nonneg (q 2)]
        have hcG : c = Gred (q 1) (q 2) := by rw [hc_def, Hred_def]
        exact hq ((mem_periodAnnulus_iff _).mpr ⟨⟨hcG ▸ hpos, hcG ▸ hclt⟩, hlt2⟩)
    refine escape_of_y_gt_two_all hIci fun t ht => ?_
    by_contra hle; push Not at hle
    have hcont : ContinuousOn (fun s => maxTrajectory Vred q s 1) (Icc 0 t) :=
      (continuousOn_traj_coord hIci 1).mono fun s hs => hs.1
    have h0val : maxTrajectory Vred q 0 1 = q 1 := by simp
    obtain ⟨s, hs, hys⟩ := intermediate_value_Icc' ht hcont ⟨hle, by linarith [h0val]⟩
    dsimp only at hys
    have hE := Hred_const_along_maxTrajectory q (hIci hs.1)
    rw [Hred_def, Gred_def, hys, U_two] at hE
    linarith [sq_nonneg (maxTrajectory Vred q s 2)]
  · rcases lt_trichotomy (q 1) 2 with hlt2 | heq2 | hgt2
    · have hylt : ∀ t ≥ 0, maxTrajectory Vred q t 1 < 2 := fun t ht => by
        by_contra hge; push Not at hge
        have hcont : ContinuousOn (fun s => maxTrajectory Vred q s 1) (Icc 0 t) :=
          (continuousOn_traj_coord hIci 1).mono fun s hs => hs.1
        have h0val : maxTrajectory Vred q 0 1 = q 1 := by simp
        obtain ⟨s, hs, hys⟩ := intermediate_value_Icc ht hcont ⟨by linarith [h0val], hge⟩
        dsimp only at hys
        have hE := Hred_const_along_maxTrajectory q (hIci hs.1)
        rw [← hc_def, hceq, Hred_def, Gred_def, hys, U_two] at hE
        have hzs : maxTrajectory Vred q s 2 = 0 := by nlinarith
        exact hL2 (eq_two_zero_of_hit_L2 hIci hs.1 hys hzs)
      rcases le_or_gt (q 1) 0 with hq1_le | hq1_pos
      · exact homoclinic_nonpos_escape hIci hceq hylt le_rfl (by simpa using hq1_le)
      · have hq2_ne : q 2 ≠ 0 := by
          intro hz0
          have hE : U (q 1) = 4 / 3 := by
            have := hc_def.symm.trans hceq
            rw [Hred_def, Gred_def, hz0] at this; linarith
          have h1 := U_sub_four_thirds (q 1)
          have hpos : 0 < (2 - q 1) ^ 2 * (q 1 + 1) / 3 := by
            have : 0 < 2 - q 1 := by linarith
            have : 0 < q 1 + 1 := by linarith
            positivity
          linarith
        rcases lt_or_gt_of_ne hq2_ne with hq2_neg | hq2_pos
        · have hexists_le : ∃ t₁ ≥ 0, maxTrajectory Vred q t₁ 1 ≤ 0 := by
            by_contra hnot; push Not at hnot
            set y : ℝ → ℝ := fun t => maxTrajectory Vred q t 1
            set z : ℝ → ℝ := fun t => maxTrajectory Vred q t 2
            have hy_deriv : ∀ t ≥ 0, HasDerivAt y (z t) t := fun _ ht => hasDerivAt_traj_y hIci ht
            have hz_deriv : ∀ t ≥ 0, HasDerivAt z (y t * (y t - 2)) t :=
              fun _ ht => hasDerivAt_traj_z hIci ht
            have hz_le : ∀ t ≥ 0, z t ≤ q 2 := fun t ht => by
              rcases eq_or_lt_of_le ht with rfl | hlt
              · simp [z]
              · have hcont : ContinuousOn z (Icc 0 t) :=
                  fun u hu => (hz_deriv u hu.1).continuousAt.continuousWithinAt
                obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope z
                  (fun u => y u * (y u - 2)) hlt hcont (fun u hu => hz_deriv u (le_of_lt hu.1))
                have hneg : y ξ * (y ξ - 2) < 0 :=
                  mul_neg_of_pos_of_neg (hnot ξ (le_of_lt hξ.1))
                    (by linarith [hylt ξ (le_of_lt hξ.1)])
                have h1 : (z t - z 0) / (t - 0) ≤ 0 := by linarith
                have h2 := (div_le_iff₀ hlt).mp (by simpa using h1)
                have hz0 : z 0 = q 2 := by simp [z]
                linarith
            have hy_le : ∀ t ≥ 0, y t ≤ q 1 + q 2 * t := fun t ht => by
              rcases eq_or_lt_of_le ht with rfl | hlt
              · simp [y]
              · have hcont : ContinuousOn y (Icc 0 t) :=
                  fun u hu => (hy_deriv u hu.1).continuousAt.continuousWithinAt
                obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y z hlt hcont
                  (fun u hu => hy_deriv u (le_of_lt hu.1))
                have h1 : (y t - y 0) / (t - 0) ≤ q 2 := by linarith [hz_le ξ (le_of_lt hξ.1)]
                have h2 := (div_le_iff₀ hlt).mp (by simpa using h1)
                have hy0 : y 0 = q 1 := by simp [y]
                linarith
            set t₁ := (q 1 + 1) / (-q 2)
            have ht₁ : 0 ≤ t₁ := div_nonneg (by linarith) (by linarith)
            have hbig := hy_le t₁ ht₁
            have hmul : q 2 * t₁ = -(q 1 + 1) := by dsimp [t₁]; field_simp [ne_of_lt hq2_neg]
            linarith [hnot t₁ ht₁]
          obtain ⟨t₁, ht₁, hy₁⟩ := hexists_le
          exact homoclinic_nonpos_escape hIci hceq hylt ht₁ hy₁
        · exact homoclinic_pos_escape hIci hceq hylt le_rfl (by simp; linarith)
            (by simpa using hq2_pos)
    · exfalso
      have hE := hc_def.symm.trans hceq
      rw [Hred_def, Gred_def, heq2, U_two] at hE
      exact hL2 ⟨heq2, by nlinarith⟩
    · refine escape_of_y_gt_two_all hIci fun t ht => ?_
      by_contra hle; push Not at hle
      have hcont : ContinuousOn (fun s => maxTrajectory Vred q s 1) (Icc 0 t) :=
        (continuousOn_traj_coord hIci 1).mono fun s hs => hs.1
      have h0val : maxTrajectory Vred q 0 1 = q 1 := by simp
      obtain ⟨s, hs, hys⟩ := intermediate_value_Icc' ht hcont ⟨hle, by linarith [h0val]⟩
      dsimp only at hys
      have hE := Hred_const_along_maxTrajectory q (hIci hs.1)
      rw [← hc_def, hceq, Hred_def, Gred_def, hys, U_two] at hE
      have hzs : maxTrajectory Vred q s 2 = 0 := by nlinarith
      exact hL2 (eq_two_zero_of_hit_L2 hIci hs.1 hys hzs)
  · rcases le_or_gt (q 1) 0 with hq1_le | hq1_pos
    · exact above_nonpos_escape hIci hcgt rfl le_rfl (by simpa using hq1_le)
    · set ε := Real.sqrt (2 * (c - 4 / 3))
      have hε : 0 < ε := Real.sqrt_pos.mpr (by linarith)
      have hε_sq : ε ^ 2 = 2 * (c - 4 / 3) := Real.sq_sqrt (by linarith)
      have hz_abs_ge : ∀ t ≥ 0, 0 ≤ maxTrajectory Vred q t 1 →
          ε ≤ |maxTrajectory Vred q t 2| := fun t ht hyn => by
        have hE := Hred_const_along_maxTrajectory q (hIci ht)
        rw [← hc_def, Hred_def, Gred_def] at hE
        have hUle : U (maxTrajectory Vred q t 1) ≤ 4 / 3 := by
          have h1 := U_sub_four_thirds (maxTrajectory Vred q t 1)
          have h2 : 0 ≤ (2 - maxTrajectory Vred q t 1) ^ 2 *
              (maxTrajectory Vred q t 1 + 1) / 3 := by positivity
          linarith
        have hsq : ε ^ 2 ≤ |maxTrajectory Vred q t 2| ^ 2 := by
          rw [sq_abs]; linarith
        nlinarith [abs_nonneg (maxTrajectory Vred q t 2)]
      have hq2_abs : ε ≤ |q 2| := by simpa using hz_abs_ge 0 le_rfl (by simp; linarith)
      have hq2_ne : q 2 ≠ 0 := by intro h; rw [h, abs_zero] at hq2_abs; linarith
      rcases lt_or_gt_of_ne hq2_ne with hq2_neg | hq2_pos
      · have hexists_le : ∃ t₁ ≥ 0, maxTrajectory Vred q t₁ 1 ≤ 0 := by
          by_contra hnot; push Not at hnot
          set y : ℝ → ℝ := fun t => maxTrajectory Vred q t 1
          set z : ℝ → ℝ := fun t => maxTrajectory Vred q t 2
          have hy_deriv : ∀ t ≥ 0, HasDerivAt y (z t) t := fun _ ht => hasDerivAt_traj_y hIci ht
          have hz_le : ∀ t ≥ 0, z t ≤ -ε := fun t ht => by
            have hneg : z t < 0 := by
              by_contra hge; push Not at hge
              have hcont : ContinuousOn z (Icc 0 t) :=
                (continuousOn_traj_coord hIci 2).mono fun s hs => hs.1
              have hz0 : z 0 = q 2 := by simp [z]
              obtain ⟨s, hs, hzs⟩ := intermediate_value_Icc ht hcont ⟨by linarith [hz0], hge⟩
              have habs : ε ≤ |z s| := hz_abs_ge s hs.1 (le_of_lt (hnot s hs.1))
              rw [hzs, abs_zero] at habs; linarith
            have habs : ε ≤ |z t| := hz_abs_ge t ht (le_of_lt (hnot t ht))
            rw [abs_of_neg hneg] at habs; linarith
          have hy_le : ∀ t ≥ 0, y t ≤ q 1 - ε * t := fun t ht => by
            rcases eq_or_lt_of_le ht with rfl | hlt
            · simp [y]
            · have hcont : ContinuousOn y (Icc 0 t) :=
                fun u hu => (hy_deriv u hu.1).continuousAt.continuousWithinAt
              obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y z hlt hcont
                (fun u hu => hy_deriv u (le_of_lt hu.1))
              have h1 : (y t - y 0) / (t - 0) ≤ -ε := by linarith [hz_le ξ (le_of_lt hξ.1)]
              have h2 := (div_le_iff₀ hlt).mp (by simpa using h1)
              have hy0 : y 0 = q 1 := by simp [y]
              linarith
          set t₁ := (q 1 + 1) / ε
          have ht₁ : 0 ≤ t₁ := div_nonneg (by linarith) (le_of_lt hε)
          have hbig := hy_le t₁ ht₁
          have hmul : ε * t₁ = q 1 + 1 := by dsimp [t₁]; field_simp [ne_of_gt hε]
          linarith [hnot t₁ ht₁]
        obtain ⟨t₁, ht₁, hy₁⟩ := hexists_le
        exact above_nonpos_escape hIci hcgt rfl ht₁ hy₁
      · exact above_pos_escape hIci hcgt rfl le_rfl (by simp; linarith) (by simpa using hq2_pos)

/-- Every trajectory of `Vred` outside `ℝ × periodAnnulus` escapes to infinity in both forward
and backward time. -/
theorem escapesToInfinityBoth_Vred_of_notMem_periodAnnulus {q : Fin 3 → ℝ}
    (hq : (q 1, q 2) ∉ periodAnnulus) :
    EscapesToInfinityBoth Vred q := by
  rw [escapesToInfinityBoth_iff, escapesToInfinityBackward_Vred_iff_forward_revRed]
  refine ⟨escapesToInfinityForward_Vred_of_notMem_periodAnnulus hq, ?_⟩
  apply escapesToInfinityForward_Vred_of_notMem_periodAnnulus
  intro hmem
  apply hq
  rw [mem_periodAnnulus_iff] at hmem ⊢
  simpa [Gred_def] using hmem

end

end

end Papers.arxiv_2209_06986
