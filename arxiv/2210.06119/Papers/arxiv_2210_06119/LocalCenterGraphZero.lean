/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, Balázs Boros, Josef Hofbauer,
   "The smallest bimolecular mass-action system with a vertical Andronov-Hopf bifurcation",
   arXiv:2210.06119, https://arxiv.org/abs/2210.06119, DOI:
   https://doi.org/10.1016/j.aml.2023.108671. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06119.PolarCenterTaylor

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Local Real-Analytic Center Graph at the Origin

Fourier-to-Cartesian synthesis from the homogeneous trigonometric-polynomial Taylor coefficients of
`h_pol(ρ, θ)`, agreement of the local graph `g₀(p, q)` with `poincareFixedPoint κ q`, forward
invariance of its graph under `transformedSemiflow κ`, and backward-orbit representation from the
positive `q`-axis for Murad Banaji, Balázs Boros, and Josef Hofbauer, *The smallest bimolecular
mass-action system with a vertical Andronov--Hopf bifurcation* (`arXiv:2210.06119`), formalized in
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_06119.exists_local_center_graph_zero`: existence of `0 < δ_in ≤ δ_out` and a
  real-analytic function `g₀ : (Fin 2 → ℝ) → ℝ` on `Metric.ball 0 δ_out` with `g₀ 0 = 0`, matching
  `poincareFixedPoint κ q` on `{![0, q] | 0 < q < δ_out}`, whose graph over `Metric.ball 0 δ_in`
  evolves inside the graph over `Metric.ball 0 δ_out` and every nonzero point of which lies on the
  forward orbit of `![0, q, poincareFixedPoint κ q]` for some `0 < q < δ_out`.

## Source correspondence

- `sections/3_analysis.tex`:
  - Fourier-to-Cartesian synthesis, local real-analyticity of `M` at `0`, and invariance of the
    local center graph (`lines 126–138`): `exists_local_center_graph_zero`.
-/

@[expose] public section

open Filter Function Metric ODE Set
open scoped Topology

namespace Papers.arxiv_2210_06119

private lemma norm_cons_zero_eq {a : ℝ} (ha : 0 < a) :
    ‖(![a, 0] : Fin 2 → ℝ)‖ = a := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg ha.le).mpr fun i ↦ ?_) ?_
  · fin_cases i <;> simp [abs_of_pos ha, ha.le]
  · calc a = ‖(![a, 0] : Fin 2 → ℝ) 0‖ := by simp [abs_of_pos ha]
      _ ≤ ‖(![a, 0] : Fin 2 → ℝ)‖ := norm_le_pi_norm _ 0

private lemma exists_hamiltonianH_sublevel_subset_ball {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    {r : ℝ} (hr : 0 < r) :
    ∃ L_r : ℝ, 0 < L_r ∧ ∀ v : Fin 2 → ℝ, hamiltonianH κ v < L_r → v ∈ Metric.ball 0 r := by
  have h3 := hκ 3
  have hsph_ne : (Metric.sphere (0 : Fin 2 → ℝ) (r / 2)).Nonempty := by
    refine ⟨![r / 2, 0], ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_cons_zero_eq (half_pos hr)]
  obtain ⟨pq_min, hpq_min_sph, hpq_min_le⟩ :=
    (isCompact_sphere (0 : Fin 2 → ℝ) (r / 2)).exists_isMinOn hsph_ne
      (continuous_hamiltonianH κ).continuousOn
  have hL_sph : 0 < hamiltonianH κ pq_min := by
    have hne0 : pq_min ≠ 0 := by
      intro h0; rw [h0, Metric.mem_sphere, dist_zero_right, norm_zero] at hpq_min_sph
      linarith [half_pos hr]
    exact lt_of_le_of_ne (hamiltonianH_nonneg hκ pq_min)
      (Ne.symm (mt (hamiltonianH_eq_zero_iff hκ).mp hne0))
  refine ⟨hamiltonianH κ pq_min, hL_sph, fun u hu ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  by_contra hge; push Not at hge
  have ht_le : r / 2 ≤ ‖u‖ := by linarith [half_pos hr]
  have hu_pos : 0 < ‖u‖ := by linarith [half_pos hr]
  let s : ℝ := (r / 2) / ‖u‖
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := (div_le_one hu_pos).mpr ht_le
  let u_s : Fin 2 → ℝ := s • u
  have hu_s_sph : u_s ∈ Metric.sphere (0 : Fin 2 → ℝ) (r / 2) := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hs0]
    dsimp [s]; exact div_mul_cancel₀ _ hu_pos.ne'
  have hH_mono : hamiltonianH κ u_s ≤ hamiltonianH κ u := by
    simp only [hamiltonianH_def, u_s, Pi.smul_apply, smul_eq_mul]
    have hp_le : κ 1 / 2 * (s * u 0) ^ 2 ≤ κ 1 / 2 * u 0 ^ 2 := by
      have hsq : (s * u 0) ^ 2 ≤ u 0 ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg (u 0)) (pow_le_one₀ hs0 hs1)
      exact mul_le_mul_of_nonneg_left hsq (half_pos (hκ 1)).le
    have hq_le : potentialQ κ (s * u 1) ≤ potentialQ κ (u 1) := by
      rcases le_or_gt 0 (u 1) with hq | hq
      · exact (strictMonoOn_potentialQ_Ici h3).monotoneOn
          (mul_nonneg hs0 hq) hq (mul_le_of_le_one_left hq hs1)
      · exact (strictAntiOn_potentialQ_Iic h3).antitoneOn
          hq.le (mul_nonpos_of_nonneg_of_nonpos hs0 hq.le) (by
            have h1 : s * u 1 - u 1 = (1 - s) * (-u 1) := by ring
            have h2 : 0 ≤ (1 - s) * (-u 1) :=
              mul_nonneg (sub_nonneg.mpr hs1) (neg_nonneg.mpr hq.le)
            have h3' : 0 ≤ s * u 1 - u 1 := h1.symm ▸ h2
            exact sub_nonneg.mp h3')
    linarith only [hp_le, hq_le]
  exact not_lt_of_ge (hpq_min_le hu_s_sph) (lt_of_le_of_lt hH_mono hu)

private lemma exists_periodic_polar_extension {κ : Fin 4 → ℝ}
    {r_w δ₁ ε : ℝ} (hε : 0 < ε) {morseQInv : ℝ → ℝ} {h_pol : ℝ → ℝ → ℝ}
    (hh_per : ∀ ρ ∈ Metric.ball 0 δ₁, h_pol ρ (2 * Real.pi) = h_pol ρ 0)
    (hh_ode : ∀ ρ ∈ Metric.ball 0 δ₁, ∀ θ ∈ Ioo (-ε) (2 * Real.pi + ε),
      HasDerivAt (fun s ↦ h_pol ρ s) (polarFieldR κ morseQInv ρ θ (h_pol ρ θ)) θ) :
    ∃ h_per : ℝ → ℝ → ℝ,
      (∀ (ρ s : ℝ) (k : ℤ), h_per ρ (s + 2 * Real.pi * (k : ℝ)) = h_per ρ s) ∧
      (∀ (ρ s : ℝ), s ∈ Ico (0 : ℝ) (2 * Real.pi) → h_per ρ s = h_pol ρ s) ∧
      (∀ {ρ : ℝ}, |ρ| < min δ₁ (Real.sqrt (2 * κ 3) * r_w) → ∀ θ : ℝ,
        HasDerivAt (fun s ↦ h_per ρ s) (polarFieldR κ morseQInv ρ θ (h_per ρ θ)) θ) := by
  let h_per : ℝ → ℝ → ℝ := fun ρ θ ↦ h_pol ρ (θ - 2 * Real.pi * (⌊θ / (2 * Real.pi)⌋ : ℝ))
  have hh_shift : ∀ (ρ s : ℝ) (k : ℤ),
      h_per ρ (s + 2 * Real.pi * (k : ℝ)) = h_per ρ s := by
    intro ρ s k; dsimp [h_per]
    have hdiv : (s + 2 * Real.pi * (k : ℝ)) / (2 * Real.pi) = s / (2 * Real.pi) + (k : ℝ) := by
      field_simp [Real.two_pi_pos.ne']
    rw [hdiv, Int.floor_add_intCast, Int.cast_add]; congr 1; ring
  have hh_ico : ∀ (ρ s : ℝ), s ∈ Ico (0 : ℝ) (2 * Real.pi) → h_per ρ s = h_pol ρ s := by
    intro ρ s hs
    have hfl : ⌊s / (2 * Real.pi)⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr
        ⟨div_nonneg hs.1 Real.two_pi_pos.le, (div_lt_one Real.two_pi_pos).mpr hs.2⟩
    simp [h_per, hfl]
  refine ⟨h_per, hh_shift, hh_ico, fun {ρ} hρ θ ↦ ?_⟩
  have hρ1 : ρ ∈ Metric.ball 0 δ₁ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact lt_of_lt_of_le hρ (min_le_left _ _)
  have hF_int : ∀ (s : ℝ) (m : ℤ) (r : ℝ),
      polarFieldR κ morseQInv ρ (s - 2 * Real.pi * (m : ℝ)) r =
        polarFieldR κ morseQInv ρ s r := by
    intro s m r
    rw [polarFieldR_def, polarFieldR_def, polarP_def, polarP_def, polarQ_def, polarQ_def]
    have hc : Real.cos (s - 2 * Real.pi * (m : ℝ)) = Real.cos s := by
      have : s = (s - 2 * Real.pi * (m : ℝ)) + (m : ℤ) * (2 * Real.pi) := by ring
      conv_rhs => rw [this, Real.cos_add_int_mul_two_pi]
    have hs : Real.sin (s - 2 * Real.pi * (m : ℝ)) = Real.sin s := by
      have : s = (s - 2 * Real.pi * (m : ℝ)) + (m : ℤ) * (2 * Real.pi) := by ring
      conv_rhs => rw [this, Real.sin_add_int_mul_two_pi]
    rw [hc, hs]
  have h2pi := Real.two_pi_pos
  let m : ℤ := ⌊θ / (2 * Real.pi)⌋
  let r : ℝ := θ - 2 * Real.pi * (m : ℝ)
  have hr_mem : r ∈ Ico (0 : ℝ) (2 * Real.pi) := by
    have hfl := Int.floor_le (θ / (2 * Real.pi))
    have hlt := Int.lt_floor_add_one (θ / (2 * Real.pi))
    refine ⟨?_, ?_⟩
    · dsimp [r, m]; linarith [(le_div_iff₀ h2pi).mp hfl]
    · dsimp [r, m]; have := (div_lt_iff₀ h2pi).mp hlt; linarith
  have hh_icc : EqOn (h_per ρ) (h_pol ρ) (Icc 0 (2 * Real.pi)) := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · have h0 := hh_shift ρ 0 1; simp only [zero_add, Int.cast_one, mul_one] at h0
      rw [h0, hh_ico ρ 0 ⟨le_rfl, h2pi⟩, hh_per ρ hρ1]
    · exact hh_ico ρ s ⟨hs.1, hlt⟩
  rcases lt_or_eq_of_le hr_mem.1 with hr_pos | hr_zero
  · have hev : h_per ρ =ᶠ[𝓝 θ] fun s ↦ h_pol ρ (s - 2 * Real.pi * (m : ℝ)) := by
      have hopen : IsOpen {s : ℝ | s - 2 * Real.pi * (m : ℝ) ∈ Ioo (0 : ℝ) (2 * Real.pi)} :=
        isOpen_Ioo.preimage (continuous_id.sub continuous_const)
      filter_upwards [hopen.mem_nhds ⟨hr_pos, hr_mem.2⟩] with s hs
      have hshift : s = (s - 2 * Real.pi * (m : ℝ)) + 2 * Real.pi * (m : ℝ) := by ring
      rw [hshift, hh_shift, hh_ico _ _ ⟨hs.1.le, hs.2⟩]; congr 1; ring
    have hd0 := (HasDerivAt.comp θ
      (hh_ode ρ hρ1 r ⟨by linarith [hr_pos], by linarith [hr_mem.2]⟩)
      ((hasDerivAt_id θ).sub_const (2 * Real.pi * (m : ℝ)))).congr_deriv (by
        rw [mul_one, hF_int θ m])
    exact hd0.congr_of_eventuallyEq hev
  · have hθ_eq : θ = 2 * Real.pi * (m : ℝ) := by dsimp [r, m] at hr_zero; linarith
    have hd_right : HasDerivWithinAt (h_per ρ) (polarFieldR κ morseQInv ρ θ (h_per ρ θ))
        (Ici θ) θ := by
      have hev : EqOn (h_per ρ) (fun s ↦ h_pol ρ (s - 2 * Real.pi * (m : ℝ)))
          (Ico θ (θ + 2 * Real.pi)) := by
        intro s hs
        have hshift : s = (s - 2 * Real.pi * (m : ℝ)) + 2 * Real.pi * (m : ℝ) := by ring
        rw [hshift, hh_shift, hh_ico _ _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]; congr 1; ring
      have hsub0 : θ - 2 * Real.pi * (m : ℝ) = 0 := by rw [hθ_eq]; ring
      have hd0 := ((hh_ode ρ hρ1 0 ⟨by linarith, by positivity⟩).comp_of_eq θ
        ((hasDerivAt_id θ).sub_const (2 * Real.pi * (m : ℝ)))
        hsub0.symm).hasDerivWithinAt (s := Ici θ)
      refine (hd0.congr_of_eventuallyEq_of_mem
        (Filter.eventuallyEq_of_mem (Ico_mem_nhdsGE (by linarith)) fun s hs ↦ hev hs)
        self_mem_Ici).congr_deriv ?_
      have h0_eq : h_pol ρ 0 = h_per ρ θ := by
        rw [hθ_eq]; have := hh_shift ρ 0 m; rw [zero_add] at this; rw [this]
        exact (hh_ico ρ 0 ⟨le_rfl, h2pi⟩).symm
      rw [mul_one, h0_eq, hθ_eq]
      have := hF_int (2 * Real.pi * (m : ℝ)) m (h_per ρ (2 * Real.pi * (m : ℝ)))
      simpa using this
    have hd_left : HasDerivWithinAt (h_per ρ) (polarFieldR κ morseQInv ρ θ (h_per ρ θ))
        (Iic θ) θ := by
      have hev : EqOn (h_per ρ) (fun s ↦ h_pol ρ (s - 2 * Real.pi * ((m - 1 : ℤ) : ℝ)))
          (Ioc (θ - 2 * Real.pi) θ) := by
        intro s hs
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · rw [hθ_eq]; have := hh_shift ρ 0 m; rw [zero_add] at this
          rw [this, hh_ico ρ 0 ⟨le_rfl, h2pi⟩, ← hh_per ρ hρ1]
          congr 1; push_cast; ring
        · have hshift : s = (s - 2 * Real.pi * ((m - 1 : ℤ) : ℝ)) +
              2 * Real.pi * ((m - 1 : ℤ) : ℝ) := by ring
          rw [hshift, hh_shift, hh_ico _ _ ⟨by push_cast; linarith [hs.1],
            by push_cast; linarith⟩]
          congr 1; ring
      have hsub : θ - 2 * Real.pi * ((m - 1 : ℤ) : ℝ) = 2 * Real.pi := by
        rw [hθ_eq]; push_cast; ring
      have hd0 := ((hh_ode ρ hρ1 (2 * Real.pi) ⟨by linarith, by linarith⟩).comp_of_eq θ
        ((hasDerivAt_id θ).sub_const (2 * Real.pi * ((m - 1 : ℤ) : ℝ)))
        hsub.symm).hasDerivWithinAt (s := Iic θ)
      refine (hd0.congr_of_eventuallyEq_of_mem
        (Filter.eventuallyEq_of_mem (Ioc_mem_nhdsLE (by linarith)) fun s hs ↦ hev hs)
        self_mem_Iic).congr_deriv ?_
      have h2pi_eq : h_pol ρ (2 * Real.pi) = h_per ρ θ := by
        rw [hh_per ρ hρ1, hθ_eq]; have := hh_shift ρ 0 m; rw [zero_add] at this; rw [this]
        exact (hh_ico ρ 0 ⟨le_rfl, h2pi⟩).symm
      rw [mul_one, h2pi_eq, hθ_eq]
      have hF := hF_int (2 * Real.pi * (m : ℝ)) (m - 1) (h_per ρ (2 * Real.pi * (m : ℝ)))
      have harg : 2 * Real.pi * (m : ℝ) - 2 * Real.pi * ((m - 1 : ℤ) : ℝ) = 2 * Real.pi := by
        push_cast; ring
      rwa [harg] at hF
    have hall := hd_left.union hd_right
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hall
    exact hall

private lemma exists_global_ode_of_bounded {v : ℝ → ℝ} (hv_cd : ContDiffOn ℝ 1 v Set.univ)
    {C : ℝ} (hC : 0 < C) (hv : ∀ x, |v x| ≤ C) (θ₀ : ℝ) :
    ∃ γ : ℝ → ℝ, γ 0 = θ₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivAt γ (v (γ t)) t := by
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hv_cd (mem_univ θ₀)
  have hIci_sub : Ici (0 : ℝ) ⊆ J := by
    have hunb : ¬ BddAbove J := fun hbdd ↦ by
      have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
      have hb_pos : 0 < sSup J :=
        lt_of_lt_of_le (half_pos hε)
          (hlub.1 (hball ⟨by linarith only [hε], by linarith only [hε]⟩))
      have hIco_sub : Ico 0 (sSup J) ⊆ J := fun t ht ↦ by
        obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
        exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
      let K : Set ℝ := Icc (θ₀ - C * sSup J) (θ₀ + C * sSup J)
      have hK : IsCompact K := isCompact_Icc
      have hγ_trap : ∀ t ∈ Ico 0 (sSup J), γ t ∈ K := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · rw [hγ0]
          have h0 : 0 ≤ C * sSup J := mul_nonneg hC.le hb_pos.le
          exact ⟨by linarith only [h0], by linarith only [h0]⟩
        · have hsub : Icc 0 t ⊆ J := fun s hs ↦ hIco_sub ⟨hs.1, hs.2.trans_lt ht.2⟩
          obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope γ (fun s ↦ v (γ s)) ht_pos
            (fun s hs ↦ (hγ_sol s (hsub hs)).2.continuousAt.continuousWithinAt)
            (fun s hs ↦ (hγ_sol s (hsub (Ioo_subset_Icc_self hs))).2)
          rw [hγ0, sub_zero, eq_div_iff ht_pos.ne'] at hξ
          obtain ⟨hv_lo, hv_hi⟩ := abs_le.mp (hv (γ ξ))
          have hprod_lo : -C * sSup J ≤ v (γ ξ) * t := by nlinarith [ht.2, hC]
          have hprod_hi : v (γ ξ) * t ≤ C * sSup J := by nlinarith [ht.2, hC]
          exact ⟨by linarith only [hξ, hprod_lo], by linarith only [hξ, hprod_hi]⟩
      obtain ⟨t, ht_Ioo, ht_notK⟩ :=
        (Filter.Eventually.and (Ioo_mem_nhdsLT hb_pos)
          (hescape hbdd K hK (subset_univ K))).exists
      exact ht_notK (hγ_trap t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
    intro t ht
    obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
  exact ⟨γ, hγ0, fun t ht ↦ (hγ_sol t (hIci_sub ht)).2⟩

/-- Local real-analytic center graph at the origin: for positive rate constants `κ`, there exist
`0 < δ_in ≤ δ_out` and a real-analytic function `g₀ : (Fin 2 → ℝ) → ℝ` on `Metric.ball 0 δ_out`
with `g₀ 0 = 0`, agreeing with `poincareFixedPoint κ q` for `0 < q < δ_out`, such that:
1. every forward trajectory starting at `![u 0, u 1, g₀ u]` with `u ∈ Metric.ball 0 δ_in` stays in
   the graph of `g₀` over `Metric.ball 0 δ_out`, and
2. every `![u 0, u 1, g₀ u]` with `u ∈ Metric.ball 0 δ_in` and `u ≠ 0` lies on the forward orbit
   `transformedSemiflow κ t ![0, q, poincareFixedPoint κ q]` for some `0 < q < δ_out`, `t ≥ 0`. -/
theorem exists_local_center_graph_zero {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) :
    ∃ (δ_in δ_out : ℝ) (g₀ : (Fin 2 → ℝ) → ℝ),
      0 < δ_in ∧
      δ_in ≤ δ_out ∧
      AnalyticOnNhd ℝ g₀ (Metric.ball 0 δ_out) ∧
      g₀ 0 = 0 ∧
      (∀ q : ℝ, 0 < q → q < δ_out → g₀ ![0, q] = poincareFixedPoint κ q) ∧
      (∀ u ∈ Metric.ball (0 : Fin 2 → ℝ) δ_in, ∀ t : ℝ, 0 ≤ t →
        ![(transformedSemiflow κ t ![u 0, u 1, g₀ u]) 0,
          (transformedSemiflow κ t ![u 0, u 1, g₀ u]) 1] ∈ Metric.ball (0 : Fin 2 → ℝ) δ_out ∧
        (transformedSemiflow κ t ![u 0, u 1, g₀ u]) 2 =
          g₀ ![(transformedSemiflow κ t ![u 0, u 1, g₀ u]) 0,
               (transformedSemiflow κ t ![u 0, u 1, g₀ u]) 1]) ∧
      (∀ u ∈ Metric.ball (0 : Fin 2 → ℝ) δ_in, u ≠ 0 →
        ∃ (q t : ℝ), 0 < q ∧ q < δ_out ∧ 0 ≤ t ∧
          ![u 0, u 1, g₀ u] = transformedSemiflow κ t ![0, q, poincareFixedPoint κ q]) := by
  have h1 := hκ 1; have h3 := hκ 3; have ha := hopfAlpha_pos hκ
  obtain ⟨r_w, r_q, morseQInv, hr_w, hr_q, hm_an, hm0, hm_spec, hm_inv_q⟩ :=
    exists_analyticOnNhd_morseQInv
  obtain ⟨δ₁, ε, h_pol, hδ₁, hε, hh_an, hh_zero, hh_per, hh_ode⟩ :=
    exists_polar_center_cylinder hκ hr_w hm_an hm0 hm_spec
  obtain ⟨δ₂, M, hδ₂, hδ₂_le, hM_nonneg, hcauchy, hsum_h⟩ :=
    exists_cauchy_bound_h_pol hδ₁ hε hh_an
  obtain ⟨c_ext, hc_ext_trig, hc_ext_eq⟩ :=
    isTrigPoly_taylor_h_pol hκ hr_w hδ₁ hε hm_an hm0 hm_spec hh_an hh_zero hh_per hh_ode
  have hc_ext_cauchy : ∀ n ≥ 1, ∀ θ : ℝ, |c_ext n θ| ≤ M / δ₂ ^ n := by
    intro n hn θ
    have h2pi := Real.two_pi_pos
    let m : ℤ := ⌊θ / (2 * Real.pi)⌋
    let r : ℝ := θ - 2 * Real.pi * (m : ℝ)
    have hr_icc : r ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      have hfl := Int.floor_le (θ / (2 * Real.pi))
      have hlt := Int.lt_floor_add_one (θ / (2 * Real.pi))
      refine ⟨?_, ?_⟩
      · dsimp [r, m]; linarith [(le_div_iff₀ h2pi).mp hfl]
      · dsimp [r, m]; have := (div_lt_iff₀ h2pi).mp hlt; linarith
    have hper : c_ext n θ = c_ext n r := by
      obtain ⟨a, b, heq⟩ := hc_ext_trig n hn
      rw [heq θ, heq r]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs
      · have harg : (k : ℝ) * θ = (k : ℝ) * r + (k * m : ℤ) * (2 * Real.pi) := by
          dsimp [r]; push_cast; ring
        rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      · rfl
    rw [hper, hc_ext_eq n hn r hr_icc]
    exact hcauchy n r hr_icc
  obtain ⟨r_G, G, hr_G, hG_an, hG_zero, hG_sum⟩ :=
    exists_analyticOnNhd_of_fourier_coeffs hδ₂ hM_nonneg hc_ext_trig hc_ext_cauchy
  let ψM : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun u ↦ ![Real.sqrt (κ 1) * u 0, Real.sqrt (2 * κ 3) * morseQ (u 1)]
  let g₀ : (Fin 2 → ℝ) → ℝ := fun u ↦ G (ψM u)
  let ρ_lim : ℝ := min (min δ₂ r_G) (Real.sqrt (2 * κ 3) * r_w)
  have hρ_lim : 0 < ρ_lim := by dsimp [ρ_lim]; positivity
  have hψM_an : AnalyticOnNhd ℝ ψM {u : Fin 2 → ℝ | u 1 ∈ Metric.ball 0 r_q} := by
    intro u hu
    have hp0 : AnalyticAt ℝ (fun v : Fin 2 → ℝ ↦ v 0) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).analyticAt u
    have hp1 : AnalyticAt ℝ (fun v : Fin 2 → ℝ ↦ v 1) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).analyticAt u
    obtain ⟨_, _, hpot, _⟩ := hm_inv_q (u 1) hu
    refine analyticAt_pi_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact analyticAt_const.mul hp0
    · exact analyticAt_const.mul
        (AnalyticAt.comp (g := morseQ) (analyticAt_morseQ_of_potFactor_pos hpot) hp1)
  have hψM_0 : ψM 0 = 0 := by ext i; fin_cases i <;> simp [ψM, morseQ_zero]
  have hψM_nhds : {u : Fin 2 → ℝ | u 1 ∈ Metric.ball 0 r_q ∧ ψM u ∈ Metric.ball 0 r_G} ∈
      𝓝 (0 : Fin 2 → ℝ) := by
    have h1_nhds : {u : Fin 2 → ℝ | u 1 ∈ Metric.ball 0 r_q} ∈ 𝓝 (0 : Fin 2 → ℝ) :=
      (continuous_apply 1).continuousAt.preimage_mem_nhds
        (by simpa using Metric.ball_mem_nhds (0 : ℝ) hr_q)
    have hcont : ContinuousAt ψM 0 :=
      (hψM_an 0 (Metric.mem_ball_self hr_q)).continuousAt
    have h2_nhds : {u : Fin 2 → ℝ | ψM u ∈ Metric.ball 0 r_G} ∈ 𝓝 (0 : Fin 2 → ℝ) :=
      hcont.preimage_mem_nhds (by simpa [hψM_0] using Metric.ball_mem_nhds (0 : Fin 2 → ℝ) hr_G)
    exact Filter.inter_mem h1_nhds h2_nhds
  obtain ⟨δ_safe, hδ_safe, hδ_safe_sub⟩ := Metric.mem_nhds_iff.mp hψM_nhds
  obtain ⟨L_safe, hL_safe, hsub_safe⟩ := exists_hamiltonianH_sublevel_subset_ball hκ hδ_safe
  let L₀ : ℝ := min L_safe ((1 / 4 : ℝ) * ρ_lim ^ 2)
  have hL₀ : 0 < L₀ := by dsimp [L₀]; positivity
  obtain ⟨δ_out, hδ_out, hδ_out_sub⟩ := Metric.mem_nhds_iff.mp
    (((continuous_hamiltonianH κ).continuousAt (x := (0 : Fin 2 → ℝ))).preimage_mem_nhds
      (show Iio L₀ ∈ 𝓝 (hamiltonianH κ 0) by rw [hamiltonianH_zero]; exact Iio_mem_nhds hL₀))
  have hδ_out_le_safe : δ_out ≤ δ_safe := by
    by_contra hgt; push Not at hgt
    have hmem : ![δ_safe, 0] ∈ Metric.ball (0 : Fin 2 → ℝ) δ_out := by
      rw [Metric.mem_ball, dist_zero_right, norm_cons_zero_eq hδ_safe]
      exact hgt
    have hball := hsub_safe _ (lt_of_lt_of_le (hδ_out_sub hmem) (min_le_left _ _))
    rw [Metric.mem_ball, dist_zero_right, norm_cons_zero_eq hδ_safe] at hball
    linarith
  obtain ⟨L_out, hL_out, hsub_out⟩ := exists_hamiltonianH_sublevel_subset_ball hκ hδ_out
  let L₁ : ℝ := min L₀ L_out
  have hL₁ : 0 < L₁ := by dsimp [L₁]; positivity
  obtain ⟨δ_in, hδ_in, hδ_in_sub⟩ := Metric.mem_nhds_iff.mp
    (((continuous_hamiltonianH κ).continuousAt (x := (0 : Fin 2 → ℝ))).preimage_mem_nhds
      (show Iio L₁ ∈ 𝓝 (hamiltonianH κ 0) by rw [hamiltonianH_zero]; exact Iio_mem_nhds hL₁))
  have hδ_in_le_out : δ_in ≤ δ_out := by
    by_contra hgt; push Not at hgt
    have hmem : ![δ_out, 0] ∈ Metric.ball (0 : Fin 2 → ℝ) δ_in := by
      rw [Metric.mem_ball, dist_zero_right, norm_cons_zero_eq hδ_out]
      exact hgt
    have hball := hsub_out _ (lt_of_lt_of_le (hδ_in_sub hmem) (min_le_right _ _))
    rw [Metric.mem_ball, dist_zero_right, norm_cons_zero_eq hδ_out] at hball
    linarith
  have hg₀_an : AnalyticOnNhd ℝ g₀ (Metric.ball 0 δ_out) := by
    intro u hu
    have hu_safe := hδ_safe_sub (Metric.ball_subset_ball hδ_out_le_safe hu)
    exact (hG_an (ψM u) hu_safe.2).comp (hψM_an u hu_safe.1)
  have hg₀_zero : g₀ 0 = 0 := by dsimp [g₀]; rw [hψM_0, hG_zero]
  have hg₀_polar : ∀ {ρ θ : ℝ}, |ρ| < ρ_lim → θ ∈ Icc (0 : ℝ) (2 * Real.pi) →
      g₀ ![polarP κ ρ θ, polarQ κ morseQInv ρ θ] = h_pol ρ θ := by
    intro ρ θ hρ hθ
    have hρ_δ₂ : |ρ| < δ₂ := lt_of_lt_of_le hρ ((min_le_left _ _).trans (min_le_left _ _))
    have hρ_rG : |ρ| < r_G := lt_of_lt_of_le hρ ((min_le_left _ _).trans (min_le_right _ _))
    have hρ_rw : |ρ| < Real.sqrt (2 * κ 3) * r_w := lt_of_lt_of_le hρ (min_le_right _ _)
    have hw_mem : (ρ * Real.sin θ) / Real.sqrt (2 * κ 3) ∈ Metric.ball 0 r_w := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.sqrt_pos.mpr (by positivity)), div_lt_iff₀ (by positivity)]
      calc |ρ * Real.sin θ| = |ρ| * |Real.sin θ| := abs_mul _ _
        _ ≤ |ρ| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
        _ = |ρ| := mul_one _
        _ < Real.sqrt (2 * κ 3) * r_w := hρ_rw
        _ = r_w * Real.sqrt (2 * κ 3) := mul_comm _ _
    obtain ⟨hm_inv, _, _⟩ := hm_spec _ hw_mem
    have hψ_eq : ψM ![polarP κ ρ θ, polarQ κ morseQInv ρ θ] =
        ![ρ * Real.cos θ, ρ * Real.sin θ] := by
      ext i; fin_cases i
      · dsimp [ψM]; rw [polarP_def]
        exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr h1).ne'
      · dsimp [ψM]; rw [polarQ_def, hm_inv]
        exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsum_θ : HasSum (fun k : ℕ ↦ c_ext (k + 1) θ * ρ ^ (k + 1)) (h_pol ρ θ) := by
      have h_all := hsum_h ρ (by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]) θ hθ
      have h_shift : HasSum (fun k : ℕ ↦ iteratedDeriv (k + 1) (fun r ↦ h_pol r θ) 0 /
            ((k + 1).factorial : ℝ) * ρ ^ (k + 1))
          (h_pol ρ θ - ∑ i ∈ Finset.range 1,
            iteratedDeriv i (fun r ↦ h_pol r θ) 0 / (i.factorial : ℝ) * ρ ^ i) :=
        (hasSum_nat_add_iff
          (f := fun n : ℕ ↦ iteratedDeriv n (fun r ↦ h_pol r θ) 0 / (n.factorial : ℝ) * ρ ^ n)
          1).mpr (by simpa only [sub_add_cancel] using h_all)
      have hc0_eq : iteratedDeriv 0 (fun r ↦ h_pol r θ) 0 / ((0 : ℕ).factorial : ℝ) = 0 := by
        simp [hh_zero θ ⟨hθ.1, by linarith [hθ.2]⟩]
      rw [Finset.sum_range_one, hc0_eq, zero_mul, sub_zero] at h_shift
      exact h_shift.congr_fun fun k ↦ by
        rw [hc_ext_eq (k + 1) (Nat.succ_pos k) θ hθ]
    dsimp [g₀]
    rw [hψ_eq]
    exact hG_sum hρ_rG hsum_θ
  obtain ⟨h_per, hh_shift, hh_ico, hh_per_deriv⟩ :=
    exists_periodic_polar_extension hε hh_per hh_ode
  let δ_ode : ℝ := min δ₁ (Real.sqrt (2 * κ 3) * r_w)
  -- Polar representation of any `u ∈ Metric.ball 0 δ_out` and global trajectory along `h_per`.
  have h_traj : ∀ u ∈ Metric.ball (0 : Fin 2 → ℝ) δ_out,
      ∃ (ρ θ₀ : ℝ) (θ_fn : ℝ → ℝ),
        0 ≤ ρ ∧ ρ < ρ_lim ∧ θ₀ ∈ Ico (0 : ℝ) (2 * Real.pi) ∧
        u = ![polarP κ ρ θ₀, polarQ κ morseQInv ρ θ₀] ∧
        g₀ u = h_per ρ θ₀ ∧
        θ_fn 0 = θ₀ ∧
        (∀ t : ℝ, HasDerivAt θ_fn (polarFreq κ (polarQ κ morseQInv ρ (θ_fn t))) t) ∧
        (∀ t : ℝ, (1 / 2 : ℝ) * Real.sqrt (2 * κ 1 * κ 3) ≤
          polarFreq κ (polarQ κ morseQInv ρ (θ_fn t))) ∧
        (∀ t : ℝ, 0 ≤ t →
          transformedSemiflow κ t ![u 0, u 1, g₀ u] =
            ![polarP κ ρ (θ_fn t), polarQ κ morseQInv ρ (θ_fn t), h_per ρ (θ_fn t)]) := by
    intro u hu
    have hu_H : hamiltonianH κ u < L₀ := hδ_out_sub hu
    have hu_safe := hδ_safe_sub (hsub_safe u (lt_of_lt_of_le hu_H (min_le_left _ _)))
    obtain ⟨hw_mem, hm_inv_u, hpot_u1, _⟩ := hm_inv_q (u 1) hu_safe.1
    let z : ℂ := ((Real.sqrt (κ 1) * u 0 : ℝ) : ℂ) +
      Complex.I * ((Real.sqrt (2 * κ 3) * morseQ (u 1) : ℝ) : ℂ)
    let ρ : ℝ := ‖z‖
    let θ₀ : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
    have hθ₀_mem : θ₀ ∈ Ico (0 : ℝ) (2 * Real.pi) := by
      dsimp [θ₀]; split_ifs with harg
      · exact ⟨harg, lt_of_le_of_lt (Complex.arg_le_pi z)
          (by linarith [Real.pi_pos])⟩
      · push Not at harg
        exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩
    have hcos_θ₀ : ρ * Real.cos θ₀ = Real.sqrt (κ 1) * u 0 := by
      have hre : ‖z‖ * Real.cos z.arg = z.re := Complex.norm_mul_cos_arg z
      have hz_re : z.re = Real.sqrt (κ 1) * u 0 := by simp [z]
      dsimp [ρ, θ₀]; split_ifs
      · exact hre.trans hz_re
      · rw [Real.cos_add_two_pi]; exact hre.trans hz_re
    have hsin_θ₀ : ρ * Real.sin θ₀ = Real.sqrt (2 * κ 3) * morseQ (u 1) := by
      have him : ‖z‖ * Real.sin z.arg = z.im := Complex.norm_mul_sin_arg z
      have hz_im : z.im = Real.sqrt (2 * κ 3) * morseQ (u 1) := by simp [z]
      dsimp [ρ, θ₀]; split_ifs
      · exact him.trans hz_im
      · rw [Real.sin_add_two_pi]; exact him.trans hz_im
    have hu_polar : u = ![polarP κ ρ θ₀, polarQ κ morseQInv ρ θ₀] := by
      ext i; fin_cases i
      · simp only [polarP_def, hcos_θ₀]
        exact (mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr h1).ne').symm
      · simp only [polarQ_def, hsin_θ₀]
        rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (by positivity)).ne', hm_inv_u]
        rfl
    have hρ_nonneg : 0 ≤ ρ := norm_nonneg z
    have hρ_lt : ρ < ρ_lim := by
      have hH_eq : (1 / 2 : ℝ) * ρ ^ 2 = hamiltonianH κ u := by
        have hρsq : ρ ^ 2 = Complex.normSq z := Complex.sq_norm z
        have hnsq : Complex.normSq z =
            (Real.sqrt (κ 1) * u 0) ^ 2 + (Real.sqrt (2 * κ 3) * morseQ (u 1)) ^ 2 := by
          simp [z, Complex.normSq_apply]; ring
        rw [hρsq, hnsq, hamiltonianH_def, potentialQ_eq_mul_morseQ_sq κ hpot_u1.le]
        rw [mul_pow, mul_pow, Real.sq_sqrt h1.le, Real.sq_sqrt (by positivity : 0 ≤ 2 * κ 3)]
        ring
      have hsq_lt : ρ ^ 2 < ρ_lim ^ 2 := by
        have : hamiltonianH κ u < (1 / 4 : ℝ) * ρ_lim ^ 2 :=
          lt_of_lt_of_le hu_H (min_le_right _ _)
        nlinarith [sq_nonneg ρ_lim]
      nlinarith
    have hg₀_eq : g₀ u = h_per ρ θ₀ := by
      rw [hu_polar, hg₀_polar (by rwa [abs_of_nonneg hρ_nonneg]) ⟨hθ₀_mem.1, hθ₀_mem.2.le⟩,
        hh_ico ρ θ₀ hθ₀_mem]
    let ω_rhs : ℝ → ℝ := fun θ ↦ polarFreq κ (polarQ κ morseQInv ρ θ)
    have hw_all : ∀ θ : ℝ, (ρ * Real.sin θ) / Real.sqrt (2 * κ 3) ∈ Metric.ball 0 r_w := by
      intro θ
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.sqrt_pos.mpr (by positivity)), div_lt_iff₀ (by positivity)]
      calc |ρ * Real.sin θ| = ρ * |Real.sin θ| := by rw [abs_mul, abs_of_nonneg hρ_nonneg]
        _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) hρ_nonneg
        _ = ρ := mul_one _
        _ < ρ_lim := hρ_lt
        _ ≤ Real.sqrt (2 * κ 3) * r_w := min_le_right _ _
        _ = r_w * Real.sqrt (2 * κ 3) := mul_comm _ _
    have hω_an : AnalyticOnNhd ℝ ω_rhs univ := by
      intro θ _
      have hsin : AnalyticAt ℝ (fun s : ℝ ↦ (ρ * Real.sin s) / Real.sqrt (2 * κ 3)) θ :=
        (analyticAt_const.mul Real.analyticAt_sin).mul analyticAt_const
      have hq_at : AnalyticAt ℝ (fun s : ℝ ↦ polarQ κ morseQInv ρ s) θ :=
        AnalyticAt.comp (g := morseQInv) (hm_an _ (hw_all θ)) hsin
      obtain ⟨_, hpot_pos, _⟩ := hm_spec _ (hw_all θ)
      have hdm : AnalyticAt ℝ (deriv morseQ) (polarQ κ morseQInv ρ θ) := by
        have hfun : deriv morseQ = fun q ↦ (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
            (fderiv ℝ morseQ q) := by ext q; rfl
        rw [hfun]
        exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).analyticAt _).comp
          (analyticAt_morseQ_of_potFactor_pos hpot_pos).fderiv
      exact analyticAt_const.mul (AnalyticAt.comp (g := deriv morseQ) hdm hq_at)
    have hω_cd : ContDiff ℝ 1 ω_rhs :=
      contDiff_iff_contDiffAt.mpr fun θ ↦ (hω_an θ (mem_univ θ)).contDiffAt.of_le le_top
    obtain ⟨θ_max, _, hθ_max_ge⟩ :=
      isCompact_Icc.exists_isMaxOn
        (⟨0, le_rfl, Real.two_pi_pos.le⟩ : (Icc (0 : ℝ) (2 * Real.pi)).Nonempty)
        (hω_an.continuousOn.mono (subset_univ _))
    let C_ω : ℝ := ω_rhs θ_max + 1
    have hC_ω : 0 < C_ω := by
      obtain ⟨_, _, hder_pos⟩ := hm_spec _ (hw_all θ_max)
      have hlo := polarFreq_pos hκ hder_pos
      have hbase : (0 : ℝ) < (1 / 2 : ℝ) * Real.sqrt (2 * κ 1 * κ 3) := by positivity
      dsimp [C_ω, ω_rhs] at *; rw [polarQ_def] at *; linarith
    have hω_cd1 : ContDiffOn ℝ 1 ω_rhs Set.univ := hω_cd.contDiffOn
    have hω_nonneg : ∀ θ : ℝ, 0 ≤ ω_rhs θ := by
      intro θ
      have h2pi := Real.two_pi_pos
      let k : ℤ := ⌊θ / (2 * Real.pi)⌋
      let r : ℝ := θ - 2 * Real.pi * (k : ℝ)
      have hr_icc : r ∈ Icc (0 : ℝ) (2 * Real.pi) := by
        have hfl := Int.floor_le (θ / (2 * Real.pi))
        have hlt := Int.lt_floor_add_one (θ / (2 * Real.pi))
        refine ⟨?_, ?_⟩
        · dsimp [r, k]; linarith [(le_div_iff₀ h2pi).mp hfl]
        · dsimp [r, k]; have := (div_lt_iff₀ h2pi).mp hlt; linarith
      have hω_per : ω_rhs θ = ω_rhs r := by
        dsimp [ω_rhs]; rw [polarFreq_def, polarFreq_def, polarQ_def, polarQ_def]
        have hs : Real.sin θ = Real.sin r := by
          have : θ = r + (k : ℤ) * (2 * Real.pi) := by dsimp [r]; ring
          rw [this, Real.sin_add_int_mul_two_pi]
        rw [hs]
      obtain ⟨_, _, hder_pos⟩ := hm_spec _ (hw_all r)
      have hlo := polarFreq_pos hκ hder_pos
      have hbase : (0 : ℝ) < (1 / 2 : ℝ) * Real.sqrt (2 * κ 1 * κ 3) := by positivity
      rw [hω_per]; dsimp [ω_rhs] at *; rw [polarQ_def] at *; linarith
    have hω_le : ∀ θ : ℝ, ω_rhs θ ≤ C_ω := by
      intro θ
      have h2pi := Real.two_pi_pos
      let k : ℤ := ⌊θ / (2 * Real.pi)⌋
      let r : ℝ := θ - 2 * Real.pi * (k : ℝ)
      have hr_icc : r ∈ Icc (0 : ℝ) (2 * Real.pi) := by
        have hfl := Int.floor_le (θ / (2 * Real.pi))
        have hlt := Int.lt_floor_add_one (θ / (2 * Real.pi))
        refine ⟨?_, ?_⟩
        · dsimp [r, k]; linarith [(le_div_iff₀ h2pi).mp hfl]
        · dsimp [r, k]; have := (div_lt_iff₀ h2pi).mp hlt; linarith
      have hω_per : ω_rhs θ = ω_rhs r := by
        dsimp [ω_rhs]; rw [polarFreq_def, polarFreq_def, polarQ_def, polarQ_def]
        have hs : Real.sin θ = Real.sin r := by
          have : θ = r + (k : ℤ) * (2 * Real.pi) := by dsimp [r]; ring
          rw [this, Real.sin_add_int_mul_two_pi]
        rw [hs]
      rw [hω_per]; have hle := hθ_max_ge hr_icc; dsimp [C_ω] at *; linarith
    have hω_abs : ∀ x : ℝ, |ω_rhs x| ≤ C_ω :=
      fun x ↦ abs_le.mpr ⟨(neg_nonpos.mpr hC_ω.le).trans (hω_nonneg x), hω_le x⟩
    obtain ⟨θ_p, hθp0, hθp⟩ := exists_global_ode_of_bounded hω_cd1 hC_ω hω_abs θ₀
    obtain ⟨θ_m, hθm0, hθm⟩ := exists_global_ode_of_bounded hω_cd1.neg hC_ω
      (fun x ↦ by rw [abs_neg]; exact hω_abs x) θ₀
    let θ_fn : ℝ → ℝ := fun t ↦ if 0 ≤ t then θ_p t else θ_m (-t)
    have hθ0 : θ_fn 0 = θ₀ := by simp [θ_fn, hθp0]
    have hθ_ode : ∀ t : ℝ, HasDerivAt θ_fn (ω_rhs (θ_fn t)) t := by
      intro t
      rcases lt_trichotomy t 0 with hneg | rfl | hpos
      · have hcomp : HasDerivAt (fun s ↦ θ_m (-s)) (ω_rhs (θ_m (-t))) t := by
          simpa [Function.comp_def] using
            (hθm (-t) (neg_nonneg.mpr hneg.le)).scomp t (hasDerivAt_neg t)
        simpa [θ_fn, not_le_of_gt hneg] using hcomp.congr_of_eventuallyEq
          (Filter.mem_of_superset (Iio_mem_nhds hneg) fun s hs ↦ by
            dsimp only [θ_fn]; simp [not_le_of_gt hs])
      · have hright : HasDerivWithinAt θ_fn (ω_rhs θ₀) (Ici 0) 0 := by
          have h0 := (hθp 0 le_rfl).hasDerivWithinAt (s := Ici 0)
          rw [hθp0] at h0
          exact h0.congr (fun s hs ↦ by dsimp only [θ_fn]; simp [show 0 ≤ s from hs])
            (by simp [θ_fn, hθp0])
        have hleft : HasDerivWithinAt θ_fn (ω_rhs θ₀) (Iic 0) 0 := by
          have h0 : HasDerivAt (fun s ↦ θ_m (-s)) (ω_rhs θ₀) 0 := by
            have hd := hθm 0 le_rfl; rw [hθm0] at hd
            have hd' : HasDerivAt θ_m (-ω_rhs θ₀) (-(0 : ℝ)) := by simpa using hd
            simpa [Function.comp_def] using hd'.scomp 0 (hasDerivAt_neg (0 : ℝ))
          refine h0.hasDerivWithinAt.congr (fun s (hs : s ≤ 0) ↦ ?_) (by simp [θ_fn, hθp0, hθm0])
          rcases eq_or_lt_of_le hs with rfl | hlt
          · simp [θ_fn, hθp0, hθm0]
          · dsimp only [θ_fn]; simp [not_le_of_gt hlt]
        have hunion := hleft.union hright
        rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
        simpa [θ_fn, hθp0] using hunion
      · simpa [θ_fn, hpos.le] using (hθp t hpos.le).congr_of_eventuallyEq
          (Filter.mem_of_superset (Ioi_mem_nhds hpos) fun s hs ↦ by dsimp only [θ_fn]; simp [hs.le])
    have hρ_ode : |ρ| < δ_ode := by
      rw [abs_of_nonneg hρ_nonneg]
      exact lt_of_lt_of_le hρ_lt
        (min_le_min (min_le_left _ _ |>.trans hδ₂_le) le_rfl)
    have hρ_rw : |ρ| < Real.sqrt (2 * κ 3) * r_w := by
      rw [abs_of_nonneg hρ_nonneg]
      exact lt_of_lt_of_le hρ_lt (min_le_right _ _)
    refine ⟨ρ, θ₀, θ_fn, hρ_nonneg, hρ_lt, hθ₀_mem, hu_polar, hg₀_eq, hθ0, hθ_ode, ?_, ?_⟩
    · intro t
      obtain ⟨_, _, hder_pos⟩ := hm_spec _ (hw_all (θ_fn t))
      rw [polarQ_def]
      exact (polarFreq_pos hκ hder_pos).le
    · intro t ht
      let γ : ℝ → Fin 3 → ℝ :=
        fun s ↦ ![polarP κ ρ (θ_fn s), polarQ κ morseQInv ρ (θ_fn s), h_per ρ (θ_fn s)]
      have hγ0 : γ 0 = ![u 0, u 1, g₀ u] := by
        dsimp [γ]; rw [hθ0, hg₀_eq, hu_polar]; rfl
      have hγ_ode : ∀ s : ℝ, HasDerivAt γ (transformedField κ (γ s)) s := fun s ↦
        hasDerivAt_polarCurve_transformedField hκ hm_an hm_spec hρ_rw
          (hh_per_deriv hρ_ode (θ_fn s)) (hθ_ode s)
      exact (eqOn_Ici_transformedSemiflow hκ hγ0
        (fun s _ ↦ (hγ_ode s).hasDerivWithinAt) ht).symm
  have hcos_sin_int : ∀ a b : ℝ, Real.cos a = Real.cos b → Real.sin a = Real.sin b →
      ∃ m : ℤ, a = b + (m : ℝ) * (2 * Real.pi) := by
    intro a b hc hs
    have h0 : Real.cos (a - b) = 1 ∧ Real.sin (a - b) = 0 := by
      rw [Real.cos_sub, Real.sin_sub, hc, hs]
      exact ⟨by simpa [sq] using Real.cos_sq_add_sin_sq b, by ring⟩
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (by
      rw [Complex.exp_mul_I (↑(a - b)), ← Complex.ofReal_cos, ← Complex.ofReal_sin, h0.1, h0.2]
      simp)
    have hre := congrArg Complex.re (congrArg (fun z : ℂ ↦ z / Complex.I) hm)
    simp only [mul_div_cancel_right₀ _ Complex.I_ne_zero] at hre
    have hre' : a - b = (m : ℝ) * (2 * Real.pi) := by simpa using hre
    exact ⟨m, by linarith⟩
  refine ⟨δ_in, δ_out, g₀, hδ_in, hδ_in_le_out, hg₀_an, hg₀_zero, ?_, ?_, ?_⟩
  · -- Agreement with `poincareFixedPoint κ q` on `{![0, q] | 0 < q < δ_out}`
    intro q hq0 hqδ
    have hu_mem : (![0, q] : Fin 2 → ℝ) ∈ Metric.ball 0 δ_out := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ_out]
      intro i; fin_cases i
      · simpa using hδ_out
      · simpa [abs_of_pos hq0] using hqδ
    obtain ⟨ρ, θ₀, θ_fn, hρ_nonneg, hρ_lt, _, hu_polar, hg₀_eq, _, _, _, hflow⟩ :=
      h_traj ![0, q] hu_mem
    have hτ : 0 < planarPeriod κ q := planarPeriod_pos hκ hq0
    have hproj_per : ![(transformedSemiflow κ (planarPeriod κ q) ![0, q, g₀ ![0, q]]) 0,
        (transformedSemiflow κ (planarPeriod κ q) ![0, q, g₀ ![0, q]]) 1] = ![0, q] := by
      rw [transformedSemiflow_proj_planarFlow hκ hτ.le ![0, q, g₀ ![0, q]]]
      exact planarFlow_planarPeriod hκ hq0
    have hvec3 : (![![0, q] 0, ![0, q] 1, g₀ ![0, q]] : Fin 3 → ℝ) = ![0, q, g₀ ![0, q]] := rfl
    have hflow_τ := hflow (planarPeriod κ q) hτ.le
    rw [hvec3] at hflow_τ
    rw [hflow_τ] at hproj_per
    have hp_τ : polarP κ ρ (θ_fn (planarPeriod κ q)) = 0 := congrFun hproj_per 0
    have hq_τ : polarQ κ morseQInv ρ (θ_fn (planarPeriod κ q)) = q := congrFun hproj_per 1
    have hρ_pos : 0 < ρ := by
      rcases eq_or_lt_of_le hρ_nonneg with rfl | hp
      · have hq0' : q = 0 := by
          have := congrFun hu_polar 1
          rw [polarQ_def, zero_mul, zero_div, hm0] at this
          exact this
        linarith
      · exact hp
    have hcos_eq : Real.cos (θ_fn (planarPeriod κ q)) = Real.cos θ₀ := by
      have hp0 : polarP κ ρ θ₀ = 0 := (congrFun hu_polar 0).symm
      rw [polarP_def] at hp_τ hp0
      have hsq : Real.sqrt (κ 1) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
      have h1' : ρ * Real.cos (θ_fn (planarPeriod κ q)) = 0 :=
        (div_eq_zero_iff.mp hp_τ).resolve_right hsq
      have h2' : ρ * Real.cos θ₀ = 0 := (div_eq_zero_iff.mp hp0).resolve_right hsq
      rw [(mul_eq_zero.mp h1').resolve_left hρ_pos.ne',
        (mul_eq_zero.mp h2').resolve_left hρ_pos.ne']
    have hsin_eq : Real.sin (θ_fn (planarPeriod κ q)) = Real.sin θ₀ := by
      have hq0' : polarQ κ morseQInv ρ θ₀ = q := (congrFun hu_polar 1).symm
      have hw_eq : (ρ * Real.sin (θ_fn (planarPeriod κ q))) / Real.sqrt (2 * κ 3) =
          (ρ * Real.sin θ₀) / Real.sqrt (2 * κ 3) := by
        have h1' := congrArg morseQ hq_τ
        have h2' := congrArg morseQ hq0'
        have hw1 : (ρ * Real.sin (θ_fn (planarPeriod κ q))) / Real.sqrt (2 * κ 3) ∈
            Metric.ball 0 r_w := by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div,
            abs_of_pos (Real.sqrt_pos.mpr (by positivity)), div_lt_iff₀ (by positivity)]
          calc |ρ * Real.sin _| = ρ * |Real.sin _| := by rw [abs_mul, abs_of_nonneg hρ_nonneg]
            _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hρ_nonneg
            _ = ρ := mul_one _
            _ < ρ_lim := hρ_lt
            _ ≤ Real.sqrt (2 * κ 3) * r_w := min_le_right _ _
            _ = r_w * Real.sqrt (2 * κ 3) := mul_comm _ _
        have hw2 : (ρ * Real.sin θ₀) / Real.sqrt (2 * κ 3) ∈ Metric.ball 0 r_w := by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div,
            abs_of_pos (Real.sqrt_pos.mpr (by positivity)), div_lt_iff₀ (by positivity)]
          calc |ρ * Real.sin _| = ρ * |Real.sin _| := by rw [abs_mul, abs_of_nonneg hρ_nonneg]
            _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hρ_nonneg
            _ = ρ := mul_one _
            _ < ρ_lim := hρ_lt
            _ ≤ Real.sqrt (2 * κ 3) * r_w := min_le_right _ _
            _ = r_w * Real.sqrt (2 * κ 3) := mul_comm _ _
        rw [polarQ_def] at h1' h2'
        rw [(hm_spec _ hw1).1] at h1'
        rw [(hm_spec _ hw2).1] at h2'
        exact h1'.trans h2'.symm
      have hsq : Real.sqrt (2 * κ 3) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hmul : ρ * Real.sin (θ_fn (planarPeriod κ q)) = ρ * Real.sin θ₀ :=
        (div_left_inj₀ hsq).mp hw_eq
      exact mul_left_cancel₀ hρ_pos.ne' hmul
    obtain ⟨m, hm⟩ := hcos_sin_int _ _ hcos_eq hsin_eq
    have hper_eq : h_per ρ (θ_fn (planarPeriod κ q)) = h_per ρ θ₀ := by
      rw [hm, add_comm, mul_comm (m : ℝ) (2 * Real.pi), add_comm _ θ₀]
      exact hh_shift ρ θ₀ m
    have hret : poincareReturn κ q (g₀ ![0, q]) = g₀ ![0, q] := by
      rw [poincareReturn_def]
      rw [show (transformedSemiflow κ (planarPeriod κ q) ![0, q, g₀ ![0, q]]) 2 =
          h_per ρ (θ_fn (planarPeriod κ q)) from by rw [hflow_τ]; rfl]
      rw [hper_eq, ← hg₀_eq]
    exact eq_poincareFixedPoint_of_poincareReturn_eq hκ hq0 hret
  · -- Forward invariance from `Metric.ball 0 δ_in` into `Metric.ball 0 δ_out`
    intro u hu t ht
    obtain ⟨ρ, θ₀, θ_fn, hρ_nonneg, hρ_lt, _, hu_p, _, _, _, _, hflow⟩ :=
      h_traj u (Metric.ball_subset_ball hδ_in_le_out hu)
    rw [hflow t ht]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    have hρ_rw : |ρ| < Real.sqrt (2 * κ 3) * r_w := by
      rw [abs_of_nonneg hρ_nonneg]; exact lt_of_lt_of_le hρ_lt (min_le_right _ _)
    have hH_t : hamiltonianH κ ![polarP κ ρ (θ_fn t), polarQ κ morseQInv ρ (θ_fn t)] < L_out := by
      rw [hamiltonianH_polar hκ hm_spec hρ_rw]
      have hH_u : hamiltonianH κ u < L_out :=
        lt_of_lt_of_le (hδ_in_sub hu) (min_le_right _ _)
      have hu_eq : hamiltonianH κ u = (1 / 2 : ℝ) * ρ ^ 2 := by
        rw [hu_p]; exact hamiltonianH_polar hκ hm_spec hρ_rw
      linarith
    have hv_mem : ![polarP κ ρ (θ_fn t), polarQ κ morseQInv ρ (θ_fn t)] ∈
        Metric.ball (0 : Fin 2 → ℝ) δ_out := hsub_out _ hH_t
    refine ⟨hv_mem, ?_⟩
    have h2pi := Real.two_pi_pos
    let m : ℤ := ⌊θ_fn t / (2 * Real.pi)⌋
    let r : ℝ := θ_fn t - 2 * Real.pi * (m : ℝ)
    have hr_icc : r ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      have hfl := Int.floor_le (θ_fn t / (2 * Real.pi))
      have hlt := Int.lt_floor_add_one (θ_fn t / (2 * Real.pi))
      refine ⟨?_, ?_⟩
      · dsimp [r, m]; linarith [(le_div_iff₀ h2pi).mp hfl]
      · dsimp [r, m]; have := (div_lt_iff₀ h2pi).mp hlt; linarith
    have hpolar_shift : ![polarP κ ρ (θ_fn t), polarQ κ morseQInv ρ (θ_fn t)] =
        ![polarP κ ρ r, polarQ κ morseQInv ρ r] := by
      have hth : θ_fn t = r + (m : ℤ) * (2 * Real.pi) := by dsimp [r]; ring
      ext i; fin_cases i
      · simp only [polarP_def, hth, Real.cos_add_int_mul_two_pi]; rfl
      · simp only [polarQ_def, hth, Real.sin_add_int_mul_two_pi]; rfl
    have hh_r : h_per ρ (θ_fn t) = h_pol ρ r := by
      have hth : θ_fn t = r + 2 * Real.pi * (m : ℝ) := by dsimp [r]; ring
      rw [hth, hh_shift]
      rcases eq_or_lt_of_le hr_icc.2 with hr_eq | hlt
      · have h0 := hh_shift ρ 0 1; simp only [zero_add, Int.cast_one, mul_one] at h0
        rw [hr_eq, h0, hh_ico ρ 0 ⟨le_rfl, h2pi⟩, hh_per ρ
          (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hρ_nonneg]
              exact lt_of_lt_of_le hρ_lt
                ((min_le_left _ _).trans ((min_le_left _ _).trans hδ₂_le)))]
      · exact hh_ico ρ r ⟨hr_icc.1, hlt⟩
    rw [hpolar_shift, hh_r,
      hg₀_polar (by rwa [abs_of_nonneg hρ_nonneg]) hr_icc]
  · -- Backward orbit from the positive `q`-axis for nonzero `u ∈ Metric.ball 0 δ_in`
    intro u hu hu_ne
    obtain ⟨ρ, θ₀, θ_fn, hρ_nonneg, hρ_lt, _, hu_polar, hg₀_eq, hθ0, hθ_ode, hω_lo, _⟩ :=
      h_traj u (Metric.ball_subset_ball hδ_in_le_out hu)
    have hρ_pos : 0 < ρ := by
      rcases eq_or_lt_of_le hρ_nonneg with rfl | hp
      · exfalso; apply hu_ne
        rw [hu_polar]; ext i; fin_cases i
        · rw [polarP_def, zero_mul, zero_div]; rfl
        · rw [polarQ_def, zero_mul, zero_div, hm0]; rfl
      · exact hp
    have h2pi := Real.two_pi_pos
    let m : ℤ := ⌊(θ₀ - Real.pi / 2) / (2 * Real.pi)⌋
    let θ_target : ℝ := Real.pi / 2 + 2 * Real.pi * (m : ℝ)
    have hθ_target_le : θ_target ≤ θ₀ := by
      have hfl := (le_div_iff₀ h2pi).mp (Int.floor_le ((θ₀ - Real.pi / 2) / (2 * Real.pi)))
      dsimp [θ_target, m]; linarith
    let c_lo : ℝ := (1 / 2 : ℝ) * Real.sqrt (2 * κ 1 * κ 3)
    have hc_lo : 0 < c_lo := by dsimp [c_lo]; positivity
    let t_neg : ℝ := (θ_target - θ₀) / c_lo
    have ht_neg_le : t_neg ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc_lo.le
    have hθ_t_neg_le : θ_fn t_neg ≤ θ_target := by
      rcases eq_or_lt_of_le ht_neg_le with h0 | hlt
      · rw [h0, hθ0]; dsimp [t_neg] at h0
        have : θ_target - θ₀ = 0 := (div_eq_zero_iff.mp h0).resolve_right hc_lo.ne'
        linarith
      · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope θ_fn
          (fun s ↦ polarFreq κ (polarQ κ morseQInv ρ (θ_fn s))) hlt
          (fun s _ ↦ (hθ_ode s).continuousAt.continuousWithinAt)
          (fun s _ ↦ hθ_ode s)
        have hslope : c_lo ≤ (θ_fn 0 - θ_fn t_neg) / (0 - t_neg) := hξ ▸ hω_lo ξ
        have hpos_den : 0 < 0 - t_neg := by linarith
        have hmul := (le_div_iff₀ hpos_den).mp hslope
        have hprod : c_lo * (0 - t_neg) = θ₀ - θ_target := by
          dsimp [t_neg]; field_simp [hc_lo.ne']; ring
        rw [hθ0, hprod] at hmul; linarith
    have hivt : θ_target ∈ Icc (θ_fn t_neg) (θ_fn 0) :=
      ⟨hθ_t_neg_le, by rw [hθ0]; exact hθ_target_le⟩
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc ht_neg_le
      (fun s _ ↦ (hθ_ode s).continuousAt.continuousWithinAt) hivt
    let w_q : ℝ := ρ / Real.sqrt (2 * κ 3)
    let q : ℝ := morseQInv w_q
    have hw_q_pos : 0 < w_q := div_pos hρ_pos (Real.sqrt_pos.mpr (by positivity))
    have hw_q_ball : w_q ∈ Metric.ball 0 r_w := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hw_q_pos,
        div_lt_iff₀ (by positivity)]
      calc ρ < ρ_lim := hρ_lt
        _ ≤ Real.sqrt (2 * κ 3) * r_w := min_le_right _ _
        _ = r_w * Real.sqrt (2 * κ 3) := mul_comm _ _
    have hq_pos : 0 < q := by
      have hm_mono : StrictMonoOn morseQInv (Metric.ball 0 r_w) := by
        refine strictMonoOn_of_deriv_pos (convex_ball 0 r_w)
          (hm_an.continuousOn) fun w hw ↦ ?_
        rw [Metric.isOpen_ball.interior_eq] at hw
        have hmem_nhds : Metric.ball (0 : ℝ) r_w ∈ 𝓝 w := Metric.isOpen_ball.mem_nhds hw
        have hcomp_deriv : HasDerivAt (fun s ↦ morseQ (morseQInv s))
            (deriv morseQ (morseQInv w) * deriv morseQInv w) w := by
          obtain ⟨_, hpot, _⟩ := hm_spec w hw
          exact HasDerivAt.comp w
            (analyticAt_morseQ_of_potFactor_pos hpot).differentiableAt.hasDerivAt
            (hm_an w hw).differentiableAt.hasDerivAt
        have hid_deriv : HasDerivAt (fun s ↦ morseQ (morseQInv s)) 1 w :=
          (hasDerivAt_id w).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem hmem_nhds fun s hs ↦ (hm_spec s hs).1)
        have hprod1 : deriv morseQ (morseQInv w) * deriv morseQInv w = 1 :=
          hcomp_deriv.unique hid_deriv
        obtain ⟨_, _, hdm_pos⟩ := hm_spec w hw
        nlinarith
      rw [← hm0]
      exact hm_mono (Metric.mem_ball_self hr_w) hw_q_ball hw_q_pos
    have hp_t₀ : polarP κ ρ (θ_fn t₀) = 0 := by
      rw [polarP_def]
      have hcos : Real.cos (θ_fn t₀) = 0 := by
        rw [ht₀_eq]; dsimp [θ_target]
        have : Real.pi / 2 + 2 * Real.pi * (m : ℝ) =
            Real.pi / 2 + (m : ℤ) * (2 * Real.pi) := by ring
        rw [this, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two]
      rw [hcos, mul_zero, zero_div]
    have hq_t₀ : polarQ κ morseQInv ρ (θ_fn t₀) = q := by
      rw [polarQ_def]; dsimp [q, w_q]
      have hsin : Real.sin (θ_fn t₀) = 1 := by
        rw [ht₀_eq]; dsimp [θ_target]
        have : Real.pi / 2 + 2 * Real.pi * (m : ℝ) =
            Real.pi / 2 + (m : ℤ) * (2 * Real.pi) := by ring
        rw [this, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
      rw [hsin, mul_one]
    have hρ_rw : |ρ| < Real.sqrt (2 * κ 3) * r_w := by
      rw [abs_of_nonneg hρ_nonneg]; exact lt_of_lt_of_le hρ_lt (min_le_right _ _)
    have hq_lt_out : q < δ_out := by
      have hH_t₀ : hamiltonianH κ ![0, q] < L_out := by
        have hvec : (![0, q] : Fin 2 → ℝ) =
            ![polarP κ ρ (θ_fn t₀), polarQ κ morseQInv ρ (θ_fn t₀)] := by
          ext i; fin_cases i <;> simp [hp_t₀, hq_t₀]
        rw [hvec, hamiltonianH_polar hκ hm_spec hρ_rw, ← hamiltonianH_polar hκ hm_spec hρ_rw,
          ← hu_polar]
        exact lt_of_lt_of_le (hδ_in_sub hu) (min_le_right _ _)
      have hball := hsub_out _ hH_t₀
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ_out] at hball
      simpa [abs_of_pos hq_pos] using hball 1
    have hper_t₀ : h_per ρ (θ_fn t₀) = poincareFixedPoint κ q := by
      let k : ℤ := ⌊θ_fn t₀ / (2 * Real.pi)⌋
      let r : ℝ := θ_fn t₀ - 2 * Real.pi * (k : ℝ)
      have hr_icc : r ∈ Icc (0 : ℝ) (2 * Real.pi) := by
        have hfl := Int.floor_le (θ_fn t₀ / (2 * Real.pi))
        have hlt := Int.lt_floor_add_one (θ_fn t₀ / (2 * Real.pi))
        refine ⟨?_, ?_⟩
        · dsimp [r, k]; linarith [(le_div_iff₀ h2pi).mp hfl]
        · dsimp [r, k]; have := (div_lt_iff₀ h2pi).mp hlt; linarith
      have hpolar_r : ![polarP κ ρ r, polarQ κ morseQInv ρ r] = ![0, q] := by
        have hth : θ_fn t₀ = r + (k : ℤ) * (2 * Real.pi) := by dsimp [r]; ring
        have hp_r : polarP κ ρ r = 0 := by
          rw [← hp_t₀, polarP_def, polarP_def, hth, Real.cos_add_int_mul_two_pi]
        have hq_r : polarQ κ morseQInv ρ r = q := by
          rw [← hq_t₀, polarQ_def, polarQ_def, hth, Real.sin_add_int_mul_two_pi]
        ext i; fin_cases i <;> simp [hp_r, hq_r]
      have hh_r : h_per ρ (θ_fn t₀) = h_pol ρ r := by
        have hth : θ_fn t₀ = r + 2 * Real.pi * (k : ℝ) := by dsimp [r]; ring
        rw [hth, hh_shift]
        rcases eq_or_lt_of_le hr_icc.2 with hr_eq | hlt
        · have h0 := hh_shift ρ 0 1; simp only [zero_add, Int.cast_one, mul_one] at h0
          rw [hr_eq, h0, hh_ico ρ 0 ⟨le_rfl, h2pi⟩, hh_per ρ
            (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hρ_nonneg]
                exact lt_of_lt_of_le hρ_lt
                  ((min_le_left _ _).trans ((min_le_left _ _).trans hδ₂_le)))]
        · exact hh_ico ρ r ⟨hr_icc.1, hlt⟩
      rw [hh_r, ← hg₀_polar (by rwa [abs_of_nonneg hρ_nonneg]) hr_icc, hpolar_r]
      have hu_mem : (![0, q] : Fin 2 → ℝ) ∈ Metric.ball 0 δ_out := by
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ_out]
        intro i; fin_cases i
        · simpa using hδ_out
        · simpa [abs_of_pos hq_pos] using hq_lt_out
      obtain ⟨ρ', θ₀', θ_fn', hρ'_nn, hρ'_lt, _, hu'_p, hg₀'_eq, _, _, _, hflow'⟩ :=
        h_traj ![0, q] hu_mem
      have hτ : 0 < planarPeriod κ q := planarPeriod_pos hκ hq_pos
      have hproj_per : ![(transformedSemiflow κ (planarPeriod κ q) ![0, q, g₀ ![0, q]]) 0,
          (transformedSemiflow κ (planarPeriod κ q) ![0, q, g₀ ![0, q]]) 1] = ![0, q] := by
        rw [transformedSemiflow_proj_planarFlow hκ hτ.le ![0, q, g₀ ![0, q]]]
        exact planarFlow_planarPeriod hκ hq_pos
      have hvec3 : (![![0, q] 0, ![0, q] 1, g₀ ![0, q]] : Fin 3 → ℝ) = ![0, q, g₀ ![0, q]] := rfl
      have hflow_τ := hflow' (planarPeriod κ q) hτ.le
      rw [hvec3] at hflow_τ
      rw [hflow_τ] at hproj_per
      have hp_τ : polarP κ ρ' (θ_fn' (planarPeriod κ q)) = 0 := congrFun hproj_per 0
      have hq_τ : polarQ κ morseQInv ρ' (θ_fn' (planarPeriod κ q)) = q := congrFun hproj_per 1
      have hρ'_pos : 0 < ρ' := by
        rcases eq_or_lt_of_le hρ'_nn with rfl | hp
        · have hq0' : q = 0 := by
            have := congrFun hu'_p 1
            rw [polarQ_def, zero_mul, zero_div, hm0] at this
            exact this
          linarith
        · exact hp
      have hcos_eq : Real.cos (θ_fn' (planarPeriod κ q)) = Real.cos θ₀' := by
        have hp0 : polarP κ ρ' θ₀' = 0 := (congrFun hu'_p 0).symm
        rw [polarP_def] at hp_τ hp0
        have hsq : Real.sqrt (κ 1) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
        have h1' : ρ' * Real.cos (θ_fn' (planarPeriod κ q)) = 0 :=
          (div_eq_zero_iff.mp hp_τ).resolve_right hsq
        have h2' : ρ' * Real.cos θ₀' = 0 := (div_eq_zero_iff.mp hp0).resolve_right hsq
        rw [(mul_eq_zero.mp h1').resolve_left hρ'_pos.ne',
          (mul_eq_zero.mp h2').resolve_left hρ'_pos.ne']
      have hsin_eq : Real.sin (θ_fn' (planarPeriod κ q)) = Real.sin θ₀' := by
        have hq0' : polarQ κ morseQInv ρ' θ₀' = q := (congrFun hu'_p 1).symm
        have hw_eq : (ρ' * Real.sin (θ_fn' (planarPeriod κ q))) / Real.sqrt (2 * κ 3) =
            (ρ' * Real.sin θ₀') / Real.sqrt (2 * κ 3) := by
          have h1' := congrArg morseQ hq_τ
          have h2' := congrArg morseQ hq0'
          have hw1 : (ρ' * Real.sin (θ_fn' (planarPeriod κ q))) / Real.sqrt (2 * κ 3) ∈
              Metric.ball 0 r_w := by
            rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div,
              abs_of_pos (Real.sqrt_pos.mpr (by positivity)), div_lt_iff₀ (by positivity)]
            calc |ρ' * Real.sin _| = ρ' * |Real.sin _| := by rw [abs_mul, abs_of_nonneg hρ'_nn]
              _ ≤ ρ' * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hρ'_nn
              _ = ρ' := mul_one _
              _ < ρ_lim := hρ'_lt
              _ ≤ Real.sqrt (2 * κ 3) * r_w := min_le_right _ _
              _ = r_w * Real.sqrt (2 * κ 3) := mul_comm _ _
          have hw2 : (ρ' * Real.sin θ₀') / Real.sqrt (2 * κ 3) ∈ Metric.ball 0 r_w := by
            rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div,
              abs_of_pos (Real.sqrt_pos.mpr (by positivity)), div_lt_iff₀ (by positivity)]
            calc |ρ' * Real.sin _| = ρ' * |Real.sin _| := by rw [abs_mul, abs_of_nonneg hρ'_nn]
              _ ≤ ρ' * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hρ'_nn
              _ = ρ' := mul_one _
              _ < ρ_lim := hρ'_lt
              _ ≤ Real.sqrt (2 * κ 3) * r_w := min_le_right _ _
              _ = r_w * Real.sqrt (2 * κ 3) := mul_comm _ _
          rw [polarQ_def] at h1' h2'
          rw [(hm_spec _ hw1).1] at h1'
          rw [(hm_spec _ hw2).1] at h2'
          exact h1'.trans h2'.symm
        have hsq : Real.sqrt (2 * κ 3) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hmul : ρ' * Real.sin (θ_fn' (planarPeriod κ q)) = ρ' * Real.sin θ₀' :=
          (div_left_inj₀ hsq).mp hw_eq
        exact mul_left_cancel₀ hρ'_pos.ne' hmul
      obtain ⟨m', hm'⟩ := hcos_sin_int _ _ hcos_eq hsin_eq
      have hper_eq' : h_per ρ' (θ_fn' (planarPeriod κ q)) = h_per ρ' θ₀' := by
        rw [hm', add_comm, mul_comm (m' : ℝ) (2 * Real.pi), add_comm _ θ₀']
        exact hh_shift ρ' θ₀' m'
      have hret : poincareReturn κ q (g₀ ![0, q]) = g₀ ![0, q] := by
        rw [poincareReturn_def]
        rw [show (transformedSemiflow κ (planarPeriod κ q) ![0, q, g₀ ![0, q]]) 2 =
            h_per ρ' (θ_fn' (planarPeriod κ q)) from by rw [hflow_τ]; rfl]
        rw [hper_eq', ← hg₀'_eq]
      exact eq_poincareFixedPoint_of_poincareReturn_eq hκ hq_pos hret
    refine ⟨q, -t₀, hq_pos, hq_lt_out, by linarith [ht₀_mem.2], ?_⟩
    have hρ_ode : |ρ| < δ_ode := by
      rw [abs_of_nonneg hρ_nonneg]
      exact lt_of_lt_of_le hρ_lt
        (min_le_min (min_le_left _ _ |>.trans hδ₂_le) le_rfl)
    let γ_shift : ℝ → Fin 3 → ℝ :=
      fun s ↦ ![polarP κ ρ (θ_fn (t₀ + s)), polarQ κ morseQInv ρ (θ_fn (t₀ + s)),
        h_per ρ (θ_fn (t₀ + s))]
    have hγ0 : γ_shift 0 = ![0, q, poincareFixedPoint κ q] := by
      dsimp [γ_shift]; rw [add_zero, hp_t₀, hq_t₀, hper_t₀]
    have hγ_ode : ∀ s : ℝ, HasDerivAt γ_shift (transformedField κ (γ_shift s)) s := by
      intro s
      have hθ_shift : HasDerivAt (fun τ ↦ θ_fn (t₀ + τ))
          (polarFreq κ (polarQ κ morseQInv ρ (θ_fn (t₀ + s)))) s := by
        have hd := (hθ_ode (t₀ + s)).comp s ((hasDerivAt_id s).const_add t₀)
        simpa [Function.comp_def, mul_one] using hd
      exact hasDerivAt_polarCurve_transformedField hκ hm_an hm_spec hρ_rw
        (hh_per_deriv hρ_ode (θ_fn (t₀ + s))) hθ_shift
    have hsem := eqOn_Ici_transformedSemiflow hκ hγ0
      (fun s _ ↦ (hγ_ode s).hasDerivWithinAt) (show 0 ≤ -t₀ by linarith [ht₀_mem.2])
    have hneg : γ_shift (-t₀) = ![u 0, u 1, g₀ u] := by
      dsimp [γ_shift]; rw [add_neg_cancel, hθ0, hg₀_eq, hu_polar]; rfl
    rw [← hneg, hsem]

end Papers.arxiv_2210_06119
