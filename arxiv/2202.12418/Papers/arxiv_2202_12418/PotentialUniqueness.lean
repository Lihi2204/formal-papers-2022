module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Zorii, "On the role of the point at
   infinity in Deny's principle of positivity of mass for Riesz potentials",
   arXiv:2202.12418 (v1), https://arxiv.org/abs/2202.12418. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12418.GreenSemigroup

import PaperLib.MeasureTheory.Measure.VagueCompactness
import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# Uniqueness of Riesz Potentials and Semigroup Test-Function Approximation

This module builds on `Papers.arxiv_2202_12418.GreenSemigroup` to establish:
1. **Uniform far-field tightness and annular mean decay**: global mass and weighted-moment bounds
   controlled by a single potential value, annular mean decay of $\kappa_\alpha \nu$ at infinity,
   and uniform far-field integrability across all measures dominated in potential by
   $\nu \in \mathfrak{M}^+$.
2. **Off-diagonal transition bound and uniqueness of Riesz potentials**: the pointwise off-diagonal
   estimate $p_\alpha(t, x, y) \le C t \|x - y\|^{-n - \alpha}$, uniqueness of
   $\mu \in \mathfrak{M}^+$ from its Riesz potential almost everywhere (and everywhere), and a
   filter-indexed vague convergence criterion from dominated potential convergence.

## Main declarations
* `Papers.arxiv_2202_12418.isRieszAdmissible_of_exists_rieszPotential_lt_top`,
  `Papers.arxiv_2202_12418.setLIntegral_farField_le_annulus_avg`,
  `Papers.arxiv_2202_12418.tendsto_annulus_avg_rieszPotential_atTop`
* `Papers.arxiv_2202_12418.exists_isotropicStableKernel_offDiag_le_time_mul_rpow`,
  `Papers.arxiv_2202_12418.eq_of_rieszPotential_ae_eq`,
  `Papers.arxiv_2202_12418.eq_of_rieszPotential_eq`,
  `Papers.arxiv_2202_12418.tendstoVaguely_of_lintegral_rieszPotential_tendsto`

## Source correspondence
* Section 2, `\label{sec-prel'}` and Theorem `\label{3.9}`: supported by
  `eq_of_rieszPotential_ae_eq`, `eq_of_rieszPotential_eq`, and
  `tendstoVaguely_of_lintegral_rieszPotential_tendsto`.

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_12418

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
  CompactlySupportedContinuousMap
open scoped ENNReal NNReal CompactlySupported

/-! ### 1. Uniform far-field tightness and annular mean decay -/

/-- Global comparison of $(1 + \|y\|)^{\alpha - n}$ against $\kappa_\alpha(x_0, y)$ at any basepoint
$x_0 \in \mathbb{R}^n$ when $\alpha < n$. -/
theorem lintegral_one_add_norm_rpow_le_rieszPotential {n : ℕ} {α : ℝ}
    (hαn : α < (n : ℝ)) (ρ : Measure (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (α - (n : ℝ))) ∂ρ ≤
      ENNReal.ofReal ((1 + ‖x₀‖) ^ ((n : ℝ) - α)) * rieszPotential n α ρ x₀ := by
  rw [rieszPotential_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y ↦ ?_
  rcases eq_or_ne x₀ y with rfl | hne
  · rw [rieszKernel_diag_eq_top hαn,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  · have hdist_pos : 0 < ‖x₀ - y‖ := norm_sub_pos_iff.mpr hne
    have hdist_le : ‖x₀ - y‖ ≤ (1 + ‖x₀‖) * (1 + ‖y‖) := by
      have htri : ‖x₀ - y‖ ≤ ‖x₀‖ + ‖y‖ := norm_sub_le x₀ y
      nlinarith [norm_nonneg x₀, norm_nonneg y]
    rw [rieszKernel_of_ne hne, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ((1 + ‖x₀‖) * (1 + ‖y‖)) ^ (α - (n : ℝ)) ≤ ‖x₀ - y‖ ^ (α - (n : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hdist_pos hdist_le (sub_nonpos.mpr hαn.le)
    have h2 : (1 + ‖x₀‖) ^ ((n : ℝ) - α) * ((1 + ‖x₀‖) * (1 + ‖y‖)) ^ (α - (n : ℝ)) =
        (1 + ‖y‖) ^ (α - (n : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc,
        ← Real.rpow_add (by positivity), show (n : ℝ) - α + (α - (n : ℝ)) = 0 by ring,
        Real.rpow_zero, one_mul]
    calc (1 + ‖y‖) ^ (α - (n : ℝ))
        = (1 + ‖x₀‖) ^ ((n : ℝ) - α) * ((1 + ‖x₀‖) * (1 + ‖y‖)) ^ (α - (n : ℝ)) := h2.symm
      _ ≤ (1 + ‖x₀‖) ^ ((n : ℝ) - α) * ‖x₀ - y‖ ^ (α - (n : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Closed-ball mass of a Borel measure $\rho$ controlled by its Riesz potential at any basepoint
$x_0 \in \mathbb{R}^n$ when $\alpha < n$. -/
theorem measure_closedBall_le_rieszPotential {n : ℕ} {α R : ℝ}
    (hαn : α < (n : ℝ)) (hR : 0 ≤ R) (ρ : Measure (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ρ (closedBall 0 R) ≤
      ENNReal.ofReal (((1 + R) * (1 + ‖x₀‖)) ^ ((n : ℝ) - α)) * rieszPotential n α ρ x₀ := by
  let E := EuclideanSpace ℝ (Fin n)
  have h1 : ENNReal.ofReal ((1 + R) ^ (α - (n : ℝ))) * ρ (closedBall 0 R) ≤
      ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (α - (n : ℝ))) ∂ρ := by
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' measurableSet_closedBall fun y hy ↦ ?_).trans
      (lintegral_mono' Measure.restrict_le_self le_rfl)
    have hyR : ‖y‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hy
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (sub_nonpos.mpr hαn.le))
  have h2 := h1.trans (lintegral_one_add_norm_rpow_le_rieszPotential hαn ρ x₀)
  have hmul := mul_le_mul_right h2 (ENNReal.ofReal ((1 + R) ^ ((n : ℝ) - α)))
  have hcancel : ENNReal.ofReal ((1 + R) ^ ((n : ℝ) - α)) *
      ENNReal.ofReal ((1 + R) ^ (α - (n : ℝ))) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity),
      show (n : ℝ) - α + (α - (n : ℝ)) = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
  rw [← mul_assoc, hcancel, one_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)] at hmul
  exact hmul

/-- Any Borel measure $\rho$ whose Riesz potential is finite at at least one point belongs to
$\mathfrak{M}^+$ (including local finiteness). -/
theorem isRieszAdmissible_of_exists_rieszPotential_lt_top {n : ℕ} {α : ℝ}
    (hαn : α < (n : ℝ)) {ρ : Measure (EuclideanSpace ℝ (Fin n))}
    (hfin : ∃ x₀, rieszPotential n α ρ x₀ < ⊤) :
    IsRieszAdmissible n α ρ := by
  obtain ⟨x₀, hx₀⟩ := hfin
  have hloc : IsLocallyFiniteMeasure ρ :=
    ⟨fun z ↦ ⟨closedBall 0 (‖z‖ + 1),
      Filter.mem_of_superset (ball_mem_nhds z one_pos) fun y hy ↦ by
        rw [mem_ball, dist_eq_norm] at hy
        rw [mem_closedBall_zero_iff]
        have := sub_add_cancel y z ▸ norm_add_le (y - z) z
        linarith [norm_sub_rev z y],
      (measure_closedBall_le_rieszPotential hαn (by positivity) ρ x₀).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx₀)⟩⟩
  exact ⟨hloc, x₀, hx₀⟩

private def halfUnitAnnulus (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}

private theorem measurableSet_halfUnitAnnulus (n : ℕ) : MeasurableSet (halfUnitAnnulus n) :=
  (isClosed_le continuous_const continuous_norm).measurableSet.inter
    (isClosed_le continuous_norm continuous_const).measurableSet

private theorem volume_halfUnitAnnulus_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < volume (halfUnitAnnulus n) := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (3 / 4 : ℝ)
  have he₀ : ‖e₀‖ = 3 / 4 := by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  refine (measure_ball_pos volume e₀ (by norm_num : (0 : ℝ) < 1 / 4)).trans_le (measure_mono ?_)
  intro z hz; rw [mem_ball, dist_eq_norm] at hz
  exact ⟨by have := norm_sub_rev e₀ z ▸ norm_sub_norm_le e₀ z; linarith,
    by have := sub_add_cancel z e₀ ▸ norm_add_le (z - e₀) e₀; linarith⟩

private theorem volume_halfUnitAnnulus_lt_top (n : ℕ) : volume (halfUnitAnnulus n) < ⊤ :=
  (measure_mono (s := halfUnitAnnulus n) (t := closedBall 0 1) fun _ hz ↦ by
    simpa [mem_closedBall_zero_iff] using hz.2).trans_lt measure_closedBall_lt_top

private theorem volume_scaledAnnulus {n : ℕ} {R : ℝ} (hR : 0 < R) :
    volume {x : EuclideanSpace ℝ (Fin n) | R / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R} =
      ENNReal.ofReal (R ^ n) * volume (halfUnitAnnulus n) := by
  let E := EuclideanSpace ℝ (Fin n)
  let AR : Set E := {x | R / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R}
  have hRinv : 0 < R⁻¹ := inv_pos.mpr hR
  have hpre : (fun x : E ↦ R⁻¹ • x) ⁻¹' halfUnitAnnulus n = AR := by
    ext x
    change (1 / 2 ≤ ‖R⁻¹ • x‖ ∧ ‖R⁻¹ • x‖ ≤ 1) ↔ R / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRinv, le_inv_mul_iff₀ hR,
      inv_mul_le_iff₀ hR, mul_one, show R * (1 / 2 : ℝ) = R / 2 by ring]
  have hmap := Measure.map_addHaar_smul (μ := (volume : Measure E)) hRinv.ne'
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hR n)] at hmap
  calc volume AR
      = (volume.map (fun x : E ↦ R⁻¹ • x)) (halfUnitAnnulus n) := by
        rw [Measure.map_apply (measurable_const_smul R⁻¹) (measurableSet_halfUnitAnnulus n), hpre]
    _ = ENNReal.ofReal (R ^ n) * volume (halfUnitAnnulus n) := by
        rw [hmap, _root_.smul_apply, smul_eq_mul]

/-- Uniform far-field domination by annular potential averages: for any Borel measures $\rho, \nu$
with $\kappa_\alpha \rho \le \kappa_\alpha \nu$ everywhere and any $R > 0$,
$\int_{\|y\| \ge 2 R} \|y\|^{\alpha - n}\,d\rho(y) \le (3/2)^{n - \alpha}\,
|A_R|^{-1} \int_{A_R} \kappa_\alpha \nu(x)\,dx$ where $A_R = \{R / 2 \le \|x\| \le R\}$. -/
theorem setLIntegral_farField_le_annulus_avg {n : ℕ} {α R : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {ν ρ : Measure (EuclideanSpace ℝ (Fin n))}
    (hle : ∀ x, rieszPotential n α ρ x ≤ rieszPotential n α ν x) (hR : 0 < R) :
    ∫⁻ y in {y | 2 * R ≤ ‖y‖}, ‖y‖ₑ ^ (α - (n : ℝ)) ∂ρ ≤
      ENNReal.ofReal ((3 / 2 : ℝ) ^ ((n : ℝ) - α)) *
        ((volume {x : EuclideanSpace ℝ (Fin n) | R / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R})⁻¹ *
          ∫⁻ x in {x | R / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R}, rieszPotential n α ν x ∂volume) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := hα0.trans hαn
  have hn1 : 1 ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hn_pos)
  let AR : Set E := {x | R / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R}
  have hAR_meas : MeasurableSet AR :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hvol_pos : 0 < volume AR := by
    rw [volume_scaledAnnulus hR]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hR n)).ne'
      (volume_halfUnitAnnulus_pos hn1).ne'
  have hvol_top : volume AR < ⊤ := by
    rw [volume_scaledAnnulus hR]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_halfUnitAnnulus_lt_top n)
  let L : ℝ≥0∞ := ∫⁻ y in {y | 2 * R ≤ ‖y‖}, ‖y‖ₑ ^ (α - (n : ℝ)) ∂ρ
  have hpt : ∀ x ∈ AR,
      L ≤ ENNReal.ofReal ((3 / 2 : ℝ) ^ ((n : ℝ) - α)) * rieszPotential n α ν x :=
    fun x hx ↦ by
      refine ((setLIntegral_mono' (isClosed_le continuous_const continuous_norm).measurableSet
        fun y (hy : 2 * R ≤ ‖y‖) ↦ ?_).trans_eq
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans
        (mul_le_mul_right ((lintegral_mono' Measure.restrict_le_self le_rfl).trans (hle x)) _)
      have hy_pos : 0 < ‖y‖ := by linarith
      rcases eq_or_ne x y with rfl | hne
      · rw [rieszKernel_diag_eq_top hαn,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
        exact le_top
      · have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hne
        have hxy_le : ‖x - y‖ ≤ (3 / 2 : ℝ) * ‖y‖ := by
          have := norm_sub_le x y; linarith [hx.2]
        rw [rieszKernel_of_ne hne, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hy_pos,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := Real.rpow_le_rpow_of_nonpos hxy_pos hxy_le (sub_nonpos.mpr hαn.le)
        have h2 : (3 / 2 : ℝ) ^ ((n : ℝ) - α) * ((3 / 2 : ℝ) * ‖y‖) ^ (α - (n : ℝ)) =
            ‖y‖ ^ (α - (n : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hy_pos.le, ← mul_assoc, ← Real.rpow_add (by norm_num),
            show (n : ℝ) - α + (α - (n : ℝ)) = 0 by ring, Real.rpow_zero, one_mul]
        calc ‖y‖ ^ (α - (n : ℝ))
            = (3 / 2 : ℝ) ^ ((n : ℝ) - α) * ((3 / 2 : ℝ) * ‖y‖) ^ (α - (n : ℝ)) := h2.symm
          _ ≤ (3 / 2 : ℝ) ^ ((n : ℝ) - α) * ‖x - y‖ ^ (α - (n : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
  have hint_AR : L * volume AR ≤
      ENNReal.ofReal ((3 / 2 : ℝ) ^ ((n : ℝ) - α)) *
        ∫⁻ x in AR, rieszPotential n α ν x ∂volume := by
    rw [← setLIntegral_const, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' hAR_meas hpt
  calc L = (volume AR)⁻¹ * (L * volume AR) := by
          rw [mul_comm L, ← mul_assoc, ENNReal.inv_mul_cancel hvol_pos.ne' hvol_top.ne, one_mul]
    _ ≤ (volume AR)⁻¹ * (ENNReal.ofReal ((3 / 2 : ℝ) ^ ((n : ℝ) - α)) *
          ∫⁻ x in AR, rieszPotential n α ν x ∂volume) := mul_le_mul_right hint_AR _
    _ = ENNReal.ofReal ((3 / 2 : ℝ) ^ ((n : ℝ) - α)) *
          ((volume AR)⁻¹ * ∫⁻ x in AR, rieszPotential n α ν x ∂volume) := by ring

/-- Annular mean decay at infinity: for $\nu \in \mathfrak{M}^+$, the average of $\kappa_\alpha \nu$
over $\{R / 2 \le \|x\| \le R\}$ tends to $0$ as $R \to \infty$. -/
theorem tendsto_annulus_avg_rieszPotential_atTop {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ))
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : IsRieszAdmissible n α ν) :
    Tendsto (fun R : ℝ ↦
        (volume {x : EuclideanSpace ℝ (Fin n) | R / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R})⁻¹ *
          ∫⁻ x in {x | R / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R}, rieszPotential n α ν x ∂volume)
      atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  have := hν.isLocallyFiniteMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := hα0.trans hαn
  have hn1 : 1 ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hn_pos)
  let κ : ℝ := α / (n : ℝ)
  have hκ0 : 0 < κ := div_pos hα0 hn_pos
  have hκ1 : κ ≤ 1 := (div_le_one hn_pos).mpr hαn.le
  have hexp : (Module.finrank ℝ E : ℝ) * (κ - 1) = α - (n : ℝ) := by
    rw [finrank_euclideanSpace_fin]; dsimp only [κ]; field_simp [hn_pos.ne']
  let Cker : ℝ≥0∞ := ENNReal.ofReal (κ⁻¹ * volume.real (ball (0 : E) 1) ^ (1 - κ)) *
    volume (halfUnitAnnulus n) ^ κ
  have hCker_top : Cker < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hκ0.le (volume_halfUnitAnnulus_lt_top n).ne)
  have hker_le : ∀ w : E,
      (∫⁻ z in halfUnitAnnulus n, rieszKernel n α z w ∂volume) ≤ Cker := fun w ↦ by
    simp_rw [rieszKernel_comm n α _ w, rieszKernel_def, ← hexp]
    exact TauCeti.setLIntegral_enorm_sub_rpow_le hκ0 hκ1 (measurableSet_halfUnitAnnulus n) w
  let F : ℝ → E → ℝ≥0∞ := fun R y ↦ ENNReal.ofReal (R ^ (α - (n : ℝ))) *
    ∫⁻ z in halfUnitAnnulus n, rieszKernel n α z (R⁻¹ • y) ∂volume
  have hF_meas : ∀ R : ℝ, Measurable (F R) := fun R ↦
    ((measurable_rieszKernel n α).comp
      (measurable_fst.prodMk ((measurable_const_smul R⁻¹).comp measurable_snd)))
      |>.lintegral_prod_left' |>.const_mul _
  have hscale : ∀ R : ℝ, 0 < R →
      (volume {x : E | R / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R})⁻¹ *
          (∫⁻ x in {x | R / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R}, rieszPotential n α ν x ∂volume) =
        (volume (halfUnitAnnulus n))⁻¹ * ∫⁻ y, F R y ∂ν := fun R hR ↦ by
    let AR : Set E := {x | R / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R}
    have hAR : MeasurableSet AR :=
      (isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet
    have hRinv : 0 < R⁻¹ := inv_pos.mpr hR
    have hswap : (∫⁻ x in AR, rieszPotential n α ν x ∂volume) =
        ∫⁻ y, (∫⁻ x in AR, rieszKernel n α x y ∂volume) ∂ν := by
      simp_rw [rieszPotential_def]
      exact lintegral_lintegral_swap (measurable_rieszKernel n α).aemeasurable
    have hinner : ∀ y : E, (∫⁻ x in AR, rieszKernel n α x y ∂volume) =
        ENNReal.ofReal (R ^ n) * F R y := fun y ↦ by
      let g : E → ℝ≥0∞ := (halfUnitAnnulus n).indicator fun z ↦ rieszKernel n α z (R⁻¹ • y)
      have hg_meas : Measurable g :=
        ((measurable_rieszKernel n α).comp
          (measurable_id.prodMk measurable_const)).indicator (measurableSet_halfUnitAnnulus n)
      have hcomp : ∀ x : E,
          ENNReal.ofReal (R ^ (α - (n : ℝ))) * g (R⁻¹ • x) =
            AR.indicator (fun x ↦ rieszKernel n α x y) x := fun x ↦ by
        have hmem : R⁻¹ • x ∈ halfUnitAnnulus n ↔ x ∈ AR := by
          change (1 / 2 ≤ ‖R⁻¹ • x‖ ∧ ‖R⁻¹ • x‖ ≤ 1) ↔ R / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRinv, le_inv_mul_iff₀ hR,
            inv_mul_le_iff₀ hR, mul_one, show R * (1 / 2 : ℝ) = R / 2 by ring]
        dsimp only [g]
        by_cases hx : x ∈ AR
        · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx, rieszKernel_def,
            rieszKernel_def, ← smul_sub, eNorm_smul, Real.eNorm_eq_ofReal hRinv.le,
            ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top eNorm_ne_top,
            ENNReal.ofReal_rpow_of_pos hRinv, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), Real.inv_rpow hR.le,
            mul_inv_cancel₀ (Real.rpow_pos_of_pos hR _).ne', ENNReal.ofReal_one, one_mul]
        · rw [indicator_of_notMem (mt hmem.mp hx), indicator_of_notMem hx, mul_zero]
      have hmap := Measure.map_addHaar_smul (μ := (volume : Measure E)) hRinv.ne'
      rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hR n)] at hmap
      rw [← lintegral_indicator hAR, lintegral_congr fun x ↦ (hcomp x).symm,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_map hg_meas (measurable_const_smul R⁻¹), hmap, lintegral_smul_measure,
        smul_eq_mul, lintegral_indicator (measurableSet_halfUnitAnnulus n)]
      dsimp only [F]; ring
    rw [volume_scaledAnnulus hR,
      ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (pow_pos hR n)).ne')
        (Or.inl ENNReal.ofReal_ne_top), hswap]
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      mul_comm ((ENNReal.ofReal (R ^ n))⁻¹), mul_assoc ((volume (halfUnitAnnulus n))⁻¹),
      ← mul_assoc ((ENNReal.ofReal (R ^ n))⁻¹),
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (pow_pos hR n)).ne' ENNReal.ofReal_ne_top,
      one_mul]
  let Cdom : ℝ≥0∞ := max Cker (volume (halfUnitAnnulus n)) * ENNReal.ofReal (4 ^ ((n : ℝ) - α))
  have hCdom_top : Cdom < ⊤ :=
    ENNReal.mul_lt_top (max_lt hCker_top (volume_halfUnitAnnulus_lt_top n)) ENNReal.ofReal_lt_top
  let dom : E → ℝ≥0∞ := fun y ↦ Cdom * ENNReal.ofReal ((1 + ‖y‖) ^ (α - (n : ℝ)))
  have hdom_int : ∫⁻ y, dom y ∂ν ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ hCdom_top.ne]
    exact (ENNReal.mul_lt_top hCdom_top (lintegral_one_add_norm_rpow_lt_top hα0 hαn hν)).ne
  have hdom_le : ∀ R : ℝ, 1 ≤ R → ∀ y : E, F R y ≤ dom y := fun R hR1 y ↦ by
    have hR : 0 < R := zero_lt_one.trans_le hR1
    have h4_eq : (2 : ℝ) ^ ((n : ℝ) - α) * (2 : ℝ) ^ ((n : ℝ) - α) = 4 ^ ((n : ℝ) - α) := by
      rw [← Real.mul_rpow two_pos.le two_pos.le]; norm_num
    by_cases hy1 : ‖y‖ ≤ 1
    · have hRpow : R ^ (α - (n : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hR1 (sub_nonpos.mpr hαn.le)
      have hy_pow : 1 ≤ 4 ^ ((n : ℝ) - α) * (1 + ‖y‖) ^ (α - (n : ℝ)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) (show 1 + ‖y‖ ≤ 2 by linarith)
          (sub_nonpos.mpr hαn.le)
        have h2 : (1 : ℝ) ≤ 4 ^ ((n : ℝ) - α) * 2 ^ (α - (n : ℝ)) := by
          rw [← h4_eq, mul_assoc, ← Real.rpow_add two_pos,
            show (n : ℝ) - α + (α - (n : ℝ)) = 0 by ring, Real.rpow_zero, mul_one]
          exact Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hαn.le)
        exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      refine (mul_le_mul (ENNReal.ofReal_le_one.mpr hRpow) (hker_le _) zero_le zero_le).trans ?_
      rw [one_mul]; dsimp only [dom, Cdom]; rw [mul_assoc]
      exact (le_max_left _ _).trans (le_mul_of_one_le_right zero_le
        (by rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.one_le_ofReal.mpr hy_pow))
    · have hy_pos : 0 < ‖y‖ := zero_lt_one.trans (not_le.mp hy1)
      have hy_cmp : ‖y‖ ^ (α - (n : ℝ)) ≤ 2 ^ ((n : ℝ) - α) * (1 + ‖y‖) ^ (α - (n : ℝ)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity)
          (show 1 + ‖y‖ ≤ 2 * ‖y‖ by linarith [not_le.mp hy1]) (sub_nonpos.mpr hαn.le)
        rw [Real.mul_rpow two_pos.le hy_pos.le] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 : ℝ) ^ ((n : ℝ) - α) by positivity)
        rwa [← mul_assoc, ← Real.rpow_add two_pos,
          show (n : ℝ) - α + (α - (n : ℝ)) = 0 by ring, Real.rpow_zero, one_mul] at h2
      by_cases hyR : ‖y‖ ≤ 2 * R
      · have hR_le : R ^ (α - (n : ℝ)) ≤ 4 ^ ((n : ℝ) - α) * (1 + ‖y‖) ^ (α - (n : ℝ)) := by
          have h1 : R ^ (α - (n : ℝ)) ≤ 2 ^ ((n : ℝ) - α) * ‖y‖ ^ (α - (n : ℝ)) :=
            (Real.rpow_le_rpow_of_nonpos (half_pos hy_pos) (by linarith)
              (sub_nonpos.mpr hαn.le)).trans_eq (by
              rw [div_eq_mul_inv, Real.mul_rpow hy_pos.le (by norm_num),
                Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub, mul_comm])
          exact (h1.trans (mul_le_mul_of_nonneg_left hy_cmp (by positivity))).trans_eq
            (by rw [← mul_assoc, h4_eq])
        refine (mul_le_mul (ENNReal.ofReal_le_ofReal hR_le) (hker_le _) zero_le zero_le).trans ?_
        rw [ENNReal.ofReal_mul (by positivity)]; dsimp only [dom, Cdom]
        calc (ENNReal.ofReal (4 ^ ((n : ℝ) - α)) *
                ENNReal.ofReal ((1 + ‖y‖) ^ (α - (n : ℝ)))) * Cker
            = Cker * (ENNReal.ofReal (4 ^ ((n : ℝ) - α)) *
                ENNReal.ofReal ((1 + ‖y‖) ^ (α - (n : ℝ)))) := by ring
          _ ≤ max Cker (volume (halfUnitAnnulus n)) * (ENNReal.ofReal (4 ^ ((n : ℝ) - α)) *
                ENNReal.ofReal ((1 + ‖y‖) ^ (α - (n : ℝ)))) :=
              mul_le_mul_left (le_max_left _ _) _
          _ = max Cker (volume (halfUnitAnnulus n)) * ENNReal.ofReal (4 ^ ((n : ℝ) - α)) *
                ENNReal.ofReal ((1 + ‖y‖) ^ (α - (n : ℝ))) := by ring
      · have hyR_gt : 2 * R < ‖y‖ := not_le.mp hyR
        have hker_far : (∫⁻ z in halfUnitAnnulus n, rieszKernel n α z (R⁻¹ • y) ∂volume) ≤
            ENNReal.ofReal ((R⁻¹ * ‖y‖ / 2) ^ (α - (n : ℝ))) * volume (halfUnitAnnulus n) := by
          rw [← setLIntegral_const]
          refine setLIntegral_mono' (measurableSet_halfUnitAnnulus n) fun z hz ↦ ?_
          have hry_eq : ‖R⁻¹ • y‖ = R⁻¹ * ‖y‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
          have hnorm_ry : 2 < ‖R⁻¹ • y‖ := by
            rw [hry_eq]; exact (lt_inv_mul_iff₀ hR).mpr (by linarith)
          have hdist : ‖R⁻¹ • y‖ / 2 ≤ ‖z - R⁻¹ • y‖ := by
            have := norm_sub_rev z (R⁻¹ • y) ▸ norm_sub_norm_le (R⁻¹ • y) z; linarith [hz.2]
          have hne : z ≠ R⁻¹ • y := fun heq ↦ by rw [heq, sub_self, norm_zero] at hdist; linarith
          rw [rieszKernel_of_ne hne]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
            (by rw [← hry_eq]; linarith) (by rwa [← hry_eq]) (sub_nonpos.mpr hαn.le))
        have hprod : R ^ (α - (n : ℝ)) * (R⁻¹ * ‖y‖ / 2) ^ (α - (n : ℝ)) ≤
            4 ^ ((n : ℝ) - α) * (1 + ‖y‖) ^ (α - (n : ℝ)) := by
          have heq : R ^ (α - (n : ℝ)) * (R⁻¹ * ‖y‖ / 2) ^ (α - (n : ℝ)) =
              2 ^ ((n : ℝ) - α) * ‖y‖ ^ (α - (n : ℝ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num),
              Real.mul_rpow (by positivity) hy_pos.le, Real.inv_rpow hR.le,
              Real.inv_rpow (by norm_num), ← Real.rpow_neg hR.le, ← Real.rpow_neg (by norm_num),
              neg_sub]
            have hR_cancel : R ^ (α - (n : ℝ)) * R ^ ((n : ℝ) - α) = 1 := by
              rw [← Real.rpow_add hR]; ring_nf; exact Real.rpow_zero R
            calc R ^ (α - (n : ℝ)) * (R ^ ((n : ℝ) - α) * ‖y‖ ^ (α - (n : ℝ)) *
                    (2 : ℝ) ^ ((n : ℝ) - α))
                = (R ^ (α - (n : ℝ)) * R ^ ((n : ℝ) - α)) *
                    ((2 : ℝ) ^ ((n : ℝ) - α) * ‖y‖ ^ (α - (n : ℝ))) := by ring
              _ = (2 : ℝ) ^ ((n : ℝ) - α) * ‖y‖ ^ (α - (n : ℝ)) := by rw [hR_cancel, one_mul]
          exact (heq ▸ mul_le_mul_of_nonneg_left hy_cmp (by positivity)).trans_eq
            (by rw [← mul_assoc, h4_eq])
        refine (mul_le_mul_right hker_far _).trans ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal hprod) _).trans ?_
        rw [ENNReal.ofReal_mul (by positivity)]; dsimp only [dom, Cdom]
        calc (ENNReal.ofReal (4 ^ ((n : ℝ) - α)) *
                ENNReal.ofReal ((1 + ‖y‖) ^ (α - (n : ℝ)))) * volume (halfUnitAnnulus n)
            = volume (halfUnitAnnulus n) * (ENNReal.ofReal (4 ^ ((n : ℝ) - α)) *
                ENNReal.ofReal ((1 + ‖y‖) ^ (α - (n : ℝ)))) := by ring
          _ ≤ max Cker (volume (halfUnitAnnulus n)) * (ENNReal.ofReal (4 ^ ((n : ℝ) - α)) *
                ENNReal.ofReal ((1 + ‖y‖) ^ (α - (n : ℝ)))) :=
              mul_le_mul_left (le_max_right _ _) _
          _ = max Cker (volume (halfUnitAnnulus n)) * ENNReal.ofReal (4 ^ ((n : ℝ) - α)) *
                ENNReal.ofReal ((1 + ‖y‖) ^ (α - (n : ℝ))) := by ring
  have hpt_lim : ∀ y : E, Tendsto (fun R : ℝ ↦ F R y) atTop (𝓝 0) := fun y ↦ by
    have hpow_lim : Tendsto (fun R : ℝ ↦ ENNReal.ofReal (R ^ (α - (n : ℝ)))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ((ENNReal.continuous_ofReal.tendsto 0).comp
        (by simpa [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hαn))).congr fun _ ↦ rfl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.mul_const hpow_lim (Or.inr hCker_top.ne))
      (Eventually.of_forall fun _ ↦ zero_le)
      (Eventually.of_forall fun R ↦ mul_le_mul_right (hker_le _) _)
  have hdct : Tendsto (fun R : ℝ ↦ ∫⁻ y, F R y ∂ν) atTop (𝓝 (∫⁻ _y, (0 : ℝ≥0∞) ∂ν)) :=
    tendsto_lintegral_filter_of_dominated_convergence dom (Eventually.of_forall hF_meas)
      (by filter_upwards [Ici_mem_atTop (1 : ℝ)] with R hR; exact ae_of_all _ (hdom_le R hR))
      hdom_int (ae_of_all _ hpt_lim)
  simp only [lintegral_zero] at hdct
  refine (show Tendsto (fun R : ℝ ↦ (volume (halfUnitAnnulus n))⁻¹ * ∫⁻ y, F R y ∂ν)
      atTop (𝓝 0) by
    simpa using ENNReal.Tendsto.const_mul hdct
      (Or.inr (ENNReal.inv_ne_top.mpr (volume_halfUnitAnnulus_pos hn1).ne'))).congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
  exact (hscale R hR).symm

/-! ### 2. Off-diagonal jump bound and uniqueness of Riesz potentials -/

private theorem exp_neg_le_factorial_mul_rpow_neg {w q : ℝ} (hw : 0 < w) (hq : 0 ≤ q) :
    Real.exp (-w) ≤ (1 + ((⌈q⌉₊).factorial : ℝ)) * w ^ (-q) := by
  have h1 : w ^ q ≤ (1 + ((⌈q⌉₊).factorial : ℝ)) * Real.exp w := by
    by_cases hw1 : w ≤ 1
    · exact (Real.rpow_le_one hw.le hw1 hq).trans (by
        have := Real.one_le_exp hw.le; nlinarith [Nat.cast_nonneg (α := ℝ) (⌈q⌉₊).factorial])
    · let k : ℕ := ⌈q⌉₊
      exact (Real.rpow_le_rpow_of_exponent_le (not_le.mp hw1).le (Nat.le_ceil q)).trans
        ((Real.rpow_natCast w k).trans_le (((div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)).mp
          (Real.pow_div_factorial_le_exp w hw.le k)).trans_eq (mul_comm _ _) |>.trans
          (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos w).le)))
  calc Real.exp (-w)
      = (w ^ q * Real.exp (-w)) * w ^ (-q) := by
        rw [mul_assoc, mul_comm (Real.exp (-w)), ← mul_assoc, ← Real.rpow_add hw, add_neg_cancel,
          Real.rpow_zero, one_mul]
    _ ≤ ((1 + ((⌈q⌉₊).factorial : ℝ)) * Real.exp w * Real.exp (-w)) * w ^ (-q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _))
          (Real.rpow_nonneg hw.le _)
    _ = (1 + ((⌈q⌉₊).factorial : ℝ)) * w ^ (-q) := by
        rw [mul_assoc (1 + _), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private theorem exp_neg_inv_le_one_sub_exp_neg {x : ℝ} (hx : 0 < x) :
    Real.exp (-x⁻¹) ≤ 1 - Real.exp (-x) := by
  have h1 : 1 + x⁻¹ ≤ Real.exp x⁻¹ := by linarith [Real.add_one_le_exp x⁻¹]
  have h2 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  refine (show Real.exp (-x⁻¹) ≤ x / (1 + x) from ?_).trans ?_
  · rw [Real.exp_neg]; exact (inv_anti₀ (by positivity) h1).trans_eq (by field_simp [hx.ne']; ring)
  · rw [Real.exp_neg, show x / (1 + x) = 1 - (1 + x)⁻¹ by field_simp; ring]
    exact sub_le_sub_left (inv_anti₀ (by positivity) h2) 1

/-- Pointwise off-diagonal jump bound: for $0 < \alpha \le 2$, there exists $C > 0$ such that
$p_\alpha(t, x, y) \le C\,t\,\|x - y\|^{-n - \alpha}$ for all $t > 0$ and $x \ne y$ in
$\mathbb{R}^n$. -/
theorem exists_isotropicStableKernel_offDiag_le_time_mul_rpow (n : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ {x y : EuclideanSpace ℝ (Fin n)}, x ≠ y →
      isotropicStableKernel n α t x y ≤ C * t * ‖x - y‖ ^ (-(n : ℝ) - α) := by
  let E := EuclideanSpace ℝ (Fin n)
  suffices h1 : ∃ C > 0, ∀ {u v : E}, u ≠ v →
      isotropicStableKernel n α 1 u v ≤ C * ‖u - v‖ ^ (-(n : ℝ) - α) by
    obtain ⟨C, hC, hbd1⟩ := h1
    refine ⟨C, hC, fun {t} ht {x y} hxy ↦ ?_⟩
    have hscale_pos : 0 < t ^ (-1 / α) := Real.rpow_pos_of_pos ht _
    have huv_ne : t ^ (-1 / α) • x ≠ t ^ (-1 / α) • y := fun heq ↦
      hxy ((smul_right_injective E hscale_pos.ne') heq)
    rw [isotropicStableKernel_scale hα0 hα2 ht x y]
    refine (mul_le_mul_of_nonneg_left (hbd1 huv_ne) (by positivity)).trans_eq ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hscale_pos,
      Real.mul_rpow hscale_pos.le (norm_nonneg _), ← Real.rpow_mul ht.le]
    have hadd : t ^ (-(n : ℝ) / α) * t ^ (-1 / α * (-(n : ℝ) - α)) = t := by
      rw [← Real.rpow_add ht,
        show -(n : ℝ) / α + -1 / α * (-(n : ℝ) - α) = 1 by field_simp [hα0.ne']; ring,
        Real.rpow_one]
    calc t ^ (-(n : ℝ) / α) * (C * (t ^ (-1 / α * (-(n : ℝ) - α)) * ‖x - y‖ ^ (-(n : ℝ) - α)))
        = C * (t ^ (-(n : ℝ) / α) * t ^ (-1 / α * (-(n : ℝ) - α))) *
            ‖x - y‖ ^ (-(n : ℝ) - α) := by ring
      _ = C * t * ‖x - y‖ ^ (-(n : ℝ) - α) := by rw [hadd]
  rcases hα2.eq_or_lt with rfl | hαlt
  · let q : ℝ := (n : ℝ) / 2 + 1
    let k : ℕ := ⌈q⌉₊
    refine ⟨(2 * Real.pi) ^ (-(n : ℝ) / 2) * (1 + (k.factorial : ℝ)) * 2 ^ q,
      by positivity, fun {u v} huv ↦ ?_⟩
    have hr : 0 < ‖u - v‖ := norm_sub_pos_iff.mpr huv
    let w : ℝ := ‖u - v‖ ^ 2 / 2
    have hw : 0 < w := by positivity
    simp only [isotropicStableKernel_two]
    rw [gaussianWholeSpaceKernel_of_pos one_pos, TauCeti.heatKernel_apply,
      finrank_euclideanSpace_fin, show 4 * Real.pi * (1 / 2) = 2 * Real.pi by ring,
      show -‖u - v‖ ^ 2 / (4 * (1 / 2)) = -w by dsimp only [w]; ring]
    refine (mul_le_mul_of_nonneg_left
      (exp_neg_le_factorial_mul_rpow_neg hw (show 0 ≤ q by positivity))
      (by positivity)).trans_eq ?_
    have hw_eq : w ^ (-q) = 2 ^ q * ‖u - v‖ ^ (-(n : ℝ) - 2) := by
      dsimp only [w]
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num),
        ← Real.rpow_natCast ‖u - v‖ 2, ← Real.rpow_mul hr.le, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num), neg_neg]
      push_cast; rw [show (2 : ℝ) * (-q) = -(n : ℝ) - 2 by dsimp only [q]; ring, mul_comm]
    change (2 * Real.pi) ^ (-(n : ℝ) / 2) * ((1 + (k.factorial : ℝ)) * w ^ (-q)) =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * (1 + (k.factorial : ℝ)) * 2 ^ q * ‖u - v‖ ^ (-(n : ℝ) - 2)
    rw [hw_eq]; ring
  · let q : ℝ := (n : ℝ) / 2
    let k : ℕ := ⌈q⌉₊
    refine ⟨(4 * Real.pi) ^ (-(n : ℝ) / 2) * 8 ^ q * (1 + (k.factorial : ℝ)) *
      8 ^ (α / 2), by positivity, fun {u v} huv ↦ ?_⟩
    have hr : 0 < ‖u - v‖ := norm_sub_pos_iff.mpr huv
    let C₁ : ℝ := (4 * Real.pi) ^ (-(n : ℝ) / 2) * 8 ^ q * (1 + (k.factorial : ℝ)) *
      ‖u - v‖ ^ (-(n : ℝ))
    have hpt : ∀ s : ℝ, 0 < s → gaussianWholeSpaceKernel (2 * s) u v * stableSubDensity α 1 s ≤
        C₁ * ((1 - Real.exp (-(8 * ‖u - v‖ ^ (-2 : ℝ) * s))) * stableSubDensity α 1 s) :=
      fun s hs ↦ by
        rw [gaussianWholeSpaceKernel_of_pos (by positivity), TauCeti.heatKernel_apply,
          finrank_euclideanSpace_fin, show 4 * Real.pi * (2 * s / 2) = (4 * Real.pi) * s by ring,
          Real.mul_rpow (by positivity) hs.le,
          show -‖u - v‖ ^ 2 / (4 * (2 * s / 2)) =
            -(‖u - v‖ ^ 2 / (8 * s)) + -(‖u - v‖ ^ 2 / (8 * s)) by field_simp [hs.ne']; ring,
          Real.exp_add]
        have hfac1 : (4 * Real.pi) ^ (-(n : ℝ) / 2) * s ^ (-(n : ℝ) / 2) *
            Real.exp (-(‖u - v‖ ^ 2 / (8 * s))) ≤ C₁ := by
          refine (mul_le_mul_of_nonneg_left (exp_neg_le_factorial_mul_rpow_neg
            (show 0 < ‖u - v‖ ^ 2 / (8 * s) by positivity) (show 0 ≤ q by positivity))
            (by positivity)).trans_eq ?_
          have hpow_w : (‖u - v‖ ^ 2 / (8 * s)) ^ (-q) =
              ‖u - v‖ ^ (-(n : ℝ)) * (8 ^ q * s ^ q) := by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast ‖u - v‖ 2, ← Real.rpow_mul hr.le, Real.inv_rpow (by positivity),
              ← Real.rpow_neg (by positivity), neg_neg, Real.mul_rpow (by norm_num) hs.le]
            push_cast; rw [show (2 : ℝ) * (-q) = -(n : ℝ) by dsimp only [q]; ring]
          have hs_pow : s ^ (-(n : ℝ) / 2) * s ^ q = 1 := by
            rw [← Real.rpow_add hs, show -(n : ℝ) / 2 + q = 0 by dsimp only [q]; ring,
              Real.rpow_zero]
          change (4 * Real.pi) ^ (-(n : ℝ) / 2) * s ^ (-(n : ℝ) / 2) *
              ((1 + ((⌈q⌉₊).factorial : ℝ)) * (‖u - v‖ ^ 2 / (8 * s)) ^ (-q)) = C₁
          rw [hpow_w]
          dsimp only [C₁, k]
          calc (4 * Real.pi) ^ (-(n : ℝ) / 2) * s ^ (-(n : ℝ) / 2) *
                  ((1 + (k.factorial : ℝ)) * (‖u - v‖ ^ (-(n : ℝ)) * (8 ^ q * s ^ q)))
              = (4 * Real.pi) ^ (-(n : ℝ) / 2) * 8 ^ q * (1 + (k.factorial : ℝ)) *
                  ‖u - v‖ ^ (-(n : ℝ)) * (s ^ (-(n : ℝ) / 2) * s ^ q) := by ring
            _ = C₁ := by rw [hs_pow, mul_one]
        have hfac2 : Real.exp (-(‖u - v‖ ^ 2 / (8 * s))) ≤
            1 - Real.exp (-(8 * ‖u - v‖ ^ (-2 : ℝ) * s)) := by
          have hx : 0 < 8 * ‖u - v‖ ^ (-2 : ℝ) * s := by positivity
          have hinv : (8 * ‖u - v‖ ^ (-2 : ℝ) * s)⁻¹ = ‖u - v‖ ^ 2 / (8 * s) := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le,
              Real.rpow_natCast]; field_simp [hr.ne', hs.ne']
          rw [← hinv]; exact exp_neg_inv_le_one_sub_exp_neg hx
        have hmul_le : ((4 * Real.pi) ^ (-(n : ℝ) / 2) * s ^ (-(n : ℝ) / 2) *
            Real.exp (-(‖u - v‖ ^ 2 / (8 * s)))) * Real.exp (-(‖u - v‖ ^ 2 / (8 * s))) ≤
            C₁ * (1 - Real.exp (-(8 * ‖u - v‖ ^ (-2 : ℝ) * s))) :=
          mul_le_mul hfac1 hfac2 (Real.exp_nonneg _) (by positivity)
        calc (4 * Real.pi) ^ (-(n : ℝ) / 2) * s ^ (-(n : ℝ) / 2) *
                (Real.exp (-(‖u - v‖ ^ 2 / (8 * s))) * Real.exp (-(‖u - v‖ ^ 2 / (8 * s)))) *
                stableSubDensity α 1 s
            = ((4 * Real.pi) ^ (-(n : ℝ) / 2) * s ^ (-(n : ℝ) / 2) *
                  Real.exp (-(‖u - v‖ ^ 2 / (8 * s)))) * Real.exp (-(‖u - v‖ ^ 2 / (8 * s))) *
                stableSubDensity α 1 s := by ring
          _ ≤ C₁ * (1 - Real.exp (-(8 * ‖u - v‖ ^ (-2 : ℝ) * s))) *
                stableSubDensity α 1 s :=
              mul_le_mul_of_nonneg_right hmul_le (stableSubDensity_nonneg α 1 s)
          _ = C₁ * ((1 - Real.exp (-(8 * ‖u - v‖ ^ (-2 : ℝ) * s))) *
                stableSubDensity α 1 s) := by ring
    have hint_lhs : IntegrableOn
        (fun s : ℝ ↦ gaussianWholeSpaceKernel (d := n) (2 * s) u v * stableSubDensity α 1 s)
        (Ioi 0) volume := by
      have hm : Measurable (fun s : ℝ ↦
          gaussianWholeSpaceKernel (d := n) (2 * s) u v * stableSubDensity α 1 s) :=
        ((measurable_gaussianWholeSpaceKernel_time u v).comp
          (measurable_const.mul measurable_id)).mul (measurable_stableSubDensity α 1)
      refine ((integrableOn_stableSubDensity α 1).const_mul C₁).mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      rw [Real.norm_of_nonneg (mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _)
        (stableSubDensity_nonneg α 1 s))]
      exact (hpt s hs).trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (stableSubDensity_nonneg α 1 s) (sub_le_self 1 (Real.exp_nonneg _)))
        (by dsimp only [C₁]; positivity))
    have hint_sub : IntegrableOn (stableSubDensity α 1) (Ioi 0) volume :=
      integrableOn_stableSubDensity α 1
    have hint_exp : IntegrableOn
        (fun s : ℝ ↦ Real.exp (-(8 * ‖u - v‖ ^ (-2 : ℝ) * s)) * stableSubDensity α 1 s)
        (Ioi 0) volume := by
      refine hint_sub.mono' (((Real.measurable_exp.comp
        (measurable_const.mul measurable_id).neg).mul
        (measurable_stableSubDensity α 1)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (stableSubDensity_nonneg α 1 s))]
      exact mul_le_of_le_one_left (stableSubDensity_nonneg α 1 s)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hr.le _)) hs.le)))
    have hint_rhs : IntegrableOn (fun s : ℝ ↦
        C₁ * ((1 - Real.exp (-(8 * ‖u - v‖ ^ (-2 : ℝ) * s))) * stableSubDensity α 1 s))
        (Ioi 0) volume :=
      IntegrableOn.congr_fun ((hint_sub.sub hint_exp).const_mul C₁)
        (fun s _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
    rw [isotropicStableKernel_of_lt_two hαlt one_pos]
    refine (setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun s hs ↦ hpt s hs).trans ?_
    have hlap : ∫ s in Ioi (0 : ℝ),
        (1 - Real.exp (-(8 * ‖u - v‖ ^ (-2 : ℝ) * s))) * stableSubDensity α 1 s =
        1 - Real.exp (-((8 * ‖u - v‖ ^ (-2 : ℝ)) ^ (α / 2))) := by
      have hsplit : ∫ s in Ioi (0 : ℝ),
          (1 - Real.exp (-(8 * ‖u - v‖ ^ (-2 : ℝ) * s))) * stableSubDensity α 1 s =
          ∫ s in Ioi (0 : ℝ),
            (stableSubDensity α 1 s -
              Real.exp (-(8 * ‖u - v‖ ^ (-2 : ℝ)) * s) * stableSubDensity α 1 s) :=
        setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by rw [neg_mul]; ring
      have hint_exp' : IntegrableOn
          (fun s : ℝ ↦ Real.exp (-(8 * ‖u - v‖ ^ (-2 : ℝ)) * s) * stableSubDensity α 1 s)
          (Ioi 0) volume :=
        IntegrableOn.congr_fun hint_exp (fun s _ ↦ by rw [neg_mul]) measurableSet_Ioi
      have hlap_val := laplace_stableSubDensity hα0 hαlt one_pos
        (show 0 ≤ 8 * ‖u - v‖ ^ (-2 : ℝ) by positivity)
      rw [one_mul] at hlap_val
      have hlap_val' : ∫ s in Ioi (0 : ℝ),
          Real.exp (-(8 * ‖u - v‖ ^ (-2 : ℝ)) * s) * stableSubDensity α 1 s =
          Real.exp (-((8 * ‖u - v‖ ^ (-2 : ℝ)) ^ (α / 2))) := by
        simpa only [neg_mul] using hlap_val
      rw [hsplit, integral_sub hint_sub hint_exp',
        setIntegral_stableSubDensity_Ioi hα0 hαlt one_pos, hlap_val']
    rw [integral_const_mul, hlap]
    have hexp_le : 1 - Real.exp (-((8 * ‖u - v‖ ^ (-2 : ℝ)) ^ (α / 2))) ≤
        8 ^ (α / 2) * ‖u - v‖ ^ (-α) := by
      have h1 : 1 - Real.exp (-((8 * ‖u - v‖ ^ (-2 : ℝ)) ^ (α / 2))) ≤
          (8 * ‖u - v‖ ^ (-2 : ℝ)) ^ (α / 2) := by
        linarith [Real.add_one_le_exp (-((8 * ‖u - v‖ ^ (-2 : ℝ)) ^ (α / 2)))]
      exact h1.trans_eq (by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hr.le,
          show (-2 : ℝ) * (α / 2) = -α by ring])
    refine (mul_le_mul_of_nonneg_left hexp_le (by dsimp only [C₁]; positivity)).trans_eq ?_
    dsimp only [C₁]
    rw [mul_assoc _ (‖u - v‖ ^ (-(n : ℝ))), mul_comm (‖u - v‖ ^ (-(n : ℝ))),
      mul_assoc (8 ^ (α / 2)), ← Real.rpow_add hr, show -α + -(n : ℝ) = -(n : ℝ) - α by ring]
    ring

/-- Local Lebesgue integrability of $\kappa_\alpha \mu$ against compactly supported continuous
test functions for any $\mu \in \mathfrak{M}^+$ ($0 < \alpha < n$). -/
theorem lintegral_ofReal_mul_rieszPotential_lt_top {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ)) (φ : C_c(EuclideanSpace ℝ (Fin n), ℝ))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ) :
    ∫⁻ z, ENNReal.ofReal (φ z) * rieszPotential n α μ z ∂volume < ⊤ := by
  let E := EuclideanSpace ℝ (Fin n)
  have := hμ.isLocallyFiniteMeasure
  obtain ⟨R, hR0, hsub⟩ := φ.hasCompactSupport.isBounded.subset_ball_lt 0 0
  let M : ℝ≥0∞ := ENNReal.ofReal ‖φ.toBoundedContinuousFunction‖
  have hle : ∫⁻ z, ENNReal.ofReal (φ z) * rieszPotential n α μ z ∂volume ≤
      M * ∫⁻ z in ball (0 : E) R, rieszPotential n α μ z ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun z ↦ ?_
    by_cases hz : z ∈ ball (0 : E) R
    · rw [indicator_of_mem hz]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        ((le_abs_self _).trans (φ.toBoundedContinuousFunction.norm_coe_le_norm z))) _
    · have h0 : φ z = 0 := by by_contra hne; exact hz (hsub (subset_tsupport φ hne))
      simp [h0, hz]
  refine hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := hα0.trans hαn
  have hfar := (isRieszAdmissible_iff_farField_lintegral_lt_top hα0 hαn μ).mp hμ
  let B : Set E := closedBall 0 (max 1 (2 * R))
  simp_rw [show ∀ x : E, rieszPotential n α μ x =
    rieszPotential n α (μ.restrict B) x + (∫⁻ y in Bᶜ, rieszKernel n α x y ∂μ) from
    fun x ↦ (lintegral_add_compl (fun y ↦ rieszKernel n α x y) measurableSet_closedBall).symm]
  rw [lintegral_add_left (measurable_rieszPotential n α (μ.restrict B))]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · simp_rw [rieszPotential_def]
    rw [lintegral_lintegral_swap (measurable_rieszKernel n α).aemeasurable]
    let κ : ℝ := α / (n : ℝ)
    have hκ0 : 0 < κ := div_pos hα0 hn_pos
    have hκ1 : κ ≤ 1 := (div_le_one hn_pos).mpr hαn.le
    have hexp : (Module.finrank ℝ E : ℝ) * (κ - 1) = α - (n : ℝ) := by
      rw [finrank_euclideanSpace_fin]; dsimp only [κ]; field_simp [hn_pos.ne']
    let C : ℝ≥0∞ := ENNReal.ofReal (κ⁻¹ * volume.real (ball (0 : E) 1) ^ (1 - κ)) *
      volume (ball (0 : E) R) ^ κ
    refine ((lintegral_mono fun y ↦ ?_).trans_eq (setLIntegral_const B C)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hκ0.le measure_ball_lt_top.ne))
        (isCompact_closedBall (0 : E) _).measure_lt_top)
    simp_rw [rieszKernel_comm n α _ y, rieszKernel_def, ← hexp]
    exact TauCeti.setLIntegral_enorm_sub_rpow_le hκ0 hκ1 measurableSet_ball y
  · let K : ℝ≥0∞ := ENNReal.ofReal (2 ^ ((n : ℝ) - α)) *
      ∫⁻ y in {y : E | 1 < ‖y‖}, ‖y‖ₑ ^ (α - (n : ℝ)) ∂μ
    refine ((setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_).trans_eq
      (setLIntegral_const _ K)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfar) measure_ball_lt_top)
    have hxr : ‖x‖ < R := by simpa [mem_ball_zero_iff] using hx
    have hsub : Bᶜ ⊆ {y : E | 1 < ‖y‖} := fun y hy ↦
      (le_max_left 1 (2 * R)).trans_lt (by simpa [B, mem_closedBall_zero_iff] using hy)
    refine ((setLIntegral_mono' measurableSet_closedBall.compl fun y hy ↦ ?_).trans_eq
      (lintegral_const_mul' (ENNReal.ofReal (2 ^ ((n : ℝ) - α)))
        (fun y : E ↦ ‖y‖ₑ ^ (α - (n : ℝ))) ENNReal.ofReal_ne_top)).trans
      (mul_le_mul_right (lintegral_mono_set hsub) _)
    have hyM : max 1 (2 * R) < ‖y‖ := by simpa [B, mem_closedBall_zero_iff] using hy
    have hy_pos : 0 < ‖y‖ := (zero_lt_one.trans_le (le_max_left _ _)).trans hyM
    have hxy_half : ‖y‖ / 2 ≤ ‖x - y‖ := by
      have := norm_sub_rev x y ▸ norm_sub_norm_le y x; linarith [le_max_right (1 : ℝ) (2 * R)]
    have hxy_ne : x ≠ y := fun h_eq ↦ by rw [h_eq, sub_self, norm_zero] at hxy_half; linarith
    rw [rieszKernel_of_ne hxy_ne, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hy_pos,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal
      ((Real.rpow_le_rpow_of_nonpos (half_pos hy_pos) hxy_half
        (sub_nonpos.mpr hαn.le)).trans_eq ?_)
    rw [div_eq_mul_inv, Real.mul_rpow hy_pos.le (by norm_num), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), neg_sub, mul_comm]

private theorem lintegral_Ioc_stableSemigroupOp_eq {n : ℕ} {α T : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ)) (hT : 0 < T)
    {φ : C_c(EuclideanSpace ℝ (Fin n), ℝ)}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsRieszAdmissible n α μ) :
    ∫⁻ y, (∫⁻ r in Ioc 0 T, stableSemigroupOp n α r (fun z ↦ ENNReal.ofReal (φ z)) y) ∂μ =
      ENNReal.ofReal (rieszGreenConst n α) *
        ((∫⁻ z, ENNReal.ofReal (φ z) * rieszPotential n α μ z ∂volume) -
          (∫⁻ z, ENNReal.ofReal (φ z) *
            stableSemigroupOp n α T (rieszPotential n α μ) z ∂volume)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have := hμ.isLocallyFiniteMeasure
  let c : ℝ≥0∞ := ENNReal.ofReal (rieszGreenConst n α)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (rieszGreenConst_pos hα0 hα2 hαn)).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  let uφ : E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (φ z)
  have huφ : Measurable uφ := φ.continuous.measurable.ennreal_ofReal
  let A : ℝ≥0∞ := ∫⁻ z, uφ z * rieszPotential n α μ z ∂volume
  let B : ℝ≥0∞ := ∫⁻ z, uφ z * stableSemigroupOp n α T (rieszPotential n α μ) z ∂volume
  have hB_le_A : B ≤ A := lintegral_mono fun z ↦
    mul_le_mul_right (stableSemigroupOp_rieszPotential_le hα0 hα2 hαn T μ z) _
  have hA_top : A < ⊤ := lintegral_ofReal_mul_rieszPotential_lt_top hα0 hαn φ hμ
  have hB_top : B < ⊤ := hB_le_A.trans_lt hA_top
  have hmeas_ry : Measurable (fun p : ℝ × E ↦ stableSemigroupOp n α p.1 uφ p.2) := by
    have hm : Measurable (fun q : (ℝ × E) × E ↦
        ENNReal.ofReal (isotropicStableKernel n α q.1.1 q.1.2 q.2) * uφ q.2) :=
      (((measurable_isotropicStableKernel hα0 hα2).comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).ennreal_ofReal).mul
        (huφ.comp measurable_snd)
    exact hm.lintegral_prod_right'
  have htail_eq : ∀ t₀ : ℝ, 0 ≤ t₀ →
      ∫⁻ y, (∫⁻ r in Ioi t₀, stableSemigroupOp n α r uφ y) ∂μ =
        ∫⁻ z, uφ z *
          (∫⁻ y, (∫⁻ r in Ioi t₀, ENNReal.ofReal (isotropicStableKernel n α r z y)) ∂μ) ∂volume :=
    fun t₀ _ ↦ by
      have hinner : ∀ y : E, (∫⁻ r in Ioi t₀, stableSemigroupOp n α r uφ y) =
          ∫⁻ z, uφ z * (∫⁻ r in Ioi t₀, ENNReal.ofReal (isotropicStableKernel n α r z y)) ∂volume :=
        fun y ↦ by
          simp_rw [stableSemigroupOp_def]
          have hm_rz : Measurable (fun p : ℝ × E ↦
              ENNReal.ofReal (isotropicStableKernel n α p.1 y p.2) * uφ p.2) :=
            (((measurable_isotropicStableKernel hα0 hα2).comp
              (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).ennreal_ofReal).mul
              (huφ.comp measurable_snd)
          rw [lintegral_lintegral_swap hm_rz.aemeasurable]
          refine lintegral_congr fun z ↦ ?_
          simp_rw [isotropicStableKernel_symm α _ y z, mul_comm _ (uφ z)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp_rw [hinner]
      have hm_zy : Measurable (fun p : E × E ↦ uφ p.2 *
          ∫⁻ r in Ioi t₀, ENNReal.ofReal (isotropicStableKernel n α r p.2 p.1)) :=
        (huφ.comp measurable_snd).mul
          ((((measurable_isotropicStableKernel hα0 hα2).comp
            (measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk
              (measurable_fst.comp measurable_snd)))).ennreal_ofReal).lintegral_prod_left')
      have hswap := lintegral_lintegral_swap (μ := μ) (ν := (volume : Measure E))
        (f := fun y z ↦ uφ z * ∫⁻ r in Ioi t₀, ENNReal.ofReal (isotropicStableKernel n α r z y))
        hm_zy.aemeasurable
      rw [hswap]
      refine lintegral_congr fun z ↦ ?_
      exact lintegral_const_mul _ ((((measurable_isotropicStableKernel hα0 hα2).comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).ennreal_ofReal
        ).lintegral_prod_left')
  have hcA : c * A = ∫⁻ y, (∫⁻ r in Ioi (0 : ℝ), stableSemigroupOp n α r uφ y) ∂μ := by
    rw [htail_eq 0 le_rfl]; dsimp only [A]
    rw [← lintegral_const_mul' _ _ hctop]
    refine lintegral_congr fun z ↦ ?_
    rw [← mul_assoc, mul_comm c, mul_assoc, rieszPotential_def, ← lintegral_const_mul' _ _ hctop]
    congr 1
    exact lintegral_congr fun y ↦ (lintegral_isotropicStableKernel_Ioi_eq hα0 hα2 hαn z y).symm
  have hcB : c * B = ∫⁻ y, (∫⁻ r in Ioi T, stableSemigroupOp n α r uφ y) ∂μ := by
    rw [htail_eq T hT.le]; dsimp only [B]
    rw [← lintegral_const_mul' _ _ hctop]
    refine lintegral_congr fun z ↦ ?_
    rw [stableSemigroupOp_rieszPotential_eq_tail hα0 hα2 hαn hT μ z, ← mul_assoc, mul_comm c,
      mul_assoc, ← mul_assoc c, ENNReal.mul_inv_cancel hc0 hctop, one_mul]
  have hsplit : ∫⁻ y, (∫⁻ r in Ioi (0 : ℝ), stableSemigroupOp n α r uφ y) ∂μ =
      (∫⁻ y, (∫⁻ r in Ioc 0 T, stableSemigroupOp n α r uφ y) ∂μ) +
        (∫⁻ y, (∫⁻ r in Ioi T, stableSemigroupOp n α r uφ y) ∂μ) := by
    rw [← lintegral_add_left (hmeas_ry.lintegral_prod_left' (μ := volume.restrict (Ioc 0 T)))]
    refine lintegral_congr fun y ↦ ?_
    rw [← Ioc_union_Ioi_eq_Ioi hT.le, lintegral_union measurableSet_Ioi
      (Set.disjoint_left.mpr fun _ h1' h2' ↦ (not_lt.mpr (mem_Ioc.mp h1').2) (mem_Ioi.mp h2'))]
  rw [← hcA, ← hcB] at hsplit
  have hsub := congrArg (· - c * B) hsplit
  rw [ENNReal.add_sub_cancel_right (ENNReal.mul_lt_top hctop.lt_top hB_top).ne,
    ← ENNReal.mul_sub (fun _ _ ↦ hctop)] at hsub
  exact hsub.symm

private noncomputable def scaledSemigroupReal (n : ℕ) (α r : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ v, isotropicStableKernel n α 1 0 v * φ (y + r ^ (1 / α) • v) ∂volume

private theorem integrable_scaledSemigroupReal_integrand {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (φ : C_c(EuclideanSpace ℝ (Fin n), ℝ))
    (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun v ↦ isotropicStableKernel n α 1 0 v * φ (y + r ^ (1 / α) • v)) volume := by
  refine ((integrable_isotropicStableKernel hα0 hα2 one_pos 0).mul_const
    ‖φ.toBoundedContinuousFunction‖).mono'
    (((measurable_isotropicStableKernel_right hα0 hα2 1 0).mul
      (φ.continuous.measurable.comp (measurable_const.add (measurable_const_smul _)))
      ).aestronglyMeasurable) (ae_of_all _ fun v ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (isotropicStableKernel_nonneg α 1 0 v)]
  exact mul_le_mul_of_nonneg_left (φ.toBoundedContinuousFunction.norm_coe_le_norm _)
    (isotropicStableKernel_nonneg α 1 0 v)

private theorem scaledSemigroupReal_nonneg {n : ℕ} {α r : ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ∀ x, 0 ≤ φ x) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ scaledSemigroupReal n α r φ y :=
  integral_nonneg fun v ↦ mul_nonneg (isotropicStableKernel_nonneg α 1 0 v) (hφ _)

private theorem scaledSemigroupReal_le_norm {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (φ : C_c(EuclideanSpace ℝ (Fin n), ℝ)) (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    |scaledSemigroupReal n α r φ y| ≤ ‖φ.toBoundedContinuousFunction‖ := by
  let M := ‖φ.toBoundedContinuousFunction‖
  refine ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
    (integral_mono (integrable_scaledSemigroupReal_integrand hα0 hα2 φ r y).norm
      ((integrable_isotropicStableKernel hα0 hα2 one_pos 0).mul_const M) fun v ↦ ?_)).trans_eq
    (by rw [integral_mul_const, integral_isotropicStableKernel_eq_one hα0 hα2 one_pos 0, one_mul])
  rw [norm_mul, Real.norm_of_nonneg (isotropicStableKernel_nonneg α 1 0 v)]
  exact mul_le_mul_of_nonneg_left (φ.toBoundedContinuousFunction.norm_coe_le_norm _)
    (isotropicStableKernel_nonneg α 1 0 v)

private theorem measurable_scaledSemigroupReal {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (φ : C_c(EuclideanSpace ℝ (Fin n), ℝ)) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ scaledSemigroupReal n α p.1 φ p.2) :=
  (((measurable_isotropicStableKernel_right hα0 hα2 1 0).comp measurable_snd).mul
    (φ.continuous.measurable.comp ((measurable_snd.comp measurable_fst).add
      (((measurable_id.pow_const (1 / α)).comp (measurable_fst.comp measurable_fst)).smul
        measurable_snd)))).stronglyMeasurable.integral_prod_right.measurable

private theorem integrableOn_Ioc_scaledSemigroupReal {n : ℕ} {α h : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (φ : C_c(EuclideanSpace ℝ (Fin n), ℝ))
    (y : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn (fun r ↦ scaledSemigroupReal n α r φ y) (Ioc 0 h) volume :=
  (integrableOn_const (hs := measure_Ioc_lt_top.ne)
    (C := ‖φ.toBoundedContinuousFunction‖)).mono'
    ((measurable_scaledSemigroupReal hα0 hα2 φ).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun r ↦ Real.norm_eq_abs _ ▸ scaledSemigroupReal_le_norm hα0 hα2 φ r y)

private noncomputable def semigroupTestAvg (n : ℕ) (α h : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  h⁻¹ * ∫ r in Ioc 0 h, scaledSemigroupReal n α r φ y ∂volume

private theorem continuous_semigroupTestAvg {n : ℕ} {α h : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (φ : C_c(EuclideanSpace ℝ (Fin n), ℝ)) : Continuous (semigroupTestAvg n α h φ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let M := ‖φ.toBoundedContinuousFunction‖
  have hcont_r : ∀ r : ℝ, Continuous (scaledSemigroupReal n α r φ) := fun r ↦ by
    rw [continuous_iff_continuousAt]; intro y₀
    exact continuousAt_of_dominated
      (F := fun y v ↦ isotropicStableKernel n α 1 0 v * φ (y + r ^ (1 / α) • v))
      (Eventually.of_forall fun z ↦
        (integrable_scaledSemigroupReal_integrand hα0 hα2 φ r z).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ae_of_all _ fun v ↦ by
        rw [norm_mul, Real.norm_of_nonneg (isotropicStableKernel_nonneg α 1 0 v)]
        exact mul_le_mul_of_nonneg_left (φ.toBoundedContinuousFunction.norm_coe_le_norm _)
          (isotropicStableKernel_nonneg α 1 0 v))
      ((integrable_isotropicStableKernel hα0 hα2 one_pos 0).mul_const M)
      (ae_of_all _ fun v ↦ ((φ.continuous.continuousAt.comp
        (continuousAt_id.add continuousAt_const)).const_mul _))
  unfold semigroupTestAvg; refine continuous_const.mul ?_
  rw [continuous_iff_continuousAt]; intro y₀
  exact continuousAt_of_dominated
    (F := fun y r ↦ scaledSemigroupReal n α r φ y)
    (Eventually.of_forall fun z ↦
      (integrableOn_Ioc_scaledSemigroupReal hα0 hα2 φ z).aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ ae_of_all _ fun r ↦
      Real.norm_eq_abs _ ▸ scaledSemigroupReal_le_norm hα0 hα2 φ r z)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (ae_of_all _ fun r ↦ (hcont_r r).continuousAt)

private theorem ofReal_semigroupTestAvg_eq {n : ℕ} {α h : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hh : 0 < h)
    {φ : C_c(EuclideanSpace ℝ (Fin n), ℝ)} (hφ_nn : ∀ x, 0 ≤ φ x)
    (y : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal (semigroupTestAvg n α h φ y) =
      (ENNReal.ofReal h)⁻¹ *
        ∫⁻ r in Ioc 0 h, stableSemigroupOp n α r (fun z ↦ ENNReal.ofReal (φ z)) y := by
  rw [semigroupTestAvg, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hh,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioc_scaledSemigroupReal hα0 hα2 φ y)
      (ae_of_all _ fun r ↦ scaledSemigroupReal_nonneg hφ_nn y)]
  congr 1; refine setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
  have hsc := stableSemigroupOp_eq_lintegral_scale hα0 hα2 hr.1
    (u := fun z ↦ ENNReal.ofReal (φ z)) φ.continuous.measurable.ennreal_ofReal y
  rw [scaledSemigroupReal, ofReal_integral_eq_lintegral_ofReal
      (integrable_scaledSemigroupReal_integrand hα0 hα2 φ r y)
      (ae_of_all _ fun v ↦ mul_nonneg (isotropicStableKernel_nonneg α 1 0 v) (hφ_nn _)),
    hsc]
  exact lintegral_congr fun v ↦ ENNReal.ofReal_mul (isotropicStableKernel_nonneg α 1 0 v)

private theorem exists_semigroupTestAvg_bounds {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {φ : C_c(EuclideanSpace ℝ (Fin n), ℝ)} (hφ_nn : ∀ x, 0 ≤ φ x) :
    ∃ (R₀ C₀ : ℝ) (err : ℝ → ℝ), 1 ≤ R₀ ∧ 0 ≤ C₀ ∧
      tsupport φ ⊆ closedBall 0 R₀ ∧ Tendsto err (𝓝[>] 0) (𝓝 0) ∧
      ∀ {h : ℝ}, 0 < h → 0 ≤ err h ∧ (∀ y, 0 ≤ semigroupTestAvg n α h φ y) ∧
        (∀ y, |semigroupTestAvg n α h φ y - φ y| ≤ err h) ∧
        (∀ y ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀,
          semigroupTestAvg n α h φ y ≤ C₀ * h * (1 + ‖y‖) ^ (-(n : ℝ) - α)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let M : ℝ := ‖φ.toBoundedContinuousFunction‖
  obtain ⟨M₀, hM₀_1, hsupp⟩ : ∃ M₀ ≥ 1, tsupport φ ⊆ closedBall (0 : E) M₀ := by
    obtain ⟨r, hr⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : E)
    exact ⟨max 1 r, le_max_left _ _, hr.trans (closedBall_subset_closedBall (le_max_right _ _))⟩
  obtain ⟨Ck, hCk_pos, hCk_bd⟩ := exists_isotropicStableKernel_offDiag_le_time_mul_rpow n hα0 hα2
  let R₀ : ℝ := 2 * M₀
  let C₀ : ℝ := Ck * 4 ^ ((n : ℝ) + α) * M * volume.real (closedBall (0 : E) M₀)
  let err : ℝ → ℝ := fun h ↦ sSup (Set.range fun y : E ↦ |semigroupTestAvg n α h φ y - φ y|)
  have herr_nn : ∀ h : ℝ, 0 ≤ err h := fun _ ↦
    Real.sSup_nonneg (by rintro _ ⟨y, rfl⟩; exact abs_nonneg _)
  refine ⟨R₀, C₀, err, by dsimp only [R₀]; linarith, by dsimp only [C₀]; positivity,
    hsupp.trans (closedBall_subset_closedBall (by dsimp only [R₀]; linarith)), ?_, ?_⟩
  · rw [Metric.tendsto_nhds]; intro ε hε
    let M₁ : ℝ := M + 1
    have hM₁_pos : 0 < M₁ := by positivity
    have htail_lim : Tendsto (fun k : ℕ ↦
        ∫ v in (closedBall (0 : E) k)ᶜ, isotropicStableKernel n α 1 0 v ∂volume) atTop (𝓝 0) := by
      have h0 : ∫ _v : E, (0 : ℝ) ∂volume = 0 := integral_zero _ _
      have ht := tendsto_integral_of_dominated_convergence
        (F := fun k : ℕ ↦ (closedBall (0 : E) (k : ℝ))ᶜ.indicator (isotropicStableKernel n α 1 0))
        (f := fun _ ↦ (0 : ℝ)) (isotropicStableKernel n α 1 0)
        (fun k ↦ ((measurable_isotropicStableKernel_right hα0 hα2 1 0).indicator
          (measurableSet_closedBall (x := (0 : E)) (ε := (k : ℝ))).compl).aestronglyMeasurable)
        (integrable_isotropicStableKernel hα0 hα2 one_pos (0 : E))
        (fun k ↦ ae_of_all _ fun v ↦ by
          by_cases hv : v ∈ (closedBall (0 : E) (k : ℝ))ᶜ
          · rw [indicator_of_mem hv, Real.norm_of_nonneg (isotropicStableKernel_nonneg α 1 0 v)]
          · rw [indicator_of_notMem hv, norm_zero]
            exact isotropicStableKernel_nonneg α 1 0 v)
        (ae_of_all _ fun v ↦ tendsto_const_nhds.congr' (by
          filter_upwards [Ici_mem_atTop ⌈‖v‖⌉₊] with k hk
          have hv : v ∈ closedBall (0 : E) (k : ℝ) := by
            rw [mem_closedBall_zero_iff]; exact (Nat.le_ceil ‖v‖).trans (Nat.cast_le.mpr hk)
          simp [hv]))
      rw [h0] at ht
      simpa only [← integral_indicator measurableSet_closedBall.compl] using ht
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htail_lim (ε / (8 * M₁)) (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
      (φ.hasCompactSupport.uniformContinuous_of_continuous φ.continuous) (ε / 4) (by positivity)
    have hpow_lim : Tendsto (fun h : ℝ ↦ h ^ (1 / α) * ((K : ℝ) + 1)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun h : ℝ ↦ h ^ (1 / α) * ((K : ℝ) + 1)) :=
        (continuous_id.rpow_const (fun _ ↦ Or.inr (by positivity))).mul continuous_const
      have h0 : (0 : ℝ) ^ (1 / α) * ((K : ℝ) + 1) = 0 := by
        rw [Real.zero_rpow (by positivity), zero_mul]
      have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [h0] at hlim
    filter_upwards [self_mem_nhdsWithin, (Metric.tendsto_nhds.mp hpow_lim δ hδ_pos)]
      with h (hh : 0 < h) hhδ
    rw [Real.dist_0_eq_abs] at hhδ ⊢
    have hh_bound : h ^ (1 / α) * ((K : ℝ) + 1) < δ :=
      (le_abs_self _).trans_lt (by simpa [dist_zero_right] using hhδ)
    have hpt_y : ∀ y : E, |semigroupTestAvg n α h φ y - φ y| ≤ ε / 2 := fun y ↦ by
      have hint_p := integrable_isotropicStableKernel hα0 hα2 one_pos (0 : E)
      have hg_err : ∀ r ∈ Ioc 0 h, |scaledSemigroupReal n α r φ y - φ y| ≤ ε / 2 := fun r hr ↦ by
        have hconst_y : φ y = ∫ v : E, isotropicStableKernel n α 1 0 v * φ y ∂volume := by
          rw [integral_mul_const, integral_isotropicStableKernel_eq_one hα0 hα2 one_pos 0, one_mul]
        rw [scaledSemigroupReal, hconst_y,
          ← integral_sub (integrable_scaledSemigroupReal_integrand hα0 hα2 φ r y)
            (hint_p.mul_const (φ y))]
        have hint_abs : Integrable (fun v : E ↦ isotropicStableKernel n α 1 0 v *
            |φ (y + r ^ (1 / α) • v) - φ y|) volume := by
          refine (hint_p.mul_const (2 * M₁)).mono'
            (((measurable_isotropicStableKernel_right hα0 hα2 1 0).mul
              (((φ.continuous.measurable.comp (measurable_const.add (measurable_const_smul _))).sub
                measurable_const).norm)).aestronglyMeasurable) (ae_of_all _ fun v ↦ ?_)
          rw [Real.norm_of_nonneg
            (mul_nonneg (isotropicStableKernel_nonneg α 1 0 v) (abs_nonneg _))]
          refine mul_le_mul_of_nonneg_left ?_ (isotropicStableKernel_nonneg α 1 0 v)
          have h1 : |φ (y + r ^ (1 / α) • v)| ≤ M := by
            simpa [Real.norm_eq_abs] using
              φ.toBoundedContinuousFunction.norm_coe_le_norm (y + r ^ (1 / α) • v)
          have h2 : |φ y| ≤ M := by
            simpa [Real.norm_eq_abs] using φ.toBoundedContinuousFunction.norm_coe_le_norm y
          have htri := abs_sub (φ (y + r ^ (1 / α) • v)) (φ y)
          exact htri.trans (by dsimp only [M₁]; linarith)
        refine ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
          (integral_mono ((integrable_scaledSemigroupReal_integrand hα0 hα2 φ r y).sub
            (hint_p.mul_const (φ y))).norm hint_abs fun v ↦ ?_)).trans ?_
        · change |isotropicStableKernel n α 1 0 v * φ (y + r ^ (1 / α) • v) -
              isotropicStableKernel n α 1 0 v * φ y| ≤
            isotropicStableKernel n α 1 0 v * |φ (y + r ^ (1 / α) • v) - φ y|
          rw [← mul_sub, abs_mul, abs_of_nonneg (isotropicStableKernel_nonneg α 1 0 v)]
        rw [← integral_add_compl (s := closedBall (0 : E) K) measurableSet_closedBall hint_abs]
        have hnear : ∫ v in closedBall (0 : E) K,
            isotropicStableKernel n α 1 0 v * |φ (y + r ^ (1 / α) • v) - φ y| ∂volume ≤ ε / 4 := by
          refine (setIntegral_mono_on hint_abs.integrableOn (hint_p.mul_const (ε / 4)).integrableOn
            measurableSet_closedBall fun v hv ↦ mul_le_mul_of_nonneg_left ?_
              (isotropicStableKernel_nonneg α 1 0 v)).trans
            ((setIntegral_le_integral (hint_p.mul_const _) (ae_of_all _ fun v ↦
              mul_nonneg (isotropicStableKernel_nonneg α 1 0 v) (by positivity))).trans_eq
              (by rw [integral_mul_const, integral_isotropicStableKernel_eq_one hα0 hα2 one_pos 0,
                one_mul]))
          have hvK : ‖v‖ ≤ K := by simpa [mem_closedBall_zero_iff] using hv
          refine (hδ ?_).le
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (Real.rpow_pos_of_pos hr.1 _)]
          exact (mul_le_mul (Real.rpow_le_rpow hr.1.le hr.2 (by positivity)) (by linarith)
            (norm_nonneg v) (by positivity)).trans_lt hh_bound
        have hfar : ∫ v in (closedBall (0 : E) K)ᶜ,
            isotropicStableKernel n α 1 0 v * |φ (y + r ^ (1 / α) • v) - φ y| ∂volume ≤ ε / 4 := by
          have hK_le := hK K le_rfl
          rw [Real.dist_0_eq_abs, abs_of_nonneg (setIntegral_nonneg
            measurableSet_closedBall.compl fun v _ ↦ isotropicStableKernel_nonneg α 1 0 v)] at hK_le
          refine (setIntegral_mono_on hint_abs.integrableOn (hint_p.mul_const (2 * M₁)).integrableOn
            measurableSet_closedBall.compl fun v _ ↦ mul_le_mul_of_nonneg_left (by
              have h1 : |φ (y + r ^ (1 / α) • v)| ≤ M := by
                simpa [Real.norm_eq_abs] using
                  φ.toBoundedContinuousFunction.norm_coe_le_norm (y + r ^ (1 / α) • v)
              have h2 : |φ y| ≤ M := by
                simpa [Real.norm_eq_abs] using φ.toBoundedContinuousFunction.norm_coe_le_norm y
              have htri := abs_sub (φ (y + r ^ (1 / α) • v)) (φ y)
              exact htri.trans (by dsimp only [M₁]; linarith))
            (isotropicStableKernel_nonneg α 1 0 v)).trans ?_
          rw [integral_mul_const]
          have hfar' : (∫ v in (closedBall (0 : E) K)ᶜ, isotropicStableKernel n α 1 0 v) *
              (2 * M₁) ≤ (ε / (8 * M₁)) * (2 * M₁) :=
            mul_le_mul_of_nonneg_right hK_le.le (by positivity)
          have hqtr : (ε / (8 * M₁)) * (2 * M₁) = ε / 4 := by
            field_simp [hM₁_pos.ne']; ring
          rw [hqtr] at hfar'
          exact hfar'
        linarith
      have hphi_avg : φ y = h⁻¹ * ∫ _r in Ioc 0 h, φ y ∂volume := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hh.le, sub_zero, smul_eq_mul,
          inv_mul_cancel_left₀ hh.ne']
      rw [semigroupTestAvg, hphi_avg, ← mul_sub,
        ← integral_sub (integrableOn_Ioc_scaledSemigroupReal hα0 hα2 φ y)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
        abs_mul, abs_of_pos (inv_pos.mpr hh)]
      refine (mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        ).trans (setIntegral_mono_on ((integrableOn_Ioc_scaledSemigroupReal hα0 hα2 φ y).sub
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))).norm
          (integrableOn_const (C := ε / 2) (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
          fun r hr ↦ by simpa [Real.norm_eq_abs] using hg_err r hr)) (by positivity)).trans_eq ?_
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hh.le, sub_zero, smul_eq_mul,
        inv_mul_cancel_left₀ hh.ne']
    have herr_le : err h ≤ ε / 2 :=
      csSup_le (Set.range_nonempty _) (by rintro _ ⟨y, rfl⟩; exact hpt_y y)
    rw [abs_of_nonneg (herr_nn h)]; linarith
  · intro h hh
    refine ⟨herr_nn h, fun y ↦ mul_nonneg (by positivity)
      (integral_nonneg fun r ↦ scaledSemigroupReal_nonneg hφ_nn y), fun y ↦ ?_, fun y hy ↦ ?_⟩
    · refine le_csSup ⟨2 * M, ?_⟩ ⟨y, rfl⟩
      rintro _ ⟨w, rfl⟩
      have h1 : |semigroupTestAvg n α h φ w| ≤ M := by
        rw [semigroupTestAvg, abs_mul, abs_of_pos (inv_pos.mpr hh)]
        refine (mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
          ).trans (setIntegral_mono_on (integrableOn_Ioc_scaledSemigroupReal hα0 hα2 φ w).norm
            (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
            fun r _ ↦ Real.norm_eq_abs _ ▸ scaledSemigroupReal_le_norm hα0 hα2 φ r w))
          (by positivity)).trans_eq ?_
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hh.le, sub_zero, smul_eq_mul,
          inv_mul_cancel_left₀ hh.ne']
      have h2 : |φ w| ≤ M := by
        simpa [Real.norm_eq_abs] using φ.toBoundedContinuousFunction.norm_coe_le_norm w
      exact (abs_sub (semigroupTestAvg n α h φ w) (φ w)).trans (by linarith)
    · have hyR : 2 * M₀ < ‖y‖ := by simpa [R₀, mem_closedBall_zero_iff] using hy
      have hpt_r : ∀ r ∈ Ioc 0 h,
          stableSemigroupOp n α r (fun z ↦ ENNReal.ofReal (φ z)) y ≤
            ENNReal.ofReal (C₀ * h * (1 + ‖y‖) ^ (-(n : ℝ) - α)) := fun r hr ↦ by
        rw [stableSemigroupOp_def]
        have hsupp_ind : ∀ z : E,
            ENNReal.ofReal (isotropicStableKernel n α r y z) * ENNReal.ofReal (φ z) ≤
              (closedBall (0 : E) M₀).indicator (fun _ ↦ ENNReal.ofReal
                (Ck * h * 4 ^ ((n : ℝ) + α) * M * (1 + ‖y‖) ^ (-(n : ℝ) - α))) z := fun z ↦ by
          by_cases hz : z ∈ closedBall (0 : E) M₀
          · rw [indicator_of_mem hz, ← ENNReal.ofReal_mul (isotropicStableKernel_nonneg α r y z)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hzM : ‖z‖ ≤ M₀ := by simpa [mem_closedBall_zero_iff] using hz
            have hyz_lb : (1 + ‖y‖) / 4 ≤ ‖y - z‖ := by
              have := norm_sub_norm_le y z; linarith
            have hyz_ne : y ≠ z := fun heq ↦ by
              rw [heq, sub_self, norm_zero] at hyz_lb; linarith [norm_nonneg z]
            have hker' : isotropicStableKernel n α r y z ≤
                Ck * h * 4 ^ ((n : ℝ) + α) * (1 + ‖y‖) ^ (-(n : ℝ) - α) := by
              refine ((hCk_bd hr.1 hyz_ne).trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos (by positivity) hyz_lb
                  (show -(n : ℝ) - α ≤ 0 by linarith))
                (mul_nonneg hCk_pos.le hr.1.le))).trans ?_
              rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num),
                Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
                show -(-(n : ℝ) - α) = (n : ℝ) + α by ring]
              have hr_le : Ck * r ≤ Ck * h := mul_le_mul_of_nonneg_left hr.2 hCk_pos.le
              have hpow_nn : 0 ≤ (1 + ‖y‖) ^ (-(n : ℝ) - α) * 4 ^ ((n : ℝ) + α) := by positivity
              calc Ck * r * ((1 + ‖y‖) ^ (-(n : ℝ) - α) * 4 ^ ((n : ℝ) + α))
                  ≤ Ck * h * ((1 + ‖y‖) ^ (-(n : ℝ) - α) * 4 ^ ((n : ℝ) + α)) :=
                    mul_le_mul_of_nonneg_right hr_le hpow_nn
                _ = Ck * h * 4 ^ ((n : ℝ) + α) * (1 + ‖y‖) ^ (-(n : ℝ) - α) := by ring
            exact (mul_le_mul hker'
              ((le_abs_self _).trans (φ.toBoundedContinuousFunction.norm_coe_le_norm z))
              (hφ_nn z) (by positivity)).trans_eq (by ring)
          · have h0 : φ z = 0 := by by_contra hne; exact hz (hsupp (subset_tsupport φ hne))
            simp [h0, hz]
        have hind_eq : ∫⁻ z : E, (closedBall (0 : E) M₀).indicator (fun _ ↦ ENNReal.ofReal
            (Ck * h * 4 ^ ((n : ℝ) + α) * M * (1 + ‖y‖) ^ (-(n : ℝ) - α))) z ∂volume =
            ENNReal.ofReal (C₀ * h * (1 + ‖y‖) ^ (-(n : ℝ) - α)) := by
          rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
          have hvol_top : volume (closedBall (0 : E) M₀) ≠ ⊤ :=
            (measure_closedBall_lt_top (x := (0 : E)) (r := M₀)).ne
          rw [← ENNReal.ofReal_toReal hvol_top, ← ENNReal.ofReal_mul (by positivity)]
          dsimp only [C₀, Measure.real]; congr 1; ring
        exact (lintegral_mono hsupp_ind).trans_eq hind_eq
      refine (ENNReal.ofReal_le_ofReal_iff (by dsimp only [C₀]; positivity)).mp ?_
      rw [ofReal_semigroupTestAvg_eq hα0 hα2 hh hφ_nn y]
      refine (mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc hpt_r) _).trans_eq ?_
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm _ (ENNReal.ofReal h),
        ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hh).ne'
          ENNReal.ofReal_ne_top, one_mul]

private theorem abs_integral_semigroupTestAvg_sub_le {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {φ : C_c(EuclideanSpace ℝ (Fin n), ℝ)} (hφ_nn : ∀ x, 0 ≤ φ x) :
    ∃ (R₀ C₀ : ℝ) (err : ℝ → ℝ), 1 ≤ R₀ ∧ 0 ≤ C₀ ∧ Tendsto err (𝓝[>] 0) (𝓝 0) ∧
      ∀ {h : ℝ}, 0 < h → 0 ≤ err h ∧ ∀ {μ : Measure (EuclideanSpace ℝ (Fin n))},
        IsRieszAdmissible n α μ →
        |(∫⁻ y, ENNReal.ofReal (semigroupTestAvg n α h φ y) ∂μ).toReal - ∫ y, φ y ∂μ| ≤
          err h * μ.real (closedBall 0 R₀) +
            C₀ * h * (∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (α - (n : ℝ))) ∂μ).toReal := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨R₀, C₀, err, hR₀, hC₀, hsupp, herr_lim, happrox⟩ :=
    exists_semigroupTestAvg_bounds hα0 hα2 hφ_nn
  refine ⟨R₀, C₀, err, hR₀, hC₀, herr_lim, fun {h} hh ↦ ⟨(happrox hh).1, fun {μ} hμ ↦ ?_⟩⟩
  have := hμ.isLocallyFiniteMeasure
  obtain ⟨herr_nn, hnn, hnear, hfar0⟩ := happrox hh
  have hfar_w : ∀ y ∉ closedBall (0 : E) R₀,
      semigroupTestAvg n α h φ y ≤ C₀ * h * (1 + ‖y‖) ^ (α - (n : ℝ)) := fun y hy ↦
    (hfar0 y hy).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg y]) (by linarith))
      (by positivity))
  have hint_w : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (α - (n : ℝ))) μ := by
    refine ⟨((continuous_const.add continuous_norm).measurable.pow_const _
      ).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine (lintegral_mono fun y ↦ ?_).trans_lt (lintegral_one_add_norm_rpow_lt_top hα0 hαn hμ)
    rw [Real.eNorm_eq_ofReal (by positivity)]
  have havg_meas : Measurable (semigroupTestAvg n α h φ) :=
    (continuous_semigroupTestAvg hα0 hα2 φ).measurable
  have havg_int : Integrable (semigroupTestAvg n α h φ) μ := by
    rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : E) R₀)]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_const (hs := (isCompact_closedBall (0 : E) R₀).measure_lt_top.ne)
        (C := err h + ‖φ.toBoundedContinuousFunction‖)).mono' havg_meas.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_closedBall fun y _ ↦ ?_)
      rw [Real.norm_of_nonneg (hnn y)]
      have h1 := hnear y
      have h2 : |φ y| ≤ ‖φ.toBoundedContinuousFunction‖ := by
        simpa [Real.norm_eq_abs] using φ.toBoundedContinuousFunction.norm_coe_le_norm y
      have := sub_le_iff_le_add.mp ((le_abs_self _).trans h1)
      linarith [abs_of_nonneg (hφ_nn y)]
    · refine (hint_w.const_mul (C₀ * h)).integrableOn.mono' havg_meas.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_closedBall.compl fun y hy ↦ ?_)
      rw [Real.norm_of_nonneg (hnn y)]; exact hfar_w y hy
  have hφ_int : Integrable φ μ := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  rw [← ofReal_integral_eq_lintegral_ofReal havg_int (ae_of_all _ hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn), ← integral_sub havg_int hφ_int]
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
  have h1 : ∫ y in closedBall (0 : E) R₀, ‖semigroupTestAvg n α h φ y - φ y‖ ∂μ ≤
      err h * μ.real (closedBall 0 R₀) := by
    refine (setIntegral_mono_on (havg_int.sub hφ_int).norm.integrableOn
      (integrableOn_const (hs := (isCompact_closedBall (0 : E) R₀).measure_lt_top.ne))
      measurableSet_closedBall fun y _ ↦ Real.norm_eq_abs _ ▸ hnear y).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h2 : ∫ y in (closedBall (0 : E) R₀)ᶜ, ‖semigroupTestAvg n α h φ y - φ y‖ ∂μ ≤
      C₀ * h * (∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (α - (n : ℝ))) ∂μ).toReal := by
    refine (setIntegral_mono_on (havg_int.sub hφ_int).norm.integrableOn
      (hint_w.const_mul (C₀ * h)).integrableOn measurableSet_closedBall.compl fun y hy ↦ ?_).trans
      ((setIntegral_le_integral (hint_w.const_mul (C₀ * h))
        (ae_of_all _ fun y ↦ by positivity)).trans_eq ?_)
    · have hφ0 : φ y = 0 := by by_contra hne; exact hy (hsupp (subset_tsupport φ hne))
      change ‖semigroupTestAvg n α h φ y - φ y‖ ≤ C₀ * h * (1 + ‖y‖) ^ (α - (n : ℝ))
      rw [hφ0, sub_zero, Real.norm_of_nonneg (hnn y)]; exact hfar_w y hy
    · rw [integral_const_mul, ← ofReal_integral_eq_lintegral_ofReal hint_w
        (ae_of_all _ fun y ↦ by positivity),
        ENNReal.toReal_ofReal (integral_nonneg fun y ↦ by positivity)]
  have hsplit : ∫ y in closedBall (0 : E) R₀, ‖semigroupTestAvg n α h φ y - φ y‖ ∂μ +
      ∫ y in (closedBall (0 : E) R₀)ᶜ, ‖semigroupTestAvg n α h φ y - φ y‖ ∂μ =
      ∫ y : E, ‖(semigroupTestAvg n α h φ - ⇑φ) y‖ ∂μ :=
    integral_add_compl measurableSet_closedBall (havg_int.sub hφ_int).norm
  change ∫ y : E, ‖(semigroupTestAvg n α h φ - ⇑φ) y‖ ∂μ ≤ _
  rw [← hsplit]; exact add_le_add h1 h2

/-- **Uniqueness of Riesz potentials on $\mathfrak{M}^+$ (a.e. form)**: if $\mu_1, \mu_2 \in
\mathfrak{M}^+$ satisfy $\kappa_\alpha \mu_1 = \kappa_\alpha \mu_2$ Lebesgue-a.e. on
$\mathbb{R}^n$ ($0 < \alpha \le 2$, $\alpha < n$), then $\mu_1 = \mu_2$. -/
theorem eq_of_rieszPotential_ae_eq {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ₁ : IsRieszAdmissible n α μ₁) (hμ₂ : IsRieszAdmissible n α μ₂)
    (hae : ∀ᵐ z ∂volume, rieszPotential n α μ₁ z = rieszPotential n α μ₂ z) :
    μ₁ = μ₂ := by
  let E := EuclideanSpace ℝ (Fin n)
  have := hμ₁.isLocallyFiniteMeasure; have := hμ₂.isLocallyFiniteMeasure
  have hnonneg_eq : ∀ φ : C_c(E, ℝ), (∀ x, 0 ≤ φ x) → ∫ y, φ y ∂μ₁ = ∫ y, φ y ∂μ₂ :=
    fun φ hφ_nn ↦ by
      obtain ⟨R₀, C₀, err, _, _, herr_lim, hbd⟩ :=
        abs_integral_semigroupTestAvg_sub_le hα0 hα2 hαn hφ_nn
      have hlim_μ : ∀ {μ : Measure E}, IsRieszAdmissible n α μ →
          Tendsto (fun h : ℝ ↦ (∫⁻ y, ENNReal.ofReal (semigroupTestAvg n α h φ y) ∂μ).toReal)
            (𝓝[>] 0) (𝓝 (∫ y, φ y ∂μ)) := fun {μ} hμ ↦ by
        have := hμ.isLocallyFiniteMeasure
        have hrhs : Tendsto (fun h : ℝ ↦ err h * μ.real (closedBall 0 R₀) +
            C₀ * h * (∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (α - (n : ℝ))) ∂μ).toReal)
            (𝓝[>] 0) (𝓝 0) := by
          simpa using (herr_lim.mul_const (μ.real (closedBall 0 R₀))).add
            (((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
              |>.const_mul C₀).mul_const _)
        rw [← sub_zero (∫ y, φ y ∂μ)]
        refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs)
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        simpa [Real.norm_eq_abs] using (hbd hh).2 hμ
      have heq_h : ∀ h : ℝ, 0 < h →
          (∫⁻ y, ENNReal.ofReal (semigroupTestAvg n α h φ y) ∂μ₁).toReal =
            (∫⁻ y, ENNReal.ofReal (semigroupTestAvg n α h φ y) ∂μ₂).toReal := fun h hh ↦ by
        congr 1; simp_rw [ofReal_semigroupTestAvg_eq hα0 hα2 hh hφ_nn]
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hh).ne'),
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hh).ne'),
          lintegral_Ioc_stableSemigroupOp_eq hα0 hα2 hαn hh hμ₁,
          lintegral_Ioc_stableSemigroupOp_eq hα0 hα2 hαn hh hμ₂]
        have hP_eq : ∀ z : E, stableSemigroupOp n α h (rieszPotential n α μ₁) z =
            stableSemigroupOp n α h (rieszPotential n α μ₂) z := fun z ↦
          lintegral_congr_ae (hae.mono fun w hw ↦ by dsimp only; rw [hw])
        have hpot_eq : (∫⁻ z : E, ENNReal.ofReal (φ z) * rieszPotential n α μ₁ z ∂volume) =
            ∫⁻ z : E, ENNReal.ofReal (φ z) * rieszPotential n α μ₂ z ∂volume :=
          lintegral_congr_ae (hae.mono fun z hz ↦ by dsimp only; rw [hz])
        congr 2; rw [hpot_eq]; congr 2; ext z; rw [hP_eq z]
      exact tendsto_nhds_unique (hlim_μ hμ₁)
        ((hlim_μ hμ₂).congr' (by
          filter_upwards [self_mem_nhdsWithin] with h hh; exact (heq_h h hh).symm))
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  let fpos : C_c(E, ℝ) :=
    ⟨⟨fun x ↦ max (f x) 0, f.continuous.max continuous_const⟩,
      HasCompactSupport.mono' f.hasCompactSupport (fun x hx ↦ subset_tsupport f fun h0 ↦ by
        simp [h0] at hx)⟩
  let fneg : C_c(E, ℝ) :=
    ⟨⟨fun x ↦ max (-f x) 0, f.continuous.neg.max continuous_const⟩,
      HasCompactSupport.mono' f.hasCompactSupport (fun x hx ↦ subset_tsupport f fun h0 ↦ by
        simp [h0] at hx)⟩
  have hdecomp : ∀ x : E, f x = fpos x - fneg x := fun x ↦ by
    change f x = max (f x) 0 - max (-f x) 0; cases le_total 0 (f x) <;> simp [*]
  have hint1p := fpos.continuous.integrable_of_hasCompactSupport (μ := μ₁) fpos.hasCompactSupport
  have hint1n := fneg.continuous.integrable_of_hasCompactSupport (μ := μ₁) fneg.hasCompactSupport
  have hint2p := fpos.continuous.integrable_of_hasCompactSupport (μ := μ₂) fpos.hasCompactSupport
  have hint2n := fneg.continuous.integrable_of_hasCompactSupport (μ := μ₂) fneg.hasCompactSupport
  calc ∫ x, f x ∂μ₁ = ∫ x, (fpos x - fneg x) ∂μ₁ := by simp_rw [hdecomp]
    _ = ∫ x, fpos x ∂μ₁ - ∫ x, fneg x ∂μ₁ := integral_sub hint1p hint1n
    _ = ∫ x, fpos x ∂μ₂ - ∫ x, fneg x ∂μ₂ := by
        rw [hnonneg_eq fpos (fun x ↦ le_max_right _ _), hnonneg_eq fneg (fun x ↦ le_max_right _ _)]
    _ = ∫ x, (fpos x - fneg x) ∂μ₂ := (integral_sub hint2p hint2n).symm
    _ = ∫ x, f x ∂μ₂ := by simp_rw [← hdecomp]

/-- **Uniqueness of Riesz potentials on $\mathfrak{M}^+$**: if $\mu_1, \mu_2 \in \mathfrak{M}^+$
satisfy $\kappa_\alpha \mu_1 = \kappa_\alpha \mu_2$ pointwise on $\mathbb{R}^n$, then
$\mu_1 = \mu_2$. -/
theorem eq_of_rieszPotential_eq {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ₁ : IsRieszAdmissible n α μ₁) (hμ₂ : IsRieszAdmissible n α μ₂)
    (heq : ∀ z, rieszPotential n α μ₁ z = rieszPotential n α μ₂ z) :
    μ₁ = μ₂ :=
  eq_of_rieszPotential_ae_eq hα0 hα2 hαn hμ₁ hμ₂ (ae_of_all _ heq)

/-- Filter-indexed vague convergence criterion from dominated potential convergence: if a family
$(\mu_i)$ in $\mathfrak{M}^+$ is dominated in potential by $\nu \in \mathfrak{M}^+$ and, for every
nonnegative $\varphi \in C_c(\mathbb{R}^n, \mathbb{R})$ and $h > 0$, the local Lebesgue integrals
of $\varphi \cdot \kappa_\alpha \mu_i$ and $\varphi \cdot P_h(\kappa_\alpha \mu_i)$ converge to
those of $\mu_0 \in \mathfrak{M}^+$, then $\mu_i \to \mu_0$ vaguely along $l$. -/
theorem tendstoVaguely_of_lintegral_rieszPotential_tendsto {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ))
    {ι : Type*} {l : Filter ι}
    {μs : ι → Measure (EuclideanSpace ℝ (Fin n))}
    {μ₀ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμs : ∀ i, IsRieszAdmissible n α (μs i))
    (hμ₀ : IsRieszAdmissible n α μ₀) (hν : IsRieszAdmissible n α ν)
    (hle : ∀ i x, rieszPotential n α (μs i) x ≤ rieszPotential n α ν x)
    (hlim_pot : ∀ φ : C_c(EuclideanSpace ℝ (Fin n), ℝ), (∀ x, 0 ≤ φ x) →
      Tendsto (fun i ↦ ∫⁻ z, ENNReal.ofReal (φ z) * rieszPotential n α (μs i) z ∂volume) l
        (𝓝 (∫⁻ z, ENNReal.ofReal (φ z) * rieszPotential n α μ₀ z ∂volume)))
    (hlim_sem : ∀ φ : C_c(EuclideanSpace ℝ (Fin n), ℝ), (∀ x, 0 ≤ φ x) → ∀ h > 0,
      Tendsto (fun i ↦ ∫⁻ z, ENNReal.ofReal (φ z) *
          stableSemigroupOp n α h (rieszPotential n α (μs i)) z ∂volume) l
        (𝓝 (∫⁻ z, ENNReal.ofReal (φ z) *
          stableSemigroupOp n α h (rieszPotential n α μ₀) z ∂volume))) :
    TendstoVaguely l μs μ₀ := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨x₀, hx₀⟩ := hν.2
  have hnonneg_lim : ∀ φ : C_c(E, ℝ), (∀ x, 0 ≤ φ x) →
      Tendsto (fun i ↦ ∫ y, φ y ∂(μs i)) l (𝓝 (∫ y, φ y ∂μ₀)) := fun φ hφ_nn ↦ by
    obtain ⟨R₀, C₀, err, hR₀_1, hC₀_nn, herr_lim, hbd⟩ :=
      abs_integral_semigroupTestAvg_sub_le hα0 hα2 hαn hφ_nn
    have hR₀_nn : 0 ≤ R₀ := zero_le_one.trans hR₀_1
    let B₁ : ℝ≥0∞ :=
      ENNReal.ofReal (((1 + R₀) * (1 + ‖x₀‖)) ^ ((n : ℝ) - α)) * rieszPotential n α ν x₀
    let B₂ : ℝ≥0∞ :=
      ENNReal.ofReal ((1 + ‖x₀‖) ^ ((n : ℝ) - α)) * rieszPotential n α ν x₀
    have hB₁_top : B₁ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx₀
    have hB₂_top : B₂ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx₀
    have hball_i : ∀ i, (μs i).real (closedBall 0 R₀) ≤ B₁.toReal := fun i ↦
      ENNReal.toReal_mono hB₁_top.ne ((measure_closedBall_le_rieszPotential hαn hR₀_nn (μs i)
        x₀).trans (mul_le_mul_right (hle i x₀) _))
    have hmom_i : ∀ i,
        (∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (α - (n : ℝ))) ∂(μs i)).toReal ≤ B₂.toReal := fun i ↦
      ENNReal.toReal_mono hB₂_top.ne ((lintegral_one_add_norm_rpow_le_rieszPotential hαn (μs i)
        x₀).trans (mul_le_mul_right (hle i x₀) _))
    let K₁ : ℝ := B₁.toReal + μ₀.real (closedBall 0 R₀)
    let K₂ : ℝ := B₂.toReal + (∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (α - (n : ℝ))) ∂μ₀).toReal
    have herr_K : Tendsto (fun h : ℝ ↦ err h * K₁ + C₀ * h * K₂) (𝓝[>] 0) (𝓝 0) := by
      simpa using (herr_lim.mul_const K₁).add
        (((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds |>.const_mul C₀).mul_const _)
    rw [Metric.tendsto_nhds]; intro ε hε
    have hε_h : ∀ᶠ h in 𝓝[>] (0 : ℝ), |err h * K₁ + C₀ * h * K₂| < ε / 3 := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp herr_K (ε / 3) (by positivity)
    obtain ⟨b, hb0, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hε_h
    let h : ℝ := b / 2
    have hh : 0 < h := half_pos hb0
    have hh_err : |err h * K₁ + C₀ * h * K₂| < ε / 3 := hsub ⟨hh, half_lt_self hb0⟩
    have := hμ₀.isLocallyFiniteMeasure
    have herr_nn : 0 ≤ err h := (hbd hh).1
    have hsum_lt : (err h * B₁.toReal + C₀ * h * B₂.toReal) +
        (err h * μ₀.real (closedBall 0 R₀) +
          C₀ * h * (∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (α - (n : ℝ))) ∂μ₀).toReal) < ε / 3 := by
      have heq_k : (err h * B₁.toReal + C₀ * h * B₂.toReal) +
          (err h * μ₀.real (closedBall 0 R₀) +
            C₀ * h * (∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (α - (n : ℝ))) ∂μ₀).toReal) =
          err h * K₁ + C₀ * h * K₂ := by dsimp only [K₁, K₂]; ring
      rw [heq_k]; exact (le_abs_self _).trans_lt hh_err
    have havg_eq : ∀ {μ : Measure E}, IsRieszAdmissible n α μ →
        (∫⁻ y, ENNReal.ofReal (semigroupTestAvg n α h φ y) ∂μ).toReal =
          ((ENNReal.ofReal h)⁻¹ * (ENNReal.ofReal (rieszGreenConst n α) *
            ((∫⁻ z, ENNReal.ofReal (φ z) * rieszPotential n α μ z ∂volume) -
              (∫⁻ z, ENNReal.ofReal (φ z) *
                stableSemigroupOp n α h (rieszPotential n α μ) z ∂volume)))).toReal :=
      fun {μ} hμ ↦ by
        congr 1; simp_rw [ofReal_semigroupTestAvg_eq hα0 hα2 hh hφ_nn]
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hh).ne'),
          lintegral_Ioc_stableSemigroupOp_eq hα0 hα2 hαn hh hμ]
    let A₀ := ∫⁻ z, ENNReal.ofReal (φ z) * rieszPotential n α μ₀ z ∂volume
    let S₀ := ∫⁻ z, ENNReal.ofReal (φ z) *
      stableSemigroupOp n α h (rieszPotential n α μ₀) z ∂volume
    have hA₀_top : A₀ < ⊤ := lintegral_ofReal_mul_rieszPotential_lt_top hα0 hαn φ hμ₀
    have hS₀_top : S₀ < ⊤ := (lintegral_mono fun z ↦ mul_le_mul_right
      (stableSemigroupOp_rieszPotential_le hα0 hα2 hαn h μ₀ z) _).trans_lt hA₀_top
    have hsub_lim : Tendsto (fun i ↦
        (∫⁻ y, ENNReal.ofReal (semigroupTestAvg n α h φ y) ∂(μs i)).toReal) l
        (𝓝 ((∫⁻ y, ENNReal.ofReal (semigroupTestAvg n α h φ y) ∂μ₀).toReal)) := by
      rw [havg_eq hμ₀]
      have hd : Tendsto (fun i ↦
          (∫⁻ z, ENNReal.ofReal (φ z) * rieszPotential n α (μs i) z ∂volume) -
            (∫⁻ z, ENNReal.ofReal (φ z) *
              stableSemigroupOp n α h (rieszPotential n α (μs i)) z ∂volume)) l
          (𝓝 (A₀ - S₀)) :=
        ENNReal.Tendsto.sub (hlim_pot φ hφ_nn) (hlim_sem φ hφ_nn h hh) (Or.inr hS₀_top.ne)
      have hmul1 : Tendsto (fun i ↦ (ENNReal.ofReal h)⁻¹ * (ENNReal.ofReal (rieszGreenConst n α) *
          ((∫⁻ z, ENNReal.ofReal (φ z) * rieszPotential n α (μs i) z ∂volume) -
            (∫⁻ z, ENNReal.ofReal (φ z) *
              stableSemigroupOp n α h (rieszPotential n α (μs i)) z ∂volume)))) l
          (𝓝 ((ENNReal.ofReal h)⁻¹ * (ENNReal.ofReal (rieszGreenConst n α) * (A₀ - S₀)))) :=
        ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hd (Or.inr ENNReal.ofReal_ne_top))
          (Or.inr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hh).ne'))
      have hfin_lim : (ENNReal.ofReal h)⁻¹ *
          (ENNReal.ofReal (rieszGreenConst n α) * (A₀ - S₀)) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hh).ne')
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (tsub_le_self.trans_lt hA₀_top).ne)
      exact ((ENNReal.continuousAt_toReal hfin_lim).tendsto.comp hmul1).congr fun i ↦
        (havg_eq (hμs i)).symm
    filter_upwards [Metric.tendsto_nhds.mp hsub_lim (ε / 3) (by positivity)] with i hi
    rw [Real.dist_eq] at hi ⊢
    have hb_i : |(∫⁻ y, ENNReal.ofReal (semigroupTestAvg n α h φ y) ∂(μs i)).toReal -
        ∫ y, φ y ∂(μs i)| ≤ err h * B₁.toReal + C₀ * h * B₂.toReal :=
      ((hbd hh).2 (hμs i)).trans (add_le_add
        (mul_le_mul_of_nonneg_left (hball_i i) herr_nn)
        (mul_le_mul_of_nonneg_left (hmom_i i) (mul_nonneg hC₀_nn hh.le)))
    have hb_0 := (hbd hh).2 hμ₀
    have htri1 := abs_sub_le (∫ y, φ y ∂(μs i))
      (∫⁻ y, ENNReal.ofReal (semigroupTestAvg n α h φ y) ∂(μs i)).toReal (∫ y, φ y ∂μ₀)
    have htri2 := abs_sub_le (∫⁻ y, ENNReal.ofReal (semigroupTestAvg n α h φ y) ∂(μs i)).toReal
      (∫⁻ y, ENNReal.ofReal (semigroupTestAvg n α h φ y) ∂μ₀).toReal (∫ y, φ y ∂μ₀)
    rw [abs_sub_comm] at hb_i
    linarith
  rw [tendstoVaguely_iff]; intro f
  let fpos : C_c(E, ℝ) :=
    ⟨⟨fun x ↦ max (f x) 0, f.continuous.max continuous_const⟩,
      HasCompactSupport.mono' f.hasCompactSupport (fun x hx ↦ subset_tsupport f fun h0 ↦ by
        simp [h0] at hx)⟩
  let fneg : C_c(E, ℝ) :=
    ⟨⟨fun x ↦ max (-f x) 0, f.continuous.neg.max continuous_const⟩,
      HasCompactSupport.mono' f.hasCompactSupport (fun x hx ↦ subset_tsupport f fun h0 ↦ by
        simp [h0] at hx)⟩
  have hdecomp : ∀ x : E, f x = fpos x - fneg x := fun x ↦ by
    change f x = max (f x) 0 - max (-f x) 0; cases le_total 0 (f x) <;> simp [*]
  have hint_eq : ∀ {μ : Measure E}, IsRieszAdmissible n α μ →
      ∫ x, f x ∂μ = (∫ x, fpos x ∂μ) - ∫ x, fneg x ∂μ := fun {μ} hμ ↦ by
    have := hμ.isLocallyFiniteMeasure
    have hp := fpos.continuous.integrable_of_hasCompactSupport (μ := μ) fpos.hasCompactSupport
    have hn := fneg.continuous.integrable_of_hasCompactSupport (μ := μ) fneg.hasCompactSupport
    calc ∫ x, f x ∂μ = ∫ x, (fpos x - fneg x) ∂μ := by simp_rw [hdecomp]
      _ = (∫ x, fpos x ∂μ) - ∫ x, fneg x ∂μ := integral_sub hp hn
  rw [hint_eq hμ₀]
  exact ((hnonneg_lim fpos fun x ↦ le_max_right _ _).sub
    (hnonneg_lim fneg fun x ↦ le_max_right _ _)).congr fun i ↦ (hint_eq (hμs i)).symm

end Papers.arxiv_2202_12418
