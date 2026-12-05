module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v1),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_02174.Existence.Estimates

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Section 3: Positivity, Finiteness, and Vertical-Shift Monotonicity of Supremum Energy

Establishes positivity and finiteness of the variational supremum `supEnergy μ ν lam` over all
`1 < lam`, `0 < μ`, and `0 < ν` (via a high-altitude disk indicator witness together with Young's
inequality), as well as the upward vertical shift operator `verticalShift` and its strict kinetic-
and QGSW-energy monotonicity on `Π`, for Section 3 (`\label{sect2}`) of Shanfa Lai, Guolin Qin, and
Weicheng Zhan, *Existence and Stability of the Lamb Dipoles for the Quasi-Geostrophic Shallow-Water
Equations* (`main.tex`, `arXiv:2206.02174v1`), proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2206.02174».supEnergy_pos_and_le`: unconditional nonemptiness of
  `admissibleSet μ ν`, boundedness above, and `0 < supEnergy μ ν lam ≤ C` for all `1 < lam`,
  `0 < μ`, `0 < ν`.
* `Papers.«arxiv-2206.02174».lemma_3_5_supEnergy_pos_and_le`: specialization of
  `supEnergy_pos_and_le` under `μ * lambVarRho lam ≤ ν`.
* `Papers.«arxiv-2206.02174».verticalShift`, `Papers.«arxiv-2206.02174».verticalShift_properties`,
  `Papers.«arxiv-2206.02174».qgswEnergy_lt_verticalShift`: upward vertical shift `ω_τ` on `Π`,
  conservation of `L¹`/`L²` norms and impulse increment `τ * ∫_Π ω`, and strict increase of
  `PDE.besselKineticEnergy` and `qgswEnergy` when `0 < τ` and `0 < ∫_Π ω`.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v1`, Section 3 / `\label{sect2}`):
  - Lemma `3.5` (`\label{lm2.4}`, equation `(3.9)` / `\label{2.8}`): `supEnergy_pos_and_le`,
    `lemma_3_5_supEnergy_pos_and_le`.
  - Proof of Lemma `3.6` (`\label{lm2.5}`, lines 743–754, upward shift `\omega_\tau`):
    `verticalShift`, `verticalShift_properties`, `qgswEnergy_lt_verticalShift`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PDE Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2206_02174

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Positivity and Finiteness of Supremum Energy (Lemma 3.5) -/

private lemma volume_toReal_ball_e2 (c : E2) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.ball c r)).toReal = π * r ^ 2 := by
  rw [EuclideanSpace.volume_ball_fin_two c r, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

private lemma setIntegral_ball_snd_eq {Y R : ℝ} (hR : 0 ≤ R) :
    ∫ x in Metric.ball (!₂[0, Y] : E2) R, x 1 = Y * (π * R ^ 2) := by
  set c : E2 := !₂[0, Y]
  set B : Set E2 := Metric.ball c R
  let σ : E2 ≃ₜ E2 := (Homeomorph.neg E2).trans (Homeomorph.addLeft ((2 : ℝ) • c))
  have hmp : MeasurePreserving σ volume volume :=
    (measurePreserving_add_left volume ((2 : ℝ) • c)).comp (Measure.measurePreserving_neg volume)
  have hpre : σ ⁻¹' B = B := by
    ext x
    simp only [mem_preimage, B, mem_ball, dist_eq_norm, σ, Homeomorph.trans_apply,
      Homeomorph.coe_neg, Homeomorph.coe_addLeft]
    have hnorm : ‖(2 : ℝ) • c + -x - c‖ = ‖x - c‖ := by
      rw [show (2 : ℝ) • c + -x - c = -(x - c) by module, norm_neg]
    rw [hnorm]
  have hint_B : IntegrableOn (fun x : E2 ↦ x 1 - Y) B volume := by
    have hfin : volume B ≠ (∞ : ℝ≥0∞) := measure_ball_lt_top.ne
    have hbdd : ∀ x ∈ B, ‖x 1 - Y‖ ≤ R := fun x hx ↦ by
      rw [Real.norm_eq_abs]
      have hsq : |x 1 - Y| ^ 2 ≤ ‖x - c‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]
        simp only [PiLp.sub_apply, c]
        change (x 1 - Y) ^ 2 ≤ (x 0 - 0) ^ 2 + (x 1 - Y) ^ 2
        nlinarith [sq_nonneg (x 0 - 0)]
      exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans (mem_ball.mp hx).le
    refine (integrableOn_const (C := R) hfin).mono'
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub
        continuous_const).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hbdd x hx
  have hodd : ∫ x in B, (x 1 - Y) = 0 := by
    have heq := hmp.setIntegral_preimage_emb σ.measurableEmbedding (fun x : E2 ↦ x 1 - Y) B
    rw [hpre] at heq
    have hneg : (∫ x in B, ((σ x) 1 - Y)) = -(∫ x in B, (x 1 - Y)) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
      simp only [σ, Homeomorph.trans_apply, Homeomorph.coe_neg, Homeomorph.coe_addLeft,
        PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, c]
      change 2 * Y + -x 1 - Y = -(x 1 - Y)
      ring
    linarith
  have hconst : IntegrableOn (fun _ : E2 ↦ Y) B volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hsplit : (∫ x in B, x 1) = (∫ x in B, (x 1 - Y)) + ∫ _ in B, Y := by
    rw [← integral_add hint_B hconst]
    exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ by ring
  rw [hsplit, hodd, zero_add, setIntegral_const, measureReal_def, volume_toReal_ball_e2 c hR,
    smul_eq_mul, mul_comm]

/-- Unconditional nonemptiness of `admissibleSet μ ν`, boundedness above, and positivity and upper
bound for `supEnergy μ ν lam` over all parameters `1 < lam`, `0 < μ`, and `0 < ν`. -/
theorem supEnergy_pos_and_le {lam μ ν : ℝ} (hlam : 1 < lam) (hμ : 0 < μ) (hν : 0 < ν) :
    (admissibleSet μ ν).Nonempty ∧
      BddAbove (qgswEnergy lam '' admissibleSet μ ν) ∧
      0 < supEnergy μ ν lam ∧
      ∃ C > 0, (∀ ω ∈ admissibleSet μ ν, qgswEnergy lam ω ≤ C) ∧ supEnergy μ ν lam ≤ C := by
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  obtain ⟨C₀, hC₀_pos, h21⟩ := lemma_3_1_potential_and_energy_le
  set A : ℝ := C₀ * ν ^ (3 / 2 : ℝ)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  set C_ub : ℝ := A / 2 + lam * A ^ 2 / 8
  have hC_ub_pos : 0 < C_ub := by dsimp only [C_ub]; positivity
  have hub : ∀ ω ∈ admissibleSet μ ν, qgswEnergy lam ω ≤ C_ub := by
    intro ω hω
    rw [mem_admissibleSet_iff] at hω
    obtain ⟨hω2, hω1, -, hω_nn, -, hmass⟩ := hω
    have hE := (h21 ω hω_nn hω1 hω2).2
    have hn1_le : (eLpNorm ω 1 (volume.restrict PDE.upperHalfPlane)).toReal ≤ ν :=
      (eLpNorm_one_toReal_eq_integral hω1 hω_nn).trans_le hmass
    set X : ℝ := (eLpNorm ω 2 (volume.restrict PDE.upperHalfPlane)).toReal
    have hX_nn : 0 ≤ X := ENNReal.toReal_nonneg
    set t : ℝ := X ^ (1 / 2 : ℝ)
    have ht_sq : t ^ 2 = X := by
      dsimp only [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_nn]
      norm_num
    have ht4 : t ^ 4 = ∫ x in PDE.upperHalfPlane, (ω x) ^ 2 := by
      calc t ^ 4 = (t ^ 2) ^ 2 := by ring
        _ = X ^ 2 := by rw [ht_sq]
        _ = ∫ x in PDE.upperHalfPlane, (ω x) ^ 2 := eLpNorm_two_toReal_sq_eq_integral_sq hω2
    have hE_le : PDE.besselKineticEnergy ω ≤ A * t := by
      calc PDE.besselKineticEnergy ω
          ≤ C₀ * (eLpNorm ω 1 (volume.restrict PDE.upperHalfPlane)).toReal ^ (3 / 2 : ℝ) * t := hE
        _ ≤ C₀ * ν ^ (3 / 2 : ℝ) * t := by
            have hn1_nn : 0 ≤ (eLpNorm ω 1 (volume.restrict PDE.upperHalfPlane)).toReal :=
              ENNReal.toReal_nonneg
            have ht_nn : 0 ≤ t := Real.rpow_nonneg hX_nn _
            gcongr
        _ = A * t := rfl
    rw [qgswEnergy_apply, ← ht4]
    have hpoly : A * t - (1 / (2 * lam)) * t ^ 4 =
        C_ub - (A / 2) * (t - 1) ^ 2 - (1 / (2 * lam)) * (t ^ 2 - lam * A / 2) ^ 2 := by
      dsimp only [C_ub]
      field_simp [hlam_pos.ne']
      ring
    have hsq1 : 0 ≤ (A / 2) * (t - 1) ^ 2 := by positivity
    have hsq2 : 0 ≤ (1 / (2 * lam)) * (t ^ 2 - lam * A / 2) ^ 2 := by positivity
    linarith
  have hbdd : BddAbove (qgswEnergy lam '' admissibleSet μ ν) := by
    refine ⟨C_ub, ?_⟩
    rintro _ ⟨ω, hω, rfl⟩
    exact hub ω hω
  set α : ℝ := (1 + 1 / lam) / 2
  have hα_gt : 1 / lam < α := by
    dsimp only [α]
    have hlt : 1 / lam < 1 := (div_lt_one hlam_pos).mpr hlam
    linarith
  have hα_lt : α < 1 := by
    dsimp only [α]
    have hlt : 1 / lam < 1 := (div_lt_one hlam_pos).mpr hlam
    linarith
  have hα_pos : 0 < α := by positivity
  have htend_ball : Tendsto (fun L : ℝ ↦ ∫ z in Metric.ball (0 : E2) L, PDE.besselFundamental2D z)
      atTop (𝓝 1) := by
    rw [← PDE.integral_besselFundamental2D]
    have hcongr : ∀ L : ℝ, (∫ z in Metric.ball (0 : E2) L, PDE.besselFundamental2D z) =
        ∫ z : E2, (Metric.ball (0 : E2) L).indicator PDE.besselFundamental2D z := fun L ↦
      (integral_indicator measurableSet_ball).symm
    simp_rw [hcongr]
    refine tendsto_integral_filter_of_dominated_convergence PDE.besselFundamental2D
      (Eventually.of_forall fun L ↦
        PDE.measurable_besselFundamental2D.aestronglyMeasurable.indicator measurableSet_ball)
      (Eventually.of_forall fun L ↦ Eventually.of_forall fun z ↦ by
        by_cases hz : z ∈ Metric.ball (0 : E2) L
        · simp [hz, Real.norm_of_nonneg (PDE.besselFundamental2D_nonneg z)]
        · simp [hz, PDE.besselFundamental2D_nonneg z])
      PDE.integrable_besselFundamental2D (Eventually.of_forall fun z ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ‖z‖] with L hL
    have hz : z ∈ Metric.ball (0 : E2) L := by simpa using hL
    rw [indicator_of_mem hz]
  obtain ⟨L, hL_gt1, hL_int⟩ :=
    ((eventually_gt_atTop (1 : ℝ)).and (htend_ball.eventually (Ioi_mem_nhds hα_lt))).exists
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  have htend_R : Tendsto (fun R : ℝ ↦ ((R - L) / R) ^ 2 * α) atTop (𝓝 α) := by
    have h1 : Tendsto (fun R : ℝ ↦ 1 - L / R) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at h1
    have h2 : Tendsto (fun R : ℝ ↦ ((1 - L / R) ^ 2) * α) atTop (𝓝 (1 ^ 2 * α)) :=
      (h1.pow 2).mul_const α
    rw [one_pow, one_mul] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [sub_div, div_self hR.ne']
  obtain ⟨R, hR_gt2L, hR_α⟩ := ((eventually_gt_atTop (2 * L)).and
    (htend_R.eventually (Ioi_mem_nhds hα_gt))).exists
  have hR_pos : 0 < R := by linarith
  have hRL_pos : 0 < R - L := by linarith
  set δ : ℝ := ((R - L) / R) ^ 2 * α - 1 / lam
  have hδ_pos : 0 < δ := sub_pos.mpr hR_α
  set V : ℝ := π * R ^ 2
  have hV_pos : 0 < V := by dsimp only [V]; positivity
  set Y₀ : ℝ := R + max 0 (Real.log (2 * V / δ)) + 3
  have hY₀_pos : 0 < Y₀ := by
    have hm : 0 ≤ max 0 (Real.log (2 * V / δ)) := le_max_left _ _
    dsimp only [Y₀]; linarith
  set h : ℝ := min (ν / V) (μ / (Y₀ * V))
  have hh_pos : 0 < h := lt_min (by positivity) (by positivity)
  have hhV_le : h * V ≤ ν := by
    calc h * V ≤ (ν / V) * V := mul_le_mul_of_nonneg_right (min_le_left _ _) hV_pos.le
      _ = ν := div_mul_cancel₀ ν hV_pos.ne'
  set Y : ℝ := μ / (h * V)
  have hY_ge : Y₀ ≤ Y := by
    have hh_le : h * V ≤ μ / Y₀ := by
      calc h * V ≤ (μ / (Y₀ * V)) * V := mul_le_mul_of_nonneg_right (min_le_right _ _) hV_pos.le
        _ = μ / Y₀ := by field_simp [hY₀_pos.ne', hV_pos.ne']
    rw [le_div_iff₀ (mul_pos hh_pos hV_pos)]
    calc Y₀ * (h * V) ≤ Y₀ * (μ / Y₀) := mul_le_mul_of_nonneg_left hh_le hY₀_pos.le
      _ = μ := mul_div_cancel₀ μ hY₀_pos.ne'
  have hYR_gt2 : 2 < Y - R := by
    have hm : 0 ≤ max 0 (Real.log (2 * V / δ)) := le_max_left _ _
    dsimp only [Y₀] at hY_ge
    linarith
  set c : E2 := !₂[0, Y]
  set B : Set E2 := Metric.ball c R
  let ω₀ : E2 → ℝ := B.indicator (fun _ ↦ h)
  have hB_sub : B ⊆ PDE.upperHalfPlane := by
    intro x hx
    rw [PDE.mem_upperHalfPlane_iff]
    have hsq : |x 1 - Y| ^ 2 ≤ ‖x - c‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]
      simp only [PiLp.sub_apply, c]
      change (x 1 - Y) ^ 2 ≤ (x 0 - 0) ^ 2 + (x 1 - Y) ^ 2
      nlinarith [sq_nonneg (x 0 - 0)]
    have habs : |x 1 - Y| < R := (le_of_sq_le_sq hsq (norm_nonneg _)).trans_lt (mem_ball.mp hx)
    linarith [(abs_lt.mp habs).1]
  have hB_fin : (volume.restrict PDE.upperHalfPlane) B ≠ (∞ : ℝ≥0∞) :=
    ((Measure.restrict_apply_le _ B).trans_lt measure_ball_lt_top).ne
  have hB_vol : (volume.restrict PDE.upperHalfPlane B).toReal = V := by
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hB_sub]
    exact volume_toReal_ball_e2 c hR_pos.le
  have hω₀_1 : MemLp ω₀ 1 (volume.restrict PDE.upperHalfPlane) :=
    memLp_indicator_const 1 measurableSet_ball.nullMeasurableSet h (Or.inr hB_fin)
  have hω₀_2 : MemLp ω₀ 2 (volume.restrict PDE.upperHalfPlane) :=
    memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet h (Or.inr hB_fin)
  have hω₀_nn : ∀ x, 0 ≤ ω₀ x := fun x ↦ indicator_nonneg (fun _ _ ↦ hh_pos.le) x
  have hω₀_mass : ∫ x in PDE.upperHalfPlane, ω₀ x = h * V := by
    dsimp only [ω₀]
    rw [integral_indicator_const h measurableSet_ball, measureReal_def, hB_vol, smul_eq_mul,
      mul_comm]
  have hω₀_sq : ∫ x in PDE.upperHalfPlane, (ω₀ x) ^ 2 = h ^ 2 * V := by
    have hsq_eq : (fun x : E2 ↦ (ω₀ x) ^ 2) = B.indicator (fun _ ↦ h ^ 2) := by
      ext x; by_cases hx : x ∈ B <;> simp [ω₀, hx]
    rw [hsq_eq, integral_indicator_const (h ^ 2) measurableSet_ball, measureReal_def, hB_vol,
      smul_eq_mul, mul_comm]
  have hω₀_imp_eq : (fun x : E2 ↦ x 1 * ω₀ x) = B.indicator (fun x ↦ h * x 1) := by
    ext x; by_cases hx : x ∈ B <;> simp [ω₀, hx, mul_comm]
  have hω₀_imp_int : IntegrableOn (fun x ↦ x 1 * ω₀ x) PDE.upperHalfPlane volume := by
    rw [hω₀_imp_eq, IntegrableOn, integrable_indicator_iff measurableSet_ball, IntegrableOn,
      Measure.restrict_restrict measurableSet_ball, inter_eq_left.mpr hB_sub]
    have hbdd_x1 : ∀ x ∈ B, ‖h * x 1‖ ≤ h * (Y + R) := fun x hx ↦ by
      have hsq : |x 1 - Y| ^ 2 ≤ ‖x - c‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]
        simp only [PiLp.sub_apply, c]
        change (x 1 - Y) ^ 2 ≤ (x 0 - 0) ^ 2 + (x 1 - Y) ^ 2
        nlinarith [sq_nonneg (x 0 - 0)]
      have habs : |x 1 - Y| < R := (le_of_sq_le_sq hsq (norm_nonneg _)).trans_lt (mem_ball.mp hx)
      have hx1_pos : 0 < x 1 := PDE.mem_upperHalfPlane_iff.mp (hB_sub hx)
      rw [norm_mul, Real.norm_of_nonneg hh_pos.le, Real.norm_of_nonneg hx1_pos.le]
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp habs).2]) hh_pos.le
    refine (integrableOn_const (C := h * (Y + R)) measure_ball_lt_top.ne).mono'
      ((continuous_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hbdd_x1 x hx
  have hω₀_imp_val : impulseHalfPlane ω₀ = μ := by
    rw [impulseHalfPlane_def, hω₀_imp_eq, IntegrableOn] at *
    rw [integral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.mpr hB_sub, integral_const_mul, setIntegral_ball_snd_eq hR_pos.le]
    dsimp only [Y, V]
    field_simp [hh_pos.ne', hV_pos.ne', Real.pi_pos.ne', hR_pos.ne']
  have hω₀_adm : ω₀ ∈ admissibleSet μ ν := by
    rw [mem_admissibleSet_iff]
    exact ⟨hω₀_2, hω₀_1, hω₀_imp_int, Eventually.of_forall hω₀_nn, hω₀_imp_val,
      hω₀_mass.trans_le hhV_le⟩
  have hpot_lb : ∀ x ∈ Metric.ball c (R - L),
      h * (α - V * Real.exp (-(Y - R))) ≤ PDE.besselPotentialHalfPlane ω₀ x := by
    intro x hx_in
    have hxB : x ∈ B := ball_subset_ball (by linarith) hx_in
    rw [PDE.besselPotentialHalfPlane_def]
    have hcongr_B : (∫ y in PDE.upperHalfPlane, PDE.besselGreenHalfPlane x y * ω₀ y) =
        h * ∫ y in B, PDE.besselGreenHalfPlane x y := by
      have heq : (fun y : E2 ↦ PDE.besselGreenHalfPlane x y * ω₀ y) =
          B.indicator (fun y ↦ h * PDE.besselGreenHalfPlane x y) := by
        ext y; by_cases hy : y ∈ B <;> simp [ω₀, hy, mul_comm]
      rw [heq, integral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
        inter_eq_left.mpr hB_sub, integral_const_mul]
    rw [hcongr_B]
    refine mul_le_mul_of_nonneg_left ?_ hh_pos.le
    have hint1 : IntegrableOn (fun y : E2 ↦ PDE.besselFundamental2D (x - y)) B volume :=
      (PDE.integrable_besselFundamental2D.comp_sub_left x).integrableOn
    have hint2 : IntegrableOn
        (fun y : E2 ↦ PDE.besselFundamental2D (PDE.reflectSecond x - y)) B volume :=
      (PDE.integrable_besselFundamental2D.comp_sub_left (PDE.reflectSecond x)).integrableOn
    have hsplit_G : (∫ y in B, PDE.besselGreenHalfPlane x y) =
        (∫ y in B, PDE.besselFundamental2D (x - y)) -
          ∫ y in B, PDE.besselFundamental2D (PDE.reflectSecond x - y) := by
      rw [← integral_sub hint1 hint2]
      exact setIntegral_congr_fun measurableSet_ball fun y _ ↦ PDE.besselGreenHalfPlane_def x y
    rw [hsplit_G]
    have hdir_lb : α ≤ ∫ y in B, PDE.besselFundamental2D (x - y) := by
      have hsub_xL : Metric.ball x L ⊆ B := fun y hy ↦
        mem_ball.mpr
          ((dist_triangle y x c).trans_lt (by linarith [mem_ball.mp hy, mem_ball.mp hx_in]))
      have hmono := setIntegral_mono_set hint1
        (Eventually.of_forall fun y ↦ PDE.besselFundamental2D_nonneg (x - y))
        hsub_xL.eventuallySubset
      let τ : E2 ≃ₜ E2 := (Homeomorph.neg E2).trans (Homeomorph.addLeft x)
      have hmp_τ : MeasurePreserving τ volume volume :=
        (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
      have hpre_τ : τ ⁻¹' Metric.ball x L = Metric.ball 0 L := by
        ext z
        simp only [mem_preimage, mem_ball, dist_eq_norm, τ, Homeomorph.trans_apply,
          Homeomorph.coe_neg, Homeomorph.coe_addLeft, add_sub_cancel_left, norm_neg, sub_zero]
      have heq_τ := hmp_τ.setIntegral_preimage_emb τ.measurableEmbedding
        (fun y : E2 ↦ PDE.besselFundamental2D (x - y)) (Metric.ball x L)
      rw [hpre_τ] at heq_τ
      have hcongr_τ : (∫ z in Metric.ball (0 : E2) L, PDE.besselFundamental2D (x - τ z)) =
          ∫ z in Metric.ball (0 : E2) L, PDE.besselFundamental2D z :=
        setIntegral_congr_fun measurableSet_ball fun z _ ↦ by
          dsimp only [τ, Homeomorph.trans_apply, Homeomorph.coe_neg, Homeomorph.coe_addLeft]
          rw [sub_add_cancel_left, neg_neg]
      linarith [hL_int, heq_τ, hcongr_τ]
    have href_ub : (∫ y in B, PDE.besselFundamental2D (PDE.reflectSecond x - y)) ≤
        V * Real.exp (-(Y - R)) := by
      have hpt : ∀ y ∈ B,
          PDE.besselFundamental2D (PDE.reflectSecond x - y) ≤ Real.exp (-(Y - R)) := by
        intro y hy
        have hcoord : ∀ z ∈ B, Y - R < z 1 := fun z hz ↦ by
          have hsq : |z 1 - Y| ^ 2 ≤ ‖z - c‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]
            simp only [PiLp.sub_apply, c]
            change (z 1 - Y) ^ 2 ≤ (z 0 - 0) ^ 2 + (z 1 - Y) ^ 2
            nlinarith [sq_nonneg (z 0 - 0)]
          have habs : |z 1 - Y| < R :=
            (le_of_sq_le_sq hsq (norm_nonneg _)).trans_lt (mem_ball.mp hz)
          linarith [(abs_lt.mp habs).1]
        have hx1 := hcoord x hxB
        have hy1 := hcoord y hy
        have hnorm_ge : 2 * (Y - R) ≤ ‖PDE.reflectSecond x - y‖ := by
          have hsq : (x 1 + y 1) ^ 2 ≤ ‖PDE.reflectSecond x - y‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
            simp only [PiLp.sub_apply, PDE.reflectSecond_apply_zero, PDE.reflectSecond_apply_one]
            nlinarith [sq_nonneg (x 0 - y 0)]
          have hsum_le : x 1 + y 1 ≤ ‖PDE.reflectSecond x - y‖ :=
            le_of_sq_le_sq hsq (norm_nonneg _)
          linarith
        have h2le : 2 ≤ ‖PDE.reflectSecond x - y‖ := by linarith
        exact (PDE.besselFundamental2D_le_exp_neg_half_of_two_le_norm h2le).trans
          (Real.exp_le_exp.mpr (by linarith))
      calc ∫ y in B, PDE.besselFundamental2D (PDE.reflectSecond x - y)
          ≤ ∫ _ in B, Real.exp (-(Y - R)) :=
            setIntegral_mono_on hint2 (integrableOn_const (hs := measure_ball_lt_top.ne))
              measurableSet_ball hpt
        _ = V * Real.exp (-(Y - R)) := by
            rw [setIntegral_const, measureReal_def, volume_toReal_ball_e2 c hR_pos.le, smul_eq_mul]
    linarith
  have hE_pos : 0 < qgswEnergy lam ω₀ := by
    have hexp_lt : V * Real.exp (-(Y - R)) < δ / 2 := by
      have hlog_le : Real.log (2 * V / δ) ≤ max 0 (Real.log (2 * V / δ)) := le_max_right _ _
      have hlt_arg : -(Y - R) < -Real.log (2 * V / δ) := by
        dsimp only [Y₀] at hY_ge
        linarith
      calc V * Real.exp (-(Y - R))
          < V * Real.exp (-Real.log (2 * V / δ)) :=
            mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hlt_arg) hV_pos
        _ = V * (2 * V / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = δ / 2 := by field_simp [hV_pos.ne', hδ_pos.ne']
    set B_in : Set E2 := Metric.ball c (R - L)
    have hBin_sub_B : B_in ⊆ B := ball_subset_ball (by linarith)
    have hBin_sub_U : B_in ⊆ PDE.upperHalfPlane := hBin_sub_B.trans hB_sub
    have hkin_lb :
        (1 / 2 : ℝ) * h ^ 2 * (π * (R - L) ^ 2) * (α - V * Real.exp (-(Y - R))) ≤
          PDE.besselKineticEnergy ω₀ := by
      rw [PDE.besselKineticEnergy_def]
      have hint_mul := PDE.integrableOn_mul_besselPotentialHalfPlane hω₀_1 hω₀_1 hω₀_2
      have hnn_mul : ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane,
          0 ≤ ω₀ x * PDE.besselPotentialHalfPlane ω₀ x := by
        filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane] with x hx
        exact mul_nonneg (hω₀_nn x)
          (PDE.besselPotentialHalfPlane_nonneg (Eventually.of_forall hω₀_nn)
            (PDE.mem_upperHalfPlane_iff.mp hx).le)
      have hmono1 : (∫ x in B_in, ω₀ x * PDE.besselPotentialHalfPlane ω₀ x) ≤
          ∫ x in PDE.upperHalfPlane, ω₀ x * PDE.besselPotentialHalfPlane ω₀ x :=
        setIntegral_mono_set hint_mul hnn_mul hBin_sub_U.eventuallySubset
      have hmono2 : (∫ _ in B_in, h * (h * (α - V * Real.exp (-(Y - R))))) ≤
          ∫ x in B_in, ω₀ x * PDE.besselPotentialHalfPlane ω₀ x := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
          (hint_mul.mono_set hBin_sub_U) measurableSet_ball fun x hx ↦ ?_
        have hxB : x ∈ B := hBin_sub_B hx
        simp only [ω₀, indicator_of_mem hxB]
        exact mul_le_mul_of_nonneg_left (hpot_lb x hx) hh_pos.le
      have hconst_in : (∫ _ in B_in, h * (h * (α - V * Real.exp (-(Y - R))))) =
          h ^ 2 * (π * (R - L) ^ 2) * (α - V * Real.exp (-(Y - R))) := by
        rw [setIntegral_const, measureReal_def, volume_toReal_ball_e2 c hRL_pos.le, smul_eq_mul]
        ring
      linarith
    have hV_ratio : π * (R - L) ^ 2 = V * ((R - L) / R) ^ 2 := by
      dsimp only [V]
      field_simp [hR_pos.ne']
    have herr_le : ((R - L) / R) ^ 2 * (V * Real.exp (-(Y - R))) ≤ V * Real.exp (-(Y - R)) := by
      have hrat_le : ((R - L) / R) ^ 2 ≤ 1 ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_pos (div_pos hRL_pos hR_pos), abs_one]
          exact (div_le_one hR_pos).mpr (by linarith))
      rw [one_pow] at hrat_le
      exact (mul_le_mul_of_nonneg_right hrat_le (by positivity)).trans_eq (one_mul _)
    rw [qgswEnergy_apply, hω₀_sq]
    have hkin_lb' : (1 / 2 : ℝ) * h ^ 2 * V *
        (((R - L) / R) ^ 2 * α - V * Real.exp (-(Y - R))) ≤ PDE.besselKineticEnergy ω₀ := by
      have h1 : (1 / 2 : ℝ) * h ^ 2 * V * (((R - L) / R) ^ 2 * α - V * Real.exp (-(Y - R))) ≤
          (1 / 2 : ℝ) * h ^ 2 * (π * (R - L) ^ 2) * (α - V * Real.exp (-(Y - R))) := by
        rw [hV_ratio]
        have hfac_pos : 0 ≤ (1 / 2 : ℝ) * h ^ 2 * V := by positivity
        have hsub_le : ((R - L) / R) ^ 2 * α - V * Real.exp (-(Y - R)) ≤
            ((R - L) / R) ^ 2 * (α - V * Real.exp (-(Y - R))) := by linarith
        calc (1 / 2 : ℝ) * h ^ 2 * V * (((R - L) / R) ^ 2 * α - V * Real.exp (-(Y - R)))
            ≤ (1 / 2 : ℝ) * h ^ 2 * V * (((R - L) / R) ^ 2 * (α - V * Real.exp (-(Y - R)))) :=
              mul_le_mul_of_nonneg_left hsub_le hfac_pos
          _ = (1 / 2 : ℝ) * h ^ 2 * (V * ((R - L) / R) ^ 2) *
                (α - V * Real.exp (-(Y - R))) := by ring
      exact h1.trans hkin_lb
    have hpos_diff : 0 < (1 / 2 : ℝ) * h ^ 2 * V * (δ / 2) := by positivity
    have halg : (1 / 2 : ℝ) * h ^ 2 * V *
          (((R - L) / R) ^ 2 * α - V * Real.exp (-(Y - R))) - (1 / (2 * lam)) * (h ^ 2 * V) =
        (1 / 2 : ℝ) * h ^ 2 * V * (δ - V * Real.exp (-(Y - R))) := by
      dsimp only [δ]
      field_simp [hlam_pos.ne']
      ring
    have hgt : (1 / 2 : ℝ) * h ^ 2 * V * (δ / 2) <
        (1 / 2 : ℝ) * h ^ 2 * V * (δ - V * Real.exp (-(Y - R))) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    linarith
  have hsup_pos : 0 < supEnergy μ ν lam := by
    rw [supEnergy_def]
    exact hE_pos.trans_le (le_csSup hbdd ⟨ω₀, hω₀_adm, rfl⟩)
  have hsup_le : supEnergy μ ν lam ≤ C_ub := by
    rw [supEnergy_def]
    refine csSup_le ⟨qgswEnergy lam ω₀, ⟨ω₀, hω₀_adm, rfl⟩⟩ ?_
    rintro _ ⟨ω, hω, rfl⟩
    exact hub ω hω
  exact ⟨⟨ω₀, hω₀_adm⟩, hbdd, hsup_pos, ⟨C_ub, hC_ub_pos, hub, hsup_le⟩⟩

/-- When `1 < lam`, `0 < μ`, and `μ * lambVarRho lam ≤ ν`, the admissible set `admissibleSet μ ν`
is nonempty and `0 < supEnergy μ ν lam ≤ C` for a positive constant `C`. -/
theorem lemma_3_5_supEnergy_pos_and_le {lam μ ν : ℝ} (hlam : 1 < lam) (hμ : 0 < μ)
    (hν : μ * lambVarRho lam ≤ ν) :
    (admissibleSet μ ν).Nonempty ∧
      BddAbove (qgswEnergy lam '' admissibleSet μ ν) ∧
      0 < supEnergy μ ν lam ∧
      ∃ C > 0, (∀ ω ∈ admissibleSet μ ν, qgswEnergy lam ω ≤ C) ∧ supEnergy μ ν lam ≤ C :=
  supEnergy_pos_and_le hlam hμ ((mul_pos hμ (lambVarRho_pos hlam)).trans_le hν)

/-! ### 2. Upward Vertical Shift on `Π` and Strict Energy Monotonicity -/

/-- Upward vertical shift `ω_τ(x₁, x₂) = ω(x₁, x₂ - τ)` for `x₂ > τ` and `0` otherwise on `ℝ²`. -/
def verticalShift (τ : ℝ) (ω : E2 → ℝ) (x : E2) : ℝ :=
  if τ < x 1 then ω (x - !₂[0, τ]) else 0

/-- Unapplied formula for `verticalShift`. -/
theorem verticalShift_def (τ : ℝ) (ω : E2 → ℝ) :
    verticalShift τ ω = fun x ↦ if τ < x 1 then ω (x - !₂[0, τ]) else 0 := by rfl

@[simp, grind =]
theorem verticalShift_apply (τ : ℝ) (ω : E2 → ℝ) (x : E2) :
    verticalShift τ ω x = if τ < x 1 then ω (x - !₂[0, τ]) else 0 := by rfl

private lemma verticalShift_eq_indicator (τ : ℝ) (ω : E2 → ℝ) :
    verticalShift τ ω = {x : E2 | τ < x 1}.indicator (fun x ↦ ω (x - !₂[0, τ])) := by
  ext x
  by_cases hx : τ < x 1 <;> simp [verticalShift_apply, hx]

private lemma measurableSet_snd_gt (τ : ℝ) : MeasurableSet {x : E2 | τ < x 1} :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).measurableSet

private lemma measurePreserving_sub_vertical (τ : ℝ) :
    MeasurePreserving (fun y : E2 ↦ y - !₂[0, τ])
      (volume.restrict {y : E2 | τ < y 1}) (volume.restrict PDE.upperHalfPlane) := by
  have hm : Measurable (fun y : E2 ↦ y - !₂[0, τ]) :=
    (continuous_id.sub continuous_const).measurable
  refine ⟨hm, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), Measure.restrict_apply hA]
  have hpre : ((fun y : E2 ↦ y - !₂[0, τ]) ⁻¹' A) ∩ {y : E2 | τ < y 1} =
      (fun y : E2 ↦ y - !₂[0, τ]) ⁻¹' (A ∩ PDE.upperHalfPlane) := by
    ext y
    simp only [mem_inter_iff, mem_preimage, PDE.mem_upperHalfPlane_iff, Set.mem_ofPred_eq,
      PiLp.sub_apply]
    change (y - !₂[0, τ] ∈ A ∧ τ < y 1) ↔ (y - !₂[0, τ] ∈ A ∧ 0 < y 1 - τ)
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  rw [hpre, ← Measure.map_apply hm (hA.inter PDE.measurableSet_upperHalfPlane),
    (measurePreserving_sub_right volume (!₂[0, τ] : E2)).map_eq]

private lemma measurePreserving_add_vertical (τ : ℝ) :
    MeasurePreserving (fun x : E2 ↦ x + !₂[0, τ])
      (volume.restrict PDE.upperHalfPlane) (volume.restrict {y : E2 | τ < y 1}) := by
  have hm : Measurable (fun x : E2 ↦ x + !₂[0, τ]) :=
    (continuous_id.add continuous_const).measurable
  refine ⟨hm, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), Measure.restrict_apply hA]
  have hpre : ((fun x : E2 ↦ x + !₂[0, τ]) ⁻¹' A) ∩ PDE.upperHalfPlane =
      (fun x : E2 ↦ x + !₂[0, τ]) ⁻¹' (A ∩ {y : E2 | τ < y 1}) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, PDE.mem_upperHalfPlane_iff, Set.mem_ofPred_eq,
      PiLp.add_apply]
    change (x + !₂[0, τ] ∈ A ∧ 0 < x 1) ↔ (x + !₂[0, τ] ∈ A ∧ τ < x 1 + τ)
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  rw [hpre, ← Measure.map_apply hm (hA.inter (measurableSet_snd_gt τ)),
    (measurePreserving_add_right volume (!₂[0, τ] : E2)).map_eq]

/-- For `0 < τ`, upward vertical shift `verticalShift τ ω` preserves nonnegativity, `L¹(Π)` and
`L²(Π)` membership and integrals, and `x₂`-weighted integrability, while shifting `impulseHalfPlane`
by `τ * ∫_Π ω`. -/
theorem verticalShift_properties {τ : ℝ} (hτ : 0 < τ) {ω : E2 → ℝ}
    (hω_nn : ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω x)
    (hω1 : MemLp ω 1 (volume.restrict PDE.upperHalfPlane))
    (hω2 : MemLp ω 2 (volume.restrict PDE.upperHalfPlane))
    (himp : IntegrableOn (fun x ↦ x 1 * ω x) PDE.upperHalfPlane volume) :
    (∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ verticalShift τ ω x) ∧
    MemLp (verticalShift τ ω) 1 (volume.restrict PDE.upperHalfPlane) ∧
    MemLp (verticalShift τ ω) 2 (volume.restrict PDE.upperHalfPlane) ∧
    (∫ x in PDE.upperHalfPlane, verticalShift τ ω x) = (∫ x in PDE.upperHalfPlane, ω x) ∧
    (∫ x in PDE.upperHalfPlane, (verticalShift τ ω x) ^ 2) =
      (∫ x in PDE.upperHalfPlane, (ω x) ^ 2) ∧
    IntegrableOn (fun x ↦ x 1 * verticalShift τ ω x) PDE.upperHalfPlane volume ∧
    impulseHalfPlane (verticalShift τ ω) =
      impulseHalfPlane ω + τ * ∫ x in PDE.upperHalfPlane, ω x := by
  let Sτ : Set E2 := {x : E2 | τ < x 1}
  have hmS : MeasurableSet Sτ := measurableSet_snd_gt τ
  have hS_sub : Sτ ⊆ PDE.upperHalfPlane := fun x (hx : τ < x 1) ↦
    PDE.mem_upperHalfPlane_iff.mpr (hτ.trans hx)
  have hrestr : (volume.restrict PDE.upperHalfPlane).restrict Sτ = volume.restrict Sτ := by
    rw [Measure.restrict_restrict hmS, inter_eq_left.mpr hS_sub]
  have hmp_sub := measurePreserving_sub_vertical τ
  let eSub : E2 ≃ₜ E2 := Homeomorph.subRight (!₂[0, τ] : E2)
  have hnn_S : ∀ᵐ y ∂volume.restrict Sτ, 0 ≤ ω (y - !₂[0, τ]) :=
    hmp_sub.quasiMeasurePreserving.ae hω_nn
  have hnn : ∀ᵐ y ∂volume.restrict PDE.upperHalfPlane, 0 ≤ verticalShift τ ω y := by
    rw [← hrestr, ae_restrict_iff' hmS] at hnn_S
    filter_upwards [hnn_S] with y hy
    rw [verticalShift_eq_indicator]
    by_cases hys : y ∈ Sτ
    · rw [indicator_of_mem hys]; exact hy hys
    · rw [indicator_of_notMem hys]
  have hmem1 : MemLp (verticalShift τ ω) 1 (volume.restrict PDE.upperHalfPlane) := by
    rw [verticalShift_eq_indicator, memLp_indicator_iff_restrict hmS.nullMeasurableSet, hrestr]
    exact hω1.comp_measurePreserving hmp_sub
  have hmem2 : MemLp (verticalShift τ ω) 2 (volume.restrict PDE.upperHalfPlane) := by
    rw [verticalShift_eq_indicator, memLp_indicator_iff_restrict hmS.nullMeasurableSet, hrestr]
    exact hω2.comp_measurePreserving hmp_sub
  have hint_eq : (∫ y in PDE.upperHalfPlane, verticalShift τ ω y) =
      ∫ x in PDE.upperHalfPlane, ω x := by
    rw [verticalShift_eq_indicator, integral_indicator hmS, hrestr]
    exact hmp_sub.integral_comp eSub.measurableEmbedding ω
  have hsq_eq : (∫ y in PDE.upperHalfPlane, (verticalShift τ ω y) ^ 2) =
      ∫ x in PDE.upperHalfPlane, (ω x) ^ 2 := by
    have hsq_ind : (fun y : E2 ↦ (verticalShift τ ω y) ^ 2) =
        Sτ.indicator (fun y ↦ (ω (y - !₂[0, τ])) ^ 2) := by
      ext y
      by_cases hys : τ < y 1 <;> simp [verticalShift_apply, Sτ, hys]
    rw [hsq_ind, integral_indicator hmS, hrestr]
    exact hmp_sub.integral_comp eSub.measurableEmbedding (fun x ↦ (ω x) ^ 2)
  have hω_int : IntegrableOn ω PDE.upperHalfPlane volume := memLp_one_iff_integrable.mp hω1
  let g : E2 → ℝ := fun x ↦ x 1 * ω x + τ * ω x
  have hg_int : Integrable g (volume.restrict PDE.upperHalfPlane) :=
    himp.add (hω_int.const_mul τ)
  have hw_ind : (fun y : E2 ↦ y 1 * verticalShift τ ω y) =
      Sτ.indicator (fun y ↦ g (y - !₂[0, τ])) := by
    ext y
    by_cases hys : τ < y 1
    · have hys' : y ∈ Sτ := hys
      rw [indicator_of_mem hys']
      simp only [verticalShift_apply, hys, ↓reduceIte, g, PiLp.sub_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      ring
    · have hys' : y ∉ Sτ := hys
      rw [indicator_of_notMem hys']
      simp [verticalShift_apply, hys]
  have himp_shift : IntegrableOn (fun y ↦ y 1 * verticalShift τ ω y) PDE.upperHalfPlane volume := by
    rw [IntegrableOn, hw_ind, integrable_indicator_iff hmS, IntegrableOn, hrestr]
    exact (hmp_sub.integrable_comp_emb eSub.measurableEmbedding).mpr hg_int
  have himp_eq : impulseHalfPlane (verticalShift τ ω) =
      impulseHalfPlane ω + τ * ∫ x in PDE.upperHalfPlane, ω x := by
    rw [impulseHalfPlane_def, hw_ind, integral_indicator hmS, hrestr,
      hmp_sub.integral_comp eSub.measurableEmbedding g,
      integral_add himp (hω_int.const_mul τ), integral_const_mul, ← impulseHalfPlane_def]
  exact ⟨hnn, hmem1, hmem2, hint_eq, hsq_eq, himp_shift, himp_eq⟩

/-- Strict upward shift monotonicity of `PDE.besselKineticEnergy` and `qgswEnergy` for any
almost-everywhere nonnegative `ω ∈ L¹(Π) ∩ L²(Π)` with `0 < ∫_Π ω` and `0 < τ`. -/
theorem qgswEnergy_lt_verticalShift {τ : ℝ} (hτ : 0 < τ) {ω : E2 → ℝ}
    (hω_nn : ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω x)
    (hω1 : MemLp ω 1 (volume.restrict PDE.upperHalfPlane))
    (hω2 : MemLp ω 2 (volume.restrict PDE.upperHalfPlane))
    (himp : IntegrableOn (fun x ↦ x 1 * ω x) PDE.upperHalfPlane volume)
    (hmass_pos : 0 < ∫ x in PDE.upperHalfPlane, ω x) :
    PDE.besselKineticEnergy ω < PDE.besselKineticEnergy (verticalShift τ ω) ∧
      ∀ lam : ℝ, qgswEnergy lam ω < qgswEnergy lam (verticalShift τ ω) := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  let Sτ : Set E2 := {x : E2 | τ < x 1}
  let vτ : E2 := !₂[0, τ]
  have hmS : MeasurableSet Sτ := measurableSet_snd_gt τ
  have hS_sub : Sτ ⊆ PDE.upperHalfPlane := fun x (hx : τ < x 1) ↦
    PDE.mem_upperHalfPlane_iff.mpr (hτ.trans hx)
  have hrestr : μU.restrict Sτ = volume.restrict Sτ := by
    dsimp only [μU]; rw [Measure.restrict_restrict hmS, inter_eq_left.mpr hS_sub]
  obtain ⟨_, hmem1, hmem2, _, hsq_eq, _, _⟩ := verticalShift_properties hτ hω_nn hω1 hω2 himp
  have hmp_add := measurePreserving_add_vertical τ
  have hmp_prod : MeasurePreserving (fun q : E2 × E2 ↦ (q.1 + vτ, q.2 + vτ))
      (μU.prod μU) ((volume.restrict Sτ).prod (volume.restrict Sτ)) :=
    hmp_add.prod hmp_add
  let eAdd : E2 ≃ₜ E2 := Homeomorph.addRight vτ
  let eProd : E2 × E2 ≃ₜ E2 × E2 := eAdd.prodCongr eAdd
  have hprod_restr : (μU.prod μU).restrict (Sτ ×ˢ Sτ) =
      (volume.restrict Sτ).prod (volume.restrict Sτ) := by
    rw [← Measure.prod_restrict, hrestr]
  have hshift_ind : (fun p : E2 × E2 ↦
        verticalShift τ ω p.1 * PDE.besselGreenHalfPlane p.1 p.2 * verticalShift τ ω p.2) =
      (Sτ ×ˢ Sτ).indicator
        (fun p ↦ ω (p.1 - vτ) * PDE.besselGreenHalfPlane p.1 p.2 * ω (p.2 - vτ)) := by
    ext ⟨x, y⟩
    by_cases hx : τ < x 1 <;> by_cases hy : τ < y 1 <;>
      simp [verticalShift_apply, Sτ, hx, hy, mem_prod, vτ]
  let F_shift : E2 × E2 → ℝ := fun q ↦
    ω q.1 * PDE.besselGreenHalfPlane (q.1 + vτ) (q.2 + vτ) * ω q.2
  have hcomp_eq : ((fun p : E2 × E2 ↦
        ω (p.1 - vτ) * PDE.besselGreenHalfPlane p.1 p.2 * ω (p.2 - vτ)) ∘ eProd) = F_shift := by
    ext ⟨x, y⟩
    simp [eProd, eAdd, F_shift, add_sub_cancel_right]
  have hint_raw := integrable_besselGreenHalfPlane_prod hmem1 hmem2
  rw [hshift_ind, integrable_indicator_iff (hmS.prod hmS), IntegrableOn] at hint_raw
  change Integrable _ ((μU.prod μU).restrict (Sτ ×ˢ Sτ)) at hint_raw
  rw [hprod_restr] at hint_raw
  have hint_Fshift : Integrable F_shift (μU.prod μU) := by
    rw [← hcomp_eq]
    exact (hmp_prod.integrable_comp_emb eProd.measurableEmbedding).mpr hint_raw
  have hint_Forig := integrable_besselGreenHalfPlane_prod hω1 hω2
  have hkin_shift_eq : 2 * PDE.besselKineticEnergy (verticalShift τ ω) =
      ∫ q, F_shift q ∂(μU.prod μU) := by
    have h2 : 2 * PDE.besselKineticEnergy (verticalShift τ ω) =
        ∫ p, verticalShift τ ω p.1 * PDE.besselGreenHalfPlane p.1 p.2 * verticalShift τ ω p.2
          ∂(μU.prod μU) := by
      rw [besselKineticEnergy_eq_half_prod_integral hmem1 hmem2]
      ring
    rw [h2, hshift_ind, integral_indicator (hmS.prod hmS), hprod_restr,
      ← hmp_prod.integral_comp eProd.measurableEmbedding]
    simp [F_shift, add_sub_cancel_right]
  have hkin_orig_eq : 2 * PDE.besselKineticEnergy ω =
      ∫ q, ω q.1 * PDE.besselGreenHalfPlane q.1 q.2 * ω q.2 ∂(μU.prod μU) := by
    rw [besselKineticEnergy_eq_half_prod_integral hω1 hω2]
    ring
  let ΔF : E2 × E2 → ℝ := fun q ↦
    ω q.1 * (PDE.besselGreenHalfPlane (q.1 + vτ) (q.2 + vτ) -
      PDE.besselGreenHalfPlane q.1 q.2) * ω q.2
  have hΔF_int : Integrable ΔF (μU.prod μU) := by
    have hsub : ΔF = fun q ↦ F_shift q - ω q.1 * PDE.besselGreenHalfPlane q.1 q.2 * ω q.2 := by
      ext q; dsimp only [ΔF, F_shift]; ring
    rw [hsub]
    exact hint_Fshift.sub hint_Forig
  have hdiff_eq : 2 * (PDE.besselKineticEnergy (verticalShift τ ω) - PDE.besselKineticEnergy ω) =
      ∫ q, ΔF q ∂(μU.prod μU) := by
    rw [mul_sub, hkin_shift_eq, hkin_orig_eq, ← integral_sub hint_Fshift hint_Forig]
    exact integral_congr_ae (Eventually.of_forall fun q ↦ by dsimp only [ΔF, F_shift]; ring)
  have hU_mem : ∀ᵐ x ∂μU, x ∈ PDE.upperHalfPlane := ae_restrict_mem PDE.measurableSet_upperHalfPlane
  have hprod_ae : ∀ᵐ q ∂(μU.prod μU),
      (0 ≤ ω q.1 ∧ q.1 ∈ PDE.upperHalfPlane) ∧ (0 ≤ ω q.2 ∧ q.2 ∈ PDE.upperHalfPlane) :=
    (Measure.quasiMeasurePreserving_fst.ae (hω_nn.and hU_mem)).and
      (Measure.quasiMeasurePreserving_snd.ae (hω_nn.and hU_mem))
  have hΔF_nn : 0 ≤ᵐ[μU.prod μU] ΔF := by
    filter_upwards [hprod_ae] with ⟨x, y⟩ ⟨⟨hx_nn, hxU⟩, ⟨hy_nn, hyU⟩⟩
    have hG_lt := PDE.besselGreenHalfPlane_strictMono_vertical_shift hxU hyU hτ
    exact mul_nonneg (mul_nonneg hx_nn (sub_pos.mpr hG_lt).le) hy_nn
  have hω_int : Integrable ω μU := memLp_one_iff_integrable.mp hω1
  let ω₀ : E2 → ℝ := hω1.aestronglyMeasurable.mk ω
  have hmk : ω =ᵐ[μU] ω₀ := hω1.aestronglyMeasurable.ae_eq_mk
  let P₀ : Set E2 := {x : E2 | 0 < ω₀ x}
  have hP₀_pos : 0 < μU P₀ := by
    by_contra h0
    have hμ0 : μU P₀ = 0 := le_antisymm (not_lt.mp h0) bot_le
    have hle0 : ω ≤ᵐ[μU] 0 := by
      filter_upwards [hmk, measure_eq_zero_iff_ae_notMem.mp hμ0] with x hx hx_not
      rw [hx]
      exact not_lt.mp hx_not
    have hae0 : ω =ᵐ[μU] 0 := Filter.EventuallyLE.antisymm hle0 hω_nn
    have hint0 : ∫ x, ω x ∂μU = 0 := by rw [integral_congr_ae hae0]; simp
    exact hmass_pos.ne' hint0
  have hsupp_pos : 0 < (μU.prod μU) (Function.support ΔF) := by
    have hprod_pos : 0 < (μU.prod μU) (P₀ ×ˢ P₀) := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos hP₀_pos.ne' hP₀_pos.ne'
    have hnull : ∀ᵐ q ∂(μU.prod μU),
        (ω q.1 = ω₀ q.1 ∧ q.1 ∈ PDE.upperHalfPlane) ∧
        (ω q.2 = ω₀ q.2 ∧ q.2 ∈ PDE.upperHalfPlane) :=
      (Measure.quasiMeasurePreserving_fst.ae (hmk.and hU_mem)).and
        (Measure.quasiMeasurePreserving_snd.ae (hmk.and hU_mem))
    let G_good : Set (E2 × E2) :=
      {q | (ω q.1 = ω₀ q.1 ∧ q.1 ∈ PDE.upperHalfPlane) ∧
        (ω q.2 = ω₀ q.2 ∧ q.2 ∈ PDE.upperHalfPlane)}
    have hcompl0 : (μU.prod μU) G_goodᶜ = 0 := mem_ae_iff.mp hnull
    have hsub_supp : (P₀ ×ˢ P₀) \ G_goodᶜ ⊆ Function.support ΔF := by
      rintro ⟨x, y⟩ ⟨⟨hxP, hyP⟩, hgood⟩
      have hgood' : (x, y) ∈ G_good := not_not.mp hgood
      obtain ⟨⟨hx_eq, hxU⟩, ⟨hy_eq, hyU⟩⟩ := hgood'
      rw [Function.mem_support]
      dsimp only [ΔF]
      have hx_pos : 0 < ω x := hx_eq.symm ▸ hxP
      have hy_pos : 0 < ω y := hy_eq.symm ▸ hyP
      have hG_pos : 0 < PDE.besselGreenHalfPlane (x + vτ) (y + vτ) -
          PDE.besselGreenHalfPlane x y :=
        sub_pos.mpr (PDE.besselGreenHalfPlane_strictMono_vertical_shift hxU hyU hτ)
      exact (mul_pos (mul_pos hx_pos hG_pos) hy_pos).ne'
    have hmeas_eq : (μU.prod μU) ((P₀ ×ˢ P₀) \ G_goodᶜ) = (μU.prod μU) (P₀ ×ˢ P₀) :=
      measure_sdiff_null hcompl0
    exact (hmeas_eq ▸ hprod_pos).trans_le (measure_mono hsub_supp)
  have hΔF_pos : 0 < ∫ q, ΔF q ∂(μU.prod μU) :=
    (integral_pos_iff_support_of_nonneg_ae hΔF_nn hΔF_int).mpr hsupp_pos
  have hE_lt : PDE.besselKineticEnergy ω < PDE.besselKineticEnergy (verticalShift τ ω) := by
    linarith
  refine ⟨hE_lt, fun lam ↦ ?_⟩
  rw [qgswEnergy_apply, qgswEnergy_apply, hsq_eq]
  linarith

end Papers.arxiv_2206_02174

end
