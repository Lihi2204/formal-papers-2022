module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v2),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_02174.Multiplier.CramerVariation

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Section 4: Euler–Lagrange Multipliers and Large-Mass Multiplier Reduction

Establishes the constrained Euler–Lagrange multiplier characterization for every maximizer
`ω ∈ maximizerSet μ ν lam` over all `1 < lam`, `0 < μ`, and `0 < ν`, together with the strict
mass slack `(∫_Π ω) < ν` and the vanishing of the mass multiplier `γ = 0` (with `0 < W`) when
`thresholdNu lam μ ≤ ν`, for Section 4 (`\label{sect3}`, Lemmas `4.1`–`4.2`) of Shanfa Lai,
Guolin Qin, and Weicheng Zhan, *Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations* (`main.tex`,
`arXiv:2206.02174v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2206.02174».lemma_4_1_euler_lagrange`: existence and uniqueness of multipliers
  `W ≥ 0` and `γ ≥ 0` such that `ω =ᵐ lam * max (𝒢ω - W x₂ - γ) 0` on `Π`.
* `Papers.«arxiv-2206.02174».pos_W_and_energy_eq_of_gamma_zero`: exact energy-impulse relation
  `2 * qgswEnergy lam ω = W * μ` and strict positivity `0 < W` whenever `γ = 0`.
* `Papers.«arxiv-2206.02174».lemma_4_2_multiplier_gamma_zero_W_pos`,
  `Papers.«arxiv-2206.02174».lemma_4_2_exists_nu_multiplier_gamma_zero_W_pos`: strict mass
  inequality `(∫_Π ω) < ν` and multiplier reduction `0 < W ∧ γ = 0` for `thresholdNu lam μ ≤ ν`.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v2`, Section 4 / `\label{sect3}`):
  - Lemma `4.1` (`\label{lm3.1}`, equation `(4.1)` / `\label{3.1}`, lines 765–835):
    `lemma_4_1_euler_lagrange`.
  - Lemma `4.2` (`\label{lm3.2}`, equations `(4.2)`–`(4.3)` / `\label{eq3.2}`–`\label{eq3.3}`,
    lines 838–884): `lemma_4_2_multiplier_gamma_zero_W_pos`,
    `lemma_4_2_exists_nu_multiplier_gamma_zero_W_pos`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PDE Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2206_02174

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Spatial-tail bounds for `0 ≤ γ` and `0 ≤ W`, and Lemma 4.1 -/

private lemma exists_radius_setIntegral_tail_lt {ω : E2 → ℝ}
    (hω1 : MemLp ω 1 (volume.restrict PDE.upperHalfPlane))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R₁ > 0, ∫ x in PDE.upperHalfPlane ∩ {x : E2 | R₁ ≤ ‖x‖}, ω x < ε := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  have hω_int : Integrable ω μU := memLp_one_iff_integrable.mp hω1
  have htend : Tendsto (fun R : ℝ ↦ ∫ x, (Metric.ball 0 R)ᶜ.indicator ω x ∂μU) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : E2, (0 : ℝ) ∂μU by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖ω x‖)
      (Eventually.of_forall fun R ↦
        hω_int.aestronglyMeasurable.indicator measurableSet_ball.compl)
      (Eventually.of_forall fun R ↦ Eventually.of_forall fun x ↦
        norm_indicator_le_norm_self _ _)
      hω_int.norm (Eventually.of_forall fun x ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ‖x‖] with R hR
    have hxB : x ∈ Metric.ball (0 : E2) R := by simpa using hR
    simp [hxB]
  obtain ⟨R₁, hR₁_pos, hlt⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (htend.eventually (Iio_mem_nhds hε))).exists
  refine ⟨R₁, hR₁_pos, ?_⟩
  let T : Set E2 := PDE.upperHalfPlane ∩ {x : E2 | R₁ ≤ ‖x‖}
  have hmT : MeasurableSet T :=
    PDE.measurableSet_upperHalfPlane.inter
      (measurableSet_le measurable_const continuous_norm.measurable)
  have heq : ∫ x in T, ω x = ∫ x, (Metric.ball 0 R₁)ᶜ.indicator ω x ∂μU := by
    have hind : (Metric.ball 0 R₁)ᶜ.indicator ω =ᵐ[μU] T.indicator ω := by
      filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane] with x hxU
      by_cases hRx : R₁ ≤ ‖x‖
      · have hnotB : x ∉ Metric.ball (0 : E2) R₁ := by simpa [mem_ball_zero_iff] using hRx
        have hxT : x ∈ T := ⟨hxU, hRx⟩
        rw [indicator_of_mem hnotB, indicator_of_mem hxT]
      · have hxB : x ∈ Metric.ball (0 : E2) R₁ := by
          simpa [mem_ball_zero_iff] using not_le.mp hRx
        have hxT : x ∉ T := fun h ↦ hRx h.2
        rw [indicator_of_notMem (notMem_compl_iff.mpr hxB), indicator_of_notMem hxT]
    rw [integral_congr_ae hind, integral_indicator hmT, Measure.restrict_restrict hmT,
      inter_eq_left.mpr inter_subset_left]
  exact heq.trans_lt hlt

private lemma nonneg_gamma_and_W_of_euler_lagrange {lam W γ : ℝ} (hlam : 1 < lam)
    {ω : E2 → ℝ} (hω_nn : ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω x)
    (hω1 : MemLp ω 1 (volume.restrict PDE.upperHalfPlane))
    (hω2 : MemLp ω 2 (volume.restrict PDE.upperHalfPlane))
    (haeeq : ω =ᵐ[volume.restrict PDE.upperHalfPlane]
      fun x ↦ lam * max (PDE.besselPotentialHalfPlane ω x - W * x 1 - γ) 0) :
    0 ≤ W ∧ 0 ≤ γ := by
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hω_int : IntegrableOn ω PDE.upperHalfPlane volume := memLp_one_iff_integrable.mp hω1
  have hγ_nn : 0 ≤ γ := by
    by_contra! hγ_neg
    set ε : ℝ := -γ / 4
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨R_pot, _, hpot⟩ :=
      PDE.exists_norm_ge_abs_besselPotentialHalfPlane_lt hω1 hω2 ε hε
    obtain ⟨R₁, _, htail⟩ := exists_radius_setIntegral_tail_lt hω1
      (ε := lam * ε) (by positivity)
    obtain ⟨n, hn⟩ := exists_nat_gt (max (max R_pot R₁) (|W| / ε))
    have hn_ge_pot : R_pot ≤ (n : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hn.le
    have hn_ge_R1 : R₁ ≤ (n : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hn.le
    have hW_small : |W| * (1 / ((n : ℝ) + 1)) < ε := by
      have hgt : |W| / ε < (n : ℝ) + 1 :=
        ((le_max_right _ _).trans_lt hn).trans (lt_add_one _)
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      exact ((div_lt_iff₀ hε).mp hgt).trans_eq (mul_comm _ _)
    let B : Set E2 :=
      (({x | (n : ℝ) < x 0} ∩ {x | x 0 < (n : ℝ) + ((n : ℝ) + 1)}) ∩ {x | 0 < x 1}) ∩
        {x | x 1 < 1 / ((n : ℝ) + 1)}
    have hBm : MeasurableSet B :=
      (((measurableSet_lt measurable_const
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).inter
          (measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
            measurable_const)).inter
        (measurableSet_lt measurable_const
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable)).inter
        (measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
          measurable_const)
    have hB_sub_T : B ⊆ PDE.upperHalfPlane ∩ {x : E2 | R₁ ≤ ‖x‖} := by
      rintro x ⟨⟨⟨hx0_lo : (n : ℝ) < x 0, _⟩, hx1_lo : 0 < x 1⟩, _⟩
      refine ⟨PDE.mem_upperHalfPlane_iff.mpr hx1_lo, hn_ge_R1.trans ?_⟩
      have hle1 : (n : ℝ) ≤ |x 0| := hx0_lo.le.trans (le_abs_self _)
      have hle2 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
      exact hle1.trans hle2
    have hB_vol : volume B = 1 := by
      let e : ℝ × ℝ ≃ᵐ E2 :=
        (MeasurableEquiv.finTwoArrow).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
      have hmp : MeasurePreserving e (volume.prod volume) volume := by
        have h2 : MeasurePreserving (@MeasurableEquiv.finTwoArrow ℝ _).symm
            (volume.prod volume) volume := by
          rw [← Measure.volume_eq_prod]; exact (volume_preserving_finTwoArrow ℝ).symm
        exact (PiLp.volume_preserving_toLp (Fin 2)).comp h2
      have hpre : e ⁻¹' B =
          Ioo (n : ℝ) ((n : ℝ) + ((n : ℝ) + 1)) ×ˢ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) := by
        ext ⟨a, b⟩
        simp only [B, mem_preimage, mem_inter_iff, mem_prod, mem_Ioo, Set.mem_ofPred_eq]
        change (((n : ℝ) < a ∧ a < (n : ℝ) + ((n : ℝ) + 1)) ∧ 0 < b) ∧ b < 1 / ((n : ℝ) + 1) ↔
          ((n : ℝ) < a ∧ a < (n : ℝ) + ((n : ℝ) + 1)) ∧ 0 < b ∧ b < 1 / ((n : ℝ) + 1)
        tauto
      rw [← hmp.map_eq, Measure.map_apply e.measurable hBm, hpre, Measure.prod_prod,
        Real.volume_Ioo, Real.volume_Ioo, add_sub_cancel_left, sub_zero,
        ← ENNReal.ofReal_mul (by positivity)]
      have hmul : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1 := by field_simp
      rw [hmul, ENNReal.ofReal_one]
    have hae_B : ∀ᵐ x ∂volume.restrict B, 2 * lam * ε ≤ ω x := by
      have hBU : B ⊆ PDE.upperHalfPlane := fun _ hx ↦ (hB_sub_T hx).1
      have hae' : ω =ᵐ[volume.restrict B]
          fun x ↦ lam * max (PDE.besselPotentialHalfPlane ω x - W * x 1 - γ) 0 :=
        ae_mono (Measure.restrict_mono hBU le_rfl) haeeq
      filter_upwards [ae_restrict_mem hBm, hae'] with x hxB hx_eq
      rcases hxB with ⟨⟨⟨hx0_lo : (n : ℝ) < x 0, _⟩, hx1_lo : 0 < x 1⟩,
        hx1_hi : x 1 < 1 / ((n : ℝ) + 1)⟩
      have hnorm_ge : R_pot ≤ ‖x‖ := by
        have hle1 : (n : ℝ) ≤ |x 0| := hx0_lo.le.trans (le_abs_self _)
        have hle2 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
        exact hn_ge_pot.trans (hle1.trans hle2)
      have hp := hpot x (PDE.mem_upperHalfPlane_iff.mpr hx1_lo) hnorm_ge
      have hp_lo : -ε < PDE.besselPotentialHalfPlane ω x := neg_lt_of_abs_lt hp
      have hW_ub : |W * x 1| < ε := by
        rw [abs_mul, abs_of_pos hx1_lo]
        exact (mul_le_mul_of_nonneg_left hx1_hi.le (abs_nonneg W)).trans_lt hW_small
      have hWx_lo : -ε < -W * x 1 := by linarith [(abs_lt.mp hW_ub).2]
      have hpsi_gt : 2 * ε < PDE.besselPotentialHalfPlane ω x - W * x 1 - γ := by
        dsimp only [ε] at hp_lo hWx_lo ⊢; linarith
      rw [hx_eq, max_eq_left (by linarith)]
      nlinarith
    have hB_lt : volume B < ∞ := by rw [hB_vol]; exact ENNReal.one_lt_top
    have hint_B : IntegrableOn ω B volume := hω_int.mono_set fun _ hx ↦ (hB_sub_T hx).1
    have hlb : 2 * lam * ε ≤ ∫ x in B, ω x := by
      have hc_int : IntegrableOn (fun _ : E2 ↦ 2 * lam * ε) B volume :=
        integrableOn_const (hs := hB_lt.ne)
      have hc := integral_mono_ae hc_int hint_B hae_B
      rwa [setIntegral_const, measureReal_def, hB_vol, ENNReal.toReal_one, one_smul] at hc
    have hub : (∫ x in B, ω x) ≤ ∫ x in PDE.upperHalfPlane ∩ {x : E2 | R₁ ≤ ‖x‖}, ω x := by
      refine setIntegral_mono_set (hω_int.mono_set inter_subset_left) ?_ hB_sub_T.eventuallySubset
      exact ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hω_nn
    linarith [htail, mul_pos hlam_pos hε]
  refine ⟨?_, hγ_nn⟩
  by_contra! hW_neg
  have hnegW : 0 < -W := neg_pos.mpr hW_neg
  obtain ⟨R_pot, _, hpot⟩ :=
    PDE.exists_norm_ge_abs_besselPotentialHalfPlane_lt hω1 hω2 1 zero_lt_one
  obtain ⟨R₁, _, htail⟩ := exists_radius_setIntegral_tail_lt hω1
    (ε := lam * π / 2) (by positivity)
  set Y : ℝ := max (max R_pot R₁) ((|γ| + 2) / (-W)) + 2
  have hY_gt1 : 1 < Y := by
    have hm : 0 ≤ max (max R_pot R₁) ((|γ| + 2) / (-W)) :=
      (div_pos (by positivity) hnegW).le.trans (le_max_right _ _)
    dsimp only [Y]; linarith
  let B : Set E2 := Metric.ball (!₂[0, Y] : E2) 1
  have hB_coord : ∀ x ∈ B, Y - 1 < x 1 := fun x hx ↦ by
    have hsq : |x 1 - Y| ^ 2 ≤ ‖x - (!₂[0, Y] : E2)‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]
      simp only [PiLp.sub_apply]
      change (x 1 - Y) ^ 2 ≤ (x 0 - 0) ^ 2 + (x 1 - Y) ^ 2
      nlinarith [sq_nonneg (x 0 - 0)]
    have habs : |x 1 - Y| < 1 := (le_of_sq_le_sq hsq (norm_nonneg _)).trans_lt (mem_ball.mp hx)
    linarith [(abs_lt.mp habs).1]
  have hB_sub_T : B ⊆ PDE.upperHalfPlane ∩ {x : E2 | R₁ ≤ ‖x‖} := fun x hx ↦ by
    have hx1 : Y - 1 < x 1 := hB_coord x hx
    have hx1_pos : 0 < x 1 := by linarith
    refine ⟨PDE.mem_upperHalfPlane_iff.mpr hx1_pos, ?_⟩
    have hm : R₁ ≤ max (max R_pot R₁) ((|γ| + 2) / (-W)) :=
      (le_max_right _ _).trans (le_max_left _ _)
    have h1 : x 1 ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs, abs_of_pos hx1_pos] using PiLp.norm_apply_le x 1
    change R₁ ≤ ‖x‖; dsimp only [Y] at hx1; linarith
  have hae_B : ∀ᵐ x ∂volume.restrict B, lam ≤ ω x := by
    have hBU : B ⊆ PDE.upperHalfPlane := fun _ hx ↦ (hB_sub_T hx).1
    have hae' : ω =ᵐ[volume.restrict B]
        fun x ↦ lam * max (PDE.besselPotentialHalfPlane ω x - W * x 1 - γ) 0 :=
      ae_mono (Measure.restrict_mono hBU le_rfl) haeeq
    filter_upwards [ae_restrict_mem measurableSet_ball, hae'] with x hxB hx_eq
    have hx1 : Y - 1 < x 1 := hB_coord x hxB
    have hx1_pos : 0 < x 1 := by linarith
    have hnorm_ge : R_pot ≤ ‖x‖ := by
      have hm : R_pot ≤ max (max R_pot R₁) ((|γ| + 2) / (-W)) :=
        (le_max_left _ _).trans (le_max_left _ _)
      have h1 : x 1 ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs, abs_of_pos hx1_pos] using PiLp.norm_apply_le x 1
      dsimp only [Y] at hx1; linarith
    have hp_lo : -1 < PDE.besselPotentialHalfPlane ω x :=
      neg_lt_of_abs_lt (hpot x (PDE.mem_upperHalfPlane_iff.mpr hx1_pos) hnorm_ge)
    have hWY : |γ| + 2 < -W * x 1 := by
      have hm : (|γ| + 2) / (-W) < Y - 1 := by
        have hle := le_max_right (max R_pot R₁) ((|γ| + 2) / (-W))
        dsimp only [Y]; linarith
      have h1 : |γ| + 2 < (Y - 1) * (-W) := (div_lt_iff₀ hnegW).mp hm
      nlinarith
    have hpsi_gt : 1 ≤ PDE.besselPotentialHalfPlane ω x - W * x 1 - γ := by
      linarith [le_abs_self γ]
    rw [hx_eq, max_eq_left (zero_le_one.trans hpsi_gt)]
    nlinarith
  have hint_B : IntegrableOn ω B volume := hω_int.mono_set fun _ hx ↦ (hB_sub_T hx).1
  have hB_vol : (volume B).toReal = π := by
    rw [EuclideanSpace.volume_ball_fin_two (!₂[0, Y] : E2) 1, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
      ENNReal.toReal_ofReal Real.pi_pos.le]
    ring
  have hlb : lam * π ≤ ∫ x in B, ω x := by
    have hc_int : IntegrableOn (fun _ : E2 ↦ lam) B volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have hc := integral_mono_ae hc_int hint_B hae_B
    rwa [setIntegral_const, measureReal_def, hB_vol, smul_eq_mul, mul_comm] at hc
  have hub : (∫ x in B, ω x) ≤ ∫ x in PDE.upperHalfPlane ∩ {x : E2 | R₁ ≤ ‖x‖}, ω x := by
    refine setIntegral_mono_set (hω_int.mono_set inter_subset_left) ?_ hB_sub_T.eventuallySubset
    exact ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hω_nn
  nlinarith [htail, Real.pi_pos, hlam_pos]

/-- Every maximizer `ω ∈ maximizerSet μ ν lam` (`1 < lam`, `0 < μ`, `0 < ν`) satisfies the
semilinear Euler–Lagrange equation `ω =ᵐ lam * max (𝒢ω - W x₂ - γ) 0` on `PDE.upperHalfPlane` for
a unique pair of nonnegative multipliers `(W, γ)`. -/
theorem lemma_4_1_euler_lagrange {lam μ ν : ℝ} (hlam : 1 < lam) (hμ : 0 < μ) (hν : 0 < ν)
    {ω : E2 → ℝ} (hω : ω ∈ maximizerSet μ ν lam) :
    ∃! p : ℝ × ℝ, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
      (ω =ᵐ[volume.restrict PDE.upperHalfPlane]
        fun x ↦ lam * max (PDE.besselPotentialHalfPlane ω x - p.1 * x 1 - p.2) 0) := by
  obtain ⟨⟨W, γ⟩, haeeq, huniq_raw⟩ := exists_euler_lagrange_raw_and_unique hlam hμ hν hω
  have hω_adm := mem_admissibleSet_iff.mp (mem_maximizerSet_iff.mp hω).1
  obtain ⟨hω2, hω1, -, hω_nn, -, -⟩ := hω_adm
  obtain ⟨hW_nn, hγ_nn⟩ := nonneg_gamma_and_W_of_euler_lagrange hlam hω_nn hω1 hω2 haeeq
  exact ⟨(W, γ), ⟨hW_nn, hγ_nn, haeeq⟩, fun p hp ↦ huniq_raw p hp.2.2⟩

/-! ### 2. Energy-impulse identity at `γ = 0` and Lemma 4.2 -/

/-- When a maximizer `ω ∈ maximizerSet μ ν lam` (`1 < lam`, `0 < μ`, `0 < ν`) satisfies
`ω =ᵐ lam * max (𝒢ω - W x₂) 0` on `PDE.upperHalfPlane`, its variational energy satisfies
`2 * qgswEnergy lam ω = W * μ` and `0 < W`. -/
theorem pos_W_and_energy_eq_of_gamma_zero {lam μ ν W : ℝ} (hlam : 1 < lam) (hμ : 0 < μ)
    (hν : 0 < ν) {ω : E2 → ℝ} (hω : ω ∈ maximizerSet μ ν lam)
    (haeeq : ω =ᵐ[volume.restrict PDE.upperHalfPlane]
      fun x ↦ lam * max (PDE.besselPotentialHalfPlane ω x - W * x 1) 0) :
    0 < W ∧ 2 * qgswEnergy lam ω = W * μ := by
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  obtain ⟨-, -, hS_pos, -⟩ := supEnergy_pos_and_le hlam hμ hν
  rw [mem_maximizerSet_iff] at hω
  obtain ⟨hω_adm, hω_sup⟩ := hω
  rw [mem_admissibleSet_iff] at hω_adm
  obtain ⟨hω2, hω1, _, -, himp_eq, -⟩ := hω_adm
  have hi1 : IntegrableOn (fun x ↦ ω x * PDE.besselPotentialHalfPlane ω x)
      PDE.upperHalfPlane volume := PDE.integrableOn_mul_besselPotentialHalfPlane hω1 hω1 hω2
  have hi2 : IntegrableOn (fun x ↦ (1 / lam) * (ω x) ^ 2) PDE.upperHalfPlane volume :=
    hω2.integrable_sq.const_mul (1 / lam)
  have h2E : 2 * qgswEnergy lam ω = W * μ := by
    have hlhs : 2 * qgswEnergy lam ω =
        ∫ x in PDE.upperHalfPlane,
          (ω x * PDE.besselPotentialHalfPlane ω x - (1 / lam) * (ω x) ^ 2) := by
      rw [qgswEnergy_apply, PDE.besselKineticEnergy_def,
        integral_sub (f := fun x ↦ ω x * PDE.besselPotentialHalfPlane ω x)
          (g := fun x ↦ (1 / lam) * (ω x) ^ 2) hi1 hi2,
        integral_const_mul]
      field_simp [hlam_pos.ne']
    have hrhs : W * μ = ∫ x in PDE.upperHalfPlane, W * (x 1 * ω x) := by
      rw [← himp_eq, impulseHalfPlane_def, integral_const_mul]
    rw [hlhs, hrhs]
    refine integral_congr_ae (haeeq.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    by_cases hle : PDE.besselPotentialHalfPlane ω x - W * x 1 ≤ 0
    · rw [hx, max_eq_right hle]
      ring
    · push Not at hle
      rw [hx, max_eq_left hle.le]
      field_simp [hlam_pos.ne']
      ring
  have hWM_pos : 0 < W * μ := by linarith [hω_sup]
  exact ⟨pos_of_mul_pos_left hWM_pos hμ.le, h2E⟩

/-- For `1 < lam`, `0 < μ`, and `thresholdNu lam μ ≤ ν`, every maximizer
`ω ∈ maximizerSet μ ν lam` has strict mass slack `(∫_Π ω) < ν`, its unique Euler–Lagrange
multiplier pair `(W, γ)` satisfies `0 < W` and `γ = 0`, and `W` is the unique positive real such
that `ω =ᵐ lam * max (𝒢ω - W x₂) 0` on `PDE.upperHalfPlane`. -/
theorem lemma_4_2_multiplier_gamma_zero_W_pos {lam μ ν : ℝ} (hlam : 1 < lam) (hμ : 0 < μ)
    (hν : thresholdNu lam μ ≤ ν) {ω : E2 → ℝ} (hω : ω ∈ maximizerSet μ ν lam) :
    (∫ x in PDE.upperHalfPlane, ω x) < ν ∧
    (∃! W : ℝ, 0 < W ∧
      (ω =ᵐ[volume.restrict PDE.upperHalfPlane]
        fun x ↦ lam * max (PDE.besselPotentialHalfPlane ω x - W * x 1) 0)) ∧
    (∀ W γ : ℝ, 0 ≤ W → 0 ≤ γ →
      (ω =ᵐ[volume.restrict PDE.upperHalfPlane]
        fun x ↦ lam * max (PDE.besselPotentialHalfPlane ω x - W * x 1 - γ) 0) →
      0 < W ∧ γ = 0) := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hν_pos : 0 < ν := (thresholdNu_pos hlam hμ).trans_le hν
  obtain ⟨⟨W₀, γ₀⟩, ⟨hW₀_nn, hγ₀_nn, haeeq₀_full⟩, huniq⟩ :=
    lemma_4_1_euler_lagrange hlam hμ hν_pos hω
  have hω_adm := (mem_maximizerSet_iff.mp hω).1
  rw [mem_admissibleSet_iff] at hω_adm
  obtain ⟨hω2, hω1, himp_int, hω_nn, himp_eq, hmass_le⟩ := hω_adm
  have hω_int : IntegrableOn ω PDE.upperHalfPlane volume := memLp_one_iff_integrable.mp hω1
  have hmass_lt : (∫ x in PDE.upperHalfPlane, ω x) < ν := by
    set δs : ℝ := 2 * μ / ν
    have hδs_pos : 0 < δs := by dsimp only [δs]; positivity
    let U_lo : Set E2 := {x | 0 < x 1 ∧ x 1 < δs}
    let U_hi : Set E2 := {x | δs ≤ x 1}
    have hUlo_m : MeasurableSet U_lo :=
      (measurableSet_lt measurable_const
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable).inter
        (measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
          measurable_const)
    have hUhi_m : MeasurableSet U_hi :=
      measurableSet_le measurable_const
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
    have hUlo_sub : U_lo ⊆ PDE.upperHalfPlane := fun _ hx ↦ PDE.mem_upperHalfPlane_iff.mpr hx.1
    have hUhi_sub : U_hi ⊆ PDE.upperHalfPlane := fun _ hx ↦
      PDE.mem_upperHalfPlane_iff.mpr (hδs_pos.trans_le hx)
    have hdisj : Disjoint U_lo U_hi :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2
    have hunion : U_lo ∪ U_hi = PDE.upperHalfPlane := by
      ext x
      simp only [mem_union, U_lo, U_hi, Set.mem_ofPred_eq, PDE.mem_upperHalfPlane_iff]
      refine ⟨fun h ↦ h.elim And.left hδs_pos.trans_le, fun hx ↦ ?_⟩
      rcases lt_or_ge (x 1) δs with hlt | hge
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr hge
    have hhi_le : (∫ x in U_hi, ω x) ≤ ν / 2 := by
      have h1 : δs * (∫ x in U_hi, ω x) ≤ ∫ x in U_hi, x 1 * ω x := by
        rw [← integral_const_mul]
        refine integral_mono_ae ((hω_int.mono_set hUhi_sub).const_mul δs)
          (himp_int.mono_set hUhi_sub) ?_
        filter_upwards [ae_restrict_mem hUhi_m,
          ae_mono (Measure.restrict_mono hUhi_sub le_rfl) hω_nn] with x hx hnn
        exact mul_le_mul_of_nonneg_right hx hnn
      have h2 : (∫ x in U_hi, x 1 * ω x) ≤ μ := by
        rw [← himp_eq, impulseHalfPlane_def]
        refine setIntegral_mono_set himp_int ?_ hUhi_sub.eventuallySubset
        filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hω_nn] with x hxU hnn
        exact mul_nonneg (PDE.mem_upperHalfPlane_iff.mp hxU).le hnn
      have h3 : (2 * μ / ν) * (∫ x in U_hi, ω x) ≤ μ := h1.trans h2
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ ν / (2 * μ))
      have hl : (ν / (2 * μ)) * ((2 * μ / ν) * ∫ x in U_hi, ω x) = ∫ x in U_hi, ω x := by
        field_simp [hμ.ne', hν_pos.ne']
      have hr : (ν / (2 * μ)) * μ = ν / 2 := by field_simp [hμ.ne']
      linarith
    set C_strip : ℝ := PDE.exists_const_setIntegral_besselFundamental2D_strip_le.choose
    obtain ⟨hCs_pos, hCs_bound⟩ :=
      PDE.exists_const_setIntegral_besselFundamental2D_strip_le.choose_spec
    have hlo_le : (∫ x in U_lo, ω x) ≤ ν / 4 := by
      let ω₀ : E2 → ℝ := fun x ↦ max (hω1.aestronglyMeasurable.mk ω x) 0
      have hω₀_m : Measurable ω₀ :=
        hω1.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const
      have hω₀_nn : ∀ x, 0 ≤ ω₀ x := fun _ ↦ le_max_right _ _
      have hω_ae : ω =ᵐ[μU] ω₀ := by
        filter_upwards [hω1.aestronglyMeasurable.ae_eq_mk, hω_nn] with x hmk hnn
        dsimp only [ω₀]; rw [← hmk, max_eq_left hnn]
      have hω₀1 : MemLp ω₀ 1 μU := hω1.ae_eq hω_ae
      have hω₀2 : MemLp ω₀ 2 μU := hω2.ae_eq hω_ae
      have hω₀_int : IntegrableOn ω₀ PDE.upperHalfPlane volume := memLp_one_iff_integrable.mp hω₀1
      have hae_lo : ∀ᵐ x ∂volume.restrict U_lo,
          ω₀ x ≤ lam * PDE.besselPotentialHalfPlane ω₀ x := by
        filter_upwards [ae_restrict_mem hUlo_m,
          ae_mono (Measure.restrict_mono hUlo_sub le_rfl) (hω_ae.symm.trans haeeq₀_full)]
          with x hx h_el
        rw [h_el, besselPotentialHalfPlane_congr_ae hω_ae x]
        refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) hlam_pos.le
        · have hWx : 0 ≤ W₀ * x 1 := mul_nonneg hW₀_nn hx.1.le
          linarith
        · exact PDE.besselPotentialHalfPlane_nonneg (Eventually.of_forall hω₀_nn) hx.1.le
      have hlint_lo : ∫⁻ x in U_lo, ENNReal.ofReal (ω₀ x) ≤
          ENNReal.ofReal (lam * (C_strip * δs) * ∫ y in PDE.upperHalfPlane, ω₀ y) := by
        have h1 : ∀ x ∈ U_lo,
            ENNReal.ofReal (lam * PDE.besselPotentialHalfPlane ω₀ x) =
              ENNReal.ofReal lam *
                ∫⁻ y in PDE.upperHalfPlane,
                  ENNReal.ofReal (PDE.besselGreenHalfPlane x y) * ENNReal.ofReal (ω₀ y) := by
          intro x hx
          rw [ENNReal.ofReal_mul hlam_pos.le, PDE.besselPotentialHalfPlane_def,
            ofReal_integral_eq_lintegral_ofReal
              (PDE.integrableOn_besselGreenHalfPlane_mul hω₀1 hω₀2 x)]
          · congr 1
            refine lintegral_congr_ae ?_
            filter_upwards [PDE.ae_besselGreenHalfPlane_nonneg hx.1.le] with y hG
            exact ENNReal.ofReal_mul hG
          · filter_upwards [PDE.ae_besselGreenHalfPlane_nonneg hx.1.le] with y hG
            exact mul_nonneg hG (hω₀_nn y)
        have hprod_aem : AEMeasurable
            (fun p : E2 × E2 ↦
              ENNReal.ofReal (PDE.besselGreenHalfPlane p.1 p.2) * ENNReal.ofReal (ω₀ p.2))
            ((volume.restrict U_lo).prod μU) :=
          ((ENNReal.measurable_ofReal.comp PDE.measurable_besselGreenHalfPlane).mul
            ((ENNReal.measurable_ofReal.comp hω₀_m).comp measurable_snd)).aemeasurable
        have hle1 : ∫⁻ x in U_lo, ENNReal.ofReal (ω₀ x) ≤
            ENNReal.ofReal lam *
              ∫⁻ x in U_lo, ∫⁻ y in PDE.upperHalfPlane,
                ENNReal.ofReal (PDE.besselGreenHalfPlane x y) * ENNReal.ofReal (ω₀ y) := by
          calc ∫⁻ x in U_lo, ENNReal.ofReal (ω₀ x)
              ≤ ∫⁻ x in U_lo, ENNReal.ofReal (lam * PDE.besselPotentialHalfPlane ω₀ x) :=
                lintegral_mono_ae (hae_lo.mono fun x hx ↦ ENNReal.ofReal_le_ofReal hx)
            _ = ∫⁻ x in U_lo, ENNReal.ofReal lam *
                  ∫⁻ y in PDE.upperHalfPlane,
                    ENNReal.ofReal (PDE.besselGreenHalfPlane x y) * ENNReal.ofReal (ω₀ y) :=
                setLIntegral_congr_fun hUlo_m fun x hx ↦ h1 x hx
            _ = _ := lintegral_const_mul'' _ hprod_aem.lintegral_prod_right'
        have hswap := lintegral_lintegral_swap
          (μ := volume.restrict U_lo) (ν := μU)
          (f := fun x y ↦ ENNReal.ofReal (PDE.besselGreenHalfPlane x y) * ENNReal.ofReal (ω₀ y))
          hprod_aem
        have hinner_le : ∀ y ∈ PDE.upperHalfPlane,
            ∫⁻ x in U_lo, ENNReal.ofReal (PDE.besselGreenHalfPlane x y) ≤
              ENNReal.ofReal (C_strip * δs) := by
          intro y _
          have hdom : IntegrableOn (fun x : E2 ↦ PDE.besselFundamental2D (y - x)) U_lo volume :=
            (PDE.integrable_besselFundamental2D.comp_sub_left y).integrableOn
          calc ∫⁻ x in U_lo, ENNReal.ofReal (PDE.besselGreenHalfPlane x y)
              ≤ ∫⁻ x in U_lo, ENNReal.ofReal (PDE.besselFundamental2D (y - x)) :=
                lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal <| by
                  rw [PDE.besselGreenHalfPlane_symm]
                  exact PDE.besselGreenHalfPlane_le_besselFundamental2D y x
            _ = ENNReal.ofReal (∫ x in U_lo, PDE.besselFundamental2D (y - x)) :=
                (ofReal_integral_eq_lintegral_ofReal hdom
                  (Eventually.of_forall fun x ↦ PDE.besselFundamental2D_nonneg _)).symm
            _ ≤ ENNReal.ofReal (C_strip * δs) :=
                ENNReal.ofReal_le_ofReal (hCs_bound δs hδs_pos y)
        calc ∫⁻ x in U_lo, ENNReal.ofReal (ω₀ x)
            ≤ ENNReal.ofReal lam *
                ∫⁻ y in PDE.upperHalfPlane,
                  (∫⁻ x in U_lo, ENNReal.ofReal (PDE.besselGreenHalfPlane x y)) *
                    ENNReal.ofReal (ω₀ y) := by
              refine hle1.trans (mul_le_mul_of_nonneg_left ?_ bot_le)
              rw [hswap]
              refine lintegral_mono fun y ↦ ?_
              have hm_y : Measurable (fun x : E2 ↦
                  ENNReal.ofReal (PDE.besselGreenHalfPlane x y)) :=
                ENNReal.measurable_ofReal.comp
                  (PDE.measurable_besselGreenHalfPlane.comp (measurable_id.prodMk measurable_const))
              rw [lintegral_mul_const'' _ hm_y.aemeasurable]
          _ ≤ ENNReal.ofReal lam *
                ∫⁻ y in PDE.upperHalfPlane,
                  ENNReal.ofReal (C_strip * δs) * ENNReal.ofReal (ω₀ y) := by
              refine mul_le_mul_of_nonneg_left (setLIntegral_mono
                (measurable_const.mul (ENNReal.measurable_ofReal.comp hω₀_m))
                fun y hy ↦ mul_le_mul_of_nonneg_right (hinner_le y hy) bot_le) bot_le
          _ = ENNReal.ofReal (lam * (C_strip * δs) * ∫ y in PDE.upperHalfPlane, ω₀ y) := by
              have hm_ω₀ : Measurable (fun y : E2 ↦ ENNReal.ofReal (ω₀ y)) :=
                ENNReal.measurable_ofReal.comp hω₀_m
              rw [lintegral_const_mul'' _ hm_ω₀.aemeasurable,
                ← ofReal_integral_eq_lintegral_ofReal hω₀_int (Eventually.of_forall hω₀_nn),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hlam_pos.le]
              congr 1; ring
      have hlhs_eq : ENNReal.ofReal (∫ x in U_lo, ω x) = ∫⁻ x in U_lo, ENNReal.ofReal (ω₀ x) := by
        have hc : (∫ x in U_lo, ω x) = ∫ x in U_lo, ω₀ x :=
          integral_congr_ae (ae_mono (Measure.restrict_mono hUlo_sub le_rfl) hω_ae)
        rw [hc, ofReal_integral_eq_lintegral_ofReal (hω₀_int.mono_set hUlo_sub)
          (Eventually.of_forall hω₀_nn)]
      have hreal_le : (∫ x in U_lo, ω x) ≤
          lam * (C_strip * δs) * ∫ y in PDE.upperHalfPlane, ω y := by
        have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlhs_eq.trans_le hlint_lo)
        have hmass_nn : 0 ≤ ∫ y in PDE.upperHalfPlane, ω₀ y := integral_nonneg hω₀_nn
        rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae
          (ae_mono (Measure.restrict_mono hUlo_sub le_rfl) hω_nn)),
          ENNReal.toReal_ofReal (by positivity),
          ← integral_congr_ae hω_ae] at htr
        exact htr
      have h8 : 8 * lam * μ * C_strip ≤ ν := by
        have hmax := le_max_right (μ * lambVarRho lam + 1) (8 * lam * μ * C_strip)
        rw [← thresholdNu_def] at hmax
        exact hmax.trans hν
      calc ∫ x in U_lo, ω x
          ≤ lam * (C_strip * δs) * ∫ y in PDE.upperHalfPlane, ω y := hreal_le
        _ ≤ lam * (C_strip * (2 * μ / ν)) * ν :=
            mul_le_mul_of_nonneg_left hmass_le (by positivity)
        _ = 2 * lam * μ * C_strip := by field_simp [hν_pos.ne']
        _ ≤ ν / 4 := by linarith
    have hsum : (∫ x in PDE.upperHalfPlane, ω x) = (∫ x in U_lo, ω x) + (∫ x in U_hi, ω x) := by
      rw [← hunion, setIntegral_union hdisj hUhi_m (hω_int.mono_set hUlo_sub)
        (hω_int.mono_set hUhi_sub)]
    linarith
  obtain ⟨W', haeeq_W'⟩ := exists_euler_lagrange_gamma_zero_of_mass_lt hlam hμ hν_pos hω hmass_lt
  obtain ⟨hW'_pos, _⟩ := pos_W_and_energy_eq_of_gamma_zero hlam hμ hν_pos hω haeeq_W'
  have haeeq_zero : ω =ᵐ[μU]
      fun x ↦ lam * max (PDE.besselPotentialHalfPlane ω x - W' * x 1 - 0) 0 := by
    simpa only [sub_zero] using haeeq_W'
  have hpair_eq : (W', (0 : ℝ)) = (W₀, γ₀) := huniq (W', 0) ⟨hW'_pos.le, le_rfl, haeeq_zero⟩
  refine ⟨hmass_lt, ⟨W', ⟨hW'_pos, haeeq_W'⟩, ?_⟩, ?_⟩
  · intro W₁ ⟨hW₁_pos, haeeq₁⟩
    have haeeq₁' : ω =ᵐ[μU]
        fun x ↦ lam * max (PDE.besselPotentialHalfPlane ω x - W₁ * x 1 - 0) 0 := by
      simpa only [sub_zero] using haeeq₁
    have hp := (huniq (W₁, 0) ⟨hW₁_pos.le, le_rfl, haeeq₁'⟩).trans hpair_eq.symm
    exact congrArg Prod.fst hp
  · intro W₁ γ₁ hW₁ hγ₁ haeeq₁
    have hp := (huniq (W₁, γ₁) ⟨hW₁, hγ₁, haeeq₁⟩).trans hpair_eq.symm
    have hW₁_eq : W₁ = W' := congrArg Prod.fst hp
    have hγ₁_eq : γ₁ = 0 := congrArg Prod.snd hp
    exact ⟨hW₁_eq ▸ hW'_pos, hγ₁_eq⟩

/-- Existential threshold formulation: for every `1 < lam` and `0 < μ`, there exists
`ν₀ > μ * lambVarRho lam` such that for all `ν ≥ ν₀` and `ω ∈ maximizerSet μ ν lam`,
`(∫_Π ω) < ν` and the Euler–Lagrange multipliers satisfy `0 < W` and `γ = 0`. -/
theorem lemma_4_2_exists_nu_multiplier_gamma_zero_W_pos {lam μ : ℝ} (hlam : 1 < lam)
    (hμ : 0 < μ) :
    ∃ ν₀ > μ * lambVarRho lam, ∀ ν ≥ ν₀, ∀ ω ∈ maximizerSet μ ν lam,
      (∫ x in PDE.upperHalfPlane, ω x) < ν ∧
      (∃! W : ℝ, 0 < W ∧
        (ω =ᵐ[volume.restrict PDE.upperHalfPlane]
          fun x ↦ lam * max (PDE.besselPotentialHalfPlane ω x - W * x 1) 0)) ∧
      (∀ W γ : ℝ, 0 ≤ W → 0 ≤ γ →
        (ω =ᵐ[volume.restrict PDE.upperHalfPlane]
          fun x ↦ lam * max (PDE.besselPotentialHalfPlane ω x - W * x 1 - γ) 0) →
        0 < W ∧ γ = 0) :=
  ⟨thresholdNu lam μ, mul_lambVarRho_lt_thresholdNu lam μ,
    fun _ hν _ hω ↦ lemma_4_2_multiplier_gamma_zero_W_pos hlam hμ hν hω⟩

end Papers.arxiv_2206_02174

end
