module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanlong Bao, Fangqin Ye, "A Carleson type
   measure and a family of M\"obius invariant function spaces", arXiv:2208.03706v2,
   https://arxiv.org/abs/2208.03706. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03706.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2208_03706.BasicProperties
import Papers.arxiv_2208_03706.ForelliRudin
import Papers.arxiv_2208_03706.SpaceEmbeddings
import Papers.arxiv_2208_03706.VolterraOperators

/-!
# The Cesàro Operator from $H^\infty(\mathbb{D})$ into $F(p, p-2, s)$

Membership of $g(z) = -\log(1 - z)$ in $F(p, p-2, s)$ for $p > 0$, $s > 0$, $p + s > 1$,
boundedness of the modified Cesàro operator $J_{-\log(1 - z)}$ on $H^\infty(\mathbb{D})$, and the
inclusion $\mathcal{C}(H^\infty) \subseteq F(p, p-2, s)$ for the Cesàro operator, in Lean with
standard axioms for Guanlong Bao and Fangqin Ye, *"A Carleson type measure and a family of Möbius
invariant function spaces"* (`arXiv:2208.03706v2`).

## Main declarations
- `memFSpace_negLog_one_sub`: $-\log(1 - z) \in F(p, p-2, s)$ for $p > 0$, $s > 0$, $p + s > 1$.
- `memFSpace_modifiedCesaroOp_of_memDiskHInfty`: modified Cesàro operator maps
  $H^\infty(\mathbb{D})$ into $F(p, p-2, s)$.
- `memFSpace_cesaroOp_of_memDiskHInfty`: $\mathcal{C}f \in F(p, p-2, s)$ for
  $f \in H^\infty(\mathbb{D})$.
- `cesaroOp_image_memDiskHInfty_subset_memFSpace`:
  $\mathcal{C}(H^\infty) \subseteq F(p, p-2, s)$.

## Source correspondence
`main.tex` (`arXiv:2208.03706v2`), Section 2:
- Theorem 2.3 (`\label{cesaro operator}`, lines 320–338):
  `memFSpace_negLog_one_sub`, `memFSpace_modifiedCesaroOp_of_memDiskHInfty`,
  `memFSpace_cesaroOp_of_memDiskHInfty`, `cesaroOp_image_memDiskHInfty_subset_memFSpace`.

## Formalization notes
None.
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2208_03706

private lemma diskArea_ae_mem_ball_co : ∀ᵐ z ∂Complex.diskArea, z ∈ ball (0 : ℂ) 1 := by
  rw [ae_iff, Complex.diskArea_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_ball,
    show {z : ℂ | z ∉ ball (0 : ℂ) 1} ∩ ball (0 : ℂ) 1 = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.1 h.2, measure_empty, mul_zero]

private lemma diskArea_ball_one_co : Complex.diskArea (ball (0 : ℂ) 1) = 1 := by
  rw [Complex.diskArea_def, smul_apply, smul_eq_mul, Measure.restrict_apply_self,
    Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
    inv_mul_cancel₀ Real.pi_pos.ne', ENNReal.ofReal_one]

private lemma one_sub_norm_sq_pos_co {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 :=
  TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)

/-! ### 1. Modified Cesàro and Cesàro Operators into $F(p, p-2, s)$ -/

section CesaroOperator

private lemma hasDerivAt_negLog_one_sub {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun w : ℂ ↦ -Complex.log (1 - w)) ((1 - z)⁻¹) z := by
  have hslit : 1 - z ∈ Complex.slitPlane := Or.inl (by
    simp only [sub_re, one_re]; linarith [mem_ball_zero_iff.mp hz, Complex.re_le_norm z])
  simpa [Function.comp_def] using
    ((Complex.hasDerivAt_log hslit).comp z ((hasDerivAt_id z).const_sub 1)).fun_neg

private lemma differentiableOn_negLog_one_sub :
    DifferentiableOn ℂ (fun z : ℂ ↦ -Complex.log (1 - z)) (ball (0 : ℂ) 1) :=
  fun _ hz ↦ (hasDerivAt_negLog_one_sub hz).differentiableAt.differentiableWithinAt

private lemma norm_one_sub_conj_eq (a : ℂ) : ‖1 - star a‖ = ‖1 - a‖ := by
  have h : (1 : ℂ) - star a = star (1 - a) := by simp
  rw [h, norm_star]

private lemma lintegral_negLog_near_one_le {p₁ s : ℝ} (hp₁_pos : 0 < p₁) (hp₁_lt1 : p₁ < 1)
    (hs : 0 < s) (hs1 : s ≤ 1) (hp₁s : 1 < p₁ + s) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    let S₂ : Set ℂ :=
      {z ∈ ball (0 : ℂ) 1 | 1 / 2 ≤ ‖z‖ ∧ ‖1 - z‖ < (1 / 2 : ℝ) * ‖1 - star a * z‖}
    ∫⁻ z in S₂, ENNReal.ofReal
        (‖1 - z‖ ^ (-p₁) * (1 - ‖z‖ ^ 2) ^ (p₁ - 2) *
          (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) ∂Complex.diskArea ≤
      ENNReal.ofReal (Real.pi⁻¹ * (9 / 2 : ℝ) ^ s * (2 * 6 ^ (1 - p₁) / (1 - p₁) * 4 ^ p₁) /
        (p₁ + s - 1)) := by
  intro S₂
  set R : ℝ := ‖1 - a‖
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have ha_pos := one_sub_norm_sq_pos_co ha
  have h1a_le_R : 1 - ‖a‖ ≤ R := by simpa [R] using norm_sub_norm_le (1 : ℂ) a
  have hR_pos : 0 < R := (sub_pos.mpr ha1).trans_le h1a_le_R
  have hS₂_meas : MeasurableSet S₂ := measurableSet_ball.inter
    ((measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt (measurable_const.sub measurable_id).norm
        (measurable_const.mul (measurable_const.sub
          (measurable_const.mul measurable_id)).norm)))
  set A_const : ℝ := (9 / 2 : ℝ) ^ s * R ^ (-s)
  let G₂ : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal
    (A_const * (‖1 - z‖ ^ (-p₁) * (1 - ‖z‖ ^ 2) ^ (p₁ + s - 2)))
  have hG₂_meas : Measurable (S₂.indicator G₂) :=
    ((measurable_const.mul (((measurable_const.sub measurable_id).norm.pow_const (-p₁)).mul
      ((measurable_const.sub (measurable_norm.pow_const 2)).pow_const
        (p₁ + s - 2)))).ennreal_ofReal).indicator hS₂_meas
  have h1z_lt_R_of : ∀ {z : ℂ}, z ∈ S₂ → ‖1 - z‖ < R := by
    rintro z ⟨_, _, hcmp⟩
    have h1 : 1 - star a * z = (1 - star a) + star a * (1 - z) := by ring
    have htri : ‖1 - star a * z‖ ≤ R + ‖1 - z‖ := by
      rw [h1]; exact (norm_add_le _ _).trans (by
        rw [norm_one_sub_conj_eq, norm_mul, norm_star]
        linarith [mul_le_of_le_one_left (norm_nonneg (1 - z)) ha1.le])
    linarith
  have hS₂_pt : ∀ z ∈ S₂,
      ENNReal.ofReal (‖1 - z‖ ^ (-p₁) * (1 - ‖z‖ ^ 2) ^ (p₁ - 2) *
        (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) ≤ G₂ z := by
    rintro z ⟨hz, _, hcmp⟩
    have hz_pos := one_sub_norm_sq_pos_co hz
    have hden_pos : 0 < ‖1 - star a * z‖ :=
      norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero ha1 (mem_ball_zero_iff.mp hz).le)
    have hR_le : (2 / 3 : ℝ) * R ≤ ‖1 - star a * z‖ := by
      have h1 : 1 - star a = (1 - star a * z) - star a * (1 - z) := by ring
      have htri : R ≤ ‖1 - star a * z‖ + ‖a‖ * ‖1 - z‖ := by
        dsimp [R]; rw [← norm_one_sub_conj_eq a, h1]
        exact (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_star]; rfl)
      linarith [mul_le_of_le_one_left (norm_nonneg (1 - z)) ha1.le]
    have hker_le : (1 - ‖a‖ ^ 2) ^ s / ‖1 - star a * z‖ ^ (2 * s) ≤ A_const := by
      calc (1 - ‖a‖ ^ 2) ^ s / ‖1 - star a * z‖ ^ (2 * s)
          ≤ (2 * R) ^ s / ((2 / 3 : ℝ) * R) ^ (2 * s) :=
            div_le_div₀ (by positivity)
              (Real.rpow_le_rpow ha_pos.le (by nlinarith [norm_nonneg a]) hs.le)
              (Real.rpow_pos_of_pos (by positivity) _)
              (Real.rpow_le_rpow (by positivity) hR_le (by positivity))
        _ = A_const := by
            dsimp [A_const]
            have hRs : 0 < R ^ s := Real.rpow_pos_of_pos hR_pos s
            have h23s : (0 : ℝ) < (2 / 3 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
            rw [Real.mul_rpow zero_le_two hR_pos.le, Real.mul_rpow (by norm_num) hR_pos.le,
              mul_comm 2 s, Real.rpow_mul (by norm_num), Real.rpow_mul hR_pos.le,
              Real.rpow_two, Real.rpow_two, Real.rpow_neg hR_pos.le,
              show 2 ^ s * R ^ s / (((2 / 3 : ℝ) ^ s) ^ 2 * (R ^ s) ^ 2) =
                (2 ^ s / ((2 / 3 : ℝ) ^ s) ^ 2) * (R ^ s)⁻¹ by field_simp [hRs.ne', h23s.ne']]
            congr 1
            rw [← Real.rpow_two, ← Real.rpow_mul (by norm_num), mul_comm s 2,
              Real.rpow_mul (by norm_num), ← Real.div_rpow zero_le_two (by norm_num)]
            congr 1; norm_num
    refine ENNReal.ofReal_le_ofReal ?_
    have hmob_eq : (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s =
        (1 - ‖z‖ ^ 2) ^ s * ((1 - ‖a‖ ^ 2) ^ s / ‖1 - star a * z‖ ^ (2 * s)) := by
      rw [one_sub_norm_mobiusInvolution_sq ha hz,
        Real.div_rpow (mul_nonneg ha_pos.le hz_pos.le) (sq_nonneg _),
        Real.mul_rpow ha_pos.le hz_pos.le,
        show (‖1 - star a * z‖ ^ 2) ^ s = ‖1 - star a * z‖ ^ (2 * s) by
          rw [← Real.rpow_two, ← Real.rpow_mul hden_pos.le]]
      ring
    rw [hmob_eq]
    calc ‖1 - z‖ ^ (-p₁) * (1 - ‖z‖ ^ 2) ^ (p₁ - 2) *
            ((1 - ‖z‖ ^ 2) ^ s * ((1 - ‖a‖ ^ 2) ^ s / ‖1 - star a * z‖ ^ (2 * s)))
        = ((1 - ‖a‖ ^ 2) ^ s / ‖1 - star a * z‖ ^ (2 * s)) *
            (‖1 - z‖ ^ (-p₁) * ((1 - ‖z‖ ^ 2) ^ (p₁ - 2) * (1 - ‖z‖ ^ 2) ^ s)) := by ring
      _ ≤ A_const * (‖1 - z‖ ^ (-p₁) * (1 - ‖z‖ ^ 2) ^ (p₁ + s - 2)) := by
          rw [← Real.rpow_add hz_pos, show p₁ - 2 + s = p₁ + s - 2 by ring]
          exact mul_le_mul_of_nonneg_right hker_le (by positivity)
  have hle_ind : ∫⁻ z in S₂, ENNReal.ofReal (‖1 - z‖ ^ (-p₁) * (1 - ‖z‖ ^ 2) ^ (p₁ - 2) *
        (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) ∂Complex.diskArea ≤
      ∫⁻ z, S₂.indicator G₂ z ∂Complex.diskArea := by
    rw [← lintegral_indicator hS₂_meas]
    exact lintegral_mono fun z ↦ by
      by_cases hz : z ∈ S₂
      · simp only [Set.indicator_of_mem hz]; exact hS₂_pt z hz
      · simp [hz]
  refine hle_ind.trans ?_
  rw [lintegral_diskArea_polar hG₂_meas]
  have hinner : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal r * ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          S₂.indicator G₂ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤
        (Set.Ioo (max 0 (1 - R)) 1).indicator
          (fun r ↦ ENNReal.ofReal (A_const * (2 * 6 ^ (1 - p₁) / (1 - p₁) * 4 ^ p₁) *
            R ^ (1 - p₁) * (1 - r) ^ (p₁ + s - 2))) r := fun r hr ↦ by
    by_cases hr_in : r ∈ Set.Ioo (max 0 (1 - R)) 1
    · rw [Set.indicator_of_mem hr_in]
      have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
      have h1r2_le : (1 - r ^ 2) ^ (p₁ + s - 2) ≤ (1 - r) ^ (p₁ + s - 2) :=
        Real.rpow_le_rpow_of_nonpos h1r_pos (by nlinarith [hr.1, hr.2]) (by linarith)
      set δ : ℝ := min (3 * R) Real.pi
      have hδ_pos : 0 < δ := lt_min (by positivity) Real.pi_pos
      have hδ_le_pi : δ ≤ Real.pi := min_le_right _ _
      have hδ_le_3R : δ ≤ 3 * R := min_le_left _ _
      let D : ℝ → ℝ := fun θ ↦ min θ (2 * Real.pi - θ)
      let f₁ : ℝ → ℝ≥0∞ := (Set.Ioc (0 : ℝ) δ).indicator fun θ ↦ ENNReal.ofReal (θ ^ (-p₁))
      let f₂ : ℝ → ℝ≥0∞ := (Set.Ioo (2 * Real.pi - δ) (2 * Real.pi)).indicator
        fun θ ↦ ENNReal.ofReal ((2 * Real.pi - θ) ^ (-p₁))
      have hθ_dom : ∀ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
          S₂.indicator G₂ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤
            ENNReal.ofReal (A_const * (1 - r) ^ (p₁ + s - 2) * 4 ^ p₁) * (f₁ θ + f₂ θ) := by
        intro θ hθ
        set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
        by_cases hzS₂ : z ∈ S₂
        · rw [Set.indicator_of_mem hzS₂]
          have h1z_lt_R := h1z_lt_R_of hzS₂
          have hr_half : 1 / 2 ≤ r := by
            have hz_half := hzS₂.2.1; dsimp [z] at hz_half
            rwa [norm_mul, Complex.norm_of_nonneg hr.1.le, Complex.norm_exp_ofReal_mul_I,
              mul_one] at hz_half
          have hnorm_sq_z : ‖1 - z‖ ^ 2 = (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by
            dsimp [z]
            rw [← Complex.normSq_eq_norm_sq, Complex.exp_ofReal_mul_I,
              show (1 : ℂ) - (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) =
                ((1 - r * Real.cos θ : ℝ) : ℂ) + ((-r * Real.sin θ : ℝ) : ℂ) * Complex.I by
                push_cast; ring,
              Complex.normSq_add_mul_I]
            have hc2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
              rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul', Real.cos_sq']; ring_nf
            linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ + (-2 * r) * hc2
          have hD_pos : 0 < D θ := lt_min hθ.1 (sub_pos.mpr hθ.2)
          have hD_le_pi : D θ ≤ Real.pi := by
            rcases le_total θ Real.pi with hle | hle
            · exact (min_le_left _ _).trans hle
            · exact (min_le_right _ _).trans (by linarith)
          have hsin_D : D θ / 4 ≤ |Real.sin (θ / 2)| := by
            have hsin_eq : |Real.sin (θ / 2)| = |Real.sin (D θ / 2)| := by
              rcases le_total θ (2 * Real.pi - θ) with hle | hle
              · rw [show D θ = θ from min_eq_left hle]
              · rw [show D θ = 2 * Real.pi - θ from min_eq_right hle,
                  show (2 * Real.pi - θ) / 2 = Real.pi - θ / 2 by ring, Real.sin_pi_sub]
            rw [hsin_eq]
            have h1 := Real.mul_abs_le_abs_sin (x := D θ / 2) (by
              rw [abs_of_pos (by positivity)]
              exact div_le_div_of_nonneg_right hD_le_pi zero_le_two)
            rw [abs_of_pos (by positivity)] at h1
            have h2 : D θ / 4 ≤ 2 / Real.pi * (D θ / 2) := by
              rw [show 2 / Real.pi * (D θ / 2) = D θ / Real.pi by field_simp [Real.pi_ne_zero]]
              exact div_le_div_of_nonneg_left hD_pos.le Real.pi_pos Real.pi_lt_four.le
            linarith
          have hD3 : D θ / 3 ≤ ‖1 - z‖ := by
            rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), hnorm_sq_z]
            have hsq : (D θ / 4) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
              have h := sq_le_sq₀ (by positivity) (abs_nonneg _) |>.mpr hsin_D; rwa [sq_abs] at h
            have h4r : 2 ≤ 4 * r := by linarith
            nlinarith [sq_nonneg (1 - r), sq_nonneg (Real.sin (θ / 2))]
          have hD_lt_3R : D θ < 3 * R := by linarith
          have h1z_pow : ‖1 - z‖ ^ (-p₁) ≤ 4 ^ p₁ * D θ ^ (-p₁) := by
            have hD4 : D θ / 4 ≤ ‖1 - z‖ := by linarith
            calc ‖1 - z‖ ^ (-p₁) ≤ (D θ / 4) ^ (-p₁) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) hD4 (neg_nonpos.mpr hp₁_pos.le)
              _ = 4 ^ p₁ * D θ ^ (-p₁) := by
                  rw [Real.div_rpow hD_pos.le (by norm_num),
                    Real.rpow_neg (x := (4 : ℝ)) (by norm_num), div_inv_eq_mul, mul_comm]
          have hzn : ‖z‖ = r := by
            dsimp [z]; rw [norm_mul, Complex.norm_of_nonneg hr.1.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          have hG₂_le : G₂ z ≤
              ENNReal.ofReal (A_const * (1 - r) ^ (p₁ + s - 2) * 4 ^ p₁) *
                ENNReal.ofReal (D θ ^ (-p₁)) := by
            rw [← ENNReal.ofReal_mul (by dsimp [A_const]; positivity)]
            refine ENNReal.ofReal_le_ofReal ?_; rw [hzn]
            have hprod : ‖1 - z‖ ^ (-p₁) * (1 - r ^ 2) ^ (p₁ + s - 2) ≤
                (1 - r) ^ (p₁ + s - 2) * 4 ^ p₁ * D θ ^ (-p₁) := by
              have h1 := mul_le_mul h1z_pow h1r2_le
                (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _) (by positivity)
              exact h1.trans_eq (by ring)
            exact (mul_le_mul_of_nonneg_left hprod (by dsimp [A_const]; positivity)).trans_eq
              (by ring)
          refine hG₂_le.trans (mul_le_mul_right ?_ _)
          rcases le_or_gt θ Real.pi with hle | hgt
          · have hD_eq : D θ = θ := min_eq_left (by linarith)
            have hmem1 : θ ∈ Set.Ioc (0 : ℝ) δ := ⟨hθ.1, le_min (hD_eq ▸ hD_lt_3R).le hle⟩
            dsimp [f₁]; rw [hD_eq, Set.indicator_of_mem hmem1]; exact le_self_add
          · have hD_eq : D θ = 2 * Real.pi - θ := min_eq_right (by linarith)
            have hmem2 : θ ∈ Set.Ioo (2 * Real.pi - δ) (2 * Real.pi) :=
              ⟨by rcases min_cases (3 * R) Real.pi with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith, hθ.2⟩
            dsimp [f₂]; rw [hD_eq, Set.indicator_of_mem hmem2]; exact le_add_self
        · rw [Set.indicator_of_notMem hzS₂]; exact zero_le
      have hf₁_meas : Measurable f₁ :=
        ((measurable_id.pow_const (-p₁)).ennreal_ofReal).indicator measurableSet_Ioc
      have hI₁ : ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), f₁ θ ≤
          ENNReal.ofReal (δ ^ (1 - p₁) / (1 - p₁)) := by
        dsimp [f₁]; rw [lintegral_indicator measurableSet_Ioc,
          Measure.restrict_restrict measurableSet_Ioc]
        refine (lintegral_mono_set Set.inter_subset_left).trans_eq ?_
        have hint : IntegrableOn (fun θ : ℝ ↦ θ ^ (-p₁)) (Set.Ioc (0 : ℝ) δ) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mp
            (intervalIntegral.intervalIntegrable_rpow' (by linarith))
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦ Real.rpow_nonneg hθ.1.le _),
          ← intervalIntegral.integral_of_le hδ_pos.le,
          integral_rpow (Or.inl (by linarith)), show -p₁ + 1 = 1 - p₁ by ring,
          Real.zero_rpow (sub_pos.mpr hp₁_lt1).ne', sub_zero]
      have hI₂ : ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), f₂ θ ≤
          ENNReal.ofReal (δ ^ (1 - p₁) / (1 - p₁)) := by
        dsimp [f₂]; rw [lintegral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo]
        refine (lintegral_mono_set Set.inter_subset_left).trans_eq ?_
        have hint_u : IntervalIntegrable (fun u : ℝ ↦ u ^ (-p₁)) volume 0 δ :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have hint_θ : IntervalIntegrable (fun θ : ℝ ↦ (2 * Real.pi - θ) ^ (-p₁))
            volume (2 * Real.pi - δ) (2 * Real.pi) := by
          simpa using (hint_u.comp_sub_left (2 * Real.pi)).symm
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp hint_θ)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ ↦
            Real.rpow_nonneg (sub_nonneg.mpr hθ.2.le) _),
          Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-p₁)) (2 * Real.pi),
          sub_self, sub_sub_cancel, integral_rpow (Or.inl (by linarith)),
          show -p₁ + 1 = 1 - p₁ by ring, Real.zero_rpow (sub_pos.mpr hp₁_lt1).ne', sub_zero]
      have hΘ_int : ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), (f₁ θ + f₂ θ) ≤
          ENNReal.ofReal (2 * 6 ^ (1 - p₁) / (1 - p₁) * R ^ (1 - p₁)) := by
        rw [lintegral_add_left hf₁_meas]
        refine (add_le_add hI₁ hI₂).trans ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hδ_pow : δ ^ (1 - p₁) ≤ 6 ^ (1 - p₁) * R ^ (1 - p₁) := by
          rw [← Real.mul_rpow (by norm_num) hR_pos.le]
          exact Real.rpow_le_rpow hδ_pos.le (by linarith) (sub_nonneg.mpr hp₁_lt1.le)
        calc δ ^ (1 - p₁) / (1 - p₁) + δ ^ (1 - p₁) / (1 - p₁)
            = 2 * δ ^ (1 - p₁) / (1 - p₁) := by ring
          _ ≤ 2 * (6 ^ (1 - p₁) * R ^ (1 - p₁)) / (1 - p₁) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_pow zero_le_two)
                (sub_nonneg.mpr hp₁_lt1.le)
          _ = 2 * 6 ^ (1 - p₁) / (1 - p₁) * R ^ (1 - p₁) := by ring
      have hr1 : ENNReal.ofReal r ≤ 1 := ENNReal.ofReal_le_one.mpr hr.2.le
      calc ENNReal.ofReal r * ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              S₂.indicator G₂ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          ≤ 1 * ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
              S₂.indicator G₂ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
            rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact mul_le_mul_left hr1 _
        _ = ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
              S₂.indicator G₂ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := one_mul _
        _ ≤ ENNReal.ofReal (A_const * (1 - r) ^ (p₁ + s - 2) * 4 ^ p₁) *
              ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), (f₁ θ + f₂ θ) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact setLIntegral_mono' measurableSet_Ioo hθ_dom
        _ ≤ ENNReal.ofReal (A_const * (1 - r) ^ (p₁ + s - 2) * 4 ^ p₁) *
              ENNReal.ofReal (2 * 6 ^ (1 - p₁) / (1 - p₁) * R ^ (1 - p₁)) :=
            mul_le_mul_right hΘ_int _
        _ = ENNReal.ofReal (A_const * (2 * 6 ^ (1 - p₁) / (1 - p₁) * 4 ^ p₁) *
              R ^ (1 - p₁) * (1 - r) ^ (p₁ + s - 2)) := by
            rw [← ENNReal.ofReal_mul (by dsimp [A_const]; positivity)]; congr 1; ring
    · rw [Set.indicator_of_notMem hr_in]
      have hzero : ∀ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
          S₂.indicator G₂ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 := fun θ _ ↦ by
        refine Set.indicator_of_notMem (fun hzS₂ ↦ hr_in ?_) _
        have h1z_lt_R := h1z_lt_R_of hzS₂
        have h1r : 1 - r ≤ ‖1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
          have h1 := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          rw [norm_one, norm_mul, Complex.norm_of_nonneg hr.1.le,
            Complex.norm_exp_ofReal_mul_I, mul_one] at h1; exact h1
        exact ⟨max_lt hr.1 (by linarith), hr.2⟩
      rw [setLIntegral_congr_fun measurableSet_Ioc hzero, lintegral_zero, mul_zero]
  set rLow : ℝ := max 0 (1 - R)
  have hrLow_le1 : rLow ≤ 1 := max_le zero_le_one (by linarith)
  have h1rLow_le_R : 1 - rLow ≤ R := by linarith [le_max_right (0 : ℝ) (1 - R)]
  have hrad_int : ∫⁻ r in Set.Ioo (0 : ℝ) 1,
        (Set.Ioo rLow 1).indicator
          (fun r ↦ ENNReal.ofReal (A_const * (2 * 6 ^ (1 - p₁) / (1 - p₁) * 4 ^ p₁) *
            R ^ (1 - p₁) * (1 - r) ^ (p₁ + s - 2))) r ≤
      ENNReal.ofReal ((9 / 2 : ℝ) ^ s * (2 * 6 ^ (1 - p₁) / (1 - p₁) * 4 ^ p₁) /
        (p₁ + s - 1)) := by
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_left (le_max_left 0 (1 - R)))]
    have hconst_nn : 0 ≤ A_const * (2 * 6 ^ (1 - p₁) / (1 - p₁) * 4 ^ p₁) * R ^ (1 - p₁) := by
      dsimp [A_const]; positivity
    have hint_r : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ (p₁ + s - 2)) (Set.Ioo rLow 1) volume :=
      intervalIntegrable_one_sub_rpow (by linarith) hrLow_le1
    have hpull : ∫⁻ r in Set.Ioo rLow 1,
          ENNReal.ofReal (A_const * (2 * 6 ^ (1 - p₁) / (1 - p₁) * 4 ^ p₁) *
            R ^ (1 - p₁) * (1 - r) ^ (p₁ + s - 2)) =
        ENNReal.ofReal (A_const * (2 * 6 ^ (1 - p₁) / (1 - p₁) * 4 ^ p₁) * R ^ (1 - p₁)) *
          ∫⁻ r in Set.Ioo rLow 1, ENNReal.ofReal ((1 - r) ^ (p₁ + s - 2)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ENNReal.ofReal_mul hconst_nn
    rw [hpull, ← ofReal_integral_eq_lintegral_ofReal hint_r
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
        Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hrLow_le1,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (p₁ + s - 2)) 1, sub_self,
      integral_rpow (Or.inl (by linarith)), show p₁ + s - 2 + 1 = p₁ + s - 1 by ring,
      Real.zero_rpow (by linarith), sub_zero, ← ENNReal.ofReal_mul hconst_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrpow_R : (1 - rLow) ^ (p₁ + s - 1) ≤ R ^ (p₁ + s - 1) :=
      Real.rpow_le_rpow (sub_nonneg.mpr hrLow_le1) h1rLow_le_R (by linarith)
    have hR_cancel : R ^ (-s) * R ^ (1 - p₁) * R ^ (p₁ + s - 1) = 1 := by
      rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos,
        show -s + (1 - p₁) + (p₁ + s - 1) = 0 by ring, Real.rpow_zero]
    calc A_const * (2 * 6 ^ (1 - p₁) / (1 - p₁) * 4 ^ p₁) * R ^ (1 - p₁) *
            ((1 - rLow) ^ (p₁ + s - 1) / (p₁ + s - 1))
        ≤ A_const * (2 * 6 ^ (1 - p₁) / (1 - p₁) * 4 ^ p₁) * R ^ (1 - p₁) *
            (R ^ (p₁ + s - 1) / (p₁ + s - 1)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrpow_R (by linarith)) hconst_nn
      _ = (9 / 2 : ℝ) ^ s * (2 * 6 ^ (1 - p₁) / (1 - p₁) * 4 ^ p₁) / (p₁ + s - 1) *
            (R ^ (-s) * R ^ (1 - p₁) * R ^ (p₁ + s - 1)) := by dsimp [A_const]; ring
      _ = (9 / 2 : ℝ) ^ s * (2 * 6 ^ (1 - p₁) / (1 - p₁) * 4 ^ p₁) / (p₁ + s - 1) := by
          rw [hR_cancel, mul_one]
  calc ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal r * ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            S₂.indicator G₂ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      ≤ ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ioo (0 : ℝ) 1,
          (Set.Ioo rLow 1).indicator
            (fun r ↦ ENNReal.ofReal (A_const * (2 * 6 ^ (1 - p₁) / (1 - p₁) * 4 ^ p₁) *
              R ^ (1 - p₁) * (1 - r) ^ (p₁ + s - 2))) r :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo hinner) _
    _ ≤ ENNReal.ofReal Real.pi⁻¹ *
          ENNReal.ofReal ((9 / 2 : ℝ) ^ s * (2 * 6 ^ (1 - p₁) / (1 - p₁) * 4 ^ p₁) /
            (p₁ + s - 1)) := mul_le_mul_right hrad_int _
    _ = ENNReal.ofReal (Real.pi⁻¹ * (9 / 2 : ℝ) ^ s * (2 * 6 ^ (1 - p₁) / (1 - p₁) * 4 ^ p₁) /
          (p₁ + s - 1)) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]; congr 1; ring

/-- For all $p > 0$ and $s > 0$ with $p + s > 1$, the function $g(z) = -\log(1 - z)$ belongs to
$F(p, p-2, s)$. -/
theorem memFSpace_negLog_one_sub {p s : ℝ} (hp : 0 < p) (hs : 0 < s) (hps : 1 < p + s) :
    MemFSpace p s (fun z : ℂ ↦ -Complex.log (1 - z)) := by
  let gLog : ℂ → ℂ := fun z ↦ -Complex.log (1 - z)
  have hg_diff : DifferentiableOn ℂ gLog (ball (0 : ℂ) 1) := differentiableOn_negLog_one_sub
  have hg_deriv : ∀ z ∈ ball (0 : ℂ) 1, deriv gLog z = (1 - z)⁻¹ := fun _ hz ↦
    (hasDerivAt_negLog_one_sub hz).deriv
  rcases lt_or_ge 1 s with hs1 | hs1
  · refine (memFSpace_iff_memBlochSpace_of_one_lt hp hs1).mpr
      ⟨hg_diff, Complex.satisfiesBlochBound_iff.mpr ⟨2, fun z hz ↦ ?_⟩⟩
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z : 1 - ‖z‖ ≤ ‖1 - z‖ := by simpa using norm_sub_norm_le (1 : ℂ) z
    have hpos : 0 < ‖1 - z‖ := by linarith
    rw [hg_deriv z hz, norm_inv, ← div_eq_mul_inv, div_le_iff₀ hpos]; nlinarith [norm_nonneg z]
  · set p₁ : ℝ := min p (1 - s / 2)
    have hp₁_pos : 0 < p₁ := lt_min hp (by linarith)
    have hp₁_le : p₁ ≤ p := min_le_left _ _
    have hp₁_lt1 : p₁ < 1 := (min_le_right _ _).trans_lt (by linarith)
    have hp₁s : 1 < p₁ + s := by rcases min_cases p (1 - s / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    refine memFSpace_mono hp₁_pos hp₁_le hs le_rfl ⟨hg_diff, ?_⟩
    obtain ⟨C_FR, hC_FR, hFR⟩ := forelliRudin_diskArea_le (α := p₁ + s - 2) (β := s)
      (by linarith) hs
    set B₀ : ℝ := 2 ^ p₁ * (4 / 3 : ℝ) ^ (2 - p₁)
    set B₁ : ℝ := 2 ^ p₁ * C_FR
    set B₂ : ℝ := Real.pi⁻¹ * (9 / 2 : ℝ) ^ s * (2 * 6 ^ (1 - p₁) / (1 - p₁) * 4 ^ p₁) /
      (p₁ + s - 1)
    refine lt_of_le_of_lt (b := ENNReal.ofReal (B₀ + B₁ + B₂)) ?_ ENNReal.ofReal_lt_top
    rw [fSpaceEnergy_def]; refine iSup₂_le fun a ha ↦ ?_
    have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    let E : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal
      (‖deriv gLog z‖ ^ p₁ * (1 - ‖z‖ ^ 2) ^ (p₁ - 2) *
        (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s)
    let S₀ : Set ℂ := ball (0 : ℂ) (1 / 2)
    let S₁ : Set ℂ :=
      {z ∈ ball (0 : ℂ) 1 | 1 / 2 ≤ ‖z‖ ∧ (1 / 2 : ℝ) * ‖1 - star a * z‖ ≤ ‖1 - z‖}
    let S₂ : Set ℂ :=
      {z ∈ ball (0 : ℂ) 1 | 1 / 2 ≤ ‖z‖ ∧ ‖1 - z‖ < (1 / 2 : ℝ) * ‖1 - star a * z‖}
    have hS₁_meas : MeasurableSet S₁ := measurableSet_ball.inter
      ((measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_le (measurable_const.mul (measurable_const.sub
          (measurable_const.mul measurable_id)).norm) (measurable_const.sub measurable_id).norm))
    have hS₂_meas : MeasurableSet S₂ := measurableSet_ball.inter
      ((measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_lt (measurable_const.sub measurable_id).norm
          (measurable_const.mul (measurable_const.sub (measurable_const.mul measurable_id)).norm)))
    have hE_ae : AEMeasurable E Complex.diskArea := by
      have hd_ae : AEMeasurable (deriv gLog) Complex.diskArea :=
        ((hg_diff.analyticOnNhd isOpen_ball).deriv.continuousOn.aemeasurable
          measurableSet_ball).smul_measure _
      exact (((hd_ae.norm.pow_const p₁).mul
        ((measurable_const.sub (measurable_norm.pow_const 2)).pow_const
          (p₁ - 2)).aemeasurable).mul
        ((measurable_const.sub ((by rw [funext (Complex.mobiusInvolution_def a)]; fun_prop :
          Measurable (Complex.mobiusInvolution a)).norm.pow_const 2)).pow_const
          s).aemeasurable).ennreal_ofReal
    have hI₀ : ∫⁻ z, S₀.indicator E z ∂Complex.diskArea ≤ ENNReal.ofReal B₀ := by
      rw [lintegral_indicator measurableSet_ball]
      calc ∫⁻ z in S₀, E z ∂Complex.diskArea
          ≤ ∫⁻ _ in S₀, ENNReal.ofReal B₀ ∂Complex.diskArea := by
            refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
            have hz_ball : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
            have hz_half : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp hz
            have h1z_ge : 1 / 2 ≤ ‖1 - z‖ := by
              have h1 := norm_sub_norm_le (1 : ℂ) z; rw [norm_one] at h1; linarith
            have hd_le : ‖deriv gLog z‖ ^ p₁ ≤ 2 ^ p₁ := by
              rw [hg_deriv z hz_ball, norm_inv]
              exact Real.rpow_le_rpow (inv_nonneg.mpr (norm_nonneg _))
                ((inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)) hp₁_pos.le
            have hr_le : (1 - ‖z‖ ^ 2) ^ (p₁ - 2) ≤ (4 / 3 : ℝ) ^ (2 - p₁) := by
              calc (1 - ‖z‖ ^ 2) ^ (p₁ - 2) ≤ (3 / 4 : ℝ) ^ (p₁ - 2) :=
                    Real.rpow_le_rpow_of_nonpos (by norm_num) (by nlinarith [norm_nonneg z])
                      (by linarith)
                _ = (4 / 3 : ℝ) ^ (2 - p₁) := by
                    rw [show (3 / 4 : ℝ) = ((4 / 3 : ℝ))⁻¹ by norm_num,
                      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
                    congr 1; ring
            have hmob_nn : 0 ≤ (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s :=
              Real.rpow_nonneg (one_sub_norm_sq_pos_co
                (Complex.mapsTo_mobiusInvolution_ball ha hz_ball)).le s
            have hm_le : (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s ≤ 1 :=
              Real.rpow_le_one (one_sub_norm_sq_pos_co
                (Complex.mapsTo_mobiusInvolution_ball ha hz_ball)).le
                (by nlinarith [sq_nonneg ‖Complex.mobiusInvolution a z‖]) hs.le
            calc ‖deriv gLog z‖ ^ p₁ * (1 - ‖z‖ ^ 2) ^ (p₁ - 2) *
                    (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s
                ≤ (2 ^ p₁ * (4 / 3 : ℝ) ^ (2 - p₁)) * 1 :=
                  mul_le_mul (mul_le_mul hd_le hr_le
                    (Real.rpow_nonneg (one_sub_norm_sq_pos_co hz_ball).le _) (by positivity))
                    hm_le hmob_nn (by positivity)
              _ = B₀ := mul_one _
        _ = ENNReal.ofReal B₀ * Complex.diskArea S₀ := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal B₀ * 1 :=
            mul_le_mul_right ((measure_mono (ball_subset_ball (by norm_num))).trans_eq
              diskArea_ball_one_co) _
        _ = ENNReal.ofReal B₀ := mul_one _
    have hI₁ : ∫⁻ z, S₁.indicator E z ∂Complex.diskArea ≤ ENNReal.ofReal B₁ := by
      rw [lintegral_indicator hS₁_meas]
      have ha_pos := one_sub_norm_sq_pos_co ha
      have hpt₁ : ∀ z ∈ S₁, E z ≤ ENNReal.ofReal (2 ^ p₁ * (1 - ‖a‖ ^ 2) ^ s) *
          ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (p₁ + s - 2) / ‖1 - star a * z‖ ^ (p₁ + 2 * s)) := by
        rintro z ⟨hz, _, hcmp⟩
        have hz_pos := one_sub_norm_sq_pos_co hz
        have hden_pos : 0 < ‖1 - star a * z‖ :=
          norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero ha1 (mem_ball_zero_iff.mp hz).le)
        have hd_le : ‖deriv gLog z‖ ^ p₁ ≤ 2 ^ p₁ * ‖1 - star a * z‖ ^ (-p₁) := by
          rw [hg_deriv z hz, norm_inv, ← Real.rpow_neg_one, ← Real.rpow_mul (norm_nonneg _),
            neg_one_mul]
          calc ‖1 - z‖ ^ (-p₁) ≤ ((1 / 2 : ℝ) * ‖1 - star a * z‖) ^ (-p₁) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hcmp (neg_nonpos.mpr hp₁_pos.le)
            _ = 2 ^ p₁ * ‖1 - star a * z‖ ^ (-p₁) := by
                rw [Real.mul_rpow (by norm_num) hden_pos.le,
                  show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.inv_rpow zero_le_two,
                  Real.rpow_neg zero_le_two, inv_inv]
        rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
        have hmob_eq : (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s =
            (1 - ‖a‖ ^ 2) ^ s * (1 - ‖z‖ ^ 2) ^ s * ‖1 - star a * z‖ ^ (-(2 * s)) := by
          rw [one_sub_norm_mobiusInvolution_sq ha hz,
            Real.div_rpow (mul_nonneg ha_pos.le hz_pos.le) (sq_nonneg _),
            Real.mul_rpow ha_pos.le hz_pos.le, div_eq_mul_inv,
            show (‖1 - star a * z‖ ^ 2) ^ s = ‖1 - star a * z‖ ^ (2 * s) by
              rw [← Real.rpow_two, ← Real.rpow_mul hden_pos.le],
            ← Real.rpow_neg hden_pos.le]
        calc ‖deriv gLog z‖ ^ p₁ * (1 - ‖z‖ ^ 2) ^ (p₁ - 2) *
                (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s
            ≤ (2 ^ p₁ * ‖1 - star a * z‖ ^ (-p₁)) * (1 - ‖z‖ ^ 2) ^ (p₁ - 2) *
                ((1 - ‖a‖ ^ 2) ^ s * (1 - ‖z‖ ^ 2) ^ s * ‖1 - star a * z‖ ^ (-(2 * s))) := by
              rw [hmob_eq]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hd_le (Real.rpow_nonneg hz_pos.le _)) (by positivity)
          _ = 2 ^ p₁ * (1 - ‖a‖ ^ 2) ^ s *
                (((1 - ‖z‖ ^ 2) ^ (p₁ - 2) * (1 - ‖z‖ ^ 2) ^ s) *
                  (‖1 - star a * z‖ ^ (-p₁) * ‖1 - star a * z‖ ^ (-(2 * s)))) := by ring
          _ = 2 ^ p₁ * (1 - ‖a‖ ^ 2) ^ s *
                ((1 - ‖z‖ ^ 2) ^ (p₁ + s - 2) / ‖1 - star a * z‖ ^ (p₁ + 2 * s)) := by
              rw [← Real.rpow_add hz_pos, ← Real.rpow_add hden_pos,
                show p₁ - 2 + s = p₁ + s - 2 by ring,
                show -p₁ + -(2 * s) = -(p₁ + 2 * s) by ring,
                Real.rpow_neg hden_pos.le, div_eq_mul_inv]
      calc ∫⁻ z in S₁, E z ∂Complex.diskArea
          ≤ ∫⁻ z in S₁, ENNReal.ofReal (2 ^ p₁ * (1 - ‖a‖ ^ 2) ^ s) *
              ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (p₁ + s - 2) / ‖1 - star a * z‖ ^ (p₁ + 2 * s))
                ∂Complex.diskArea := setLIntegral_mono' hS₁_meas hpt₁
        _ ≤ ENNReal.ofReal (2 ^ p₁ * (1 - ‖a‖ ^ 2) ^ s) *
              ∫⁻ z, ENNReal.ofReal
                ((1 - ‖z‖ ^ 2) ^ (p₁ + s - 2) / ‖1 - star a * z‖ ^ (p₁ + 2 * s))
                  ∂Complex.diskArea := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
        _ ≤ ENNReal.ofReal (2 ^ p₁ * (1 - ‖a‖ ^ 2) ^ s) *
              ENNReal.ofReal (C_FR * (1 - ‖a‖ ^ 2) ^ (-s)) := by
            refine mul_le_mul_right ?_ _
            have h := hFR a ha; rwa [show 2 + (p₁ + s - 2) + s = p₁ + 2 * s by ring] at h
        _ = ENNReal.ofReal B₁ := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
            have hcancel : (1 - ‖a‖ ^ 2) ^ s * (1 - ‖a‖ ^ 2) ^ (-s) = 1 := by
              rw [← Real.rpow_add ha_pos, add_neg_cancel, Real.rpow_zero]
            dsimp [B₁]; linear_combination 2 ^ p₁ * C_FR * hcancel
    have hI₂ : ∫⁻ z, S₂.indicator E z ∂Complex.diskArea ≤ ENNReal.ofReal B₂ := by
      rw [lintegral_indicator hS₂_meas]
      have hcongr : ∫⁻ z in S₂, E z ∂Complex.diskArea =
          ∫⁻ z in S₂, ENNReal.ofReal (‖1 - z‖ ^ (-p₁) * (1 - ‖z‖ ^ 2) ^ (p₁ - 2) *
            (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) ∂Complex.diskArea := by
        refine setLIntegral_congr_fun hS₂_meas fun z hz ↦ ?_
        have h1z_pos : 0 < ‖1 - z‖ := by
          have h1 := norm_sub_norm_le (1 : ℂ) z; rw [norm_one] at h1
          linarith [mem_ball_zero_iff.mp hz.1]
        dsimp only [E]
        rw [hg_deriv z hz.1, norm_inv, Real.inv_rpow h1z_pos.le, Real.rpow_neg h1z_pos.le]
      rw [hcongr]; exact lintegral_negLog_near_one_le hp₁_pos hp₁_lt1 hs hs1 hp₁s ha
    have hpt_split : ∀ᵐ z ∂Complex.diskArea,
        E z ≤ S₀.indicator E z + S₁.indicator E z + S₂.indicator E z := by
      filter_upwards [diskArea_ae_mem_ball_co] with z hz
      by_cases hz_half : ‖z‖ < 1 / 2
      · rw [Set.indicator_of_mem (s := S₀) (mem_ball_zero_iff.mpr hz_half)]
        exact le_add_of_le_of_nonneg le_self_add zero_le
      · push Not at hz_half
        by_cases hcmp : (1 / 2 : ℝ) * ‖1 - star a * z‖ ≤ ‖1 - z‖
        · rw [Set.indicator_of_mem (s := S₁) ⟨hz, hz_half, hcmp⟩]
          exact le_add_of_le_of_nonneg le_add_self zero_le
        · push Not at hcmp
          rw [Set.indicator_of_mem (s := S₂) ⟨hz, hz_half, hcmp⟩]; exact le_add_self
    calc ∫⁻ z, E z ∂Complex.diskArea
        ≤ ∫⁻ z, (S₀.indicator E z + S₁.indicator E z + S₂.indicator E z) ∂Complex.diskArea :=
          lintegral_mono_ae hpt_split
      _ = (∫⁻ z, S₀.indicator E z ∂Complex.diskArea) +
            (∫⁻ z, S₁.indicator E z ∂Complex.diskArea) +
            (∫⁻ z, S₂.indicator E z ∂Complex.diskArea) := by
          have hadd1 := lintegral_add_left' (f := fun z ↦ S₀.indicator E z + S₁.indicator E z)
            ((hE_ae.indicator (measurableSet_ball (x := (0 : ℂ)) (ε := (1 / 2 : ℝ)))).add
              (hE_ae.indicator hS₁_meas)) (S₂.indicator E)
          have hadd2 := lintegral_add_left' (f := S₀.indicator E)
            (hE_ae.indicator (measurableSet_ball (x := (0 : ℂ)) (ε := (1 / 2 : ℝ))))
            (S₁.indicator E)
          exact hadd1.trans (congrArg (· + _) hadd2)
      _ ≤ ENNReal.ofReal B₀ + ENNReal.ofReal B₁ + ENNReal.ofReal B₂ :=
          add_le_add (add_le_add hI₀ hI₁) hI₂
      _ = ENNReal.ofReal (B₀ + B₁ + B₂) := by
          rw [← ENNReal.ofReal_add (by dsimp [B₀]; positivity) (by dsimp [B₁]; positivity),
            ← ENNReal.ofReal_add (by dsimp [B₀, B₁]; positivity) (by dsimp [B₂]; positivity)]

/-- For $0 < p < \infty$, $0 < s < \infty$ with $p + s > 1$, the modified Cesàro operator maps
$H^\infty(\mathbb{D})$ into $F(p, p-2, s)$. -/
theorem memFSpace_modifiedCesaroOp_of_memDiskHInfty {p s : ℝ}
    (hp : 0 < p) (hs : 0 < s) (hps : 1 < p + s) {f : ℂ → ℂ} (hf : MemDiskHInfty f) :
    MemFSpace p s (modifiedCesaroOp f) := by
  have hg_F := memFSpace_negLog_one_sub hp hs hps
  obtain ⟨_, _, hbd⟩ := isBoundedHInftyToFSpace_volterraJ_iff_seminorm.mp
    ((isBoundedHInftyToFSpace_volterraJ_iff_memFSpace differentiableOn_negLog_one_sub hp).mpr hg_F)
  exact (hbd f hf).1.congr_ball fun z hz ↦ (modifiedCesaroOp_eq_volterraJ_negLog f hz).symm

private lemma cesaroOp_norm_le_log {f : ℂ → ℂ} (hf : MemDiskHInfty f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖cesaroOp f z‖ ≤ 2 * diskHInftyNorm f * (1 + Real.log (1 / (1 - ‖z‖))) := by
  set M := diskHInftyNorm f; have hM_nn := diskHInftyNorm_nonneg f
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  have hlog_nn : 0 ≤ Real.log (1 / (1 - ‖z‖)) :=
    Real.log_nonneg ((one_le_div h1z).mpr (by linarith [norm_nonneg z]))
  have hcont : ContinuousOn (fun t : ℝ ↦ f ((t : ℂ) * z) / (1 - (t : ℂ) * z)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    have hm : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * z) (Set.Icc 0 1) :=
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
    have hmaps : MapsTo (fun t : ℝ ↦ (t : ℂ) * z) (Set.Icc 0 1) (ball (0 : ℂ) 1) := fun t ht ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz1
    exact (hf.1.continuousOn.comp hm hmaps).div (continuousOn_const.sub hm) fun t ht h0 ↦ by
      have hlt : ‖(t : ℂ) * z‖ < 1 := mem_ball_zero_iff.mp (hmaps ht)
      have h1 : (t : ℂ) * z = 1 := (sub_eq_zero.mp h0).symm
      rw [h1, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hdom_cont : ContinuousOn (fun t : ℝ ↦ M / (1 - t * ‖z‖)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.div (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
      fun t ht ↦ by nlinarith [ht.1, ht.2, hz1, norm_nonneg z]
  have h1tr_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - t * ‖z‖ := fun t ht ↦ by
    nlinarith [ht.1, ht.2, hz1, norm_nonneg z]
  calc ‖cesaroOp f z‖ = ‖∫ t in (0 : ℝ)..1, f ((t : ℂ) * z) / (1 - (t : ℂ) * z)‖ := rfl
    _ ≤ ∫ t in (0 : ℝ)..1, ‖f ((t : ℂ) * z) / (1 - (t : ℂ) * z)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, M / (1 - t * ‖z‖) := by
        refine intervalIntegral.integral_mono_on zero_le_one hcont.norm.intervalIntegrable
          hdom_cont.intervalIntegrable fun t ht ↦ ?_
        have hmem_t : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
          exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz1
        have hden_ge : 1 - t * ‖z‖ ≤ ‖1 - (t : ℂ) * z‖ := by
          have h1 := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * z)
          rw [norm_one, norm_mul, Complex.norm_of_nonneg ht.1] at h1; exact h1
        rw [norm_div]; exact div_le_div₀ hM_nn (hf.norm_le hmem_t) (h1tr_pos t ht) hden_ge
    _ ≤ 2 * M * (1 + Real.log (1 / (1 - ‖z‖))) := by
        by_cases hzh : ‖z‖ ≤ 1 / 2
        · have hle2 : ∫ t in (0 : ℝ)..1, M / (1 - t * ‖z‖) ≤ ∫ _ in (0 : ℝ)..1, 2 * M := by
            refine intervalIntegral.integral_mono_on zero_le_one hdom_cont.intervalIntegrable
              intervalIntegrable_const fun t ht ↦ ?_
            rw [div_le_iff₀ (h1tr_pos t ht)]
            have hhalf : 1 / 2 ≤ 1 - t * ‖z‖ := by nlinarith [ht.1, ht.2, norm_nonneg z]
            nlinarith
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hle2; nlinarith
        · push Not at hzh; have hz_pos : 0 < ‖z‖ := by linarith
          have hd_log : ∀ t ∈ uIcc (0 : ℝ) 1,
              HasDerivAt (fun x : ℝ ↦ -(M / ‖z‖) * Real.log (1 - x * ‖z‖))
                (M / (1 - t * ‖z‖)) t := fun t ht ↦ by
            rw [uIcc_of_le zero_le_one] at ht
            have h1t := h1tr_pos t ht
            have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x * ‖z‖) (-‖z‖) t := by
              simpa using ((hasDerivAt_id t).mul_const ‖z‖).const_sub 1
            refine ((hlin.log h1t.ne').const_mul (-(M / ‖z‖))).congr_deriv ?_
            field_simp [h1t.ne', hz_pos.ne']
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_log hdom_cont.intervalIntegrable,
            one_mul, zero_mul, sub_zero, Real.log_one, mul_zero, sub_zero,
            show -(M / ‖z‖) * Real.log (1 - ‖z‖) = (M / ‖z‖) * Real.log (1 / (1 - ‖z‖)) by
              rw [one_div, Real.log_inv]; ring]
          have hMdiv : M / ‖z‖ ≤ 2 * M := by rw [div_le_iff₀ hz_pos]; nlinarith
          nlinarith

/-- For $0 < p < \infty$, $0 < s < \infty$ with $p + s > 1$, every function
$f \in H^\infty(\mathbb{D})$ is mapped by the Cesàro operator $\mathcal{C}$ into $F(p, p-2, s)$. -/
theorem memFSpace_cesaroOp_of_memDiskHInfty {p s : ℝ}
    (hp : 0 < p) (hs : 0 < s) (hps : 1 < p + s) {f : ℂ → ℂ} (hf : MemDiskHInfty f) :
    MemFSpace p s (cesaroOp f) := by
  have hC_diff : DifferentiableOn ℂ (cesaroOp f) (ball (0 : ℂ) 1) :=
    differentiableOn_cesaroOp hf.1
  have hMod : MemFSpace p s (modifiedCesaroOp f) :=
    memFSpace_modifiedCesaroOp_of_memDiskHInfty hp hs hps hf
  have hC_der : ∀ z ∈ ball (0 : ℂ) 1,
      z * deriv (cesaroOp f) z = deriv (modifiedCesaroOp f) z - cesaroOp f z := fun z hz ↦ by
    have hev : modifiedCesaroOp f =ᶠ[𝓝 z] fun w ↦ w * cesaroOp f w :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w _ ↦
        (mul_cesaroOp_eq_modifiedCesaroOp f w).symm
    have hmul : deriv (fun w ↦ w * cesaroOp f w) z = cesaroOp f z + z * deriv (cesaroOp f) z := by
      simpa using ((hasDerivAt_id z).fun_mul
        (hC_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).deriv
    rw [hev.deriv_eq, hmul]; ring
  set ε : ℝ := min (1 / 2) ((p + s - 1) / (2 * p))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hα_gt : -1 < p * (1 - ε) - 2 + s := by
    have h1 : ε ≤ (p + s - 1) / (2 * p) := min_le_right _ _
    have h2 : p * ε ≤ (p + s - 1) / 2 :=
      (mul_le_mul_of_nonneg_left h1 hp.le).trans_eq (by field_simp [hp.ne'])
    nlinarith
  set B_C : ℝ := 2 * diskHInftyNorm f * (1 + 2 ^ ε / ε)
  have hB_C_nn : 0 ≤ B_C := by dsimp [B_C]; have := diskHInftyNorm_nonneg f; positivity
  have hC_rpow : ∀ z ∈ ball (0 : ℂ) 1, ‖cesaroOp f z‖ ≤ B_C * (1 - ‖z‖ ^ 2) ^ (-ε) := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz1; have h1z2 := one_sub_norm_sq_pos_co hz
    have hlog : Real.log (1 / (1 - ‖z‖)) ≤ (1 / (1 - ‖z‖)) ^ ε / ε := by
      have h1 : Real.log ((1 / (1 - ‖z‖)) ^ ε) ≤ (1 / (1 - ‖z‖)) ^ ε :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity) ε)).trans (by linarith)
      rw [Real.log_rpow (by positivity)] at h1; exact (le_div_iff₀' hε_pos).mpr h1
    have h2pow : (1 / (1 - ‖z‖)) ^ ε ≤ 2 ^ ε * (1 - ‖z‖ ^ 2) ^ (-ε) := by
      rw [one_div, Real.inv_rpow h1z.le, ← Real.rpow_neg h1z.le,
        show 2 ^ ε * (1 - ‖z‖ ^ 2) ^ (-ε) = ((1 - ‖z‖ ^ 2) / 2) ^ (-ε) by
          rw [Real.div_rpow h1z2.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
            mul_comm]]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [norm_nonneg z])
        (neg_nonpos.mpr hε_pos.le)
    have h1le : 1 ≤ (1 - ‖z‖ ^ 2) ^ (-ε) := by
      rw [Real.rpow_neg h1z2.le, one_le_inv₀ (Real.rpow_pos_of_pos h1z2 ε)]
      exact Real.rpow_le_one h1z2.le (by nlinarith [sq_nonneg ‖z‖]) hε_pos.le
    calc ‖cesaroOp f z‖ ≤ 2 * diskHInftyNorm f * (1 + Real.log (1 / (1 - ‖z‖))) :=
          cesaroOp_norm_le_log hf hz
      _ ≤ 2 * diskHInftyNorm f * (1 + 2 ^ ε * (1 - ‖z‖ ^ 2) ^ (-ε) / ε) :=
          mul_le_mul_of_nonneg_left (add_le_add_right (hlog.trans
            (div_le_div_of_nonneg_right h2pow hε_pos.le)) 1)
            (mul_nonneg zero_le_two (diskHInftyNorm_nonneg f))
      _ ≤ 2 * diskHInftyNorm f * ((1 - ‖z‖ ^ 2) ^ (-ε) + (2 ^ ε / ε) * (1 - ‖z‖ ^ 2) ^ (-ε)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two (diskHInftyNorm_nonneg f))
          linarith [show 2 ^ ε * (1 - ‖z‖ ^ 2) ^ (-ε) / ε =
            (2 ^ ε / ε) * (1 - ‖z‖ ^ 2) ^ (-ε) by ring]
      _ = B_C * (1 - ‖z‖ ^ 2) ^ (-ε) := by dsimp [B_C]; ring
  obtain ⟨K_in, hK_in⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    ((hC_diff.analyticOnNhd isOpen_ball).deriv.continuousOn.mono
      (closedBall_subset_ball (by norm_num)))
  set K_in' : ℝ := max K_in 0; have hK_in_nn : 0 ≤ K_in' := le_max_right _ _
  obtain ⟨C_FR, hC_FR, hFR⟩ := forelliRudin_diskArea_le (α := p * (1 - ε) - 2 + s) (β := s)
    hα_gt hs
  set B_in : ℝ := K_in' ^ p * max 1 ((4 / 3 : ℝ) ^ (2 - p))
  set B_out : ℝ := 4 ^ p * (fSpaceEnergy p s (modifiedCesaroOp f)).toReal +
    8 ^ p * B_C ^ p * C_FR
  refine ⟨hC_diff, lt_of_le_of_lt (b := ENNReal.ofReal (B_in + B_out)) ?_ ENNReal.ofReal_lt_top⟩
  rw [fSpaceEnergy_def]; refine iSup₂_le fun a ha ↦ ?_
  have ha_pos := one_sub_norm_sq_pos_co ha
  let E : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal
    (‖deriv (cesaroOp f) z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) *
      (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s)
  let S_in : Set ℂ := ball (0 : ℂ) (1 / 2)
  let S_out : Set ℂ := {z ∈ ball (0 : ℂ) 1 | 1 / 2 ≤ ‖z‖}
  have hS_out_meas : MeasurableSet S_out :=
    measurableSet_ball.inter (measurableSet_le measurable_const measurable_norm)
  have hE_ae : AEMeasurable E Complex.diskArea := by
    have hd_ae : AEMeasurable (deriv (cesaroOp f)) Complex.diskArea :=
      ((hC_diff.analyticOnNhd isOpen_ball).deriv.continuousOn.aemeasurable
        measurableSet_ball).smul_measure _
    exact (((hd_ae.norm.pow_const p).mul
      ((measurable_const.sub (measurable_norm.pow_const 2)).pow_const (p - 2)).aemeasurable).mul
      ((measurable_const.sub ((by rw [funext (Complex.mobiusInvolution_def a)]; fun_prop :
        Measurable (Complex.mobiusInvolution a)).norm.pow_const 2)).pow_const
        s).aemeasurable).ennreal_ofReal
  have hI_in : ∫⁻ z, S_in.indicator E z ∂Complex.diskArea ≤ ENNReal.ofReal B_in := by
    rw [lintegral_indicator measurableSet_ball]
    calc ∫⁻ z in S_in, E z ∂Complex.diskArea
        ≤ ∫⁻ _ in S_in, ENNReal.ofReal B_in ∂Complex.diskArea := by
          refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
          have hz_ball : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
          have hd_le : ‖deriv (cesaroOp f) z‖ ^ p ≤ K_in' ^ p :=
            Real.rpow_le_rpow (norm_nonneg _)
              ((hK_in z (ball_subset_closedBall hz)).trans (le_max_left _ _)) hp.le
          have hr_le : (1 - ‖z‖ ^ 2) ^ (p - 2) ≤ max 1 ((4 / 3 : ℝ) ^ (2 - p)) := by
            have hz_half : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp hz
            rcases le_or_gt 2 p with hp2 | hp2
            · exact (Real.rpow_le_one (one_sub_norm_sq_pos_co hz_ball).le
                (by nlinarith [sq_nonneg ‖z‖]) (by linarith)).trans (le_max_left _ _)
            · refine (Real.rpow_le_rpow_of_nonpos (x := 3 / 4) (by norm_num)
                (by nlinarith [norm_nonneg z]) (by linarith)).trans ?_
              rw [show (3 / 4 : ℝ) = ((4 / 3 : ℝ))⁻¹ by norm_num, Real.inv_rpow (by norm_num),
                ← Real.rpow_neg (by norm_num), show -(p - 2) = 2 - p by ring]
              exact le_max_right _ _
          have hm_nn : 0 ≤ (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s :=
            Real.rpow_nonneg (one_sub_norm_sq_pos_co
              (Complex.mapsTo_mobiusInvolution_ball ha hz_ball)).le s
          have hm_le : (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s ≤ 1 :=
            Real.rpow_le_one (one_sub_norm_sq_pos_co
              (Complex.mapsTo_mobiusInvolution_ball ha hz_ball)).le
              (by nlinarith [sq_nonneg ‖Complex.mobiusInvolution a z‖]) hs.le
          calc ‖deriv (cesaroOp f) z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) *
                  (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s
              ≤ (K_in' ^ p * max 1 ((4 / 3 : ℝ) ^ (2 - p))) * 1 :=
                mul_le_mul (mul_le_mul hd_le hr_le
                  (Real.rpow_nonneg (one_sub_norm_sq_pos_co hz_ball).le _) (by positivity))
                  hm_le hm_nn (by positivity)
            _ = B_in := mul_one _
      _ = ENNReal.ofReal B_in * Complex.diskArea S_in := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal B_in * 1 :=
          mul_le_mul_right ((measure_mono (ball_subset_ball (by norm_num))).trans_eq
            diskArea_ball_one_co) _
      _ = ENNReal.ofReal B_in := mul_one _
  have hI_out : ∫⁻ z, S_out.indicator E z ∂Complex.diskArea ≤ ENNReal.ofReal B_out := by
    rw [lintegral_indicator hS_out_meas]
    let T₁ : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (4 ^ p) * ENNReal.ofReal
      (‖deriv (modifiedCesaroOp f) z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) *
        (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s)
    let T₂ : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (8 ^ p * B_C ^ p * (1 - ‖a‖ ^ 2) ^ s) *
      ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (p * (1 - ε) - 2 + s) /
        ‖1 - star a * z‖ ^ (2 + (p * (1 - ε) - 2 + s) + s))
    have hT₁_ae : AEMeasurable T₁ (Complex.diskArea.restrict S_out) := by
      have hd_ae : AEMeasurable (deriv (modifiedCesaroOp f)) Complex.diskArea :=
        ((hMod.1.analyticOnNhd isOpen_ball).deriv.continuousOn.aemeasurable
          measurableSet_ball).smul_measure _
      exact (aemeasurable_const.mul ((((hd_ae.norm.pow_const p).mul
        ((measurable_const.sub (measurable_norm.pow_const 2)).pow_const (p - 2)).aemeasurable).mul
        ((measurable_const.sub ((by rw [funext (Complex.mobiusInvolution_def a)]; fun_prop :
          Measurable (Complex.mobiusInvolution a)).norm.pow_const 2)).pow_const
          s).aemeasurable).ennreal_ofReal)).restrict
    have hpt_out : ∀ z ∈ S_out, E z ≤ T₁ z + T₂ z := by
      rintro z ⟨hz, hz_half⟩
      have hz_pos := one_sub_norm_sq_pos_co hz
      have hden_pos : 0 < ‖1 - star a * z‖ :=
        norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero (mem_ball_zero_iff.mp ha)
          (mem_ball_zero_iff.mp hz).le)
      have hden_le2 : ‖1 - star a * z‖ ≤ 2 := by
        calc ‖1 - star a * z‖ ≤ ‖(1 : ℂ)‖ + ‖star a * z‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by
              rw [norm_one, norm_mul, norm_star]
              nlinarith [norm_nonneg a, norm_nonneg z, mem_ball_zero_iff.mp ha,
                mem_ball_zero_iff.mp hz]
          _ = 2 := by norm_num
      have hC_der_bd : ‖deriv (cesaroOp f) z‖ ≤
          2 * (‖deriv (modifiedCesaroOp f) z‖ + ‖cesaroOp f z‖) := by
        have h1 := congrArg norm (hC_der z hz); rw [norm_mul] at h1
        have htri : ‖z‖ * ‖deriv (cesaroOp f) z‖ ≤
            ‖deriv (modifiedCesaroOp f) z‖ + ‖cesaroOp f z‖ := h1.trans_le (norm_sub_le _ _)
        nlinarith [norm_nonneg (deriv (cesaroOp f) z)]
      have hpow_bd : ‖deriv (cesaroOp f) z‖ ^ p ≤
          4 ^ p * ‖deriv (modifiedCesaroOp f) z‖ ^ p + 4 ^ p * ‖cesaroOp f z‖ ^ p := by
        set u := ‖deriv (modifiedCesaroOp f) z‖; set v := ‖cesaroOp f z‖
        have hu : 0 ≤ u := norm_nonneg _; have hv : 0 ≤ v := norm_nonneg _
        have hmax : 2 * (u + v) ≤ 4 * max u v := by
          rcases le_total u v with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h]; linarith
        calc ‖deriv (cesaroOp f) z‖ ^ p ≤ (4 * max u v) ^ p :=
              Real.rpow_le_rpow (norm_nonneg _) (hC_der_bd.trans hmax) hp.le
          _ = 4 ^ p * (max u v) ^ p := Real.mul_rpow (by norm_num) (le_max_of_le_left hu)
          _ ≤ 4 ^ p * (u ^ p + v ^ p) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rcases le_total u v with h | h
              · rw [max_eq_right h]; linarith [Real.rpow_nonneg hu p]
              · rw [max_eq_left h]; linarith [Real.rpow_nonneg hv p]
          _ = 4 ^ p * u ^ p + 4 ^ p * v ^ p := by ring
      have hmob_nn : 0 ≤ (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s :=
        Real.rpow_nonneg (one_sub_norm_sq_pos_co (Complex.mapsTo_mobiusInvolution_ball ha hz)).le s
      have hw_nn : 0 ≤ (1 - ‖z‖ ^ 2) ^ (p - 2) * (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s :=
        mul_nonneg (Real.rpow_nonneg hz_pos.le _) hmob_nn
      have hC_p : ‖cesaroOp f z‖ ^ p ≤ B_C ^ p * (1 - ‖z‖ ^ 2) ^ (-(p * ε)) := by
        calc ‖cesaroOp f z‖ ^ p ≤ (B_C * (1 - ‖z‖ ^ 2) ^ (-ε)) ^ p :=
              Real.rpow_le_rpow (norm_nonneg _) (hC_rpow z hz) hp.le
          _ = B_C ^ p * (1 - ‖z‖ ^ 2) ^ (-(p * ε)) := by
              rw [Real.mul_rpow hB_C_nn (Real.rpow_nonneg hz_pos.le _),
                ← Real.rpow_mul hz_pos.le]; congr 2; ring
      have hp1e_pos : 0 < p * (1 - ε) := by
        have hε1 : ε ≤ 1 / 2 := min_le_left _ _; nlinarith
      have h2p_le : ‖1 - star a * z‖ ^ (p * (1 - ε)) ≤ 2 ^ p := by
        calc ‖1 - star a * z‖ ^ (p * (1 - ε)) ≤ 2 ^ (p * (1 - ε)) :=
              Real.rpow_le_rpow hden_pos.le hden_le2 hp1e_pos.le
          _ ≤ 2 ^ p := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
      have hden_cmp : 1 / ‖1 - star a * z‖ ^ (2 * s) ≤
          2 ^ p / ‖1 - star a * z‖ ^ (2 + (p * (1 - ε) - 2 + s) + s) := by
        have hexp : 2 + (p * (1 - ε) - 2 + s) + s = 2 * s + p * (1 - ε) := by ring
        rw [hexp, Real.rpow_add hden_pos, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact (mul_le_mul_of_nonneg_left h2p_le (by positivity)).trans_eq (by ring)
      have hterm2 : 4 ^ p * ‖cesaroOp f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) *
            (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s ≤
          8 ^ p * B_C ^ p * (1 - ‖a‖ ^ 2) ^ s *
            ((1 - ‖z‖ ^ 2) ^ (p * (1 - ε) - 2 + s) /
              ‖1 - star a * z‖ ^ (2 + (p * (1 - ε) - 2 + s) + s)) := by
        have hmob_eq : (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s =
            (1 - ‖a‖ ^ 2) ^ s * (1 - ‖z‖ ^ 2) ^ s * (1 / ‖1 - star a * z‖ ^ (2 * s)) := by
          rw [one_sub_norm_mobiusInvolution_sq ha hz,
            Real.div_rpow (mul_nonneg ha_pos.le hz_pos.le) (sq_nonneg _),
            Real.mul_rpow ha_pos.le hz_pos.le,
            show (‖1 - star a * z‖ ^ 2) ^ s = ‖1 - star a * z‖ ^ (2 * s) by
              rw [← Real.rpow_two, ← Real.rpow_mul hden_pos.le], mul_one_div]
        have hz_exp : (1 - ‖z‖ ^ 2) ^ (-(p * ε)) * (1 - ‖z‖ ^ 2) ^ (p - 2) *
            (1 - ‖z‖ ^ 2) ^ s = (1 - ‖z‖ ^ 2) ^ (p * (1 - ε) - 2 + s) := by
          rw [← Real.rpow_add hz_pos, ← Real.rpow_add hz_pos]; congr 1; ring
        have h42 : (4 : ℝ) ^ p * 2 ^ p = 8 ^ p := by
          rw [← Real.mul_rpow (by norm_num) zero_le_two]; norm_num
        calc 4 ^ p * ‖cesaroOp f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) *
                (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s
            ≤ 4 ^ p * (B_C ^ p * (1 - ‖z‖ ^ 2) ^ (-(p * ε))) * (1 - ‖z‖ ^ 2) ^ (p - 2) *
                (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hC_p (by positivity))
                (Real.rpow_nonneg hz_pos.le _)) hmob_nn
          _ = 4 ^ p * B_C ^ p * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖z‖ ^ 2) ^ (p * (1 - ε) - 2 + s) *
                (1 / ‖1 - star a * z‖ ^ (2 * s)) := by rw [hmob_eq, ← hz_exp]; ring
          _ ≤ 4 ^ p * B_C ^ p * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖z‖ ^ 2) ^ (p * (1 - ε) - 2 + s) *
                (2 ^ p / ‖1 - star a * z‖ ^ (2 + (p * (1 - ε) - 2 + s) + s)) :=
              mul_le_mul_of_nonneg_left hden_cmp (by positivity)
          _ = 8 ^ p * B_C ^ p * (1 - ‖a‖ ^ 2) ^ s *
                ((1 - ‖z‖ ^ 2) ^ (p * (1 - ε) - 2 + s) /
                  ‖1 - star a * z‖ ^ (2 + (p * (1 - ε) - 2 + s) + s)) := by
              rw [← h42]; ring
      dsimp only [E, T₁, T₂]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖deriv (cesaroOp f) z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) *
              (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s
          = ‖deriv (cesaroOp f) z‖ ^ p *
              ((1 - ‖z‖ ^ 2) ^ (p - 2) * (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) := by ring
        _ ≤ (4 ^ p * ‖deriv (modifiedCesaroOp f) z‖ ^ p + 4 ^ p * ‖cesaroOp f z‖ ^ p) *
              ((1 - ‖z‖ ^ 2) ^ (p - 2) * (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) :=
            mul_le_mul_of_nonneg_right hpow_bd hw_nn
        _ = 4 ^ p * (‖deriv (modifiedCesaroOp f) z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) *
              (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) +
            4 ^ p * ‖cesaroOp f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) *
              (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s := by ring
        _ ≤ _ := add_le_add_right hterm2 _
    have hT₁_int : ∫⁻ z in S_out, T₁ z ∂Complex.diskArea ≤
        ENNReal.ofReal (4 ^ p * (fSpaceEnergy p s (modifiedCesaroOp f)).toReal) := by
      dsimp only [T₁]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hEa : ∫⁻ z, ENNReal.ofReal
            (‖deriv (modifiedCesaroOp f) z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) *
              (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) ∂Complex.diskArea ≤
          ENNReal.ofReal (fSpaceEnergy p s (modifiedCesaroOp f)).toReal := by
        rw [ENNReal.ofReal_toReal hMod.2.ne, fSpaceEnergy_def]
        exact le_biSup (fun w ↦ ∫⁻ z, ENNReal.ofReal
          (‖deriv (modifiedCesaroOp f) z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) *
            (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s) ∂Complex.diskArea) ha
      calc ENNReal.ofReal (4 ^ p) * ∫⁻ z in S_out, _ ∂Complex.diskArea
          ≤ ENNReal.ofReal (4 ^ p) *
              ENNReal.ofReal (fSpaceEnergy p s (modifiedCesaroOp f)).toReal :=
            mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans hEa) _
        _ = ENNReal.ofReal (4 ^ p * (fSpaceEnergy p s (modifiedCesaroOp f)).toReal) :=
            (ENNReal.ofReal_mul (by positivity)).symm
    have hT₂_int : ∫⁻ z in S_out, T₂ z ∂Complex.diskArea ≤
        ENNReal.ofReal (8 ^ p * B_C ^ p * C_FR) := by
      dsimp only [T₂]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans (hFR a ha)) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
      have hcancel : (1 - ‖a‖ ^ 2) ^ s * (1 - ‖a‖ ^ 2) ^ (-s) = 1 := by
        rw [← Real.rpow_add ha_pos, add_neg_cancel, Real.rpow_zero]
      linear_combination 8 ^ p * B_C ^ p * C_FR * hcancel
    calc ∫⁻ z in S_out, E z ∂Complex.diskArea
        ≤ ∫⁻ z in S_out, (T₁ z + T₂ z) ∂Complex.diskArea := setLIntegral_mono' hS_out_meas hpt_out
      _ = (∫⁻ z in S_out, T₁ z ∂Complex.diskArea) + ∫⁻ z in S_out, T₂ z ∂Complex.diskArea :=
          lintegral_add_left' hT₁_ae T₂
      _ ≤ ENNReal.ofReal (4 ^ p * (fSpaceEnergy p s (modifiedCesaroOp f)).toReal) +
            ENNReal.ofReal (8 ^ p * B_C ^ p * C_FR) := add_le_add hT₁_int hT₂_int
      _ = ENNReal.ofReal B_out :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  have hpt_split : ∀ᵐ z ∂Complex.diskArea, E z ≤ S_in.indicator E z + S_out.indicator E z := by
    filter_upwards [diskArea_ae_mem_ball_co] with z hz
    by_cases hz_half : ‖z‖ < 1 / 2
    · rw [Set.indicator_of_mem (s := S_in) (mem_ball_zero_iff.mpr hz_half)]; exact le_self_add
    · push Not at hz_half
      rw [Set.indicator_of_mem (s := S_out) ⟨hz, hz_half⟩]; exact le_add_self
  calc ∫⁻ z, E z ∂Complex.diskArea
      ≤ ∫⁻ z, (S_in.indicator E z + S_out.indicator E z) ∂Complex.diskArea :=
        lintegral_mono_ae hpt_split
    _ = (∫⁻ z, S_in.indicator E z ∂Complex.diskArea) +
          ∫⁻ z, S_out.indicator E z ∂Complex.diskArea :=
        lintegral_add_left' (f := S_in.indicator E)
          (hE_ae.indicator (measurableSet_ball (x := (0 : ℂ)) (ε := (1 / 2 : ℝ))))
          (S_out.indicator E)
    _ ≤ ENNReal.ofReal B_in + ENNReal.ofReal B_out := add_le_add hI_in hI_out
    _ = ENNReal.ofReal (B_in + B_out) :=
        (ENNReal.ofReal_add (by dsimp [B_in]; positivity) (by dsimp [B_out]; positivity)).symm

/-- For $0 < p < \infty$ and $0 < s < \infty$ with $p + s > 1$, the image of $H^\infty(\mathbb{D})$
under the Cesàro operator $\mathcal{C}$ is contained in $F(p, p-2, s)$. -/
theorem cesaroOp_image_memDiskHInfty_subset_memFSpace {p s : ℝ}
    (hp : 0 < p) (hs : 0 < s) (hps : 1 < p + s) :
    cesaroOp '' {f : ℂ → ℂ | MemDiskHInfty f} ⊆ {h : ℂ → ℂ | MemFSpace p s h} := by
  rintro _ ⟨f, hf, rfl⟩
  exact memFSpace_cesaroOp_of_memDiskHInfty hp hs hps hf

end CesaroOperator

end Papers.arxiv_2208_03706
