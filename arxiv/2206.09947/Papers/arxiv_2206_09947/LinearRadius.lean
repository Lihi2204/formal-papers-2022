module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, Nathan Walsh, "Norms of
   polynomials of the Volterra operator", arXiv:2206.09947, https://arxiv.org/abs/2206.09947,
   DOI: https://doi.org/10.1016/j.jmaa.2022.126626. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.ODE.HarmonicOscillator
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Transcendental Parameter for Linear Polynomials of the Volterra Operator

Existence, uniqueness, and symmetry of the positive parameter $\rho(\mu)$ governing
$\|V + \mu I\|$ in Section 2 of Thomas Ransford and Nathan Walsh,
*Norms of polynomials of the Volterra operator* (`arXiv:2206.09947v2`,
`manuscript2.tex`).

## Main declarations

- `Papers.arxiv_2206_09947.existsUnique_volterraLinearRadius`,
  `Papers.arxiv_2206_09947.volterraLinearRadius`,
  `Papers.arxiv_2206_09947.volterraLinearRadius_def`,
  `Papers.arxiv_2206_09947.volterraLinearRadius_spec`,
  `Papers.arxiv_2206_09947.volterraLinearRadius_eq_iff`,
  `Papers.arxiv_2206_09947.volterraLinearRadius_pos`,
  `Papers.arxiv_2206_09947.volterraLinearRadius_angle_mem_Ioo`,
  `Papers.arxiv_2206_09947.volterraLinearRadius_sq_mul_im_sq_lt_one`,
  `Papers.arxiv_2206_09947.cot_volterraLinearRadius_angle_eq`,
  `Papers.arxiv_2206_09947.volterraLinearRadius_conj`,
  `Papers.arxiv_2206_09947.volterraLinearRadius_neg_im`,
  `Papers.arxiv_2206_09947.volterraLinearRadius_zero`.

## Source correspondence

- `manuscript2.tex`, Section 2 (,
  , and symmetry discussion on lines 176–179).

## Formalization notes

None.
-/

public section

open scoped ComplexConjugate Topology

namespace Papers.arxiv_2206_09947

section LinearParameter

private noncomputable def radiusOfAngle (b φ : ℝ) : ℝ :=
  2 * φ / (1 + Real.sqrt (1 + 4 * b ^ 2 * φ ^ 2))

private lemma radiusOfAngle_pos (b : ℝ) {φ : ℝ} (hφ : 0 < φ) : 0 < radiusOfAngle b φ := by
  unfold radiusOfAngle; positivity

private lemma radiusOfAngle_div_one_sub (b : ℝ) {φ : ℝ} (hφ : 0 < φ) :
    radiusOfAngle b φ / (1 - b ^ 2 * radiusOfAngle b φ ^ 2) = φ := by
  have hs_sq : Real.sqrt (1 + 4 * b ^ 2 * φ ^ 2) ^ 2 = 1 + 4 * b ^ 2 * φ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hs1 : 1 + Real.sqrt (1 + 4 * b ^ 2 * φ ^ 2) ≠ 0 := by positivity
  have hsq : (1 + Real.sqrt (1 + 4 * b ^ 2 * φ ^ 2)) ^ 2 =
      2 * (1 + Real.sqrt (1 + 4 * b ^ 2 * φ ^ 2)) + 4 * b ^ 2 * φ ^ 2 := by
    linear_combination hs_sq
  have hs_eq : Real.sqrt (1 + b ^ 2 * φ ^ 2 * 4) = Real.sqrt (1 + 4 * b ^ 2 * φ ^ 2) := by
    congr 1; ring
  have hden : 1 - b ^ 2 * radiusOfAngle b φ ^ 2 =
      2 / (1 + Real.sqrt (1 + 4 * b ^ 2 * φ ^ 2)) := by
    rw [radiusOfAngle]; field_simp [hs1]; rw [hs_eq]; linear_combination hs_sq
  rw [hden, radiusOfAngle]; field_simp [hs1]

private lemma eq_radiusOfAngle_of_div_eq {b ρ φ : ℝ} (hρ : 0 < ρ) (hφ : 0 < φ)
    (heq : ρ / (1 - b ^ 2 * ρ ^ 2) = φ) : ρ = radiusOfAngle b φ := by
  have hden : 0 < 1 - b ^ 2 * ρ ^ 2 := by
    by_contra! hle
    rcases hle.eq_or_lt with h0 | hlt
    · rw [h0, div_zero] at heq; linarith
    · exact absurd (div_neg_of_pos_of_neg hρ hlt) (by linarith)
  have hmul : φ * (1 - b ^ 2 * ρ ^ 2) = ρ := ((div_eq_iff hden.ne').1 heq).symm
  have hquad : (2 * (φ / ρ) - 1) ^ 2 = 1 + 4 * b ^ 2 * φ ^ 2 := by
    field_simp [hρ.ne']
    have hdiff : φ - ρ = φ * b ^ 2 * ρ ^ 2 := by linarith
    calc (2 * φ - ρ) ^ 2 = ρ ^ 2 + 4 * (φ - ρ) * φ := by ring
      _ = ρ ^ 2 + 4 * (φ * b ^ 2 * ρ ^ 2) * φ := by rw [hdiff]
      _ = ρ ^ 2 * (1 + 4 * b ^ 2 * φ ^ 2) := by ring
      _ = ρ ^ 2 * (1 + φ ^ 2 * 4 * b ^ 2) := by ring
  have hnonneg : 0 ≤ 2 * (φ / ρ) - 1 := by
    have hge1 : 1 ≤ φ / ρ := by
      rw [← heq, div_div_cancel_left₀ hρ.ne', one_le_inv₀ hden]; exact sub_le_self 1 (by positivity)
    linarith
  have hsqrt : 2 * (φ / ρ) - 1 = Real.sqrt (1 + 4 * b ^ 2 * φ ^ 2) := by
    rw [← Real.sqrt_sq hnonneg, hquad]
  have hs : 1 + Real.sqrt (1 + 4 * b ^ 2 * φ ^ 2) ≠ 0 := by positivity
  unfold radiusOfAngle
  rw [eq_div_iff hs, ← hsqrt]
  field_simp [hρ.ne']; ring

private lemma inv_radiusOfAngle_eq (b : ℝ) {φ : ℝ} (hφ : 0 < φ) :
    (radiusOfAngle b φ)⁻¹ = (2 * φ)⁻¹ + Real.sqrt ((4 * φ ^ 2)⁻¹ + b ^ 2) := by
  have hsq : Real.sqrt ((4 * φ ^ 2)⁻¹ + b ^ 2) =
      Real.sqrt (1 + 4 * b ^ 2 * φ ^ 2) / (2 * φ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * φ), ← Real.sqrt_div (by positivity)]
    congr 1; field_simp [hφ.ne']; ring
  rw [hsq, radiusOfAngle, inv_div]; ring

private lemma hasDerivAt_cot_of_mem_Ioo {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt Real.cot (-1 / Real.sin φ ^ 2) φ := by
  have hsin : Real.sin φ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).ne'
  have hcot : Real.cot = fun x ↦ Real.cos x / Real.sin x :=
    funext fun x ↦ Real.cot_eq_cos_div_sin x
  rw [hcot]
  convert (Real.hasDerivAt_cos φ).div (Real.hasDerivAt_sin φ) hsin using 1
  linear_combination (Real.sin_sq_add_cos_sq φ) / Real.sin φ ^ 2

private noncomputable def cotDivRadius (b φ : ℝ) : ℝ :=
  Real.cot φ / radiusOfAngle b φ

private lemma strictAntiOn_cotDivRadius (b : ℝ) :
    StrictAntiOn (cotDivRadius b) (Set.Ioo 0 Real.pi) := by
  let f : ℝ → ℝ := fun φ ↦ (2 * φ)⁻¹ + Real.sqrt ((4 * φ ^ 2)⁻¹ + b ^ 2)
  have hG : ∀ φ ∈ Set.Ioo 0 Real.pi, cotDivRadius b φ = Real.cot φ * f φ := fun φ hφ ↦ by
    rw [cotDivRadius, div_eq_mul_inv, inv_radiusOfAngle_eq b hφ.1]
  have hcont : ContinuousOn (cotDivRadius b) (Set.Ioo 0 Real.pi) := by
    refine ContinuousOn.congr ?_ hG
    have hcot : ContinuousOn Real.cot (Set.Ioo 0 Real.pi) := fun φ hφ ↦
      (hasDerivAt_cot_of_mem_Ioo hφ).continuousAt.continuousWithinAt
    refine hcot.mul (((continuousOn_const.mul continuousOn_id).inv₀
      fun φ (hφ : φ ∈ Set.Ioo 0 Real.pi) ↦ by simp [hφ.1.ne']).add
        (ContinuousOn.sqrt (((continuousOn_const.mul (continuousOn_id.pow 2)).inv₀
          fun φ (hφ : φ ∈ Set.Ioo 0 Real.pi) ↦ by simp [hφ.1.ne']).add continuousOn_const)))
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi) hcont fun φ hφ ↦ ?_
  rw [interior_Ioo] at hφ
  have hφ0 : 0 < φ := hφ.1
  have hsin0 : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  have hd1 : HasDerivAt (fun t : ℝ ↦ (2 * t)⁻¹) (-((2 * φ ^ 2)⁻¹)) φ := by
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 φ := by
      simpa using (hasDerivAt_id φ).const_mul 2
    convert h2.inv (by positivity) using 1; field_simp [hφ0.ne']
  have hd2 : HasDerivAt (fun t : ℝ ↦ (4 * t ^ 2)⁻¹ + b ^ 2) (-((2 * φ ^ 3)⁻¹)) φ := by
    have h4 : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2) (4 * (2 * φ)) φ := by
      simpa using (hasDerivAt_pow 2 φ).const_mul 4
    convert (h4.inv (by positivity)).add_const (b ^ 2) using 1; field_simp [hφ0.ne']; ring
  have hd_G : HasDerivAt (cotDivRadius b) ((-1 / Real.sin φ ^ 2) * f φ + Real.cot φ *
      (-((2 * φ ^ 2)⁻¹) + (-((2 * φ ^ 3)⁻¹)) /
        (2 * Real.sqrt ((4 * φ ^ 2)⁻¹ + b ^ 2)))) φ :=
    ((hasDerivAt_cot_of_mem_Ioo hφ).mul (hd1.add (hd2.sqrt (by positivity))))
      |>.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hφ.1 hφ.2) fun t ht ↦ hG t ht)
  rw [hd_G.deriv]
  let S : ℝ := Real.sqrt (1 + 4 * b ^ 2 * φ ^ 2)
  have hS1 : 1 ≤ S := Real.one_le_sqrt.2 (by linarith [sq_nonneg (2 * b * φ)])
  have hsqrt_eq : Real.sqrt ((4 * φ ^ 2)⁻¹ + b ^ 2) = S / (2 * φ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * φ), ← Real.sqrt_div (by positivity)]
    congr 1; field_simp [hφ0.ne']; ring
  have hf_eq : f φ = (1 + S) / (2 * φ) := by dsimp only [f]; rw [hsqrt_eq]; ring
  have hderiv_simp : (-1 / Real.sin φ ^ 2) * f φ + Real.cot φ * (-((2 * φ ^ 2)⁻¹) +
      (-((2 * φ ^ 3)⁻¹)) / (2 * Real.sqrt ((4 * φ ^ 2)⁻¹ + b ^ 2))) =
      -(f φ / Real.sin φ ^ 2) * (1 + Real.sin φ * Real.cos φ / (φ * S)) := by
    rw [Real.cot_eq_cos_div_sin, hsqrt_eq, hf_eq]
    have hS0 : S ≠ 0 := by linarith
    field_simp [hφ0.ne', hsin0.ne', hS0]; ring
  rw [hderiv_simp]
  have hf_pos : 0 < f φ := by rw [hf_eq]; positivity
  have hbracket : 0 < 1 + Real.sin φ * Real.cos φ / (φ * S) := by
    rcases le_or_gt φ (Real.pi / 2) with hle | hgt
    · have : 0 ≤ Real.sin φ * Real.cos φ / (φ * S) := div_nonneg
        (mul_nonneg hsin0.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩)) (by positivity)
      linarith
    · have hpi2 : 1 < φ * S := by
        have h1 : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
        nlinarith [h1, hgt, hS1]
      have hsc : |Real.sin φ * Real.cos φ| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (Real.abs_sin_le_one φ) (Real.abs_cos_le_one φ)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hdiv : |Real.sin φ * Real.cos φ / (φ * S)| < 1 := by
        have hpos : 0 < φ * S := by positivity
        rw [abs_div, abs_of_pos hpos, div_lt_one hpos]
        exact hsc.trans_lt hpi2
      linarith [(abs_lt.1 hdiv).1]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hf_pos (sq_pos_of_pos hsin0))) hbracket

private lemma tendsto_cot_nhdsGT_zero :
    Filter.Tendsto Real.cot (𝓝[>] (0 : ℝ)) Filter.atTop := by
  have hcos : Filter.Tendsto Real.cos (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [Real.cos_zero] using (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsin : Filter.Tendsto Real.sin (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [Real.sin_zero] using
        (Real.continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with x hx
          exact Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
  exact (hsin.inv_tendsto_nhdsGT_zero.atTop_mul_pos zero_lt_one hcos).congr fun x ↦ by
    dsimp only [Pi.inv_apply]; rw [Real.cot_eq_cos_div_sin, div_eq_inv_mul]

private lemma tendsto_cot_nhdsLT_pi :
    Filter.Tendsto Real.cot (𝓝[<] Real.pi) Filter.atBot := by
  have hcos : Filter.Tendsto Real.cos (𝓝[<] Real.pi) (𝓝 (-1)) := by
    simpa only [Real.cos_pi] using
      (Real.continuous_cos.tendsto Real.pi).mono_left nhdsWithin_le_nhds
  have hsin : Filter.Tendsto Real.sin (𝓝[<] Real.pi) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [Real.sin_pi] using
        (Real.continuous_sin.tendsto Real.pi).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with x hx
          exact Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
  exact (hsin.inv_tendsto_nhdsGT_zero.atTop_mul_neg (by norm_num) hcos).congr fun x ↦ by
    dsimp only [Pi.inv_apply]; rw [Real.cot_eq_cos_div_sin, div_eq_inv_mul]

/-- For every $\mu \in \mathbb{C}$, there is a unique positive real number $\rho > 0$ such that
$\rho / (1 - (\mathrm{Im}\,\mu)^2 \rho^2) \in (0, \pi)$ and
$\cot(\rho / (1 - (\mathrm{Im}\,\mu)^2 \rho^2)) = (\mathrm{Re}\,\mu)\,\rho$. -/
theorem existsUnique_volterraLinearRadius (μ : ℂ) :
    ∃! ρ : ℝ, 0 < ρ ∧
      ρ / (1 - μ.im ^ 2 * ρ ^ 2) ∈ Set.Ioo 0 Real.pi ∧
      Real.cot (ρ / (1 - μ.im ^ 2 * ρ ^ 2)) = μ.re * ρ := by
  let α : ℝ := μ.re
  let b : ℝ := μ.im
  have hinv_ge : ∀ {φ : ℝ}, φ ∈ Set.Ioo 0 Real.pi →
      (2 * Real.pi)⁻¹ ≤ (radiusOfAngle b φ)⁻¹ := fun {φ} hφ ↦ by
    rw [inv_radiusOfAngle_eq b hφ.1]
    linarith [inv_anti₀ (mul_pos two_pos hφ.1) (by linarith [hφ.2] : 2 * φ ≤ 2 * Real.pi),
      Real.sqrt_nonneg ((4 * φ ^ 2)⁻¹ + b ^ 2)]
  have hbij : ∃! φ : ℝ, φ ∈ Set.Ioo 0 Real.pi ∧ cotDivRadius b φ = α := by
    have htop : Filter.Tendsto (cotDivRadius b) (𝓝[>] 0) Filter.atTop := by
      refine Filter.tendsto_atTop.2 fun M ↦ ?_
      filter_upwards [(Filter.tendsto_atTop.1 tendsto_cot_nhdsGT_zero) (max (M * (2 * Real.pi)) 1),
        Ioo_mem_nhdsGT Real.pi_pos] with φ hcot hφ
      have hcot_pos : 0 < Real.cot φ := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hcot)
      rw [cotDivRadius, div_eq_mul_inv]
      calc M = (M * (2 * Real.pi)) * (2 * Real.pi)⁻¹ := by field_simp [Real.pi_pos.ne']
        _ ≤ Real.cot φ * (2 * Real.pi)⁻¹ := by gcongr; exact (le_max_left _ _).trans hcot
        _ ≤ Real.cot φ * (radiusOfAngle b φ)⁻¹ :=
          mul_le_mul_of_nonneg_left (hinv_ge hφ) hcot_pos.le
    have hbot : Filter.Tendsto (cotDivRadius b) (𝓝[<] Real.pi) Filter.atBot := by
      refine Filter.tendsto_atBot.2 fun M ↦ ?_
      filter_upwards [(Filter.tendsto_atBot.1 tendsto_cot_nhdsLT_pi) (min (M * (2 * Real.pi)) (-1)),
        Ioo_mem_nhdsLT Real.pi_pos] with φ hcot hφ
      have hcot_neg : Real.cot φ < 0 := lt_of_le_of_lt (hcot.trans (min_le_right _ _)) (by norm_num)
      rw [cotDivRadius, div_eq_mul_inv]
      calc Real.cot φ * (radiusOfAngle b φ)⁻¹
          ≤ Real.cot φ * (2 * Real.pi)⁻¹ := mul_le_mul_of_nonpos_left (hinv_ge hφ) hcot_neg.le
        _ ≤ (M * (2 * Real.pi)) * (2 * Real.pi)⁻¹ := by gcongr; exact hcot.trans (min_le_left _ _)
        _ = M := by field_simp [Real.pi_pos.ne']
    obtain ⟨φ₁, hφ₁_gt, hφ₁_mem⟩ := ((htop.eventually (Filter.eventually_gt_atTop α)).and
      (Ioo_mem_nhdsGT Real.pi_pos)).exists
    obtain ⟨φ₂, hφ₂_lt, hφ₂_mem⟩ := ((hbot.eventually (Filter.eventually_lt_atBot α)).and
      (Ioo_mem_nhdsLT Real.pi_pos)).exists
    have h12 : φ₁ < φ₂ := by
      by_contra! hle
      rcases hle.eq_or_lt with rfl | hlt
      · linarith
      · have := (strictAntiOn_cotDivRadius b) hφ₂_mem hφ₁_mem hlt; linarith
    have hcont : ContinuousOn (cotDivRadius b) (Set.Icc φ₁ φ₂) := fun φ hφ ↦ by
      have hmem : φ ∈ Set.Ioo 0 Real.pi := ⟨hφ₁_mem.1.trans_le hφ.1, hφ.2.trans_lt hφ₂_mem.2⟩
      have hrad_cont : ContinuousAt (radiusOfAngle b) φ := by
        unfold radiusOfAngle
        fun_prop (disch := exact (by positivity : 1 + Real.sqrt (1 + 4 * b ^ 2 * φ ^ 2) ≠ 0))
      exact ((hasDerivAt_cot_of_mem_Ioo hmem).continuousAt.div hrad_cont
        (radiusOfAngle_pos b hmem.1).ne').continuousWithinAt
    obtain ⟨φ, hφ_icc, hφ_eq⟩ := intermediate_value_Icc' h12.le hcont ⟨hφ₂_lt.le, hφ₁_gt.le⟩
    have hφ_in : φ ∈ Set.Ioo 0 Real.pi := ⟨hφ₁_mem.1.trans_le hφ_icc.1, hφ_icc.2.trans_lt hφ₂_mem.2⟩
    refine ⟨φ, ⟨hφ_in, hφ_eq⟩, fun φ' ⟨hφ'_mem, hφ'_eq⟩ ↦ ?_⟩
    exact (strictAntiOn_cotDivRadius b).injOn hφ'_mem hφ_in (hφ'_eq.trans hφ_eq.symm)
  obtain ⟨φ, ⟨hφ_mem, hφ_eq⟩, hφ_uniq⟩ := hbij
  refine ⟨radiusOfAngle b φ, ⟨radiusOfAngle_pos b hφ_mem.1, ?_, ?_⟩, ?_⟩
  · rwa [radiusOfAngle_div_one_sub b hφ_mem.1]
  · rw [radiusOfAngle_div_one_sub b hφ_mem.1]
    rw [cotDivRadius, div_eq_iff (radiusOfAngle_pos b hφ_mem.1).ne'] at hφ_eq
    exact hφ_eq
  · rintro ρ' ⟨hρ'0, hφ'mem, hcot'⟩
    let φ' : ℝ := ρ' / (1 - b ^ 2 * ρ' ^ 2)
    have hρ'_eq : ρ' = radiusOfAngle b φ' := eq_radiusOfAngle_of_div_eq hρ'0 hφ'mem.1 rfl
    have hG' : cotDivRadius b φ' = α := by
      rw [cotDivRadius, ← hρ'_eq, div_eq_iff hρ'0.ne']; exact hcot'
    rw [hρ'_eq, hφ_uniq φ' ⟨hφ'mem, hG'⟩]

/-- The unique positive parameter $\rho(\mu) > 0$ associated with $\mu \in \mathbb{C}$ in
Ransford–Walsh, satisfying
$\rho / (1 - (\mathrm{Im}\,\mu)^2 \rho^2) \in (0, \pi)$ and
$\cot(\rho / (1 - (\mathrm{Im}\,\mu)^2 \rho^2)) = (\mathrm{Re}\,\mu)\,\rho$. -/
noncomputable def volterraLinearRadius (μ : ℂ) : ℝ :=
  Classical.choose (existsUnique_volterraLinearRadius μ).exists

/-- Defining formula for `volterraLinearRadius`. -/
theorem volterraLinearRadius_def (μ : ℂ) :
    volterraLinearRadius μ = Classical.choose (existsUnique_volterraLinearRadius μ).exists := by rfl

/-- Specification of `volterraLinearRadius μ`: positivity, angle bound, and cotangent identity. -/
theorem volterraLinearRadius_spec (μ : ℂ) :
    0 < volterraLinearRadius μ ∧
      volterraLinearRadius μ / (1 - μ.im ^ 2 * volterraLinearRadius μ ^ 2) ∈ Set.Ioo 0 Real.pi ∧
      Real.cot (volterraLinearRadius μ / (1 - μ.im ^ 2 * volterraLinearRadius μ ^ 2)) =
        μ.re * volterraLinearRadius μ :=
  Classical.choose_spec (existsUnique_volterraLinearRadius μ).exists

/-- Characterization of `volterraLinearRadius μ`. -/
theorem volterraLinearRadius_eq_iff {μ : ℂ} {ρ : ℝ} :
    volterraLinearRadius μ = ρ ↔
      0 < ρ ∧ ρ / (1 - μ.im ^ 2 * ρ ^ 2) ∈ Set.Ioo 0 Real.pi ∧
        Real.cot (ρ / (1 - μ.im ^ 2 * ρ ^ 2)) = μ.re * ρ :=
  ⟨fun h ↦ h ▸ volterraLinearRadius_spec μ,
   fun h ↦ (existsUnique_volterraLinearRadius μ).unique (volterraLinearRadius_spec μ) h⟩

/-- `volterraLinearRadius μ` is strictly positive for every $\mu \in \mathbb{C}$. -/
theorem volterraLinearRadius_pos (μ : ℂ) : 0 < volterraLinearRadius μ :=
  (volterraLinearRadius_spec μ).1

/-- The angle $\phi(\mu) = \rho(\mu) / (1 - (\mathrm{Im}\,\mu)^2 \rho(\mu)^2)$ lies in
$(0, \pi)$. -/
theorem volterraLinearRadius_angle_mem_Ioo (μ : ℂ) :
    volterraLinearRadius μ / (1 - μ.im ^ 2 * volterraLinearRadius μ ^ 2) ∈ Set.Ioo 0 Real.pi :=
  (volterraLinearRadius_spec μ).2.1

/-- Strict denominator positivity $(\mathrm{Im}\,\mu)^2 \rho(\mu)^2 < 1$. -/
theorem volterraLinearRadius_sq_mul_im_sq_lt_one (μ : ℂ) :
    μ.im ^ 2 * volterraLinearRadius μ ^ 2 < 1 := by
  have hρ := volterraLinearRadius_pos μ
  have hφ := (volterraLinearRadius_angle_mem_Ioo μ).1
  by_contra! hle
  rcases hle.eq_or_lt with h1 | hgt
  · have : 1 - μ.im ^ 2 * volterraLinearRadius μ ^ 2 = 0 := by linarith
    rw [this, div_zero] at hφ; exact lt_irrefl 0 hφ
  · exact absurd (div_neg_of_pos_of_neg hρ (by linarith)) hφ.not_gt

/-- Cotangent equation $\cot(\rho(\mu)/(1 - (\mathrm{Im}\,\mu)^2\rho(\mu)^2)) =
(\mathrm{Re}\,\mu)\,\rho(\mu)$. -/
theorem cot_volterraLinearRadius_angle_eq (μ : ℂ) :
    Real.cot (volterraLinearRadius μ / (1 - μ.im ^ 2 * volterraLinearRadius μ ^ 2)) =
      μ.re * volterraLinearRadius μ :=
  (volterraLinearRadius_spec μ).2.2

/-- Conjugation invariance of `volterraLinearRadius`. -/
theorem volterraLinearRadius_conj (μ : ℂ) :
    volterraLinearRadius (star μ) = volterraLinearRadius μ := by
  rw [volterraLinearRadius_eq_iff]
  simpa [Complex.star_def] using volterraLinearRadius_spec μ

/-- Symmetry under negating the imaginary part: $\rho(\alpha - i\beta) = \rho(\alpha + i\beta)$. -/
theorem volterraLinearRadius_neg_im (α β : ℝ) :
    volterraLinearRadius ((α : ℂ) - Complex.I * (β : ℂ)) =
      volterraLinearRadius ((α : ℂ) + Complex.I * (β : ℂ)) := by
  have hstar : star ((α : ℂ) + Complex.I * (β : ℂ)) = (α : ℂ) - Complex.I * (β : ℂ) := by
    apply Complex.ext <;> simp
  rw [← hstar, volterraLinearRadius_conj]

/-- At $\mu = 0$, $\rho(0) = \pi / 2$. -/
theorem volterraLinearRadius_zero : volterraLinearRadius 0 = Real.pi / 2 := by
  rw [volterraLinearRadius_eq_iff]
  refine ⟨Real.pi_div_two_pos, ?_, ?_⟩
  · simp only [Complex.zero_im, zero_pow two_ne_zero, zero_mul, sub_zero, div_one, Set.mem_Ioo]
    exact ⟨Real.pi_div_two_pos, half_lt_self Real.pi_pos⟩
  · simp [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two]

end LinearParameter

end Papers.arxiv_2206_09947

end
