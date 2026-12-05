module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, Hachem Hichri, "Periodic
   expansion of one by Salem numbers", arXiv:2206.06675, https://arxiv.org/abs/2206.06675, DOI:
   https://doi.org/10.1017/etds.2022.66. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2206_06675.SexticCertificateData
public import Papers.arxiv_2206_06675.SexticCosineBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Trapezoid Domains and Pushforward Integral Quadrature Bounds (Section 4)

Defines the closed trapezoid `trapSet t` in $(\alpha_1, \alpha_2)$ associated to a
`VerifiedTrapezoid`, establishes its closedness and measurability, proves the second-derivative
linearization bound for $\arccos(-y/2)$ on $(-2, 2)$, and proves the pushforward Lebesgue integral
lower bound `trapSet_lintegral_ge` used by the $320$-trapezoid torus-coverage certificate.
-/

@[expose] public section

namespace Papers.arxiv_2206_06675

open MeasureTheory Set
open scoped ENNReal Real

section TrapezoidSet

/-- Closed trapezoid in $(-2, 2)^2$ associated to a `VerifiedTrapezoid`. -/
noncomputable def trapSet (t : VerifiedTrapezoid) : Set (ℝ × ℝ) :=
  let S : ℝ := (gridScale : ℝ)
  let x₀ : ℝ := (t.ax0 : ℝ) / S
  let x₁ : ℝ := ((t.ax0 + t.dx : ℤ) : ℝ) / S
  let y₀₀ : ℝ := (t.ay00 : ℝ) / S
  let y₀₁ : ℝ := (t.ay01 : ℝ) / S
  let y₁₀ : ℝ := (t.ay10 : ℝ) / S
  let y₁₁ : ℝ := (t.ay11 : ℝ) / S
  {p : ℝ × ℝ | ∃ u ∈ Set.Icc (0 : ℝ) 1,
    p.1 = (1 - u) * x₀ + u * x₁ ∧
      p.2 ∈ Set.Icc ((1 - u) * y₀₀ + u * y₁₀) ((1 - u) * y₀₁ + u * y₁₁)}

private lemma convex_comb_mem_Ioo {u a₀ a₁ lo hi : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ha₀_lo : lo < a₀) (ha₀_hi : a₀ < hi)
    (ha₁_lo : lo < a₁) (ha₁_hi : a₁ < hi) :
    lo < (1 - u) * a₀ + u * a₁ ∧ (1 - u) * a₀ + u * a₁ < hi := by
  have h1u : 0 ≤ 1 - u := by linarith
  have hlo1 : (1 - u) * lo ≤ (1 - u) * a₀ := mul_le_mul_of_nonneg_left ha₀_lo.le h1u
  have hlo2 : u * lo ≤ u * a₁ := mul_le_mul_of_nonneg_left ha₁_lo.le hu0
  have hhi1 : (1 - u) * a₀ ≤ (1 - u) * hi := mul_le_mul_of_nonneg_left ha₀_hi.le h1u
  have hhi2 : u * a₁ ≤ u * hi := mul_le_mul_of_nonneg_left ha₁_hi.le hu0
  by_cases hu_zero : u = 0
  · subst hu_zero; constructor <;> linarith
  · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_zero)
    have hlo2' : u * lo < u * a₁ := mul_lt_mul_of_pos_left ha₁_lo hu_pos
    have hhi2' : u * a₁ < u * hi := mul_lt_mul_of_pos_left ha₁_hi hu_pos
    constructor <;> linarith

private lemma convex_comb_le {u a₀ a₁ b₀ b₁ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) :
    (1 - u) * a₀ + u * a₁ ≤ (1 - u) * b₀ + u * b₁ := by
  nlinarith

/-- Every `trapSet t` is closed in $\mathbb{R}^2$. -/
theorem isClosed_trapSet (t : VerifiedTrapezoid) : IsClosed (trapSet t) := by
  let S : ℝ := (gridScale : ℝ)
  let x₀ : ℝ := (t.ax0 : ℝ) / S
  let x₁ : ℝ := ((t.ax0 + t.dx : ℤ) : ℝ) / S
  let y₀₀ : ℝ := (t.ay00 : ℝ) / S
  let y₀₁ : ℝ := (t.ay01 : ℝ) / S
  let y₁₀ : ℝ := (t.ay10 : ℝ) / S
  let y₁₁ : ℝ := (t.ay11 : ℝ) / S
  let S₀ : Set (ℝ × ℝ × ℝ) :=
    {q | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧
      q.2.1 = (1 - q.1) * x₀ + q.1 * x₁ ∧
      (1 - q.1) * y₀₀ + q.1 * y₁₀ ≤ q.2.2 ∧
      q.2.2 ≤ (1 - q.1) * y₀₁ + q.1 * y₁₁}
  have hS₀_closed : IsClosed S₀ := by
    dsimp only [S₀]
    rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_and]
    refine (isClosed_Icc.preimage (continuous_fst (X := ℝ) (Y := ℝ × ℝ))).inter ?_
    refine (isClosed_eq continuous_snd.fst (by fun_prop)).inter ?_
    exact (isClosed_le (by fun_prop) continuous_snd.snd).inter
      (isClosed_le continuous_snd.snd (by fun_prop))
  have hS₀_sub : S₀ ⊆ Set.Icc (0 : ℝ) 1 ×ˢ
      (Set.Icc (min x₀ x₁) (max x₀ x₁) ×ˢ
        Set.Icc (min y₀₀ y₁₀) (max y₀₁ y₁₁)) := by
    rintro ⟨u, x, y⟩ ⟨hu, hx, hy_lo, hy_hi⟩
    refine ⟨hu, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have := convex_comb_le hu.1 hu.2 (min_le_left x₀ x₁) (min_le_right x₀ x₁)
      linarith
    · have := convex_comb_le hu.1 hu.2 (le_max_left x₀ x₁) (le_max_right x₀ x₁)
      linarith
    · have := convex_comb_le hu.1 hu.2 (min_le_left y₀₀ y₁₀) (min_le_right y₀₀ y₁₀)
      linarith
    · have := convex_comb_le hu.1 hu.2 (le_max_left y₀₁ y₁₁) (le_max_right y₀₁ y₁₁)
      linarith
  have hS₀_compact : IsCompact S₀ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset hS₀_closed hS₀_sub
  have himg : Prod.snd '' S₀ = trapSet t := by
    ext p
    simp only [mem_image, mem_ofPred_eq, trapSet, S₀, S, x₀, x₁, y₀₀, y₀₁, y₁₀, y₁₁]
    constructor
    · rintro ⟨⟨u, x, y⟩, ⟨hu, hx, hy⟩, rfl⟩
      exact ⟨u, hu, hx, hy⟩
    · rintro ⟨u, hu, hp1, hp2⟩
      exact ⟨⟨u, p.1, p.2⟩, ⟨hu, hp1, hp2⟩, rfl⟩
  rw [← himg]
  exact (hS₀_compact.image continuous_snd).isClosed

/-- Every `trapSet t` is measurable in $\mathbb{R}^2$. -/
theorem measurableSet_trapSet (t : VerifiedTrapezoid) : MeasurableSet (trapSet t) :=
  (isClosed_trapSet t).measurableSet

/-- Domain bounds on points of `trapSet t` when the grid inequalities hold. -/
theorem trapSet_mem_bounds {t : VerifiedTrapezoid}
    (hdom : -2 * gridScale < t.ay00 ∧ t.ay00 ≤ t.ay01 ∧ t.ay01 < t.ax0 ∧
      -2 * gridScale < t.ay10 ∧ t.ay10 ≤ t.ay11 ∧ t.ay11 < t.ax0 + t.dx ∧
      0 < t.dx ∧ t.ax0 + t.dx < 2 * gridScale)
    {p : ℝ × ℝ} (hp : p ∈ trapSet t) :
    -2 < p.1 ∧ p.1 < 2 ∧ -2 < p.2 ∧ p.2 < 2 ∧ p.2 < p.1 := by
  have hS : (0 : ℝ) < (gridScale : ℝ) := by rw [gridScale_def]; norm_num
  rcases hdom with ⟨hay00, hay01, hax0, hay10, hay11, hax1y, hdx, hax1⟩
  obtain ⟨u, hu, hp1, hp2⟩ := hp
  have hx0_gt : -2 < (t.ax0 : ℝ) / (gridScale : ℝ) := by
    rw [lt_div_iff₀ hS]; exact_mod_cast (by omega : -2 * gridScale < t.ax0)
  have hx1_lt : ((t.ax0 + t.dx : ℤ) : ℝ) / (gridScale : ℝ) < 2 := by
    rw [div_lt_iff₀ hS]; exact_mod_cast hax1
  have hy00_gt : -2 < (t.ay00 : ℝ) / (gridScale : ℝ) := by
    rw [lt_div_iff₀ hS]; exact_mod_cast hay00
  have hy10_gt : -2 < (t.ay10 : ℝ) / (gridScale : ℝ) := by
    rw [lt_div_iff₀ hS]; exact_mod_cast hay10
  have hy01_lt : (t.ay01 : ℝ) / (gridScale : ℝ) < (t.ax0 : ℝ) / (gridScale : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast hax0) hS
  have hy11_lt : (t.ay11 : ℝ) / (gridScale : ℝ) <
      ((t.ax0 + t.dx : ℤ) : ℝ) / (gridScale : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast hax1y) hS
  have hy0_le : (t.ay00 : ℝ) / (gridScale : ℝ) ≤ (t.ay01 : ℝ) / (gridScale : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hay01) hS.le
  have hy1_le : (t.ay10 : ℝ) / (gridScale : ℝ) ≤ (t.ay11 : ℝ) / (gridScale : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hay11) hS.le
  have hx_lt : (t.ax0 : ℝ) / (gridScale : ℝ) < ((t.ax0 + t.dx : ℤ) : ℝ) / (gridScale : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast (by omega : t.ax0 < t.ax0 + t.dx)) hS
  have hp1_bnds := convex_comb_mem_Ioo hu.1 hu.2 hx0_gt (lt_trans hx_lt hx1_lt)
    (lt_trans hx0_gt hx_lt) hx1_lt
  have hp1_gt : -2 < p.1 := hp1 ▸ hp1_bnds.1
  have hp1_lt : p.1 < 2 := hp1 ▸ hp1_bnds.2
  have hp2_gt : -2 < p.2 := lt_of_lt_of_le
    (convex_comb_mem_Ioo hu.1 hu.2 hy00_gt
      (lt_of_le_of_lt hy0_le (lt_trans hy01_lt (lt_trans hx_lt hx1_lt)))
      hy10_gt (lt_of_le_of_lt hy1_le (lt_trans hy11_lt hx1_lt))).1 hp2.1
  have hp2_lt_p1 : p.2 < p.1 := by
    have hgap := (convex_comb_mem_Ioo hu.1 hu.2
      (sub_pos.mpr hy01_lt) (by linarith : _ < (10 : ℝ))
      (sub_pos.mpr hy11_lt) (by linarith : _ < (10 : ℝ))).1
    have hp2_hi := hp2.2
    rw [hp1]; linarith
  exact ⟨hp1_gt, hp1_lt, hp2_gt, lt_trans hp2_lt_p1 hp1_lt, hp2_lt_p1⟩

end TrapezoidSet

end Papers.arxiv_2206_06675

end

public section

namespace Papers.arxiv_2206_06675

open MeasureTheory Set
open scoped ENNReal Real

section CalculusAndQuadrature

private lemma four_sub_sq_pos {y : ℝ} (hy0 : -2 < y) (hy1 : y < 2) : 0 < 4 - y ^ 2 := by
  nlinarith

private lemma one_sub_neg_half_sq_eq {y : ℝ} :
    1 - (-y / 2) ^ 2 = (4 - y ^ 2) / 4 := by ring

private lemma sqrt_one_sub_neg_half_sq {y : ℝ} (hy0 : -2 < y) (hy1 : y < 2) :
    Real.sqrt (1 - (-y / 2) ^ 2) = Real.sqrt (4 - y ^ 2) / 2 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [one_sub_neg_half_sq_eq, Real.sqrt_div (four_sub_sq_pos hy0 hy1).le, h4]

private lemma hasDerivAt_arccos_neg_half {y : ℝ} (hy0 : -2 < y) (hy1 : y < 2) :
    HasDerivAt (fun t ↦ Real.arccos (-t / 2)) (1 / Real.sqrt (4 - y ^ 2)) y := by
  have h1 : -y / 2 ≠ -1 := by linarith
  have h2 : -y / 2 ≠ 1 := by linarith
  have hinner : HasDerivAt (fun t : ℝ ↦ -t / 2) (-(1 / 2 : ℝ)) y := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' y).neg.mul_const ((2 : ℝ)⁻¹))
  have hcomp := (Real.hasDerivAt_arccos h1 h2).comp y hinner
  convert hcomp using 1
  · rfl
  · have h4 := four_sub_sq_pos hy0 hy1
    have hsqrt_pos : 0 < Real.sqrt (4 - y ^ 2) := Real.sqrt_pos.mpr h4
    rw [sqrt_one_sub_neg_half_sq hy0 hy1]
    field_simp [hsqrt_pos.ne']

private lemma hasDerivAt_neg_sqrt_four_sub_sq {y : ℝ} (hy0 : -2 < y) (hy1 : y < 2) :
    HasDerivAt (fun t ↦ -Real.sqrt (4 - t ^ 2)) (y / Real.sqrt (4 - y ^ 2)) y := by
  have h4 := four_sub_sq_pos hy0 hy1
  have hsqrt_pos : 0 < Real.sqrt (4 - y ^ 2) := Real.sqrt_pos.mpr h4
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 y := hasDerivAt_id' y
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
    convert hid.mul hid using 1
    · ext t; simp [sq]
    · ring
  have hsub : HasDerivAt (fun t : ℝ ↦ 4 - t ^ 2) (-(2 * y)) y := by
    convert (hasDerivAt_const y (4 : ℝ)).sub hsq using 1
    ring
  have h := (hsub.sqrt h4.ne').neg
  convert h using 1
  field_simp [hsqrt_pos.ne']

private lemma hasDerivAt_inv_sqrt_four_sub_sq {y : ℝ} (hy0 : -2 < y) (hy1 : y < 2) :
    HasDerivAt (fun t ↦ 1 / Real.sqrt (4 - t ^ 2))
      (y / ((4 - y ^ 2) * Real.sqrt (4 - y ^ 2))) y := by
  have h4 := four_sub_sq_pos hy0 hy1
  have hsqrt_pos : 0 < Real.sqrt (4 - y ^ 2) := Real.sqrt_pos.mpr h4
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 y := hasDerivAt_id' y
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
    convert hid.mul hid using 1
    · ext t; simp [sq]
    · ring
  have hsub : HasDerivAt (fun t : ℝ ↦ 4 - t ^ 2) (-(2 * y)) y := by
    convert (hasDerivAt_const y (4 : ℝ)).sub hsq using 1
    ring
  have h := (hsub.sqrt h4.ne').inv hsqrt_pos.ne'
  simp only [one_div]
  convert h using 1
  have hsq' : Real.sqrt (4 - y ^ 2) ^ 2 = 4 - y ^ 2 := Real.sq_sqrt h4.le
  calc y / ((4 - y ^ 2) * Real.sqrt (4 - y ^ 2))
      = y / (Real.sqrt (4 - y ^ 2) ^ 2 * Real.sqrt (4 - y ^ 2)) := by rw [hsq']
    _ = -(-(2 * y) / (2 * Real.sqrt (4 - y ^ 2))) / Real.sqrt (4 - y ^ 2) ^ 2 := by
        field_simp [hsqrt_pos.ne']

/-- Exact integral of $1/\sqrt{4 - x^2}$ on $[x_0, x_1] \subset (-2, 2)$. -/
theorem integral_inv_sqrt_four_sub_sq {x₀ x₁ : ℝ} (hx₀ : -2 < x₀) (hx₁ : x₁ < 2) (hle : x₀ ≤ x₁) :
    ∫ x in x₀..x₁, 1 / Real.sqrt (4 - x ^ 2) =
      Real.arccos (-x₁ / 2) - Real.arccos (-x₀ / 2) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x₀) (b := x₁)
    (f := fun x : ℝ ↦ Real.arccos (-x / 2))
    (f' := fun x : ℝ ↦ 1 / Real.sqrt (4 - x ^ 2))
    (fun x hx ↦ ?_) (ContinuousOn.intervalIntegrable (a := x₀) (b := x₁) ?_)
  · rw [Set.uIcc_of_le hle] at hx
    exact hasDerivAt_arccos_neg_half (lt_of_lt_of_le hx₀ hx.1) (lt_of_le_of_lt hx.2 hx₁)
  · rw [Set.uIcc_of_le hle]
    refine ContinuousOn.div continuousOn_const ?_ fun x hx ↦ ?_
    · exact Continuous.continuousOn (by fun_prop)
    · exact (Real.sqrt_pos.mpr (four_sub_sq_pos (lt_of_lt_of_le hx₀ hx.1)
        (lt_of_le_of_lt hx.2 hx₁))).ne'

/-- Exact integral of $x/\sqrt{4 - x^2}$ on $[x_0, x_1] \subset (-2, 2)$. -/
theorem integral_id_div_sqrt_four_sub_sq {x₀ x₁ : ℝ}
    (hx₀ : -2 < x₀) (hx₁ : x₁ < 2) (hle : x₀ ≤ x₁) :
    ∫ x in x₀..x₁, x / Real.sqrt (4 - x ^ 2) =
      Real.sqrt (4 - x₀ ^ 2) - Real.sqrt (4 - x₁ ^ 2) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x₀) (b := x₁)
    (f := fun t ↦ -Real.sqrt (4 - t ^ 2))
    (f' := fun t ↦ t / Real.sqrt (4 - t ^ 2))
    (fun x hx ↦ ?_) (ContinuousOn.intervalIntegrable (a := x₀) (b := x₁) ?_)
  · linarith
  · rw [Set.uIcc_of_le hle] at hx
    exact hasDerivAt_neg_sqrt_four_sub_sq (lt_of_lt_of_le hx₀ hx.1) (lt_of_le_of_lt hx.2 hx₁)
  · rw [Set.uIcc_of_le hle]
    refine ContinuousOn.div continuousOn_id ?_ fun x hx ↦ ?_
    · exact Continuous.continuousOn (by fun_prop)
    · exact (Real.sqrt_pos.mpr (four_sub_sq_pos (lt_of_lt_of_le hx₀ hx.1)
        (lt_of_le_of_lt hx.2 hx₁))).ne'

private lemma le_eighth_of_deriv2_le {f f' f'' : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hcont : ContinuousOn f (Set.Icc 0 1))
    (hd1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hd2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hbnd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f'' t ≤ K)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    -f u ≤ K / 8 := by
  let ψ : ℝ → ℝ := fun t ↦ f t - (K / 2) * t * (t - 1)
  let ψ' : ℝ → ℝ := fun t ↦ f' t - K * (t - 1 / 2)
  let ψ'' : ℝ → ℝ := fun t ↦ f'' t - K
  have hψ0 : ψ 0 = 0 := by simp [ψ, hf0]
  have hψ1 : ψ 1 = 0 := by simp [ψ, hf1]
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
    hcont.sub (Continuous.continuousOn (by fun_prop))
  have hψ_d1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have hp : HasDerivAt (fun s : ℝ ↦ (K / 2) * s * (s - 1)) (K * (t - 1 / 2)) t := by
      have h := ((hasDerivAt_id' t).const_mul (K / 2)).mul ((hasDerivAt_id' t).sub_const 1)
      convert h using 1; ring
    exact (hd1 t ht).sub hp
  have hψ'_d2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ' (ψ'' t) t := by
    intro t ht
    have hp : HasDerivAt (fun s : ℝ ↦ K * (s - 1 / 2)) K t := by
      simpa using ((hasDerivAt_id' t).sub_const (1 / 2 : ℝ)).const_mul K
    exact (hd2 t ht).sub hp
  have hψ'_anti : AntitoneOn ψ' (Set.Ioo (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1) ?_ ?_ ?_
    · exact fun t ht ↦ (hψ'_d2 t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioo]; exact fun t ht ↦ (hψ'_d2 t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]; intro t ht
      rw [(hψ'_d2 t ht).deriv]; dsimp [ψ'']; linarith [hbnd t ht]
  obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero zero_lt_one hψ_cont (hψ0.trans hψ1.symm) hψ_d1
  have hψu : 0 ≤ ψ u := by
    rcases le_total u c with huc | hcu
    · have hmono : MonotoneOn ψ (Set.Icc 0 c) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
          (hψ_cont.mono (Set.Icc_subset_Icc_right hc.2.le)) ?_ ?_
        · rw [interior_Icc]; intro t ht
          exact (hψ_d1 t ⟨ht.1, lt_trans ht.2 hc.2⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro t ht
          have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_trans ht.2 hc.2⟩
          rw [(hψ_d1 t ht01).deriv, ← hc0]
          exact hψ'_anti ht01 hc ht.2.le
      rw [← hψ0]
      exact hmono ⟨le_rfl, hc.1.le⟩ ⟨hu.1, huc⟩ hu.1
    · have hanti : AntitoneOn ψ (Set.Icc c 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc c 1)
          (hψ_cont.mono (Set.Icc_subset_Icc_left hc.1.le)) ?_ ?_
        · rw [interior_Icc]; intro t ht
          exact (hψ_d1 t ⟨lt_trans hc.1 ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro t ht
          have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hc.1 ht.1, ht.2⟩
          rw [(hψ_d1 t ht01).deriv, ← hc0]
          exact hψ'_anti hc ht01 ht.1.le
      rw [← hψ1]
      exact hanti ⟨hcu, hu.2⟩ ⟨hc.2.le, le_rfl⟩ hu.2
  have hquad : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * u - 1)]
  have hmul : (K / 2) * (u * (1 - u)) ≤ (K / 2) * (1 / 4) :=
    mul_le_mul_of_nonneg_left hquad (by linarith)
  dsimp [ψ] at hψu
  linarith

private lemma abs_le_eighth_of_deriv2_bound {f f' f'' : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hcont : ContinuousOn f (Set.Icc 0 1))
    (hd1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hd2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hbnd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |f'' t| ≤ K)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |f u| ≤ K / 8 := by
  have hlo : -f u ≤ K / 8 :=
    le_eighth_of_deriv2_le hK hf0 hf1 hcont hd1 hd2 (fun t ht ↦ (abs_le.mp (hbnd t ht)).2) hu
  have hhi : -(-f u) ≤ K / 8 :=
    le_eighth_of_deriv2_le hK (by simp [hf0]) (by simp [hf1]) hcont.neg
      (fun t ht ↦ (hd1 t ht).neg) (fun t ht ↦ (hd2 t ht).neg)
      (fun t ht ↦ by linarith [(abs_le.mp (hbnd t ht)).1]) hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Second-derivative linearization bound for $y \mapsto \arccos(-y/2)$ along a segment
$[y_a, y_b] \subset (-2, 2)$. -/
theorem arccos_linearize_bound {ya yb Ymax sY : ℝ}
    (hya0 : -2 < ya) (hya1 : ya < 2) (hyb0 : -2 < yb) (hyb1 : yb < 2)
    (hY : max |ya| |yb| ≤ Ymax) (hsY : 0 < sY)
    (hsY_le : ∀ y ∈ Set.Icc (min ya yb) (max ya yb), sY ≤ Real.sqrt (4 - y ^ 2))
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |Real.arccos (-((1 - u) * ya + u * yb) / 2) -
      ((1 - u) * Real.arccos (-ya / 2) + u * Real.arccos (-yb / 2))| ≤
      Ymax * (yb - ya) ^ 2 / (8 * sY ^ 3) := by
  let y : ℝ → ℝ := fun t ↦ (1 - t) * ya + t * yb
  let f : ℝ → ℝ := fun t ↦
    Real.arccos (-y t / 2) - ((1 - t) * Real.arccos (-ya / 2) + t * Real.arccos (-yb / 2))
  let f' : ℝ → ℝ := fun t ↦
    (yb - ya) * (1 / Real.sqrt (4 - y t ^ 2)) - (Real.arccos (-yb / 2) - Real.arccos (-ya / 2))
  let f'' : ℝ → ℝ := fun t ↦
    (yb - ya) ^ 2 * (y t / ((4 - y t ^ 2) * Real.sqrt (4 - y t ^ 2)))
  have hy_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, y t ∈ Set.Icc (min ya yb) (max ya yb) := by
    intro t ht
    dsimp [y]
    rcases le_total ya yb with hab | hab
    · rw [min_eq_left hab, max_eq_right hab]
      exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    · rw [min_eq_right hab, max_eq_left hab]
      exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have hy_in2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, -2 < y t ∧ y t < 2 := by
    intro t ht
    have hmem := hy_seg t ht
    exact ⟨lt_of_lt_of_le (lt_min hya0 hyb0) hmem.1, lt_of_le_of_lt hmem.2 (max_lt hya1 hyb1)⟩
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (yb - ya) t := by
    intro t
    have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul_const ya |>.add
      ((hasDerivAt_id' t).mul_const yb)
    convert h using 1; ring
  have hK : 0 ≤ Ymax * (yb - ya) ^ 2 / sY ^ 3 := by
    have hY0 : 0 ≤ Ymax := le_trans (abs_nonneg ya) (le_trans (le_max_left _ _) hY)
    positivity
  have hbound := abs_le_eighth_of_deriv2_bound (f := f) (f' := f') (f'' := f'')
    hK (by simp [f, y]) (by simp [f, y]) ?_ ?_ ?_ ?_ hu
  · convert hbound using 1; ring
  · refine ContinuousOn.sub ?_ (Continuous.continuousOn (by fun_prop))
    refine Real.continuous_arccos.comp_continuousOn ?_
    exact Continuous.continuousOn (by dsimp [y]; fun_prop)
  · intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨hy0, hy1⟩ := hy_in2 t ht'
    have h1 := (hasDerivAt_arccos_neg_half hy0 hy1).comp t (hy_deriv t)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) * Real.arccos (-ya / 2) + s * Real.arccos (-yb / 2))
        (Real.arccos (-yb / 2) - Real.arccos (-ya / 2)) t := by
      have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul_const
        (Real.arccos (-ya / 2))).add ((hasDerivAt_id' t).mul_const (Real.arccos (-yb / 2)))
      convert h using 1; ring
    convert h1.sub h2 using 1
    · rfl
    · dsimp [f']; ring
  · intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨hy0, hy1⟩ := hy_in2 t ht'
    have h1 := ((hasDerivAt_inv_sqrt_four_sub_sq hy0 hy1).comp t (hy_deriv t)).const_mul (yb - ya)
    have h2 := h1.sub_const (Real.arccos (-yb / 2) - Real.arccos (-ya / 2))
    convert h2 using 1
    · rfl
    · dsimp [f'']; ring
  · intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨hy0, hy1⟩ := hy_in2 t ht'
    have h4 := four_sub_sq_pos hy0 hy1
    have hsqrt_ge : sY ≤ Real.sqrt (4 - y t ^ 2) := hsY_le (y t) (hy_seg t ht')
    have hden_eq : (4 - y t ^ 2) * Real.sqrt (4 - y t ^ 2) = Real.sqrt (4 - y t ^ 2) ^ 3 := by
      calc (4 - y t ^ 2) * Real.sqrt (4 - y t ^ 2)
          = Real.sqrt (4 - y t ^ 2) ^ 2 * Real.sqrt (4 - y t ^ 2) := by rw [Real.sq_sqrt h4.le]
        _ = Real.sqrt (4 - y t ^ 2) ^ 3 := by ring
    have hden_ge : sY ^ 3 ≤ (4 - y t ^ 2) * Real.sqrt (4 - y t ^ 2) := by
      rw [hden_eq]; exact pow_le_pow_left₀ hsY.le hsqrt_ge 3
    have hy_abs : |y t| ≤ Ymax := by
      have hmem := hy_seg t ht'
      have hya_lo : -max |ya| |yb| ≤ ya := by linarith [neg_abs_le ya, le_max_left |ya| |yb|]
      have hyb_lo : -max |ya| |yb| ≤ yb := by linarith [neg_abs_le yb, le_max_right |ya| |yb|]
      have habs : |y t| ≤ max |ya| |yb| := by
        rw [abs_le]
        exact ⟨le_trans (le_min hya_lo hyb_lo) hmem.1,
          le_trans hmem.2 (max_le (le_trans (le_abs_self _) (le_max_left _ _))
            (le_trans (le_abs_self _) (le_max_right _ _)))⟩
      exact le_trans habs hY
    dsimp [f'']
    rw [abs_mul, abs_sq, abs_div, abs_of_pos (lt_of_lt_of_le (by positivity) hden_ge)]
    calc (yb - ya) ^ 2 * (|y t| / ((4 - y t ^ 2) * Real.sqrt (4 - y t ^ 2)))
        ≤ (yb - ya) ^ 2 * (Ymax / sY ^ 3) :=
          mul_le_mul_of_nonneg_left
            (div_le_div₀ (le_trans (abs_nonneg _) hy_abs) hy_abs (by positivity) hden_ge)
            (sq_nonneg _)
      _ = Ymax * (yb - ya) ^ 2 / sY ^ 3 := by ring

/-- Certified pushforward integral lower bound on a single trapezoid `trapSet t`. -/
theorem trapSet_lintegral_ge {t : VerifiedTrapezoid}
    (hdom : -2 * gridScale < t.ay00 ∧ t.ay00 ≤ t.ay01 ∧ t.ay01 < t.ax0 ∧
      -2 * gridScale < t.ay10 ∧ t.ay10 ≤ t.ay11 ∧ t.ay11 < t.ax0 + t.dx ∧
      0 < t.dx ∧ t.ax0 + t.dx < 2 * gridScale)
    (hord : t.px0Hi ≤ t.px1Lo ∧ t.py00Hi ≤ t.py01Lo ∧ t.py10Hi ≤ t.py11Lo)
    (hpx : (t.px0Lo : ℝ) / (angleScale : ℝ) ≤
        Real.arccos (-((t.ax0 : ℝ) / (gridScale : ℝ)) / 2) ∧
      Real.arccos (-((t.ax0 : ℝ) / (gridScale : ℝ)) / 2) ≤
        (t.px0Hi : ℝ) / (angleScale : ℝ) ∧
      (t.px1Lo : ℝ) / (angleScale : ℝ) ≤
        Real.arccos (-(((t.ax0 + t.dx : ℤ) : ℝ) / (gridScale : ℝ)) / 2) ∧
      Real.arccos (-(((t.ax0 + t.dx : ℤ) : ℝ) / (gridScale : ℝ)) / 2) ≤
        (t.px1Hi : ℝ) / (angleScale : ℝ))
    (hsx : (t.sx0Lo : ℝ) / (angleScale : ℝ) ≤
        Real.sqrt (4 - ((t.ax0 : ℝ) / (gridScale : ℝ)) ^ 2) ∧
      Real.sqrt (4 - ((t.ax0 : ℝ) / (gridScale : ℝ)) ^ 2) ≤
        (t.sx0Hi : ℝ) / (angleScale : ℝ) ∧
      (t.sx1Lo : ℝ) / (angleScale : ℝ) ≤
        Real.sqrt (4 - (((t.ax0 + t.dx : ℤ) : ℝ) / (gridScale : ℝ)) ^ 2) ∧
      Real.sqrt (4 - (((t.ax0 + t.dx : ℤ) : ℝ) / (gridScale : ℝ)) ^ 2) ≤
        (t.sx1Hi : ℝ) / (angleScale : ℝ))
    (hpy : Real.arccos (-((t.ay00 : ℝ) / (gridScale : ℝ)) / 2) ≤
        (t.py00Hi : ℝ) / (angleScale : ℝ) ∧
      (t.py01Lo : ℝ) / (angleScale : ℝ) ≤
        Real.arccos (-((t.ay01 : ℝ) / (gridScale : ℝ)) / 2) ∧
      Real.arccos (-((t.ay10 : ℝ) / (gridScale : ℝ)) / 2) ≤
        (t.py10Hi : ℝ) / (angleScale : ℝ) ∧
      (t.py11Lo : ℝ) / (angleScale : ℝ) ≤
        Real.arccos (-((t.ay11 : ℝ) / (gridScale : ℝ)) / 2))
    (hsY : 0 < t.sYLo ∧ 0 < t.sYHi ∧
      (t.sYLo : ℝ) / (angleScale : ℝ) ≤
        Real.sqrt (4 - ((max (|t.ay00|) (|t.ay10|) : ℤ) : ℝ) ^ 2 / (gridScale : ℝ) ^ 2) ∧
      (t.sYHi : ℝ) / (angleScale : ℝ) ≤
        Real.sqrt (4 - ((max (|t.ay01|) (|t.ay11|) : ℤ) : ℝ) ^ 2 / (gridScale : ℝ) ^ 2))
    (hwt :
      let H0 := t.py01Lo - t.py00Hi
      let H1 := t.py11Lo - t.py10Hi
      let dpxLo := t.px1Lo - t.px0Hi
      let dpxHi := t.px1Hi - t.px0Lo
      let dsxLo := t.sx0Lo - t.sx1Hi
      let dsxHi := t.sx0Hi - t.sx1Lo
      let A := H0 * t.dx - (H1 - H0) * t.ax0
      let B := (H1 - H0) * gridScale
      let N_const := if 0 ≤ A then A * dpxLo else A * dpxHi
      let N_slope := if 0 ≤ B then B * dsxLo else B * dsxHi
      let Y0max := max (|t.ay00|) (|t.ay10|)
      let Y1max := max (|t.ay01|) (|t.ay11|)
      let c0Q2 := divCeil (Y0max * (t.ay10 - t.ay00) ^ 2 * angleScale ^ 5)
        (8 * gridScale ^ 3 * t.sYLo ^ 3)
      let c1Q2 := divCeil (Y1max * (t.ay11 - t.ay01) ^ 2 * angleScale ^ 5)
        (8 * gridScale ^ 3 * t.sYHi ^ 3)
      let curvN := divCeil ((c0Q2 + c1Q2) * dpxHi * t.dx) angleScale
      (t.wt : ℤ) * (angleScale ^ 2 * t.dx) ≤ weightScale * (N_const + N_slope - curvN)) :
    ENNReal.ofReal ((t.wt : ℝ) / (weightScale : ℝ)) ≤
      ∫⁻ α in trapSet t, ENNReal.ofReal (1 / Real.sqrt ((4 - α.1 ^ 2) * (4 - α.2 ^ 2))) := by
  have hS : (0 : ℝ) < (gridScale : ℝ) := by rw [gridScale_def]; norm_num
  have hQ : (0 : ℝ) < (angleScale : ℝ) := by rw [angleScale_def]; norm_num
  have hW : (0 : ℝ) < (weightScale : ℝ) := by rw [weightScale_def]; norm_num
  have hSint : 0 < gridScale := by rw [gridScale_def]; omega
  have hQint : 0 < angleScale := by rw [angleScale_def]; omega
  rcases hdom with ⟨hay00, hay01, hax0, hay10, hay11, hax1y, hdx, hax1⟩
  rcases hord with ⟨hpx_ord, hpy0_ord, hpy1_ord⟩
  rcases hpx with ⟨hpx0_lo, hpx0_hi, hpx1_lo, hpx1_hi⟩
  rcases hsx with ⟨hsx0_lo, hsx0_hi, hsx1_lo, hsx1_hi⟩
  rcases hpy with ⟨hpy00_hi, hpy01_lo, hpy10_hi, hpy11_lo⟩
  rcases hsY with ⟨hsYLo_pos, hsYHi_pos, hsYLo_le, hsYHi_le⟩
  set S : ℝ := (gridScale : ℝ)
  set Q : ℝ := (angleScale : ℝ)
  set x₀ : ℝ := (t.ax0 : ℝ) / S
  set x₁ : ℝ := ((t.ax0 + t.dx : ℤ) : ℝ) / S
  set y₀₀ : ℝ := (t.ay00 : ℝ) / S
  set y₀₁ : ℝ := (t.ay01 : ℝ) / S
  set y₁₀ : ℝ := (t.ay10 : ℝ) / S
  set y₁₁ : ℝ := (t.ay11 : ℝ) / S
  have hx₀_gt : -2 < x₀ := by
    have h : ((-2 * gridScale : ℤ) : ℝ) < (t.ax0 : ℝ) := by
      exact_mod_cast (by omega : -2 * gridScale < t.ax0)
    push_cast at h; dsimp [x₀, S]; rw [lt_div_iff₀ hS]; linarith
  have hx₁_lt : x₁ < 2 := by
    have h : ((t.ax0 + t.dx : ℤ) : ℝ) < ((2 * gridScale : ℤ) : ℝ) := by exact_mod_cast hax1
    push_cast at h; dsimp [x₁, S]; rw [div_lt_iff₀ hS]; push_cast; linarith
  have hx_lt : x₀ < x₁ := by
    dsimp [x₀, x₁]; refine div_lt_div_of_pos_right ?_ hS
    exact_mod_cast (by omega : t.ax0 < t.ax0 + t.dx)
  have hy₀₀_gt : -2 < y₀₀ := by
    have h : ((-2 * gridScale : ℤ) : ℝ) < (t.ay00 : ℝ) := by exact_mod_cast hay00
    push_cast at h; dsimp [y₀₀, S]; rw [lt_div_iff₀ hS]; linarith
  have hy₁₀_gt : -2 < y₁₀ := by
    have h : ((-2 * gridScale : ℤ) : ℝ) < (t.ay10 : ℝ) := by exact_mod_cast hay10
    push_cast at h; dsimp [y₁₀, S]; rw [lt_div_iff₀ hS]; linarith
  have hy₀₁_lt : y₀₁ < 2 := by
    have h : (t.ay01 : ℝ) < ((2 * gridScale : ℤ) : ℝ) := by
      exact_mod_cast (by omega : t.ay01 < 2 * gridScale)
    push_cast at h; dsimp [y₀₁, S]; rw [div_lt_iff₀ hS]; linarith
  have hy₁₁_lt : y₁₁ < 2 := by
    have h : (t.ay11 : ℝ) < ((2 * gridScale : ℤ) : ℝ) := by
      exact_mod_cast (by omega : t.ay11 < 2 * gridScale)
    push_cast at h; dsimp [y₁₁, S]; rw [div_lt_iff₀ hS]; linarith
  have hy₀_le : y₀₀ ≤ y₀₁ := div_le_div_of_nonneg_right (by exact_mod_cast hay01) hS.le
  have hy₁_le : y₁₀ ≤ y₁₁ := div_le_div_of_nonneg_right (by exact_mod_cast hay11) hS.le
  let Y0max : ℤ := max (|t.ay00|) (|t.ay10|)
  let Y1max : ℤ := max (|t.ay01|) (|t.ay11|)
  let c0Q2 : ℤ := divCeil (Y0max * (t.ay10 - t.ay00) ^ 2 * angleScale ^ 5)
    (8 * gridScale ^ 3 * t.sYLo ^ 3)
  let c1Q2 : ℤ := divCeil (Y1max * (t.ay11 - t.ay01) ^ 2 * angleScale ^ 5)
    (8 * gridScale ^ 3 * t.sYHi ^ 3)
  let c0 : ℝ := (c0Q2 : ℝ) / Q ^ 2
  let c1 : ℝ := (c1Q2 : ℝ) / Q ^ 2
  have hc0_bound : ((Y0max : ℝ) / S) * (y₁₀ - y₀₀) ^ 2 / (8 * ((t.sYLo : ℝ) / Q) ^ 3) ≤ c0 := by
    have hden_int : 0 < 8 * gridScale ^ 3 * t.sYLo ^ 3 := by positivity
    have h1 := le_divCeil (a := Y0max * (t.ay10 - t.ay00) ^ 2 * angleScale ^ 5) hden_int
    have heq : ((Y0max : ℝ) / S) * (y₁₀ - y₀₀) ^ 2 / (8 * ((t.sYLo : ℝ) / Q) ^ 3) =
        (((Y0max * (t.ay10 - t.ay00) ^ 2 * angleScale ^ 5 : ℤ) : ℝ) /
          ((8 * gridScale ^ 3 * t.sYLo ^ 3 : ℤ) : ℝ)) / Q ^ 2 := by
      dsimp [y₁₀, y₀₀, S, Q]; push_cast; field_simp [hS.ne', hQ.ne']
    rw [heq]; dsimp [c0, c0Q2]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hc1_bound : ((Y1max : ℝ) / S) * (y₁₁ - y₀₁) ^ 2 / (8 * ((t.sYHi : ℝ) / Q) ^ 3) ≤ c1 := by
    have hden_int : 0 < 8 * gridScale ^ 3 * t.sYHi ^ 3 := by positivity
    have h1 := le_divCeil (a := Y1max * (t.ay11 - t.ay01) ^ 2 * angleScale ^ 5) hden_int
    have heq : ((Y1max : ℝ) / S) * (y₁₁ - y₀₁) ^ 2 / (8 * ((t.sYHi : ℝ) / Q) ^ 3) =
        (((Y1max * (t.ay11 - t.ay01) ^ 2 * angleScale ^ 5 : ℤ) : ℝ) /
          ((8 * gridScale ^ 3 * t.sYHi ^ 3 : ℤ) : ℝ)) / Q ^ 2 := by
      dsimp [y₁₁, y₀₁, S, Q]; push_cast; field_simp [hS.ne', hQ.ne']
    rw [heq]; dsimp [c1, c1Q2]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hc0_nn : 0 ≤ c0 := by
    have hY0_nn : 0 ≤ Y0max := le_trans (abs_nonneg _) (le_max_left _ _)
    refine le_trans ?_ hc0_bound
    positivity
  have hc1_nn : 0 ≤ c1 := by
    have hY1_nn : 0 ≤ Y1max := le_trans (abs_nonneg _) (le_max_left _ _)
    refine le_trans ?_ hc1_bound
    positivity
  let H0 : ℤ := t.py01Lo - t.py00Hi
  let H1 : ℤ := t.py11Lo - t.py10Hi
  let A : ℤ := H0 * t.dx - (H1 - H0) * t.ax0
  let B : ℤ := (H1 - H0) * gridScale
  let C0 : ℝ := (A : ℝ) / (Q * (t.dx : ℝ)) - (c0 + c1)
  let C1 : ℝ := (B : ℝ) / (Q * (t.dx : ℝ))
  let L : ℝ → ℝ := fun x ↦ C0 + C1 * x
  -- Step 1: Rewrite 2D set lintegral via Tonelli's theorem
  have hprod : ∫⁻ α in trapSet t,
      ENNReal.ofReal (1 / Real.sqrt ((4 - α.1 ^ 2) * (4 - α.2 ^ 2))) =
      ∫⁻ x : ℝ, ∫⁻ y : ℝ, (trapSet t).indicator
        (fun α : ℝ × ℝ ↦ ENNReal.ofReal (1 / Real.sqrt ((4 - α.1 ^ 2) * (4 - α.2 ^ 2))))
        (x, y) := by
    rw [← lintegral_indicator (measurableSet_trapSet t), Measure.volume_eq_prod]
    exact lintegral_prod _
      (Measurable.indicator (by fun_prop) (measurableSet_trapSet t)).aemeasurable
  -- Step 2: Pointwise inner-integral lower bound for x ∈ Set.Ioc x₀ x₁
  have hslice : ∀ x ∈ Set.Ioc x₀ x₁,
      ENNReal.ofReal (L x / Real.sqrt (4 - x ^ 2)) ≤
        ∫⁻ y : ℝ, (trapSet t).indicator
          (fun α : ℝ × ℝ ↦ ENNReal.ofReal (1 / Real.sqrt ((4 - α.1 ^ 2) * (4 - α.2 ^ 2))))
          (x, y) := by
    intro x hx
    have hx_mem : x ∈ Set.Icc x₀ x₁ := ⟨hx.1.le, hx.2⟩
    have hx_gt : -2 < x := lt_of_lt_of_le hx₀_gt hx_mem.1
    have hx_lt2 : x < 2 := lt_of_le_of_lt hx_mem.2 hx₁_lt
    have h4x : 0 < 4 - x ^ 2 := four_sub_sq_pos hx_gt hx_lt2
    let u : ℝ := (x - x₀) / (x₁ - x₀)
    have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx_mem.1) (sub_pos.mpr hx_lt).le,
        (div_le_one (sub_pos.mpr hx_lt)).mpr (sub_le_sub_right hx_mem.2 x₀)⟩
    have hx_eq : x = (1 - u) * x₀ + u * x₁ := by
      dsimp [u]; field_simp [(sub_pos.mpr hx_lt).ne']; ring
    let ylo : ℝ := (1 - u) * y₀₀ + u * y₁₀
    let yhi : ℝ := (1 - u) * y₀₁ + u * y₁₁
    have hylo_gt : -2 < ylo :=
      (convex_comb_mem_Ioo hu_mem.1 hu_mem.2 hy₀₀_gt (lt_of_le_of_lt hy₀_le hy₀₁_lt)
        hy₁₀_gt (lt_of_le_of_lt hy₁_le hy₁₁_lt)).1
    have hyhi_lt : yhi < 2 :=
      (convex_comb_mem_Ioo hu_mem.1 hu_mem.2 (lt_of_lt_of_le hy₀₀_gt hy₀_le) hy₀₁_lt
        (lt_of_lt_of_le hy₁₀_gt hy₁_le) hy₁₁_lt).2
    have hylo_le_yhi : ylo ≤ yhi :=
      convex_comb_le hu_mem.1 hu_mem.2 hy₀_le hy₁_le
    have hind_eq : (fun y : ℝ ↦ (trapSet t).indicator
        (fun α : ℝ × ℝ ↦ ENNReal.ofReal (1 / Real.sqrt ((4 - α.1 ^ 2) * (4 - α.2 ^ 2))))
        (x, y)) =
        (Set.Icc ylo yhi).indicator
          (fun y : ℝ ↦ ENNReal.ofReal (1 / Real.sqrt ((4 - x ^ 2) * (4 - y ^ 2)))) := by
      ext y
      have hmem_iff : (x, y) ∈ trapSet t ↔ y ∈ Set.Icc ylo yhi := by
        simp only [trapSet, mem_ofPred_eq, ylo, yhi, S, y₀₀, y₀₁, y₁₀, y₁₁]
        constructor
        · rintro ⟨u', _, hxu', hyu'⟩
          have hu_eq : u' = u := by
            have hdiff : (u' - u) * (x₁ - x₀) = 0 := by
              dsimp [x₀, x₁, S] at hxu' hx_eq ⊢; linarith
            exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (sub_pos.mpr hx_lt).ne')
          rwa [← hu_eq]
        · intro hy; exact ⟨u, hu_mem, hx_eq, hy⟩
      by_cases hy : y ∈ Set.Icc ylo yhi
      · have hxy : (x, y) ∈ trapSet t := hmem_iff.mpr hy
        simp [Set.indicator_of_mem hy, Set.indicator_of_mem hxy]
      · have hxy : (x, y) ∉ trapSet t := fun h ↦ hy (hmem_iff.mp h)
        simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hxy]
    rw [hind_eq, lintegral_indicator measurableSet_Icc]
    have hfactor : ∀ y ∈ Set.Icc ylo yhi,
        ENNReal.ofReal (1 / Real.sqrt ((4 - x ^ 2) * (4 - y ^ 2))) =
          ENNReal.ofReal (1 / Real.sqrt (4 - x ^ 2)) *
            ENNReal.ofReal (1 / Real.sqrt (4 - y ^ 2)) := by
      intro y hy
      have h4y : 0 < 4 - y ^ 2 :=
        four_sub_sq_pos (lt_of_lt_of_le hylo_gt hy.1) (lt_of_le_of_lt hy.2 hyhi_lt)
      rw [← ENNReal.ofReal_mul (by positivity), Real.sqrt_mul h4x.le]
      congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Icc hfactor,
      lintegral_const_mul _ (by fun_prop), ← setLIntegral_congr Ioc_ae_eq_Icc]
    have hint_y : ∫⁻ y in Set.Ioc ylo yhi, ENNReal.ofReal (1 / Real.sqrt (4 - y ^ 2)) =
        ENNReal.ofReal (Real.arccos (-yhi / 2) - Real.arccos (-ylo / 2)) := by
      have hint_eq := integral_inv_sqrt_four_sub_sq hylo_gt hyhi_lt hylo_le_yhi
      have hint_ab : IntervalIntegrable (fun y ↦ 1 / Real.sqrt (4 - y ^ 2)) volume ylo yhi := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hylo_le_yhi]
        refine ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop))
          fun y hy ↦ (Real.sqrt_pos.mpr (four_sub_sq_pos (lt_of_lt_of_le hylo_gt hy.1)
            (lt_of_le_of_lt hy.2 hyhi_lt))).ne'
      rw [← hint_eq, intervalIntegral.integral_of_le hylo_le_yhi,
        ofReal_integral_eq_lintegral_ofReal hint_ab.1]
      exact ae_of_all _ fun y ↦ by positivity
    rw [hint_y, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    -- Linearization lower bound on arccos(-yhi/2) - arccos(-ylo/2)
    have hlin0 : |Real.arccos (-ylo / 2) -
        ((1 - u) * Real.arccos (-y₀₀ / 2) + u * Real.arccos (-y₁₀ / 2))| ≤ c0 := by
      refine le_trans (arccos_linearize_bound hy₀₀_gt (lt_of_le_of_lt hy₀_le hy₀₁_lt)
        hy₁₀_gt (lt_of_le_of_lt hy₁_le hy₁₁_lt) ?_ (by positivity) ?_ hu_mem) hc0_bound
      · dsimp [y₀₀, y₁₀, Y0max]; push_cast
        rw [abs_div, abs_div, abs_of_pos hS, max_div_div_right hS.le]
      · intro y hy
        refine le_trans hsYLo_le (Real.sqrt_le_sqrt ?_)
        have hy_abs : |y| ≤ ((Y0max : ℤ) : ℝ) / S := by
          have hya_lo : -max |y₀₀| |y₁₀| ≤ y₀₀ := by
            linarith [neg_abs_le y₀₀, le_max_left |y₀₀| |y₁₀|]
          have hyb_lo : -max |y₀₀| |y₁₀| ≤ y₁₀ := by
            linarith [neg_abs_le y₁₀, le_max_right |y₀₀| |y₁₀|]
          have h1 : |y| ≤ max |y₀₀| |y₁₀| := by
            rw [abs_le]
            exact ⟨le_trans (le_min hya_lo hyb_lo) hy.1,
              le_trans hy.2 (max_le (le_trans (le_abs_self _) (le_max_left _ _))
                (le_trans (le_abs_self _) (le_max_right _ _)))⟩
          refine le_trans h1 ?_
          dsimp [y₀₀, y₁₀, Y0max]; push_cast
          rw [abs_div, abs_div, abs_of_pos hS, max_div_div_right hS.le]
        have hsq : y ^ 2 ≤ (((Y0max : ℤ) : ℝ) / S) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hy_abs 2
        rw [div_pow] at hsq; linarith
    have hlin1 : |Real.arccos (-yhi / 2) -
        ((1 - u) * Real.arccos (-y₀₁ / 2) + u * Real.arccos (-y₁₁ / 2))| ≤ c1 := by
      refine le_trans (arccos_linearize_bound (lt_of_lt_of_le hy₀₀_gt hy₀_le) hy₀₁_lt
        (lt_of_lt_of_le hy₁₀_gt hy₁_le) hy₁₁_lt ?_ (by positivity) ?_ hu_mem) hc1_bound
      · dsimp [y₀₁, y₁₁, Y1max]; push_cast
        rw [abs_div, abs_div, abs_of_pos hS, max_div_div_right hS.le]
      · intro y hy
        refine le_trans hsYHi_le (Real.sqrt_le_sqrt ?_)
        have hy_abs : |y| ≤ ((Y1max : ℤ) : ℝ) / S := by
          have hya_lo : -max |y₀₁| |y₁₁| ≤ y₀₁ := by
            linarith [neg_abs_le y₀₁, le_max_left |y₀₁| |y₁₁|]
          have hyb_lo : -max |y₀₁| |y₁₁| ≤ y₁₁ := by
            linarith [neg_abs_le y₁₁, le_max_right |y₀₁| |y₁₁|]
          have h1 : |y| ≤ max |y₀₁| |y₁₁| := by
            rw [abs_le]
            exact ⟨le_trans (le_min hya_lo hyb_lo) hy.1,
              le_trans hy.2 (max_le (le_trans (le_abs_self _) (le_max_left _ _))
                (le_trans (le_abs_self _) (le_max_right _ _)))⟩
          refine le_trans h1 ?_
          dsimp [y₀₁, y₁₁, Y1max]; push_cast
          rw [abs_div, abs_div, abs_of_pos hS, max_div_div_right hS.le]
        have hsq : y ^ 2 ≤ (((Y1max : ℤ) : ℝ) / S) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hy_abs 2
        rw [div_pow] at hsq; linarith
    have hdiff_ge : L x ≤ Real.arccos (-yhi / 2) - Real.arccos (-ylo / 2) := by
      have hb0 := (abs_le.mp hlin0).2
      have hb1 := (abs_le.mp hlin1).1
      have hlo_comb : (1 - u) * Real.arccos (-y₀₀ / 2) + u * Real.arccos (-y₁₀ / 2) ≤
          (1 - u) * ((t.py00Hi : ℝ) / Q) + u * ((t.py10Hi : ℝ) / Q) :=
        convex_comb_le hu_mem.1 hu_mem.2 hpy00_hi hpy10_hi
      have hhi_comb : (1 - u) * ((t.py01Lo : ℝ) / Q) + u * ((t.py11Lo : ℝ) / Q) ≤
          (1 - u) * Real.arccos (-y₀₁ / 2) + u * Real.arccos (-y₁₁ / 2) :=
        convex_comb_le hu_mem.1 hu_mem.2 hpy01_lo hpy11_lo
      have hcomb : L x =
          (1 - u) * ((t.py01Lo : ℝ) / Q - (t.py00Hi : ℝ) / Q) +
            u * ((t.py11Lo : ℝ) / Q - (t.py10Hi : ℝ) / Q) - (c0 + c1) := by
        dsimp [L, C0, C1, A, B, H0, H1, u, x₀, x₁, S, Q]
        have hdx_pos : (0 : ℝ) < (t.dx : ℝ) := by exact_mod_cast hdx
        push_cast; field_simp [hS.ne', hQ.ne', hdx_pos.ne']; ring
      rw [hcomb]
      linarith [hb0, hb1, hlo_comb, hhi_comb]
    calc L x / Real.sqrt (4 - x ^ 2)
        = (1 / Real.sqrt (4 - x ^ 2)) * L x := by ring
      _ ≤ (1 / Real.sqrt (4 - x ^ 2)) * (Real.arccos (-yhi / 2) - Real.arccos (-ylo / 2)) :=
          mul_le_mul_of_nonneg_left hdiff_ge (by positivity)
  -- Step 3: Integrate L(x) / sqrt(4 - x^2) over x ∈ [x₀, x₁]
  have hL_cont : ContinuousOn (fun x ↦ L x / Real.sqrt (4 - x ^ 2)) (Set.uIcc x₀ x₁) := by
    rw [Set.uIcc_of_le hx_lt.le]
    refine ContinuousOn.div (Continuous.continuousOn (by dsimp [L]; fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun x hx ↦
        (Real.sqrt_pos.mpr (four_sub_sq_pos (lt_of_lt_of_le hx₀_gt hx.1)
          (lt_of_le_of_lt hx.2 hx₁_lt))).ne'
  have hL_int : IntervalIntegrable (fun x ↦ L x / Real.sqrt (4 - x ^ 2)) volume x₀ x₁ :=
    hL_cont.intervalIntegrable
  have hLmax_int : IntervalIntegrable (fun x ↦ max (L x / Real.sqrt (4 - x ^ 2)) 0) volume x₀ x₁ :=
    (hL_cont.sup continuousOn_const).intervalIntegrable
  have h1D_ge : ENNReal.ofReal (∫ x in x₀..x₁, L x / Real.sqrt (4 - x ^ 2)) ≤
      ∫⁻ α in trapSet t, ENNReal.ofReal (1 / Real.sqrt ((4 - α.1 ^ 2) * (4 - α.2 ^ 2))) := by
    rw [hprod]
    refine le_trans ?_ (le_trans (setLIntegral_mono' measurableSet_Ioc hslice)
      (setLIntegral_le_lintegral (Set.Ioc x₀ x₁) _))
    have hmax_le : ∫ x in x₀..x₁, L x / Real.sqrt (4 - x ^ 2) ≤
        ∫ x in x₀..x₁, max (L x / Real.sqrt (4 - x ^ 2)) 0 := by
      refine intervalIntegral.integral_mono_on hx_lt.le hL_int hLmax_int
        fun x _ ↦ le_max_left _ _
    refine le_trans (ENNReal.ofReal_le_ofReal hmax_le) ?_
    rw [intervalIntegral.integral_of_le hx_lt.le,
      ofReal_integral_eq_lintegral_ofReal hLmax_int.1
        (ae_of_all _ fun _ ↦ le_max_right _ _)]
    refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun x _ ↦ ?_)
    simp [ENNReal.ofReal_max]
  -- Step 4: Evaluate exact 1D antiderivatives and compare with integer weight bound
  have h1D_eval : ∫ x in x₀..x₁, L x / Real.sqrt (4 - x ^ 2) =
      C0 * (Real.arccos (-x₁ / 2) - Real.arccos (-x₀ / 2)) +
        C1 * (Real.sqrt (4 - x₀ ^ 2) - Real.sqrt (4 - x₁ ^ 2)) := by
    have hsplit : (fun x : ℝ ↦ L x / Real.sqrt (4 - x ^ 2)) =
        (fun x : ℝ ↦ C0 * (1 / Real.sqrt (4 - x ^ 2)) +
          C1 * (x / Real.sqrt (4 - x ^ 2))) := by
      ext x; dsimp [L]; ring
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ 1 / Real.sqrt (4 - x ^ 2)) volume x₀ x₁ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hx_lt.le]
      refine ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop))
        fun x hx ↦ (Real.sqrt_pos.mpr (four_sub_sq_pos (lt_of_lt_of_le hx₀_gt hx.1)
          (lt_of_le_of_lt hx.2 hx₁_lt))).ne'
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ x / Real.sqrt (4 - x ^ 2)) volume x₀ x₁ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hx_lt.le]
      refine ContinuousOn.div continuousOn_id (Continuous.continuousOn (by fun_prop))
        fun x hx ↦ (Real.sqrt_pos.mpr (four_sub_sq_pos (lt_of_lt_of_le hx₀_gt hx.1)
          (lt_of_le_of_lt hx.2 hx₁_lt))).ne'
    rw [hsplit, intervalIntegral.integral_add (hi1.const_mul C0) (hi2.const_mul C1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_inv_sqrt_four_sub_sq hx₀_gt hx₁_lt hx_lt.le,
      integral_id_div_sqrt_four_sub_sq hx₀_gt hx₁_lt hx_lt.le]
  let dpxLo : ℤ := t.px1Lo - t.px0Hi
  let dpxHi : ℤ := t.px1Hi - t.px0Lo
  let dsxLo : ℤ := t.sx0Lo - t.sx1Hi
  let dsxHi : ℤ := t.sx0Hi - t.sx1Lo
  let N_const : ℤ := if 0 ≤ A then A * dpxLo else A * dpxHi
  let N_slope : ℤ := if 0 ≤ B then B * dsxLo else B * dsxHi
  let curvN : ℤ := divCeil ((c0Q2 + c1Q2) * dpxHi * t.dx) angleScale
  have hdpx_bnds : (dpxLo : ℝ) / Q ≤ Real.arccos (-x₁ / 2) - Real.arccos (-x₀ / 2) ∧
      Real.arccos (-x₁ / 2) - Real.arccos (-x₀ / 2) ≤ (dpxHi : ℝ) / Q := by
    dsimp [dpxLo, dpxHi]; push_cast; rw [sub_div, sub_div]
    constructor <;> linarith [hpx0_lo, hpx0_hi, hpx1_lo, hpx1_hi]
  have hdsx_bnds : (dsxLo : ℝ) / Q ≤ Real.sqrt (4 - x₀ ^ 2) - Real.sqrt (4 - x₁ ^ 2) ∧
      Real.sqrt (4 - x₀ ^ 2) - Real.sqrt (4 - x₁ ^ 2) ≤ (dsxHi : ℝ) / Q := by
    dsimp [dsxLo, dsxHi]; push_cast; rw [sub_div, sub_div]
    constructor <;> linarith [hsx0_lo, hsx0_hi, hsx1_lo, hsx1_hi]
  have hdx_pos : (0 : ℝ) < (t.dx : ℝ) := by exact_mod_cast hdx
  have hA_term : (N_const : ℝ) / (Q ^ 2 * (t.dx : ℝ)) ≤
      ((A : ℝ) / (Q * (t.dx : ℝ))) * (Real.arccos (-x₁ / 2) - Real.arccos (-x₀ / 2)) := by
    dsimp [N_const]
    split_ifs with hA
    · have hA_r : (0 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      have heq : ((A * dpxLo : ℤ) : ℝ) / (Q ^ 2 * (t.dx : ℝ)) =
          ((A : ℝ) / (Q * (t.dx : ℝ))) * ((dpxLo : ℝ) / Q) := by
        push_cast; field_simp [hQ.ne', hdx_pos.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_left hdpx_bnds.1 (by positivity)
    · have hA_r : (A : ℝ) ≤ 0 := by exact_mod_cast (by omega : A ≤ 0)
      have heq : ((A * dpxHi : ℤ) : ℝ) / (Q ^ 2 * (t.dx : ℝ)) =
          ((A : ℝ) / (Q * (t.dx : ℝ))) * ((dpxHi : ℝ) / Q) := by
        push_cast; field_simp [hQ.ne', hdx_pos.ne']
      rw [heq]
      exact mul_le_mul_of_nonpos_left hdpx_bnds.2
        (div_nonpos_of_nonpos_of_nonneg hA_r (by positivity))
  have hB_term : (N_slope : ℝ) / (Q ^ 2 * (t.dx : ℝ)) ≤
      C1 * (Real.sqrt (4 - x₀ ^ 2) - Real.sqrt (4 - x₁ ^ 2)) := by
    dsimp [N_slope, C1]
    split_ifs with hB
    · have hB_r : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      have heq : ((B * dsxLo : ℤ) : ℝ) / (Q ^ 2 * (t.dx : ℝ)) =
          ((B : ℝ) / (Q * (t.dx : ℝ))) * ((dsxLo : ℝ) / Q) := by
        push_cast; field_simp [hQ.ne', hdx_pos.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_left hdsx_bnds.1 (by positivity)
    · have hB_r : (B : ℝ) ≤ 0 := by exact_mod_cast (by omega : B ≤ 0)
      have heq : ((B * dsxHi : ℤ) : ℝ) / (Q ^ 2 * (t.dx : ℝ)) =
          ((B : ℝ) / (Q * (t.dx : ℝ))) * ((dsxHi : ℝ) / Q) := by
        push_cast; field_simp [hQ.ne', hdx_pos.ne']
      rw [heq]
      exact mul_le_mul_of_nonpos_left hdsx_bnds.2
        (div_nonpos_of_nonpos_of_nonneg hB_r (by positivity))
  have hcurv_term : -((curvN : ℝ) / (Q ^ 2 * (t.dx : ℝ))) ≤
      -(c0 + c1) * (Real.arccos (-x₁ / 2) - Real.arccos (-x₀ / 2)) := by
    have hdpx_nn : 0 ≤ Real.arccos (-x₁ / 2) - Real.arccos (-x₀ / 2) := by
      have : (0 : ℝ) ≤ (dpxLo : ℝ) / Q :=
        div_nonneg (by exact_mod_cast (by omega : 0 ≤ dpxLo)) hQ.le
      linarith [hdpx_bnds.1]
    have h1 : (c0 + c1) * (Real.arccos (-x₁ / 2) - Real.arccos (-x₀ / 2)) ≤
        (c0 + c1) * ((dpxHi : ℝ) / Q) :=
      mul_le_mul_of_nonneg_left hdpx_bnds.2 (add_nonneg hc0_nn hc1_nn)
    have h2 : (c0 + c1) * ((dpxHi : ℝ) / Q) ≤ (curvN : ℝ) / (Q ^ 2 * (t.dx : ℝ)) := by
      have hceil := le_divCeil (a := (c0Q2 + c1Q2) * dpxHi * t.dx) hQint
      have heq : (c0 + c1) * ((dpxHi : ℝ) / Q) =
          ((((c0Q2 + c1Q2) * dpxHi * t.dx : ℤ) : ℝ) / Q) / (Q ^ 2 * (t.dx : ℝ)) := by
        dsimp [c0, c1, Q]; push_cast; field_simp [hQ.ne', hdx_pos.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right hceil (by positivity)
    linarith
  have hwt_real : (t.wt : ℝ) / (weightScale : ℝ) ≤
      ((N_const + N_slope - curvN : ℤ) : ℝ) / (Q ^ 2 * (t.dx : ℝ)) := by
    rw [div_le_div_iff₀ hW (by positivity)]
    have h' : ((t.wt : ℤ) * (angleScale ^ 2 * t.dx) : ℤ) ≤
        weightScale * (N_const + N_slope - curvN) := hwt
    have h'' : (((t.wt : ℤ) * (angleScale ^ 2 * t.dx) : ℤ) : ℝ) ≤
        ((weightScale * (N_const + N_slope - curvN) : ℤ) : ℝ) := by exact_mod_cast h'
    dsimp [Q]; push_cast at h'' ⊢; linarith
  have htot : (t.wt : ℝ) / (weightScale : ℝ) ≤
      ∫ x in x₀..x₁, L x / Real.sqrt (4 - x ^ 2) := by
    rw [h1D_eval]
    have hC0_split : C0 * (Real.arccos (-x₁ / 2) - Real.arccos (-x₀ / 2)) =
        ((A : ℝ) / (Q * (t.dx : ℝ))) * (Real.arccos (-x₁ / 2) - Real.arccos (-x₀ / 2)) +
          -(c0 + c1) * (Real.arccos (-x₁ / 2) - Real.arccos (-x₀ / 2)) := by
      dsimp [C0]; ring
    have hnum_split : ((N_const + N_slope - curvN : ℤ) : ℝ) / (Q ^ 2 * (t.dx : ℝ)) =
        (N_const : ℝ) / (Q ^ 2 * (t.dx : ℝ)) + (N_slope : ℝ) / (Q ^ 2 * (t.dx : ℝ)) +
          -((curvN : ℝ) / (Q ^ 2 * (t.dx : ℝ))) := by
      push_cast; ring
    linarith [hwt_real, hnum_split, hC0_split, hA_term, hB_term, hcurv_term]
  exact le_trans (ENNReal.ofReal_le_ofReal htot) h1D_ge

end CalculusAndQuadrature

end Papers.arxiv_2206_06675
