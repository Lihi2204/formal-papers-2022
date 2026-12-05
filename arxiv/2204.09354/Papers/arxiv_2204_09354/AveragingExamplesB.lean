module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09354.AsymptoticSplittable
public import Papers.arxiv_2204_09354.AveragingABLV7
public import Papers.arxiv_2204_09354.ExampleC.Boundary

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Example 7: Asymptotic Splittability of the Star-Graph Walsh-Type Process

Formalizes Section 9.2, Example 7 (, `\eqref{eoas:4}`, `\eqref{eoas:3}`,
`konkusarchiv.tex`, ll. 1451–1477) of Adam Bobrowski, *Concatenation of dishonest Feller
processes, exit laws, and limit theorems on graphs*, `arXiv:2204.09354v1`, under standard Lean
axioms:

* Small-`λ` limits at `d = 0`: `tendsto_exaCF_arm_H_nhdsGT_zero` (l. 1462) and
  `tendsto_mul_exaCResolvent_origin_nhdsGT_zero` (ll. 1458–1466, `\eqref{eoas:3}`).
* Scaling limits as `ε → 0⁺`: `tendsto_exaMLam_scaling_div_eps` (l. 1469),
  `tendsto_exaCEll_scaling` (l. 1470), `tendsto_exaCF_arm_H_scaling` (l. 1473), and
  `tendsto_exaCResolvent_scaling` (l. 1475, with repaired `γ = (1 - β) * d / (2 * M)`).
* Asymptotic splittability `isAsymptoticallySplittable_exaC` (ll. 1451–1477) using
  `tendsto_exaC_zero_semigroup` from `AveragingABLV7`, uniqueness and source-erratum
  refutation `exa7_gamma_erratum_ne` for the missing factor `d` in `γ` at l. 1476, and a
  concrete non-vacuity witness `exists_exa7_asymptoticallySplittable_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Semigroups
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2204_09354

/-! ### 1. Elementary hyperbolic bounds and `exaCH` / `exaCHArmDeriv` small-`λ` estimates -/

section AuxLimits

private lemma tendsto_finset_sum' {α ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} {s : Finset ι} {f : ι → α → E} {a : ι → E}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert j t hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (h j (Finset.mem_insert_self j t)).add
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma exaCUnitEll_starArm_eq {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ)
    (α : Fin κ → ℝ) (q d lam : ℝ) (j k : Fin κ) (x : Set.Icc (0 : ℝ) r) :
    exaCUnitEll κ hκ hr β α q d lam j (starArm k x) =
      (2 * Real.sinh (√(2 * lam) * (x : ℝ)) /
          (exaCoefA21 q d r lam - exaCoefA22 q d r lam)) * (if k = j then 1 else 0) +
        (2 * √(2 * lam) * (exaCoefA21 q d r lam * Real.exp (-√(2 * lam) * (x : ℝ)) -
          exaCoefA22 q d r lam * Real.exp (√(2 * lam) * (x : ℝ))) /
          (exaMLam β q d r lam * (exaCoefA21 q d r lam - exaCoefA22 q d r lam) ^ 2)) * α j :=
  exaCUnitEll_apply_starArm κ hκ hr β α q d lam j k x

private lemma exaCPhi_starArm_eq {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ)
    (α : Fin κ → ℝ) (q d : ℝ) (j k : Fin κ) (x : Set.Icc (0 : ℝ) r) :
    exaCPhi κ hκ hr β α q d j (starArm k x) =
      (d * (x : ℝ) / (r * d + 1 - q)) * (if k = j then 1 else 0) +
        ((d * (r - (x : ℝ)) + 1 - q) / (r * d + 1 - q)) * (α j / (1 - β)) :=
  exaCPhi_apply_starArm κ hκ hr β α q d j k x

private lemma exaCF_arm_H_apply_eq {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    (β q d lam : ℝ) (j : Fin κ) (g : C(StarGraph κ r, ℝ)) :
    exaCF_arm_H κ hκ hr β q d lam j g =
      q * (2 * lam * exaCHArm hr β lam g j r - 2 * g (starArm j (starIEnd hr.le))) +
        (1 - q) * exaCHArmDeriv hr β lam g j r + d * exaCHArm hr β lam g j r := rfl

private lemma cosh_le_cosh_of_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.cosh u ≤ Real.cosh v :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
    Real.differentiable_cosh.differentiableOn (fun x hx ↦ by
      rw [Real.deriv_cosh]
      exact Real.sinh_nonneg_iff.mpr (le_of_lt (by simpa [interior_Ici] using hx)))
    hu (hu.trans huv) huv

private lemma sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) : Real.sinh u ≤ u * Real.cosh u := by
  rcases hu.eq_or_lt with rfl | hpos
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hpos
      Real.continuous_sinh.continuousOn (fun x _ ↦ Real.hasDerivAt_sinh x)
    rw [Real.sinh_zero, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hslope
    nlinarith [cosh_le_cosh_of_nonneg hc.1.le hc.2.le]

private lemma tendsto_mul_const_nhdsGT_zero' {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ t * c) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    have hcont : Continuous (fun t : ℝ ↦ t * c) := by fun_prop
    simpa only [zero_mul] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ (ht : 0 < _) ↦ mul_pos ht hc⟩

private lemma tendsto_sinh_sqrt_two_mul_div_nhdsGT (c : ℝ) :
    Tendsto (fun lam : ℝ ↦ Real.sinh (√(2 * lam) * c) / √(2 * lam)) (𝓝[>] 0) (𝓝 c) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  · have hslope : Tendsto (fun u : ℝ ↦ Real.sinh u / u) (𝓝[≠] 0) (𝓝 1) := by
      simpa [slope_def_field, div_eq_inv_mul] using (Real.hasDerivAt_sinh 0).tendsto_slope_zero
    have harg : Tendsto (fun lam : ℝ ↦ √(2 * lam) * c) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have hc : Continuous (fun lam : ℝ ↦ √(2 * lam) * c) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ (hlam : 0 < _) ↦
          mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hc0⟩
    have hcomp := (hslope.comp harg).const_mul c
    rw [mul_one] at hcomp
    refine hcomp.congr' (Eventually.mono self_mem_nhdsWithin fun lam (hlam : 0 < lam) ↦ ?_)
    dsimp only [Function.comp_apply]; field_simp [hc0]

private lemma tendsto_cosh_sqrt_two_mul_nhdsGT (c : ℝ) :
    Tendsto (fun lam : ℝ ↦ Real.cosh (√(2 * lam) * c)) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (fun lam : ℝ ↦ Real.cosh (√(2 * lam) * c)) := by fun_prop
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_half_a21_sub_a22_scaling_div_sqrt (q d r : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun ε : ℝ ↦
        (exaCoefA21 q (ε * d) r (ε * lam) - exaCoefA22 q (ε * d) r (ε * lam)) /
          (2 * √(2 * (ε * lam)))) (𝓝[>] 0) (𝓝 (1 - q)) := by
  have heq : (fun ε : ℝ ↦
      (exaCoefA21 q (ε * d) r (ε * lam) - exaCoefA22 q (ε * d) r (ε * lam)) /
        (2 * √(2 * (ε * lam)))) =ᶠ[𝓝[>] 0] fun ε ↦
        ε * (2 * lam * q + d) * (Real.sinh (√(2 * (ε * lam)) * r) / √(2 * (ε * lam))) +
          (1 - q) * Real.cosh (√(2 * (ε * lam)) * r) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hs : √(2 * (ε * lam)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [show exaCoefA21 q (ε * d) r (ε * lam) - exaCoefA22 q (ε * d) r (ε * lam) =
      2 * (1 / 2 * (exaCoefA21 q (ε * d) r (ε * lam) - exaCoefA22 q (ε * d) r (ε * lam))) by ring,
      half_exaCoefA21_sub_exaCoefA22_eq]
    field_simp [hs]
  refine Tendsto.congr' heq.symm ?_
  have ht1 : Tendsto (fun ε : ℝ ↦ ε * (2 * lam * q + d)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ ε * (2 * lam * q + d)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa only [Function.comp_def, zero_mul, zero_add, mul_one] using
    (ht1.mul ((tendsto_sinh_sqrt_two_mul_div_nhdsGT r).comp
      (tendsto_mul_const_nhdsGT_zero' hlam))).add
      (tendsto_const_nhds.mul ((tendsto_cosh_sqrt_two_mul_nhdsGT r).comp
        (tendsto_mul_const_nhdsGT_zero' hlam)))

private lemma tendsto_half_a21_sub_a22_div_sqrt_zero (q r : ℝ) :
    Tendsto (fun lam : ℝ ↦ (exaCoefA21 q 0 r lam - exaCoefA22 q 0 r lam) / (2 * √(2 * lam)))
      (𝓝[>] 0) (𝓝 (1 - q)) := by
  simpa only [mul_zero, mul_one] using tendsto_half_a21_sub_a22_scaling_div_sqrt q 0 r one_pos

private lemma abs_exaCHArm_le {κ : ℕ} {r : ℝ} (hr : 0 < r) (β : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (g : C(StarGraph κ r, ℝ)) (j : Fin κ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) r) :
    |exaCHArm hr β lam g j x| ≤
      (|2 * β / (β - 1)| * r + 2 * r ^ 2) * Real.cosh (√(2 * lam) * r) * ‖g‖ := by
  set s := √(2 * lam)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hsr : √(2 / lam) = 2 / s := by
    rw [eq_div_iff hs_pos.ne', ← Real.sqrt_mul (by positivity) (2 * lam),
      show (2 / lam) * (2 * lam) = 2 ^ 2 by field_simp [hlam.ne'], Real.sqrt_sq zero_le_two]
  have hsinh_le : ∀ {u : ℝ}, 0 ≤ u → u ≤ r → Real.sinh (s * u) ≤ s * r * Real.cosh (s * r) :=
    fun {u} hu hur ↦ (sinh_le_mul_cosh (mul_nonneg hs_pos.le hu)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hur hs_pos.le)
        (cosh_le_cosh_of_nonneg (mul_nonneg hs_pos.le hu)
          (mul_le_mul_of_nonneg_left hur hs_pos.le))
        (Real.cosh_pos _).le (mul_nonneg hs_pos.le hr.le))
  have ht1 : |(2 * β * g (starArm j (starIZero hr.le)) / (s * (β - 1))) * Real.sinh (s * x)| ≤
      |2 * β / (β - 1)| * r * Real.cosh (s * r) * ‖g‖ := by
    rw [show (2 * β * g (starArm j (starIZero hr.le)) / (s * (β - 1))) * Real.sinh (s * x) =
          (2 * β / (β - 1)) * g (starArm j (starIZero hr.le)) * (Real.sinh (s * x) / s) by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring,
      abs_mul, abs_mul,
      show |Real.sinh (s * x) / s| = Real.sinh (s * x) / s by
        rw [abs_div, abs_of_pos hs_pos,
          abs_of_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hs_pos.le hx.1))]]
    have hdiv : Real.sinh (s * x) / s ≤ r * Real.cosh (s * r) :=
      (div_le_iff₀ hs_pos).mpr ((hsinh_le hx.1 hx.2).trans_eq (by ring))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (abs_nonneg _)) hdiv
      (div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hs_pos.le hx.1)) hs_pos.le)
      (by positivity)).trans_eq (by ring)
  have hint : |∫ y in (0 : ℝ)..x, Real.sinh (s * (x - y)) *
        starIExtend hr.le (starRestrict κ r j g) y| ≤ s * r ^ 2 * Real.cosh (s * r) * ‖g‖ := by
    have hM := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
      (C := s * r * Real.cosh (s * r) * ‖g‖)
      (f := fun y : ℝ ↦ Real.sinh (s * (x - y)) * starIExtend hr.le (starRestrict κ r j g) y)
      fun y hy ↦ by
        rw [Set.uIoc_of_le hx.1] at hy
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hs_pos.le (sub_nonneg.mpr hy.2)))]
        have hg1 : |starIExtend hr.le (starRestrict κ r j g) y| ≤ ‖g‖ :=
          (abs_starIExtend_le hr.le _ y).trans (by
            rw [ContinuousMap.norm_le _ (norm_nonneg g)]; intro z; exact g.norm_coe_le_norm _)
        exact mul_le_mul (hsinh_le (sub_nonneg.mpr hy.2) (by linarith [hy.1, hx.2])) hg1
          (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at hM
    exact hM.trans ((mul_le_mul_of_nonneg_left hx.2 (by positivity)).trans_eq (by ring))
  have ht2 : |√(2 / lam) * ∫ y in (0 : ℝ)..x, Real.sinh (s * (x - y)) *
        starIExtend hr.le (starRestrict κ r j g) y| ≤ 2 * r ^ 2 * Real.cosh (s * r) * ‖g‖ := by
    rw [hsr, abs_mul, abs_of_pos (div_pos two_pos hs_pos)]
    exact (mul_le_mul_of_nonneg_left hint (div_nonneg zero_le_two hs_pos.le)).trans_eq
      (by field_simp [hs_pos.ne'])
  rw [exaCHArm_def]; exact (abs_sub _ _).trans (by linarith)

private lemma tendsto_mul_exaCHArm_nhdsGT_zero {κ : ℕ} {r : ℝ} (hr : 0 < r) (β : ℝ)
    (g : C(StarGraph κ r, ℝ)) (j : Fin κ) :
    Tendsto (fun lam : ℝ ↦ lam * exaCHArm hr β lam g j r) (𝓝[>] 0) (𝓝 0) := by
  let K : ℝ := |2 * β / (β - 1)| * r + 2 * r ^ 2
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (g := fun lam : ℝ ↦ lam * (K * Real.cosh (√(2 * lam) * r) * ‖g‖))
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.mono self_mem_nhdsWithin fun lam (hlam : 0 < lam) ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hlam]
        exact mul_le_mul_of_nonneg_left
          (abs_exaCHArm_le hr β hlam g j (right_mem_Icc.mpr hr.le)) hlam.le) ?_
  have h1 : Tendsto (fun lam : ℝ ↦ lam) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa only [zero_mul] using
    h1.mul (((tendsto_cosh_sqrt_two_mul_nhdsGT r).const_mul K).mul_const ‖g‖)

private lemma tendsto_smul_exaCH_scaling {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ)
    {lam : ℝ} (hlam : 0 < lam) (g : C(StarGraph κ r, ℝ)) :
    Tendsto (fun ε : ℝ ↦ ε • exaCH κ hκ hr β (ε * lam) g) (𝓝[>] 0) (𝓝 0) := by
  let K : ℝ := |2 * β / (β - 1)| * r + 2 * r ^ 2
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (g := fun ε : ℝ ↦ ε * (K * Real.cosh (√(2 * (ε * lam)) * r) * ‖g‖))
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        refine mul_le_mul_of_nonneg_left ?_ hε.le
        rw [ContinuousMap.norm_le _ (by positivity)]
        rintro ⟨v, ⟨j, x⟩, hv⟩
        rw [show (⟨v, ⟨j, x⟩, hv⟩ : StarGraph κ r) = starArm j x from Subtype.ext hv.symm,
          exaCH_apply_starArm, Real.norm_eq_abs]
        exact abs_exaCHArm_le hr β (mul_pos hε hlam) g j x.2) ?_
  have h1 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcosh := (tendsto_cosh_sqrt_two_mul_nhdsGT r).comp (tendsto_mul_const_nhdsGT_zero' hlam)
  simpa only [Function.comp_def, zero_mul] using h1.mul ((hcosh.const_mul K).mul_const ‖g‖)

private lemma tendsto_exaCHArmDeriv_nhdsGT_zero {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    (β : ℝ) (g : C(StarGraph κ r, ℝ)) (j : Fin κ) :
    Tendsto (fun lam : ℝ ↦ exaCHArmDeriv hr β lam g j r) (𝓝[>] 0)
      (𝓝 (2 * β * g (starOrigin hκ hr.le) / (β - 1) -
        2 * ∫ y in (0 : ℝ)..r, starIExtend hr.le (starRestrict κ r j g) y)) := by
  set G := starIExtend hr.le (starRestrict κ r j g)
  have hG : Continuous G := continuous_starIExtend hr.le _
  have hint_lim : Tendsto (fun lam : ℝ ↦
      ∫ y in (0 : ℝ)..r, Real.cosh (√(2 * lam) * (r - y)) * G y) (𝓝[>] 0)
      (𝓝 (∫ y in (0 : ℝ)..r, G y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun lam : ℝ ↦ (Real.cosh (√(2 * lam) * r) - 1) * ‖g‖ * r)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.mono self_mem_nhdsWithin fun lam (_ : 0 < lam) ↦ ?_) ?_
    · have hc1 : IntervalIntegrable (fun y : ℝ ↦ Real.cosh (√(2 * lam) * (r - y)) * G y)
          volume 0 r :=
        ((Real.continuous_cosh.comp (continuous_const.mul
          (continuous_const.sub continuous_id))).mul hG).intervalIntegrable 0 r
      rw [← intervalIntegral.integral_sub hc1 (hG.intervalIntegrable 0 r)]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := r)
        (C := (Real.cosh (√(2 * lam) * r) - 1) * ‖g‖)
        (f := fun y : ℝ ↦ Real.cosh (√(2 * lam) * (r - y)) * G y - G y) fun y hy ↦ by
          rw [Set.uIoc_of_le hr.le] at hy
          rw [show Real.cosh (√(2 * lam) * (r - y)) * G y - G y =
              (Real.cosh (√(2 * lam) * (r - y)) - 1) * G y by ring,
            Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh _))]
          have hc_le : Real.cosh (√(2 * lam) * (r - y)) - 1 ≤ Real.cosh (√(2 * lam) * r) - 1 :=
            sub_le_sub_right (cosh_le_cosh_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
              (sub_nonneg.mpr hy.2))
              (mul_le_mul_of_nonneg_left (by linarith [hy.1]) (Real.sqrt_nonneg _))) 1
          have hg1 : |G y| ≤ ‖g‖ := (abs_starIExtend_le hr.le _ y).trans (by
            rw [ContinuousMap.norm_le _ (norm_nonneg g)]; intro z; exact g.norm_coe_le_norm _)
          exact mul_le_mul hc_le hg1 (abs_nonneg _) (sub_nonneg.mpr (Real.one_le_cosh _))
      simpa only [sub_zero, abs_of_pos hr] using hbd
    · simpa only [sub_self, zero_mul] using
        (((tendsto_cosh_sqrt_two_mul_nhdsGT r).sub (tendsto_const_nhds (x := (1 : ℝ)))).mul_const
          ‖g‖).mul_const r
  have h1 : Tendsto (fun lam : ℝ ↦
      (2 * β * g (starArm j (starIZero hr.le)) / (β - 1)) * Real.cosh (√(2 * lam) * r))
      (𝓝[>] 0) (𝓝 (2 * β * g (starOrigin hκ hr.le) / (β - 1))) := by
    rw [starArm_zero hκ hr.le j]
    simpa only [mul_one] using (tendsto_cosh_sqrt_two_mul_nhdsGT r).const_mul _
  simpa only [exaCHArmDeriv_def] using h1.sub (hint_lim.const_mul 2)

private lemma sum_alpha_exa7_limit {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    {β : ℝ} {α : Fin κ → ℝ} {q : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hα_sum : β + ∑ j : Fin κ, α j = 1) (hq : q ∈ Set.Ico (0 : ℝ) 1)
    (g : C(StarGraph κ r, ℝ)) :
    ∑ j : Fin κ, α j * (q * g (starArm j (starIEnd hr.le)) +
        (1 - q) * (∫ x in (0 : ℝ)..r, starIExtend hr.le (starRestrict κ r j g) x) +
        (β * (1 - q) / (1 - β)) * g (starOrigin hκ hr.le)) =
      exa7Denom r β q * exa7Functional κ hκ r hr β α q g := by
  have hM : exa7Denom r β q ≠ 0 := (exa7Denom_pos hr hβ hq).ne'
  have h1β : 1 - β ≠ 0 := (sub_pos.mpr hβ.2).ne'
  have hαs : ∑ j : Fin κ, α j = 1 - β := by linarith
  let S : ℝ := ∑ j : Fin κ, α j * (q * g (starArm j (starIEnd hr.le)) +
    (1 - q) * (∫ x in (0 : ℝ)..r, starIExtend hr.le (starRestrict κ r j g) x))
  have hlhs : ∑ j : Fin κ, α j * (q * g (starArm j (starIEnd hr.le)) +
      (1 - q) * (∫ x in (0 : ℝ)..r, starIExtend hr.le (starRestrict κ r j g) x) +
      (β * (1 - q) / (1 - β)) * g (starOrigin hκ hr.le)) =
      β * (1 - q) * g (starOrigin hκ hr.le) + S := by
    have hsplit : ∑ j : Fin κ, α j * (q * g (starArm j (starIEnd hr.le)) +
        (1 - q) * (∫ x in (0 : ℝ)..r, starIExtend hr.le (starRestrict κ r j g) x) +
        (β * (1 - q) / (1 - β)) * g (starOrigin hκ hr.le)) =
        (∑ j : Fin κ, α j) * ((β * (1 - q) / (1 - β)) * g (starOrigin hκ hr.le)) + S := by
      dsimp only [S]; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hαs]; field_simp [h1β]
  rw [hlhs, exa7Functional_apply,
    show (∑ j : Fin κ, (α j / exa7Denom r β q) * (q * g (starArm j (starIEnd hr.le)) +
        (1 - q) * (∫ x in (0 : ℝ)..r, starIExtend hr.le (starRestrict κ r j g) x))) =
        S / exa7Denom r β q by
      dsimp only [S]; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  field_simp [hM]

end AuxLimits

/-! ### 2. Small-`λ` limits of `F_j h_λ` and `λ f(0) → F_P g` (`\eqref{eoas:3}`, ll. 1458–1466) -/

section SmallLambdaLimits

/-- Small-`λ` limit of `F_j h_λ` at `d = 0` (`konkusarchiv.tex`, l. 1462). -/
theorem tendsto_exaCF_arm_H_nhdsGT_zero {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (q : ℝ) (j : Fin κ) (g : C(StarGraph κ r, ℝ)) :
    Tendsto (fun lam : ℝ ↦ exaCF_arm_H κ hκ hr β q 0 lam j g) (𝓝[>] 0)
      (𝓝 (-2 * (q * g (starArm j (starIEnd hr.le)) +
        (1 - q) * (∫ x in (0 : ℝ)..r, starIExtend hr.le (starRestrict κ r j g) x) +
        (β * (1 - q) / (1 - β)) * g (starOrigin hκ hr.le)))) := by
  have h1β : 1 - β ≠ 0 := (sub_pos.mpr hβ.2).ne'
  have hβ1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ.2.ne
  have heval : ∀ lam : ℝ, exaCF_arm_H κ hκ hr β q 0 lam j g =
      q * (2 * (lam * exaCHArm hr β lam g j r) - 2 * g (starArm j (starIEnd hr.le))) +
        (1 - q) * exaCHArmDeriv hr β lam g j r := fun lam ↦ by
    rw [exaCF_arm_H_apply_eq]; ring
  simp_rw [heval]
  have ht1 := (((tendsto_mul_exaCHArm_nhdsGT_zero hr β g j).const_mul 2).sub
    (tendsto_const_nhds (x := 2 * g (starArm j (starIEnd hr.le))))).const_mul q
  have ht2 := (tendsto_exaCHArmDeriv_nhdsGT_zero hκ hr β g j).const_mul (1 - q)
  convert ht1.add ht2 using 2
  field_simp [h1β, hβ1]; ring

/-- Small-`λ` limit `λ R_λ^0 g (0) → F_P g` at `d = 0` (`\eqref{eoas:3}`,
`konkusarchiv.tex`, ll. 1458–1466). -/
theorem tendsto_mul_exaCResolvent_origin_nhdsGT_zero {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    {β : ℝ} {α : Fin κ → ℝ} {q : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hα_sum : β + ∑ j : Fin κ, α j = 1) (hq : q ∈ Set.Ico (0 : ℝ) 1)
    (g : C(StarGraph κ r, ℝ)) :
    Tendsto (fun lam : ℝ ↦ lam * exaCResolvent κ hκ hr β α q 0 lam g (starOrigin hκ hr.le))
      (𝓝[>] 0) (𝓝 (exa7Functional κ hκ r hr β α q g)) := by
  have hM_pos : 0 < exa7Denom r β q := exa7Denom_pos hr hβ hq
  have heq : (fun lam : ℝ ↦ lam * exaCResolvent κ hκ hr β α q 0 lam g (starOrigin hκ hr.le))
      =ᶠ[𝓝[>] 0] fun lam ↦
        (-(∑ j : Fin κ, α j * exaCF_arm_H κ hκ hr β q 0 lam j g)) /
          (2 * β * ((exaCoefA21 q 0 r lam - exaCoefA22 q 0 r lam) / (2 * √(2 * lam))) +
            2 * (1 - β) * ((exaCoefA21 q 0 r lam + exaCoefA22 q 0 r lam) / (4 * lam))) := by
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    have hs : √(2 * lam) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hq_cc : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq.1, hq.2.le⟩
    have hdiff : exaCoefA21 q 0 r lam - exaCoefA22 q 0 r lam ≠ 0 :=
      (exaCoefA21_sub_exaCoefA22_pos hq_cc le_rfl hr hlam).ne'
    have hm : exaMLam β q 0 r lam ≠ 0 := (exaMLam_pos hβ hq_cc le_rfl hr hlam).ne'
    have hden : 2 * β * ((exaCoefA21 q 0 r lam - exaCoefA22 q 0 r lam) / (2 * √(2 * lam))) +
        2 * (1 - β) * ((exaCoefA21 q 0 r lam + exaCoefA22 q 0 r lam) / (4 * lam)) =
        (exaMLam β q 0 r lam / lam) *
          ((exaCoefA21 q 0 r lam - exaCoefA22 q 0 r lam) / (2 * √(2 * lam))) := by
      rw [exaMLam_def]; field_simp [hlam.ne', hs, hdiff]; ring
    rw [hden, exaCResolvent_of_pos κ hκ hr β α q 0 hlam, exaCResolventOp_apply,
      ← starArm_zero hκ hr.le ⟨0, hκ⟩, exaCH_apply_starArm, starIZero_coe, exaCHArm_zero, zero_sub]
    simp_rw [exaCUnitEll_starArm_eq, starIZero_coe, mul_zero, Real.sinh_zero, mul_zero, zero_div,
      zero_mul, Real.exp_zero, mul_one, zero_add]
    have hsum_fac :
        ∑ j : Fin κ, exaCF_arm_H κ hκ hr β q 0 lam j g *
            (2 * √(2 * lam) * (exaCoefA21 q 0 r lam - exaCoefA22 q 0 r lam) /
              (exaMLam β q 0 r lam * (exaCoefA21 q 0 r lam - exaCoefA22 q 0 r lam) ^ 2) * α j) =
          (2 * √(2 * lam) / (exaMLam β q 0 r lam * (exaCoefA21 q 0 r lam - exaCoefA22 q 0 r lam))) *
            ∑ j : Fin κ, α j * exaCF_arm_H κ hκ hr β q 0 lam j g := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hm, hdiff]
    rw [hsum_fac]; field_simp [hlam.ne', hs, hm, hdiff]
  refine Tendsto.congr' heq.symm ?_
  have hnum := (tendsto_finset_sum' (s := Finset.univ) fun j _ ↦
    (tendsto_exaCF_arm_H_nhdsGT_zero hκ hr hβ q j g).const_mul (α j)).neg
  have hden : Tendsto (fun lam : ℝ ↦
      2 * β * ((exaCoefA21 q 0 r lam - exaCoefA22 q 0 r lam) / (2 * √(2 * lam))) +
        2 * (1 - β) * ((exaCoefA21 q 0 r lam + exaCoefA22 q 0 r lam) / (4 * lam)))
      (𝓝[>] 0) (𝓝 (2 * exa7Denom r β q)) := by
    convert ((tendsto_half_a21_sub_a22_div_sqrt_zero q r).const_mul (2 * β)).add
      ((tendsto_exaCoefA21_add_exaCoefA22_div_four_mul q r).const_mul (2 * (1 - β))) using 2
    rw [exa7Denom_def]; ring
  convert hnum.div hden (mul_pos two_pos hM_pos).ne' using 2
  have hneg : -(∑ j : Fin κ, α j * (-2 * (q * g (starArm j (starIEnd hr.le)) +
      (1 - q) * (∫ x in (0 : ℝ)..r, starIExtend hr.le (starRestrict κ r j g) x) +
      (β * (1 - q) / (1 - β)) * g (starOrigin hκ hr.le)))) =
      2 * ∑ j : Fin κ, α j * (q * g (starArm j (starIEnd hr.le)) +
        (1 - q) * (∫ x in (0 : ℝ)..r, starIExtend hr.le (starRestrict κ r j g) x) +
        (β * (1 - q) / (1 - β)) * g (starOrigin hκ hr.le)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hneg, sum_alpha_exa7_limit hκ hr hβ hα_sum hq g]; field_simp [hM_pos.ne']

end SmallLambdaLimits

/-! ### 3. Scaling limits of `m_λ / ε`, `ℓ_{λ, ε}^j`, `F_j h_λ`, and `ε R_{ε λ}^{ε d}` -/

section ScalingLimits

/-- Rescaled characteristic multiplier limit (`konkusarchiv.tex`, l. 1469):
`(exaMLam β q (ε * d) r (ε * lam) / ε) * (1 - q) → 2 * lam * M + (1 - β) * d` as `ε → 0⁺`. -/
theorem tendsto_exaMLam_scaling_div_eps {r : ℝ} {β q d lam : ℝ}
    (hq : q ∈ Set.Ico (0 : ℝ) 1) (hlam : 0 < lam) :
    Tendsto (fun ε : ℝ ↦ (exaMLam β q (ε * d) r (ε * lam) / ε) * (1 - q)) (𝓝[>] 0)
      (𝓝 (2 * lam * exa7Denom r β q + (1 - β) * d)) := by
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq.2).ne'
  have heq : (fun ε : ℝ ↦ (exaMLam β q (ε * d) r (ε * lam) / ε) * (1 - q)) =ᶠ[𝓝[>] 0] fun ε ↦
      (2 * β * lam + (1 - β) *
        (((exaCoefA21 q (ε * d) r (ε * lam) + exaCoefA22 q (ε * d) r (ε * lam)) / (2 * ε)) /
          ((exaCoefA21 q (ε * d) r (ε * lam) - exaCoefA22 q (ε * d) r (ε * lam)) /
            (2 * √(2 * (ε * lam)))))) * (1 - q) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hs : √(2 * (ε * lam)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [exaMLam_def]; field_simp [hε.ne', hs]
  refine Tendsto.congr' heq.symm ?_
  have hdiv := (tendsto_exaCoefA21_add_exaCoefA22_scaling_div_two_mul q d r hlam.le).div
    (tendsto_half_a21_sub_a22_scaling_div_sqrt q d r hlam) h1q
  convert ((tendsto_const_nhds.add (hdiv.const_mul (1 - β))).mul tendsto_const_nhds) using 2
  rw [exa7Denom_def]; field_simp [h1q]; ring

/-- Uniform scaling limit of the exit laws (`konkusarchiv.tex`, l. 1470):
`exaCEll ... (ε * d) (ε * lam) j → (d * α j / (2 * lam * M + (1 - β) * d)) • 1` in
`C(StarGraph κ r, ℝ)` as `ε → 0⁺`. -/
theorem tendsto_exaCEll_scaling {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    {β : ℝ} {α : Fin κ → ℝ} {q d lam : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hq : q ∈ Set.Ico (0 : ℝ) 1) (hd : 0 ≤ d) (hlam : 0 < lam) (j : Fin κ) :
    Tendsto (fun ε : ℝ ↦ exaCEll κ hκ hr β α q (ε * d) (ε * lam) j) (𝓝[>] 0)
      (𝓝 ((d * α j / (2 * lam * exa7Denom r β q + (1 - β) * d)) •
        (1 : C(StarGraph κ r, ℝ)))) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hD_pos : 0 < 2 * lam * exa7Denom r β q + (1 - β) * d := by
    nlinarith [exa7Denom_pos hr hβ hq, mul_nonneg (sub_nonneg.mpr hβ.2.le) hd]
  set L : ℝ := d * α j / (2 * lam * exa7Denom r β q + (1 - β) * d)
  let s : ℝ → ℝ := fun ε ↦ √(2 * (ε * lam))
  let a₂₁ : ℝ → ℝ := fun ε ↦ exaCoefA21 q (ε * d) r (ε * lam)
  let a₂₂ : ℝ → ℝ := fun ε ↦ exaCoefA22 q (ε * d) r (ε * lam)
  let m : ℝ → ℝ := fun ε ↦ exaMLam β q (ε * d) r (ε * lam)
  let B₁ : ℝ → ℝ := fun ε ↦ 2 * (ε * d) * Real.sinh (s ε * r) / (a₂₁ ε - a₂₂ ε)
  let C : ℝ → ℝ := fun ε ↦ 2 * (ε * d) * s ε * α j / (m ε * (a₂₁ ε - a₂₂ ε))
  let B₂ : ℝ → ℝ := fun ε ↦
    |C ε| * (a₂₁ ε / (a₂₁ ε - a₂₂ ε)) * (Real.exp (s ε * r) - Real.exp (-s ε * r))
  have hA_lim : Tendsto (fun ε ↦ (a₂₁ ε - a₂₂ ε) / (2 * s ε)) (𝓝[>] 0) (𝓝 (1 - q)) :=
    tendsto_half_a21_sub_a22_scaling_div_sqrt q d r hlam
  have hB₁_lim : Tendsto B₁ (𝓝[>] 0) (𝓝 0) := by
    have heq : B₁ =ᶠ[𝓝[>] 0] fun ε ↦
        ε * d * (Real.sinh (√(2 * (ε * lam)) * r) / √(2 * (ε * lam))) /
          ((a₂₁ ε - a₂₂ ε) / (2 * s ε)) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hs : s ε ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      dsimp only [B₁, s] at hs ⊢; field_simp [hs]
    refine Tendsto.congr' heq.symm ?_
    have hεd : Tendsto (fun ε : ℝ ↦ ε * d) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ ↦ ε * d) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hsh := (tendsto_sinh_sqrt_two_mul_div_nhdsGT r).comp (tendsto_mul_const_nhdsGT_zero' hlam)
    convert (hεd.mul hsh).div hA_lim h1q.ne' using 1
    · ext ε; rfl
    · simp
  have hC_lim : Tendsto C (𝓝[>] 0) (𝓝 L) := by
    have heq : C =ᶠ[𝓝[>] 0] fun ε ↦
        (d * α j) / (((m ε / ε) * (1 - q)) * (((a₂₁ ε - a₂₂ ε) / (2 * s ε)) / (1 - q))) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hs : s ε ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      dsimp only [C]; field_simp [hε.ne', hs, h1q.ne']
    refine Tendsto.congr' heq.symm ?_
    have hden_lim : Tendsto (fun ε ↦ ((m ε / ε) * (1 - q)) *
        (((a₂₁ ε - a₂₂ ε) / (2 * s ε)) / (1 - q)))
        (𝓝[>] 0) (𝓝 (2 * lam * exa7Denom r β q + (1 - β) * d)) := by
      simpa only [div_self h1q.ne', mul_one] using
        (tendsto_exaMLam_scaling_div_eps (r := r) (β := β) (d := d) hq hlam).mul
          (hA_lim.div_const (1 - q))
    exact tendsto_const_nhds.div hden_lim hD_pos.ne'
  have ha₂₁_ratio : Tendsto (fun ε ↦ a₂₁ ε / (a₂₁ ε - a₂₂ ε)) (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
    have heq : (fun ε ↦ a₂₁ ε / (a₂₁ ε - a₂₂ ε)) =ᶠ[𝓝[>] 0] fun ε ↦
        (1 / 2 : ℝ) * (1 + ((a₂₁ ε + a₂₂ ε) / (2 * ε)) * (√ε / √(2 * lam)) /
          ((a₂₁ ε - a₂₂ ε) / (2 * s ε))) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hdiff : a₂₁ ε - a₂₂ ε ≠ 0 :=
        (exaCoefA21_sub_exaCoefA22_pos ⟨hq.1, hq.2.le⟩ (mul_nonneg hε.le hd) hr
          (mul_pos hε hlam)).ne'
      have hsq : s ε = √ε * √(2 * lam) := by
        dsimp only [s]; rw [show 2 * (ε * lam) = ε * (2 * lam) by ring, Real.sqrt_mul hε.le]
      rw [hsq]
      field_simp [hε.ne', hdiff, (Real.sqrt_pos.mpr (by positivity : 0 < 2 * lam)).ne']
      rw [Real.sq_sqrt hε.le]; ring
    refine Tendsto.congr' heq.symm ?_
    have hsr : Tendsto (fun ε : ℝ ↦ √ε / √(2 * lam)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ ↦ √ε / √(2 * lam)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hq_lim := ((tendsto_exaCoefA21_add_exaCoefA22_scaling_div_two_mul q d r hlam.le).mul
      hsr).div hA_lim h1q.ne'
    convert ((tendsto_const_nhds (x := (1 : ℝ))).add hq_lim).const_mul (1 / 2 : ℝ) using 2
    simp
  have hexp_diff : Tendsto (fun ε ↦ Real.exp (s ε * r) - Real.exp (-s ε * r)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ Real.exp (√(2 * (ε * lam)) * r) -
        Real.exp (-√(2 * (ε * lam)) * r)) := by fun_prop
    simpa [s] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hB₂_lim : Tendsto B₂ (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (hC_lim.abs.mul ha₂₁_ratio).mul hexp_diff
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun ε ↦ B₁ ε + |C ε - L| + B₂ ε)
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_) ?_
  · have hεd : 0 ≤ ε * d := mul_nonneg hε.le hd
    have hεl : 0 < ε * lam := mul_pos hε hlam
    have hq_cc : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq.1, hq.2.le⟩
    have hs_pos : 0 < s ε := Real.sqrt_pos.mpr (by positivity)
    have hdiff_pos : 0 < a₂₁ ε - a₂₂ ε := exaCoefA21_sub_exaCoefA22_pos hq_cc hεd hr hεl
    have ha₂₁_pos : 0 < a₂₁ ε := exaCoefA21_pos hq_cc hεd hεl
    have ha₂₂_le : |a₂₂ ε| ≤ a₂₁ ε := (abs_exaCoefA22_lt_exaCoefA21 hq_cc hεd hr hεl).le
    have hB₁_nn : 0 ≤ B₁ ε := div_nonneg (mul_nonneg (mul_nonneg zero_le_two hεd)
      (Real.sinh_nonneg_iff.mpr (mul_nonneg hs_pos.le hr.le))) hdiff_pos.le
    have hB₂_nn : 0 ≤ B₂ ε := mul_nonneg (mul_nonneg (abs_nonneg _)
      (div_nonneg ha₂₁_pos.le hdiff_pos.le))
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [mul_pos hs_pos hr])))
    rw [ContinuousMap.norm_le _ (by linarith [abs_nonneg (C ε - L)])]
    rintro ⟨v, ⟨k, x⟩, hv⟩
    rw [show (⟨v, ⟨k, x⟩, hv⟩ : StarGraph κ r) = starArm k x from Subtype.ext hv.symm,
      ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul,
      mul_one, exaCEll_apply_starArm, Real.norm_eq_abs]
    have hterm1 : |(2 * (ε * d) * Real.sinh (s ε * (x : ℝ)) / (a₂₁ ε - a₂₂ ε)) *
        (if k = j then 1 else 0)| ≤ B₁ ε := by
      have hsh_nn : 0 ≤ Real.sinh (s ε * (x : ℝ)) :=
        Real.sinh_nonneg_iff.mpr (mul_nonneg hs_pos.le x.2.1)
      have hite : |(if k = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      have hq_nn : 0 ≤ 2 * (ε * d) * Real.sinh (s ε * (x : ℝ)) / (a₂₁ ε - a₂₂ ε) :=
        div_nonneg (mul_nonneg (mul_nonneg zero_le_two hεd) hsh_nn) hdiff_pos.le
      rw [abs_mul, abs_of_nonneg hq_nn]
      exact (mul_le_of_le_one_right hq_nn hite).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left x.2.2 hs_pos.le))
          (mul_nonneg zero_le_two hεd)) hdiff_pos.le)
    have hsplit2 : (2 * (ε * d) * s ε * (a₂₁ ε * Real.exp (-s ε * (x : ℝ)) -
          a₂₂ ε * Real.exp (s ε * (x : ℝ))) / (m ε * (a₂₁ ε - a₂₂ ε) ^ 2)) * α j - L =
        (C ε - L) + C ε * ((a₂₁ ε * (Real.exp (-s ε * (x : ℝ)) - 1) -
          a₂₂ ε * (Real.exp (s ε * (x : ℝ)) - 1)) / (a₂₁ ε - a₂₂ ε)) := by
      dsimp only [C]; field_simp [hdiff_pos.ne']; ring
    have hrem : |C ε * ((a₂₁ ε * (Real.exp (-s ε * (x : ℝ)) - 1) -
        a₂₂ ε * (Real.exp (s ε * (x : ℝ)) - 1)) / (a₂₁ ε - a₂₂ ε))| ≤ B₂ ε := by
      rw [abs_mul, show |(a₂₁ ε * (Real.exp (-s ε * (x : ℝ)) - 1) -
            a₂₂ ε * (Real.exp (s ε * (x : ℝ)) - 1)) / (a₂₁ ε - a₂₂ ε)| =
          |a₂₁ ε * (Real.exp (-s ε * (x : ℝ)) - 1) -
            a₂₂ ε * (Real.exp (s ε * (x : ℝ)) - 1)| / (a₂₁ ε - a₂₂ ε) by
        rw [abs_div, abs_of_pos hdiff_pos]]
      have he1 : |Real.exp (-s ε * (x : ℝ)) - 1| ≤ 1 - Real.exp (-s ε * r) := by
        rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hs_pos, x.2.1])))]
        linarith [Real.exp_le_exp.mpr (by nlinarith [hs_pos, x.2.2] : -s ε * r ≤ -s ε * (x : ℝ))]
      have he2 : |Real.exp (s ε * (x : ℝ)) - 1| ≤ Real.exp (s ε * r) - 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hs_pos.le x.2.1)))]
        linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left x.2.2 hs_pos.le)]
      have hnum_le : |a₂₁ ε * (Real.exp (-s ε * (x : ℝ)) - 1) -
          a₂₂ ε * (Real.exp (s ε * (x : ℝ)) - 1)| ≤
          a₂₁ ε * (Real.exp (s ε * r) - Real.exp (-s ε * r)) :=
        ((abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos ha₂₁_pos])).trans
          ((add_le_add (mul_le_mul_of_nonneg_left he1 ha₂₁_pos.le)
            (mul_le_mul ha₂₂_le he2 (abs_nonneg _) ha₂₁_pos.le)).trans_eq (by ring))
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum_le hdiff_pos.le)
        (abs_nonneg _)).trans_eq (by dsimp only [B₂]; ring)
    change |((2 * (ε * d) * Real.sinh (s ε * (x : ℝ)) / (a₂₁ ε - a₂₂ ε)) *
          (if k = j then 1 else 0) +
        (2 * (ε * d) * s ε * (a₂₁ ε * Real.exp (-s ε * (x : ℝ)) -
          a₂₂ ε * Real.exp (s ε * (x : ℝ))) / (m ε * (a₂₁ ε - a₂₂ ε) ^ 2)) * α j) - L| ≤
      B₁ ε + |C ε - L| + B₂ ε
    rw [show (2 * (ε * d) * Real.sinh (s ε * (x : ℝ)) / (a₂₁ ε - a₂₂ ε)) *
          (if k = j then 1 else 0) +
        (2 * (ε * d) * s ε * (a₂₁ ε * Real.exp (-s ε * (x : ℝ)) -
          a₂₂ ε * Real.exp (s ε * (x : ℝ))) / (m ε * (a₂₁ ε - a₂₂ ε) ^ 2)) * α j - L =
        (2 * (ε * d) * Real.sinh (s ε * (x : ℝ)) / (a₂₁ ε - a₂₂ ε)) * (if k = j then 1 else 0) +
          ((C ε - L) + C ε * ((a₂₁ ε * (Real.exp (-s ε * (x : ℝ)) - 1) -
            a₂₂ ε * (Real.exp (s ε * (x : ℝ)) - 1)) / (a₂₁ ε - a₂₂ ε))) by linarith [hsplit2]]
    have htri1 := abs_add_le
      ((2 * (ε * d) * Real.sinh (s ε * (x : ℝ)) / (a₂₁ ε - a₂₂ ε)) * (if k = j then 1 else 0))
      ((C ε - L) + C ε * ((a₂₁ ε * (Real.exp (-s ε * (x : ℝ)) - 1) -
        a₂₂ ε * (Real.exp (s ε * (x : ℝ)) - 1)) / (a₂₁ ε - a₂₂ ε)))
    have htri2 := abs_add_le (C ε - L)
      (C ε * ((a₂₁ ε * (Real.exp (-s ε * (x : ℝ)) - 1) -
        a₂₂ ε * (Real.exp (s ε * (x : ℝ)) - 1)) / (a₂₁ ε - a₂₂ ε)))
    linarith
  · have hCL : Tendsto (fun ε ↦ |C ε - L|) (𝓝[>] 0) (𝓝 0) := by
      simpa only [sub_self, abs_zero] using (hC_lim.sub (tendsto_const_nhds (x := L))).abs
    simpa only [add_zero] using (hB₁_lim.add hCL).add hB₂_lim

/-- Rescaled arm-boundary functional limit (`konkusarchiv.tex`, l. 1473). -/
theorem tendsto_exaCF_arm_H_scaling {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (q d : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (j : Fin κ) (g : C(StarGraph κ r, ℝ)) :
    Tendsto (fun ε : ℝ ↦ exaCF_arm_H κ hκ hr β q (ε * d) (ε * lam) j g) (𝓝[>] 0)
      (𝓝 (-2 * (q * g (starArm j (starIEnd hr.le)) +
        (1 - q) * (∫ x in (0 : ℝ)..r, starIExtend hr.le (starRestrict κ r j g) x) +
        (β * (1 - q) / (1 - β)) * g (starOrigin hκ hr.le)))) := by
  have heq : ∀ ε : ℝ, exaCF_arm_H κ hκ hr β q (ε * d) (ε * lam) j g =
      exaCF_arm_H κ hκ hr β q 0 (ε * lam) j g +
        (d / lam) * ((ε * lam) * exaCHArm hr β (ε * lam) g j r) := fun ε ↦ by
    rw [exaCF_arm_H_apply_eq, exaCF_arm_H_apply_eq]; field_simp [hlam.ne']; ring
  simp_rw [heq]
  have h1 := (tendsto_exaCF_arm_H_nhdsGT_zero hκ hr hβ q j g).comp
    (tendsto_mul_const_nhdsGT_zero' hlam)
  have h2 := ((tendsto_mul_exaCHArm_nhdsGT_zero hr β g j).comp
    (tendsto_mul_const_nhdsGT_zero' hlam)).const_mul (d / lam)
  simpa only [Function.comp_def, mul_zero, add_zero] using h1.add h2

/-- Rescaled resolvent convergence (`konkusarchiv.tex`, l. 1475, with repaired exit rate
`γ = (1 - β) * d / (2 * M)`):
`ε • exaCResolvent ... (ε * d) (ε * lam) g → (lam + γ)⁻¹ • exa7Projection ... g` in
`C(StarGraph κ r, ℝ)` as `ε → 0⁺`. -/
theorem tendsto_exaCResolvent_scaling {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    {β : ℝ} {α : Fin κ → ℝ} {q d lam : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hα_sum : β + ∑ j : Fin κ, α j = 1) (hq : q ∈ Set.Ico (0 : ℝ) 1)
    (hd : 0 < d) (hlam : 0 < lam) (g : C(StarGraph κ r, ℝ)) :
    Tendsto (fun ε : ℝ ↦ ε • exaCResolvent κ hκ hr β α q (ε * d) (ε * lam) g) (𝓝[>] 0)
      (𝓝 ((lam + (1 - β) * d / (2 * exa7Denom r β q))⁻¹ •
        exa7Projection κ hκ r hr β α q g)) := by
  have hM_pos : 0 < exa7Denom r β q := exa7Denom_pos hr hβ hq
  have hD_pos : 0 < 2 * lam * exa7Denom r β q + (1 - β) * d := by
    nlinarith [mul_pos (sub_pos.mpr hβ.2) hd]
  have heq : (fun ε : ℝ ↦ ε • exaCResolvent κ hκ hr β α q (ε * d) (ε * lam) g) =ᶠ[𝓝[>] 0]
      fun ε ↦ ε • exaCH κ hκ hr β (ε * lam) g -
        d⁻¹ • ∑ j : Fin κ, exaCF_arm_H κ hκ hr β q (ε * d) (ε * lam) j g •
          exaCEll κ hκ hr β α q (ε * d) (ε * lam) j := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [exaCResolvent_eq_sub_sum_ell hκ hr β α q (mul_pos hε hd).ne' (mul_pos hε hlam) g,
      smul_sub, smul_smul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  refine Tendsto.congr' heq.symm ?_
  have hsum := tendsto_finset_sum' (s := Finset.univ) fun j _ ↦
    (tendsto_exaCF_arm_H_scaling hκ hr hβ q d hlam j g).smul
      (tendsto_exaCEll_scaling (α := α) hκ hr hβ hq hd.le hlam j)
  convert (tendsto_smul_exaCH_scaling hκ hr β hlam g).sub (hsum.const_smul d⁻¹) using 1
  congr 1
  simp_rw [smul_smul, ← Finset.sum_smul, smul_smul, zero_sub, ← neg_smul, exa7Projection_apply,
    smul_smul]
  congr 1
  have hfac : -(d⁻¹ * ∑ j : Fin κ, (-2 * (q * g (starArm j (starIEnd hr.le)) +
      (1 - q) * (∫ x in (0 : ℝ)..r, starIExtend hr.le (starRestrict κ r j g) x) +
      (β * (1 - q) / (1 - β)) * g (starOrigin hκ hr.le))) *
      (d * α j / (2 * lam * exa7Denom r β q + (1 - β) * d))) =
      (2 / (2 * lam * exa7Denom r β q + (1 - β) * d)) *
        ∑ j : Fin κ, α j * (q * g (starArm j (starIEnd hr.le)) +
          (1 - q) * (∫ x in (0 : ℝ)..r, starIExtend hr.le (starRestrict κ r j g) x) +
          (β * (1 - q) / (1 - β)) * g (starOrigin hκ hr.le)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hd.ne', hD_pos.ne']
  have hden_ne : lam + (1 - β) * d / (2 * exa7Denom r β q) ≠ 0 :=
    (add_pos hlam (div_pos (mul_pos (sub_pos.mpr hβ.2) hd) (mul_pos two_pos hM_pos))).ne'
  rw [hfac, sum_alpha_exa7_limit hκ hr hβ hα_sum hq g]
  field_simp [hM_pos.ne', hD_pos.ne', hden_ne]

end ScalingLimits

/-! ### 4. Asymptotic splittability of Example 7 and erratum counterexample for `γ` -/

section AsymptoticSplittability

/-- Unique Feller contraction semigroup generated by `exaCGenerator κ r hr β α q d`. -/
def exaCSemigroup {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) {β : ℝ} {α : Fin κ → ℝ}
    {q d : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hα_nn : ∀ j : Fin κ, 0 ≤ α j)
    (hα_sum : β + ∑ j : Fin κ, α j = 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d) :
    ContractionSemigroup C(StarGraph κ r, ℝ) :=
  (existsUnique_fellerSemigroupC_exaCGenerator hκ hr hβ hα_nn hα_sum hq hd).2.choose

/-- `exaCSemigroup` is a Feller semigroup on `C(StarGraph κ r, ℝ)`. -/
theorem isFellerSemigroupC_exaCSemigroup {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    {β : ℝ} {α : Fin κ → ℝ} {q d : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hα_nn : ∀ j : Fin κ, 0 ≤ α j) (hα_sum : β + ∑ j : Fin κ, α j = 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d) :
    IsFellerSemigroupC (exaCSemigroup hκ hr hβ hα_nn hα_sum hq hd) :=
  (existsUnique_fellerSemigroupC_exaCGenerator hκ hr hβ hα_nn hα_sum hq hd).2.choose_spec.1.1

/-- Generator identification for `exaCSemigroup`. -/
theorem generator_exaCSemigroup {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    {β : ℝ} {α : Fin κ → ℝ} {q d : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hα_nn : ∀ j : Fin κ, 0 ≤ α j) (hα_sum : β + ∑ j : Fin κ, α j = 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d) :
    (exaCSemigroup hκ hr hβ hα_nn hα_sum hq hd).toStronglyContinuousSemigroup.generator =
      exaCGenerator κ r hr β α q d :=
  (existsUnique_fellerSemigroupC_exaCGenerator hκ hr hβ hα_nn hα_sum hq hd).2.choose_spec.1.2.1

/-- Resolvent identification `(exaCSemigroup ...).resolventFun = exaCResolvent ...`. -/
theorem resolventFun_exaCSemigroup {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    {β : ℝ} {α : Fin κ → ℝ} {q d : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hα_nn : ∀ j : Fin κ, 0 ≤ α j) (hα_sum : β + ∑ j : Fin κ, α j = 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d) :
    (exaCSemigroup hκ hr hβ hα_nn hα_sum hq hd).resolventFun =
      exaCResolvent κ hκ hr β α q d :=
  (existsUnique_fellerSemigroupC_exaCGenerator hκ hr hβ hα_nn hα_sum hq hd).2.choose_spec.1.2.2

private lemma tendsto_exaCPhi_scaling {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    {β : ℝ} {α : Fin κ → ℝ} {q d : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) (hd : 0 < d) (j : Fin κ) :
    Tendsto (fun ε : ℝ ↦ exaCPhi κ hκ hr β α q (max 0 (ε * d)) j) (𝓝[>] 0)
      (𝓝 ((α j / (1 - β)) • (1 : C(StarGraph κ r, ℝ)))) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun ε : ℝ ↦ (ε * d * r / (1 - q)) * (1 + |α j / (1 - β)|))
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_) ?_
  · rw [max_eq_right (mul_pos hε hd).le]
    have hden : 0 < r * (ε * d) + 1 - q := by nlinarith [mul_pos hε hd]
    rw [ContinuousMap.norm_le _ (by positivity)]
    rintro ⟨v, ⟨k, x⟩, hv⟩
    rw [show (⟨v, ⟨k, x⟩, hv⟩ : StarGraph κ r) = starArm k x from Subtype.ext hv.symm,
      ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul,
      mul_one, exaCPhi_starArm_eq, Real.norm_eq_abs,
      show ((ε * d) * (x : ℝ) / (r * (ε * d) + 1 - q)) * (if k = j then 1 else 0) +
          ((ε * d) * (r - (x : ℝ)) + 1 - q) / (r * (ε * d) + 1 - q) * (α j / (1 - β)) -
          α j / (1 - β) =
          ((ε * d) * (x : ℝ) / (r * (ε * d) + 1 - q)) *
            ((if k = j then 1 else 0) - α j / (1 - β)) by
        have h1 : ((ε * d) * (r - (x : ℝ)) + 1 - q) / (r * (ε * d) + 1 - q) - 1 =
            -((ε * d) * (x : ℝ) / (r * (ε * d) + 1 - q)) := by
          rw [div_sub_one hden.ne', ← neg_div]; congr 1; ring
        linear_combination (α j / (1 - β)) * h1,
      abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg (mul_pos hε hd).le x.2.1) hden.le)]
    have hfac1 : (ε * d) * (x : ℝ) / (r * (ε * d) + 1 - q) ≤ ε * d * r / (1 - q) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left x.2.2 (mul_pos hε hd).le)
        hden.le).trans ((div_le_div_of_nonneg_left (mul_nonneg (mul_pos hε hd).le hr.le) h1q
        (by nlinarith [mul_pos hε hd, hr])).trans_eq (by ring))
    have hite : |(if k = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    exact mul_le_mul hfac1 ((abs_sub _ _).trans (add_le_add hite le_rfl)) (abs_nonneg _)
      (by positivity)
  · have hc : Continuous (fun ε : ℝ ↦ (ε * d * r / (1 - q)) * (1 + |α j / (1 - β)|)) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_exaCResolvent_fixed_lam {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    {β : ℝ} {α : Fin κ → ℝ} {q d lam : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < d) (hlam : 0 < lam)
    (g : C(StarGraph κ r, ℝ)) :
    Tendsto (fun ε : ℝ ↦ exaCResolvent κ hκ hr β α q (max 0 (ε * d)) lam g) (𝓝[>] 0)
      (𝓝 (exaCResolvent κ hκ hr β α q 0 lam g)) := by
  set s := √(2 * lam)
  have hdiff0 : exaCoefA21 q 0 r lam - exaCoefA22 q 0 r lam ≠ 0 :=
    (exaCoefA21_sub_exaCoefA22_pos hq le_rfl hr hlam).ne'
  have hm0 : exaMLam β q 0 r lam ≠ 0 := (exaMLam_pos hβ hq le_rfl hr hlam).ne'
  have hres_split : ∀ d' : ℝ, exaCResolvent κ hκ hr β α q d' lam g =
      exaCH κ hκ hr β lam g -
        ∑ j : Fin κ, exaCF_arm_H κ hκ hr β q d' lam j g •
          exaCUnitEll κ hκ hr β α q d' lam j := fun d' ↦ by
    rw [exaCResolvent_of_pos κ hκ hr β α q d' hlam]
    ext v; rw [exaCResolventOp_apply]
    simp only [ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
  have heq : (fun ε : ℝ ↦ exaCResolvent κ hκ hr β α q (max 0 (ε * d)) lam g) =ᶠ[𝓝[>] 0]
      fun ε ↦ exaCH κ hκ hr β lam g -
        ∑ j : Fin κ, exaCF_arm_H κ hκ hr β q (ε * d) lam j g •
          exaCUnitEll κ hκ hr β α q (ε * d) lam j :=
    Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
      dsimp only; rw [max_eq_right (mul_pos hε hd).le, hres_split]
  refine Tendsto.congr' heq.symm ?_
  rw [hres_split 0]
  refine tendsto_const_nhds.sub (tendsto_finset_sum' (s := Finset.univ) fun j _ ↦ ?_)
  have hF_lim : Tendsto (fun ε : ℝ ↦ exaCF_arm_H κ hκ hr β q (ε * d) lam j g) (𝓝[>] 0)
      (𝓝 (exaCF_arm_H κ hκ hr β q 0 lam j g)) := by
    simp_rw [exaCF_arm_H_apply_eq]
    have hc : Continuous (fun ε : ℝ ↦
        q * (2 * lam * exaCHArm hr β lam g j r - 2 * g (starArm j (starIEnd hr.le))) +
          (1 - q) * exaCHArmDeriv hr β lam g j r + (ε * d) * exaCHArm hr β lam g j r) := by
      fun_prop
    simpa only [zero_mul] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  let u₁ : C(StarGraph κ r, ℝ) := starGlueMk hκ hr.le fun k ↦
    ⟨fun x ↦ Real.sinh (s * (x : ℝ)) * (if k = j then 1 else 0), by fun_prop⟩
  let u₂ : C(StarGraph κ r, ℝ) := starGlueMk hκ hr.le fun _ ↦
    ⟨fun x ↦ Real.exp (-s * (x : ℝ)), by fun_prop⟩
  let u₃ : C(StarGraph κ r, ℝ) := starGlueMk hκ hr.le fun _ ↦
    ⟨fun x ↦ Real.exp (s * (x : ℝ)), by fun_prop⟩
  have hu_eq : ∀ d' : ℝ, exaCUnitEll κ hκ hr β α q d' lam j =
      (2 / (exaCoefA21 q d' r lam - exaCoefA22 q d' r lam)) • u₁ +
      (2 * s * exaCoefA21 q d' r lam * α j /
        (exaMLam β q d' r lam * (exaCoefA21 q d' r lam - exaCoefA22 q d' r lam) ^ 2)) • u₂ -
      (2 * s * exaCoefA22 q d' r lam * α j /
        (exaMLam β q d' r lam * (exaCoefA21 q d' r lam - exaCoefA22 q d' r lam) ^ 2)) • u₃ :=
    fun d' ↦ by
      ext ⟨v, ⟨k, x⟩, hv⟩
      rw [show (⟨v, ⟨k, x⟩, hv⟩ : StarGraph κ r) = starArm k x from Subtype.ext hv.symm,
        exaCUnitEll_starArm_eq]
      simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        smul_eq_mul]
      rw [starGlueMk_starArm hκ hr.le _ (fun _ _ ↦ by simp) k x,
        starGlueMk_starArm hκ hr.le _ (fun _ _ ↦ by simp) k x,
        starGlueMk_starArm hκ hr.le _ (fun _ _ ↦ by simp) k x]
      simp only [ContinuousMap.coe_mk]; dsimp only [s]; ring
  have ha1 : Continuous (fun ε : ℝ ↦ exaCoefA21 q (ε * d) r lam) := by
    simp_rw [exaCoefA21_def]; fun_prop
  have ha2 : Continuous (fun ε : ℝ ↦ exaCoefA22 q (ε * d) r lam) := by
    simp_rw [exaCoefA22_def]; fun_prop
  have hdiff_c : Continuous (fun ε : ℝ ↦
      exaCoefA21 q (ε * d) r lam - exaCoefA22 q (ε * d) r lam) := ha1.sub ha2
  have hdiff_ne0 : exaCoefA21 q (0 * d) r lam - exaCoefA22 q (0 * d) r lam ≠ 0 := by
    simpa using hdiff0
  have hm_ca : ContinuousAt (fun ε : ℝ ↦ exaMLam β q (ε * d) r lam) 0 := by
    simp_rw [exaMLam_def]
    exact continuousAt_const.add (continuousAt_const.mul
      ((ha1.add ha2).continuousAt.div hdiff_c.continuousAt hdiff_ne0))
  have hden2 : ContinuousAt (fun ε : ℝ ↦ exaMLam β q (ε * d) r lam *
      (exaCoefA21 q (ε * d) r lam - exaCoefA22 q (ε * d) r lam) ^ 2) 0 :=
    hm_ca.mul (hdiff_c.continuousAt.pow 2)
  have hden2_ne : exaMLam β q (0 * d) r lam *
      (exaCoefA21 q (0 * d) r lam - exaCoefA22 q (0 * d) r lam) ^ 2 ≠ 0 := by
    simpa using mul_ne_zero hm0 (pow_ne_zero 2 hdiff0)
  have hU_ca : ContinuousAt (fun ε : ℝ ↦ exaCUnitEll κ hκ hr β α q (ε * d) lam j) 0 := by
    simp_rw [hu_eq]
    exact (((continuousAt_const.div hdiff_c.continuousAt hdiff_ne0).smul continuousAt_const).add
      ((((continuousAt_const.mul ha1.continuousAt).mul continuousAt_const).div hden2
        hden2_ne).smul continuousAt_const)).sub
      ((((continuousAt_const.mul ha2.continuousAt).mul continuousAt_const).div hden2
        hden2_ne).smul continuousAt_const)
  exact hF_lim.smul (by
    simpa only [zero_mul] using hU_ca.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))

/-- **Asymptotic splittability of Example 7 (, `konkusarchiv.tex`, ll. 1451–1477)**:
for `0 < κ`, `0 < r`, `β ∈ [0, 1)`, `0 ≤ α j`, `β + ∑ j, α j = 1`, `q ∈ [0, 1)`, and `0 < d`,
the star-graph Walsh-type family `T_eps ε = exaCSemigroup ... (max 0 (ε * d))` with regular Feller
boundaries `nad_eps ε = exaCPhi ... (max 0 (ε * d))` is asymptotically splittable with limit
semigroup `T₀ = exaCSemigroup ... 0`, rank-one projection `exa7Projection κ hκ r hr β α q`,
repaired exit rate `γ = (1 - β) * d / (2 * exa7Denom r β q)`, and exit weights
`ρ j = α j / (1 - β)`. -/
theorem isAsymptoticallySplittable_exaC {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    {β : ℝ} {α : Fin κ → ℝ} {q d : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hα_nn : ∀ j : Fin κ, 0 ≤ α j) (hα_sum : β + ∑ j : Fin κ, α j = 1)
    (hq : q ∈ Set.Ico (0 : ℝ) 1) (hd : 0 < d) :
    let hq_cc : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq.1, hq.2.le⟩
    let T_eps : ℝ → ContractionSemigroup C(StarGraph κ r, ℝ) :=
      fun ε ↦ exaCSemigroup hκ hr hβ hα_nn hα_sum hq_cc (le_max_left 0 (ε * d))
    let nad_eps : ℝ → Fin κ → C(StarGraph κ r, ℝ) :=
      fun ε ↦ exaCPhi κ hκ hr β α q (max 0 (ε * d))
    let T₀ : ContractionSemigroup C(StarGraph κ r, ℝ) :=
      exaCSemigroup hκ hr hβ hα_nn hα_sum hq_cc le_rfl
    IsAsymptoticallySplittable T_eps nad_eps T₀ (exa7Projection κ hκ r hr β α q)
      ((1 - β) * d / (2 * exa7Denom r β q)) (fun j ↦ α j / (1 - β)) := by
  intro hq_cc T_eps nad_eps T₀
  refine ⟨?_, fun j ↦ tendsto_exaCPhi_scaling hκ hr hq hd j, ?_,
    ⟨isFellerSemigroupC_exaCSemigroup hκ hr hβ hα_nn hα_sum hq_cc le_rfl,
      exa7_semigroup_conservative hκ hr hβ hα_nn hα_sum hq
        (generator_exaCSemigroup hκ hr hβ hα_nn hα_sum hq_cc le_rfl),
      fun f ↦ tendsto_exaC_zero_semigroup hκ hr hβ hα_nn hα_sum hq
        (generator_exaCSemigroup hκ hr hβ hα_nn hα_sum hq_cc le_rfl) f,
      fun f ↦ ⟨exa7Functional κ hκ r hr β α q f, exa7Projection_apply κ hκ r hr β α q f⟩⟩,
    ⟨div_pos (mul_pos (sub_pos.mpr hβ.2) hd) (mul_pos two_pos (exa7Denom_pos hr hβ hq)), ?_⟩⟩
  · intro ε hε
    refine ⟨isFellerSemigroupC_exaCSemigroup hκ hr hβ hα_nn hα_sum hq_cc _, ?_⟩
    dsimp only [T_eps, nad_eps]
    rw [resolventFun_exaCSemigroup hκ hr hβ hα_nn hα_sum hq_cc _,
      max_eq_right (mul_pos hε.1 hd).le]
    exact (hasRegularFellerBoundary_exaCResolvent hκ hr hβ hα_nn hα_sum hq_cc
      (mul_pos hε.1 hd)).1
  · intro f lam hlam
    simpa only [T_eps, T₀, resolventFun_exaCSemigroup] using
      tendsto_exaCResolvent_fixed_lam hκ hr hβ hq_cc hd hlam f
  · intro f lam hlam
    refine (tendsto_exaCResolvent_scaling hκ hr hβ hα_sum hq hd hlam f).congr'
      (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
    dsimp only [T_eps]
    rw [resolventFun_exaCSemigroup hκ hr hβ hα_nn hα_sum hq_cc _,
      max_eq_right (mul_pos hε hd).le]

/-- **Erratum refutation for the exit rate `γ` in Example 7** (`konkusarchiv.tex`, l. 1476):
whenever `IsAsymptoticallySplittable T_eps nad_eps S₀' P' γ' ρ'` holds for the Example 7
star-graph family, `γ'` is uniquely determined as `(1 - β) * d / (2 * exa7Denom r β q)`.
Consequently, for every `d ≠ 1` (in particular `d = 2`), `γ'` differs from the printed formula
`(1 - β) / (2 * exa7Denom r β q)` (which omits `d`), and the rescaled resolvent limit at `g = 1`,
`lam = 1` differs from the printed limit. -/
theorem exa7_gamma_erratum_ne {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    {β : ℝ} {α : Fin κ → ℝ} {q d : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hα_nn : ∀ j : Fin κ, 0 ≤ α j) (hα_sum : β + ∑ j : Fin κ, α j = 1)
    (hq : q ∈ Set.Ico (0 : ℝ) 1) (hd : 0 < d) (hd_ne : d ≠ 1)
    {S₀' : ContractionSemigroup C(StarGraph κ r, ℝ)}
    {P' : C(StarGraph κ r, ℝ) →L[ℝ] C(StarGraph κ r, ℝ)} {γ' : ℝ} {ρ' : Fin κ → ℝ}
    (has' : IsAsymptoticallySplittable
      (fun ε ↦ exaCSemigroup hκ hr hβ hα_nn hα_sum ⟨hq.1, hq.2.le⟩ (le_max_left 0 (ε * d)))
      (fun ε ↦ exaCPhi κ hκ hr β α q (max 0 (ε * d))) S₀' P' γ' ρ') :
    γ' = (1 - β) * d / (2 * exa7Denom r β q) ∧
      γ' ≠ (1 - β) / (2 * exa7Denom r β q) ∧
      (1 + γ')⁻¹ • P' (1 : C(StarGraph κ r, ℝ)) ≠
        (1 + (1 - β) / (2 * exa7Denom r β q))⁻¹ •
          exa7Projection κ hκ r hr β α q (1 : C(StarGraph κ r, ℝ)) := by
  have has := isAsymptoticallySplittable_exaC hκ hr hβ hα_nn hα_sum hq hd
  have hM_pos : 0 < exa7Denom r β q := exa7Denom_pos hr hβ hq
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ.2
  have heq_lim := tendsto_nhds_unique (has'.tendsto_accel_resolventFun 1 one_pos)
    (has.tendsto_accel_resolventFun 1 one_pos)
  have hP1 : exa7Projection κ hκ r hr β α q (1 : C(StarGraph κ r, ℝ)) = 1 := by
    rw [exa7Projection_apply, exa7Functional_one hκ hr hβ hα_sum hq, one_smul]
  have hval := congrArg (fun f : C(StarGraph κ r, ℝ) ↦ f (starOrigin hκ hr.le)) heq_lim
  rw [has'.proj_apply_one, hP1] at hval
  simp only [ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one] at hval
  have hγ_eq : γ' = (1 - β) * d / (2 * exa7Denom r β q) := by linarith [inv_injective hval]
  have hγ_ne : γ' ≠ (1 - β) / (2 * exa7Denom r β q) := by
    rw [hγ_eq]; intro h
    have h2M : 2 * exa7Denom r β q ≠ 0 := (mul_pos two_pos hM_pos).ne'
    exact hd_ne (mul_left_cancel₀ h1β_pos.ne' (by linarith [(div_left_inj₀ h2M).mp h]))
  refine ⟨hγ_eq, hγ_ne, fun h ↦ ?_⟩
  have hpt := congrArg (fun f : C(StarGraph κ r, ℝ) ↦ f (starOrigin hκ hr.le)) h
  rw [has'.proj_apply_one, hP1] at hpt
  simp only [ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one] at hpt
  exact hγ_ne (by linarith [inv_injective hpt])

/-- Concrete non-vacuity witness on `StarGraph 2 1` (`κ = 2`, `r = 1`, `β = 0`, `α = fun _ ↦ 1/2`,
`q = 0`, `d = 2`): Example 7 is asymptotically splittable with `γ = 1 ≠ 1 / 2`. -/
theorem exists_exa7_asymptoticallySplittable_witness :
    ∃ (T_eps : ℝ → ContractionSemigroup C(StarGraph 2 1, ℝ))
      (nad_eps : ℝ → Fin 2 → C(StarGraph 2 1, ℝ))
      (T₀ : ContractionSemigroup C(StarGraph 2 1, ℝ)),
      IsAsymptoticallySplittable T_eps nad_eps T₀
        (exa7Projection 2 (by norm_num) 1 one_pos 0 (fun _ ↦ 1 / 2) 0)
        1 (fun _ ↦ 1 / 2) ∧
      (1 : ℝ) ≠ (1 - 0) / (2 * exa7Denom 1 0 0) := by
  have hκ : 0 < (2 : ℕ) := by norm_num
  have hβ : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hα_nn : ∀ j : Fin 2, (0 : ℝ) ≤ (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) j := fun _ ↦ by norm_num
  have hα_sum : (0 : ℝ) + ∑ _j : Fin 2, (1 / 2 : ℝ) = 1 := by norm_num
  have hq : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hq_cc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have has := isAsymptoticallySplittable_exaC hκ one_pos hβ hα_nn hα_sum hq two_pos
  have hM : exa7Denom 1 0 0 = 1 := by rw [exa7Denom_def]; norm_num
  have hγ : (1 - (0 : ℝ)) * 2 / (2 * exa7Denom 1 0 0) = 1 := by rw [hM]; norm_num
  have hρ : (fun _ : Fin 2 ↦ (1 / 2 : ℝ) / (1 - 0)) = fun _ ↦ 1 / 2 := by ext; norm_num
  refine ⟨fun ε ↦ exaCSemigroup hκ one_pos hβ hα_nn hα_sum hq_cc (le_max_left 0 (ε * 2)),
    fun ε ↦ exaCPhi 2 hκ one_pos 0 (fun _ ↦ 1 / 2) 0 (max 0 (ε * 2)),
    exaCSemigroup hκ one_pos hβ hα_nn hα_sum hq_cc le_rfl, ?_, by rw [hM]; norm_num⟩
  simpa only [hγ, hρ] using has

end AsymptoticSplittability

end Papers.arxiv_2204_09354

end
