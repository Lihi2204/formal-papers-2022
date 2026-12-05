module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Zhao, Eric Chung, "Constraint energy
   minimizing generalized multiscale finite element method for convection diffusion equation",
   arXiv:2203.16035, https://arxiv.org/abs/2203.16035. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16035.StripSpectralSystem

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Counterexample to Literal Lemma 4.3 `s`-Norm Numerator Scaling (`paper2.tex:404`)

Exhibits a valid `(P, G, S)` on `Ω = (0, 1)²` (`4 × 1` strip partition with `k = 2` and
`K_{0,2} = (0, 3/4) × (0, 1) ⊊ Ω`) and small auxiliary eigenfunction scaling `t > 0` where
`ψ_0^{(0)} ≠ ψ_{0,ms}^{(0)}` and `‖ψ_0^{(0)} - ψ_{0,ms}^{(0)}‖_a² > E(2) ‖φ_0^{(0)}‖_{s(K_0)}²`
(refuting both the literal `8 D²` prefactor formula at `paper2.tex:404, 406` and the `12 D²`
prefactor when `‖φ_0^{(0)}‖_{s(K_0)}²` is placed in the numerator instead of the denominator).

## Main declarations

* `Papers.arxiv_2203_16035.erratum_lemma43_s_norm_numerator_counterexample`: refutes the literal
  numerator placement of `‖φ_j^{(i)}‖_{s(K_i)}²` in Lemma 4.3 (`paper2.tex:404`).
-/

public section
noncomputable section
namespace Papers.arxiv_2203_16035

open MeasureTheory Set TopologicalSpace
open scoped Distributions Gradient InnerProductSpace Topology

section GluingAndElementary

private lemma glued_continuous {a : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (heq : f₁ a = f₂ a) :
    Continuous fun t : ℝ ↦ if t ≤ a then f₁ t else f₂ t := by
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · have hev : (fun t ↦ if t ≤ a then f₁ t else f₂ t) =ᶠ[𝓝 x] f₁ :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun t ht ↦ by simp only [ht.le, ↓reduceIte]
    exact hf₁.continuousAt.congr hev.symm
  · rw [ContinuousAt, Metric.tendsto_nhds_nhds]; intro ε hε
    obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.continuousAt_iff.mp hf₁.continuousAt ε hε
    obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.continuousAt_iff.mp hf₂.continuousAt ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {t} ht ↦ ?_⟩
    by_cases hta : t ≤ x
    · simp only [le_rfl, hta, ↓reduceIte]; exact hd₁ (ht.trans_le (min_le_left _ _))
    · simp only [le_rfl, hta, ↓reduceIte, heq]; exact hd₂ (ht.trans_le (min_le_right _ _))
  · have hev : (fun t ↦ if t ≤ a then f₁ t else f₂ t) =ᶠ[𝓝 x] f₂ :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun t ht ↦ by
        simp only [not_le_of_gt ht, ↓reduceIte]
    exact hf₂.continuousAt.congr hev.symm

private lemma glued_hasDerivAt {a : ℝ} {f₁ f₂ f₁' f₂' : ℝ → ℝ}
    (hf₁ : ∀ t, HasDerivAt f₁ (f₁' t) t) (hf₂ : ∀ t, HasDerivAt f₂ (f₂' t) t)
    (hval : f₁ a = f₂ a) (hder : f₁' a = f₂' a) (x : ℝ) :
    HasDerivAt (fun t ↦ if t ≤ a then f₁ t else f₂ t) (if x ≤ a then f₁' x else f₂' x) x := by
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · simp only [hlt.le, ↓reduceIte]
    have hev : (fun t ↦ if t ≤ a then f₁ t else f₂ t) =ᶠ[𝓝 x] f₁ :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun t ht ↦ by simp only [ht.le, ↓reduceIte]
    exact (hf₁ x).congr_of_eventuallyEq hev
  · simp only [le_rfl, ↓reduceIte]
    have hl : HasDerivWithinAt (fun t ↦ if t ≤ x then f₁ t else f₂ t) (f₁' x) (Iic x) x :=
      (hf₁ x).hasDerivWithinAt.congr (fun t (ht : t ≤ x) ↦ by simp only [ht, ↓reduceIte])
        (by simp only [le_rfl, ↓reduceIte])
    have hr : HasDerivWithinAt (fun t ↦ if t ≤ x then f₁ t else f₂ t) (f₁' x) (Ici x) x := by
      rw [hder]
      refine (hf₂ x).hasDerivWithinAt.congr (fun t ht ↦ ?_) (by simp only [le_rfl, ↓reduceIte,
        hval])
      rcases eq_or_lt_of_le ht with rfl | hlt
      · simp only [le_rfl, ↓reduceIte, hval]
      · simp only [not_le_of_gt hlt, ↓reduceIte]
    exact hasDerivWithinAt_univ.mp (Iic_union_Ici (a := x) ▸ hl.union hr)
  · simp only [not_le_of_gt hgt, ↓reduceIte]
    have hev : (fun t ↦ if t ≤ a then f₁ t else f₂ t) =ᶠ[𝓝 x] f₂ :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun t ht ↦ by
        simp only [not_le_of_gt ht, ↓reduceIte]
    exact (hf₂ x).congr_of_eventuallyEq hev

private lemma sinh_gt_self_pos {t : ℝ} (ht : 0 < t) : t < Real.sinh t := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh ht
    Real.continuous_sinh.continuousOn fun x _ ↦ Real.hasDerivAt_sinh x
  rw [Real.sinh_zero, sub_zero, sub_zero, eq_div_iff ht.ne'] at hslope
  have hcosh_gt : 1 < Real.cosh c := by
    rw [Real.cosh_eq, Real.exp_neg]
    have he : Real.exp c ≠ 1 := ne_of_gt (Real.exp_zero ▸ Real.exp_lt_exp.mpr hc.1)
    have hsq : 0 < (Real.exp c - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr he)
    have hmul : (Real.exp c + (Real.exp c)⁻¹) / 2 - 1 =
        (Real.exp c - 1) ^ 2 / (2 * Real.exp c) := by field_simp [(Real.exp_pos c).ne']; ring
    linarith [div_pos hsq (by positivity : 0 < 2 * Real.exp c)]
  nlinarith

end GluingAndElementary

section TestFunctionConstruction

private def A_g : ℝ := -(8 * Real.pi * Real.cosh (Real.pi / 4))⁻¹
private def g0 (x : ℝ) : ℝ :=
  A_g * Real.sinh (Real.pi * x) + (1 / (5 * Real.pi ^ 2)) * Real.sin (2 * Real.pi * x)
private def g0' (x : ℝ) : ℝ :=
  A_g * Real.pi * Real.cosh (Real.pi * x) + (2 / (5 * Real.pi)) * Real.cos (2 * Real.pi * x)

private lemma g0_hasDeriv (x : ℝ) : HasDerivAt g0 (g0' x) x := by
  have h1 := ((Real.hasDerivAt_sinh (Real.pi * x)).comp x
    ((hasDerivAt_id x).const_mul Real.pi)).const_mul A_g
  have h2 := ((Real.hasDerivAt_sin (2 * Real.pi * x)).comp x
    ((hasDerivAt_id x).const_mul (2 * Real.pi))).const_mul (1 / (5 * Real.pi ^ 2))
  exact (h1.add h2).congr_deriv (by dsimp [g0']; field_simp [Real.pi_ne_zero])

private lemma g0'_hasDeriv (x : ℝ) :
    HasDerivAt g0' (Real.pi ^ 2 * g0 x - Real.sin (2 * Real.pi * x)) x := by
  have h1 := ((Real.hasDerivAt_cosh (Real.pi * x)).comp x
    ((hasDerivAt_id x).const_mul Real.pi)).const_mul (A_g * Real.pi)
  have h2 := ((Real.hasDerivAt_cos (2 * Real.pi * x)).comp x
    ((hasDerivAt_id x).const_mul (2 * Real.pi))).const_mul (2 / (5 * Real.pi))
  exact (h1.add h2).congr_deriv (by dsimp [g0]; field_simp [Real.pi_ne_zero]; ring)

private def D_strip : ℝ := 1 / (4 * Real.pi ^ 2) - Real.sinh (Real.pi / 4) / Real.pi ^ 3

private lemma D_strip_neg : D_strip < 0 := by
  have hsh : Real.pi / 4 < Real.sinh (Real.pi / 4) := sinh_gt_self_pos (by positivity)
  have hlt : 1 / (4 * Real.pi ^ 2) < Real.sinh (Real.pi / 4) / Real.pi ^ 3 := by
    rw [div_lt_div_iff₀ (by positivity) (pow_pos Real.pi_pos 3)]
    calc
      1 * Real.pi ^ 3 = (Real.pi / 4) * (4 * Real.pi ^ 2) := by ring
      _ < Real.sinh (Real.pi / 4) * (4 * Real.pi ^ 2) := mul_lt_mul_of_pos_right hsh (by positivity)
  dsimp [D_strip]; linarith

private def shiftedHyp (a α u₀ u₀' x : ℝ) : ℝ :=
  α / Real.pi ^ 2 + (u₀ - α / Real.pi ^ 2) * Real.cosh (Real.pi * (x - a)) +
    (u₀' / Real.pi) * Real.sinh (Real.pi * (x - a))

private def shiftedHyp' (a α u₀ u₀' x : ℝ) : ℝ :=
  (u₀ - α / Real.pi ^ 2) * Real.pi * Real.sinh (Real.pi * (x - a)) +
    u₀' * Real.cosh (Real.pi * (x - a))

private lemma shiftedHyp_hasDeriv (a α u₀ u₀' x : ℝ) :
    HasDerivAt (shiftedHyp a α u₀ u₀') (shiftedHyp' a α u₀ u₀' x) x := by
  have hl : HasDerivAt (fun t : ℝ ↦ Real.pi * (t - a)) Real.pi x :=
    ((hasDerivAt_id x).sub_const a).const_mul Real.pi |>.congr_deriv (by ring)
  have h1 := ((Real.hasDerivAt_cosh (Real.pi * (x - a))).comp x hl).const_mul (u₀ - α / Real.pi ^ 2)
  have h2 := ((Real.hasDerivAt_sinh (Real.pi * (x - a))).comp x hl).const_mul (u₀' / Real.pi)
  exact ((hasDerivAt_const x (α / Real.pi ^ 2)).add h1 |>.add h2).congr_deriv
    (by dsimp [shiftedHyp']; field_simp [Real.pi_ne_zero]; ring)

private lemma shiftedHyp'_hasDeriv (a α u₀ u₀' x : ℝ) :
    HasDerivAt (shiftedHyp' a α u₀ u₀') (Real.pi ^ 2 * shiftedHyp a α u₀ u₀' x - α) x := by
  have hl : HasDerivAt (fun t : ℝ ↦ Real.pi * (t - a)) Real.pi x :=
    ((hasDerivAt_id x).sub_const a).const_mul Real.pi |>.congr_deriv (by ring)
  have h1 := ((Real.hasDerivAt_sinh (Real.pi * (x - a))).comp x hl).const_mul
    ((u₀ - α / Real.pi ^ 2) * Real.pi)
  have h2 := ((Real.hasDerivAt_cosh (Real.pi * (x - a))).comp x hl).const_mul u₀'
  exact (h1.add h2).congr_deriv (by dsimp [shiftedHyp]; field_simp [Real.pi_ne_zero]; ring)

private def α₁ : ℝ :=
  -(g0 (1 / 4) * Real.sinh (Real.pi / 4) / Real.pi +
    (g0' (1 / 4) / Real.pi) * (Real.cosh (Real.pi / 4) - 1) / Real.pi) / D_strip
private def g1 (x : ℝ) : ℝ := shiftedHyp (1 / 4) α₁ (g0 (1 / 4)) (g0' (1 / 4)) x
private def g1' (x : ℝ) : ℝ := shiftedHyp' (1 / 4) α₁ (g0 (1 / 4)) (g0' (1 / 4)) x
private lemma g1_hasDeriv (x : ℝ) : HasDerivAt g1 (g1' x) x := shiftedHyp_hasDeriv ..
private lemma g1'_hasDeriv (x : ℝ) : HasDerivAt g1' (Real.pi ^ 2 * g1 x - α₁) x :=
  shiftedHyp'_hasDeriv ..

private def α₂ : ℝ :=
  -(g1 (1 / 2) * Real.sinh (Real.pi / 4) / Real.pi +
    (g1' (1 / 2) / Real.pi) * (Real.cosh (Real.pi / 4) - 1) / Real.pi) / D_strip
private def g2 (x : ℝ) : ℝ := shiftedHyp (1 / 2) α₂ (g1 (1 / 2)) (g1' (1 / 2)) x
private def g2' (x : ℝ) : ℝ := shiftedHyp' (1 / 2) α₂ (g1 (1 / 2)) (g1' (1 / 2)) x
private lemma g2_hasDeriv (x : ℝ) : HasDerivAt g2 (g2' x) x := shiftedHyp_hasDeriv ..
private lemma g2'_hasDeriv (x : ℝ) : HasDerivAt g2' (Real.pi ^ 2 * g2 x - α₂) x :=
  shiftedHyp'_hasDeriv ..

private def h₀_poly (t : ℝ) : ℝ :=
  g2 (3 / 4) * (1 - 4 * t) ^ 2 * (1 + 8 * t) + g2' (3 / 4) * t * (1 - 4 * t) ^ 2

private def h₀_poly' (t : ℝ) : ℝ :=
  g2 (3 / 4) * (-8 * (1 - 4 * t) * (1 + 8 * t) + 8 * (1 - 4 * t) ^ 2) +
    g2' (3 / 4) * ((1 - 4 * t) ^ 2 - 8 * t * (1 - 4 * t))

private def h₁_poly (t : ℝ) : ℝ := t ^ 2 * (1 - 4 * t) ^ 2
private def h₁_poly' (t : ℝ) : ℝ := 2 * t * (1 - 4 * t) ^ 2 - 8 * t ^ 2 * (1 - 4 * t)

private def I_bump : ℝ :=
  ∫ x in (3 / 4 : ℝ)..1, h₁_poly (x - 3 / 4) * Real.sin (2 * Real.pi * (1 - x))

private lemma I_bump_pos : 0 < I_bump := by
  have hsub : I_bump = ∫ t in (0 : ℝ)..(1 / 4), h₁_poly t * Real.cos (2 * Real.pi * t) := by
    dsimp [I_bump]
    have heq : (∫ x in (3 / 4 : ℝ)..1, h₁_poly (x - 3 / 4) * Real.sin (2 * Real.pi * (1 - x))) =
        ∫ x in (3 / 4 : ℝ)..1,
          h₁_poly (x - 3 / 4) * Real.sin (2 * Real.pi * (1 / 4 - (x - 3 / 4))) :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [show (1 : ℝ) - x =
        1 / 4 - (x - 3 / 4) by ring]
    rw [heq, intervalIntegral.integral_comp_sub_right
      (fun u ↦ h₁_poly u * Real.sin (2 * Real.pi * (1 / 4 - u))) (3 / 4)]
    norm_num; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show 2 * Real.pi * (1 / 4 - t) = Real.pi / 2 - 2 * Real.pi * t by ring,
      Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  let F : ℝ → ℝ := fun t ↦ h₁_poly t * Real.cos (2 * Real.pi * t)
  have hFc : Continuous F := by dsimp [F, h₁_poly]; fun_prop
  have hnn : ∀ t ∈ Icc (0 : ℝ) (1 / 4), 0 ≤ F t := fun t ht ↦ mul_nonneg
    (by dsimp [h₁_poly]; positivity)
    (Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, ht.1], by nlinarith [Real.pi_pos,
      ht.2]⟩)
  have hsplit : (∫ t in (0 : ℝ)..(1 / 4), F t) =
      (∫ t in (0 : ℝ)..(1 / 16), F t) + (∫ t in (1 / 16 : ℝ)..(1 / 8), F t) +
        (∫ t in (1 / 8 : ℝ)..(1 / 4), F t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hFc.intervalIntegrable (μ := volume) 0 (1 / 16))
      (hFc.intervalIntegrable (μ := volume) (1 / 16) (1 / 8))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hFc.intervalIntegrable (μ := volume) 0 (1 / 8))
      (hFc.intervalIntegrable (μ := volume) (1 / 8) (1 / 4))
    linarith
  have hi1 : 0 ≤ ∫ t in (0 : ℝ)..(1 / 16), F t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ hnn t ⟨ht.1, by linarith [ht.2]⟩
  have hi3 : 0 ≤ ∫ t in (1 / 8 : ℝ)..(1 / 4), F t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ hnn t ⟨by linarith [ht.1], ht.2⟩
  have hmid : (1 / 16 : ℝ) * ((1 / 16) ^ 2 * (1 / 2) ^ 2 * (1 / 2)) ≤
      ∫ t in (1 / 16 : ℝ)..(1 / 8), F t := by
    have hconst : (1 / 16 : ℝ) * ((1 / 16) ^ 2 * (1 / 2) ^ 2 * (1 / 2)) =
        ∫ _ in (1 / 16 : ℝ)..(1 / 8), ((1 / 16 : ℝ) ^ 2 * (1 / 2) ^ 2 * (1 / 2)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
    rw [hconst]
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_const : Continuous fun _ : ℝ ↦ _).intervalIntegrable _ _)
      (hFc.intervalIntegrable _ _) fun t ht ↦ ?_
    have hcos : 1 / 2 ≤ Real.cos (2 * Real.pi * t) := by
      have h1 : Real.cos (Real.pi / 3) ≤ Real.cos (2 * Real.pi * t) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨by nlinarith [Real.pi_pos, ht.1], by nlinarith [Real.pi_pos, ht.2]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ (by nlinarith [Real.pi_pos, ht.2])
      simpa [Real.cos_pi_div_three] using h1
    have ht1 : (1 / 16 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith [ht.1]
    have ht2 : (1 / 2 : ℝ) ^ 2 ≤ (1 - 4 * t) ^ 2 := by nlinarith [ht.2]
    have hprod : (1 / 16 : ℝ) ^ 2 * (1 / 2) ^ 2 ≤ h₁_poly t := by
      dsimp [h₁_poly]; nlinarith [sq_nonneg t, sq_nonneg (1 - 4 * t)]
    dsimp [F]; nlinarith [sq_nonneg t, sq_nonneg (1 - 4 * t)]
  rw [hsub, hsplit]; linarith

private def c₂ : ℝ :=
  -(∫ x in (3 / 4 : ℝ)..1, h₀_poly (x - 3 / 4) * Real.sin (2 * Real.pi * (1 - x))) / I_bump

private def g3 (x : ℝ) : ℝ := h₀_poly (x - 3 / 4) + c₂ * h₁_poly (x - 3 / 4)
private def g3' (x : ℝ) : ℝ := h₀_poly' (x - 3 / 4) + c₂ * h₁_poly' (x - 3 / 4)
private def g3'' (x : ℝ) : ℝ :=
  g2 (3 / 4) * (768 * (x - 3 / 4) - 96) +
    g2' (3 / 4) * (-16 * (1 - 4 * (x - 3 / 4)) + 32 * (x - 3 / 4)) +
    c₂ * (2 * (1 - 4 * (x - 3 / 4)) ^ 2 - 32 * (x - 3 / 4) * (1 - 4 * (x - 3 / 4)) +
      32 * (x - 3 / 4) ^ 2)

private lemma g3_hasDeriv (x : ℝ) : HasDerivAt g3 (g3' x) x := by
  dsimp [g3, g3', h₀_poly, h₀_poly', h₁_poly, h₁_poly']
  have ht : HasDerivAt (fun s : ℝ ↦ s - 3 / 4) 1 x := (hasDerivAt_id' x).sub_const _
  have htsq : HasDerivAt (fun s : ℝ ↦ (s - 3 / 4) ^ 2) (2 * (x - 3 / 4)) x := by
    have h := ht.pow 2; convert h using 1; norm_num
  have h14a : HasDerivAt (fun s : ℝ ↦ 1 - 4 * (s - 3 / 4)) (-4) x :=
    ((hasDerivAt_const x 1).sub (ht.const_mul 4)).congr_deriv (by ring)
  have h14 : HasDerivAt (fun s : ℝ ↦ (1 - 4 * (s - 3 / 4)) ^ 2)
      (-8 * (1 - 4 * (x - 3 / 4))) x := by have h := h14a.pow 2; convert h using 1; ring
  have h18 : HasDerivAt (fun s : ℝ ↦ 1 + 8 * (s - 3 / 4)) 8 x :=
    ((hasDerivAt_const x 1).add (ht.const_mul 8)).congr_deriv (by ring)
  have hd0 := ((h14.const_mul (g2 (3 / 4))).mul h18).add ((ht.const_mul (g2' (3 / 4))).mul h14)
  exact (hd0.add ((htsq.mul h14).const_mul c₂)).congr_deriv (by ring)

private lemma g3'_hasDeriv (x : ℝ) : HasDerivAt g3' (g3'' x) x := by
  dsimp [g3', g3'', h₀_poly', h₁_poly']
  have ht : HasDerivAt (fun s : ℝ ↦ s - 3 / 4) 1 x := (hasDerivAt_id' x).sub_const _
  have htsq : HasDerivAt (fun s : ℝ ↦ (s - 3 / 4) ^ 2) (2 * (x - 3 / 4)) x := by
    have h := ht.pow 2; convert h using 1; norm_num
  have h14 : HasDerivAt (fun s : ℝ ↦ 1 - 4 * (s - 3 / 4)) (-4) x :=
    ((hasDerivAt_const x 1).sub (ht.const_mul 4)).congr_deriv (by ring)
  have h18 : HasDerivAt (fun s : ℝ ↦ 1 + 8 * (s - 3 / 4)) 8 x :=
    ((hasDerivAt_const x 1).add (ht.const_mul 8)).congr_deriv (by ring)
  have h14sq : HasDerivAt (fun s : ℝ ↦ (1 - 4 * (s - 3 / 4)) ^ 2)
      (-8 * (1 - 4 * (x - 3 / 4))) x := by have h := h14.pow 2; convert h using 1; ring
  have ha := (((h14.const_mul (-8)).mul h18).add (h14sq.const_mul 8)).const_mul (g2 (3 / 4))
  have hb := (h14sq.sub ((ht.const_mul 8).mul h14)).const_mul (g2' (3 / 4))
  have h2t : HasDerivAt (fun s : ℝ ↦ 2 * (s - 3 / 4)) 2 x := (ht.const_mul 2).congr_deriv (by ring)
  have h8t2 : HasDerivAt (fun s : ℝ ↦ 8 * (s - 3 / 4) ^ 2) (16 * (x - 3 / 4)) x :=
    (htsq.const_mul 8).congr_deriv (by ring)
  have hc := ((h2t.mul h14sq).sub (h8t2.mul h14)).const_mul c₂
  exact (ha.add hb |>.add hc).congr_deriv (by ring)

private def pModeX (x : ℝ) : ℝ :=
  if x ≤ 1 / 4 then g0 x else if x ≤ 1 / 2 then g1 x else if x ≤ 3 / 4 then g2 x else g3 x

private def pModeX' (x : ℝ) : ℝ :=
  if x ≤ 1 / 4 then g0' x else if x ≤ 1 / 2 then g1' x else if x ≤ 3 / 4 then g2' x else g3' x

private def stripPiece (r : Fin 4) (x : ℝ) : ℝ :=
  match r with | 0 => g0 x | 1 => g1 x | 2 => g2 x | 3 => g3 x

private lemma g1_at_q : g1 (1 / 4) = g0 (1 / 4) ∧ g1' (1 / 4) = g0' (1 / 4) := by
  dsimp [g1, g1', shiftedHyp, shiftedHyp']; simp [Real.cosh_zero, Real.sinh_zero]

private lemma g2_at_h : g2 (1 / 2) = g1 (1 / 2) ∧ g2' (1 / 2) = g1' (1 / 2) := by
  dsimp [g2, g2', shiftedHyp, shiftedHyp']; simp [Real.cosh_zero, Real.sinh_zero]

private lemma g3_at_tq : g3 (3 / 4) = g2 (3 / 4) ∧ g3' (3 / 4) = g2' (3 / 4) := by
  dsimp [g3, g3', h₀_poly, h₀_poly', h₁_poly, h₁_poly']; constructor <;> ring

private lemma pModeX_hasDeriv (x : ℝ) : HasDerivAt pModeX (pModeX' x) x := by
  have h23 : ∀ t, HasDerivAt (fun s ↦ if s ≤ 3 / 4 then g2 s else g3 s)
      (if t ≤ 3 / 4 then g2' t else g3' t) t :=
    fun t ↦ glued_hasDerivAt g2_hasDeriv g3_hasDeriv g3_at_tq.1.symm g3_at_tq.2.symm t
  have h123 : ∀ t, HasDerivAt
      (fun s ↦ if s ≤ 1 / 2 then g1 s else if s ≤ 3 / 4 then g2 s else g3 s)
      (if t ≤ 1 / 2 then g1' t else if t ≤ 3 / 4 then g2' t else g3' t) t :=
    fun t ↦ glued_hasDerivAt g1_hasDeriv h23
      (by simp only [show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num, ↓reduceIte]; exact g2_at_h.1.symm)
      (by simp only [show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num, ↓reduceIte]; exact g2_at_h.2.symm) t
  exact glued_hasDerivAt g0_hasDeriv h123
    (by simp only [show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte]; exact g1_at_q.1.symm)
    (by simp only [show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte]; exact g1_at_q.2.symm) x

private lemma pModeX_contDiff1 : ContDiff ℝ 1 pModeX := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (pModeX_hasDeriv x).differentiableAt, ?_⟩
  rw [show deriv pModeX = pModeX' from funext fun x ↦ (pModeX_hasDeriv x).deriv]
  have h0c : Continuous g0' := continuous_iff_continuousAt.2 fun t ↦ (g0'_hasDeriv t).continuousAt
  have h1c : Continuous g1' := continuous_iff_continuousAt.2 fun t ↦ (g1'_hasDeriv t).continuousAt
  have h2c : Continuous g2' := continuous_iff_continuousAt.2 fun t ↦ (g2'_hasDeriv t).continuousAt
  have h3c : Continuous g3' := continuous_iff_continuousAt.2 fun t ↦ (g3'_hasDeriv t).continuousAt
  exact glued_continuous h0c (glued_continuous h1c (glued_continuous h2c h3c g3_at_tq.2.symm)
    (by simp only [show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num, ↓reduceIte]; exact g2_at_h.2.symm))
    (by simp only [show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte]; exact g1_at_q.2.symm)

private lemma pModeX_zero_endpoints : pModeX 0 = 0 ∧ pModeX 1 = 0 := by
  constructor
  · dsimp [pModeX]
    split_ifs <;> first | (dsimp [g0]; simp [Real.sinh_zero, Real.sin_zero]) | (exfalso; linarith)
  · dsimp [pModeX]
    split_ifs <;> first | (exfalso; linarith) | (dsimp [g3, h₀_poly, h₁_poly]; ring)

private def pFun (x : Domain2D) : ℝ := pModeX (x 0) * Real.sin (Real.pi * x 1)

private lemma pFun_contDiff1 : ContDiff ℝ 1 pFun :=
  (pModeX_contDiff1.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := (1 : ℕ∞)))).mul
    ((Real.contDiff_sin (n := (1 : ℕ∞))).comp
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := (1 : ℕ∞)))))

private lemma pRaw_exists :
    ∃ u : TauCeti.W1p volume unitSquare 2,
      TauCeti.W1p.value u =ᵐ[volume.restrict unitSquare] pFun ∧
      TauCeti.W1p.gradient u =ᵐ[volume.restrict unitSquare] _root_.gradient pFun :=
  TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := unitSquare) (p := 2)
    isOpen_univ pFun_contDiff1.contDiffOn isCompact_unitSquareClosure
    unitSquare_subset_unitSquareClosure (Set.subset_univ _)

private def pH10 : H10 unitSquare :=
  ⟨pRaw_exists.choose, TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp)
    (isCompact_closedBall (0 : Domain2D) 2 |>.isBounded.subset
      (unitSquare_subset_unitSquareClosure.trans unitSquareClosure_subset_closedBall))
    pFun_contDiff1.continuous.continuousOn
    (fun x hx ↦ by
      have hcl' : 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := (mem_unitSquareClosure_iff x).mp
        (closure_minimal unitSquare_subset_unitSquareClosure
          isCompact_unitSquareClosure.isClosed hx.1)
      have hno : x ∉ (unitSquare : Set Domain2D) :=
        fun h ↦ hx.2 (mem_interior_iff_mem_nhds.mpr (unitSquare.isOpen.mem_nhds h))
      have hcase : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1 := by
        by_contra hnot; push Not at hnot
        exact hno ((mem_unitSquare_iff x).mpr ⟨lt_of_le_of_ne hcl'.1 (Ne.symm hnot.1),
          lt_of_le_of_ne hcl'.2.1 hnot.2.1, lt_of_le_of_ne hcl'.2.2.1 (Ne.symm hnot.2.2.1),
          lt_of_le_of_ne hcl'.2.2.2 hnot.2.2.2⟩)
      rcases hcase with h | h | h | h <;>
        simp [pFun, h, pModeX_zero_endpoints.1, pModeX_zero_endpoints.2])
    pRaw_exists.choose_spec.1⟩

private lemma int_g0_sin2pi :
    (∫ x in (0 : ℝ)..(1 / 4), g0 x * Real.sin (2 * Real.pi * x)) = 0 := by
  let F : ℝ → ℝ := fun x ↦
    A_g / (5 * Real.pi) * (Real.cosh (Real.pi * x) * Real.sin (2 * Real.pi * x) -
      2 * (Real.sinh (Real.pi * x) * Real.cos (2 * Real.pi * x))) +
    (1 / (5 * Real.pi ^ 2)) * (x / 2 - Real.sin (4 * Real.pi * x) / (8 * Real.pi))
  have hd : ∀ x, HasDerivAt F (g0 x * Real.sin (2 * Real.pi * x)) x := fun x ↦ by
    dsimp [F]
    have hsh := (Real.hasDerivAt_sinh (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
    have hch := (Real.hasDerivAt_cosh (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
    have hs2 := (Real.hasDerivAt_sin (2 * Real.pi * x)).comp x
      ((hasDerivAt_id x).const_mul (2 * Real.pi))
    have hc2 := (Real.hasDerivAt_cos (2 * Real.pi * x)).comp x
      ((hasDerivAt_id x).const_mul (2 * Real.pi))
    have hs4 := (Real.hasDerivAt_sin (4 * Real.pi * x)).comp x
      ((hasDerivAt_id x).const_mul (4 * Real.pi))
    have ha := ((hch.mul hs2).sub ((hsh.mul hc2).const_mul 2)).const_mul (A_g / (5 * Real.pi))
    have hb := (((hasDerivAt_id x).div_const 2).sub (hs4.div_const (8 * Real.pi))).const_mul
      (1 / (5 * Real.pi ^ 2))
    refine (ha.add hb).congr_deriv ?_
    have hcos : Real.cos (4 * Real.pi * x) = 1 - 2 * Real.sin (2 * Real.pi * x) ^ 2 := by
      rw [show 4 * Real.pi * x = 2 * (2 * Real.pi * x) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * x)]
    rw [show Real.cos (4 * Real.pi * x) = 1 - 2 * Real.sin (2 * Real.pi * x) ^ 2 from hcos]
    dsimp [g0]; field_simp [Real.pi_ne_zero]; ring
  have hcont : Continuous (fun x ↦ g0 x * Real.sin (2 * Real.pi * x)) := by dsimp [g0]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (hcont.intervalIntegrable 0 (1 / 4))]
  dsimp [F, A_g]
  rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
    show 4 * Real.pi * (1 / 4 : ℝ) = Real.pi by ring,
    show Real.pi * (0 : ℝ) = 0 by ring, show 2 * Real.pi * (0 : ℝ) = 0 by ring,
    show 4 * Real.pi * (0 : ℝ) = 0 by ring,
    Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi, Real.sin_zero, Real.sinh_zero]
  have hcpos : Real.cosh (Real.pi / 4) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [Real.pi_ne_zero, hcpos]; ring

private lemma int_shifted_hyp_eq_zero (a b α u₀ u₀' : ℝ) (hab : b - a = 1 / 4)
    (hα : α = -(u₀ * Real.sinh (Real.pi / 4) / Real.pi +
      (u₀' / Real.pi) * (Real.cosh (Real.pi / 4) - 1) / Real.pi) / D_strip) :
    (∫ x in a..b, shiftedHyp a α u₀ u₀' x) = 0 := by
  let F : ℝ → ℝ := fun x ↦
    α / Real.pi ^ 2 * x + (u₀ - α / Real.pi ^ 2) / Real.pi * Real.sinh (Real.pi * (x - a)) +
      (u₀' / Real.pi ^ 2) * Real.cosh (Real.pi * (x - a))
  have hd : ∀ x, HasDerivAt F (shiftedHyp a α u₀ u₀' x) x := fun x ↦ by
    dsimp [F]
    have hl : HasDerivAt (fun t : ℝ ↦ Real.pi * (t - a)) Real.pi x :=
      ((hasDerivAt_id' x).sub_const a).const_mul Real.pi |>.congr_deriv (by ring)
    have h1 := (hasDerivAt_id' x).const_mul (α / Real.pi ^ 2)
    have h2 := ((Real.hasDerivAt_sinh (Real.pi * (x - a))).comp x hl).const_mul
      ((u₀ - α / Real.pi ^ 2) / Real.pi)
    have h3 := ((Real.hasDerivAt_cosh (Real.pi * (x - a))).comp x hl).const_mul (u₀' / Real.pi ^ 2)
    exact (h1.add h2 |>.add h3).congr_deriv (by dsimp [shiftedHyp]; field_simp [Real.pi_ne_zero])
  have hcont : Continuous (shiftedHyp a α u₀ u₀') := by unfold shiftedHyp; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (hcont.intervalIntegrable a b)]
  dsimp only [F]
  rw [sub_self, mul_zero, Real.sinh_zero, Real.cosh_zero, show b - a = 1 / 4 from hab]
  have hαd : α * (1 / (4 * Real.pi ^ 2) - Real.sinh (Real.pi / 4) / Real.pi ^ 3) =
      -(u₀ * Real.sinh (Real.pi / 4) / Real.pi +
        (u₀' / Real.pi) * (Real.cosh (Real.pi / 4) - 1) / Real.pi) := by
    rw [hα]; exact div_mul_cancel₀ _ D_strip_neg.ne
  have hnum : (α / Real.pi ^ 2 * b +
    (u₀ - α / Real.pi ^ 2) / Real.pi * Real.sinh (Real.pi * (1 / 4)) +
        u₀' / Real.pi ^ 2 * Real.cosh (Real.pi * (1 / 4))) -
      (α / Real.pi ^ 2 * a + (u₀ - α / Real.pi ^ 2) / Real.pi * 0 + u₀' / Real.pi ^ 2 * 1) =
      α * (1 / (4 * Real.pi ^ 2) - Real.sinh (Real.pi / 4) / Real.pi ^ 3) +
        (u₀ * Real.sinh (Real.pi / 4) / Real.pi +
          (u₀' / Real.pi) * (Real.cosh (Real.pi / 4) - 1) / Real.pi) := by
    have hb : b = a + 1 / 4 := by linarith
    rw [hb, show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring]; field_simp [Real.pi_ne_zero]; ring
  rw [hnum, hαd, neg_add_cancel]

private lemma int_g1_eq_zero : (∫ x in (1 / 4 : ℝ)..(1 / 2), g1 x) = 0 :=
  int_shifted_hyp_eq_zero (1 / 4) (1 / 2) α₁ (g0 (1 / 4)) (g0' (1 / 4)) (by norm_num) rfl

private lemma int_g2_eq_zero : (∫ x in (1 / 2 : ℝ)..(3 / 4), g2 x) = 0 :=
  int_shifted_hyp_eq_zero (1 / 2) (3 / 4) α₂ (g1 (1 / 2)) (g1' (1 / 2)) (by norm_num) rfl

private lemma int_g3_sin2pi :
    (∫ x in (3 / 4 : ℝ)..1, g3 x * Real.sin (2 * Real.pi * (1 - x))) = 0 := by
  have hi0 : IntervalIntegrable (fun x ↦ h₀_poly (x - 3 / 4) * Real.sin (2 * Real.pi * (1 - x)))
      volume (3 / 4) 1 := (by dsimp [h₀_poly]; fun_prop : Continuous _).intervalIntegrable _ _
  have hi1 : IntervalIntegrable
      (fun x ↦ c₂ * (h₁_poly (x - 3 / 4) * Real.sin (2 * Real.pi * (1 - x)))) volume (3 / 4) 1 :=
    (by dsimp [h₁_poly]; fun_prop : Continuous _).intervalIntegrable _ _
  have hsp : (∫ x in (3 / 4 : ℝ)..1, g3 x * Real.sin (2 * Real.pi * (1 - x))) =
      (∫ x in (3 / 4 : ℝ)..1, h₀_poly (x - 3 / 4) * Real.sin (2 * Real.pi * (1 - x))) +
        c₂ * I_bump := by
    dsimp [I_bump]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi0 hi1]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_; dsimp [g3]; ring
  have hc2 : c₂ * I_bump = -(∫ x in (3 / 4 : ℝ)..1,
      h₀_poly (x - 3 / 4) * Real.sin (2 * Real.pi * (1 - x))) := by
    dsimp [c₂]; exact div_mul_cancel₀ _ I_bump_pos.ne'
  rw [hsp, hc2]; ring

private lemma pModeX_eq_on_strip (r : Fin 4) {x : ℝ} (hx : x ∈ Ioo (stripLeft r) (stripRight r)) :
    pModeX x = stripPiece r x := by
  rw [stripLeft_def, stripRight_def] at hx
  fin_cases r <;> norm_num at hx <;>
    dsimp [pModeX, stripPiece] <;> split_ifs <;> first | rfl | linarith

private def cIdx (r : Fin 4) : Fin stripG.numCoarse :=
  Fin.cast (show 4 = stripG.numCoarse from rfl) r

private lemma cIdx_surjective : Function.Surjective cIdx := fun i ↦
  ⟨Fin.cast (show stripG.numCoarse = 4 from rfl) i, Fin.ext rfl⟩

private lemma stripG_cell_cIdx (r : Fin 4) : stripG.cell (cIdx r) = stripCell r := by
  fin_cases r <;> rfl

private lemma stripScaled_numModes (t : ℝ) (ht : 0 < t) (i : Fin stripG.numCoarse) :
    (stripScaledSystem t ht).numModes i = 1 := by
  obtain ⟨r, rfl⟩ := cIdx_surjective i; exact stripScaledSystem_numModes t ht r

private def stripModeIdx (t : ℝ) (ht : 0 < t) (i : Fin stripG.numCoarse) :
    Fin ((stripScaledSystem t ht).numModes i) :=
  ⟨0, by rw [stripScaled_numModes t ht i]; exact zero_lt_one⟩

private lemma fin_numModes_eq_zero {t : ℝ} {ht : 0 < t} {i : Fin stripG.numCoarse}
    (j : Fin ((stripScaledSystem t ht).numModes i)) : j = stripModeIdx t ht i := by
  ext; exact Nat.lt_one_iff.mp ((stripScaled_numModes t ht i) ▸ j.isLt)

private lemma stripScaled_eigenfunL2_ae (t : ℝ) (ht : 0 < t) (r : Fin 4) :
    ((stripScaledSystem t ht).eigenfunL2 (cIdx r) (stripModeIdx t ht (cIdx r)) : Domain2D → ℝ)
      =ᵐ[volume.restrict (stripG.cell (cIdx r))] fun x ↦ t * stripPhiFun r x := by
  have h1 := (stripScaledSystem t ht).coeFn_eigenfunL2_restrict (cIdx r)
    (stripModeIdx t ht (cIdx r))
  have he : TauCeti.W1p.value ((stripScaledSystem t ht).eigenfun (cIdx r)
      (stripModeIdx t ht (cIdx r))) =ᵐ[volume.restrict (stripG.cell (cIdx r))]
      fun x ↦ t * stripPhiFun r x := by
    have hsm : (stripScaledSystem t ht).eigenfun r (stripModeIdx t ht (cIdx r)) =
        t • stripRes r := stripScaledSystem_eigenfun t ht r _
    have hm : TauCeti.W1p.value (t • stripRes r) =ᵐ[volume.restrict (stripCell r)]
        fun x ↦ t * TauCeti.W1p.value (stripRes r) x := by
      rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]; exact Lp.coeFn_smul t _
    have hval : TauCeti.W1p.value (t • stripRes r) =ᵐ[volume.restrict (stripCell r)]
        fun x ↦ t * stripPhiFun r x := by
      filter_upwards [hm, stripRes_value_ae r] with x hx1 hx2; rw [hx1, hx2]
    change TauCeti.W1p.value ((stripScaledSystem t ht).eigenfun r (stripModeIdx t ht (cIdx r)))
      =ᵐ[volume.restrict (stripCell r)] fun x ↦ t * stripPhiFun r x
    rw [hsm]; exact hval
  exact h1.trans he

private def pH10PDE : H10 stripPDE.Omega :=
  ⟨(pH10 : TauCeti.W1p volume unitSquare 2), SetLike.coe_mem pH10⟩

private lemma pH10PDE_mem_auxKernel :
    pH10PDE ∈ (stripScaledSystem 1 zero_lt_one).auxKernel := by
  let S₁ := stripScaledSystem 1 zero_lt_one
  rw [S₁.mem_auxKernel_iff, S₁.globalProj_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨r, rfl⟩ := cIdx_surjective i
  rw [S₁.localProj_def (cIdx r) _]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj : j = stripModeIdx 1 zero_lt_one (cIdx r) := fin_numModes_eq_zero j; subst hj
  have hloc : S₁.localSBilin (cIdx r)
      (TauCeti.W1p.value (pH10PDE : TauCeti.W1p volume stripPDE.Omega 2))
      (S₁.eigenfunL2 (cIdx r) (stripModeIdx 1 zero_lt_one (cIdx r))) = 0 := by
    rw [S₁.localSBilin_def (cIdx r) _ _]
    have hval : TauCeti.W1p.value (pH10PDE : TauCeti.W1p volume stripPDE.Omega 2)
        =ᵐ[volume.restrict (stripG.cell (cIdx r))] pFun :=
      ae_restrict_of_ae_restrict_of_subset (stripG.hcell_le (cIdx r)) pRaw_exists.choose_spec.1
    have heq : (∫ x in stripG.cell (cIdx r), (stripG.meshSize ^ (-2 : ℝ) * stripPDE.kappa x *
        ‖stripPDE.beta x‖ ^ 2) *
          TauCeti.W1p.value (pH10PDE : TauCeti.W1p volume stripPDE.Omega 2) x *
          (S₁.eigenfunL2 (cIdx r) (stripModeIdx 1 zero_lt_one (cIdx r)) : Domain2D → ℝ) x) =
        16 * ∫ x in (stripCell r : Set Domain2D), pFun x * stripPhiFun r x := by
      have h1 : (∫ x in stripG.cell (cIdx r), (stripG.meshSize ^ (-2 : ℝ) * stripPDE.kappa x *
          ‖stripPDE.beta x‖ ^ 2) *
            TauCeti.W1p.value (pH10PDE : TauCeti.W1p volume stripPDE.Omega 2) x *
            (S₁.eigenfunL2 (cIdx r) (stripModeIdx 1 zero_lt_one (cIdx r)) : Domain2D → ℝ) x) =
          16 * ∫ x in stripG.cell (cIdx r), pFun x * stripPhiFun r x := by
        rw [← integral_const_mul]; refine integral_congr_ae ?_
        filter_upwards [hval, stripScaled_eigenfunL2_ae 1 zero_lt_one r] with x h1 h2
        change (1 / 4 : ℝ) ^ (-2 : ℝ) * 1 * ‖unitE0‖ ^ 2 * _ * _ = _
        rw [h1, h2, one_mul, norm_unitE0, show (1 / 4 : ℝ) ^ (-2 : ℝ) = 16 by norm_num]; ring
      rw [h1, stripG_cell_cIdx r]
    rw [heq]
    have hi : IntegrableOn (fun x : Domain2D ↦ pFun x * stripPhiFun r x)
        {x : Domain2D | x 0 ∈ Ioo (stripLeft r) (stripRight r) ∧ x 1 ∈ Ioo (0 : ℝ) 1} volume :=
      ((pFun_contDiff1.continuous.mul
        (stripPhiFun_contDiff r).continuous).continuousOn.integrableOn_compact
        isCompact_unitSquareClosure).mono_set
        (Set.Subset.trans (stripCell_le_unitSquare r) unitSquare_subset_unitSquareClosure)
    change 16 * ∫ x in {x : Domain2D |
        x 0 ∈ Ioo (stripLeft r) (stripRight r) ∧ x 1 ∈ Ioo (0 : ℝ) 1},
      pFun x * stripPhiFun r x = 0
    rw [setIntegral_rect_eq_iterated_symm _ _ hi]
    have hinner : ∀ y ∈ Ioo (0 : ℝ) 1,
        (∫ x₀ in Ioo (stripLeft r) (stripRight r),
          pFun (pairEquiv2D (x₀, y)) * stripPhiFun r (pairEquiv2D (x₀, y))) = 0 := fun y _ ↦ by
      have hle : stripLeft r ≤ stripRight r := by rw [stripLeft_def, stripRight_def]; linarith
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hle]
      have hcon : (∫ x₀ in stripLeft r..stripRight r,
          pFun (pairEquiv2D (x₀, y)) * stripPhiFun r (pairEquiv2D (x₀, y))) =
          Real.sin (Real.pi * y) ^ 2 * ∫ x₀ in stripLeft r..stripRight r,
            pModeX x₀ * stripModeXIdeal r x₀ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_Ioo_of_le hle fun x₀ hm ↦ ?_
        have hcc : x₀ ∈ Icc (stripLeft r) (stripRight r) := ⟨hm.1.le, hm.2.le⟩
        rw [pFun, pairEquiv2D_apply_zero, pairEquiv2D_apply_one,
          show stripPhiFun r (pairEquiv2D (x₀, y)) =
            stripModeXIdeal r x₀ * Real.sin (Real.pi * y) from by
            simpa [pairEquiv2D_apply_zero, pairEquiv2D_apply_one] using
              stripPhiFun_eq_ideal_on_Icc r hcc y]
        ring
      have hint_x : (∫ x₀ in stripLeft r..stripRight r, pModeX x₀ * stripModeXIdeal r x₀) = 0 := by
        have hcon2 : (∫ x₀ in stripLeft r..stripRight r, pModeX x₀ * stripModeXIdeal r x₀) =
            ∫ x₀ in stripLeft r..stripRight r, stripPiece r x₀ * stripModeXIdeal r x₀ :=
          intervalIntegral.integral_congr_Ioo_of_le hle fun x₀ hm ↦ by rw [pModeX_eq_on_strip r hm]
        rw [hcon2, stripLeft_def, stripRight_def]
        simp_rw [stripModeXIdeal_def]
        fin_cases r <;> dsimp [stripPiece] <;> norm_num
        · exact int_g0_sin2pi
        · simpa only [mul_one] using int_g1_eq_zero
        · simpa only [mul_one] using int_g2_eq_zero
        · exact int_g3_sin2pi
      rw [hcon, hint_x, mul_zero]
    rw [setIntegral_eq_zero_of_forall_eq_zero hinner, mul_zero]
  rw [hloc, zero_div, zero_smul]

private def pRhsX (x : ℝ) : ℝ :=
  if x ≤ 1 / 4 then Real.sin (2 * Real.pi * x)
  else if x ≤ 1 / 2 then α₁ else if x ≤ 3 / 4 then α₂ else -g3'' x + Real.pi ^ 2 * g3 x

private def pRhsFun (x : Domain2D) : ℝ := pRhsX (x 0) * Real.sin (Real.pi * x 1)

private lemma pFun_grad_coords (x : Domain2D) :
    _root_.gradient pFun x 0 = pModeX' (x 0) * Real.sin (Real.pi * x 1) ∧
    _root_.gradient pFun x 1 = pModeX (x 0) * (Real.pi * Real.cos (Real.pi * x 1)) := by
  have hc0 := hasDerivAt_coord0 pFun_contDiff1 (x 1) (x 0)
  have hc1 := hasDerivAt_coord1 pFun_contDiff1 (x 0) (x 1)
  have he0 : (fun t ↦ pFun (pairEquiv2D (t, x 1))) = fun t ↦ pModeX t * Real.sin (Real.pi * x 1) :=
    funext fun t ↦ by simp [pFun, pairEquiv2D_apply_zero, pairEquiv2D_apply_one]
  have he1 : (fun t ↦ pFun (pairEquiv2D (x 0, t))) =
      fun t ↦ pModeX (x 0) * Real.sin (Real.pi * t) :=
    funext fun t ↦ by simp [pFun, pairEquiv2D_apply_zero, pairEquiv2D_apply_one]
  rw [he0] at hc0; rw [he1] at hc1
  have hpx : pairEquiv2D (x 0, x 1) = x := by
    ext k; fin_cases k <;> simp [pairEquiv2D_apply_zero, pairEquiv2D_apply_one]
  rw [hpx] at hc0 hc1
  have h1d : HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi * y))
      (Real.pi * Real.cos (Real.pi * x 1)) (x 1) :=
    ((Real.hasDerivAt_sin (Real.pi * x 1)).comp (x 1)
      ((hasDerivAt_id (x 1)).const_mul Real.pi)).congr_deriv (by ring)
  exact ⟨hc0.unique ((pModeX_hasDeriv (x 0)).mul_const _), hc1.unique (h1d.const_mul _)⟩

private lemma pRhsFun_memLp :
    MemLp pRhsFun 2 (volume.restrict (unitSquare : Set Domain2D)) := by
  have h0m : Measurable (fun x : Domain2D ↦ x 0) := (PiLp.continuous_apply 2 _ 0).measurable
  have h1c : Continuous (fun x : Domain2D ↦ x 1) := PiLp.continuous_apply 2 _ 1
  have hm_x : Measurable pRhsX := by
    unfold pRhsX
    refine Measurable.ite (measurableSet_le measurable_id measurable_const)
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable ?_
    refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
    refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
    exact (by unfold g3'' g3 h₀_poly h₁_poly; fun_prop : Continuous _).measurable
  have hm : Measurable pRhsFun :=
    (hm_x.comp h0m).mul ((Real.continuous_sin.comp (continuous_const.mul h1c)).measurable)
  let M : ℝ := 1 + |α₁| + |α₂| + 360 * (|g2 (3 / 4)| + |g2' (3 / 4)| + |c₂| + 1)
  have hfin : IsFiniteMeasure (volume.restrict (unitSquare : Set Domain2D)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono (unitSquare_subset_unitSquareClosure.trans
          unitSquareClosure_subset_closedBall)).trans_lt
          (isCompact_closedBall (0 : Domain2D) 2).measure_lt_top⟩
  refine MemLp.of_bound hm.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem unitSquare.isOpen.measurableSet] with x hx
  rw [mem_unitSquare_iff] at hx
  have hrx : |pRhsX (x 0)| ≤ M := by
    dsimp [pRhsX, M]; split_ifs with hq hh h3q
    · have := Real.abs_sin_le_one (2 * Real.pi * x 0)
      linarith [abs_nonneg α₁, abs_nonneg α₂, abs_nonneg (g2 (3 / 4)),
        abs_nonneg (g2' (3 / 4)), abs_nonneg c₂]
    · linarith [abs_nonneg α₂, abs_nonneg (g2 (3 / 4)), abs_nonneg (g2' (3 / 4)), abs_nonneg c₂]
    · linarith [abs_nonneg α₁, abs_nonneg (g2 (3 / 4)), abs_nonneg (g2' (3 / 4)), abs_nonneg c₂]
    · have h3q' : 3 / 4 < x 0 := lt_of_not_ge h3q
      have h01 : 0 ≤ x 0 - 3 / 4 ∧ x 0 - 3 / 4 ≤ 1 / 4 := ⟨by linarith, by linarith [hx.2.1]⟩
      have h4 : |1 - 4 * (x 0 - 3 / 4)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have ht : |x 0 - 3 / 4| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h4sq : (1 - 4 * (x 0 - 3 / 4)) ^ 2 ≤ 1 := by nlinarith
      have htsq : (x 0 - 3 / 4) ^ 2 ≤ 1 := by nlinarith
      have hg3_bd : |g3 (x 0)| ≤ 10 * (|g2 (3 / 4)| + |g2' (3 / 4)| + |c₂|) := by
        dsimp [g3, h₀_poly, h₁_poly]
        have h18 : |1 + 8 * (x 0 - 3 / 4)| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
        have h4abs : |(1 - 4 * (x 0 - 3 / 4)) ^ 2| = (1 - 4 * (x 0 - 3 / 4)) ^ 2 :=
          abs_of_nonneg (sq_nonneg _)
        have htabs : |(x 0 - 3 / 4) ^ 2| = (x 0 - 3 / 4) ^ 2 := abs_of_nonneg (sq_nonneg _)
        have hb1 : |g2 (3 / 4) * (1 - 4 * (x 0 - 3 / 4)) ^ 2 * (1 + 8 * (x 0 - 3 / 4))| ≤
            |g2 (3 / 4)| * 1 * 3 := by
          rw [abs_mul, abs_mul, h4abs]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h4sq (abs_nonneg _)) h18
            (abs_nonneg _) (by positivity)
        have hb2 : |g2' (3 / 4) * (x 0 - 3 / 4) * (1 - 4 * (x 0 - 3 / 4)) ^ 2| ≤
            |g2' (3 / 4)| * 1 * 1 := by
          rw [abs_mul, abs_mul, h4abs]
          exact mul_le_mul (mul_le_mul_of_nonneg_left ht (abs_nonneg _)) h4sq
            (sq_nonneg _) (by positivity)
        have hb3 : |c₂ * ((x 0 - 3 / 4) ^ 2 * (1 - 4 * (x 0 - 3 / 4)) ^ 2)| ≤ |c₂| * (1 * 1) := by
          rw [abs_mul, abs_mul, htabs, h4abs]
          exact mul_le_mul_of_nonneg_left (mul_le_mul htsq h4sq (sq_nonneg _) zero_le_one)
            (abs_nonneg _)
        have hb4 := abs_nonneg (g2 (3 / 4))
        have hb5 := abs_nonneg (g2' (3 / 4))
        have hb6 := abs_nonneg c₂
        exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hb1 hb2))
          hb3).trans (by linarith))
      have hg3''_bd : |g3'' (x 0)| ≤ 200 * (|g2 (3 / 4)| + |g2' (3 / 4)| + |c₂|) := by
        dsimp [g3'']
        have hb1 : |g2 (3 / 4) * (768 * (x 0 - 3 / 4) - 96)| ≤ |g2 (3 / 4)| * 144 := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
        have hb2 : |g2' (3 / 4) * (-16 * (1 - 4 * (x 0 - 3 / 4)) + 32 * (x 0 - 3 / 4))| ≤
            |g2' (3 / 4)| * 48 := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
        have hb3 : |c₂ * (2 * (1 - 4 * (x 0 - 3 / 4)) ^ 2 -
            32 * (x 0 - 3 / 4) * (1 - 4 * (x 0 - 3 / 4)) + 32 * (x 0 - 3 / 4) ^ 2)| ≤
            |c₂| * 66 := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (abs_nonneg _)
        have hb4 := abs_nonneg (g2 (3 / 4))
        have hb5 := abs_nonneg (g2' (3 / 4))
        have hb6 := abs_nonneg c₂
        exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hb1 hb2))
          hb3).trans (by linarith))
      have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_le_four]
      have hbd2 : |-g3'' (x 0) + Real.pi ^ 2 * g3 (x 0)| ≤
          |g3'' (x 0)| + Real.pi ^ 2 * |g3 (x 0)| := by
        refine (abs_add_le (-g3'' (x 0)) (Real.pi ^ 2 * g3 (x 0))).trans_eq ?_
        rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg Real.pi)]
      have hm_nn : 0 ≤ |g2 (3 / 4)| + |g2' (3 / 4)| + |c₂| := by positivity
      have h16 := mul_le_mul hpi2 hg3_bd (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 16)
      linarith [abs_nonneg α₁, abs_nonneg α₂]
  rw [Real.norm_eq_abs, pRhsFun, abs_mul]
  exact (mul_le_mul hrx (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq (mul_one M)

private lemma grad1_pFun_mul_test_eq (χ : 𝓓(unitSquare, ℝ))
    (hcg : Continuous (_root_.gradient pFun))
    (hunit_eq : (unitSquare : Set Domain2D) =
      {x : Domain2D | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1}) :
    (∫ x in (unitSquare : Set Domain2D),
      _root_.gradient pFun x 1 * _root_.gradient (χ : Domain2D → ℝ) x 1) =
      ∫ x in (unitSquare : Set Domain2D), (Real.pi ^ 2 * pFun x) * (χ : Domain2D → ℝ) x := by
  have hi1 : IntegrableOn (fun x : Domain2D ↦
      _root_.gradient pFun x 1 * _root_.gradient (χ : Domain2D → ℝ) x 1)
      {x : Domain2D | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1} volume := by
    rw [← hunit_eq]
    have hc : Continuous fun x : Domain2D ↦
        _root_.gradient pFun x 1 * _root_.gradient (χ : Domain2D → ℝ) x 1 :=
      ((PiLp.continuous_apply 2 _ 1).comp hcg).mul
        ((PiLp.continuous_apply 2 _ 1).comp (continuous_gradient_testFunction χ))
    exact (hc.continuousOn.integrableOn_compact isCompact_unitSquareClosure).mono_set
      unitSquare_subset_unitSquareClosure
  have hiR1 : IntegrableOn (fun x : Domain2D ↦ (Real.pi ^ 2 * pFun x) * (χ : Domain2D → ℝ) x)
      {x : Domain2D | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1} volume := by
    rw [← hunit_eq]
    have hc : Continuous fun x : Domain2D ↦ (Real.pi ^ 2 * pFun x) * (χ : Domain2D → ℝ) x :=
      (continuous_const.mul pFun_contDiff1.continuous).mul χ.contDiff.continuous
    exact (hc.continuousOn.integrableOn_compact isCompact_unitSquareClosure).mono_set
      unitSquare_subset_unitSquareClosure
  rw [hunit_eq, setIntegral_rect_eq_iterated _ _ hi1, setIntegral_rect_eq_iterated _ _ hiR1]
  refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun x₀ _ ↦ ?_
  simp_rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let u : ℝ → ℝ := fun y ↦ pModeX x₀ * (Real.pi * Real.cos (Real.pi * y))
  let u' : ℝ → ℝ := fun y ↦ -(Real.pi ^ 2 * pModeX x₀ * Real.sin (Real.pi * y))
  let v : ℝ → ℝ := fun y ↦ (χ : Domain2D → ℝ) (pairEquiv2D (x₀, y))
  let v' : ℝ → ℝ := fun y ↦ _root_.gradient (χ : Domain2D → ℝ) (pairEquiv2D (x₀, y)) 1
  have hu_d : ∀ y, HasDerivAt u (u' y) y := fun y ↦
    (((Real.hasDerivAt_cos (Real.pi * y)).comp y
      ((hasDerivAt_id y).const_mul Real.pi)).const_mul Real.pi).const_mul (pModeX x₀)
      |>.congr_deriv (by dsimp [u']; ring)
  have hv_d : ∀ y, HasDerivAt v (v' y) y :=
    fun y ↦ hasDerivAt_coord1 (χ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)) x₀ y
  have hvc : Continuous v := χ.contDiff.continuous.comp (continuous_pair_coord1 x₀)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (by dsimp [u]; fun_prop : Continuous u).continuousOn hvc.continuousOn
    (fun y _ ↦ hu_d y) (fun y _ ↦ hv_d y)
    ((by dsimp [u']; fun_prop : Continuous u').intervalIntegrable 0 1)
    (((PiLp.continuous_apply 2 _ 1).comp
      ((continuous_gradient_testFunction χ).comp (continuous_pair_coord1 x₀))).intervalIntegrable
      0 1)
  have hb0 : v 0 = 0 := testFunction_eq_zero_of_notMem χ fun h ↦ by
    rw [mem_unitSquare_iff, pairEquiv2D_apply_one] at h; linarith
  have hb1 : v 1 = 0 := testFunction_eq_zero_of_notMem χ fun h ↦ by
    rw [mem_unitSquare_iff, pairEquiv2D_apply_one] at h; linarith
  have hl_c : (∫ y in (0 : ℝ)..1,
      _root_.gradient pFun (pairEquiv2D (x₀, y)) 1 *
        _root_.gradient (χ : Domain2D → ℝ) (pairEquiv2D (x₀, y)) 1) =
      ∫ y in (0 : ℝ)..1, u y * v' y :=
    intervalIntegral.integral_congr fun y _ ↦ by
      rw [(pFun_grad_coords _).2, pairEquiv2D_apply_zero, pairEquiv2D_apply_one]
  have hr_c : (∫ y in (0 : ℝ)..1, u' y * v y) =
      -(∫ y in (0 : ℝ)..1, (Real.pi ^ 2 * pFun (pairEquiv2D (x₀, y))) * v y) := by
    rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp [u', v, pFun]; rw [pairEquiv2D_apply_zero, pairEquiv2D_apply_one]; ring
  rw [hl_c, hibp]
  change u 1 * v 1 - u 0 * v 0 - ∫ x in (0 : ℝ)..1, u' x * v x = _
  rw [hb0, hb1, mul_zero, mul_zero, sub_self, zero_sub, hr_c, neg_neg]

private lemma grad0_pFun_mul_test_eq (χ : 𝓓(unitSquare, ℝ))
    (hcg : Continuous (_root_.gradient pFun))
    (hi_rhs : IntegrableOn (fun x : Domain2D ↦ pRhsFun x * (χ : Domain2D → ℝ) x)
      (unitSquare : Set Domain2D) volume)
    (hunit_eq : (unitSquare : Set Domain2D) =
      {x : Domain2D | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1}) :
    (∫ x in (unitSquare : Set Domain2D),
      _root_.gradient pFun x 0 * _root_.gradient (χ : Domain2D → ℝ) x 0) =
      ∫ x in (unitSquare : Set Domain2D),
        (pRhsFun x - Real.pi ^ 2 * pFun x) * (χ : Domain2D → ℝ) x := by
  let dF (x : Domain2D) : ℝ := (pRhsFun x - Real.pi ^ 2 * pFun x) * (χ : Domain2D → ℝ) x
  have hiR0 : IntegrableOn dF {x : Domain2D | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1}
      volume := by
    rw [← hunit_eq]
    have hiR1 : IntegrableOn (fun x : Domain2D ↦ (Real.pi ^ 2 * pFun x) * (χ : Domain2D → ℝ) x)
        (unitSquare : Set Domain2D) volume :=
      (((continuous_const.mul pFun_contDiff1.continuous).mul χ.contDiff.continuous).continuousOn
        |>.integrableOn_compact isCompact_unitSquareClosure).mono_set
        unitSquare_subset_unitSquareClosure
    exact (hi_rhs.sub hiR1).congr (Filter.Eventually.of_forall fun _ ↦ by dsimp [dF]; ring)
  have hi0' : IntegrableOn (fun x : Domain2D ↦
      _root_.gradient pFun x 0 * _root_.gradient (χ : Domain2D → ℝ) x 0)
      {x : Domain2D | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1} volume := by
    rw [← hunit_eq]
    have hc : Continuous fun x : Domain2D ↦
        _root_.gradient pFun x 0 * _root_.gradient (χ : Domain2D → ℝ) x 0 :=
      ((PiLp.continuous_apply 2 _ 0).comp hcg).mul
        ((PiLp.continuous_apply 2 _ 0).comp (continuous_gradient_testFunction χ))
    exact (hc.continuousOn.integrableOn_compact isCompact_unitSquareClosure).mono_set
      unitSquare_subset_unitSquareClosure
  rw [hunit_eq, setIntegral_rect_eq_iterated_symm _ _ hi0',
    setIntegral_rect_eq_iterated_symm _ _ hiR0]
  refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun y _ ↦ ?_
  dsimp only [dF]
  simp_rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let v : ℝ → ℝ := fun x₀ ↦ (χ : Domain2D → ℝ) (pairEquiv2D (x₀, y))
  let v' : ℝ → ℝ := fun x₀ ↦ _root_.gradient (χ : Domain2D → ℝ) (pairEquiv2D (x₀, y)) 0
  have hv_d : ∀ x₀, HasDerivAt v (v' x₀) x₀ :=
    fun x₀ ↦ hasDerivAt_coord0 (χ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)) y x₀
  have hv_c : Continuous v := χ.contDiff.continuous.comp (continuous_pair_coord0 y)
  have hv'_c : Continuous v' :=
    (PiLp.continuous_apply 2 _ 0).comp
      ((continuous_gradient_testFunction χ).comp (continuous_pair_coord0 y))
  have hibp_piece : ∀ (a b : ℝ) (_ : a ≤ b) (q q' q'' : ℝ → ℝ),
      (∀ t, HasDerivAt q (q' t) t) → (∀ t, HasDerivAt q' (q'' t) t) → Continuous q'' →
      (∀ t ∈ Ioo a b, pModeX' t = q' t ∧ pRhsX t - Real.pi ^ 2 * pModeX t = -(q'' t)) →
      (∫ t in a..b, _root_.gradient pFun (pairEquiv2D (t, y)) 0 *
        _root_.gradient (χ : Domain2D → ℝ) (pairEquiv2D (t, y)) 0) -
      (∫ t in a..b, (pRhsFun (pairEquiv2D (t, y)) -
        Real.pi ^ 2 * pFun (pairEquiv2D (t, y))) * v t) =
      Real.sin (Real.pi * y) * (q' b * v b - q' a * v a) := by
    intro a b hab q q' q'' _ hq' hq'' hmatch
    have hq'c : Continuous q' := continuous_iff_continuousAt.2 fun t ↦ (hq' t).continuousAt
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := a) (b := b) (hq'c.const_mul (Real.sin (Real.pi * y))).continuousOn
      hv_c.continuousOn (fun t _ ↦ (hq' t).const_mul (Real.sin (Real.pi * y)))
      (fun t _ ↦ hv_d t) ((hq''.const_mul (Real.sin (Real.pi * y))).intervalIntegrable a b)
      (hv'_c.intervalIntegrable a b)
    have hcon1 : (∫ t in a..b, _root_.gradient pFun (pairEquiv2D (t, y)) 0 *
        _root_.gradient (χ : Domain2D → ℝ) (pairEquiv2D (t, y)) 0) =
        ∫ t in a..b, (Real.sin (Real.pi * y) * q' t) * v' t :=
      intervalIntegral.integral_congr_Ioo_of_le hab fun t ht ↦ by
        rw [(pFun_grad_coords _).1, pairEquiv2D_apply_zero, pairEquiv2D_apply_one,
          (hmatch t ht).1]; ring
    have hcon2 : (∫ t in a..b, (Real.sin (Real.pi * y) * q'' t) * v t) =
        -(∫ t in a..b, (pRhsFun (pairEquiv2D (t, y)) -
          Real.pi ^ 2 * pFun (pairEquiv2D (t, y))) * v t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_Ioo_of_le hab fun t ht ↦ ?_
      change Real.sin (Real.pi * y) * q'' t * v t =
        -((pRhsX (pairEquiv2D (t, y) 0) * Real.sin (Real.pi * pairEquiv2D (t, y) 1) -
          Real.pi ^ 2 * (pModeX (pairEquiv2D (t, y) 0) *
            Real.sin (Real.pi * pairEquiv2D (t, y) 1))) * v t)
      rw [pairEquiv2D_apply_zero, pairEquiv2D_apply_one]
      have hq''_eq : q'' t = -(pRhsX t - Real.pi ^ 2 * pModeX t) := by linarith [(hmatch t ht).2]
      rw [hq''_eq]; ring
    rw [hcon1, hibp]
    change (Real.sin (Real.pi * y) * q' b) * v b - (Real.sin (Real.pi * y) * q' a) * v a -
      (∫ x in a..b, (Real.sin (Real.pi * y) * q'' x) * v x) - _ = _
    rw [hcon2]; ring
  have hm0 : ∀ t ∈ Ioo (0 : ℝ) (1 / 4), pModeX' t = g0' t ∧
      pRhsX t - Real.pi ^ 2 * pModeX t = -(Real.pi ^ 2 * g0 t - Real.sin (2 * Real.pi * t)) :=
    fun t ht ↦ by
      dsimp [pModeX', pRhsX, pModeX]
      split_ifs <;> first | exact ⟨rfl, by ring⟩ | (exfalso; linarith [ht.1, ht.2])
  have hm1 : ∀ t ∈ Ioo (1 / 4 : ℝ) (1 / 2), pModeX' t = g1' t ∧
      pRhsX t - Real.pi ^ 2 * pModeX t = -(Real.pi ^ 2 * g1 t - α₁) := fun t ht ↦ by
    dsimp [pModeX', pRhsX, pModeX]
    split_ifs <;> first | exact ⟨rfl, by ring⟩ | (exfalso; linarith [ht.1, ht.2])
  have hm2 : ∀ t ∈ Ioo (1 / 2 : ℝ) (3 / 4), pModeX' t = g2' t ∧
      pRhsX t - Real.pi ^ 2 * pModeX t = -(Real.pi ^ 2 * g2 t - α₂) := fun t ht ↦ by
    dsimp [pModeX', pRhsX, pModeX]
    split_ifs <;> first | exact ⟨rfl, by ring⟩ | (exfalso; linarith [ht.1, ht.2])
  have hm3 : ∀ t ∈ Ioo (3 / 4 : ℝ) 1, pModeX' t = g3' t ∧
      pRhsX t - Real.pi ^ 2 * pModeX t = -g3'' t := fun t ht ↦ by
    dsimp [pModeX', pRhsX, pModeX]
    split_ifs <;> first | exact ⟨rfl, by ring⟩ | (exfalso; linarith [ht.1, ht.2])
  have hp0 := hibp_piece 0 (1 / 4) (by norm_num) g0 g0' _ g0_hasDeriv g0'_hasDeriv
    (by dsimp [g0]; fun_prop) hm0
  have hp1 := hibp_piece (1 / 4) (1 / 2) (by norm_num) g1 g1' _ g1_hasDeriv g1'_hasDeriv
    (by dsimp [g1, shiftedHyp]; fun_prop) hm1
  have hp2 := hibp_piece (1 / 2) (3 / 4) (by norm_num) g2 g2' _ g2_hasDeriv g2'_hasDeriv
    (by dsimp [g2, shiftedHyp]; fun_prop) hm2
  have hp3 := hibp_piece (3 / 4) 1 (by norm_num) g3 g3' g3'' g3_hasDeriv g3'_hasDeriv
    (by unfold g3''; fun_prop) hm3
  let F0 : ℝ → ℝ := fun t ↦ _root_.gradient pFun (pairEquiv2D (t, y)) 0 *
    _root_.gradient (χ : Domain2D → ℝ) (pairEquiv2D (t, y)) 0
  let F1 : ℝ → ℝ :=
    fun t ↦ (pRhsFun (pairEquiv2D (t, y)) - Real.pi ^ 2 * pFun (pairEquiv2D (t, y))) * v t
  have hl_int : ∀ a b : ℝ, IntervalIntegrable F0 volume a b := fun a b ↦
    (((PiLp.continuous_apply 2 _ 0).comp hcg).comp (continuous_pair_coord0 y) |>.mul
      hv'_c).intervalIntegrable a b
  have hr_piece : ∀ (a b : ℝ) (_ : a ≤ b) (q'' : ℝ → ℝ), Continuous q'' →
      (∀ t ∈ Ioo a b, pRhsX t - Real.pi ^ 2 * pModeX t = -(q'' t)) →
      IntervalIntegrable F1 volume a b := by
    intro a b hab q'' hq'' hmatch
    have hc : Continuous fun t ↦ -q'' t * Real.sin (Real.pi * y) * v t :=
      (hq''.neg.mul continuous_const).mul hv_c
    refine (hc.intervalIntegrable a b).congr_ae ?_
    rw [Set.uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    change -q'' t * Real.sin (Real.pi * y) * v t =
      (pRhsX (pairEquiv2D (t, y) 0) * Real.sin (Real.pi * pairEquiv2D (t, y) 1) -
        Real.pi ^ 2 * (pModeX (pairEquiv2D (t, y) 0) *
          Real.sin (Real.pi * pairEquiv2D (t, y) 1))) * v t
    rw [pairEquiv2D_apply_zero, pairEquiv2D_apply_one, ← hmatch t ht]; ring
  have hr_01 := hr_piece 0 (1 / 4) (by norm_num) _ (by dsimp [g0]; fun_prop) fun t ht ↦ (hm0 t ht).2
  have hr_12 := hr_piece (1 / 4) (1 / 2) (by norm_num) _
    (by dsimp [g1, shiftedHyp]; fun_prop) fun t ht ↦ (hm1 t ht).2
  have hr_23 := hr_piece (1 / 2) (3 / 4) (by norm_num) _
    (by dsimp [g2, shiftedHyp]; fun_prop) fun t ht ↦ (hm2 t ht).2
  have hr_34 := hr_piece (3 / 4) 1 (by norm_num) g3'' (by unfold g3''; fun_prop)
    fun t ht ↦ (hm3 t ht).2
  have hl_sp : (∫ t in (0 : ℝ)..1, F0 t) = (∫ t in (0 : ℝ)..(1 / 4), F0 t) +
      (∫ t in (1 / 4 : ℝ)..(1 / 2), F0 t) + (∫ t in (1 / 2 : ℝ)..(3 / 4), F0 t) +
      (∫ t in (3 / 4 : ℝ)..1, F0 t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hl_int 0 (1 / 4))
      (hl_int (1 / 4) (1 / 2))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hl_int 0 (1 / 2))
      (hl_int (1 / 2) (3 / 4))
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hl_int 0 (3 / 4))
      (hl_int (3 / 4) 1)
    linarith
  have hr_sp : (∫ t in (0 : ℝ)..1, F1 t) = (∫ t in (0 : ℝ)..(1 / 4), F1 t) +
      (∫ t in (1 / 4 : ℝ)..(1 / 2), F1 t) + (∫ t in (1 / 2 : ℝ)..(3 / 4), F1 t) +
      (∫ t in (3 / 4 : ℝ)..1, F1 t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals hr_01 hr_12
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hr_01.trans hr_12) hr_23
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      ((hr_01.trans hr_12).trans hr_23) hr_34
    linarith
  have hv0 : v 0 = 0 := testFunction_eq_zero_of_notMem χ fun h ↦ by
    rw [mem_unitSquare_iff, pairEquiv2D_apply_zero] at h; linarith
  have hv1 : v 1 = 0 := testFunction_eq_zero_of_notMem χ fun h ↦ by
    rw [mem_unitSquare_iff, pairEquiv2D_apply_zero] at h; linarith
  refine sub_eq_zero.mp ?_
  change (∫ t in (0 : ℝ)..1, F0 t) - (∫ t in (0 : ℝ)..1, F1 t) = 0
  rw [hl_sp, hr_sp]
  have hsum : ((∫ t in (0 : ℝ)..(1 / 4), F0 t) + (∫ t in (1 / 4 : ℝ)..(1 / 2), F0 t) +
        (∫ t in (1 / 2 : ℝ)..(3 / 4), F0 t) + (∫ t in (3 / 4 : ℝ)..1, F0 t)) -
      ((∫ t in (0 : ℝ)..(1 / 4), F1 t) + (∫ t in (1 / 4 : ℝ)..(1 / 2), F1 t) +
        (∫ t in (1 / 2 : ℝ)..(3 / 4), F1 t) + (∫ t in (3 / 4 : ℝ)..1, F1 t)) =
      Real.sin (Real.pi * y) * (g0' (1 / 4) * v (1 / 4) - g0' 0 * v 0) +
      Real.sin (Real.pi * y) * (g1' (1 / 2) * v (1 / 2) - g1' (1 / 4) * v (1 / 4)) +
      Real.sin (Real.pi * y) * (g2' (3 / 4) * v (3 / 4) - g2' (1 / 2) * v (1 / 2)) +
      Real.sin (Real.pi * y) * (g3' 1 * v 1 - g3' (3 / 4) * v (3 / 4)) := by
    dsimp only [F0, F1]; linarith [hp0, hp1, hp2, hp3]
  rw [hsum, hv0, hv1, g1_at_q.2, g2_at_h.2, g3_at_tq.2]; ring

private lemma diffBilin_pH10_unitSquare_eq (ψ : TauCeti.W1p volume unitSquare 2)
    (hψ : ψ ∈ H10 unitSquare) :
    (∫ x in (unitSquare : Set Domain2D),
      TauCeti.W1p.gradient (pH10 : TauCeti.W1p volume unitSquare 2) x ⬝ᵥ
        TauCeti.W1p.gradient ψ x) =
      ∫ x in (unitSquare : Set Domain2D), pRhsFun x * TauCeti.W1p.value ψ x := by
  let lhs (u : TauCeti.W1p volume unitSquare 2) : ℝ :=
    ⟪TauCeti.W1p.gradient (pH10 : TauCeti.W1p volume unitSquare 2), TauCeti.W1p.gradient u⟫_ℝ
  let rLp : Lp ℝ 2 (volume.restrict (unitSquare : Set Domain2D)) := pRhsFun_memLp.toLp pRhsFun
  let rhs (u : TauCeti.W1p volume unitSquare 2) : ℝ := ⟪rLp, TauCeti.W1p.value u⟫_ℝ
  have hgrad_c : Continuous (fun u : TauCeti.W1p volume unitSquare 2 ↦ TauCeti.W1p.gradient u) := by
    have h := (TauCeti.W1p.gradientL (mu := volume) (Omega := unitSquare) (p := 2)).continuous
    rwa [show (fun u : TauCeti.W1p volume unitSquare 2 ↦ TauCeti.W1p.gradient u) =
        TauCeti.W1p.gradientL (mu := volume) (Omega := unitSquare) (p := 2) from
      funext fun u ↦ (TauCeti.W1p.gradientL_apply u).symm]
  have hval_c : Continuous (fun u : TauCeti.W1p volume unitSquare 2 ↦ TauCeti.W1p.value u) := by
    have h := (TauCeti.W1p.valueL (mu := volume) (Omega := unitSquare) (p := 2)).continuous
    rwa [show (fun u : TauCeti.W1p volume unitSquare 2 ↦ TauCeti.W1p.value u) =
        TauCeti.W1p.valueL (mu := volume) (Omega := unitSquare) (p := 2) from
      funext fun u ↦ (TauCeti.W1p.valueL_apply u).symm]
  have hclosed : IsClosed {u : TauCeti.W1p volume unitSquare 2 | lhs u = rhs u} :=
    isClosed_eq (continuous_const.inner hgrad_c) (continuous_const.inner hval_c)
  have hlhs_eq : ∀ u : TauCeti.W1p volume unitSquare 2,
      lhs u = ∫ x in (unitSquare : Set Domain2D),
        TauCeti.W1p.gradient (pH10 : TauCeti.W1p volume unitSquare 2) x ⬝ᵥ
          TauCeti.W1p.gradient u x := fun u ↦ by
    dsimp only [lhs]; rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    ring
  have hrhs_eq : ∀ u : TauCeti.W1p volume unitSquare 2,
      rhs u = ∫ x in (unitSquare : Set Domain2D), pRhsFun x * TauCeti.W1p.value u x := fun u ↦ by
    dsimp only [rhs]; rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [pRhsFun_memLp.coeFn_toLp] with x hx
    dsimp only [rLp]; simp only [RCLike.inner_apply, conj_trivial]; rw [hx, mul_comm]
  have htest : ∀ χ : 𝓓(unitSquare, ℝ),
      TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 χ ∈
        {u : TauCeti.W1p volume unitSquare 2 | lhs u = rhs u} := fun χ ↦ by
    rw [Set.mem_ofPred_eq, hlhs_eq, hrhs_eq]
    have hχv := TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := unitSquare) (p := 2) χ
    have hχg : TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 χ)
        =ᵐ[volume.restrict unitSquare] _root_.gradient (χ : Domain2D → ℝ) := by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]; exact TauCeti.gradientTestFunctionLp_apply_ae 2 χ
    have hp : TauCeti.W1p.gradient (pH10 : TauCeti.W1p volume unitSquare 2)
        =ᵐ[volume.restrict unitSquare] _root_.gradient pFun := pRaw_exists.choose_spec.2
    have hl : (∫ x in (unitSquare : Set Domain2D),
        TauCeti.W1p.gradient (pH10 : TauCeti.W1p volume unitSquare 2) x ⬝ᵥ
          TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 χ) x) =
        ∫ x in (unitSquare : Set Domain2D),
          (_root_.gradient pFun x : Domain2D) ⬝ᵥ
            (_root_.gradient (χ : Domain2D → ℝ) x : Domain2D) :=
      integral_congr_ae (by filter_upwards [hp, hχg] with x h1 h2; rw [h1, h2])
    have hr : (∫ x in (unitSquare : Set Domain2D),
        pRhsFun x * TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 χ) x) =
        ∫ x in (unitSquare : Set Domain2D), pRhsFun x * (χ : Domain2D → ℝ) x :=
      integral_congr_ae (by filter_upwards [hχv] with x hx; rw [hx])
    rw [hl, hr]
    have hcg : Continuous (_root_.gradient pFun) :=
      (InnerProductSpace.toDual ℝ Domain2D).symm.continuous.comp
        (pFun_contDiff1.continuous_fderiv one_ne_zero)
    have hunit_eq : (unitSquare : Set Domain2D) =
        {x : Domain2D | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1} := by
      ext x; simp only [mem_unitSquare_iff, Set.mem_ofPred_eq, Set.mem_Ioo, and_assoc]
    have hi_coord : ∀ k : Fin 2, IntegrableOn (fun x : Domain2D ↦
        _root_.gradient pFun x k * _root_.gradient (χ : Domain2D → ℝ) x k)
        (unitSquare : Set Domain2D) volume := fun k ↦
      ((((PiLp.continuous_apply 2 _ k).comp hcg).mul
        ((PiLp.continuous_apply 2 _ k).comp (continuous_gradient_testFunction χ))).continuousOn
        |>.integrableOn_compact isCompact_unitSquareClosure).mono_set
        unitSquare_subset_unitSquareClosure
    have hi_rhs : IntegrableOn (fun x : Domain2D ↦ pRhsFun x * (χ : Domain2D → ℝ) x)
        (unitSquare : Set Domain2D) volume :=
      (pRhsFun_memLp.integrable_mul
        (Lp.memLp (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 χ)))).congr
        (by filter_upwards [hχv] with x hx; rw [Pi.mul_apply, hx])
    have hsplit : (∫ x in (unitSquare : Set Domain2D),
        (_root_.gradient pFun x : Domain2D) ⬝ᵥ (_root_.gradient (χ : Domain2D → ℝ) x : Domain2D)) =
        (∫ x in (unitSquare : Set Domain2D),
          _root_.gradient pFun x 0 * _root_.gradient (χ : Domain2D → ℝ) x 0) +
        (∫ x in (unitSquare : Set Domain2D),
          _root_.gradient pFun x 1 * _root_.gradient (χ : Domain2D → ℝ) x 1) := by
      rw [← integral_add (hi_coord 0) (hi_coord 1)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        simp only [dotProduct, Fin.sum_univ_two])
    have hiR1' : IntegrableOn (fun x : Domain2D ↦ (Real.pi ^ 2 * pFun x) * (χ : Domain2D → ℝ) x)
        (unitSquare : Set Domain2D) volume :=
      (((continuous_const.mul pFun_contDiff1.continuous).mul χ.contDiff.continuous).continuousOn
        |>.integrableOn_compact isCompact_unitSquareClosure).mono_set
        unitSquare_subset_unitSquareClosure
    have hiR0' : IntegrableOn (fun x : Domain2D ↦
        (pRhsFun x - Real.pi ^ 2 * pFun x) * (χ : Domain2D → ℝ) x)
        (unitSquare : Set Domain2D) volume :=
      (hi_rhs.sub hiR1').congr
        (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply]; ring)
    rw [hsplit, grad0_pFun_mul_test_eq χ hcg hi_rhs hunit_eq,
      grad1_pFun_mul_test_eq χ hcg hunit_eq, ← integral_add hiR0' hiR1']
    refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hmem := TauCeti.w1p0Submodule_subset_of_isClosed hclosed htest hψ
  rw [Set.mem_ofPred_eq, hlhs_eq, hrhs_eq] at hmem
  exact hmem

private lemma diffBilin_pH10PDE_eq (ψ : H10 stripPDE.Omega) :
    stripPDE.diffBilin pH10PDE ψ =
      ∫ x in (stripPDE.Omega : Set Domain2D),
        pRhsFun x * TauCeti.W1p.value (ψ : TauCeti.W1p volume stripPDE.Omega 2) x := by
  rw [stripPDE.diffBilin_eq_integral]
  let ψu : TauCeti.W1p volume unitSquare 2 := (ψ : TauCeti.W1p volume stripPDE.Omega 2)
  have h1 : (∫ x in (stripPDE.Omega : Set Domain2D), stripPDE.kappa x *
      (TauCeti.W1p.gradient (pH10PDE : TauCeti.W1p volume stripPDE.Omega 2) x ⬝ᵥ
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume stripPDE.Omega 2) x)) =
      ∫ x in (unitSquare : Set Domain2D),
        TauCeti.W1p.gradient (pH10 : TauCeti.W1p volume unitSquare 2) x ⬝ᵥ
          TauCeti.W1p.gradient ψu x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [show stripPDE.kappa x = 1 from rfl, one_mul]; rfl)
  exact (h1.trans (diffBilin_pH10_unitSquare_eq ψu (SetLike.coe_mem ψ))).trans
    (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl))

private def stripLocal0 : H10 stripPDE.Omega :=
  (stripScaledSystem 1 zero_lt_one).localMultiscaleBasis (cIdx 0)
    (stripModeIdx 1 zero_lt_one (cIdx 0)) 2

private lemma localBasis_cell0_sBilin (s : Fin 4) :
    (stripScaledSystem 1 zero_lt_one).localSBilin (cIdx s)
        (TauCeti.W1p.value (stripLocal0 : TauCeti.W1p volume stripPDE.Omega 2))
        ((stripScaledSystem 1 zero_lt_one).eigenfunL2 (cIdx s)
          (stripModeIdx 1 zero_lt_one (cIdx s))) =
      16 * ∫ x in stripG.cell (cIdx s), stripPhiFun s x *
        TauCeti.W1p.value (stripLocal0 : TauCeti.W1p volume stripPDE.Omega 2) x := by
  rw [(stripScaledSystem 1 zero_lt_one).localSBilin_def (cIdx s) _ _, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [stripScaled_eigenfunL2_ae 1 zero_lt_one s] with x hx
  change (1 / 4 : ℝ) ^ (-2 : ℝ) * 1 * ‖unitE0‖ ^ 2 * _ * _ = _
  rw [hx, one_mul, norm_unitE0, show (1 / 4 : ℝ) ^ (-2 : ℝ) = 16 by norm_num]; ring

private lemma pRhsX_eq_cell0 {t : ℝ} (ht : t ∈ Ioo (stripLeft 0) (stripRight 0)) :
    pRhsX t = Real.sin (2 * Real.pi * t) := by
  rw [stripLeft_def, stripRight_def] at ht; norm_num at ht
  dsimp [pRhsX]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht.2.le h

private lemma pRhsX_eq_cell1 {t : ℝ} (ht : t ∈ Ioo (stripLeft 1) (stripRight 1)) :
    pRhsX t = α₁ := by
  rw [stripLeft_def, stripRight_def] at ht; norm_num at ht
  dsimp [pRhsX]
  rw [ite_eq_right_iff.mpr (fun h ↦ by linarith [ht.1]),
    ite_eq_left_iff.mpr (fun h ↦ absurd ht.2.le h)]

private lemma pRhsX_eq_cell2 {t : ℝ} (ht : t ∈ Ioo (stripLeft 2) (stripRight 2)) :
    pRhsX t = α₂ := by
  rw [stripLeft_def, stripRight_def] at ht; norm_num at ht
  dsimp [pRhsX]
  rw [ite_eq_right_iff.mpr (fun h ↦ by linarith [ht.1]),
    ite_eq_right_iff.mpr (fun h ↦ by linarith [ht.1]),
    ite_eq_left_iff.mpr (fun h ↦ absurd ht.2.le h)]

private lemma stripLocal0_zero_of_ne {s : Fin 4} (hs : s ≠ 0) :
    ∫ x in stripG.cell (cIdx s), stripPhiFun s x *
      TauCeti.W1p.value (stripLocal0 : TauCeti.W1p volume stripPDE.Omega 2) x = 0 := by
  have hψ_spec := (stripScaledSystem 1 zero_lt_one).localMultiscaleBasis_spec (cIdx 0)
    (stripModeIdx 1 zero_lt_one (cIdx 0)) 2
  have horth := (stripScaledSystem 1 zero_lt_one).isPhiOrthogonal_iff.mp
    ((stripScaledSystem 1 zero_lt_one).isLocalMultiscaleBasis_iff.mp hψ_spec).2.1
  have hne : (⟨cIdx s, stripModeIdx 1 zero_lt_one (cIdx s)⟩ :
      Σ i : Fin stripG.numCoarse, Fin ((stripScaledSystem 1 zero_lt_one).numModes i)) ≠
      ⟨cIdx 0, stripModeIdx 1 zero_lt_one (cIdx 0)⟩ := fun h ↦ by
    have h' : (cIdx s : ℕ) = (cIdx 0 : ℕ) := congrArg (Fin.val ∘ Sigma.fst) h
    exact hs (Fin.ext (by simpa only [cIdx, Fin.val_cast] using h'))
  have hglob : (stripScaledSystem 1 zero_lt_one).globalSBilin
      (TauCeti.W1p.value (stripLocal0 : TauCeti.W1p volume stripPDE.Omega 2))
      ((stripScaledSystem 1 zero_lt_one).eigenfunL2 (cIdx s)
        (stripModeIdx 1 zero_lt_one (cIdx s))) =
      16 * ∫ x in stripG.cell (cIdx s), stripPhiFun s x *
        TauCeti.W1p.value (stripLocal0 : TauCeti.W1p volume stripPDE.Omega 2) x := by
    rw [(stripScaledSystem 1 zero_lt_one).globalSBilin_eigenfunL2_eq_localSBilin (cIdx s)
      (stripModeIdx 1 zero_lt_one (cIdx s)), localBasis_cell0_sBilin s]
  have hsi := hglob.symm.trans (horth.2 (cIdx s) (stripModeIdx 1 zero_lt_one (cIdx s)) hne)
  linarith

private lemma diffBilin_pH10_localBasis_cell_0 :
    (∫ x in stripG.cell (cIdx 0),
      pRhsFun x * TauCeti.W1p.value (stripLocal0 : TauCeti.W1p volume stripPDE.Omega 2) x) =
    (16 : ℝ)⁻¹ := by
  have hψ_spec := (stripScaledSystem 1 zero_lt_one).localMultiscaleBasis_spec (cIdx 0)
    (stripModeIdx 1 zero_lt_one (cIdx 0)) 2
  have horth := (stripScaledSystem 1 zero_lt_one).isPhiOrthogonal_iff.mp
    ((stripScaledSystem 1 zero_lt_one).isLocalMultiscaleBasis_iff.mp hψ_spec).2.1
  have hs0 : 16 * ∫ x in stripG.cell (cIdx 0), stripPhiFun 0 x *
      TauCeti.W1p.value (stripLocal0 : TauCeti.W1p volume stripPDE.Omega 2) x = 1 := by
    rw [← localBasis_cell0_sBilin 0,
      ← (stripScaledSystem 1 zero_lt_one).globalSBilin_eigenfunL2_eq_localSBilin (cIdx 0)
        (stripModeIdx 1 zero_lt_one (cIdx 0))]
    exact horth.1
  have hcon : (∫ x in stripG.cell (cIdx 0), pRhsFun x *
        TauCeti.W1p.value (stripLocal0 : TauCeti.W1p volume stripPDE.Omega 2) x) =
      ∫ x in stripG.cell (cIdx 0), stripPhiFun 0 x *
        TauCeti.W1p.value (stripLocal0 : TauCeti.W1p volume stripPDE.Omega 2) x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (stripG.cell (cIdx 0)).isOpen.measurableSet] with x hx
    have hx' : x ∈ (stripCell 0 : Set Domain2D) := by rwa [stripG_cell_cIdx 0] at hx
    change pRhsX (x 0) * Real.sin (Real.pi * x 1) * _ =
      stripModeX 0 (x 0) * Real.sin (Real.pi * x 1) * _
    rw [pRhsX_eq_cell0 hx'.1, (stripModeX_nhds_eq_ideal 0 ⟨hx'.1.1.le, hx'.1.2.le⟩).eq_of_nhds,
      stripModeXIdeal_def]
  rw [hcon]; linarith

private lemma diffBilin_pH10_localBasis_cell_12 (s : Fin 4) (hs : s ≠ 0) (α : ℝ)
    (hR : ∀ t ∈ Ioo (stripLeft s) (stripRight s), pRhsX t = α)
    (hI : ∀ t, stripModeXIdeal s t = 1) :
    (∫ x in stripG.cell (cIdx s),
      pRhsFun x * TauCeti.W1p.value (stripLocal0 : TauCeti.W1p volume stripPDE.Omega 2) x) = 0 := by
  have hcon : (∫ x in stripG.cell (cIdx s), pRhsFun x *
        TauCeti.W1p.value (stripLocal0 : TauCeti.W1p volume stripPDE.Omega 2) x) =
      α * ∫ x in stripG.cell (cIdx s), stripPhiFun s x *
        TauCeti.W1p.value (stripLocal0 : TauCeti.W1p volume stripPDE.Omega 2) x := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (stripG.cell (cIdx s)).isOpen.measurableSet] with x hx
    have hx' : x ∈ (stripCell s : Set Domain2D) := by rwa [stripG_cell_cIdx s] at hx
    change pRhsX (x 0) * Real.sin (Real.pi * x 1) * _ =
      α * (stripModeX s (x 0) * Real.sin (Real.pi * x 1) * _)
    rw [hR (x 0) hx'.1, (stripModeX_nhds_eq_ideal s ⟨hx'.1.1.le, hx'.1.2.le⟩).eq_of_nhds, hI]
    ring
  rw [hcon, stripLocal0_zero_of_ne hs, mul_zero]

private lemma diffBilin_pH10_localBasis_cell_3 :
    (∫ x in stripG.cell (cIdx 3),
      pRhsFun x * TauCeti.W1p.value (stripLocal0 : TauCeti.W1p volume stripPDE.Omega 2) x) = 0 := by
  have hψ_spec := (stripScaledSystem 1 zero_lt_one).localMultiscaleBasis_spec (cIdx 0)
    (stripModeIdx 1 zero_lt_one (cIdx 0)) 2
  have hz := ((stripScaledSystem 1 zero_lt_one).isLocalMultiscaleBasis_iff.mp hψ_spec).1
  rw [stripPDE.mem_zeroTraceSubmodule_iff] at hz
  have hzero3 : ∀ᵐ x ∂volume.restrict (stripG.cell (cIdx 3)),
      TauCeti.W1p.value (stripLocal0 : TauCeti.W1p volume stripPDE.Omega 2) x = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (stripG.hcell_le (cIdx 3)) hz,
      ae_restrict_mem (stripG.cell (cIdx 3)).isOpen.measurableSet] with x hx hxc
    refine hx fun hO ↦ ?_
    have hxc' : x ∈ (stripCell 3 : Set Domain2D) := by rwa [stripG_cell_cIdx 3] at hxc
    have hO' : x ∈ (stripOv 0 2 : Set Domain2D) := hO
    rw [mem_stripOv_iff] at hO'
    have h1 : x 0 < min 1 (((((0 : Fin 4) : ℝ) + (2 : ℕ) + 1) / 4)) := hO'.1.2
    have h3 : (3 / 4 : ℝ) < x 0 := by
      rw [mem_stripCell_iff, stripLeft_def] at hxc'; norm_num at hxc'; exact hxc'.1.1
    norm_num at h1; linarith
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hzero3] with x hx; simp only [Pi.zero_apply]; rw [hx, mul_zero]

private lemma diffBilin_pH10_localBasis_eq :
    stripPDE.diffBilin pH10PDE stripLocal0 = (16 : ℝ)⁻¹ := by
  have hint_prod : IntegrableOn (fun x : Domain2D ↦ pRhsFun x *
      TauCeti.W1p.value (stripLocal0 : TauCeti.W1p volume stripPDE.Omega 2) x)
      (stripPDE.Omega : Set Domain2D) volume :=
    pRhsFun_memLp.integrable_mul (Lp.memLp _)
  rw [diffBilin_pH10PDE_eq, LocalSpectralSystem.integral_eq_sum_cell (G := stripG) hint_prod]
  have hsum : (∑ i : Fin stripG.numCoarse, ∫ x in stripG.cell i, pRhsFun x * _) =
      ∑ r : Fin 4, ∫ x in stripG.cell (cIdx r), pRhsFun x *
        TauCeti.W1p.value (stripLocal0 : TauCeti.W1p volume stripPDE.Omega 2) x :=
    Finset.sum_equiv (Fin.castOrderIso (show stripG.numCoarse = 4 from rfl)).toEquiv
      (fun _ ↦ by simp) fun _ _ ↦ rfl
  rw [hsum, Fin.sum_univ_four, diffBilin_pH10_localBasis_cell_0,
    diffBilin_pH10_localBasis_cell_12 1 (by decide) α₁ (fun _ ↦ pRhsX_eq_cell1)
      (fun _ ↦ rfl),
    diffBilin_pH10_localBasis_cell_12 2 (by decide) α₂ (fun _ ↦ pRhsX_eq_cell2)
      (fun _ ↦ rfl),
    diffBilin_pH10_localBasis_cell_3]
  norm_num

private lemma strip_energy_diff_pos :
    0 < stripPDE.energyNorm
      ((stripScaledSystem 1 zero_lt_one).globalMultiscaleBasis (cIdx 0)
          (stripModeIdx 1 zero_lt_one (cIdx 0)) -
        (stripScaledSystem 1 zero_lt_one).localMultiscaleBasis (cIdx 0)
          (stripModeIdx 1 zero_lt_one (cIdx 0)) 2) := by
  let S₁ := stripScaledSystem 1 zero_lt_one
  let d := S₁.globalMultiscaleBasis (cIdx 0) (stripModeIdx 1 zero_lt_one (cIdx 0)) -
    S₁.localMultiscaleBasis (cIdx 0) (stripModeIdx 1 zero_lt_one (cIdx 0)) 2
  by_contra hnot
  have he0 : stripPDE.energyNorm d = 0 :=
    le_antisymm (not_lt.mp hnot) (stripPDE.energyNorm_nonneg d)
  have hd0 : stripPDE.diffBilin d d = 0 := by rw [← stripPDE.energyNorm_sq, he0]; norm_num
  have hcoer := stripPDE.coercive_const_mul_norm_sq_le_diffBilin d
  have hc : 0 < stripPDE.kappa0 / (1 + stripPDE.poincareConst ^ 2) :=
    div_pos stripPDE.kappa0_pos (by positivity)
  have hn0 : ‖(d : TauCeti.W1p volume stripPDE.Omega 2)‖ = 0 := by
    have hsq0 : ‖d‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (hcoer.trans_eq hd0) hc
    simpa only [Submodule.norm_coe] using sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
  have hdeq : S₁.globalMultiscaleBasis (cIdx 0) (stripModeIdx 1 zero_lt_one (cIdx 0)) =
      S₁.localMultiscaleBasis (cIdx 0) (stripModeIdx 1 zero_lt_one (cIdx 0)) 2 :=
    sub_eq_zero.mp (Subtype.ext (norm_eq_zero.mp hn0))
  have horth_glo : stripPDE.diffBilin pH10PDE
      (S₁.globalMultiscaleBasis (cIdx 0) (stripModeIdx 1 zero_lt_one (cIdx 0))) = 0 := by
    rw [stripPDE.diffBilin_comm]
    exact S₁.diffBilin_eq_zero_of_isGlobalMultiscaleBasis
      (S₁.globalMultiscaleBasis_spec (cIdx 0) (stripModeIdx 1 zero_lt_one (cIdx 0)))
      pH10PDE_mem_auxKernel
  have hloc_eq : S₁.localMultiscaleBasis (cIdx 0) (stripModeIdx 1 zero_lt_one (cIdx 0)) 2 =
      stripLocal0 := rfl
  rw [hdeq, hloc_eq, diffBilin_pH10_localBasis_eq] at horth_glo
  norm_num at horth_glo

end TestFunctionConstruction

section ScalingCounterexample

private lemma globalSBilin_eigenfunL2_scaled {t : ℝ} (ht : 0 < t)
    (ψ : H10 stripPDE.Omega) (s : Fin 4) :
    (stripScaledSystem t ht).globalSBilin
        (TauCeti.W1p.value (ψ : TauCeti.W1p volume stripPDE.Omega 2))
        ((stripScaledSystem t ht).eigenfunL2 (cIdx s) (stripModeIdx t ht (cIdx s))) =
      (stripScaledSystem 1 zero_lt_one).globalSBilin
        (TauCeti.W1p.value ((t • ψ : H10 stripPDE.Omega) : TauCeti.W1p volume stripPDE.Omega 2))
        ((stripScaledSystem 1 zero_lt_one).eigenfunL2 (cIdx s)
          (stripModeIdx 1 zero_lt_one (cIdx s))) := by
  rw [(stripScaledSystem t ht).globalSBilin_eigenfunL2_eq_localSBilin (cIdx s)
      (stripModeIdx t ht (cIdx s)),
    (stripScaledSystem 1 zero_lt_one).globalSBilin_eigenfunL2_eq_localSBilin (cIdx s)
      (stripModeIdx 1 zero_lt_one (cIdx s)),
    (stripScaledSystem t ht).localSBilin_def (cIdx s) _ _,
    (stripScaledSystem 1 zero_lt_one).localSBilin_def (cIdx s) _ _]
  have hv0 : TauCeti.W1p.value ((t • ψ : H10 stripPDE.Omega) :
      TauCeti.W1p volume stripPDE.Omega 2) =ᵐ[volume.restrict (stripPDE.Omega : Set Domain2D)]
      fun x ↦ t * TauCeti.W1p.value (ψ : TauCeti.W1p volume stripPDE.Omega 2) x := by
    have hsm : ((t • ψ : H10 stripPDE.Omega) : TauCeti.W1p volume stripPDE.Omega 2) =
        t • (ψ : TauCeti.W1p volume stripPDE.Omega 2) := rfl
    rw [hsm, ← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
    exact Lp.coeFn_smul t _
  have hv := ae_restrict_of_ae_restrict_of_subset (stripG.hcell_le (cIdx s)) hv0
  refine integral_congr_ae ?_
  filter_upwards [hv, stripScaled_eigenfunL2_ae t ht s,
    stripScaled_eigenfunL2_ae 1 zero_lt_one s] with x hxv hxe1 hxe2
  simp only [hxv, hxe1, hxe2]; ring

private lemma isPhiOrthogonal_scaled {t : ℝ} (ht : 0 < t) {i : Fin stripG.numCoarse}
    (ψ : H10 stripPDE.Omega) :
    (stripScaledSystem t ht).IsPhiOrthogonal i (stripModeIdx t ht i) ψ ↔
      (stripScaledSystem 1 zero_lt_one).IsPhiOrthogonal i (stripModeIdx 1 zero_lt_one i)
        (t • ψ) := by
  have hs_eq' : ∀ k : Fin stripG.numCoarse,
      (stripScaledSystem t ht).globalSBilin
        (TauCeti.W1p.value (ψ : TauCeti.W1p volume stripPDE.Omega 2))
        ((stripScaledSystem t ht).eigenfunL2 k (stripModeIdx t ht k)) =
      (stripScaledSystem 1 zero_lt_one).globalSBilin
        (TauCeti.W1p.value ((t • ψ : H10 stripPDE.Omega) : TauCeti.W1p volume stripPDE.Omega 2))
        ((stripScaledSystem 1 zero_lt_one).eigenfunL2 k (stripModeIdx 1 zero_lt_one k)) :=
    fun k ↦ by obtain ⟨s, rfl⟩ := cIdx_surjective k; exact globalSBilin_eigenfunL2_scaled ht ψ s
  rw [(stripScaledSystem t ht).isPhiOrthogonal_iff,
    (stripScaledSystem 1 zero_lt_one).isPhiOrthogonal_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [← hs_eq' i]; exact h1, fun i' j' hij ↦ ?_⟩
    have hj' : j' = stripModeIdx 1 zero_lt_one i' := fin_numModes_eq_zero j'; subst hj'
    rw [← hs_eq' i']; exact h2 i' (stripModeIdx t ht i') fun heq ↦ hij (by cases heq; rfl)
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [hs_eq' i]; exact h1, fun i' j' hij ↦ ?_⟩
    have hj' : j' = stripModeIdx t ht i' := fin_numModes_eq_zero j'; subst hj'
    rw [hs_eq' i']; exact h2 i' (stripModeIdx 1 zero_lt_one i') fun heq ↦ hij (by cases heq; rfl)

private lemma diffBilin_inv_smul_le {t : ℝ} (ht : 0 < t) {u v : H10 stripPDE.Omega}
    (hle : stripPDE.diffBilin u u ≤ stripPDE.diffBilin (t • v) (t • v)) :
    stripPDE.diffBilin (t⁻¹ • u) (t⁻¹ • u) ≤ stripPDE.diffBilin v v := by
  rw [stripPDE.diffBilin_smul_left, stripPDE.diffBilin_smul_right] at hle ⊢
  calc
    t⁻¹ * (t⁻¹ * stripPDE.diffBilin u u) ≤ t⁻¹ * (t⁻¹ * (t * (t * stripPDE.diffBilin v v))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity)) (by positivity)
    _ = stripPDE.diffBilin v v := by field_simp [ht.ne']

private lemma stripScaled_globalBasis_eq {t : ℝ} (ht : 0 < t) :
    (stripScaledSystem t ht).globalMultiscaleBasis (cIdx 0) (stripModeIdx t ht (cIdx 0)) =
      t⁻¹ • (stripScaledSystem 1 zero_lt_one).globalMultiscaleBasis (cIdx 0)
        (stripModeIdx 1 zero_lt_one (cIdx 0)) := by
  refine (stripScaledSystem t ht).eq_of_isGlobalMultiscaleBasis
    ((stripScaledSystem t ht).globalMultiscaleBasis_spec (cIdx 0) (stripModeIdx t ht (cIdx 0))) ?_
  rw [(stripScaledSystem t ht).isGlobalMultiscaleBasis_iff]
  have hspec := (stripScaledSystem 1 zero_lt_one).isGlobalMultiscaleBasis_iff.mp
    ((stripScaledSystem 1 zero_lt_one).globalMultiscaleBasis_spec (cIdx 0)
      (stripModeIdx 1 zero_lt_one (cIdx 0)))
  refine ⟨by rw [isPhiOrthogonal_scaled ht, smul_inv_smul₀ ht.ne']; exact hspec.1, fun φ hφ ↦ ?_⟩
  rw [isPhiOrthogonal_scaled ht] at hφ
  exact diffBilin_inv_smul_le ht (hspec.2 (t • φ) hφ)

private lemma stripScaled_localBasis_eq {t : ℝ} (ht : 0 < t) :
    (stripScaledSystem t ht).localMultiscaleBasis (cIdx 0) (stripModeIdx t ht (cIdx 0)) 2 =
      t⁻¹ • (stripScaledSystem 1 zero_lt_one).localMultiscaleBasis (cIdx 0)
        (stripModeIdx 1 zero_lt_one (cIdx 0)) 2 := by
  refine (stripScaledSystem t ht).eq_of_isLocalMultiscaleBasis
    ((stripScaledSystem t ht).localMultiscaleBasis_spec (cIdx 0) (stripModeIdx t ht (cIdx 0)) 2) ?_
  rw [(stripScaledSystem t ht).isLocalMultiscaleBasis_iff]
  have hspec := (stripScaledSystem 1 zero_lt_one).isLocalMultiscaleBasis_iff.mp
    ((stripScaledSystem 1 zero_lt_one).localMultiscaleBasis_spec (cIdx 0)
      (stripModeIdx 1 zero_lt_one (cIdx 0)) 2)
  refine ⟨Submodule.smul_mem _ t⁻¹ hspec.1,
    by rw [isPhiOrthogonal_scaled ht, smul_inv_smul₀ ht.ne']; exact hspec.2.1, fun φ hsub hφ ↦ ?_⟩
  rw [isPhiOrthogonal_scaled ht] at hφ
  exact diffBilin_inv_smul_le ht (hspec.2.2 (t • φ) (Submodule.smul_mem _ t hsub) hφ)

private lemma stripScaled_energyNorm_diff_sq {t : ℝ} (ht : 0 < t) :
    stripPDE.energyNorm
        ((stripScaledSystem t ht).globalMultiscaleBasis (cIdx 0) (stripModeIdx t ht (cIdx 0)) -
          (stripScaledSystem t ht).localMultiscaleBasis (cIdx 0) (stripModeIdx t ht (cIdx 0)) 2) ^
          2 =
      (t⁻¹) ^ 2 * stripPDE.energyNorm
        ((stripScaledSystem 1 zero_lt_one).globalMultiscaleBasis (cIdx 0)
            (stripModeIdx 1 zero_lt_one (cIdx 0)) -
          (stripScaledSystem 1 zero_lt_one).localMultiscaleBasis (cIdx 0)
            (stripModeIdx 1 zero_lt_one (cIdx 0)) 2) ^ 2 := by
  have hsub : (stripScaledSystem t ht).globalMultiscaleBasis (cIdx 0) (stripModeIdx t ht (cIdx 0)) -
      (stripScaledSystem t ht).localMultiscaleBasis (cIdx 0) (stripModeIdx t ht (cIdx 0)) 2 =
      t⁻¹ • ((stripScaledSystem 1 zero_lt_one).globalMultiscaleBasis (cIdx 0)
          (stripModeIdx 1 zero_lt_one (cIdx 0)) -
        (stripScaledSystem 1 zero_lt_one).localMultiscaleBasis (cIdx 0)
          (stripModeIdx 1 zero_lt_one (cIdx 0)) 2) :=
    (congrArg₂ HSub.hSub (stripScaled_globalBasis_eq ht) (stripScaled_localBasis_eq ht)).trans
      (smul_sub _ _ _).symm
  have hnorm : stripPDE.energyNorm
      ((stripScaledSystem t ht).globalMultiscaleBasis (cIdx 0) (stripModeIdx t ht (cIdx 0)) -
        (stripScaledSystem t ht).localMultiscaleBasis (cIdx 0) (stripModeIdx t ht (cIdx 0)) 2) =
      |t⁻¹| * stripPDE.energyNorm
        ((stripScaledSystem 1 zero_lt_one).globalMultiscaleBasis (cIdx 0)
            (stripModeIdx 1 zero_lt_one (cIdx 0)) -
          (stripScaledSystem 1 zero_lt_one).localMultiscaleBasis (cIdx 0)
            (stripModeIdx 1 zero_lt_one (cIdx 0)) 2) :=
    (congrArg stripPDE.energyNorm hsub).trans (stripPDE.energyNorm_smul _ _)
  have halg : ∀ E : ℝ, (|t⁻¹| * E) ^ 2 = (t⁻¹) ^ 2 * E ^ 2 := fun E ↦ by
    rw [abs_of_pos (inv_pos.mpr ht), mul_pow]
  exact (congrArg (· ^ 2) hnorm).trans (halg _)

private lemma stripScaled_localSBilin_eq {t : ℝ} (ht : 0 < t) :
    (stripScaledSystem t ht).localSBilin (cIdx 0)
        ((stripScaledSystem t ht).eigenfunL2 (cIdx 0) (stripModeIdx t ht (cIdx 0)))
        ((stripScaledSystem t ht).eigenfunL2 (cIdx 0) (stripModeIdx t ht (cIdx 0))) =
      t ^ 2 * (stripScaledSystem 1 zero_lt_one).localSBilin (cIdx 0)
        ((stripScaledSystem 1 zero_lt_one).eigenfunL2 (cIdx 0)
          (stripModeIdx 1 zero_lt_one (cIdx 0)))
        ((stripScaledSystem 1 zero_lt_one).eigenfunL2 (cIdx 0)
          (stripModeIdx 1 zero_lt_one (cIdx 0))) := by
  rw [(stripScaledSystem t ht).localSBilin_def (cIdx 0) _ _,
    (stripScaledSystem 1 zero_lt_one).localSBilin_def (cIdx 0) _ _, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [stripScaled_eigenfunL2_ae t ht 0,
    stripScaled_eigenfunL2_ae 1 zero_lt_one 0] with x hxt hx1
  simp only [hxt, hx1]; ring

private lemma exists_small_pow4_lt {E₀ B₀ : ℝ} (hE₀ : 0 < E₀) (hB₀ : 0 ≤ B₀) :
    ∃ t' : ℝ, 0 < t' ∧ t' ^ 4 < E₀ / (B₀ + 1) := by
  let t' : ℝ := Real.sqrt (Real.sqrt (E₀ / (2 * (B₀ + 1)))) / 2
  have hfrac_pos : 0 < E₀ / (2 * (B₀ + 1)) := by positivity
  refine ⟨t', by positivity, ?_⟩
  have hr2 : Real.sqrt (Real.sqrt (E₀ / (2 * (B₀ + 1)))) ^ 4 = E₀ / (2 * (B₀ + 1)) := by
    calc
      Real.sqrt (Real.sqrt (E₀ / (2 * (B₀ + 1)))) ^ 4 =
          (Real.sqrt (Real.sqrt (E₀ / (2 * (B₀ + 1)))) ^ 2) ^ 2 := by ring
      _ = Real.sqrt (E₀ / (2 * (B₀ + 1))) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = E₀ / (2 * (B₀ + 1)) := Real.sq_sqrt hfrac_pos.le
  have hpos : 0 < E₀ / (B₀ + 1) := by positivity
  have h32 : (E₀ / (2 * (B₀ + 1))) / 16 = (E₀ / (B₀ + 1)) / 32 := by
    field_simp [(by positivity : (0 : ℝ) < B₀ + 1).ne']; ring
  calc
    t' ^ 4 = (Real.sqrt (Real.sqrt (E₀ / (2 * (B₀ + 1)))) ^ 4) / 16 := by dsimp [t']; ring
    _ = (E₀ / (2 * (B₀ + 1))) / 16 := by rw [hr2]
    _ < E₀ / (B₀ + 1) := by linarith [h32, hpos]

private lemma scaling_strict_ineq {t' E₀ B₀ : ℝ} (ht : 0 < t') (ht4 : t' ^ 4 < E₀ / (B₀ + 1))
    (hB₀ : 0 ≤ B₀) :
    t' ^ 2 * B₀ < (t'⁻¹) ^ 2 * E₀ := by
  have h1 : t' ^ 4 * (B₀ + 1) < E₀ :=
    (mul_lt_mul_of_pos_right ht4 (by positivity)).trans_eq (div_mul_cancel₀ E₀ (by positivity))
  have hmul : t' ^ 4 * B₀ < E₀ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) h1
  calc
    t' ^ 2 * B₀ = (t'⁻¹) ^ 2 * (t' ^ 4 * B₀) := by field_simp [ht.ne']
    _ < (t'⁻¹) ^ 2 * E₀ := mul_lt_mul_of_pos_left hmul (by positivity)

private lemma eight_le_decayFactor_mul {S : LocalSpectralSystem stripPDE stripG}
    {i : Fin stripG.numCoarse} {j : Fin (S.numModes i)} :
    8 * S.rightInverseConst ^ 2 * (1 + S.spectralGap⁻¹) *
        (1 + Real.sqrt S.spectralGap / (2 * Real.sqrt S.rightInverseConst)) ^ (1 - (2 : ℤ)) *
        S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j) ≤
      S.decayFactor 2 * S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j) := by
  rw [S.decayFactor_def]
  have := S.rightInverseConst_pos; have := S.hspectralGap_pos
  have := S.localSBilin_self_nonneg i (S.eigenfunL2 i j)
  have h3 : 0 ≤ (1 + Real.sqrt S.spectralGap /
      (2 * Real.sqrt S.rightInverseConst)) ^ (1 - (2 : ℤ)) := by positivity
  have hprod : 0 ≤ S.rightInverseConst ^ 2 * (1 + S.spectralGap⁻¹) *
      (1 + Real.sqrt S.spectralGap / (2 * Real.sqrt S.rightInverseConst)) ^ (1 - (2 : ℤ)) *
      S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j) := by positivity
  linarith

/-- Counterexample on `(0, 1)²` (`4 × 1` strip partition, `k = 2`) refuting the literal Lemma 4.3
statement (`paper2.tex:404, 406`) that places `‖φ_j^{(i)}‖_{s(K_i)}²` in the numerator instead of
the denominator (both for the `12 D²` prefactor in `decayFactor` and the literal `8 D²` prefactor
in `paper2.tex:406`). -/
theorem erratum_lemma43_s_norm_numerator_counterexample :
    ∃ (P : ConvectionDiffusionPDE) (G : CoarseMeshHierarchy P) (S : LocalSpectralSystem P G)
      (i : Fin G.numCoarse) (j : Fin (S.numModes i)) (k : ℕ),
      2 ≤ k ∧
      8 * S.rightInverseConst ^ 2 * (1 + S.spectralGap⁻¹) *
        (1 + Real.sqrt S.spectralGap / (2 * Real.sqrt S.rightInverseConst)) ^ (1 - (k : ℤ)) *
        S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j) <
        P.energyNorm (S.globalMultiscaleBasis i j - S.localMultiscaleBasis i j k) ^ 2 ∧
      S.decayFactor k * S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j) <
        P.energyNorm (S.globalMultiscaleBasis i j - S.localMultiscaleBasis i j k) ^ 2 := by
  let S₁ := stripScaledSystem 1 zero_lt_one
  let j₁ := stripModeIdx 1 zero_lt_one (cIdx 0)
  have hE₀_pos : 0 < stripPDE.energyNorm
      (S₁.globalMultiscaleBasis (cIdx 0) j₁ - S₁.localMultiscaleBasis (cIdx 0) j₁ 2) ^ 2 :=
    sq_pos_of_pos strip_energy_diff_pos
  have hB₀_nn : 0 ≤ S₁.decayFactor 2 * S₁.localSBilin (cIdx 0)
      (S₁.eigenfunL2 (cIdx 0) j₁) (S₁.eigenfunL2 (cIdx 0) j₁) :=
    mul_nonneg (S₁.decayFactor_nonneg 2) (S₁.localSBilin_self_nonneg (cIdx 0) _)
  obtain ⟨t', ht_pos, ht4_lt⟩ := exists_small_pow4_lt hE₀_pos hB₀_nn
  let St := stripScaledSystem t' ht_pos
  let jt := stripModeIdx t' ht_pos (cIdx 0)
  have hLHS : St.decayFactor 2 * St.localSBilin (cIdx 0)
        (St.eigenfunL2 (cIdx 0) jt) (St.eigenfunL2 (cIdx 0) jt) =
      t' ^ 2 * (S₁.decayFactor 2 * S₁.localSBilin (cIdx 0)
        (S₁.eigenfunL2 (cIdx 0) j₁) (S₁.eigenfunL2 (cIdx 0) j₁)) :=
    (congrArg₂ HMul.hMul (stripScaledSystem_decayFactor t' ht_pos 2)
      (stripScaled_localSBilin_eq ht_pos)).trans (mul_left_comm _ _ _)
  have hmain : St.decayFactor 2 * St.localSBilin (cIdx 0)
        (St.eigenfunL2 (cIdx 0) jt) (St.eigenfunL2 (cIdx 0) jt) <
      stripPDE.energyNorm
        (St.globalMultiscaleBasis (cIdx 0) jt - St.localMultiscaleBasis (cIdx 0) jt 2) ^ 2 :=
    hLHS.trans_lt ((scaling_strict_ineq ht_pos ht4_lt hB₀_nn).trans_eq
      (stripScaled_energyNorm_diff_sq ht_pos).symm)
  exact ⟨stripPDE, stripG, St, cIdx 0, jt, 2, le_rfl,
    lt_of_le_of_lt eight_le_decayFactor_mul hmain, hmain⟩

end ScalingCounterexample

end Papers.arxiv_2203_16035
