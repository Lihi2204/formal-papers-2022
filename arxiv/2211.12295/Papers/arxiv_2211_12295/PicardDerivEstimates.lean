module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Kitamura, "Semilinear wave
   equations of derivative type with characteristic weights in one space dimension",
   arXiv:2211.12295 (v2), https://arxiv.org/abs/2211.12295v2. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12295.SolutionEquiv
public import Papers.arxiv_2211_12295.ExistenceIntegral

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Spatial Derivative Estimates and `C¹` Picard Iteration (`arXiv:2211.12295`, Section 3)

This module establishes the kernel comparison inequalities `K_{a+1,b} ≤ K_{a,b}` and
`K_{a,b+1} ≤ K_{a,b}`, signed-power Lipschitz and Hölder estimates for `z ↦ |z|^{p-2} z`
for both `p ≥ 2` and `1 < p ≤ 2`, and the inductive `C¹` regularity, cone support, and spatial
derivative recursion for the Picard sequence `U_n = picardSeq p a b eps f g n`.

## Main results

* `Papers.arxiv_2211_12295.duhamelDtOp_a_add_one_le`,
  `Papers.arxiv_2211_12295.duhamelDtOp_b_add_one_le`: monotonicity of `L'_{a,b}(v)` when `a`
  or `b` is shifted by `+1` on nonnegative sources `v ≥ 0`.
* `Papers.arxiv_2211_12295.rpow_sub_two_mul_le_rpow_sub_one_add`,
  `Papers.arxiv_2211_12295.abs_rpow_sub_two_mul_sub_le`,
  `Papers.arxiv_2211_12295.abs_rpow_sub_two_mul_sub_le_of_lt_two`: pointwise signed-power
  estimates for `p ≥ 2` and `1 < p ≤ 2`.
* `Papers.arxiv_2211_12295.picardSeq_contDiffOn_and_supp`,
  `Papers.arxiv_2211_12295.deriv_picardSeq_succ`,
  `Papers.arxiv_2211_12295.deriv_picardSeq_continuousOn_and_supp`: inductive `C¹` regularity,
  cone support, and spatial derivative formula for `picardSeq`.

## Source correspondence

* Shunsuke Kitamura, "Semilinear wave equations of derivative type with characteristic weights
  in one space dimension", `arXiv:2211.12295v2`, Section 3, eqs. `(3.4)`–`(3.5)` and
  `(3.16)`–`(3.21)`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_12295

open Filter Function MeasureTheory Set Topology intervalIntegral
open scoped ContDiff

/-! ### 1. Characteristic kernel shift monotonicity -/

section KernelShift

/-- Shifting `a ↦ a + 1` decreases `charKernel a b y s` because `1 ≤ ⟨s + |y|⟩`. -/
theorem charKernel_a_add_one_le (a b y s : ℝ) :
    charKernel (a + 1) b y s ≤ charKernel a b y s := by
  rw [charKernel_def, charKernel_def]
  refine mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (jBracket_nonneg _) _)
  exact Real.rpow_le_rpow_of_exponent_le (one_le_jBracket _) (by linarith)

/-- Shifting `b ↦ b + 1` decreases `charKernel a b y s` because `1 ≤ ⟨s - |y|⟩`. -/
theorem charKernel_b_add_one_le (a b y s : ℝ) :
    charKernel a (b + 1) y s ≤ charKernel a b y s := by
  rw [charKernel_def, charKernel_def]
  refine mul_le_mul_of_nonneg_left ?_
    (Real.rpow_nonneg (jBracket_nonneg _) _)
  exact Real.rpow_le_rpow_of_exponent_le (one_le_jBracket _) (by linarith)

/-- `duhamelDtOp (a + 1) b v x t ≤ duhamelDtOp a b v x t` on nonnegative continuous `v` for
`t ∈ [0, T]`. -/
theorem duhamelDtOp_a_add_one_le {a b x t T : ℝ} (ht : t ∈ Set.Icc 0 T)
    {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hv_nn : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, 0 ≤ v y s) :
    duhamelDtOp (a + 1) b v x t ≤ duhamelDtOp a b v x t := by
  rw [duhamelDtOp_def, duhamelDtOp_def]
  have hmaps_p : Set.MapsTo (fun s ↦ (x + t - s, s)) (Set.Icc 0 t) (Set.univ ×ˢ Set.Icc 0 T) :=
    fun _ hs ↦ ⟨Set.mem_univ _, ⟨hs.1, hs.2.trans ht.2⟩⟩
  have hmaps_m : Set.MapsTo (fun s ↦ (x - t + s, s)) (Set.Icc 0 t) (Set.univ ×ˢ Set.Icc 0 T) :=
    fun _ hs ↦ ⟨Set.mem_univ _, ⟨hs.1, hs.2.trans ht.2⟩⟩
  have hc_a1 : ContinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2 * charKernel (a + 1) b q.1 q.2)
      (Set.univ ×ˢ Set.Icc 0 T) :=
    hv_cont.mul (contDiff_charKernel (a + 1) b (n := 0)).continuous.continuousOn
  have hc_a : ContinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2 * charKernel a b q.1 q.2)
      (Set.univ ×ˢ Set.Icc 0 T) :=
    hv_cont.mul (contDiff_charKernel a b (n := 0)).continuous.continuousOn
  have hp1 := (hc_a1.comp ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn
    hmaps_p).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hp0 := (hc_a.comp ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn
    hmaps_p).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hm1 := (hc_a1.comp ((continuous_const.add continuous_id).prodMk continuous_id).continuousOn
    hmaps_m).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hm0 := (hc_a.comp ((continuous_const.add continuous_id).prodMk continuous_id).continuousOn
    hmaps_m).intervalIntegrable_of_Icc (μ := volume) ht.1
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on ht.1 hp1 hp0 fun s hs ↦
        mul_le_mul_of_nonneg_left (charKernel_a_add_one_le a b _ s)
          (hv_nn _ s ⟨hs.1, hs.2.trans ht.2⟩))
      (by norm_num))
    (mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on ht.1 hm1 hm0 fun s hs ↦
        mul_le_mul_of_nonneg_left (charKernel_a_add_one_le a b _ s)
          (hv_nn _ s ⟨hs.1, hs.2.trans ht.2⟩))
      (by norm_num))

/-- `duhamelDtOp a (b + 1) v x t ≤ duhamelDtOp a b v x t` on nonnegative continuous `v` for
`t ∈ [0, T]`. -/
theorem duhamelDtOp_b_add_one_le {a b x t T : ℝ} (ht : t ∈ Set.Icc 0 T)
    {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hv_nn : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, 0 ≤ v y s) :
    duhamelDtOp a (b + 1) v x t ≤ duhamelDtOp a b v x t := by
  rw [duhamelDtOp_def, duhamelDtOp_def]
  have hmaps_p : Set.MapsTo (fun s ↦ (x + t - s, s)) (Set.Icc 0 t) (Set.univ ×ˢ Set.Icc 0 T) :=
    fun _ hs ↦ ⟨Set.mem_univ _, ⟨hs.1, hs.2.trans ht.2⟩⟩
  have hmaps_m : Set.MapsTo (fun s ↦ (x - t + s, s)) (Set.Icc 0 t) (Set.univ ×ˢ Set.Icc 0 T) :=
    fun _ hs ↦ ⟨Set.mem_univ _, ⟨hs.1, hs.2.trans ht.2⟩⟩
  have hc_b1 : ContinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2 * charKernel a (b + 1) q.1 q.2)
      (Set.univ ×ˢ Set.Icc 0 T) :=
    hv_cont.mul (contDiff_charKernel a (b + 1) (n := 0)).continuous.continuousOn
  have hc_b : ContinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2 * charKernel a b q.1 q.2)
      (Set.univ ×ˢ Set.Icc 0 T) :=
    hv_cont.mul (contDiff_charKernel a b (n := 0)).continuous.continuousOn
  have hp1 := (hc_b1.comp ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn
    hmaps_p).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hp0 := (hc_b.comp ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn
    hmaps_p).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hm1 := (hc_b1.comp ((continuous_const.add continuous_id).prodMk continuous_id).continuousOn
    hmaps_m).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hm0 := (hc_b.comp ((continuous_const.add continuous_id).prodMk continuous_id).continuousOn
    hmaps_m).intervalIntegrable_of_Icc (μ := volume) ht.1
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on ht.1 hp1 hp0 fun s hs ↦
        mul_le_mul_of_nonneg_left (charKernel_b_add_one_le a b _ s)
          (hv_nn _ s ⟨hs.1, hs.2.trans ht.2⟩))
      (by norm_num))
    (mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on ht.1 hm1 hm0 fun s hs ↦
        mul_le_mul_of_nonneg_left (charKernel_b_add_one_le a b _ s)
          (hv_nn _ s ⟨hs.1, hs.2.trans ht.2⟩))
      (by norm_num))

end KernelShift

/-! ### 2. Signed-power Lipschitz and Hölder inequalities (`p ≥ 2` and `1 < p ≤ 2`) -/

section SuperquadraticPower

/-- Elementary Young-type bound `A^(p - 2) * B ≤ A^(p - 1) + B^(p - 1)` for `p ≥ 2` and
`A, B ≥ 0`. -/
theorem rpow_sub_two_mul_le_rpow_sub_one_add {p A B : ℝ} (hp : 2 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A ^ (p - 2) * B ≤ A ^ (p - 1) + B ^ (p - 1) := by
  have hp2 : 0 ≤ p - 2 := by linarith
  have hp1 : 0 < p - 1 := by linarith
  rcases le_total A B with hAB | hBA
  · have h1 : A ^ (p - 2) ≤ B ^ (p - 2) := Real.rpow_le_rpow hA hAB hp2
    have h2 : B ^ (p - 2) * B = B ^ (p - 1) := by
      have : p - 1 = (p - 2) + 1 := by ring
      rw [this, Real.rpow_add_one' hB (by linarith)]
    calc
      A ^ (p - 2) * B ≤ B ^ (p - 2) * B := mul_le_mul_of_nonneg_right h1 hB
      _ = B ^ (p - 1) := h2
      _ ≤ A ^ (p - 1) + B ^ (p - 1) := le_add_of_nonneg_left (Real.rpow_nonneg hA _)
  · have h1 : A ^ (p - 2) * B ≤ A ^ (p - 2) * A :=
      mul_le_mul_of_nonneg_left hBA (Real.rpow_nonneg hA _)
    have h2 : A ^ (p - 2) * A = A ^ (p - 1) := by
      have : p - 1 = (p - 2) + 1 := by ring
      rw [this, Real.rpow_add_one' hA (by linarith)]
    calc
      A ^ (p - 2) * B ≤ A ^ (p - 2) * A := h1
      _ = A ^ (p - 1) := h2
      _ ≤ A ^ (p - 1) + B ^ (p - 1) := le_add_of_nonneg_right (Real.rpow_nonneg hB _)

private lemma hasDerivAt_signed_rpow_sub_one {p : ℝ} (hp : 2 ≤ p) (z : ℝ) :
    HasDerivAt (fun y : ℝ ↦ |y| ^ (p - 2) * y) ((p - 1) * |z| ^ (p - 2)) z := by
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 ≤ p - 2 := by linarith
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · have hneg : HasDerivAt (fun y : ℝ ↦ (-y) ^ (p - 1))
        ((-1) * (p - 1) * (-z) ^ ((p - 1) - 1)) z :=
      HasDerivAt.rpow_const (hasDerivAt_neg z) (Or.inl (by linarith))
    have hneg2 : HasDerivAt (fun y : ℝ ↦ -((-y) ^ (p - 1))) ((p - 1) * |z| ^ (p - 2)) z := by
      refine hneg.neg.congr_deriv ?_
      rw [abs_of_neg hz_neg]
      have : (p - 1) - 1 = p - 2 := by ring
      rw [this]
      ring
    refine hneg2.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hz_neg] with y hy
    rw [abs_of_neg hy]
    have : p - 1 = (p - 2) + 1 := by ring
    rw [this, Real.rpow_add_one' (by linarith) (by linarith)]
    ring
  · rw [abs_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hslope : (fun t : ℝ ↦ t⁻¹ • (|0 + t| ^ (p - 2) * (0 + t) - |0| ^ (p - 2) * 0)) =ᶠ[𝓝[≠] 0]
        fun t : ℝ ↦ |t| ^ (p - 2) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      simp only [zero_add, smul_eq_mul, mul_zero, sub_zero]
      field_simp [ht]
    refine Tendsto.congr' hslope.symm ?_
    rcases hp.eq_or_lt with rfl | hp2_gt
    · norm_num [tendsto_const_nhds]
    · have hp2_pos : 0 < p - 2 := by linarith
      rw [Real.zero_rpow hp2_pos.ne']
      exact (continuous_abs.rpow_const (fun _ ↦ Or.inr hp2_pos.le)).tendsto 0
        |>.mono_left nhdsWithin_le_nhds |>.trans (by simp [Real.zero_rpow hp2_pos.ne'])
  · have hpos : HasDerivAt (fun y : ℝ ↦ y ^ (p - 1)) ((p - 1) * |z| ^ (p - 2)) z := by
      refine (HasDerivAt.rpow_const (hasDerivAt_id z) (Or.inl hz_pos.ne')).congr_deriv ?_
      rw [abs_of_pos hz_pos]
      have : (p - 1) - 1 = p - 2 := by ring
      simp only [id_eq, one_mul, this]
    refine hpos.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hz_pos] with y hy
    rw [abs_of_pos hy]
    have : p - 1 = (p - 2) + 1 := by ring
    rw [this, Real.rpow_add_one' hy.le (by linarith)]

/-- Superquadratic signed-power Lipschitz bound (`p ≥ 2`):
`| |z₁|^(p - 2) z₁ - |z₂|^(p - 2) z₂ | ≤ (p - 1) * (|z₁|^(p - 2) + |z₂|^(p - 2)) * |z₁ - z₂|`. -/
theorem abs_rpow_sub_two_mul_sub_le {p : ℝ} (hp : 2 ≤ p) (z₁ z₂ : ℝ) :
    |(|z₁| ^ (p - 2) * z₁ - |z₂| ^ (p - 2) * z₂)| ≤
      (p - 1) * (|z₁| ^ (p - 2) + |z₂| ^ (p - 2)) * |z₁ - z₂| := by
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 ≤ p - 2 := by linarith
  let M : ℝ := (p - 1) * (|z₁| ^ (p - 2) + |z₂| ^ (p - 2))
  have hM : 0 ≤ M := by positivity
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y : ℝ ↦ |y| ^ (p - 2) * y)
    (f' := fun y : ℝ ↦ (p - 1) * |y| ^ (p - 2))
    (s := Set.uIcc z₁ z₂)
    (fun y _ ↦ (hasDerivAt_signed_rpow_sub_one hp y).hasDerivWithinAt)
    (fun y hy ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp1,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
      have hy_max : |y| ≤ max |z₁| |z₂| := by
        rcases Set.mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_le]
          refine ⟨?_, h2.trans ((le_abs_self z₂).trans (le_max_right _ _))⟩
          have : -max |z₁| |z₂| ≤ -|z₁| := neg_le_neg (le_max_left _ _)
          linarith [neg_abs_le z₁]
        · rw [abs_le]
          refine ⟨?_, h2.trans ((le_abs_self z₁).trans (le_max_left _ _))⟩
          have : -max |z₁| |z₂| ≤ -|z₂| := neg_le_neg (le_max_right _ _)
          linarith [neg_abs_le z₂]
      have hpow : |y| ^ (p - 2) ≤ |z₁| ^ (p - 2) + |z₂| ^ (p - 2) := by
        rcases le_total |z₁| |z₂| with h12 | h21
        · rw [max_eq_right h12] at hy_max
          exact (Real.rpow_le_rpow (abs_nonneg y) hy_max hp2).trans
            (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg z₁) _))
        · rw [max_eq_left h21] at hy_max
          exact (Real.rpow_le_rpow (abs_nonneg y) hy_max hp2).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg z₂) _))
      exact mul_le_mul_of_nonneg_left hpow hp1.le)
    (convex_uIcc z₁ z₂) Set.right_mem_uIcc Set.left_mem_uIcc
  simpa only [Real.norm_eq_abs, M] using hmvt

/-- Subquadratic signed-power Hölder bound (`1 < p ≤ 2`, `arXiv:2211.12295v2`, Section 3):
`| |z₁|^(p - 2) z₁ - |z₂|^(p - 2) z₂ | ≤ 2 * |z₁ - z₂|^(p - 1)`. -/
theorem abs_rpow_sub_two_mul_sub_le_of_lt_two {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (z₁ z₂ : ℝ) :
    |(|z₁| ^ (p - 2) * z₁ - |z₂| ^ (p - 2) * z₂)| ≤ 2 * |z₁ - z₂| ^ (p - 1) := by
  have hp1_pos : 0 < p - 1 := by linarith
  have hp1_le : p - 1 ≤ 1 := by linarith
  have hp_eq : p - 1 = (p - 2) + 1 := by ring
  have hf_abs : ∀ z : ℝ, |(|z| ^ (p - 2) * z)| = |z| ^ (p - 1) := fun z ↦ by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg z) _),
      ← Real.rpow_add_one' (abs_nonneg z) (by linarith), ← hp_eq]
  have hf_nonneg : ∀ {a b : ℝ}, 0 ≤ b → b ≤ a →
      |(|a| ^ (p - 2) * a - |b| ^ (p - 2) * b)| ≤ |a - b| ^ (p - 1) := by
    intro a b hb hba
    have ha : 0 ≤ a := hb.trans hba
    rw [abs_of_nonneg ha, abs_of_nonneg hb, ← Real.rpow_add_one' ha (by linarith),
      ← Real.rpow_add_one' hb (by linarith), ← hp_eq]
    have hle : b ^ (p - 1) ≤ a ^ (p - 1) := Real.rpow_le_rpow hb hba hp1_pos.le
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hba)]
    have hsub := Real.rpow_add_le_add_rpow (sub_nonneg.mpr hba) hb hp1_pos.le hp1_le
    rw [sub_add_cancel] at hsub
    linarith
  have hmain : ∀ a b : ℝ, b ≤ a →
      |(|a| ^ (p - 2) * a - |b| ^ (p - 2) * b)| ≤ 2 * |a - b| ^ (p - 1) := by
    intro a b hba
    rcases le_total 0 b with hb | hb
    · exact (hf_nonneg hb hba).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _) (by norm_num))
    · rcases le_total 0 a with ha | ha
      · have h1 : |a| ≤ |a - b| := by
          rw [abs_of_nonneg ha, abs_of_nonneg (by linarith)]; linarith
        have h2 : |b| ≤ |a - b| := by
          rw [abs_of_nonpos hb, abs_of_nonneg (by linarith)]; linarith
        calc
          |(|a| ^ (p - 2) * a - |b| ^ (p - 2) * b)|
            ≤ |(|a| ^ (p - 2) * a)| + |(|b| ^ (p - 2) * b)| := abs_sub _ _
          _ = |a| ^ (p - 1) + |b| ^ (p - 1) := by rw [hf_abs, hf_abs]
          _ ≤ |a - b| ^ (p - 1) + |a - b| ^ (p - 1) :=
              add_le_add (Real.rpow_le_rpow (abs_nonneg _) h1 hp1_pos.le)
                (Real.rpow_le_rpow (abs_nonneg _) h2 hp1_pos.le)
          _ = 2 * |a - b| ^ (p - 1) := by ring
      · have hswap :
            |(|a| ^ (p - 2) * a - |b| ^ (p - 2) * b)| =
              |(|(-b)| ^ (p - 2) * (-b) - |(-a)| ^ (p - 2) * (-a))| := by
          rw [abs_neg, abs_neg]; congr 1; ring
        have hdiff : |a - b| = |(-b) - (-a)| := by
          rw [show (-b) - (-a) = a - b by ring]
        rw [hswap, hdiff]
        exact (hf_nonneg (neg_nonneg.mpr ha) (neg_le_neg hba)).trans
          (le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _) (by norm_num))
  rcases le_total z₂ z₁ with h21 | h12
  · exact hmain z₁ z₂ h21
  · rw [abs_sub_comm (|z₁| ^ (p - 2) * z₁), abs_sub_comm z₁ z₂]
    exact hmain z₂ z₁ h12

end SuperquadraticPower

/-! ### 3. Spatial derivatives of the free wave and Picard iterates -/

section PicardSpatialDeriv

/-- Spatial derivative `∂_x (freeWaveDt f g)(x, t) = freeWaveDtx f g x t` when `f ∈ C²(ℝ)` and
`g ∈ C¹(ℝ)`. -/
theorem hasDerivAt_freeWaveDt_space {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (x t : ℝ) :
    HasDerivAt (fun y ↦ freeWaveDt f g y t) (freeWaveDtx f g x t) x := by
  have hf1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hdf_p : HasDerivAt (fun y ↦ deriv f (y + t)) (deriv (deriv f) (x + t)) x := by
    have h1 := (hf1.differentiable one_ne_zero (x + t)).hasDerivAt.comp x
      ((hasDerivAt_id x).add_const t)
    simpa only [Function.comp_def, id_eq, mul_one] using h1
  have hdf_m : HasDerivAt (fun y ↦ deriv f (y - t)) (deriv (deriv f) (x - t)) x := by
    have h1 := (hf1.differentiable one_ne_zero (x - t)).hasDerivAt.comp x
      ((hasDerivAt_id x).sub_const t)
    simpa only [Function.comp_def, id_eq, mul_one] using h1
  have hdg_p : HasDerivAt (fun y ↦ g (y + t)) (deriv g (x + t)) x := by
    have h1 := (hg.differentiable one_ne_zero (x + t)).hasDerivAt.comp x
      ((hasDerivAt_id x).add_const t)
    simpa only [Function.comp_def, id_eq, mul_one] using h1
  have hdg_m : HasDerivAt (fun y ↦ g (y - t)) (deriv g (x - t)) x := by
    have h1 := (hg.differentiable one_ne_zero (x - t)).hasDerivAt.comp x
      ((hasDerivAt_id x).sub_const t)
    simpa only [Function.comp_def, id_eq, mul_one] using h1
  have heq : (fun y ↦ freeWaveDt f g y t) =
      fun y ↦ 2⁻¹ * (deriv f (y + t) - deriv f (y - t) + g (y + t) + g (y - t)) := by
    ext y
    exact freeWaveDt_def f g y t
  rw [heq, freeWaveDtx_def]
  exact (((hdf_p.sub hdf_m).add hdg_p).add hdg_m).const_mul 2⁻¹

/-- Joint continuity of `freeWaveDtx f g` on `ℝ × [0, T]` when `f ∈ C²(ℝ)` and `g ∈ C¹(ℝ)`. -/
theorem continuousOn_freeWaveDtx_strip {T : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    ContinuousOn (Function.uncurry (freeWaveDtx f g)) (Set.univ ×ˢ Set.Icc 0 T) := by
  have hf1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hf2_cont : Continuous (deriv (deriv f)) := hf1.continuous_deriv_one
  have hg1_cont : Continuous (deriv g) := hg.continuous_deriv_one
  have heq : Function.uncurry (freeWaveDtx f g) =
      fun q : ℝ × ℝ ↦ 2⁻¹ * (deriv (deriv f) (q.1 + q.2) - deriv (deriv f) (q.1 - q.2) +
        deriv g (q.1 + q.2) + deriv g (q.1 - q.2)) := by
    ext ⟨x, t⟩
    exact freeWaveDtx_def f g x t
  rw [heq]
  exact (continuous_const.mul
    ((((hf2_cont.comp (continuous_fst.add continuous_snd)).sub
      (hf2_cont.comp (continuous_fst.sub continuous_snd))).add
      (hg1_cont.comp (continuous_fst.add continuous_snd))).add
      (hg1_cont.comp (continuous_fst.sub continuous_snd)))).continuousOn

/-- Pointwise bound `|freeWaveDtx f g x t| ≤ Mf₂ + Mg₁` from bounds on `f''` and `g'`. -/
theorem abs_freeWaveDtx_le_of_bounds {Mf₂ Mg₁ : ℝ} {f g : ℝ → ℝ}
    (hMf₂ : ∀ z : ℝ, |deriv (deriv f) z| ≤ Mf₂) (hMg₁ : ∀ z : ℝ, |deriv g z| ≤ Mg₁)
    (x t : ℝ) :
    |freeWaveDtx f g x t| ≤ Mf₂ + Mg₁ := by
  rw [freeWaveDtx_def, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  have h1 : |deriv (deriv f) (x + t) - deriv (deriv f) (x - t) +
      deriv g (x + t) + deriv g (x - t)| ≤ 2 * (Mf₂ + Mg₁) := by
    calc
      |deriv (deriv f) (x + t) - deriv (deriv f) (x - t) +
          deriv g (x + t) + deriv g (x - t)|
        ≤ |deriv (deriv f) (x + t) - deriv (deriv f) (x - t) + deriv g (x + t)| +
            |deriv g (x - t)| := abs_add_le _ _
      _ ≤ |deriv (deriv f) (x + t) - deriv (deriv f) (x - t)| +
            |deriv g (x + t)| + |deriv g (x - t)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (|deriv (deriv f) (x + t)| + |deriv (deriv f) (x - t)|) +
            |deriv g (x + t)| + |deriv g (x - t)| :=
          add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
      _ ≤ (Mf₂ + Mf₂) + Mg₁ + Mg₁ :=
          add_le_add (add_le_add (add_le_add (hMf₂ _) (hMf₂ _)) (hMg₁ _)) (hMg₁ _)
      _ = 2 * (Mf₂ + Mg₁) := by ring
  linarith

/-- Every Picard iterate `picardSeq p a b eps f g n` is `C¹` (`ContDiffOn ℝ 1`) on `ℝ × [0, T]`
and vanishes outside `|x| ≤ t + R` whenever `1 < p`, `0 < T`, `(f, g) ∈ C² × C¹`. -/
theorem picardSeq_contDiffOn_and_supp {p a b eps R T : ℝ} (hp : 1 < p) (hT : 0 < T)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R) :
    ∀ n : ℕ,
      ContDiffOn ℝ 1 (Function.uncurry (picardSeq p a b eps f g n)) (Set.univ ×ˢ Set.Icc 0 T) ∧
        ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → picardSeq p a b eps f g n x t = 0 := by
  have hsupp := picardSeq_continuousOn_and_supp (p := p) (a := a) (b := b) (eps := eps)
    hp hT.le hf.of_succ hg.continuous hf_supp hg_supp
  have hf1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hfw_cd : ContDiff ℝ 1 (Function.uncurry (freeWaveDt f g)) := by
    have heq : Function.uncurry (freeWaveDt f g) =
        fun q : ℝ × ℝ ↦ 2⁻¹ * (deriv f (q.1 + q.2) - deriv f (q.1 - q.2) +
          g (q.1 + q.2) + g (q.1 - q.2)) := by
      ext ⟨x, t⟩
      exact freeWaveDt_def f g x t
    rw [heq]
    exact contDiff_const.mul
      ((((hf1.comp (contDiff_fst.add contDiff_snd)).sub
        (hf1.comp (contDiff_fst.sub contDiff_snd))).add
        (hg.comp (contDiff_fst.add contDiff_snd))).add
        (hg.comp (contDiff_fst.sub contDiff_snd)))
  intro n
  refine ⟨?_, (hsupp n).2⟩
  induction n with
  | zero =>
    have heq : Function.uncurry (picardSeq p a b eps f g 0) = fun _ : ℝ × ℝ ↦ (0 : ℝ) := by
      ext ⟨x, t⟩
      simp [picardSeq_zero]
    rw [heq]
    exact contDiffOn_const
  | succ n ih =>
    have heq : Function.uncurry (picardSeq p a b eps f g (n + 1)) =
        Function.uncurry (duhamelDtOp a b
          (fun y s ↦ |picardSeq p a b eps f g n y s + eps * freeWaveDt f g y s| ^ p)) := by
      ext ⟨x, t⟩
      simp [picardSeq_succ]
    rw [heq]
    exact contDiffOn_duhamelDtOp hp hT (ih.add (contDiffOn_const.mul hfw_cd.contDiffOn))

/-- Explicit spatial derivative recursion for `picardSeq p a b eps f g (n + 1)` on `ℝ × [0, T]`. -/
theorem deriv_picardSeq_succ {p a b eps R T : ℝ} (hp : 1 < p) (hT : 0 < T)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (n : ℕ) (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    deriv (fun z ↦ picardSeq p a b eps f g (n + 1) z t) x =
      p * duhamelDtOp a b
        (fun y s ↦
          |picardSeq p a b eps f g n y s + eps * freeWaveDt f g y s| ^ (p - 2) *
            (picardSeq p a b eps f g n y s + eps * freeWaveDt f g y s) *
            (deriv (fun z ↦ picardSeq p a b eps f g n z s) y +
              eps * freeWaveDtx f g y s)) x t -
        (1 + a) * duhamelDtOp (a + 1) b
          (fun y s ↦
            |picardSeq p a b eps f g n y s + eps * freeWaveDt f g y s| ^ p *
              (y / jBracket y) * ((s + jBracket y) / jBracket (s + jBracket y))) x t +
        (1 + b) * duhamelDtOp a (b + 1)
          (fun y s ↦
            |picardSeq p a b eps f g n y s + eps * freeWaveDt f g y s| ^ p *
              (y / jBracket y) * ((s - jBracket y) / jBracket (s - jBracket y))) x t := by
  have hcd := (picardSeq_contDiffOn_and_supp (p := p) (a := a) (b := b) (eps := eps)
    hp hT hf hg hf_supp hg_supp n).1
  have hf1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hfw_cd : ContDiff ℝ 1 (Function.uncurry (freeWaveDt f g)) := by
    have heq : Function.uncurry (freeWaveDt f g) =
        fun q : ℝ × ℝ ↦ 2⁻¹ * (deriv f (q.1 + q.2) - deriv f (q.1 - q.2) +
          g (q.1 + q.2) + g (q.1 - q.2)) := by
      ext ⟨z, s⟩
      exact freeWaveDt_def f g z s
    rw [heq]
    exact contDiff_const.mul
      ((((hf1.comp (contDiff_fst.add contDiff_snd)).sub
        (hf1.comp (contDiff_fst.sub contDiff_snd))).add
        (hg.comp (contDiff_fst.add contDiff_snd))).add
        (hg.comp (contDiff_fst.sub contDiff_snd)))
  let V : ℝ → ℝ → ℝ := fun y s ↦ picardSeq p a b eps f g n y s + eps * freeWaveDt f g y s
  have hV_cd : ContDiffOn ℝ 1 (Function.uncurry V) (Set.univ ×ˢ Set.Icc 0 T) :=
    hcd.add (contDiffOn_const.mul hfw_cd.contDiffOn)
  have hsucc_eq : (fun z ↦ picardSeq p a b eps f g (n + 1) z t) =
      fun z ↦ duhamelDtOp a b (fun y s ↦ |V y s| ^ p) z t := by
    ext z
    simp [picardSeq_succ, V]
  rw [hsucc_eq, deriv_duhamelDtOp_rpow_space hp hT hV_cd x ht]
  have hderiv_V : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
      deriv (fun z ↦ V z s) y =
        deriv (fun z ↦ picardSeq p a b eps f g n z s) y + eps * freeWaveDtx f g y s := by
    intro y s hs
    have h1 : HasDerivAt (fun z ↦ picardSeq p a b eps f g n z s)
        (deriv (fun z ↦ picardSeq p a b eps f g n z s) y) y := by
      have hline : HasFDerivWithinAt (fun w : ℝ ↦ (w, s))
          ((ContinuousLinearMap.id ℝ ℝ).prod 0) Set.univ y :=
        HasFDerivWithinAt.prodMk (hasFDerivWithinAt_id y Set.univ)
          (hasFDerivWithinAt_const s y Set.univ)
      have hcomp := HasFDerivWithinAt.comp y
        (hcd.differentiableOn one_ne_zero (y, s) ⟨Set.mem_univ y, hs⟩).hasFDerivWithinAt hline
        (fun w _ ↦ show (w, s) ∈ Set.univ ×ˢ Set.Icc 0 T from ⟨Set.mem_univ w, hs⟩)
      exact (hasDerivWithinAt_univ.mp hcomp.hasDerivWithinAt).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun z ↦ eps * freeWaveDt f g z s) (eps * freeWaveDtx f g y s) y :=
      (hasDerivAt_freeWaveDt_space hf hg y s).const_mul eps
    exact (h1.add h2).deriv
  have hterm1_eq :
      duhamelDtOp a b (fun y s ↦ |V y s| ^ (p - 2) * V y s * deriv (fun z ↦ V z s) y) x t =
        duhamelDtOp a b
          (fun y s ↦ |V y s| ^ (p - 2) * V y s *
            (deriv (fun z ↦ picardSeq p a b eps f g n z s) y + eps * freeWaveDtx f g y s)) x t := by
    rw [duhamelDtOp_def, duhamelDtOp_def]
    congr 1
    · congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hs
      rw [hderiv_V _ s ⟨hs.1, hs.2.trans ht.2⟩]
    · congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hs
      rw [hderiv_V _ s ⟨hs.1, hs.2.trans ht.2⟩]
  rw [hterm1_eq]

/-- Joint continuity and cone support `|x| ≤ t + R` for the spatial derivatives of `picardSeq`. -/
theorem deriv_picardSeq_continuousOn_and_supp {p a b eps R T : ℝ} (hp : 1 < p) (hT : 0 < T)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (n : ℕ) :
    ContinuousOn
        (Function.uncurry fun x t ↦ deriv (fun z ↦ picardSeq p a b eps f g n z t) x)
        (Set.univ ×ˢ Set.Icc 0 T) ∧
      ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| →
        deriv (fun z ↦ picardSeq p a b eps f g n z t) x = 0 := by
  have hreg := picardSeq_contDiffOn_and_supp (p := p) (a := a) (b := b) (eps := eps)
    hp hT hf hg hf_supp hg_supp n
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc 0 T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hU_diff : DifferentiableOn ℝ (Function.uncurry (picardSeq p a b eps f g n)) S :=
    hreg.1.differentiableOn one_ne_zero
  have hDU_cont : ContinuousOn
      (fderivWithin ℝ (Function.uncurry (picardSeq p a b eps f g n)) S) S :=
    hreg.1.continuousOn_fderivWithin hS le_rfl
  have hdx_eq : ∀ q ∈ S,
      deriv (fun z ↦ picardSeq p a b eps f g n z q.2) q.1 =
        fderivWithin ℝ (Function.uncurry (picardSeq p a b eps f g n)) S q (1, 0) := by
    intro ⟨y, s⟩ hq
    have hline : HasFDerivWithinAt (fun z : ℝ ↦ (z, s))
        ((ContinuousLinearMap.id ℝ ℝ).prod 0) Set.univ y :=
      HasFDerivWithinAt.prodMk (hasFDerivWithinAt_id y Set.univ)
        (hasFDerivWithinAt_const s y Set.univ)
    have hcomp := HasFDerivWithinAt.comp y
      (hU_diff (y, s) hq).hasFDerivWithinAt hline
      (fun z _ ↦ show (z, s) ∈ S from ⟨Set.mem_univ z, hq.2⟩)
    simpa [Function.comp_def] using (hasDerivWithinAt_univ.mp hcomp.hasDerivWithinAt).deriv
  refine ⟨?_, ?_⟩
  · have hcont_pair : ContinuousOn
        (fun q : ℝ × ℝ ↦
          fderivWithin ℝ (Function.uncurry (picardSeq p a b eps f g n)) S q (1, 0)) S :=
      (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp_continuousOn hDU_cont
    exact hcont_pair.congr fun q hq ↦ hdx_eq q hq
  · intro x t ht hx
    let U_open : Set ℝ := {z : ℝ | t + R < |z|}
    have hopen : IsOpen U_open := isOpen_lt continuous_const continuous_abs
    have hmem : x ∈ U_open := hx
    have heq : Set.EqOn (fun z ↦ picardSeq p a b eps f g n z t) (fun _ ↦ (0 : ℝ)) U_open :=
      fun z hz ↦ hreg.2 z t ht hz
    have hzero : deriv (fun z ↦ picardSeq p a b eps f g n z t) x = deriv (fun _ : ℝ ↦ (0 : ℝ)) x :=
      Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) heq)
    simpa using hzero

end PicardSpatialDeriv

end Papers.arxiv_2211_12295

end
