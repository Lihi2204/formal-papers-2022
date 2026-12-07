module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Nishiyama, "On Relations Between
   Tight Bounds for Symmetric $f$-Divergences and Binary Divergences", arXiv:2210.09571 (v2),
   https://arxiv.org/abs/2210.09571. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09571.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Binary $f$-Divergence Monotonicity and Concavity of $G^2$ and $G$ (Lemma 1)

Formalizes Lemma 1 (eqs. 14–19, lines 190–230) and the concavity of $G$ used in Remark 1
(eq. 286) of Tomohiro Nishiyama, *On Relations Between Tight Bounds for Symmetric
$f$-Divergences and Binary Divergences* (`arXiv:2210.09571v2`):

* `binaryRatio`: `v(t) := (1 - t) / (1 + t)` (eq. 201).
* `hasDerivAt_binaryFDivReal`: first derivative identity for `g(t) = binaryFDivReal f t` on
  `(-1, 1)` (eq. 199 / `pr1_5`).
* `deriv_binaryFDivReal_pos`: strict positivity `0 < deriv (binaryFDivReal f) t` for `t ∈ (0, 1)`
  under strict convexity of `f` (eq. 206 / `pr1_7`).
* `strictMonoOn_binaryFDivReal`, `continuousOn_binaryFDivReal`,
  `tendsto_ofReal_binaryFDivReal_nhdsLT_one`, `binaryFDiv_monoOn`: strict monotonicity and
  continuity of `g` on `[0, 1)` and monotonicity of `binaryFDiv f` on `[0, 1]`.
* `binaryFDivInv`: the inverse function `G : ℝ → ℝ` on `[0, ∞)` (clamped at `1` above
  `(binaryFDiv f 1).toReal` when finite).
* `hasDerivAt_deriv_sq_binaryFDivInv`, `concaveOn_sq_binaryFDivInv`, `concaveOn_binaryFDivInv`:
  second derivative identity (eq. 223 / `pr1_4`) and concavity of `G(T)^2` (Lemma 1, eq. 228)
  on `[0, ∞)` when `t ↦ deriv (binaryFDivReal f) t / t` is monotone on `(0, 1)`, together with
  unconditional concavity of `G(T)` (Remark 1, eq. 286) and convexity/monotonicity of `g`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2210_09571

/-! ### Ratio `v(t)` and first derivative of `binaryFDivReal` (eqs. 199–206) -/

section BinaryDerivatives

/-- Ratio function `v(t) := (1 - t) / (1 + t)` in Lemma 1 (eq. 201). -/
noncomputable def binaryRatio (t : ℝ) : ℝ := (1 - t) / (1 + t)

/-- Definitional unfolding of `binaryRatio`. -/
theorem binaryRatio_def (t : ℝ) : binaryRatio t = (1 - t) / (1 + t) := by rfl

/-- Evaluation of `binaryRatio` at `-t`. -/
theorem binaryRatio_neg (t : ℝ) : binaryRatio (-t) = (1 + t) / (1 - t) := by
  rw [binaryRatio_def]; ring

/-- Positivity of `binaryRatio t` for `t ∈ (-1, 1)`. -/
theorem binaryRatio_pos {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : 0 < binaryRatio t := by
  rw [binaryRatio_def]
  have h1 : 0 < 1 - t := by linarith [ht.2]
  have h2 : 0 < 1 + t := by linarith [ht.1]
  positivity

/-- Positivity of `binaryRatio (-t)` for `t ∈ (-1, 1)`. -/
theorem binaryRatio_neg_pos {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : 0 < binaryRatio (-t) :=
  binaryRatio_pos ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Ordering `binaryRatio t < binaryRatio (-t)` for `t ∈ (0, 1)`. -/
theorem binaryRatio_lt_binaryRatio_neg {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    binaryRatio t < binaryRatio (-t) := by
  rw [binaryRatio_def, binaryRatio_neg, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Difference identity `v(t) - v(-t) = -4 * t / (1 - t ^ 2)` for `t ≠ ±1`. -/
theorem binaryRatio_sub_binaryRatio_neg {t : ℝ} (ht1 : t ≠ 1) (htm1 : t ≠ -1) :
    binaryRatio t - binaryRatio (-t) = -4 * t / (1 - t ^ 2) := by
  have h1 : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  have h2 : 1 + t ≠ 0 := by intro h; exact htm1 (by linarith)
  have h3 : 1 - t ^ 2 ≠ 0 := by
    intro h
    have hfac : (1 - t) * (1 + t) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with ha | hb
    · exact h1 ha
    · exact h2 hb
  rw [binaryRatio_def, binaryRatio_neg]
  field_simp [h1, h2, h3]; ring

private lemma hasDerivAt_binaryRatio {t : ℝ} (htm1 : t ≠ -1) :
    HasDerivAt binaryRatio (-2 / (1 + t) ^ 2) t := by
  have h1 : 1 + t ≠ 0 := by intro h; exact htm1 (by linarith)
  convert ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div
    ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)) h1 using 1
  · ext s; rfl
  · simp only [Pi.sub_apply, Pi.add_apply, id_eq]; field_simp [h1]; ring

private lemma hasDerivAt_binaryRatio_neg {t : ℝ} (ht1 : t ≠ 1) :
    HasDerivAt (fun s ↦ binaryRatio (-s)) (2 / (1 - t) ^ 2) t := by
  have h1 : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  convert ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).div
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)) h1 using 1
  · ext s; exact binaryRatio_neg s
  · simp only [Pi.sub_apply, Pi.add_apply, id_eq]; field_simp [h1]; ring

/-- **First derivative formula for `g(t) = binaryFDivReal f t`** on `(-1, 1)` (eq. 199 / `pr1_5`):
`g'(t) = (1 / 2) * (f(v(t)) - f(v(-t))) + (1 / (1 - t)) * f'(v(-t)) - (1 / (1 + t)) * f'(v(t))`. -/
theorem hasDerivAt_binaryFDivReal {f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (binaryFDivReal f)
      ((1 / 2 : ℝ) * (f (binaryRatio t) - f (binaryRatio (-t))) +
        (1 / (1 - t)) * deriv f (binaryRatio (-t)) -
        (1 / (1 + t)) * deriv f (binaryRatio t)) t := by
  have ht1 : t ≠ 1 := ht.2.ne
  have htm1 : t ≠ -1 := ht.1.ne'
  have h1mt : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  have h1pt : 1 + t ≠ 0 := by intro h; exact htm1 (by linarith)
  have hfv : HasDerivAt (fun s ↦ f (binaryRatio s))
      (deriv f (binaryRatio t) * (-2 / (1 + t) ^ 2)) t :=
    ((hf_diff (binaryRatio t) (binaryRatio_pos ht)).differentiableAt
      (Ioi_mem_nhds (binaryRatio_pos ht))).hasDerivAt.comp t (hasDerivAt_binaryRatio htm1)
  have hfvn : HasDerivAt (fun s ↦ f (binaryRatio (-s)))
      (deriv f (binaryRatio (-t)) * (2 / (1 - t) ^ 2)) t :=
    ((hf_diff (binaryRatio (-t)) (binaryRatio_neg_pos ht)).differentiableAt
      (Ioi_mem_nhds (binaryRatio_neg_pos ht))).hasDerivAt.comp t
      (hasDerivAt_binaryRatio_neg ht1)
  have hw1 : HasDerivAt (fun s : ℝ ↦ (1 - s) / 2) (-1 / 2 : ℝ) t :=
    (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div_const (2 : ℝ)).congr_deriv
      (by norm_num)
  have hw2 : HasDerivAt (fun s : ℝ ↦ (1 + s) / 2) (1 / 2 : ℝ) t :=
    (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).div_const (2 : ℝ)).congr_deriv
      (by norm_num)
  have hterm1 : HasDerivAt (fun s ↦ ((1 - s) / 2) * f (binaryRatio (-s)))
      ((-1 / 2 : ℝ) * f (binaryRatio (-t)) +
        ((1 - t) / 2) * (deriv f (binaryRatio (-t)) * (2 / (1 - t) ^ 2))) t :=
    hw1.mul hfvn
  have hterm2 : HasDerivAt (fun s ↦ ((1 + s) / 2) * f (binaryRatio s))
      ((1 / 2 : ℝ) * f (binaryRatio t) +
        ((1 + t) / 2) * (deriv f (binaryRatio t) * (-2 / (1 + t) ^ 2))) t :=
    hw2.mul hfv
  have hfun : binaryFDivReal f = fun s ↦
      ((1 - s) / 2) * f (binaryRatio (-s)) + ((1 + s) / 2) * f (binaryRatio s) := by
    ext s; rw [binaryFDivReal_def, binaryRatio_neg, binaryRatio_def]
  rw [hfun]
  refine (hterm1.add hterm2).congr_deriv ?_
  field_simp [h1mt, h1pt]; ring

/-- Closed-form value of `deriv (binaryFDivReal f) t` for `t ∈ (-1, 1)` (eq. 199 / `pr1_5`). -/
theorem deriv_binaryFDivReal_eq {f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (binaryFDivReal f) t =
      (1 / 2 : ℝ) * (f (binaryRatio t) - f (binaryRatio (-t))) +
        (1 / (1 - t)) * deriv f (binaryRatio (-t)) -
        (1 / (1 + t)) * deriv f (binaryRatio t) :=
  (hasDerivAt_binaryFDivReal hf_diff ht).deriv

/-- **Strict positivity of `deriv (binaryFDivReal f) t`** on `(0, 1)` (eq. 206 / `pr1_7`):
for `t ∈ (0, 1)` and strictly convex differentiable `f` on `(0, ∞)`,
`deriv (binaryFDivReal f) t > (1 / (1 + t)) * (f'(v(-t)) - f'(v(t))) > 0`. -/
theorem deriv_binaryFDivReal_gt {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (1 / (1 + t)) * (deriv f (binaryRatio (-t)) - deriv f (binaryRatio t)) <
        deriv (binaryFDivReal f) t ∧
      0 < deriv (binaryFDivReal f) t := by
  have ht_sym : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have hvp : 0 < binaryRatio t := binaryRatio_pos ht_sym
  have hvn : 0 < binaryRatio (-t) := binaryRatio_neg_pos ht_sym
  have hvlt : binaryRatio t < binaryRatio (-t) := binaryRatio_lt_binaryRatio_neg ht.1 ht.2
  have hdy : DifferentiableAt ℝ f (binaryRatio (-t)) :=
    (hf_diff (binaryRatio (-t)) hvn).differentiableAt (Ioi_mem_nhds hvn)
  have hslope := hf.slope_lt_deriv hvp hvn hvlt hdy
  rw [slope_def_field] at hslope
  have hsub_pos : 0 < binaryRatio (-t) - binaryRatio t := sub_pos.mpr hvlt
  have htan : deriv f (binaryRatio (-t)) * (binaryRatio t - binaryRatio (-t)) <
      f (binaryRatio t) - f (binaryRatio (-t)) := by
    have hmul := (div_lt_iff₀ hsub_pos).mp hslope
    linarith
  have h1mt : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
  have h1pt : 1 + t ≠ 0 := by linarith [ht.1]
  have h1mt2 : 1 - t ^ 2 ≠ 0 := by
    intro h
    have hfac : (1 - t) * (1 + t) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with ha | hb
    · exact h1mt ha
    · exact h1pt hb
  have hid : (1 / 2 : ℝ) * (deriv f (binaryRatio (-t)) * (binaryRatio t - binaryRatio (-t))) +
      (1 / (1 - t)) * deriv f (binaryRatio (-t)) - (1 / (1 + t)) * deriv f (binaryRatio t) =
      (1 / (1 + t)) * (deriv f (binaryRatio (-t)) - deriv f (binaryRatio t)) := by
    rw [binaryRatio_sub_binaryRatio_neg ht.2.ne (by linarith [ht.1])]
    field_simp [h1mt, h1pt, h1mt2]; ring
  have hgt1 : (1 / (1 + t)) * (deriv f (binaryRatio (-t)) - deriv f (binaryRatio t)) <
      deriv (binaryFDivReal f) t := by
    rw [deriv_binaryFDivReal_eq hf_diff ht_sym, ← hid]
    linarith
  have hmono_deriv : StrictMonoOn (deriv f) (Set.Ioi 0) :=
    hf.strictMonoOn_deriv fun x hx ↦ (hf_diff x hx).differentiableAt (Ioi_mem_nhds hx)
  have hd_lt : deriv f (binaryRatio t) < deriv f (binaryRatio (-t)) :=
    hmono_deriv hvp hvn hvlt
  have hpos_rhs : 0 < (1 / (1 + t)) * (deriv f (binaryRatio (-t)) - deriv f (binaryRatio t)) :=
    mul_pos (one_div_pos.mpr (by linarith [ht.1])) (sub_pos.mpr hd_lt)
  exact ⟨hgt1, hpos_rhs.trans hgt1⟩

/-- Positivity `0 < deriv (binaryFDivReal f) t` for `t ∈ (0, 1)` (eq. 206). -/
theorem deriv_binaryFDivReal_pos {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < deriv (binaryFDivReal f) t :=
  (deriv_binaryFDivReal_gt hf hf_diff ht).2

end BinaryDerivatives

/-! ### Continuity, strict monotonicity, and boundary convergence of `g` on `[0, 1)` -/

section MonotonicityAndImage

/-- Continuity of `binaryFDivReal f` on `[0, 1)`. -/
theorem continuousOn_binaryFDivReal {f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) :
    ContinuousOn (binaryFDivReal f) (Set.Ico (0 : ℝ) 1) := by
  intro t ht
  have ht_sym : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  exact (hasDerivAt_binaryFDivReal hf_diff ht_sym).continuousAt.continuousWithinAt

/-- Strict monotonicity of `binaryFDivReal f` on `[0, 1)` (Lemma 1, eq. 192). -/
theorem strictMonoOn_binaryFDivReal {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) :
    StrictMonoOn (binaryFDivReal f) (Set.Ico (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) (continuousOn_binaryFDivReal hf_diff) ?_
  rw [interior_Ico]
  exact fun _ ht ↦ deriv_binaryFDivReal_pos hf hf_diff ht

/-- Nonnegativity `0 ≤ binaryFDivReal f t` for `t ∈ [0, 1)` when `f 1 = 0`. -/
theorem binaryFDivReal_nonneg {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 ≤ binaryFDivReal f t := by
  rcases ht0.eq_or_lt with rfl | hpos
  · simp [hf1]
  · rw [← binaryFDivReal_zero hf1]
    exact ((strictMonoOn_binaryFDivReal hf hf_diff) ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ hpos).le

/-- Boundary convergence `ENNReal.ofReal (binaryFDivReal f t) → binaryFDiv f 1` as `t → 1⁻`
for any convex `f` on `(0, ∞)` with `f 1 = 0`. -/
theorem tendsto_ofReal_binaryFDivReal_nhdsLT_one {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) :
    Tendsto (fun t : ℝ ↦ ENNReal.ofReal (binaryFDivReal f t)) (𝓝[<] 1) (𝓝 (binaryFDiv f 1)) := by
  set a := fDivSubgrad f
  have ha : ∀ u > 0, a * (u - 1) ≤ f u := fun u hu ↦ fDivSubgrad_spec hf hf1 hu
  have h1_eq : binaryFDiv f 1 =
      fDivShifted (fDivDual f) (-a) 0 + fDivShifted f a 0 := by
    rw [binaryFDiv_def, binaryMeasureLeft_def, binaryMeasureRight_def,
      perspectiveFDiv_fintype_of_subgrad hf hf1 ha _ _ (by rw [measure_univ, measure_univ]),
      Fintype.sum_bool]
    have hlt : (bernoulliMeasure true false (binaryWeightLeft 1)).real ({true} : Set Bool) =
        0 := by
      rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (MeasurableSet.singleton true) rfl
        (by decide), binaryWeightLeft_coe_of_mem_Icc ⟨zero_le_one, le_rfl⟩]
      ring
    have hlf : (bernoulliMeasure true false (binaryWeightLeft 1)).real ({false} : Set Bool) =
        1 := by
      rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (MeasurableSet.singleton false)
        (by decide) rfl, binaryWeightLeft_coe_of_mem_Icc ⟨zero_le_one, le_rfl⟩]
      ring
    have hrt : (bernoulliMeasure true false (binaryWeightRight 1)).real ({true} : Set Bool) =
        1 := by
      rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (MeasurableSet.singleton true) rfl
        (by decide), binaryWeightRight_coe_of_mem_Icc ⟨zero_le_one, le_rfl⟩]
      ring
    have hrf : (bernoulliMeasure true false (binaryWeightRight 1)).real ({false} : Set Bool) =
        0 := by
      rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (MeasurableSet.singleton false)
        (by decide) rfl, binaryWeightRight_coe_of_mem_Icc ⟨zero_le_one, le_rfl⟩]
      ring
    rw [hlt, hlf, hrt, hrf,
      perspectiveFDivIntegrand_of_pos_right f a 0 zero_lt_one, zero_div,
      perspectiveFDivIntegrand_of_nonpos_right_of_pos_left f a zero_lt_one le_rfl,
      ENNReal.ofReal_one, one_mul, one_mul, add_comm]
  rw [h1_eq]
  have hev : (fun t : ℝ ↦ ENNReal.ofReal (binaryFDivReal f t)) =ᶠ[𝓝[<] 1]
      fun t : ℝ ↦
        ENNReal.ofReal ((1 + t) / 2) * fDivShifted (fDivDual f) (-a) ((1 - t) / (1 + t)) +
        ENNReal.ofReal ((1 + t) / 2) * fDivShifted f a ((1 - t) / (1 + t)) := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    rw [← binaryFDiv_eq_ofReal_binaryFDivReal hf hf1 ht.1.le ht.2, binaryFDiv_def,
      perspectiveFDiv_fintype_of_subgrad hf hf1 ha _ _ (by rw [measure_univ, measure_univ]),
      Fintype.sum_bool]
    have hlt := binaryMeasureLeft_real_true ⟨ht.1.le, ht.2.le⟩
    have hlf := binaryMeasureLeft_real_false ⟨ht.1.le, ht.2.le⟩
    have hrt := binaryMeasureRight_real_true ⟨ht.1.le, ht.2.le⟩
    have hrf := binaryMeasureRight_real_false ⟨ht.1.le, ht.2.le⟩
    have hp1 : 0 < (1 - t) / 2 := by linarith [ht.2]
    have hp2 : 0 < (1 + t) / 2 := by linarith [ht.1]
    rw [hlt, hlf, hrt, hrf,
      perspectiveFDivIntegrand_of_pos_right f a _ hp2,
      ← perspectiveFDivIntegrand_dual f a hp2.le hp1.le,
      perspectiveFDivIntegrand_of_pos_right (fDivDual f) (-a) _ hp2]
    have hdiv : ((1 - t) / 2) / ((1 + t) / 2) = (1 - t) / (1 + t) := by field_simp
    rw [hdiv, add_comm]
  refine Tendsto.congr' hev.symm ?_
  have hr_tend : Tendsto (fun t : ℝ ↦ (1 - t) / (1 + t)) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcat : ContinuousAt (fun t : ℝ ↦ (1 - t) / (1 + t)) 1 :=
        ContinuousAt.div (continuousAt_const.sub continuousAt_id)
          (continuousAt_const.add continuousAt_id) (by norm_num)
      simpa using hcat.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      exact div_pos (by linarith [ht.2]) (by linarith [ht.1])
  have hw_tend : Tendsto (fun t : ℝ ↦ ENNReal.ofReal ((1 + t) / 2)) (𝓝[<] 1) (𝓝 1) := by
    have hlim : Tendsto (fun t : ℝ ↦ ENNReal.ofReal ((1 + t) / 2)) (𝓝 1)
        (𝓝 (ENNReal.ofReal ((1 + 1) / 2))) :=
      (ENNReal.continuous_ofReal.comp ((continuous_const.add continuous_id).div_const 2)).tendsto 1
    simpa using hlim.mono_left nhdsWithin_le_nhds
  have ha_dual : ∀ u > 0, (-a) * (u - 1) ≤ fDivDual f u := fun u hu ↦ fDivDual_subgrad_le ha hu
  have hc1 := (continuousOn_fDivShifted (convexOn_fDivDual hf) (fDivDual_one hf1) ha_dual 0
    (mem_Ici.mpr le_rfl)).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hc2 := (continuousOn_fDivShifted hf hf1 ha 0
    (mem_Ici.mpr le_rfl)).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have ht1 := ENNReal.Tendsto.mul hw_tend (by simp) (hc1.comp hr_tend) (by simp)
  have ht2 := ENNReal.Tendsto.mul hw_tend (by simp) (hc2.comp hr_tend) (by simp)
  simpa using ht1.add ht2

/-- Monotonicity of `binaryFDiv f : ℝ → ℝ≥0∞` on `Set.Icc 0 1` (Lemma 1). -/
theorem binaryFDiv_monoOn {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) :
    MonotoneOn (binaryFDiv f) (Set.Icc (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · rcases ht₂.2.eq_or_lt with rfl | ht₂_lt
    · have ht : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (binaryFDivReal f t)) (𝓝[<] 1)
          (𝓝 (binaryFDiv f 1)) :=
        tendsto_ofReal_binaryFDivReal_nhdsLT_one hf.convexOn hf1
      have hge : ∀ᶠ t in 𝓝[<] (1 : ℝ),
          ENNReal.ofReal (binaryFDivReal f t₁) ≤ ENNReal.ofReal (binaryFDivReal f t) := by
        filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
        exact ENNReal.ofReal_le_ofReal
          ((strictMonoOn_binaryFDivReal hf hf_diff) ⟨ht₁.1, hlt⟩ ⟨by linarith [ht₁.1, ht.1], ht.2⟩
            ht.1).le
      rw [binaryFDiv_eq_ofReal_binaryFDivReal hf.convexOn hf1 ht₁.1 hlt]
      exact ge_of_tendsto ht hge
    · rw [binaryFDiv_eq_ofReal_binaryFDivReal hf.convexOn hf1 ht₁.1 (hlt.trans ht₂_lt),
        binaryFDiv_eq_ofReal_binaryFDivReal hf.convexOn hf1 ht₂.1 ht₂_lt]
      exact ENNReal.ofReal_le_ofReal
        ((strictMonoOn_binaryFDivReal hf hf_diff) ⟨ht₁.1, hlt.trans ht₂_lt⟩
          ⟨ht₂.1, ht₂_lt⟩ hlt).le

/-- Strict inequality `binaryFDiv f t < binaryFDiv f 1` for every `t ∈ [0, 1)`. -/
theorem binaryFDiv_lt_one {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    binaryFDiv f t < binaryFDiv f 1 := by
  set m : ℝ := (t + 1) / 2
  have hm0 : 0 < m := by dsimp [m]; linarith
  have hm1 : m < 1 := by dsimp [m]; linarith
  have htm : t < m := by dsimp [m]; linarith
  have hlt_real : binaryFDivReal f t < binaryFDivReal f m :=
    (strictMonoOn_binaryFDivReal hf hf_diff) ⟨ht0, ht1⟩ ⟨hm0.le, hm1⟩ htm
  have hlt_enn : binaryFDiv f t < binaryFDiv f m := by
    rw [binaryFDiv_eq_ofReal_binaryFDivReal hf.convexOn hf1 ht0 ht1,
      binaryFDiv_eq_ofReal_binaryFDivReal hf.convexOn hf1 hm0.le hm1]
    exact (ENNReal.ofReal_lt_ofReal_iff
      (by linarith [binaryFDivReal_nonneg hf hf1 hf_diff ht0 ht1])).mpr hlt_real
  exact lt_of_lt_of_le hlt_enn
    ((binaryFDiv_monoOn hf hf1 hf_diff) ⟨hm0.le, hm1.le⟩ ⟨zero_le_one, le_rfl⟩ hm1.le)

/-- Intermediate value surjectivity of `binaryFDivReal f` onto `{T | 0 ≤ T ∧ ofReal T < g(1)}`. -/
theorem exists_binaryFDivReal_eq {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    {T : ℝ} (hT0 : 0 ≤ T) (hT1 : ENNReal.ofReal T < binaryFDiv f 1) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1, binaryFDivReal f t = T := by
  rcases hT0.eq_or_lt with rfl | hT_pos
  · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, binaryFDivReal_zero hf1⟩
  · have ht_tend : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (binaryFDivReal f t)) (𝓝[<] 1)
        (𝓝 (binaryFDiv f 1)) :=
      tendsto_ofReal_binaryFDivReal_nhdsLT_one hf.convexOn hf1
    have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), ENNReal.ofReal T < ENNReal.ofReal (binaryFDivReal f t) :=
      ht_tend.eventually (Ioi_mem_nhds hT1)
    obtain ⟨t₁, ht₁_mem, ht₁_gt⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)) hev).exists
    have hT_lt : T < binaryFDivReal f t₁ :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hT_pos.le).mp ht₁_gt
    have hcont : ContinuousOn (binaryFDivReal f) (Set.Icc 0 t₁) :=
      (continuousOn_binaryFDivReal hf_diff).mono (Icc_subset_Ico_right ht₁_mem.2)
    have hmem_ivt : T ∈ Set.Icc (binaryFDivReal f 0) (binaryFDivReal f t₁) := by
      rw [binaryFDivReal_zero hf1]
      exact ⟨hT0, hT_lt.le⟩
    obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_Icc ht₁_mem.1.le hcont hmem_ivt
    exact ⟨t, ⟨ht_icc.1, ht_icc.2.trans_lt ht₁_mem.2⟩, ht_eq⟩

/-- Symmetry `binaryFDivReal f (-t) = binaryFDivReal f t`. -/
theorem binaryFDivReal_neg (f : ℝ → ℝ) (t : ℝ) :
    binaryFDivReal f (-t) = binaryFDivReal f t := by
  simp only [binaryFDivReal_def]
  ring_nf

/-- Convexity of `binaryFDivReal f` on `(-1, 1)` for any convex `f` on `(0, ∞)`. -/
theorem convexOn_binaryFDivReal {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1) (binaryFDivReal f) := by
  refine ⟨convex_Ioo (-1) 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, binaryFDivReal_def]
  set y₁ := (1 - t₁) / 2
  set y₂ := (1 - t₂) / 2
  set x₁ := (1 + t₁) / 2
  set x₂ := (1 + t₂) / 2
  have hy₁ : 0 < y₁ := by dsimp [y₁]; linarith [ht₁.2]
  have hy₂ : 0 < y₂ := by dsimp [y₂]; linarith [ht₂.2]
  have hx₁ : 0 < x₁ := by dsimp [x₁]; linarith [ht₁.1]
  have hx₂ : 0 < x₂ := by dsimp [x₂]; linarith [ht₂.1]
  have hy_eq : (1 - (a * t₁ + b * t₂)) / 2 = a * y₁ + b * y₂ := by
    dsimp [y₁, y₂]; linear_combination -hab / 2
  have hx_eq : (1 + (a * t₁ + b * t₂)) / 2 = a * x₁ + b * x₂ := by
    dsimp [x₁, x₂]; linear_combination -hab / 2
  have hcomb_mem := (convex_Ioo (-1 : ℝ) 1) ht₁ ht₂ ha hb hab
  simp only [smul_eq_mul] at hcomb_mem
  have hy_pos : 0 < a * y₁ + b * y₂ := by rw [← hy_eq]; linarith [hcomb_mem.2]
  have hx_pos : 0 < a * x₁ + b * x₂ := by rw [← hx_eq]; linarith [hcomb_mem.1]
  have h1 : (a * y₁ + b * y₂) * f ((a * x₁ + b * x₂) / (a * y₁ + b * y₂)) ≤
      a * (y₁ * f (x₁ / y₁)) + b * (y₂ * f (x₂ / y₂)) := by
    let α₁ := a * y₁ / (a * y₁ + b * y₂)
    let α₂ := b * y₂ / (a * y₁ + b * y₂)
    have hα₁ : 0 ≤ α₁ := div_nonneg (mul_nonneg ha hy₁.le) hy_pos.le
    have hα₂ : 0 ≤ α₂ := div_nonneg (mul_nonneg hb hy₂.le) hy_pos.le
    have hα_sum : α₁ + α₂ = 1 := by
      dsimp [α₁, α₂]; rw [← add_div, div_self hy_pos.ne']
    have hconv := hf.2 (div_pos hx₁ hy₁) (div_pos hx₂ hy₂) hα₁ hα₂ hα_sum
    have hcomb : α₁ • (x₁ / y₁) + α₂ • (x₂ / y₂) = (a * x₁ + b * x₂) / (a * y₁ + b * y₂) := by
      dsimp [α₁, α₂]
      field_simp [hy₁.ne', hy₂.ne', hy_pos.ne']
    rw [hcomb] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv hy_pos.le
    simp only [smul_eq_mul, α₁, α₂] at hmul
    convert hmul using 1
    field_simp [hy_pos.ne']
  have h2 : (a * x₁ + b * x₂) * f ((a * y₁ + b * y₂) / (a * x₁ + b * x₂)) ≤
      a * (x₁ * f (y₁ / x₁)) + b * (x₂ * f (y₂ / x₂)) := by
    let β₁ := a * x₁ / (a * x₁ + b * x₂)
    let β₂ := b * x₂ / (a * x₁ + b * x₂)
    have hβ₁ : 0 ≤ β₁ := div_nonneg (mul_nonneg ha hx₁.le) hx_pos.le
    have hβ₂ : 0 ≤ β₂ := div_nonneg (mul_nonneg hb hx₂.le) hx_pos.le
    have hβ_sum : β₁ + β₂ = 1 := by
      dsimp [β₁, β₂]; rw [← add_div, div_self hx_pos.ne']
    have hconv := hf.2 (div_pos hy₁ hx₁) (div_pos hy₂ hx₂) hβ₁ hβ₂ hβ_sum
    have hcomb : β₁ • (y₁ / x₁) + β₂ • (y₂ / x₂) = (a * y₁ + b * y₂) / (a * x₁ + b * x₂) := by
      dsimp [β₁, β₂]
      field_simp [hx₁.ne', hx₂.ne', hx_pos.ne']
    rw [hcomb] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv hx_pos.le
    simp only [smul_eq_mul, β₁, β₂] at hmul
    convert hmul using 1
    field_simp [hx_pos.ne']
  have r1 : (1 + t₁) / (1 - t₁) = x₁ / y₁ := by
    dsimp [x₁, y₁]; field_simp [(by linarith [ht₁.2] : (1 - t₁) ≠ 0)]
  have r2 : (1 + t₂) / (1 - t₂) = x₂ / y₂ := by
    dsimp [x₂, y₂]; field_simp [(by linarith [ht₂.2] : (1 - t₂) ≠ 0)]
  have r1' : (1 - t₁) / (1 + t₁) = y₁ / x₁ := by
    dsimp [x₁, y₁]; field_simp [(by linarith [ht₁.1] : (1 + t₁) ≠ 0)]
  have r2' : (1 - t₂) / (1 + t₂) = y₂ / x₂ := by
    dsimp [x₂, y₂]; field_simp [(by linarith [ht₂.1] : (1 + t₂) ≠ 0)]
  have r3 : (1 + (a * t₁ + b * t₂)) / (1 - (a * t₁ + b * t₂)) =
      (a * x₁ + b * x₂) / (a * y₁ + b * y₂) := by
    rw [← hx_eq, ← hy_eq]; field_simp [(by linarith [hcomb_mem.2] : (1 - (a * t₁ + b * t₂)) ≠ 0)]
  have r3' : (1 - (a * t₁ + b * t₂)) / (1 + (a * t₁ + b * t₂)) =
      (a * y₁ + b * y₂) / (a * x₁ + b * x₂) := by
    rw [← hy_eq, ← hx_eq]; field_simp [(by linarith [hcomb_mem.1] : (1 + (a * t₁ + b * t₂)) ≠ 0)]
  rw [hy_eq, hx_eq, r1, r2, r1', r2', r3, r3']
  linarith

/-- Nonnegativity of `binaryFDivReal f` on `(-1, 1)` for any convex `f` on `(0, ∞)` with
`f 1 = 0`. -/
theorem binaryFDivReal_nonneg_of_convex {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    0 ≤ binaryFDivReal f t := by
  have hnt : -t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hconv := (convexOn_binaryFDivReal hf).2 ht hnt (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hzero : (1 / 2 : ℝ) * t + (1 / 2 : ℝ) * (-t) = 0 := by ring
  rw [hzero, binaryFDivReal_zero hf1, binaryFDivReal_neg] at hconv
  linarith

/-- Monotonicity of `binaryFDivReal f` on `[0, 1)` for any convex `f` on `(0, ∞)` with
`f 1 = 0`. -/
theorem monotoneOn_binaryFDivReal_of_convex {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) :
    MonotoneOn (binaryFDivReal f) (Set.Ico (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have ht₂_pos : 0 < t₂ := lt_of_le_of_lt ht₁.1 hlt
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, zero_lt_one⟩
    have ht₂_mem : t₂ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht₂_pos], ht₂.2⟩
    let α := t₁ / t₂
    have hα0 : 0 ≤ α := div_nonneg ht₁.1 ht₂_pos.le
    have hα1 : α ≤ 1 := (div_le_one ht₂_pos).mpr hlt.le
    have hconv := (convexOn_binaryFDivReal hf).2 h0_mem ht₂_mem (sub_nonneg.mpr hα1) hα0
      (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, binaryFDivReal_zero hf1] at hconv
    have hcomb : α * t₂ = t₁ := div_mul_cancel₀ t₁ ht₂_pos.ne'
    rw [hcomb] at hconv
    have hg_nn : 0 ≤ binaryFDivReal f t₂ := binaryFDivReal_nonneg_of_convex hf hf1 ht₂_mem
    exact hconv.trans (mul_le_of_le_one_left hg_nn hα1)

/-- Continuity of `binaryFDivReal f` on `[0, 1)` for any convex `f` on `(0, ∞)`. -/
theorem continuousOn_binaryFDivReal_of_convex {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    ContinuousOn (binaryFDivReal f) (Set.Ico (0 : ℝ) 1) :=
  ((convexOn_binaryFDivReal hf).continuousOn isOpen_Ioo).mono fun _ h ↦
    ⟨by linarith [h.1], h.2⟩

/-- Monotonicity of `binaryFDiv f : ℝ → ℝ≥0∞` on `[0, 1]` for any convex `f` on `(0, ∞)` with
`f 1 = 0`. -/
theorem monotoneOn_binaryFDiv_of_convex {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) :
    MonotoneOn (binaryFDiv f) (Set.Icc (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · rcases ht₂.2.eq_or_lt with rfl | ht₂_lt
    · have ht := tendsto_ofReal_binaryFDivReal_nhdsLT_one hf hf1
      have hge : ∀ᶠ t in 𝓝[<] (1 : ℝ),
          ENNReal.ofReal (binaryFDivReal f t₁) ≤ ENNReal.ofReal (binaryFDivReal f t) := by
        filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
        exact ENNReal.ofReal_le_ofReal
          ((monotoneOn_binaryFDivReal_of_convex hf hf1) ⟨ht₁.1, hlt⟩
            ⟨by linarith [ht₁.1, ht.1], ht.2⟩ ht.1.le)
      rw [binaryFDiv_eq_ofReal_binaryFDivReal hf hf1 ht₁.1 hlt]
      exact ge_of_tendsto ht hge
    · rw [binaryFDiv_eq_ofReal_binaryFDivReal hf hf1 ht₁.1 (hlt.trans ht₂_lt),
        binaryFDiv_eq_ofReal_binaryFDivReal hf hf1 ht₂.1 ht₂_lt]
      exact ENNReal.ofReal_le_ofReal
        ((monotoneOn_binaryFDivReal_of_convex hf hf1) ⟨ht₁.1, hlt.trans ht₂_lt⟩
          ⟨ht₂.1, ht₂_lt⟩ hlt.le)

/-- Existence of a supporting affine line for `binaryFDivReal f` at any `t₀ ∈ (-1, 1)` when `f`
is convex on `(0, ∞)`. -/
theorem exists_subgradient_binaryFDivReal {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ m : ℝ, ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      binaryFDivReal f t₀ + m * (t - t₀) ≤ binaryFDivReal f t := by
  have hconv := convexOn_binaryFDivReal hf
  let S_right : Set ℝ := (fun v ↦ (binaryFDivReal f v - binaryFDivReal f t₀) / (v - t₀)) ''
    Set.Ioo t₀ 1
  have hne : S_right.Nonempty := by
    refine ⟨_, ⟨(t₀ + 1) / 2, ⟨by linarith [ht₀.2], by linarith [ht₀.2]⟩, rfl⟩⟩
  let u₀ := (-1 + t₀) / 2
  have hu₀_mem : u₀ ∈ Set.Ioo (-1 : ℝ) t₀ := ⟨by dsimp [u₀]; linarith [ht₀.1],
    by dsimp [u₀]; linarith [ht₀.1]⟩
  have hslope_eq : ∀ z : ℝ, (binaryFDivReal f z - binaryFDivReal f t₀) / (z - t₀) =
      slope (binaryFDivReal f) t₀ z := fun z ↦ (slope_def_field _ _ _).symm
  have hbdd : BddBelow S_right := by
    refine ⟨(binaryFDivReal f u₀ - binaryFDivReal f t₀) / (u₀ - t₀), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    rw [hslope_eq u₀, hslope_eq v]
    exact hconv.slope_mono ht₀
      ⟨⟨hu₀_mem.1, hu₀_mem.2.trans ht₀.2⟩, hu₀_mem.2.ne⟩
      ⟨⟨ht₀.1.trans hv.1, hv.2⟩, hv.1.ne'⟩
      (hu₀_mem.2.trans hv.1).le
  refine ⟨sInf S_right, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have hslope_le : (binaryFDivReal f t - binaryFDivReal f t₀) / (t - t₀) ≤ sInf S_right := by
      refine le_csInf hne ?_
      rintro _ ⟨v, hv, rfl⟩
      dsimp only
      rw [hslope_eq t, hslope_eq v]
      exact hconv.slope_mono ht₀ ⟨ht, hlt.ne⟩
        ⟨⟨ht₀.1.trans hv.1, hv.2⟩, hv.1.ne'⟩ (hlt.trans hv.1).le
    have hmul := mul_le_mul_of_nonpos_right hslope_le (sub_neg.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne)] at hmul
    linarith
  · simp
  · have hle_slope : sInf S_right ≤ (binaryFDivReal f t - binaryFDivReal f t₀) / (t - t₀) :=
      csInf_le hbdd ⟨t, ⟨hgt, ht.2⟩, rfl⟩
    have hmul := mul_le_mul_of_nonneg_right hle_slope (sub_pos.mpr hgt).le
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')] at hmul
    linarith

end MonotonicityAndImage

/-! ### Inverse function `G(T)` (`binaryFDivInv`) and concavity of `G^2` and `G` (Lemma 1) -/

section BinaryInverseAndConcavity

/-- The inverse binary divergence `G : ℝ → ℝ` (Lemma 1, eq. 193), defined on `[0, ∞)` by
`sSup {t ∈ [0, 1) | binaryFDivReal f t ≤ T}` so that `G(g(t)) = t` on `[0, 1)` and `G(T) = 1`
when `ENNReal.ofReal T ≥ binaryFDiv f 1`. -/
noncomputable def binaryFDivInv (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  sSup {t ∈ Set.Ico (0 : ℝ) 1 | binaryFDivReal f t ≤ T}

/-- Definitional unfolding of `binaryFDivInv`. -/
theorem binaryFDivInv_def (f : ℝ → ℝ) (T : ℝ) :
    binaryFDivInv f T = sSup {t ∈ Set.Ico (0 : ℝ) 1 | binaryFDivReal f t ≤ T} := by rfl

/-- `binaryFDivInv f T ∈ [0, 1]` for every `T : ℝ` with `0 ≤ T` when `f 1 = 0`. -/
theorem binaryFDivInv_mem_Icc {f : ℝ → ℝ} (hf1 : f 1 = 0) {T : ℝ} (hT : 0 ≤ T) :
    binaryFDivInv f T ∈ Set.Icc (0 : ℝ) 1 := by
  rw [binaryFDivInv_def]
  have h0 : (0 : ℝ) ∈ {t ∈ Set.Ico (0 : ℝ) 1 | binaryFDivReal f t ≤ T} :=
    ⟨⟨le_rfl, zero_lt_one⟩, by simp [hf1, hT]⟩
  have hbdd : BddAbove {t ∈ Set.Ico (0 : ℝ) 1 | binaryFDivReal f t ≤ T} :=
    ⟨1, fun _ ht ↦ ht.1.2.le⟩
  exact ⟨le_csSup hbdd h0, csSup_le ⟨0, h0⟩ fun _ ht ↦ ht.1.2.le⟩

/-- Monotonicity of `binaryFDivInv f` on `ℝ` for `0 ≤ T₁ ≤ T₂`. -/
theorem binaryFDivInv_mono {f : ℝ → ℝ} (hf1 : f 1 = 0) {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁)
    (hle : T₁ ≤ T₂) :
    binaryFDivInv f T₁ ≤ binaryFDivInv f T₂ := by
  rw [binaryFDivInv_def, binaryFDivInv_def]
  have hne : {t ∈ Set.Ico (0 : ℝ) 1 | binaryFDivReal f t ≤ T₁}.Nonempty :=
    ⟨0, ⟨le_rfl, zero_lt_one⟩, by simp [hf1, hT₁]⟩
  have hbdd : BddAbove {t ∈ Set.Ico (0 : ℝ) 1 | binaryFDivReal f t ≤ T₂} :=
    ⟨1, fun _ ht ↦ ht.1.2.le⟩
  exact csSup_le_csSup hbdd hne fun _ ht ↦ ⟨ht.1, ht.2.trans hle⟩

/-- Left-inverse property `binaryFDivInv f (binaryFDivReal f t) = t` for `t ∈ [0, 1)`. -/
theorem binaryFDivInv_binaryFDivReal {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    binaryFDivInv f (binaryFDivReal f t) = t := by
  rw [binaryFDivInv_def]
  have hset : {s ∈ Set.Ico (0 : ℝ) 1 | binaryFDivReal f s ≤ binaryFDivReal f t} = Set.Icc 0 t := by
    ext s
    simp only [mem_Ico, mem_Icc]
    refine ⟨fun hs ↦ ⟨hs.1.1, ?_⟩, fun hs ↦ ⟨⟨hs.1, hs.2.trans_lt ht1⟩, ?_⟩⟩
    · by_contra hgt
      push Not at hgt
      have hlt := (strictMonoOn_binaryFDivReal hf hf_diff) ⟨ht0, ht1⟩ hs.1 hgt
      linarith [hs.2]
    · exact (strictMonoOn_binaryFDivReal hf hf_diff).monotoneOn ⟨hs.1, hs.2.trans_lt ht1⟩
        ⟨ht0, ht1⟩ hs.2
  rw [hset, csSup_Icc ht0]

/-- `binaryFDivInv f 0 = 0` when `f 1 = 0`. -/
@[simp]
theorem binaryFDivInv_zero {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) :
    binaryFDivInv f 0 = 0 := by
  calc binaryFDivInv f 0
      = binaryFDivInv f (binaryFDivReal f 0) := by rw [binaryFDivReal_zero hf1]
    _ = 0 := binaryFDivInv_binaryFDivReal hf hf_diff le_rfl zero_lt_one

/-- Right-inverse property `binaryFDivReal f (binaryFDivInv f T) = T` for `0 ≤ T` with
`ENNReal.ofReal T < binaryFDiv f 1`. -/
theorem binaryFDivReal_binaryFDivInv {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    {T : ℝ} (hT0 : 0 ≤ T) (hT1 : ENNReal.ofReal T < binaryFDiv f 1) :
    binaryFDivReal f (binaryFDivInv f T) = T := by
  obtain ⟨t, ht, rfl⟩ := exists_binaryFDivReal_eq hf hf1 hf_diff hT0 hT1
  rw [binaryFDivInv_binaryFDivReal hf hf_diff ht.1 ht.2]

/-- Saturation property `binaryFDivInv f T = 1` when `binaryFDiv f 1 ≤ ENNReal.ofReal T`. -/
theorem binaryFDivInv_eq_one_of_ge {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    {T : ℝ} (hT1 : binaryFDiv f 1 ≤ ENNReal.ofReal T) :
    binaryFDivInv f T = 1 := by
  rw [binaryFDivInv_def]
  have hset : {t ∈ Set.Ico (0 : ℝ) 1 | binaryFDivReal f t ≤ T} = Set.Ico 0 1 := by
    ext t
    simp only [mem_Ico]
    refine ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, ?_⟩⟩
    have hlt := (binaryFDiv_lt_one hf hf1 hf_diff ht.1 ht.2).trans_le hT1
    rw [binaryFDiv_eq_ofReal_binaryFDivReal hf.convexOn hf1 ht.1 ht.2] at hlt
    by_contra hgt
    push Not at hgt
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hgt.le) hlt
  rw [hset, csSup_Ico zero_lt_one]

/-- Universal left-inverse identity `binaryFDivInv f (binaryFDiv f t).toReal = t` for all
`t ∈ [0, 1]` whenever `binaryFDiv f t < ⊤`. -/
theorem binaryFDivInv_binaryFDiv_toReal {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hfin : binaryFDiv f t ≠ ⊤) :
    binaryFDivInv f (binaryFDiv f t).toReal = t := by
  rcases ht1.eq_or_lt with rfl | hlt
  · exact binaryFDivInv_eq_one_of_ge hf hf1 hf_diff (by rw [ENNReal.ofReal_toReal hfin])
  · rw [binaryFDiv_eq_ofReal_binaryFDivReal hf.convexOn hf1 ht0 hlt,
      ENNReal.toReal_ofReal (binaryFDivReal_nonneg hf hf1 hf_diff ht0 hlt),
      binaryFDivInv_binaryFDivReal hf hf_diff ht0 hlt]

/-- Universal right-inverse identity `binaryFDiv f (binaryFDivInv f T) ≤ ENNReal.ofReal T`
for all `0 ≤ T` (with equality whenever `ENNReal.ofReal T ≤ binaryFDiv f 1`). -/
theorem binaryFDiv_binaryFDivInv_le {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    {T : ℝ} (hT0 : 0 ≤ T) :
    binaryFDiv f (binaryFDivInv f T) ≤ ENNReal.ofReal T := by
  by_cases hlt : ENNReal.ofReal T < binaryFDiv f 1
  · obtain ⟨t, ht, rfl⟩ := exists_binaryFDivReal_eq hf hf1 hf_diff hT0 hlt
    rw [binaryFDivInv_binaryFDivReal hf hf_diff ht.1 ht.2,
      binaryFDiv_eq_ofReal_binaryFDivReal hf.convexOn hf1 ht.1 ht.2]
  · push Not at hlt
    rw [binaryFDivInv_eq_one_of_ge hf hf1 hf_diff hlt]
    exact hlt

/-- Strict monotonicity of `binaryFDivInv f` on
`{T | 0 ≤ T ∧ ENNReal.ofReal T < binaryFDiv f 1}`. -/
theorem strictMonoOn_binaryFDivInv {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) :
    StrictMonoOn (binaryFDivInv f) {T : ℝ | 0 ≤ T ∧ ENNReal.ofReal T < binaryFDiv f 1} := by
  intro T₁ hT₁ T₂ hT₂ hlt
  obtain ⟨t₁, ht₁, rfl⟩ := exists_binaryFDivReal_eq hf hf1 hf_diff hT₁.1 hT₁.2
  obtain ⟨t₂, ht₂, rfl⟩ := exists_binaryFDivReal_eq hf hf1 hf_diff hT₂.1 hT₂.2
  rw [binaryFDivInv_binaryFDivReal hf hf_diff ht₁.1 ht₁.2,
    binaryFDivInv_binaryFDivReal hf hf_diff ht₂.1 ht₂.2]
  by_contra hge
  push Not at hge
  have hle := (strictMonoOn_binaryFDivReal hf hf_diff).monotoneOn ht₂ ht₁ hge
  linarith

/-- Continuity of `binaryFDivInv f` on `[0, ∞)`. -/
theorem continuousOn_binaryFDivInv {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) :
    ContinuousOn (binaryFDivInv f) (Set.Ici (0 : ℝ)) := by
  intro T hT
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_cases hlt : ENNReal.ofReal T < binaryFDiv f 1
  · obtain ⟨t, ht, rfl⟩ := exists_binaryFDivReal_eq hf hf1 hf_diff hT hlt
    rw [binaryFDivInv_binaryFDivReal hf hf_diff ht.1 ht.2]
    set ε' : ℝ := min (ε / 2) ((1 - t) / 2)
    have hε' : 0 < ε' := lt_min (half_pos hε) (by linarith [ht.2])
    set b : ℝ := t + ε'
    have hb1 : b < 1 := by dsimp [b, ε']; linarith [min_le_right (ε / 2) ((1 - t) / 2), ht.2]
    have htb : t < b := by dsimp [b]; linarith
    have hgb : binaryFDivReal f t < binaryFDivReal f b :=
      (strictMonoOn_binaryFDivReal hf hf_diff) ht ⟨by linarith [ht.1], hb1⟩ htb
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · refine ⟨binaryFDivReal f b - binaryFDivReal f 0, sub_pos.mpr hgb, fun S hS0 hdist ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hdist
      have hSb : S < binaryFDivReal f b := by linarith [hdist.2]
      have hle_b : binaryFDivInv f S ≤ b := by
        rw [← binaryFDivInv_binaryFDivReal hf hf_diff (by linarith : 0 ≤ b) hb1]
        exact binaryFDivInv_mono hf1 hS0 hSb.le
      have hge_0 : 0 ≤ binaryFDivInv f S := (binaryFDivInv_mem_Icc hf1 hS0).1
      rw [Real.dist_eq, abs_lt]
      refine ⟨by linarith, ?_⟩
      dsimp [b, ε'] at hle_b
      linarith [min_le_left (ε / 2) ((1 - (0 : ℝ)) / 2)]
    · set δ : ℝ := min ε' (t / 2)
      have hδ : 0 < δ := lt_min hε' (half_pos ht_pos)
      set a : ℝ := t - δ
      have ha0 : 0 < a := by dsimp [a, δ]; linarith [min_le_right ε' (t / 2)]
      have hat : a < t := by dsimp [a]; linarith
      have hga : binaryFDivReal f a < binaryFDivReal f t :=
        (strictMonoOn_binaryFDivReal hf hf_diff) ⟨ha0.le, hat.trans ht.2⟩ ht hat
      refine ⟨min (binaryFDivReal f t - binaryFDivReal f a)
        (binaryFDivReal f b - binaryFDivReal f t),
        lt_min (sub_pos.mpr hga) (sub_pos.mpr hgb), fun S hS0 hdist ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hdist
      have hSa : binaryFDivReal f a < S := by
        linarith [hdist.1, min_le_left (binaryFDivReal f t - binaryFDivReal f a)
          (binaryFDivReal f b - binaryFDivReal f t)]
      have hSb : S < binaryFDivReal f b := by
        linarith [hdist.2, min_le_right (binaryFDivReal f t - binaryFDivReal f a)
          (binaryFDivReal f b - binaryFDivReal f t)]
      have hge_a : a ≤ binaryFDivInv f S := by
        rw [← binaryFDivInv_binaryFDivReal hf hf_diff ha0.le (hat.trans ht.2)]
        exact binaryFDivInv_mono hf1
          (binaryFDivReal_nonneg hf hf1 hf_diff ha0.le (hat.trans ht.2)) hSa.le
      have hle_b : binaryFDivInv f S ≤ b := by
        rw [← binaryFDivInv_binaryFDivReal hf hf_diff (by linarith : 0 ≤ b) hb1]
        exact binaryFDivInv_mono hf1 hS0 hSb.le
      rw [Real.dist_eq, abs_lt]
      dsimp [a, b, δ, ε'] at hge_a hle_b
      refine ⟨?_, ?_⟩
      · linarith [min_le_left ε' (t / 2), min_le_left (ε / 2) ((1 - t) / 2)]
      · linarith [min_le_left (ε / 2) ((1 - t) / 2)]
  · push Not at hlt
    rw [binaryFDivInv_eq_one_of_ge hf hf1 hf_diff hlt]
    set a : ℝ := max (1 / 2 : ℝ) (1 - ε / 2)
    have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ha1 : a < 1 := max_lt (by norm_num) (by linarith)
    have hga_lt : ENNReal.ofReal (binaryFDivReal f a) < binaryFDiv f 1 :=
      (binaryFDiv_eq_ofReal_binaryFDivReal hf.convexOn hf1 ha0.le ha1) ▸
        binaryFDiv_lt_one hf hf1 hf_diff ha0.le ha1
    have hga_nn : 0 ≤ binaryFDivReal f a := binaryFDivReal_nonneg hf hf1 hf_diff ha0.le ha1
    have hga_lt_T : binaryFDivReal f a < T := by
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hge) (hga_lt.trans_le hlt)
    refine ⟨T - binaryFDivReal f a, sub_pos.mpr hga_lt_T, fun S hS0 hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist
    have hSa : binaryFDivReal f a < S := by linarith [hdist.1]
    have hge_a : a ≤ binaryFDivInv f S := by
      rw [← binaryFDivInv_binaryFDivReal hf hf_diff ha0.le ha1]
      exact binaryFDivInv_mono hf1 hga_nn hSa.le
    have hle_1 : binaryFDivInv f S ≤ 1 := (binaryFDivInv_mem_Icc hf1 hS0).2
    rw [Real.dist_eq, abs_lt]
    dsimp [a] at hge_a
    refine ⟨?_, by linarith⟩
    linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 2)]

/-- Differentiability of `deriv (binaryFDivReal f)` on `(-1, 1)` when `f` is twice differentiable
on `(0, ∞)`. -/
theorem differentiableOn_deriv_binaryFDivReal {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioi 0)) :
    DifferentiableOn ℝ (deriv (binaryFDivReal f)) (Set.Ioo (-1 : ℝ) 1) := by
  have heq : Set.EqOn (deriv (binaryFDivReal f))
      (fun t ↦ (1 / 2 : ℝ) * (f (binaryRatio t) - f (binaryRatio (-t))) +
        (1 / (1 - t)) * deriv f (binaryRatio (-t)) -
        (1 / (1 + t)) * deriv f (binaryRatio t)) (Set.Ioo (-1 : ℝ) 1) :=
    fun _ ht ↦ deriv_binaryFDivReal_eq hf_diff ht
  refine DifferentiableOn.congr ?_ heq
  have hr1 : DifferentiableOn ℝ binaryRatio (Set.Ioo (-1 : ℝ) 1) := fun t ht ↦
    (hasDerivAt_binaryRatio ht.1.ne').differentiableAt.differentiableWithinAt
  have hr2 : DifferentiableOn ℝ (fun s ↦ binaryRatio (-s)) (Set.Ioo (-1 : ℝ) 1) := fun t ht ↦
    (hasDerivAt_binaryRatio_neg ht.2.ne).differentiableAt.differentiableWithinAt
  have hfv : DifferentiableOn ℝ (fun s ↦ f (binaryRatio s)) (Set.Ioo (-1 : ℝ) 1) :=
    hf_diff.comp hr1 fun _ ht ↦ binaryRatio_pos ht
  have hfvn : DifferentiableOn ℝ (fun s ↦ f (binaryRatio (-s))) (Set.Ioo (-1 : ℝ) 1) :=
    hf_diff.comp hr2 fun _ ht ↦ binaryRatio_neg_pos ht
  have hdv : DifferentiableOn ℝ (fun s ↦ deriv f (binaryRatio s)) (Set.Ioo (-1 : ℝ) 1) :=
    hf'_diff.comp hr1 fun _ ht ↦ binaryRatio_pos ht
  have hdvn : DifferentiableOn ℝ (fun s ↦ deriv f (binaryRatio (-s))) (Set.Ioo (-1 : ℝ) 1) :=
    hf'_diff.comp hr2 fun _ ht ↦ binaryRatio_neg_pos ht
  have hinv1 : DifferentiableOn ℝ (fun s : ℝ ↦ 1 / (1 - s)) (Set.Ioo (-1 : ℝ) 1) :=
    (differentiableOn_const 1).div ((differentiableOn_const 1).sub differentiableOn_id)
      fun _ ht ↦ sub_ne_zero.mpr ht.2.ne'
  have hinv2 : DifferentiableOn ℝ (fun s : ℝ ↦ 1 / (1 + s)) (Set.Ioo (-1 : ℝ) 1) :=
    (differentiableOn_const 1).div ((differentiableOn_const 1).add differentiableOn_id)
      fun _ ht ↦ by linarith [ht.1]
  exact (((differentiableOn_const (1 / 2 : ℝ)).mul (hfv.sub hfvn)).add (hinv1.mul hdvn)).sub
    (hinv2.mul hdv)

/-- Key inequality `g'(t) ≤ t * g''(t)` on `(0, 1)` from monotonicity of `t ↦ g'(t) / t`
(Lemma 1, eq. 226). -/
theorem deriv_binaryFDivReal_le_mul_secondDeriv {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioi 0))
    (hmono : MonotoneOn (fun t ↦ deriv (binaryFDivReal f) t / t) (Set.Ioo (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (binaryFDivReal f) t ≤ t * deriv (deriv (binaryFDivReal f)) t := by
  have hd2 : HasDerivAt (deriv (binaryFDivReal f)) (deriv (deriv (binaryFDivReal f)) t) t :=
    (((differentiableOn_deriv_binaryFDivReal hf_diff hf'_diff) t
      ⟨by linarith [ht.1], ht.2⟩).differentiableAt
        (Ioo_mem_nhds (by linarith [ht.1]) ht.2)).hasDerivAt
  have hq : HasDerivAt (fun s ↦ deriv (binaryFDivReal f) s / s)
      ((deriv (deriv (binaryFDivReal f)) t * t - deriv (binaryFDivReal f) t * 1) / t ^ 2) t :=
    hd2.div (hasDerivAt_id t) ht.1.ne'
  have hnonneg : 0 ≤ (deriv (deriv (binaryFDivReal f)) t * t - deriv (binaryFDivReal f) t * 1) /
      t ^ 2 := by
    have hlim : Tendsto (fun h : ℝ ↦
        (deriv (binaryFDivReal f) (t + h) / (t + h) - deriv (binaryFDivReal f) t / t) / h)
        (𝓝[>] 0)
        (𝓝 ((deriv (deriv (binaryFDivReal f)) t * t -
          deriv (binaryFDivReal f) t * 1) / t ^ 2)) := by
      have hsl := hq.tendsto_slope_zero.mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ hh ↦ (Set.mem_Ioi.mp hh).ne')
      refine hsl.congr' (eventually_nhdsWithin_of_forall fun h hh ↦ ?_)
      have hh_pos : 0 < h := hh
      simp [smul_eq_mul, div_eq_inv_mul]
    have hge : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        0 ≤ (deriv (binaryFDivReal f) (t + h) / (t + h) - deriv (binaryFDivReal f) t / t) / h := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with h hh
      have ht1 : t + h ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1, hh.1], by linarith [hh.2]⟩
      have hnum : 0 ≤ deriv (binaryFDivReal f) (t + h) / (t + h) -
          deriv (binaryFDivReal f) t / t :=
        sub_nonneg.mpr (hmono ht ht1 (by linarith [hh.1]))
      exact div_nonneg hnum hh.1.le
    exact ge_of_tendsto hlim hge
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht.1
  rw [div_nonneg_iff] at hnonneg
  rcases hnonneg with ⟨h1, _⟩ | ⟨_, h2⟩
  · linarith
  · linarith

/-- **First and second derivative formulas for `G(T)` and `G(T)^2`** on the open interior
`{T | 0 < T ∧ ENNReal.ofReal T < binaryFDiv f 1}` (Lemma 1, eqs. 211–223 / `pr1_1`–`pr1_4`). -/
theorem hasDerivAt_deriv_sq_binaryFDivInv {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioi 0))
    {T : ℝ} (hT0 : 0 < T) (hT1 : ENNReal.ofReal T < binaryFDiv f 1) :
    let t := binaryFDivInv f T
    let g' := deriv (binaryFDivReal f) t
    let g'' := deriv (deriv (binaryFDivReal f)) t
    HasDerivAt (binaryFDivInv f) g'⁻¹ T ∧
      HasDerivAt (deriv (fun S ↦ (binaryFDivInv f S) ^ 2)) ((2 / g' ^ 3) * (g' - t * g'')) T := by
  dsimp only
  set t := binaryFDivInv f T
  have ht_eq : binaryFDivReal f t = T := binaryFDivReal_binaryFDivInv hf hf1 hf_diff hT0.le hT1
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := by
    obtain ⟨s, hs, hs_eq⟩ := exists_binaryFDivReal_eq hf hf1 hf_diff hT0.le hT1
    have hts : t = s := by
      dsimp [t]; rw [← hs_eq, binaryFDivInv_binaryFDivReal hf hf_diff hs.1 hs.2]
    rw [hts]
    refine ⟨?_, hs.2⟩
    by_contra h0
    have hs0 : s = 0 := le_antisymm (not_lt.mp h0) hs.1
    rw [hs0, binaryFDivReal_zero hf1] at hs_eq
    linarith
  have hopen : IsOpen {S : ℝ | 0 < S ∧ ENNReal.ofReal S < binaryFDiv f 1} :=
    isOpen_Ioi.inter (ENNReal.continuous_ofReal.isOpen_preimage _ isOpen_Iio)
  have hnhds : {S : ℝ | 0 < S ∧ ENNReal.ofReal S < binaryFDiv f 1} ∈ 𝓝 T :=
    hopen.mem_nhds ⟨hT0, hT1⟩
  have hG_inv_all : ∀ S ∈ {S : ℝ | 0 < S ∧ ENNReal.ofReal S < binaryFDiv f 1},
      HasDerivAt (binaryFDivInv f) (deriv (binaryFDivReal f) (binaryFDivInv f S))⁻¹ S := by
    intro S hS
    set s := binaryFDivInv f S
    have hs_eq : binaryFDivReal f s = S :=
      binaryFDivReal_binaryFDivInv hf hf1 hf_diff hS.1.le hS.2
    have hs_mem : s ∈ Set.Ioo (0 : ℝ) 1 := by
      obtain ⟨u, hu, hu_eq⟩ := exists_binaryFDivReal_eq hf hf1 hf_diff hS.1.le hS.2
      have hsu : s = u := by
        dsimp [s]; rw [← hu_eq, binaryFDivInv_binaryFDivReal hf hf_diff hu.1 hu.2]
      rw [hsu]
      refine ⟨?_, hu.2⟩
      by_contra h0
      have hu0 : u = 0 := le_antisymm (not_lt.mp h0) hu.1
      rw [hu0, binaryFDivReal_zero hf1] at hu_eq
      linarith [hS.1]
    have hcontS : ContinuousAt (binaryFDivInv f) (binaryFDivReal f s) := by
      rw [hs_eq]
      exact (continuousOn_binaryFDivInv hf hf1 hf_diff).continuousAt (Ici_mem_nhds hS.1)
    have hdg : HasDerivAt (binaryFDivReal f) (deriv (binaryFDivReal f) s) s :=
      (hasDerivAt_binaryFDivReal hf_diff ⟨by linarith [hs_mem.1], hs_mem.2⟩).congr_deriv
        (deriv_binaryFDivReal_eq hf_diff ⟨by linarith [hs_mem.1], hs_mem.2⟩).symm
    have hdg' : HasDerivAt (binaryFDivReal f) (deriv (binaryFDivReal f) s)
        (binaryFDivInv f (binaryFDivReal f s)) := by
      rw [hs_eq]; exact hdg
    have hdg_ne : deriv (binaryFDivReal f) s ≠ 0 :=
      (deriv_binaryFDivReal_pos hf hf_diff hs_mem).ne'
    have hloc : ∀ᶠ Y in 𝓝 (binaryFDivReal f s), binaryFDivReal f (binaryFDivInv f Y) = Y := by
      rw [hs_eq]
      filter_upwards [hopen.mem_nhds hS] with Y hY
      exact binaryFDivReal_binaryFDivInv hf hf1 hf_diff hY.1.le hY.2
    have hres := hdg'.of_local_left_inverse hcontS hdg_ne hloc
    rwa [hs_eq] at hres
  have hG_T := hG_inv_all T ⟨hT0, hT1⟩
  refine ⟨hG_T, ?_⟩
  have hsq_deriv_all : ∀ S ∈ {S : ℝ | 0 < S ∧ ENNReal.ofReal S < binaryFDiv f 1},
      deriv (fun Y ↦ (binaryFDivInv f Y) ^ 2) S =
        2 * binaryFDivInv f S * (deriv (binaryFDivReal f) (binaryFDivInv f S))⁻¹ := by
    intro S hS
    have hdS : HasDerivAt (fun Y ↦ (binaryFDivInv f Y) ^ 2)
        ((deriv (binaryFDivReal f) (binaryFDivInv f S))⁻¹ * binaryFDivInv f S +
          binaryFDivInv f S * (deriv (binaryFDivReal f) (binaryFDivInv f S))⁻¹) S := by
      simpa [sq] using (hG_inv_all S hS).fun_mul (hG_inv_all S hS)
    rw [hdS.deriv]; ring
  have hd2_g : HasDerivAt (deriv (binaryFDivReal f)) (deriv (deriv (binaryFDivReal f)) t)
      (binaryFDivInv f T) :=
    (((differentiableOn_deriv_binaryFDivReal hf_diff hf'_diff) t
      ⟨by linarith [ht_mem.1], ht_mem.2⟩).differentiableAt
        (Ioo_mem_nhds (by linarith [ht_mem.1]) ht_mem.2)).hasDerivAt
  have hcomp_g' : HasDerivAt (fun S ↦ deriv (binaryFDivReal f) (binaryFDivInv f S))
      (deriv (deriv (binaryFDivReal f)) t * (deriv (binaryFDivReal f) t)⁻¹) T :=
    hd2_g.comp T hG_T
  have hd_g'_inv : HasDerivAt (fun S ↦ (deriv (binaryFDivReal f) (binaryFDivInv f S))⁻¹)
      (-((deriv (deriv (binaryFDivReal f)) t * (deriv (binaryFDivReal f) t)⁻¹)) /
        (deriv (binaryFDivReal f) t) ^ 2) T :=
    hcomp_g'.inv (by
      dsimp [Function.comp_def]
      exact (deriv_binaryFDivReal_pos hf hf_diff ht_mem).ne')
  have hprod : HasDerivAt
      (fun S ↦ 2 * binaryFDivInv f S * (deriv (binaryFDivReal f) (binaryFDivInv f S))⁻¹)
      ((2 * (deriv (binaryFDivReal f) t)⁻¹) * (deriv (binaryFDivReal f) t)⁻¹ +
        (2 * t) * (-((deriv (deriv (binaryFDivReal f)) t * (deriv (binaryFDivReal f) t)⁻¹)) /
          (deriv (binaryFDivReal f) t) ^ 2)) T :=
    (hG_T.const_mul 2).fun_mul hd_g'_inv
  have hcongr : deriv (fun Y ↦ (binaryFDivInv f Y) ^ 2) =ᶠ[𝓝 T]
      fun S ↦ 2 * binaryFDivInv f S * (deriv (binaryFDivReal f) (binaryFDivInv f S))⁻¹ :=
    eventually_of_mem hnhds hsq_deriv_all
  refine (hprod.congr_of_eventuallyEq hcongr).congr_deriv ?_
  have hg'_ne : deriv (binaryFDivReal f) t ≠ 0 := (deriv_binaryFDivReal_pos hf hf_diff ht_mem).ne'
  field_simp [hg'_ne]; ring

/-- **Lemma 1 (Eq. (19), line 228)**: when `t ↦ deriv (binaryFDivReal f) t / t` is
non-decreasing on `(0, 1)`, the square of the inverse binary $f$-divergence `T ↦ G(T)^2` is
concave on `[0, ∞)`. -/
theorem concaveOn_sq_binaryFDivInv {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioi 0))
    (hmono : MonotoneOn (fun t ↦ deriv (binaryFDivReal f) t / t) (Set.Ioo (0 : ℝ) 1)) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun T ↦ (binaryFDivInv f T) ^ 2) := by
  let D : Set ℝ := {T : ℝ | 0 ≤ T ∧ ENNReal.ofReal T ≤ binaryFDiv f 1}
  have hD_conv : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    refine ⟨by nlinarith [hx.1, hy.1], ?_⟩
    rcases le_or_gt x y with hxy | hyx
    · have hcomb : a * x + b * y ≤ y := by nlinarith [hx.1, hy.1]
      exact (ENNReal.ofReal_le_ofReal hcomb).trans hy.2
    · have hcomb : a * x + b * y ≤ x := by nlinarith [hx.1, hy.1]
      exact (ENNReal.ofReal_le_ofReal hcomb).trans hx.2
  have hD_sub_Ici : D ⊆ Set.Ici (0 : ℝ) := fun _ h ↦ h.1
  have hU_sub_int : {T : ℝ | 0 < T ∧ ENNReal.ofReal T < binaryFDiv f 1} ⊆ interior D := by
    refine interior_maximal (fun _ h ↦ ⟨h.1.le, h.2.le⟩) ?_
    exact isOpen_Ioi.inter (ENNReal.continuous_ofReal.isOpen_preimage _ isOpen_Iio)
  have hint_sub_U : interior D ⊆ {T : ℝ | 0 < T ∧ ENNReal.ofReal T < binaryFDiv f 1} := by
    intro T hT
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hT
    obtain ⟨r, hr_pos, hr_sub⟩ := hT
    have hm1 : T - r / 2 ∈ D := hr_sub (Metric.mem_ball.mpr
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
    have hp1 : T + r / 2 ∈ D := hr_sub (Metric.mem_ball.mpr
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
    refine ⟨by linarith [hm1.1], ?_⟩
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hm1.1, hr_pos])).mpr
      (by linarith)) hp1.2
  have hint_eq : interior D = {T : ℝ | 0 < T ∧ ENNReal.ofReal T < binaryFDiv f 1} :=
    Set.Subset.antisymm hint_sub_U hU_sub_int
  have hneg_conv_D : ConvexOn ℝ D (fun T ↦ -(binaryFDivInv f T) ^ 2) := by
    refine convexOn_of_deriv2_nonneg hD_conv
      (((continuousOn_binaryFDivInv hf hf1 hf_diff).pow 2).neg.mono hD_sub_Ici) ?_ ?_ ?_
    · rw [hint_eq]
      intro T hT
      have hd1 :=
        ((hasDerivAt_deriv_sq_binaryFDivInv hf hf1 hf_diff hf'_diff hT.1 hT.2).1.pow 2).neg
      exact hd1.differentiableAt.differentiableWithinAt
    · rw [hint_eq]
      intro T hT
      have hopen : IsOpen {S : ℝ | 0 < S ∧ ENNReal.ofReal S < binaryFDiv f 1} :=
        isOpen_Ioi.inter (ENNReal.continuous_ofReal.isOpen_preimage _ isOpen_Iio)
      have hev : deriv (fun S ↦ -(binaryFDivInv f S) ^ 2) =ᶠ[𝓝 T]
          fun S ↦ -deriv (fun Y ↦ (binaryFDivInv f Y) ^ 2) S := by
        filter_upwards [hopen.mem_nhds hT] with S hS
        have hdS : HasDerivAt (fun Y ↦ (binaryFDivInv f Y) ^ 2)
            ((deriv (binaryFDivReal f) (binaryFDivInv f S))⁻¹ * binaryFDivInv f S +
              binaryFDivInv f S * (deriv (binaryFDivReal f) (binaryFDivInv f S))⁻¹) S := by
          simpa [sq] using
            (hasDerivAt_deriv_sq_binaryFDivInv hf hf1 hf_diff hf'_diff hS.1 hS.2).1.fun_mul
              (hasDerivAt_deriv_sq_binaryFDivInv hf hf1 hf_diff hf'_diff hS.1 hS.2).1
        rw [hdS.fun_neg.deriv, hdS.deriv]
      have hd2 := (hasDerivAt_deriv_sq_binaryFDivInv hf hf1 hf_diff hf'_diff hT.1 hT.2).2.neg
      exact (hd2.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
    · rw [hint_eq]
      intro T hT
      have hopen : IsOpen {S : ℝ | 0 < S ∧ ENNReal.ofReal S < binaryFDiv f 1} :=
        isOpen_Ioi.inter (ENNReal.continuous_ofReal.isOpen_preimage _ isOpen_Iio)
      have hev : deriv (fun S ↦ -(binaryFDivInv f S) ^ 2) =ᶠ[𝓝 T]
          fun S ↦ -deriv (fun Y ↦ (binaryFDivInv f Y) ^ 2) S := by
        filter_upwards [hopen.mem_nhds hT] with S hS
        have hdS : HasDerivAt (fun Y ↦ (binaryFDivInv f Y) ^ 2)
            ((deriv (binaryFDivReal f) (binaryFDivInv f S))⁻¹ * binaryFDivInv f S +
              binaryFDivInv f S * (deriv (binaryFDivReal f) (binaryFDivInv f S))⁻¹) S := by
          simpa [sq] using
            (hasDerivAt_deriv_sq_binaryFDivInv hf hf1 hf_diff hf'_diff hS.1 hS.2).1.fun_mul
              (hasDerivAt_deriv_sq_binaryFDivInv hf hf1 hf_diff hf'_diff hS.1 hS.2).1
        rw [hdS.fun_neg.deriv, hdS.deriv]
      have hd2 := (hasDerivAt_deriv_sq_binaryFDivInv hf hf1 hf_diff hf'_diff hT.1 hT.2).2.neg
      change 0 ≤ deriv (deriv (fun S ↦ -(binaryFDivInv f S) ^ 2)) T
      rw [(hd2.congr_of_eventuallyEq hev).deriv]
      set t := binaryFDivInv f T
      have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := by
        obtain ⟨u, hu, hu_eq⟩ := exists_binaryFDivReal_eq hf hf1 hf_diff hT.1.le hT.2
        have htu : t = u := by
          dsimp [t]; rw [← hu_eq, binaryFDivInv_binaryFDivReal hf hf_diff hu.1 hu.2]
        rw [htu]
        refine ⟨?_, hu.2⟩
        by_contra h0
        have hu0 : u = 0 := le_antisymm (not_lt.mp h0) hu.1
        rw [hu0, binaryFDivReal_zero hf1] at hu_eq
        linarith [hT.1]
      have hg'_pos : 0 < deriv (binaryFDivReal f) t := deriv_binaryFDivReal_pos hf hf_diff ht_mem
      have hle_mul : deriv (binaryFDivReal f) t ≤ t * deriv (deriv (binaryFDivReal f)) t :=
        deriv_binaryFDivReal_le_mul_secondDeriv hf_diff hf'_diff hmono ht_mem
      have hnum_nonpos : deriv (binaryFDivReal f) t - t * deriv (deriv (binaryFDivReal f)) t ≤ 0 :=
        sub_nonpos.mpr hle_mul
      have hdiv_nonpos : (2 / deriv (binaryFDivReal f) t ^ 3) *
          (deriv (binaryFDivReal f) t - t * deriv (deriv (binaryFDivReal f)) t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hnum_nonpos
      linarith
  have hconc_D : ConcaveOn ℝ D (fun T ↦ (binaryFDivInv f T) ^ 2) := by
    refine ⟨hD_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h := hneg_conv_D.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h ⊢
    linarith
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_top_or_lt_top (binaryFDiv f 1) with htop | hfin
  · exact hconc_D.2 ⟨hx, htop ▸ le_top⟩ ⟨hy, htop ▸ le_top⟩ ha hb hab
  · set M : ℝ := (binaryFDiv f 1).toReal
    have hM_eq : ENNReal.ofReal M = binaryFDiv f 1 := ENNReal.ofReal_toReal hfin.ne
    have hM_pos : 0 < M := by
      have h12 := binaryFDiv_lt_one hf hf1 hf_diff (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have h12_pos : 0 < binaryFDiv f (1 / 2) := by
        rw [binaryFDiv_eq_ofReal_binaryFDivReal hf.convexOn hf1 (by norm_num) (by norm_num),
          ENNReal.ofReal_pos, ← binaryFDivReal_zero hf1]
        exact (strictMonoOn_binaryFDivReal hf hf_diff) ⟨le_rfl, zero_lt_one⟩
          ⟨by norm_num, by norm_num⟩ (by norm_num)
      exact ENNReal.toReal_pos (h12_pos.trans h12).ne' hfin.ne
    have hM_mem : M ∈ D := ⟨hM_pos.le, hM_eq.le⟩
    have hclamp : ∀ Z : ℝ, 0 ≤ Z → binaryFDivInv f (min Z M) = binaryFDivInv f Z := by
      intro Z hZ
      rcases le_total Z M with hZM | hMZ
      · rw [min_eq_left hZM]
      · rw [min_eq_right hMZ, binaryFDivInv_eq_one_of_ge hf hf1 hf_diff hM_eq.ge,
          binaryFDivInv_eq_one_of_ge hf hf1 hf_diff
            (hM_eq ▸ ENNReal.ofReal_le_ofReal hMZ)]
    have hmin_mem : ∀ Z : ℝ, 0 ≤ Z → min Z M ∈ D := fun Z hZ ↦
      ⟨le_min hZ hM_pos.le, (ENNReal.ofReal_le_ofReal (min_le_right Z M)).trans hM_eq.le⟩
    have hcomb_ge : a * min x M + b * min y M ≤ min (a * x + b * y) M := by
      refine le_min ?_ ?_
      · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left x M) ha)
          (mul_le_mul_of_nonneg_left (min_le_left y M) hb)
      · calc a * min x M + b * min y M
            ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left (min_le_right x M) ha)
              (mul_le_mul_of_nonneg_left (min_le_right y M) hb)
          _ = M := by linear_combination M * hab
    have hcomb_nn : 0 ≤ a * min x M + b * min y M :=
      add_nonneg (mul_nonneg ha (le_min hx hM_pos.le)) (mul_nonneg hb (le_min hy hM_pos.le))
    have hmono_sq : (binaryFDivInv f (a * min x M + b * min y M)) ^ 2 ≤
        (binaryFDivInv f (min (a * x + b * y) M)) ^ 2 :=
      pow_le_pow_left₀ (binaryFDivInv_mem_Icc hf1 hcomb_nn).1
        (binaryFDivInv_mono hf1 hcomb_nn hcomb_ge) 2
    have hcomb_xy_nn : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    simp only [smul_eq_mul]
    calc a * (binaryFDivInv f x) ^ 2 + b * (binaryFDivInv f y) ^ 2
        = a * (binaryFDivInv f (min x M)) ^ 2 + b * (binaryFDivInv f (min y M)) ^ 2 := by
          rw [hclamp x hx, hclamp y hy]
      _ ≤ (binaryFDivInv f (a * min x M + b * min y M)) ^ 2 := by
          have h := hconc_D.2 (hmin_mem x hx) (hmin_mem y hy) ha hb hab
          simpa only [smul_eq_mul] using h
      _ ≤ (binaryFDivInv f (min (a * x + b * y) M)) ^ 2 := hmono_sq
      _ = (binaryFDivInv f (a * x + b * y)) ^ 2 := by rw [hclamp (a * x + b * y) hcomb_xy_nn]

/-- **Remark 1 (`eq. 286`)**: for any strictly convex differentiable generator `f` on `(0, ∞)` with
`f(1) = 0`, the inverse binary $f$-divergence `G(T)` is concave on `[0, ∞)` (without requiring
`g'(t) / t` to be non-decreasing or twice differentiability). -/
theorem concaveOn_binaryFDivInv {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (binaryFDivInv f) := by
  let U : Set ℝ := {T : ℝ | 0 ≤ T ∧ ENNReal.ofReal T < binaryFDiv f 1}
  have hconc_U : ConcaveOn ℝ U (binaryFDivInv f) := by
    refine ⟨?_, fun x hx y hy a b ha hb hab ↦ ?_⟩
    · intro x hx y hy a b ha hb hab
      simp only [smul_eq_mul]
      refine ⟨by nlinarith [hx.1, hy.1], ?_⟩
      rcases le_or_gt x y with hxy | hyx
      · exact (ENNReal.ofReal_le_ofReal (by nlinarith [hx.1, hy.1])).trans_lt hy.2
      · exact (ENNReal.ofReal_le_ofReal (by nlinarith [hx.1, hy.1])).trans_lt hx.2
    · obtain ⟨t₁, ht₁, ht₁_eq⟩ := exists_binaryFDivReal_eq hf hf1 hf_diff hx.1 hx.2
      obtain ⟨t₂, ht₂, ht₂_eq⟩ := exists_binaryFDivReal_eq hf hf1 hf_diff hy.1 hy.2
      have hG₁ : binaryFDivInv f x = t₁ := by
        rw [← ht₁_eq, binaryFDivInv_binaryFDivReal hf hf_diff ht₁.1 ht₁.2]
      have hG₂ : binaryFDivInv f y = t₂ := by
        rw [← ht₂_eq, binaryFDivInv_binaryFDivReal hf hf_diff ht₂.1 ht₂.2]
      have hcomb_mem : a * t₁ + b * t₂ ∈ Set.Ico (0 : ℝ) 1 :=
        (convex_Ico (0 : ℝ) 1) ht₁ ht₂ ha hb hab
      have hconv := (convexOn_binaryFDivReal hf.convexOn).2
        ⟨by linarith [ht₁.1], ht₁.2⟩ ⟨by linarith [ht₂.1], ht₂.2⟩ ha hb hab
      simp only [smul_eq_mul] at hconv ⊢
      rw [ht₁_eq, ht₂_eq] at hconv
      rw [hG₁, hG₂, ← binaryFDivInv_binaryFDivReal hf hf_diff hcomb_mem.1 hcomb_mem.2]
      exact binaryFDivInv_mono hf1
        (binaryFDivReal_nonneg hf hf1 hf_diff hcomb_mem.1 hcomb_mem.2) hconv
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_top_or_lt_top (binaryFDiv f 1) with htop | hfin
  · exact hconc_U.2 ⟨hx, htop ▸ ENNReal.ofReal_lt_top⟩ ⟨hy, htop ▸ ENNReal.ofReal_lt_top⟩
      ha hb hab
  · set M : ℝ := (binaryFDiv f 1).toReal
    have hM_eq : ENNReal.ofReal M = binaryFDiv f 1 := ENNReal.ofReal_toReal hfin.ne
    have hM_pos : 0 < M := by
      have h12 := binaryFDiv_lt_one hf hf1 hf_diff (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have h12_pos : 0 < binaryFDiv f (1 / 2) := by
        rw [binaryFDiv_eq_ofReal_binaryFDivReal hf.convexOn hf1 (by norm_num) (by norm_num),
          ENNReal.ofReal_pos, ← binaryFDivReal_zero hf1]
        exact (strictMonoOn_binaryFDivReal hf hf_diff) ⟨le_rfl, zero_lt_one⟩
          ⟨by norm_num, by norm_num⟩ (by norm_num)
      exact ENNReal.toReal_pos (h12_pos.trans h12).ne' hfin.ne
    let D : Set ℝ := Set.Icc 0 M
    have hconc_D : ConcaveOn ℝ D (binaryFDivInv f) := by
      refine ⟨convex_Icc 0 M, fun u hu v hv c d hc hd hcd ↦ ?_⟩
      have hlim : Tendsto (fun ε : ℝ ↦
          binaryFDivInv f (c * ((1 - ε) * u) + d * ((1 - ε) * v)) -
            (c * binaryFDivInv f ((1 - ε) * u) + d * binaryFDivInv f ((1 - ε) * v)))
          (𝓝[>] (0 : ℝ))
          (𝓝 (binaryFDivInv f (c * u + d * v) -
            (c * binaryFDivInv f u + d * binaryFDivInv f v))) := by
        have hcont := continuousOn_binaryFDivInv hf hf1 hf_diff
        have hcu_mem : c * u + d * v ∈ Set.Ici (0 : ℝ) :=
          add_nonneg (mul_nonneg hc hu.1) (mul_nonneg hd hv.1)
        have h_u : Tendsto (fun ε : ℝ ↦ (1 - ε) * u) (𝓝[>] (0 : ℝ)) (𝓝[Set.Ici 0] u) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h0 : Tendsto (fun ε : ℝ ↦ (1 - ε) * u) (𝓝 (0 : ℝ)) (𝓝 u) := by
              have hc : Continuous (fun ε : ℝ ↦ (1 - ε) * u) :=
                (continuous_const.sub continuous_id).mul continuous_const
              simpa using hc.tendsto (0 : ℝ)
            exact h0.mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
            exact mul_nonneg (by linarith [hε.2]) hu.1
        have h_v : Tendsto (fun ε : ℝ ↦ (1 - ε) * v) (𝓝[>] (0 : ℝ)) (𝓝[Set.Ici 0] v) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h0 : Tendsto (fun ε : ℝ ↦ (1 - ε) * v) (𝓝 (0 : ℝ)) (𝓝 v) := by
              have hc : Continuous (fun ε : ℝ ↦ (1 - ε) * v) :=
                (continuous_const.sub continuous_id).mul continuous_const
              simpa using hc.tendsto (0 : ℝ)
            exact h0.mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
            exact mul_nonneg (by linarith [hε.2]) hv.1
        have h_comb : Tendsto (fun ε : ℝ ↦ c * ((1 - ε) * u) + d * ((1 - ε) * v))
            (𝓝[>] (0 : ℝ)) (𝓝[Set.Ici 0] (c * u + d * v)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h_tend : Tendsto (fun ε : ℝ ↦ c * ((1 - ε) * u) + d * ((1 - ε) * v))
                (𝓝 (0 : ℝ)) (𝓝 (c * u + d * v)) := by
              have hcont_fn : Continuous (fun ε : ℝ ↦ c * ((1 - ε) * u) + d * ((1 - ε) * v)) := by
                fun_prop
              simpa using hcont_fn.tendsto (0 : ℝ)
            exact h_tend.mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
            exact add_nonneg (mul_nonneg hc (mul_nonneg (by linarith [hε.2]) hu.1))
              (mul_nonneg hd (mul_nonneg (by linarith [hε.2]) hv.1))
        have h1 := (hcont (c * u + d * v) hcu_mem).tendsto.comp h_comb
        have h2 := ((hcont u hu.1).tendsto.comp h_u).const_mul c
        have h3 := ((hcont v hv.1).tendsto.comp h_v).const_mul d
        exact h1.sub (h2.add h3)
      have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          0 ≤ binaryFDivInv f (c * ((1 - ε) * u) + d * ((1 - ε) * v)) -
            (c * binaryFDivInv f ((1 - ε) * u) + d * binaryFDivInv f ((1 - ε) * v)) := by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
        have huε : (1 - ε) * u ∈ U := by
          refine ⟨mul_nonneg (by linarith [hε.2]) hu.1, ?_⟩
          rw [← hM_eq, ENNReal.ofReal_lt_ofReal_iff hM_pos]
          have hle : (1 - ε) * u ≤ (1 - ε) * M :=
            mul_le_mul_of_nonneg_left hu.2 (by linarith [hε.2])
          nlinarith [hM_pos, hε.1]
        have hvε : (1 - ε) * v ∈ U := by
          refine ⟨mul_nonneg (by linarith [hε.2]) hv.1, ?_⟩
          rw [← hM_eq, ENNReal.ofReal_lt_ofReal_iff hM_pos]
          have hle : (1 - ε) * v ≤ (1 - ε) * M :=
            mul_le_mul_of_nonneg_left hv.2 (by linarith [hε.2])
          nlinarith [hM_pos, hε.1]
        have hle := hconc_U.2 huε hvε hc hd hcd
        simp only [smul_eq_mul] at hle ⊢
        linarith
      have h0 : 0 ≤ binaryFDivInv f (c * u + d * v) -
          (c * binaryFDivInv f u + d * binaryFDivInv f v) :=
        ge_of_tendsto hlim hev
      simp only [smul_eq_mul]
      linarith
    have hclamp : ∀ Z : ℝ, 0 ≤ Z → binaryFDivInv f (min Z M) = binaryFDivInv f Z := by
      intro Z hZ
      rcases le_total Z M with hZM | hMZ
      · rw [min_eq_left hZM]
      · rw [min_eq_right hMZ, binaryFDivInv_eq_one_of_ge hf hf1 hf_diff hM_eq.ge,
          binaryFDivInv_eq_one_of_ge hf hf1 hf_diff
            (hM_eq ▸ ENNReal.ofReal_le_ofReal hMZ)]
    have hmin_mem : ∀ Z : ℝ, 0 ≤ Z → min Z M ∈ D := fun Z hZ ↦
      ⟨le_min hZ hM_pos.le, min_le_right Z M⟩
    have hcomb_ge : a * min x M + b * min y M ≤ min (a * x + b * y) M := by
      refine le_min ?_ ?_
      · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left x M) ha)
          (mul_le_mul_of_nonneg_left (min_le_left y M) hb)
      · calc a * min x M + b * min y M
            ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left (min_le_right x M) ha)
              (mul_le_mul_of_nonneg_left (min_le_right y M) hb)
          _ = M := by linear_combination M * hab
    have hcomb_nn : 0 ≤ a * min x M + b * min y M :=
      add_nonneg (mul_nonneg ha (le_min hx hM_pos.le)) (mul_nonneg hb (le_min hy hM_pos.le))
    have hcomb_xy_nn : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    simp only [smul_eq_mul]
    calc a * binaryFDivInv f x + b * binaryFDivInv f y
        = a * binaryFDivInv f (min x M) + b * binaryFDivInv f (min y M) := by
          rw [hclamp x hx, hclamp y hy]
      _ ≤ binaryFDivInv f (a * min x M + b * min y M) := by
          have h := hconc_D.2 (hmin_mem x hx) (hmin_mem y hy) ha hb hab
          simpa only [smul_eq_mul] using h
      _ ≤ binaryFDivInv f (min (a * x + b * y) M) :=
          binaryFDivInv_mono hf1 hcomb_nn hcomb_ge
      _ = binaryFDivInv f (a * x + b * y) := by rw [hclamp (a * x + b * y) hcomb_xy_nn]

end BinaryInverseAndConcavity

end Papers.arxiv_2210_09571
