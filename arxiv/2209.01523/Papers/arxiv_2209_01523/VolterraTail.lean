module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Holroyd, Nalini Joshi, "On the
   Perturbed Second Painlev\'{e} Equation", arXiv:2209.01523, https://arxiv.org/abs/2209.01523,
   DOI: https://doi.org/10.1088/1751-8121/acb115. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2209_01523.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Perturbed Second Painlevé Equation: Generalized Airy Tails and Volterra Contraction

Monotonicity, tail integral estimates, and uniform Banach-contraction existence of the
decaying generalized-Airy Volterra family for $\mathrm{P}_{\mathrm{II}}(\mu)$, for
Holroyd and Joshi (`arXiv:2209.01523v1`), under standard Lean axioms (Lemma 4.4, Eq. (4.1),
`main.tex:325-334`).
-/

public section
open Filter MeasureTheory Set
open scoped Topology ContDiff BoundedContinuousFunction
namespace Papers.arxiv_2209_01523

/-! ### Generalized Airy Monotonicity and Tail Integral Bounds -/

/-- Strict antitone decay of $f_\mu$ on $(0, \infty)$. -/
theorem strictAntiOn_genAiryF (μ : ℕ) : StrictAntiOn (genAiryF μ) (Set.Ioi 0) := by
  have hi : interior (Set.Ioi (0 : ℝ)) = Set.Ioi 0 := interior_Ioi
  exact strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) (contDiffOn_genAiryF μ).continuousOn
    fun _ hx ↦ deriv_genAiryF_neg μ (Set.mem_Ioi.mp (hi ▸ hx))

/-- Strict monotone growth of $g_\mu$ on $(0, \infty)$. -/
theorem strictMonoOn_genAiryG (μ : ℕ) : StrictMonoOn (genAiryG μ) (Set.Ioi 0) := by
  have hi : interior (Set.Ioi (0 : ℝ)) = Set.Ioi 0 := interior_Ioi
  exact strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) (contDiffOn_genAiryG μ).continuousOn
    fun _ hx ↦ deriv_genAiryG_pos μ (Set.mem_Ioi.mp (hi ▸ hx))

/-- Strict monotonicity of $f_\mu'$ on $(0, \infty)$. -/
theorem strictMonoOn_deriv_genAiryF (μ : ℕ) :
    StrictMonoOn (deriv (genAiryF μ)) (Set.Ioi 0) := by
  have hi : interior (Set.Ioi (0 : ℝ)) = Set.Ioi 0 := interior_Ioi
  have hcd := (contDiffOn_genAiryF μ).deriv_of_isOpen isOpen_Ioi (m := 1) (by simp)
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) hcd.continuousOn fun x hx ↦ ?_
  have hx' : 0 < x := Set.mem_Ioi.mp (hi ▸ hx)
  rw [deriv_deriv_genAiryF μ hx']
  exact mul_pos (pow_pos hx' μ) (genAiryF_pos μ hx')

/-- Strict monotonicity of $g_\mu'$ on $(0, \infty)$. -/
theorem strictMonoOn_deriv_genAiryG (μ : ℕ) :
    StrictMonoOn (deriv (genAiryG μ)) (Set.Ioi 0) := by
  have hi : interior (Set.Ioi (0 : ℝ)) = Set.Ioi 0 := interior_Ioi
  have hcd := (contDiffOn_genAiryG μ).deriv_of_isOpen isOpen_Ioi (m := 1) (by simp)
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) hcd.continuousOn fun x hx ↦ ?_
  have hx' : 0 < x := Set.mem_Ioi.mp (hi ▸ hx)
  rw [deriv_deriv_genAiryG μ hx']
  exact mul_pos (pow_pos hx' μ) (genAiryG_pos μ hx')

private lemma genAiryF_mul_deriv_genAiryG_lt_two (μ : ℕ) {x : ℝ} (hx : 0 < x) :
    genAiryF μ x * deriv (genAiryG μ) x < 2 := by
  have hw := wronskian_genAiryF_genAiryG μ hx
  have hneg : deriv (genAiryF μ) x * genAiryG μ x < 0 :=
    mul_neg_of_neg_of_pos (deriv_genAiryF_neg μ hx) (genAiryG_pos μ hx)
  linarith

private lemma neg_deriv_genAiryF_mul_genAiryG_lt_two (μ : ℕ) {x : ℝ} (hx : 0 < x) :
    -deriv (genAiryF μ) x * genAiryG μ x < 2 := by
  have hw := wronskian_genAiryF_genAiryG μ hx
  have hpos : 0 < genAiryF μ x * deriv (genAiryG μ) x :=
    mul_pos (genAiryF_pos μ hx) (deriv_genAiryG_pos μ hx)
  linarith

/-- Exponential decay $f_\mu(x) \to 0$ as $x \to +\infty$. -/
theorem tendsto_genAiryF_atTop (μ : ℕ) : Tendsto (genAiryF μ) atTop (𝓝 0) := by
  set c : ℝ := 2 / ((μ : ℝ) + 2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hbound : Tendsto (fun x : ℝ ↦ Real.exp (-c * x)) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop' hc)).congr
      fun x ↦ by dsimp only [Function.comp_apply, id_eq]; congr 1; ring
  have hscale : Tendsto (fun x : ℝ ↦ x ^ (-(μ : ℝ) / 4) *
      Real.exp (-c * x ^ (((μ : ℝ) + 2) / 2))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.exp_pos _).le)]
    have hr1 : x ^ (-(μ : ℝ) / 4) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith [Nat.cast_nonneg (α := ℝ) μ])
    have hr2 : x ≤ x ^ (((μ : ℝ) + 2) / 2) := by
      conv_lhs => rw [← Real.rpow_one x]
      exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [Nat.cast_nonneg (α := ℝ) μ])
    calc x ^ (-(μ : ℝ) / 4) * Real.exp (-c * x ^ (((μ : ℝ) + 2) / 2))
        ≤ 1 * Real.exp (-c * x) :=
          mul_le_mul hr1 (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le zero_le_one
      _ = Real.exp (-c * x) := one_mul _
  have hprod := (tendsto_genAiryF_div_atTop μ).mul hscale
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hne : x ^ (-(μ : ℝ) / 4) * Real.exp (-c * x ^ (((μ : ℝ) + 2) / 2)) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hx _).ne' (Real.exp_pos _).ne'
  dsimp [c] at hne ⊢
  exact div_mul_cancel₀ _ hne

/-- Derivative decay $f_\mu'(x) \to 0$ as $x \to +\infty$. -/
theorem tendsto_deriv_genAiryF_atTop (μ : ℕ) :
    Tendsto (deriv (genAiryF μ)) atTop (𝓝 0) := by
  have hsh : Tendsto (fun x : ℝ ↦ genAiryF μ (x - 1)) atTop (𝓝 0) :=
    ((tendsto_genAiryF_atTop μ).comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)).congr
      fun x ↦ by dsimp only [Function.comp_apply, id_eq]; rw [sub_eq_add_neg]
  have hdiff : Tendsto (fun x : ℝ ↦ genAiryF μ (x - 1) - genAiryF μ x) atTop (𝓝 0) := by
    simpa using hsh.sub (tendsto_genAiryF_atTop μ)
  have hneg : Tendsto (fun x : ℝ ↦ -deriv (genAiryF μ) x) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hdiff
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact neg_nonneg.mpr (deriv_genAiryF_neg μ hx).le
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope (genAiryF μ) (by linarith : x - 1 < x)
        ((contDiffOn_genAiryF μ).continuousOn.mono
          fun t ht ↦ Set.mem_Ioi.mpr (by linarith [ht.1]))
        (fun t ht ↦ (differentiableAt_genAiryF μ (by linarith [ht.1])).differentiableWithinAt)
      have hle : deriv (genAiryF μ) ξ ≤ deriv (genAiryF μ) x :=
        (strictMonoOn_deriv_genAiryF μ).monotoneOn (Set.mem_Ioi.mpr (by linarith [hξ.1]))
          (Set.mem_Ioi.mpr (by linarith)) hξ.2.le
      rw [show x - (x - 1) = 1 by ring, div_one] at hmvt
      linarith
  simpa using hneg.neg

/-- Tail comparison $f_\mu(x) \le -f_\mu'(x)$ for $x \ge 1$. -/
theorem genAiryF_le_neg_deriv_genAiryF (μ : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    genAiryF μ x ≤ -deriv (genAiryF μ) x := by
  have hi : interior (Set.Ici (1 : ℝ)) = Set.Ioi 1 := interior_Ici
  set h : ℝ → ℝ := fun t ↦ deriv (genAiryF μ) t ^ 2 - genAiryF μ t ^ 2
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt h
      (2 * deriv (genAiryF μ) t * (t ^ μ - 1) * genAiryF μ t) t := fun t ht ↦ by
    have ht' : 0 < t := Set.mem_Ioi.mp ht
    have hd1 := (differentiableAt_genAiryF μ ht').hasDerivAt
    have hd2 := (differentiableAt_deriv_genAiryF μ ht').hasDerivAt
    refine ((hd2.pow 2).sub (hd1.pow 2)).congr_deriv ?_
    simp only [deriv_deriv_genAiryF μ ht']; ring
  have hant : AntitoneOn h (Set.Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici (1 : ℝ)) ?_ ?_ fun t ht ↦ ?_
    · exact fun t ht ↦ (hderiv t (Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp ht])))
        |>.continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hderiv t (Set.mem_Ioi.mpr
        (lt_trans zero_lt_one (Set.mem_Ioi.mp (hi ▸ ht)))))
        |>.differentiableAt.differentiableWithinAt
    · have ht1 : 1 < t := Set.mem_Ioi.mp (hi ▸ ht)
      have ht0 : 0 < t := lt_trans zero_lt_one ht1
      rw [(hderiv t ht0).deriv]
      have hpow : 1 ≤ t ^ μ := one_le_pow₀ ht1.le
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [deriv_genAiryF_neg μ ht0]) (by linarith))
        (genAiryF_pos μ ht0).le
  have hlim : Tendsto h atTop (𝓝 0) := by
    simpa [h] using
      ((tendsto_deriv_genAiryF_atTop μ).pow 2).sub ((tendsto_genAiryF_atTop μ).pow 2)
  have hnn : 0 ≤ h x :=
    le_of_tendsto hlim ((eventually_ge_atTop x).mono fun t ht ↦ hant hx (hx.trans ht) ht)
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hsq : genAiryF μ x ^ 2 ≤ (-deriv (genAiryF μ) x) ^ 2 := by dsimp [h] at hnn; linarith
  exact (abs_le_of_sq_le_sq' hsq (by linarith [deriv_genAiryF_neg μ hx0])).2

/-- Integrability of $f_\mu(t)^m (-f_\mu'(t))$ on $(a, \infty)$ for $a > 0$. -/
theorem integrableOn_pow_genAiryF_mul_neg_deriv (μ : ℕ) (m : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t ↦ genAiryF μ t ^ m * (-deriv (genAiryF μ) t)) (Set.Ioi a) := by
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  refine integrableOn_Ioi_deriv_of_nonneg'
    (g := fun t ↦ -genAiryF μ t ^ (m + 1) / ((m : ℝ) + 1)) (l := 0)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) ?_
  · have ht0 : 0 < t := lt_of_lt_of_le ha ht
    refine ((((differentiableAt_genAiryF μ ht0).hasDerivAt.pow (m + 1)).neg).div_const
      ((m : ℝ) + 1)).congr_deriv ?_
    push_cast; field_simp [hm]
  · have ht0 : 0 < t := lt_trans ha ht
    exact mul_nonneg (pow_nonneg (genAiryF_pos μ ht0).le m)
      (neg_nonneg.mpr (deriv_genAiryF_neg μ ht0).le)
  · simpa using (((tendsto_genAiryF_atTop μ).pow (m + 1)).neg).div_const ((m : ℝ) + 1)

/-- Exact tail integral $\int_a^\infty f_\mu(t)^m (-f_\mu'(t))\,dt =
f_\mu(a)^{m+1}/(m+1)$. -/
theorem integral_pow_genAiryF_mul_neg_deriv (μ : ℕ) (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi a, genAiryF μ t ^ m * (-deriv (genAiryF μ) t) =
      genAiryF μ a ^ (m + 1) / ((m : ℝ) + 1) := by
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun t ↦ -genAiryF μ t ^ (m + 1) / ((m : ℝ) + 1)) (l := 0)
    (fun t ht ↦ ((((differentiableAt_genAiryF μ (lt_of_lt_of_le ha ht)).hasDerivAt.pow
      (m + 1)).neg).div_const ((m : ℝ) + 1)).congr_deriv (by push_cast; field_simp [hm]))
    (fun t ht ↦ mul_nonneg (pow_nonneg (genAiryF_pos μ (lt_trans ha ht)).le m)
      (neg_nonneg.mpr (deriv_genAiryF_neg μ (lt_trans ha ht)).le))
    (by simpa using (((tendsto_genAiryF_atTop μ).pow (m + 1)).neg).div_const ((m : ℝ) + 1))
  rw [h]; ring

private lemma genAiryG_mul_genAiryF_cube_le (μ : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    genAiryG μ t * genAiryF μ t ^ 3 ≤ 2 * (genAiryF μ t ^ 1 * (-deriv (genAiryF μ) t)) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hf := genAiryF_pos μ ht0
  have hg := genAiryG_pos μ ht0
  have hdf := genAiryF_le_neg_deriv_genAiryF μ ht
  have hw := neg_deriv_genAiryF_mul_genAiryG_lt_two μ ht0
  calc genAiryG μ t * genAiryF μ t ^ 3
      = (genAiryF μ t * genAiryG μ t) * genAiryF μ t ^ 2 := by ring
    _ ≤ (-deriv (genAiryF μ) t * genAiryG μ t) * genAiryF μ t ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdf hg.le) (sq_nonneg _)
    _ ≤ 2 * (genAiryF μ t * genAiryF μ t) := by
        have := mul_le_mul_of_nonneg_right hw.le (sq_nonneg (genAiryF μ t))
        linarith
    _ ≤ 2 * (genAiryF μ t * (-deriv (genAiryF μ) t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdf hf.le) (by norm_num)
    _ = 2 * (genAiryF μ t ^ 1 * (-deriv (genAiryF μ) t)) := by ring

private lemma integrableOn_genAiryG_mul_genAiryF_cube (μ : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun t ↦ genAiryG μ t * genAiryF μ t ^ 3) (Set.Ioi a) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hdom := (integrableOn_pow_genAiryF_mul_neg_deriv μ 1 ha0).const_mul 2
  have hcont : ContinuousOn (fun t ↦ genAiryG μ t * genAiryF μ t ^ 3) (Set.Ioi a) :=
    ((contDiffOn_genAiryG μ).continuousOn.mul ((contDiffOn_genAiryF μ).continuousOn.pow 3)).mono
      (Set.Ioi_subset_Ioi ha0.le)
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 ≤ t := ha.trans (Set.mem_Ioi.mp ht).le
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  rw [Real.norm_of_nonneg
    (mul_nonneg (genAiryG_pos μ ht0).le (pow_nonneg (genAiryF_pos μ ht0).le 3))]
  exact genAiryG_mul_genAiryF_cube_le μ ht1

private lemma integral_genAiryG_mul_genAiryF_cube_le (μ : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    ∫ t in Set.Ioi a, genAiryG μ t * genAiryF μ t ^ 3 ≤ genAiryF μ a ^ 2 := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hdom := (integrableOn_pow_genAiryF_mul_neg_deriv μ 1 ha0).const_mul 2
  calc ∫ t in Set.Ioi a, genAiryG μ t * genAiryF μ t ^ 3
      ≤ ∫ t in Set.Ioi a, 2 * (genAiryF μ t ^ 1 * (-deriv (genAiryF μ) t)) :=
        setIntegral_mono_on (integrableOn_genAiryG_mul_genAiryF_cube μ ha) hdom measurableSet_Ioi
          fun t ht ↦ genAiryG_mul_genAiryF_cube_le μ (ha.trans (Set.mem_Ioi.mp ht).le)
    _ = 2 * ∫ t in Set.Ioi a, genAiryF μ t ^ 1 * (-deriv (genAiryF μ) t) := integral_const_mul _ _
    _ = genAiryF μ a ^ 2 := by rw [integral_pow_genAiryF_mul_neg_deriv μ 1 ha0]; push_cast; ring

/-- Tail integrability of $f_\mu(t)^4$ on $(a, \infty)$ for $a \ge 1$. -/
theorem integrableOn_genAiryF_pow_four (μ : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun t ↦ genAiryF μ t ^ 4) (Set.Ioi a) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hdom := integrableOn_pow_genAiryF_mul_neg_deriv μ 3 ha0
  have hcont : ContinuousOn (fun t ↦ genAiryF μ t ^ 4) (Set.Ioi a) :=
    ((contDiffOn_genAiryF μ).continuousOn.pow 4).mono (Set.Ioi_subset_Ioi ha0.le)
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 ≤ t := ha.trans (Set.mem_Ioi.mp ht).le
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hf := genAiryF_pos μ ht0
  rw [Real.norm_of_nonneg (pow_nonneg hf.le 4), show genAiryF μ t ^ 4 =
    genAiryF μ t ^ 3 * genAiryF μ t by ring]
  exact mul_le_mul_of_nonneg_left (genAiryF_le_neg_deriv_genAiryF μ ht1) (pow_nonneg hf.le 3)

/-- Tail bound $\int_a^\infty f_\mu(t)^4\,dt \le f_\mu(a)^4 / 4$ for $a \ge 1$. -/
theorem integral_genAiryF_pow_four_le (μ : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    ∫ t in Set.Ioi a, genAiryF μ t ^ 4 ≤ genAiryF μ a ^ 4 / 4 := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  calc ∫ t in Set.Ioi a, genAiryF μ t ^ 4
      ≤ ∫ t in Set.Ioi a, genAiryF μ t ^ 3 * (-deriv (genAiryF μ) t) := by
        refine setIntegral_mono_on (integrableOn_genAiryF_pow_four μ ha)
          (integrableOn_pow_genAiryF_mul_neg_deriv μ 3 ha0) measurableSet_Ioi fun t ht ↦ ?_
        have ht1 : 1 ≤ t := ha.trans (Set.mem_Ioi.mp ht).le
        have hf := genAiryF_pos μ (lt_of_lt_of_le zero_lt_one ht1)
        rw [show genAiryF μ t ^ 4 = genAiryF μ t ^ 3 * genAiryF μ t by ring]
        exact mul_le_mul_of_nonneg_left (genAiryF_le_neg_deriv_genAiryF μ ht1)
          (pow_nonneg hf.le 3)
    _ = genAiryF μ a ^ 4 / 4 := by
        rw [integral_pow_genAiryF_mul_neg_deriv μ 3 ha0]; push_cast; ring

private lemma deriv_genAiryG_mul_integral_genAiryF_pow_four_le (μ : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    deriv (genAiryG μ) a * (∫ t in Set.Ioi a, genAiryF μ t ^ 4) ≤
      (2 / 3) * genAiryF μ a ^ 3 := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  rw [← integral_const_mul]
  have hdom := (integrableOn_pow_genAiryF_mul_neg_deriv μ 2 ha0).const_mul 2
  calc ∫ t in Set.Ioi a, deriv (genAiryG μ) a * genAiryF μ t ^ 4
      ≤ ∫ t in Set.Ioi a, 2 * (genAiryF μ t ^ 2 * (-deriv (genAiryF μ) t)) := by
        refine setIntegral_mono_on ((integrableOn_genAiryF_pow_four μ ha).const_mul _) hdom
          measurableSet_Ioi fun t ht ↦ ?_
        have hta : a ≤ t := (Set.mem_Ioi.mp ht).le
        have ht1 : 1 ≤ t := ha.trans hta
        have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
        have hf := genAiryF_pos μ ht0
        have hdf := genAiryF_le_neg_deriv_genAiryF μ ht1
        have hdg : deriv (genAiryG μ) a ≤ deriv (genAiryG μ) t :=
          (strictMonoOn_deriv_genAiryG μ).monotoneOn ha0 ht0 hta
        have hw := genAiryF_mul_deriv_genAiryG_lt_two μ ht0
        calc deriv (genAiryG μ) a * genAiryF μ t ^ 4
            ≤ deriv (genAiryG μ) t * genAiryF μ t ^ 4 :=
              mul_le_mul_of_nonneg_right hdg (pow_nonneg hf.le 4)
          _ = (genAiryF μ t * deriv (genAiryG μ) t) *
              (genAiryF μ t ^ 2 * genAiryF μ t) := by ring
          _ ≤ 2 * (genAiryF μ t ^ 2 * (-deriv (genAiryF μ) t)) :=
              mul_le_mul hw.le (mul_le_mul_of_nonneg_left hdf (sq_nonneg _))
                (mul_nonneg (sq_nonneg _) hf.le) (by norm_num)
    _ = 2 * ∫ t in Set.Ioi a, genAiryF μ t ^ 2 * (-deriv (genAiryF μ) t) := integral_const_mul _ _
    _ = (2 / 3) * genAiryF μ a ^ 3 := by
        rw [integral_pow_genAiryF_mul_neg_deriv μ 2 ha0]; push_cast; ring

/-- Non-negativity and upper bound for the Volterra kernel
$f_\mu(x) g_\mu(t) - f_\mu(t) g_\mu(x)$. -/
theorem volterraKernel_bounds (μ : ℕ) {x t : ℝ} (hx : 0 < x) (hxt : x ≤ t) :
    0 ≤ genAiryF μ x * genAiryG μ t - genAiryF μ t * genAiryG μ x ∧
      genAiryF μ x * genAiryG μ t - genAiryF μ t * genAiryG μ x ≤
        genAiryF μ x * genAiryG μ t := by
  have ht : 0 < t := lt_of_lt_of_le hx hxt
  have hf : genAiryF μ t ≤ genAiryF μ x := (strictAntiOn_genAiryF μ).antitoneOn hx ht hxt
  have hg : genAiryG μ x ≤ genAiryG μ t := (strictMonoOn_genAiryG μ).monotoneOn hx ht hxt
  have hprod : genAiryF μ t * genAiryG μ x ≤ genAiryF μ x * genAiryG μ t :=
    mul_le_mul hf hg (genAiryG_pos μ hx).le (genAiryF_pos μ hx).le
  have hnn : 0 ≤ genAiryF μ t * genAiryG μ x :=
    mul_nonneg (genAiryF_pos μ ht).le (genAiryG_pos μ hx).le
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity of the Volterra kernel $f_\mu(x) g_\mu(t) - f_\mu(t) g_\mu(x)$ for
$0 < x < t$. -/
theorem volterraKernel_pos (μ : ℕ) {x t : ℝ} (hx : 0 < x) (hxt : x < t) :
    0 < genAiryF μ x * genAiryG μ t - genAiryF μ t * genAiryG μ x := by
  have ht : 0 < t := lt_trans hx hxt
  have hf : genAiryF μ t < genAiryF μ x := strictAntiOn_genAiryF μ hx ht hxt
  have hg : genAiryG μ x < genAiryG μ t := strictMonoOn_genAiryG μ hx ht hxt
  have hprod : genAiryF μ t * genAiryG μ x < genAiryF μ x * genAiryG μ t :=
    mul_lt_mul'' hf hg (genAiryF_pos μ ht).le (genAiryG_pos μ hx).le
  linarith

private lemma hasDerivAt_setIntegral_Ioi {h : ℝ → ℝ} {a : ℝ}
    (hcont : ContinuousOn h (Set.Ioi a)) (hint : IntegrableOn h (Set.Ioi a))
    {x : ℝ} (hx : a < x) :
    HasDerivAt (fun s ↦ ∫ t in Set.Ioi s, h t) (-h x) x := by
  set c := (a + x) / 2
  have hac : a < c := by dsimp [c]; linarith
  have hcx : c < x := by dsimp [c]; linarith
  have hint_c : IntegrableOn h (Set.Ioi c) := hint.mono_set (Set.Ioi_subset_Ioi hac.le)
  let g : ℝ → ℝ := fun t ↦ h (max t c)
  have hg_cont : Continuous g := hcont.comp_continuous (continuous_id.max continuous_const)
    fun t ↦ Set.mem_Ioi.mpr (lt_of_lt_of_le hac (le_max_right t c))
  have hev : (fun s ↦ ∫ t in Set.Ioi s, h t) =ᶠ[𝓝 x]
      fun s ↦ (∫ t in Set.Ioi c, h t) - ∫ t in c..s, g t := by
    filter_upwards [isOpen_Ioi.mem_nhds hcx] with s hs
    have hcs : c < s := Set.mem_Ioi.mp hs
    have hunion : Set.Ioi c = Set.Ioc c s ∪ Set.Ioi s := (Set.Ioc_union_Ioi_eq_Ioi hcs.le).symm
    have hdisj : Disjoint (Set.Ioc c s) (Set.Ioi s) := Set.Ioc_disjoint_Ioi_same
    have hsplit : ∫ t in Set.Ioi c, h t =
        (∫ t in Set.Ioc c s, h t) + ∫ t in Set.Ioi s, h t := by
      rw [hunion, setIntegral_union hdisj measurableSet_Ioi
        (hint_c.mono_set Set.Ioc_subset_Ioi_self) (hint_c.mono_set (Set.Ioi_subset_Ioi hcs.le))]
    have hcongr : ∫ t in c..s, g t = ∫ t in c..s, h t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        simp only [g, max_eq_left (Set.uIcc_of_le hcs.le ▸ ht).1]
    rw [hcongr, intervalIntegral.integral_of_le hcs.le]
    linarith
  have hd : HasDerivAt (fun s ↦ (∫ t in Set.Ioi c, h t) - ∫ t in c..s, g t) (0 - g x) x :=
    (hasDerivAt_const x (∫ t in Set.Ioi c, h t)).sub
      (hg_cont.integral_hasStrictDerivAt c x).hasDerivAt
  rw [zero_sub, show g x = h x from congrArg h (max_eq_left hcx.le)] at hd
  exact hd.congr_of_eventuallyEq hev

/-- Construct `IsRealPainleveIIMuOn` on an open set from first- and second-order
`HasDerivAt` data. -/
theorem isRealPainleveIIMuOn_of_hasDerivAt {μ : ℕ} {y y' : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hd1 : ∀ x ∈ J, HasDerivAt y (y' x) x)
    (hd2 : ∀ x ∈ J, HasDerivAt y' (2 * y x ^ 3 + x ^ μ * y x) x) :
    IsRealPainleveIIMuOn μ y J := by
  rw [isRealPainleveIIMuOn_iff]
  have hdeq1 : Set.EqOn (deriv y) y' J := fun x hx ↦ (hd1 x hx).deriv
  have hdeq2 : Set.EqOn (deriv y') (fun x ↦ 2 * y x ^ 3 + x ^ μ * y x) J :=
    fun x hx ↦ (hd2 x hx).deriv
  have hcont_y : ContinuousOn y J := fun x hx ↦ (hd1 x hx).continuousAt.continuousWithinAt
  have hcd_rhs : ContDiffOn ℝ 0 (fun x ↦ 2 * y x ^ 3 + x ^ μ * y x) J :=
    contDiffOn_zero.mpr (((continuousOn_const.mul (hcont_y.pow 3)).add
      ((continuousOn_id.pow μ).mul hcont_y)))
  have hcd_y' : ContDiffOn ℝ 1 y' J :=
    (contDiffOn_succ_iff_deriv_of_isOpen hJ (n := (0 : ℕ))).mpr
      ⟨fun x hx ↦ (hd2 x hx).differentiableAt.differentiableWithinAt, by simp,
        hcd_rhs.congr hdeq2⟩
  have hcd_y : ContDiffOn ℝ 2 y J :=
    (contDiffOn_succ_iff_deriv_of_isOpen hJ (n := (1 : ℕ))).mpr
      ⟨fun x hx ↦ (hd1 x hx).differentiableAt.differentiableWithinAt, by simp,
        hcd_y'.congr hdeq1⟩
  refine ⟨hJ, hcd_y, fun x hx ↦ ?_⟩
  have hev : deriv y =ᶠ[𝓝 x] y' :=
    Filter.eventually_of_mem (hJ.mem_nhds hx) fun t ht ↦ hdeq1 ht
  rw [hev.deriv_eq, hdeq2 hx]

/-! ### Uniform Right-Tail Volterra Contraction -/

private lemma tail_weighted_bounds (μ : ℕ) {a C : ℝ} (ha : 1 ≤ a) (hC : 0 ≤ C) (φ : ℝ → ℝ)
    (hcont : Continuous φ) (hφ : ∀ t, |φ t| ≤ C) :
    IntegrableOn (fun t ↦ genAiryG μ t * genAiryF μ t ^ 3 * φ t) (Set.Ioi a) ∧
      IntegrableOn (fun t ↦ genAiryF μ t ^ 4 * φ t) (Set.Ioi a) ∧
      |∫ t in Set.Ioi a, genAiryG μ t * genAiryF μ t ^ 3 * φ t| ≤ C * genAiryF μ a ^ 2 ∧
      |∫ t in Set.Ioi a, genAiryF μ t ^ 4 * φ t| ≤ C * (genAiryF μ a ^ 4 / 4) ∧
      |∫ t in Set.Ioi a, (genAiryG μ t - (genAiryG μ a / genAiryF μ a) * genAiryF μ t) *
        genAiryF μ t ^ 3 * φ t| ≤ C * genAiryF μ a ^ 2 := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hi1 : IntegrableOn (fun t ↦ genAiryG μ t * genAiryF μ t ^ 3 * φ t) (Set.Ioi a) := by
    refine ((integrableOn_genAiryG_mul_genAiryF_cube μ ha).mul_const C).mono'
      ((((contDiffOn_genAiryG μ).continuousOn.mul
        ((contDiffOn_genAiryF μ).continuousOn.pow 3)).mono
        (Set.Ioi_subset_Ioi ha0.le) |>.mul hcont.continuousOn).aestronglyMeasurable
          measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans ha0 (Set.mem_Ioi.mp ht)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (mul_nonneg (genAiryG_pos μ ht0).le (pow_nonneg (genAiryF_pos μ ht0).le 3))]
    exact mul_le_mul_of_nonneg_left (hφ t)
      (mul_nonneg (genAiryG_pos μ ht0).le (pow_nonneg (genAiryF_pos μ ht0).le 3))
  have hi2 : IntegrableOn (fun t ↦ genAiryF μ t ^ 4 * φ t) (Set.Ioi a) := by
    refine ((integrableOn_genAiryF_pow_four μ ha).mul_const C).mono'
      ((((contDiffOn_genAiryF μ).continuousOn.pow 4).mono (Set.Ioi_subset_Ioi ha0.le)
        |>.mul hcont.continuousOn).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans ha0 (Set.mem_Ioi.mp ht)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (genAiryF_pos μ ht0).le 4)]
    exact mul_le_mul_of_nonneg_left (hφ t) (pow_nonneg (genAiryF_pos μ ht0).le 4)
  have hb1 : |∫ t in Set.Ioi a, genAiryG μ t * genAiryF μ t ^ 3 * φ t| ≤
      C * genAiryF μ a ^ 2 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hi1.norm
      ((integrableOn_genAiryG_mul_genAiryF_cube μ ha).mul_const C) measurableSet_Ioi
        fun t ht ↦ ?_) |>.trans ?_)
    · have ht0 : 0 < t := lt_trans ha0 (Set.mem_Ioi.mp ht)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
        (mul_nonneg (genAiryG_pos μ ht0).le (pow_nonneg (genAiryF_pos μ ht0).le 3))]
      exact mul_le_mul_of_nonneg_left (hφ t)
        (mul_nonneg (genAiryG_pos μ ht0).le (pow_nonneg (genAiryF_pos μ ht0).le 3))
    · rw [integral_mul_const, mul_comm]
      exact mul_le_mul_of_nonneg_left (integral_genAiryG_mul_genAiryF_cube_le μ ha) hC
  have hb2 : |∫ t in Set.Ioi a, genAiryF μ t ^ 4 * φ t| ≤ C * (genAiryF μ a ^ 4 / 4) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hi2.norm
      ((integrableOn_genAiryF_pow_four μ ha).mul_const C) measurableSet_Ioi fun t ht ↦ ?_)
      |>.trans ?_)
    · have ht0 : 0 < t := lt_trans ha0 (Set.mem_Ioi.mp ht)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (genAiryF_pos μ ht0).le 4)]
      exact mul_le_mul_of_nonneg_left (hφ t) (pow_nonneg (genAiryF_pos μ ht0).le 4)
    · rw [integral_mul_const, mul_comm]
      exact mul_le_mul_of_nonneg_left (integral_genAiryF_pow_four_le μ ha) hC
  have hi3 : IntegrableOn (fun t ↦
      (genAiryG μ t - (genAiryG μ a / genAiryF μ a) * genAiryF μ t) * genAiryF μ t ^ 3 * φ t)
      (Set.Ioi a) :=
    IntegrableOn.congr_fun (hi1.sub (hi2.const_mul (genAiryG μ a / genAiryF μ a)))
      (fun t _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hb3 : |∫ t in Set.Ioi a,
      (genAiryG μ t - (genAiryG μ a / genAiryF μ a) * genAiryF μ t) * genAiryF μ t ^ 3 * φ t| ≤
      C * genAiryF μ a ^ 2 := by
    have hf_pos := genAiryF_pos μ ha0
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hi3.norm
      ((integrableOn_genAiryG_mul_genAiryF_cube μ ha).mul_const C) measurableSet_Ioi
        fun t ht ↦ ?_) |>.trans ?_)
    · have hta : a ≤ t := (Set.mem_Ioi.mp ht).le
      have ht0 : 0 < t := lt_of_lt_of_le ha0 hta
      obtain ⟨hk1, _⟩ := volterraKernel_bounds μ ha0 hta
      have hker_nn : 0 ≤ genAiryG μ t - (genAiryG μ a / genAiryF μ a) * genAiryF μ t := by
        have := div_nonneg hk1 hf_pos.le
        rwa [sub_div, mul_div_cancel_left₀ _ hf_pos.ne',
          show genAiryF μ t * genAiryG μ a / genAiryF μ a =
            (genAiryG μ a / genAiryF μ a) * genAiryF μ t by ring] at this
      have hker_le :
          genAiryG μ t - (genAiryG μ a / genAiryF μ a) * genAiryF μ t ≤ genAiryG μ t := by
        have : 0 ≤ (genAiryG μ a / genAiryF μ a) * genAiryF μ t :=
          mul_nonneg (div_nonneg (genAiryG_pos μ ha0).le hf_pos.le) (genAiryF_pos μ ht0).le
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hker_nn,
        abs_of_nonneg (pow_nonneg (genAiryF_pos μ ht0).le 3)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hker_le (pow_nonneg (genAiryF_pos μ ht0).le 3))
        (hφ t) (abs_nonneg _)
        (mul_nonneg (genAiryG_pos μ ht0).le (pow_nonneg (genAiryF_pos μ ht0).le 3))
    · rw [integral_mul_const, mul_comm]
      exact mul_le_mul_of_nonneg_left (integral_genAiryG_mul_genAiryF_cube_le μ ha) hC
  exact ⟨hi1, hi2, hb1, hb2, hb3⟩

private noncomputable def extBCF (X₀ : ℝ) (u : Set.Ici X₀ →ᵇ ℝ) (t : ℝ) : ℝ :=
  u ⟨max t X₀, le_max_right t X₀⟩

private lemma extBCF_of_ge {X₀ : ℝ} (u : Set.Ici X₀ →ᵇ ℝ) {t : ℝ} (ht : X₀ ≤ t) :
    extBCF X₀ u t = u ⟨t, ht⟩ :=
  congrArg u (Subtype.ext (max_eq_left ht))

private lemma continuous_extBCF (X₀ : ℝ) (u : Set.Ici X₀ →ᵇ ℝ) : Continuous (extBCF X₀ u) :=
  u.continuous.comp ((continuous_id.max continuous_const).subtype_mk _)

private lemma abs_extBCF_le (X₀ : ℝ) (u : Set.Ici X₀ →ᵇ ℝ) (t : ℝ) : |extBCF X₀ u t| ≤ ‖u‖ :=
  Real.norm_eq_abs _ ▸ u.norm_coe_le_norm ⟨max t X₀, le_max_right t X₀⟩

private lemma abs_extBCF_cube_sub_le (X₀ : ℝ) {R : ℝ} {u v : Set.Ici X₀ →ᵇ ℝ}
    (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (hR : 0 ≤ R) (t : ℝ) :
    |extBCF X₀ u t ^ 3 - extBCF X₀ v t ^ 3| ≤ 3 * R ^ 2 * ‖u - v‖ := by
  set a := extBCF X₀ u t; set b := extBCF X₀ v t
  have ha : |a| ≤ R := (abs_extBCF_le X₀ u t).trans hu
  have hb : |b| ≤ R := (abs_extBCF_le X₀ v t).trans hv
  have hab : |a - b| ≤ ‖u - v‖ := by
    simpa [a, b, extBCF, Real.norm_eq_abs] using
      (u - v).norm_coe_le_norm ⟨max t X₀, le_max_right t X₀⟩
  have hsq : |a ^ 2 + a * b + b ^ 2| ≤ 3 * R ^ 2 := by
    have h1 : |a| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
    have h2 : |b| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
    have h3 : |a| * |b| ≤ R * R := mul_le_mul ha hb (abs_nonneg _) hR
    have htri : |a ^ 2 + a * b + b ^ 2| ≤ |a| ^ 2 + |a| * |b| + |b| ^ 2 := by
      calc |a ^ 2 + a * b + b ^ 2| ≤ |a ^ 2 + a * b| + |b ^ 2| := abs_add_le _ _
        _ ≤ |a ^ 2| + |a * b| + |b ^ 2| := by linarith [abs_add_le (a ^ 2) (a * b)]
        _ = |a| ^ 2 + |a| * |b| + |b| ^ 2 := by simp [abs_mul, sq_abs]
    linarith
  rw [show a ^ 3 - b ^ 3 = (a ^ 2 + a * b + b ^ 2) * (a - b) by ring, abs_mul]
  exact mul_le_mul hsq hab (abs_nonneg _) (by positivity)

private noncomputable def rawVolterra (μ : ℕ) (X₀ k : ℝ) (u : Set.Ici X₀ →ᵇ ℝ)
    (x : Set.Ici X₀) : ℝ :=
  k + (∫ t in Set.Ioi (x : ℝ), genAiryG μ t * genAiryF μ t ^ 3 * extBCF X₀ u t ^ 3) -
    (genAiryG μ x / genAiryF μ x) *
      (∫ t in Set.Ioi (x : ℝ), genAiryF μ t ^ 4 * extBCF X₀ u t ^ 3)

private lemma rawVolterra_eq_combined (μ : ℕ) {X₀ : ℝ} (hX₀ : 2 ≤ X₀) (k : ℝ)
    (u : Set.Ici X₀ →ᵇ ℝ) (x : Set.Ici X₀) :
    rawVolterra μ X₀ k u x = k + ∫ t in Set.Ioi (x : ℝ),
      (genAiryG μ t - (genAiryG μ x / genAiryF μ x) * genAiryF μ t) *
        genAiryF μ t ^ 3 * extBCF X₀ u t ^ 3 := by
  have hx1 : 1 ≤ (x : ℝ) := (by linarith : (1 : ℝ) ≤ X₀).trans (Set.mem_Ici.mp x.2)
  obtain ⟨hi1, hi2, _, _, _⟩ := tail_weighted_bounds μ hx1 (pow_nonneg (norm_nonneg u) 3)
    (fun t ↦ extBCF X₀ u t ^ 3) ((continuous_extBCF X₀ u).pow 3)
    (fun t ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_extBCF_le X₀ u t) 3)
  rw [rawVolterra, ← integral_const_mul, add_sub_assoc,
    ← integral_sub hi1 (hi2.const_mul (genAiryG μ x / genAiryF μ x))]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_; ring

private lemma continuous_rawVolterra (μ : ℕ) {X₀ : ℝ} (hX₀ : 2 ≤ X₀) (k : ℝ)
    (u : Set.Ici X₀ →ᵇ ℝ) : Continuous (rawVolterra μ X₀ k u) := by
  obtain ⟨hi1, hi2, _, _, _⟩ := tail_weighted_bounds μ le_rfl (pow_nonneg (norm_nonneg u) 3)
    (fun t ↦ extBCF X₀ u t ^ 3) ((continuous_extBCF X₀ u).pow 3)
    (fun t ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_extBCF_le X₀ u t) 3)
  have hu_cont : ContinuousOn (fun t ↦ extBCF X₀ u t ^ 3) (Set.Ioi 1) :=
    ((continuous_extBCF X₀ u).pow 3).continuousOn
  have hc1 : ContinuousOn (fun t ↦ genAiryG μ t * genAiryF μ t ^ 3 * extBCF X₀ u t ^ 3)
      (Set.Ioi 1) :=
    (((contDiffOn_genAiryG μ).continuousOn.mul ((contDiffOn_genAiryF μ).continuousOn.pow 3)).mono
      (Set.Ioi_subset_Ioi zero_le_one)).mul hu_cont
  have hc2 : ContinuousOn (fun t ↦ genAiryF μ t ^ 4 * extBCF X₀ u t ^ 3) (Set.Ioi 1) :=
    (((contDiffOn_genAiryF μ).continuousOn.pow 4).mono
      (Set.Ioi_subset_Ioi zero_le_one)).mul hu_cont
  have hI1 : Continuous fun x : Set.Ici X₀ ↦
      ∫ t in Set.Ioi (x : ℝ), genAiryG μ t * genAiryF μ t ^ 3 * extBCF X₀ u t ^ 3 :=
    continuous_iff_continuousAt.mpr fun x ↦
      ((hasDerivAt_setIntegral_Ioi hc1 hi1
        (by linarith [Set.mem_Ici.mp x.2] : (1 : ℝ) < x)).continuousAt).comp
        continuous_subtype_val.continuousAt
  have hI2 : Continuous fun x : Set.Ici X₀ ↦
      ∫ t in Set.Ioi (x : ℝ), genAiryF μ t ^ 4 * extBCF X₀ u t ^ 3 :=
    continuous_iff_continuousAt.mpr fun x ↦
      ((hasDerivAt_setIntegral_Ioi hc2 hi2
        (by linarith [Set.mem_Ici.mp x.2] : (1 : ℝ) < x)).continuousAt).comp
        continuous_subtype_val.continuousAt
  have hfg : Continuous fun x : Set.Ici X₀ ↦ genAiryG μ x / genAiryF μ x :=
    (((contDiffOn_genAiryG μ).continuousOn.comp_continuous continuous_subtype_val
      fun x ↦ Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp x.2]))).div
      (((contDiffOn_genAiryF μ).continuousOn.comp_continuous continuous_subtype_val
        fun x ↦ Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp x.2])))
      fun x ↦ (genAiryF_pos μ (by linarith [Set.mem_Ici.mp x.2])).ne'
  exact (continuous_const.add hI1).sub (hfg.mul hI2)

private lemma abs_rawVolterra_le (μ : ℕ) {X₀ : ℝ} (hX₀ : 2 ≤ X₀) (k : ℝ)
    (u : Set.Ici X₀ →ᵇ ℝ) (x : Set.Ici X₀) :
    |rawVolterra μ X₀ k u x| ≤ |k| + ‖u‖ ^ 3 * genAiryF μ X₀ ^ 2 := by
  have hxX : X₀ ≤ (x : ℝ) := Set.mem_Ici.mp x.2
  have hx0 : 0 < (x : ℝ) := by linarith
  have hx1 : 1 ≤ (x : ℝ) := by linarith
  rw [rawVolterra_eq_combined μ hX₀ k u x]
  obtain ⟨_, _, _, _, hb3⟩ := tail_weighted_bounds μ hx1 (pow_nonneg (norm_nonneg u) 3)
    (fun t ↦ extBCF X₀ u t ^ 3) ((continuous_extBCF X₀ u).pow 3)
    (fun t ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_extBCF_le X₀ u t) 3)
  have hfx_le : genAiryF μ x ^ 2 ≤ genAiryF μ X₀ ^ 2 :=
    pow_le_pow_left₀ (genAiryF_pos μ hx0).le
      ((strictAntiOn_genAiryF μ).antitoneOn (by linarith : (0 : ℝ) < X₀) hx0 hxX) 2
  calc |k + _| ≤ |k| + |_| := abs_add_le _ _
    _ ≤ |k| + ‖u‖ ^ 3 * genAiryF μ x ^ 2 := add_le_add_right hb3 |k|
    _ ≤ |k| + ‖u‖ ^ 3 * genAiryF μ X₀ ^ 2 :=
        add_le_add_right (mul_le_mul_of_nonneg_left hfx_le (pow_nonneg (norm_nonneg u) 3)) |k|

private noncomputable def volterraOp (μ : ℕ) {X₀ : ℝ} (hX₀ : 2 ≤ X₀) (k : ℝ)
    (u : Set.Ici X₀ →ᵇ ℝ) : Set.Ici X₀ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (rawVolterra μ X₀ k u)
    (continuous_rawVolterra μ hX₀ k u) (|k| + ‖u‖ ^ 3 * genAiryF μ X₀ ^ 2)
    fun x ↦ Real.norm_eq_abs _ ▸ abs_rawVolterra_le μ hX₀ k u x

private lemma abs_volterraOp_sub_le (μ : ℕ) {X₀ R : ℝ} (hX₀ : 2 ≤ X₀) (hR : 0 ≤ R) (k₁ k₂ : ℝ)
    {u v : Set.Ici X₀ →ᵇ ℝ} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (x : Set.Ici X₀) :
    |volterraOp μ hX₀ k₁ u x - volterraOp μ hX₀ k₂ v x| ≤
      |k₁ - k₂| + 3 * R ^ 2 * genAiryF μ X₀ ^ 2 * ‖u - v‖ := by
  have hxX : X₀ ≤ (x : ℝ) := Set.mem_Ici.mp x.2
  have hx0 : 0 < (x : ℝ) := by linarith
  have hx1 : 1 ≤ (x : ℝ) := by linarith
  change |rawVolterra μ X₀ k₁ u x - rawVolterra μ X₀ k₂ v x| ≤ _
  rw [rawVolterra_eq_combined μ hX₀ k₁ u x, rawVolterra_eq_combined μ hX₀ k₂ v x]
  obtain ⟨hi1u, hi2u, _, _, _⟩ := tail_weighted_bounds μ hx1 (pow_nonneg (norm_nonneg u) 3)
    (fun t ↦ extBCF X₀ u t ^ 3) ((continuous_extBCF X₀ u).pow 3)
    (fun t ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_extBCF_le X₀ u t) 3)
  obtain ⟨hi1v, hi2v, _, _, _⟩ := tail_weighted_bounds μ hx1 (pow_nonneg (norm_nonneg v) 3)
    (fun t ↦ extBCF X₀ v t ^ 3) ((continuous_extBCF X₀ v).pow 3)
    (fun t ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_extBCF_le X₀ v t) 3)
  have hiu : IntegrableOn (fun t ↦ (genAiryG μ t - (genAiryG μ x / genAiryF μ x) * genAiryF μ t) *
      genAiryF μ t ^ 3 * extBCF X₀ u t ^ 3) (Set.Ioi (x : ℝ)) :=
    IntegrableOn.congr_fun (hi1u.sub (hi2u.const_mul (genAiryG μ x / genAiryF μ x)))
      (fun t _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hiv : IntegrableOn (fun t ↦ (genAiryG μ t - (genAiryG μ x / genAiryF μ x) * genAiryF μ t) *
      genAiryF μ t ^ 3 * extBCF X₀ v t ^ 3) (Set.Ioi (x : ℝ)) :=
    IntegrableOn.congr_fun (hi1v.sub (hi2v.const_mul (genAiryG μ x / genAiryF μ x)))
      (fun t _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  obtain ⟨_, _, _, _, hb3⟩ := tail_weighted_bounds μ hx1
    (by positivity : 0 ≤ 3 * R ^ 2 * ‖u - v‖)
    (fun t ↦ extBCF X₀ u t ^ 3 - extBCF X₀ v t ^ 3)
    (((continuous_extBCF X₀ u).pow 3).sub ((continuous_extBCF X₀ v).pow 3))
    (abs_extBCF_cube_sub_le X₀ hu hv hR)
  have hint_eq : (∫ t in Set.Ioi (x : ℝ),
        (genAiryG μ t - (genAiryG μ x / genAiryF μ x) * genAiryF μ t) *
          genAiryF μ t ^ 3 * extBCF X₀ u t ^ 3) -
      (∫ t in Set.Ioi (x : ℝ),
        (genAiryG μ t - (genAiryG μ x / genAiryF μ x) * genAiryF μ t) *
          genAiryF μ t ^ 3 * extBCF X₀ v t ^ 3) =
      ∫ t in Set.Ioi (x : ℝ),
        (genAiryG μ t - (genAiryG μ x / genAiryF μ x) * genAiryF μ t) *
          genAiryF μ t ^ 3 * (extBCF X₀ u t ^ 3 - extBCF X₀ v t ^ 3) := by
    rw [← integral_sub hiu hiv]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring
  have hfx_le : genAiryF μ x ^ 2 ≤ genAiryF μ X₀ ^ 2 :=
    pow_le_pow_left₀ (genAiryF_pos μ hx0).le
      ((strictAntiOn_genAiryF μ).antitoneOn (by linarith : (0 : ℝ) < X₀) hx0 hxX) 2
  set Iu := ∫ t in Set.Ioi (x : ℝ),
    (genAiryG μ t - (genAiryG μ x / genAiryF μ x) * genAiryF μ t) *
      genAiryF μ t ^ 3 * extBCF X₀ u t ^ 3
  set Iv := ∫ t in Set.Ioi (x : ℝ),
    (genAiryG μ t - (genAiryG μ x / genAiryF μ x) * genAiryF μ t) *
      genAiryF μ t ^ 3 * extBCF X₀ v t ^ 3
  rw [show (k₁ + Iu) - (k₂ + Iv) = (k₁ - k₂) + (Iu - Iv) by ring, hint_eq]
  calc |(k₁ - k₂) + _| ≤ |k₁ - k₂| + |_| := abs_add_le _ _
    _ ≤ |k₁ - k₂| + (3 * R ^ 2 * ‖u - v‖) * genAiryF μ x ^ 2 := add_le_add_right hb3 _
    _ ≤ |k₁ - k₂| + (3 * R ^ 2 * ‖u - v‖) * genAiryF μ X₀ ^ 2 :=
        add_le_add_right (mul_le_mul_of_nonneg_left hfx_le (by positivity)) _
    _ = |k₁ - k₂| + 3 * R ^ 2 * genAiryF μ X₀ ^ 2 * ‖u - v‖ := by ring

/-- Convergence $C f_\mu(x)^2 \to 0$ as $x \to +\infty$. -/
theorem tendsto_const_mul_genAiryF_sq (μ : ℕ) (C : ℝ) :
    Tendsto (fun x : ℝ ↦ C * genAiryF μ x ^ 2) atTop (𝓝 0) := by
  have h := ((tendsto_genAiryF_atTop μ).pow 2).const_mul C
  rwa [zero_pow two_ne_zero, mul_zero] at h

/-- Uniform Volterra contraction family $y_k(x)$ for $|k| \le K$ on $(X_0, \infty)$. -/
theorem exists_uniform_volterra_family (μ : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ (X₀ : ℝ) (yFam : ℝ → ℝ → ℝ), 2 ≤ X₀ ∧
      (∀ k : ℝ, |k| ≤ K → IsRealPainleveIIMuOn μ (yFam k) (Set.Ioi X₀) ∧
        Tendsto (fun x ↦ yFam k x / genAiryF μ x) atTop (𝓝 k) ∧
        Tendsto (fun x ↦ deriv (yFam k) x / deriv (genAiryF μ) x) atTop (𝓝 k) ∧
        (∀ x > X₀, IntegrableOn (fun t ↦
            (genAiryF μ x * genAiryG μ t - genAiryF μ t * genAiryG μ x) * yFam k t ^ 3)
            (Set.Ioi x) ∧
          yFam k x = k * genAiryF μ x + ∫ t in Set.Ioi x,
            (genAiryF μ x * genAiryG μ t - genAiryF μ t * genAiryG μ x) * yFam k t ^ 3 ∧
          deriv (yFam k) x = k * deriv (genAiryF μ) x +
            deriv (genAiryF μ) x * (∫ t in Set.Ioi x, genAiryG μ t * yFam k t ^ 3) -
            deriv (genAiryG μ) x * (∫ t in Set.Ioi x, genAiryF μ t * yFam k t ^ 3))) ∧
      (∀ x > X₀, ContinuousOn (fun k ↦ (yFam k x, deriv (yFam k) x))
        (Metric.closedBall (0 : ℝ) K)) := by
  set R : ℝ := K + 2
  have hR_ge : 2 ≤ R := by dsimp [R]; linarith
  have hR_pos : 0 < R := by linarith
  obtain ⟨X₀, hX₀_ge2, hX₀_small⟩ : ∃ X₀ : ℝ, 2 ≤ X₀ ∧ 6 * R ^ 3 * genAiryF μ X₀ ^ 2 ≤ 1 :=
    ((eventually_ge_atTop (2 : ℝ)).and
      ((tendsto_const_mul_genAiryF_sq μ (6 * R ^ 3)).eventually (ge_mem_nhds zero_lt_one))).exists
  have hsmall1 : R ^ 3 * genAiryF μ X₀ ^ 2 ≤ 1 := by
    have : 0 ≤ R ^ 3 * genAiryF μ X₀ ^ 2 := by positivity
    linarith
  have hsmall2 : 3 * R ^ 2 * genAiryF μ X₀ ^ 2 ≤ 1 / 2 := by
    have h1 : R ^ 2 ≤ R ^ 3 := by nlinarith
    have h2 : 0 ≤ genAiryF μ X₀ ^ 2 := sq_nonneg _
    nlinarith
  set s : Set (Set.Ici X₀ →ᵇ ℝ) := Metric.closedBall 0 R
  have hs_comp : IsComplete s := Metric.isClosed_closedBall.isComplete
  have h0_mem : (0 : Set.Ici X₀ →ᵇ ℝ) ∈ s := Metric.mem_closedBall_self hR_pos.le
  let kClamp : ℝ → ℝ := fun k ↦ max (-K) (min K k)
  have hkClamp_abs : ∀ k, |kClamp k| ≤ K := fun k ↦
    abs_le.mpr ⟨le_max_of_le_left le_rfl, max_le (by linarith) (min_le_left _ _)⟩
  have hmaps : ∀ k, MapsTo (volterraOp μ hX₀_ge2 (kClamp k)) s s := fun k u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    refine (BoundedContinuousFunction.norm_le hR_pos.le).mpr fun x ↦ ?_
    rw [Real.norm_eq_abs]
    have hraw := abs_rawVolterra_le μ hX₀_ge2 (kClamp k) u x
    have hu3 : ‖u‖ ^ 3 * genAiryF μ X₀ ^ 2 ≤ R ^ 3 * genAiryF μ X₀ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg u) hu 3) (sq_nonneg _)
    have hk_le : |kClamp k| ≤ K := hkClamp_abs k
    change |rawVolterra μ X₀ (kClamp k) u x| ≤ R
    dsimp [R] at *; linarith
  have hcontr : ∀ k, ContractingWith ⟨1 / 2, by norm_num⟩
      ((hmaps k).restrict (volterraOp μ hX₀_ge2 (kClamp k)) s s) := fun k ↦ by
    refine ⟨Subtype.mk_lt_mk.mpr (by norm_num), LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    change dist (volterraOp μ hX₀_ge2 (kClamp k) u.1)
      (volterraOp μ hX₀_ge2 (kClamp k) v.1) ≤ (1 / 2 : ℝ) * dist u.1 v.1
    rw [dist_eq_norm, dist_eq_norm]
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x ↦ ?_
    rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
    have hu : ‖u.1‖ ≤ R := dist_zero_right u.1 ▸ Metric.mem_closedBall.mp u.2
    have hv : ‖v.1‖ ≤ R := dist_zero_right v.1 ▸ Metric.mem_closedBall.mp v.2
    have hsub := abs_volterraOp_sub_le μ hX₀_ge2 hR_pos.le (kClamp k) (kClamp k) hu hv x
    rw [sub_self, abs_zero, zero_add] at hsub
    exact hsub.trans (mul_le_mul_of_nonneg_right hsmall2 (norm_nonneg _))
  let uFam : ℝ → (Set.Ici X₀ →ᵇ ℝ) := fun k ↦
    ContractingWith.efixedPoint' (volterraOp μ hX₀_ge2 (kClamp k)) hs_comp (hmaps k)
      (hcontr k) 0 h0_mem (edist_ne_top _ _)
  have hu_norm : ∀ k, ‖uFam k‖ ≤ R := fun k ↦
    dist_zero_right (uFam k) ▸ Metric.mem_closedBall.mp
      (ContractingWith.efixedPoint_mem' hs_comp (hmaps k) (hcontr k) h0_mem (edist_ne_top _ _))
  have hu_fix : ∀ k, volterraOp μ hX₀_ge2 (kClamp k) (uFam k) = uFam k := fun k ↦
    ContractingWith.efixedPoint_isFixedPt' hs_comp (hmaps k) (hcontr k) h0_mem (edist_ne_top _ _)
  have hu_lip : ∀ k₁ k₂, ‖uFam k₁ - uFam k₂‖ ≤ 2 * |kClamp k₁ - kClamp k₂| := fun k₁ k₂ ↦ by
    have hle : ‖uFam k₁ - uFam k₂‖ ≤
        |kClamp k₁ - kClamp k₂| + (1 / 2) * ‖uFam k₁ - uFam k₂‖ := by
      refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x ↦ ?_
      rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
      have hsub := abs_volterraOp_sub_le μ hX₀_ge2 hR_pos.le (kClamp k₁) (kClamp k₂)
        (hu_norm k₁) (hu_norm k₂) x
      rw [hu_fix k₁, hu_fix k₂] at hsub
      linarith [mul_le_mul_of_nonneg_right hsmall2 (norm_nonneg (uFam k₁ - uFam k₂))]
    linarith
  let yFam : ℝ → ℝ → ℝ := fun k x ↦ genAiryF μ x * extBCF X₀ (uFam k) x
  have hp1 : ∀ k : ℝ, |k| ≤ K → IsRealPainleveIIMuOn μ (yFam k) (Set.Ioi X₀) ∧
      Tendsto (fun x ↦ yFam k x / genAiryF μ x) atTop (𝓝 k) ∧
      Tendsto (fun x ↦ deriv (yFam k) x / deriv (genAiryF μ) x) atTop (𝓝 k) ∧
      (∀ x > X₀, IntegrableOn (fun t ↦
          (genAiryF μ x * genAiryG μ t - genAiryF μ t * genAiryG μ x) * yFam k t ^ 3)
          (Set.Ioi x) ∧
        yFam k x = k * genAiryF μ x + ∫ t in Set.Ioi x,
          (genAiryF μ x * genAiryG μ t - genAiryF μ t * genAiryG μ x) * yFam k t ^ 3 ∧
        deriv (yFam k) x = k * deriv (genAiryF μ) x +
          deriv (genAiryF μ) x * (∫ t in Set.Ioi x, genAiryG μ t * yFam k t ^ 3) -
          deriv (genAiryG μ) x * (∫ t in Set.Ioi x, genAiryF μ t * yFam k t ^ 3)) := by
    intro k hk
    have hkc : kClamp k = k := by
      dsimp [kClamp]; rw [min_eq_right (abs_le.mp hk).2, max_eq_right (abs_le.mp hk).1]
    have hu_cube_le : ∀ t, |extBCF X₀ (uFam k) t ^ 3| ≤ R ^ 3 := fun t ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_extBCF_le X₀ (uFam k) t).trans (hu_norm k)) 3
    obtain ⟨hi1, hi2, _, _, _⟩ := tail_weighted_bounds μ le_rfl (by positivity)
      (fun t ↦ extBCF X₀ (uFam k) t ^ 3) ((continuous_extBCF X₀ (uFam k)).pow 3) hu_cube_le
    have hy_eq : ∀ (t : ℝ) (ht : X₀ ≤ t), yFam k t = genAiryF μ t * uFam k ⟨t, ht⟩ :=
      fun t ht ↦ by dsimp only [yFam]; rw [extBCF_of_ge (uFam k) ht]
    have hint_gy3 : IntegrableOn (fun t ↦ genAiryG μ t * yFam k t ^ 3) (Set.Ioi X₀) :=
      (hi1.mono_set (Set.Ioi_subset_Ioi (by linarith))).congr_fun
        (fun t _ ↦ by dsimp [yFam]; ring) measurableSet_Ioi
    have hint_fy3 : IntegrableOn (fun t ↦ genAiryF μ t * yFam k t ^ 3) (Set.Ioi X₀) :=
      (hi2.mono_set (Set.Ioi_subset_Ioi (by linarith))).congr_fun
        (fun t _ ↦ by dsimp [yFam]; ring) measurableSet_Ioi
    have hcont_y : ContinuousOn (yFam k) (Set.Ioi 0) :=
      (contDiffOn_genAiryF μ).continuousOn.mul (continuous_extBCF X₀ (uFam k)).continuousOn
    have hcont_gy3 : ContinuousOn (fun t ↦ genAiryG μ t * yFam k t ^ 3) (Set.Ioi X₀) :=
      ((contDiffOn_genAiryG μ).continuousOn.mul (hcont_y.pow 3)).mono
        (Set.Ioi_subset_Ioi (by linarith))
    have hcont_fy3 : ContinuousOn (fun t ↦ genAiryF μ t * yFam k t ^ 3) (Set.Ioi X₀) :=
      ((contDiffOn_genAiryF μ).continuousOn.mul (hcont_y.pow 3)).mono
        (Set.Ioi_subset_Ioi (by linarith))
    have hy_split : ∀ x ≥ X₀, yFam k x = k * genAiryF μ x +
        genAiryF μ x * (∫ t in Set.Ioi x, genAiryG μ t * yFam k t ^ 3) -
        genAiryG μ x * (∫ t in Set.Ioi x, genAiryF μ t * yFam k t ^ 3) := fun x hx ↦ by
      have hfix_x := congrArg (fun w : Set.Ici X₀ →ᵇ ℝ ↦ w ⟨x, hx⟩) (hu_fix k)
      change rawVolterra μ X₀ (kClamp k) (uFam k) ⟨x, hx⟩ = uFam k ⟨x, hx⟩ at hfix_x
      rw [hkc, rawVolterra] at hfix_x; dsimp only at hfix_x
      have hf_ne := (genAiryF_pos μ (by linarith : 0 < x)).ne'
      have hi1_eq : ∫ t in Set.Ioi x, genAiryG μ t * genAiryF μ t ^ 3 * extBCF X₀ (uFam k) t ^ 3 =
          ∫ t in Set.Ioi x, genAiryG μ t * yFam k t ^ 3 :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [yFam]; ring
      have hi2_eq : ∫ t in Set.Ioi x, genAiryF μ t ^ 4 * extBCF X₀ (uFam k) t ^ 3 =
          ∫ t in Set.Ioi x, genAiryF μ t * yFam k t ^ 3 :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [yFam]; ring
      rw [hi1_eq, hi2_eq] at hfix_x
      rw [hy_eq x hx, ← hfix_x]; field_simp [hf_ne]
    let y' : ℝ → ℝ := fun x ↦ k * deriv (genAiryF μ) x +
      deriv (genAiryF μ) x * (∫ t in Set.Ioi x, genAiryG μ t * yFam k t ^ 3) -
      deriv (genAiryG μ) x * (∫ t in Set.Ioi x, genAiryF μ t * yFam k t ^ 3)
    have hd1 : ∀ x ∈ Set.Ioi X₀, HasDerivAt (yFam k) (y' x) x := fun x hx ↦ by
      have hx' : X₀ < x := Set.mem_Ioi.mp hx
      have hx0 : 0 < x := by linarith
      have hd_f := (differentiableAt_genAiryF μ hx0).hasDerivAt
      have hd_g := (differentiableAt_genAiryG μ hx0).hasDerivAt
      have hd_I1 := hasDerivAt_setIntegral_Ioi hcont_gy3 hint_gy3 hx'
      have hd_I2 := hasDerivAt_setIntegral_Ioi hcont_fy3 hint_fy3 hx'
      have hev : yFam k =ᶠ[𝓝 x] fun s ↦ k * genAiryF μ s +
          genAiryF μ s * (∫ t in Set.Ioi s, genAiryG μ t * yFam k t ^ 3) -
          genAiryG μ s * (∫ t in Set.Ioi s, genAiryF μ t * yFam k t ^ 3) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx'] with s hs using hy_split s hs.le
      exact (((hd_f.const_mul k).add (hd_f.mul hd_I1)).sub (hd_g.mul hd_I2)).congr_of_eventuallyEq
        hev |>.congr_deriv (by dsimp [y']; ring)
    have hd2 : ∀ x ∈ Set.Ioi X₀,
        HasDerivAt y' (2 * yFam k x ^ 3 + x ^ μ * yFam k x) x := fun x hx ↦ by
      have hx' : X₀ < x := Set.mem_Ioi.mp hx
      have hx0 : 0 < x := by linarith
      have hd_df := (differentiableAt_deriv_genAiryF μ hx0).hasDerivAt
      have hd_dg := (differentiableAt_deriv_genAiryG μ hx0).hasDerivAt
      have hd_I1 := hasDerivAt_setIntegral_Ioi hcont_gy3 hint_gy3 hx'
      have hd_I2 := hasDerivAt_setIntegral_Ioi hcont_fy3 hint_fy3 hx'
      refine (((hd_df.const_mul k).add (hd_df.mul hd_I1)).sub (hd_dg.mul hd_I2)).congr_deriv ?_
      rw [deriv_deriv_genAiryF μ hx0, deriv_deriv_genAiryG μ hx0]
      linear_combination x ^ μ * (hy_split x hx'.le).symm +
        yFam k x ^ 3 * wronskian_genAiryF_genAiryG μ hx0
    have htend_y : Tendsto (fun x ↦ yFam k x / genAiryF μ x) atTop (𝓝 k) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (tendsto_const_mul_genAiryF_sq μ (R ^ 3))
      filter_upwards [eventually_gt_atTop X₀] with x hx
      have hx0 : 0 < x := by linarith
      have hx1 : 1 ≤ x := by linarith
      have hfix_x := congrArg (fun w : Set.Ici X₀ →ᵇ ℝ ↦ w ⟨x, hx.le⟩) (hu_fix k)
      change rawVolterra μ X₀ (kClamp k) (uFam k) ⟨x, hx.le⟩ = uFam k ⟨x, hx.le⟩ at hfix_x
      rw [hy_eq x hx.le, mul_div_cancel_left₀ _ (genAiryF_pos μ hx0).ne', ← hfix_x,
        rawVolterra_eq_combined μ hX₀_ge2 (kClamp k) (uFam k) ⟨x, hx.le⟩, hkc,
        add_sub_cancel_left, Real.norm_eq_abs]
      dsimp only
      exact (tail_weighted_bounds μ hx1 (by positivity) (fun t ↦ extBCF X₀ (uFam k) t ^ 3)
        ((continuous_extBCF X₀ (uFam k)).pow 3) hu_cube_le).2.2.2.2
    have htend_dy : Tendsto (fun x ↦ deriv (yFam k) x / deriv (genAiryF μ) x) atTop (𝓝 k) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (tendsto_const_mul_genAiryF_sq μ ((5 / 3) * R ^ 3))
      filter_upwards [eventually_gt_atTop X₀] with x hx
      have hx0 : 0 < x := by linarith
      have hx1 : 1 ≤ x := by linarith
      have hdf_neg := deriv_genAiryF_neg μ hx0
      have hdg_pos := deriv_genAiryG_pos μ hx0
      have hf_pos := genAiryF_pos μ hx0
      rw [(hd1 x hx).deriv]; dsimp only [y']
      rw [show (k * deriv (genAiryF μ) x +
            deriv (genAiryF μ) x * (∫ t in Set.Ioi x, genAiryG μ t * yFam k t ^ 3) -
            deriv (genAiryG μ) x * (∫ t in Set.Ioi x, genAiryF μ t * yFam k t ^ 3)) /
            deriv (genAiryF μ) x - k =
          (∫ t in Set.Ioi x, genAiryG μ t * yFam k t ^ 3) +
            (deriv (genAiryG μ) x / (-deriv (genAiryF μ) x)) *
              (∫ t in Set.Ioi x, genAiryF μ t * yFam k t ^ 3) by field_simp [hdf_neg.ne]; ring,
        Real.norm_eq_abs]
      have hb1 : |∫ t in Set.Ioi x, genAiryG μ t * yFam k t ^ 3| ≤ R ^ 3 * genAiryF μ x ^ 2 := by
        rw [show (∫ t in Set.Ioi x, genAiryG μ t * yFam k t ^ 3) =
          ∫ t in Set.Ioi x, genAiryG μ t * genAiryF μ t ^ 3 * extBCF X₀ (uFam k) t ^ 3 from
          setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [yFam]; ring]
        exact (tail_weighted_bounds μ hx1 (by positivity) (fun t ↦ extBCF X₀ (uFam k) t ^ 3)
          ((continuous_extBCF X₀ (uFam k)).pow 3) hu_cube_le).2.2.1
      have hb2_raw : |∫ t in Set.Ioi x, genAiryF μ t * yFam k t ^ 3| ≤
          R ^ 3 * ∫ t in Set.Ioi x, genAiryF μ t ^ 4 := by
        rw [← Real.norm_eq_abs, ← integral_const_mul]
        refine (norm_integral_le_integral_norm _).trans
          (setIntegral_mono_on (hint_fy3.mono_set (Set.Ioi_subset_Ioi hx.le)).norm
            ((integrableOn_genAiryF_pow_four μ hx1).const_mul _) measurableSet_Ioi fun t ht ↦ ?_)
        have ht0 : 0 < t := lt_trans hx0 (Set.mem_Ioi.mp ht)
        dsimp only [yFam]
        rw [Real.norm_eq_abs, mul_pow,
          show genAiryF μ t * (genAiryF μ t ^ 3 * extBCF X₀ (uFam k) t ^ 3) =
            genAiryF μ t ^ 4 * extBCF X₀ (uFam k) t ^ 3 by ring,
          abs_mul, abs_of_nonneg (pow_nonneg (genAiryF_pos μ ht0).le 4), mul_comm (R ^ 3)]
        exact mul_le_mul_of_nonneg_left (hu_cube_le t) (pow_nonneg (genAiryF_pos μ ht0).le 4)
      have hb2 : |(deriv (genAiryG μ) x / (-deriv (genAiryF μ) x)) *
          (∫ t in Set.Ioi x, genAiryF μ t * yFam k t ^ 3)| ≤
          (2 / 3) * R ^ 3 * genAiryF μ x ^ 2 := by
        rw [abs_mul, abs_of_pos (div_pos hdg_pos (neg_pos.mpr hdf_neg))]
        calc (deriv (genAiryG μ) x / -deriv (genAiryF μ) x) *
              |∫ t in Set.Ioi x, genAiryF μ t * yFam k t ^ 3|
            ≤ (deriv (genAiryG μ) x / genAiryF μ x) *
              (R ^ 3 * ∫ t in Set.Ioi x, genAiryF μ t ^ 4) :=
              mul_le_mul (div_le_div_of_nonneg_left hdg_pos.le hf_pos
                (genAiryF_le_neg_deriv_genAiryF μ hx1)) hb2_raw (abs_nonneg _)
                (div_nonneg hdg_pos.le hf_pos.le)
          _ = R ^ 3 * ((deriv (genAiryG μ) x * ∫ t in Set.Ioi x, genAiryF μ t ^ 4) /
              genAiryF μ x) := by ring
          _ ≤ R ^ 3 * (((2 / 3) * genAiryF μ x ^ 3) / genAiryF μ x) :=
              mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hf_pos).mpr
                (deriv_genAiryG_mul_integral_genAiryF_pow_four_le μ hx1)) (by positivity)
          _ = (2 / 3) * R ^ 3 * genAiryF μ x ^ 2 := by field_simp [hf_pos.ne']
      exact (abs_add_le _ _).trans (by linarith)
    refine ⟨isRealPainleveIIMuOn_of_hasDerivAt isOpen_Ioi hd1 hd2, htend_y, htend_dy,
      fun x hx ↦ ?_⟩
    have hi_g := (hint_gy3.mono_set (Set.Ioi_subset_Ioi hx.le)).const_mul (genAiryF μ x)
    have hi_f := (hint_fy3.mono_set (Set.Ioi_subset_Ioi hx.le)).const_mul (genAiryG μ x)
    refine ⟨IntegrableOn.congr_fun (hi_g.sub hi_f)
      (fun t _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi, ?_, (hd1 x hx).deriv⟩
    rw [hy_split x hx.le, ← integral_const_mul, ← integral_const_mul, add_sub_assoc,
      ← integral_sub hi_g hi_f]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_; ring
  refine ⟨X₀, yFam, hX₀_ge2, hp1, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  refine ContinuousOn.prodMk ?_ ?_
  · refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (2 * genAiryF μ x))
      fun k₁ hk₁ k₂ hk₂ ↦ ?_).continuousOn
    have hk1_abs : |k₁| ≤ K := by simpa [Real.norm_eq_abs] using Metric.mem_closedBall.mp hk₁
    have hk2_abs : |k₂| ≤ K := by simpa [Real.norm_eq_abs] using Metric.mem_closedBall.mp hk₂
    have hc1 : kClamp k₁ = k₁ := by
      dsimp [kClamp]; rw [min_eq_right (abs_le.mp hk1_abs).2, max_eq_right (abs_le.mp hk1_abs).1]
    have hc2 : kClamp k₂ = k₂ := by
      dsimp [kClamp]; rw [min_eq_right (abs_le.mp hk2_abs).2, max_eq_right (abs_le.mp hk2_abs).1]
    rw [Real.dist_eq, Real.dist_eq]; dsimp only [yFam]
    rw [extBCF_of_ge (uFam k₁) hx.le, extBCF_of_ge (uFam k₂) hx.le, ← mul_sub, abs_mul,
      abs_of_pos (genAiryF_pos μ hx0)]
    have hdiff : |uFam k₁ ⟨x, hx.le⟩ - uFam k₂ ⟨x, hx.le⟩| ≤ 2 * |k₁ - k₂| := by
      have h1 : |(uFam k₁ - uFam k₂) ⟨x, hx.le⟩| ≤ ‖uFam k₁ - uFam k₂‖ :=
        Real.norm_eq_abs _ ▸ (uFam k₁ - uFam k₂).norm_coe_le_norm ⟨x, hx.le⟩
      rw [FunLike.coe_sub, Pi.sub_apply] at h1
      exact h1.trans (by simpa [hc1, hc2] using hu_lip k₁ k₂)
    calc genAiryF μ x * |uFam k₁ ⟨x, hx.le⟩ - uFam k₂ ⟨x, hx.le⟩|
        ≤ genAiryF μ x * (2 * |k₁ - k₂|) :=
          mul_le_mul_of_nonneg_left hdiff (genAiryF_pos μ hx0).le
      _ = Real.toNNReal (2 * genAiryF μ x) * |k₁ - k₂| := by
          rw [Real.coe_toNNReal _ (mul_nonneg zero_le_two (genAiryF_pos μ hx0).le)]; ring
  · set L := |deriv (genAiryF μ) x| * (1 + 6 * R ^ 2 * genAiryF μ x ^ 2) +
      deriv (genAiryG μ) x * (6 * R ^ 2 * (genAiryF μ x ^ 4 / 4))
    have hL : 0 ≤ L := add_nonneg (mul_nonneg (abs_nonneg _) (by positivity))
      (mul_nonneg (deriv_genAiryG_pos μ hx0).le (by positivity))
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L) fun k₁ hk₁ k₂ hk₂ ↦ ?_)
      |>.continuousOn
    have hk1_abs : |k₁| ≤ K := by simpa [Real.norm_eq_abs] using Metric.mem_closedBall.mp hk₁
    have hk2_abs : |k₂| ≤ K := by simpa [Real.norm_eq_abs] using Metric.mem_closedBall.mp hk₂
    have hc1 : kClamp k₁ = k₁ := by
      dsimp [kClamp]; rw [min_eq_right (abs_le.mp hk1_abs).2, max_eq_right (abs_le.mp hk1_abs).1]
    have hc2 : kClamp k₂ = k₂ := by
      dsimp [kClamp]; rw [min_eq_right (abs_le.mp hk2_abs).2, max_eq_right (abs_le.mp hk2_abs).1]
    have hul : ‖uFam k₁ - uFam k₂‖ ≤ 2 * |k₁ - k₂| := by simpa [hc1, hc2] using hu_lip k₁ k₂
    have hcube_diff : ∀ t, |extBCF X₀ (uFam k₁) t ^ 3 - extBCF X₀ (uFam k₂) t ^ 3| ≤
        6 * R ^ 2 * |k₁ - k₂| := fun t ↦
      (abs_extBCF_cube_sub_le X₀ (hu_norm k₁) (hu_norm k₂) hR_pos.le t).trans
        (by nlinarith [(by positivity : 0 ≤ 3 * R ^ 2)])
    obtain ⟨hig1, hif1, _, _, _⟩ := tail_weighted_bounds μ hx1 (by positivity : 0 ≤ R ^ 3)
      (fun t ↦ extBCF X₀ (uFam k₁) t ^ 3) ((continuous_extBCF X₀ (uFam k₁)).pow 3) fun t ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_extBCF_le X₀ (uFam k₁) t).trans (hu_norm k₁)) 3
    obtain ⟨hig2, hif2, _, _, _⟩ := tail_weighted_bounds μ hx1 (by positivity : 0 ≤ R ^ 3)
      (fun t ↦ extBCF X₀ (uFam k₂) t ^ 3) ((continuous_extBCF X₀ (uFam k₂)).pow 3) fun t ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_extBCF_le X₀ (uFam k₂) t).trans (hu_norm k₂)) 3
    obtain ⟨_, _, hbg, hbf, _⟩ := tail_weighted_bounds μ hx1
      (by positivity : 0 ≤ 6 * R ^ 2 * |k₁ - k₂|)
      (fun t ↦ extBCF X₀ (uFam k₁) t ^ 3 - extBCF X₀ (uFam k₂) t ^ 3)
      (((continuous_extBCF X₀ (uFam k₁)).pow 3).sub ((continuous_extBCF X₀ (uFam k₂)).pow 3))
      hcube_diff
    rw [Real.dist_eq, Real.dist_eq, ((hp1 k₁ hk1_abs).2.2.2 x hx).2.2,
      ((hp1 k₂ hk2_abs).2.2.2 x hx).2.2]
    have heq_g : (∫ t in Set.Ioi x, genAiryG μ t * yFam k₁ t ^ 3) -
        (∫ t in Set.Ioi x, genAiryG μ t * yFam k₂ t ^ 3) =
        ∫ t in Set.Ioi x, genAiryG μ t * genAiryF μ t ^ 3 *
          (extBCF X₀ (uFam k₁) t ^ 3 - extBCF X₀ (uFam k₂) t ^ 3) := by
      have hg1' : IntegrableOn (fun t ↦ genAiryG μ t * yFam k₁ t ^ 3) (Set.Ioi x) :=
        hig1.congr_fun (fun t _ ↦ by dsimp [yFam]; ring) measurableSet_Ioi
      have hg2' : IntegrableOn (fun t ↦ genAiryG μ t * yFam k₂ t ^ 3) (Set.Ioi x) :=
        hig2.congr_fun (fun t _ ↦ by dsimp [yFam]; ring) measurableSet_Ioi
      rw [← integral_sub hg1' hg2']
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        dsimp only [Pi.sub_apply, yFam]; ring
    have heq_f : (∫ t in Set.Ioi x, genAiryF μ t * yFam k₁ t ^ 3) -
        (∫ t in Set.Ioi x, genAiryF μ t * yFam k₂ t ^ 3) =
        ∫ t in Set.Ioi x, genAiryF μ t ^ 4 *
          (extBCF X₀ (uFam k₁) t ^ 3 - extBCF X₀ (uFam k₂) t ^ 3) := by
      have hf1' : IntegrableOn (fun t ↦ genAiryF μ t * yFam k₁ t ^ 3) (Set.Ioi x) :=
        hif1.congr_fun (fun t _ ↦ by dsimp [yFam]; ring) measurableSet_Ioi
      have hf2' : IntegrableOn (fun t ↦ genAiryF μ t * yFam k₂ t ^ 3) (Set.Ioi x) :=
        hif2.congr_fun (fun t _ ↦ by dsimp [yFam]; ring) measurableSet_Ioi
      rw [← integral_sub hf1' hf2']
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        dsimp only [Pi.sub_apply, yFam]; ring
    rw [show (k₁ * deriv (genAiryF μ) x +
          deriv (genAiryF μ) x * (∫ t in Set.Ioi x, genAiryG μ t * yFam k₁ t ^ 3) -
          deriv (genAiryG μ) x * (∫ t in Set.Ioi x, genAiryF μ t * yFam k₁ t ^ 3)) -
        (k₂ * deriv (genAiryF μ) x +
          deriv (genAiryF μ) x * (∫ t in Set.Ioi x, genAiryG μ t * yFam k₂ t ^ 3) -
          deriv (genAiryG μ) x * (∫ t in Set.Ioi x, genAiryF μ t * yFam k₂ t ^ 3)) =
        deriv (genAiryF μ) x * ((k₁ - k₂) +
          ((∫ t in Set.Ioi x, genAiryG μ t * yFam k₁ t ^ 3) -
            ∫ t in Set.Ioi x, genAiryG μ t * yFam k₂ t ^ 3)) -
        deriv (genAiryG μ) x * ((∫ t in Set.Ioi x, genAiryF μ t * yFam k₁ t ^ 3) -
          ∫ t in Set.Ioi x, genAiryF μ t * yFam k₂ t ^ 3) by ring, heq_g, heq_f]
    have hdg_pos := deriv_genAiryG_pos μ hx0
    calc |deriv (genAiryF μ) x * _ - deriv (genAiryG μ) x * _|
        ≤ |deriv (genAiryF μ) x * _| + |deriv (genAiryG μ) x * _| := abs_sub _ _
      _ = |deriv (genAiryF μ) x| * |(k₁ - k₂) + _| + deriv (genAiryG μ) x * |_| := by
          rw [abs_mul, abs_mul, abs_of_pos hdg_pos]
      _ ≤ |deriv (genAiryF μ) x| * (|k₁ - k₂| + (6 * R ^ 2 * |k₁ - k₂|) * genAiryF μ x ^ 2) +
          deriv (genAiryG μ) x * ((6 * R ^ 2 * |k₁ - k₂|) * (genAiryF μ x ^ 4 / 4)) :=
          add_le_add (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
            (add_le_add_right hbg _)) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hbf hdg_pos.le)
      _ = Real.toNNReal L * |k₁ - k₂| := by
          rw [Real.coe_toNNReal L hL]; dsimp [L]; ring


end Papers.arxiv_2209_01523
