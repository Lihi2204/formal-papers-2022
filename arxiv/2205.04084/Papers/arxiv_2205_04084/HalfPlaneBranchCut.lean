module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debajyoti Choudhuri, "A quick sneak-peek at the $s$-fractional Laplacian operator",
arXiv:2205.04084, https://arxiv.org/abs/2205.04084. Original paper copyright (c) 2022 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2205_04084.Definition

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Half-Plane Branch-Cut Calculus and Principal-Value Integrability Helpers

Shared 1D singular-integral, chord-logarithm antiderivative, and upper-half-plane complex
logarithm boundary-limit lemmas used in the Surprise 4 (`HarnackFailure`) and Surprise 5
(`BoundaryBehavior`) formalizations of Debajyoti Choudhuri, *A quick sneak-peek at the
$s$-fractional Laplacian operator* (`arXiv:2205.04084`, lines 200–232).

## Main declarations

* `Papers.arxiv_2205_04084.second_diff_le_of_bdd_deriv`: quantitative `C^2` second-difference
  bound.
* `Papers.arxiv_2205_04084.integrableOn_Ioi_inv_sq_local`,
  `Papers.arxiv_2205_04084.integrable_inv_sq_outside`,
  `Papers.arxiv_2205_04084.integrable_secondDiffKernel1D_of_integrable_of_bound`,
  `Papers.arxiv_2205_04084.integrableOn_shift_div_sq`,
  `Papers.arxiv_2205_04084.integral_Ioi_secondDiffKernel1D_eq`,
  `Papers.arxiv_2205_04084.tendsto_integral_Ioi_halfLaplacian1D`,
  `Papers.arxiv_2205_04084.fracLaplacianPV_eq_fracLaplacian1D_of_integrable`: tail splitting and
  principal-value to second-difference equivalence for globally `L^1` functions.
* `Papers.arxiv_2205_04084.tendsto_one_sub_nhds_im_neg`,
  `Papers.arxiv_2205_04084.tendsto_one_add_nhds_im_nonneg`,
  `Papers.arxiv_2205_04084.log_one_sub_add_one_add_tendsto_of_abs_lt`,
  `Papers.arxiv_2205_04084.log_one_sub_add_one_add_tendsto_of_one_lt`,
  `Papers.arxiv_2205_04084.log_one_sub_add_one_add_tendsto_of_lt_neg_one`,
  `Papers.arxiv_2205_04084.tendsto_complex_div_one_sub_sq`: upper half-plane boundary limits for
  `Complex.log (1 - z) + Complex.log (1 + z)` across the branch cuts `(-∞, -1]` and `[1, +∞)`.
* `Papers.arxiv_2205_04084.hasDerivAt_log_chord`,
  `Papers.arxiv_2205_04084.hasDerivAt_quot_sqrt`,
  `Papers.arxiv_2205_04084.continuousOn_log_chord`,
  `Papers.arxiv_2205_04084.tendsto_secondDiff_sqrt_div_zero`,
  `Papers.arxiv_2205_04084.tendsto_log_chord_ratio_zero`,
  `Papers.arxiv_2205_04084.log_chord_sub_eq_ratio`: elementary antiderivatives and cancellation
  limits
  for the singular integrals on `(1 - x ^ 2) ^ (±1 / 2)`.

## Source correspondence

* `notes_on_fractional_Laplacian.tex`:
  - Supporting real singular-integral and complex branch-cut calculus for Section 3, Surprises 4
    and 5 (`\eqref{dirchlet_prob2}`–`\eqref{soln_2_proof}`, lines 200–232).
-/

@[expose] public section

noncomputable section


namespace Papers.arxiv_2205_04084

open Filter MeasureTheory Metric Set FractionalEvolution
open scoped Real Topology

/-- Quantitative second-difference bound `|f (x + h) + f (x - h) - 2 * f x| ≤ 2 * M₂ * h ^ 2`
from a uniform bound `|f''| ≤ M₂` on `[a, b]`. -/
theorem second_diff_le_of_bdd_deriv {f f' f'' : ℝ → ℝ} {a b M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hf : ∀ z ∈ Icc a b, HasDerivAt f (f' z) z)
    (hf' : ∀ z ∈ Icc a b, HasDerivAt f' (f'' z) z)
    (hbdd : ∀ z ∈ Icc a b, |f'' z| ≤ M₂)
    {x h : ℝ} (hpos : x + |h| ∈ Icc a b) (hneg : x - |h| ∈ Icc a b) :
    |f (x + h) + f (x - h) - 2 * f x| ≤ 2 * M₂ * h ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ f (x + t * h) + f (x - t * h) - 2 * f x
  let g' : ℝ → ℝ := fun t ↦ (f' (x + t * h) - f' (x - t * h)) * h
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x + t * h ∈ Icc a b ∧ x - t * h ∈ Icc a b := fun t ht ↦ by
    have hth : |t * h| ≤ |h| := by
      rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_of_le_one_left (abs_nonneg h) ht.2
    exact ⟨⟨hneg.1.trans (by linarith [(abs_le.mp hth).1]),
        (by linarith [(abs_le.mp hth).2] : x + t * h ≤ x + |h|).trans hpos.2⟩,
      ⟨hneg.1.trans (by linarith [(abs_le.mp hth).2]),
        (by linarith [(abs_le.mp hth).1] : x - t * h ≤ x + |h|).trans hpos.2⟩⟩
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hm := hmem t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s * h) h t := by
      simpa using ((hasDerivAt_id t).mul_const h).const_add x
    have h2 : HasDerivAt (fun s : ℝ ↦ x - s * h) (-h) t := by
      simpa using ((hasDerivAt_id t).mul_const h).const_sub x
    exact (((hf _ hm.1).comp t h1).add ((hf _ hm.2).comp t h2)).sub_const (2 * f x)
      |>.congr_deriv (by dsimp only [g']; ring)
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t‖ ≤ 2 * M₂ * h ^ 2 := fun t ht ↦ by
    have hm := hmem t ht
    have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz ↦ (hf' z hz).hasDerivWithinAt)
      (fun z hz ↦ by simpa [Real.norm_eq_abs] using hbdd z hz) hm.2 hm.1
    have hdist : ‖(x + t * h) - (x - t * h)‖ ≤ 2 * |h| := by
      rw [Real.norm_eq_abs, show (x + t * h) - (x - t * h) = 2 * t * h by ring, abs_mul, abs_mul,
        abs_of_nonneg zero_le_two, abs_of_nonneg ht.1]
      nlinarith [ht.2, abs_nonneg h]
    rw [Real.norm_eq_abs] at hmv ⊢
    rw [show g' t = (f' (x + t * h) - f' (x - t * h)) * h by rfl, abs_mul]
    calc |f' (x + t * h) - f' (x - t * h)| * |h|
        ≤ (M₂ * ‖(x + t * h) - (x - t * h)‖) * |h| := mul_le_mul_of_nonneg_right hmv (abs_nonneg h)
      _ ≤ (M₂ * (2 * |h|)) * |h| := by gcongr
      _ = 2 * M₂ * h ^ 2 := by rw [mul_assoc, mul_assoc, ← sq, sq_abs]; ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hdiff t ht).hasDerivWithinAt) hbd
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by simp [g]; ring
  have hg1 : g 1 = f (x + h) + f (x - h) - 2 * f x := by simp [g]
  rw [hg1, hg0, sub_zero, Real.norm_eq_abs] at hmvt; simpa using hmvt

/-- Integrability of `t ↦ (t ^ 2)⁻¹` on `Ioi L` for `0 < L`. -/
theorem integrableOn_Ioi_inv_sq_local {L : ℝ} (hL : 0 < L) :
    IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Ioi L) :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hL).congr_fun
    (fun t ht ↦ by
      dsimp only
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hL.trans ht).le,
        Real.rpow_natCast])
    measurableSet_Ioi

/-- Global integrability of `h ↦ if δ < |h| then (h ^ 2)⁻¹ else 0` for `0 < δ`. -/
theorem integrable_inv_sq_outside {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun h : ℝ ↦ if δ < |h| then (h ^ 2)⁻¹ else 0) := by
  let f : ℝ → ℝ := fun h ↦ if δ < |h| then (h ^ 2)⁻¹ else 0
  have hA : IntegrableOn f (Ioi δ) :=
    (integrableOn_Ioi_inv_sq_local hδ).congr_fun
      (fun h hh ↦ by simp [f, lt_of_lt_of_le (mem_Ioi.mp hh) (le_abs_self h)]) measurableSet_Ioi
  have hB : IntegrableOn f (Iio (-δ)) := by
    have hpre : Neg.neg ⁻¹' Ioi δ = Iio (-δ) := by
      ext h; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi δ) (f := f)
    rw [hpre] at hmp
    exact (hmp.mpr hA).congr_fun (fun h _ ↦ by simp [f, abs_neg]) measurableSet_Iio
  have hC : IntegrableOn f (Icc (-δ) δ) :=
    integrableOn_zero.congr_fun
      (fun h hh ↦ by simp [f, not_lt.mpr (abs_le.mpr hh)]) measurableSet_Icc
  have huniv : (Iio (-δ) ∪ Icc (-δ) δ ∪ Ioi δ) = univ := by
    ext h; simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    exact (lt_or_ge h (-δ)).elim (fun h1 ↦ Or.inl (Or.inl h1))
      fun h1 ↦ (le_or_gt h δ).elim (fun h2 ↦ Or.inl (Or.inr ⟨h1, h2⟩)) Or.inr
  rw [← integrableOn_univ, ← huniv]; exact (hB.union hC).union hA

/-- Integrability of `secondDiffKernel1D u x` for `u ∈ L^1(ℝ)` with a quadratic second-difference
bound on `(0, δ]`. -/
theorem integrable_secondDiffKernel1D_of_integrable_of_bound {u : ℝ → ℝ}
    (hu_int : Integrable u) {x δ C : ℝ} (hδ : 0 < δ)
    (hquad : ∀ t ∈ Ioc 0 δ, |u (x + t) + u (x - t) - 2 * u x| ≤ C * t ^ 2) :
    Integrable (secondDiffKernel1D u x) := by
  refine (integrable_secondDiffKernel1D_iff_integrableOn_Ioi u x).mpr ?_
  rw [← Ioc_union_Ioi_eq_Ioi hδ.le]
  have hm : AEStronglyMeasurable (secondDiffKernel1D u x) volume := by
    have hm1 : AEStronglyMeasurable (fun t : ℝ ↦ u (x + t) + u (x - t) - 2 * u x) volume :=
      ((hu_int.aestronglyMeasurable.comp_measurePreserving
        (measurePreserving_add_left volume x)).add
        (hu_int.aestronglyMeasurable.comp_measurePreserving
          (volume.measurePreserving_sub_left x))).sub aestronglyMeasurable_const
    have hmul : AEStronglyMeasurable (fun t : ℝ ↦
        (u (x + t) + u (x - t) - 2 * u x) * (t ^ 2)⁻¹) volume :=
      hm1.mul (measurable_id.pow_const 2).inv.aestronglyMeasurable
    exact hmul.congr (.of_forall fun t ↦ by rw [secondDiffKernel1D_def, div_eq_mul_inv])
  refine IntegrableOn.union ?_ ?_
  · refine ((integrableOn_const (C := |C|) (hs := measure_Ioc_lt_top.ne))).mono' hm.restrict
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht ↦ ?_))
    rw [secondDiffKernel1D_def, Real.norm_eq_abs, abs_div, abs_sq, div_le_iff₀ (sq_pos_of_pos ht.1)]
    exact (hquad t ht).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg t))
  · have hu_pos : IntegrableOn (fun t : ℝ ↦ |u (x + t)| * δ⁻¹ ^ 2) (Ioi δ) :=
      ((hu_int.norm.comp_add_left x).mul_const (δ⁻¹ ^ 2)).integrableOn
    have hu_neg : IntegrableOn (fun t : ℝ ↦ |u (x - t)| * δ⁻¹ ^ 2) (Ioi δ) :=
      ((hu_int.norm.comp_sub_left x).mul_const (δ⁻¹ ^ 2)).integrableOn
    have hu_cst : IntegrableOn (fun t : ℝ ↦ (2 * |u x|) * (t ^ 2)⁻¹) (Ioi δ) :=
      (integrableOn_Ioi_inv_sq_local hδ).const_mul (2 * |u x|)
    refine ((hu_pos.add hu_neg).add hu_cst).mono' hm.restrict
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht ↦ ?_))
    have hinv_le : (t ^ 2)⁻¹ ≤ δ⁻¹ ^ 2 := by
      rw [inv_pow]; exact inv_anti₀ (sq_pos_of_pos hδ) (sq_le_sq' (by linarith [hδ.trans ht]) ht.le)
    rw [secondDiffKernel1D_def, Real.norm_eq_abs, abs_div, abs_sq, div_eq_mul_inv]
    have hnum : |u (x + t) + u (x - t) - 2 * u x| ≤ |u (x + t)| + |u (x - t)| + 2 * |u x| := by
      have h1 := abs_sub (u (x + t) + u (x - t)) (2 * u x)
      have h2 := abs_add_le (u (x + t)) (u (x - t))
      rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at h1; linarith
    calc |u (x + t) + u (x - t) - 2 * u x| * (t ^ 2)⁻¹
        ≤ (|u (x + t)| + |u (x - t)| + 2 * |u x|) * (t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = |u (x + t)| * (t ^ 2)⁻¹ + |u (x - t)| * (t ^ 2)⁻¹ + (2 * |u x|) * (t ^ 2)⁻¹ := by ring
      _ ≤ |u (x + t)| * δ⁻¹ ^ 2 + |u (x - t)| * δ⁻¹ ^ 2 + (2 * |u x|) * (t ^ 2)⁻¹ := by gcongr

/-- Tail integrability on `Ioi t` (`t > 0`) for shifted `L^1` functions divided by `s ^ 2`. -/
theorem integrableOn_shift_div_sq {u : ℝ → ℝ} (hu_int : Integrable u) (x : ℝ)
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ u (x + s) / s ^ 2) (Ioi t) ∧
      IntegrableOn (fun s : ℝ ↦ u (x - s) / s ^ 2) (Ioi t) := by
  have hm_inv : Measurable (fun s : ℝ ↦ (s ^ 2)⁻¹) := (measurable_id.pow_const 2).inv
  refine ⟨?_, ?_⟩
  · have hm_pos : AEStronglyMeasurable (fun s : ℝ ↦ u (x + s) * (s ^ 2)⁻¹) volume :=
      (hu_int.aestronglyMeasurable.comp_measurePreserving
        (measurePreserving_add_left volume x)).mul hm_inv.aestronglyMeasurable
    refine ((hu_int.norm.comp_add_left x).integrableOn.const_mul (t⁻¹ ^ 2)).mono'
      (hm_pos.congr (.of_forall fun s ↦ (div_eq_mul_inv _ _).symm)).restrict
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun s hs ↦ ?_))
    have hinv : (s ^ 2)⁻¹ ≤ t⁻¹ ^ 2 := by
      rw [inv_pow]; exact inv_anti₀ (sq_pos_of_pos ht) (sq_le_sq' (by linarith [hs.out]) hs.out.le)
    rw [Real.norm_eq_abs, abs_div, abs_sq, div_eq_mul_inv, mul_comm (t⁻¹ ^ 2)]
    exact mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
  · have hm_neg : AEStronglyMeasurable (fun s : ℝ ↦ u (x - s) * (s ^ 2)⁻¹) volume :=
      (hu_int.aestronglyMeasurable.comp_measurePreserving
        (volume.measurePreserving_sub_left x)).mul hm_inv.aestronglyMeasurable
    refine ((hu_int.norm.comp_sub_left x).integrableOn.const_mul (t⁻¹ ^ 2)).mono'
      (hm_neg.congr (.of_forall fun s ↦ (div_eq_mul_inv _ _).symm)).restrict
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun s hs ↦ ?_))
    have hinv : (s ^ 2)⁻¹ ≤ t⁻¹ ^ 2 := by
      rw [inv_pow]; exact inv_anti₀ (sq_pos_of_pos ht) (sq_le_sq' (by linarith [hs.out]) hs.out.le)
    rw [Real.norm_eq_abs, abs_div, abs_sq, div_eq_mul_inv, mul_comm (t⁻¹ ^ 2)]
    exact mul_le_mul_of_nonneg_left hinv (abs_nonneg _)

/-- Splitting the truncated second-difference integral over `Ioi t` (`t > 0`) for `u ∈ L^1(ℝ)`. -/
theorem integral_Ioi_secondDiffKernel1D_eq {u : ℝ → ℝ} (hu_int : Integrable u)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ s in Ioi t, secondDiffKernel1D u x s =
      (∫ s in Ioi t, u (x + s) / s ^ 2) + (∫ s in Ioi t, u (x - s) / s ^ 2) - 2 * u x / t := by
  obtain ⟨hint1, hint2⟩ := integrableOn_shift_div_sq hu_int x ht
  have hint3 : IntegrableOn (fun s : ℝ ↦ (2 * u x) / s ^ 2) (Ioi t) :=
    ((integrableOn_Ioi_inv_sq_local ht).const_mul (2 * u x)).congr
      (.of_forall fun s ↦ by dsimp only; ring)
  have hconst_int : ∫ s in Ioi t, (2 * u x) / s ^ 2 = 2 * u x / t := by
    have hcongr : ∫ s in Ioi t, (2 * u x) / s ^ 2 = (2 * u x) * ∫ s in Ioi t, s ^ (-2 : ℝ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (ht.trans hs).le,
        Real.rpow_natCast, div_eq_mul_inv]
    rw [hcongr, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ht,
      show (-2 : ℝ) + 1 = -1 by ring, Real.rpow_neg_one]; ring
  have hint12 : IntegrableOn (fun s : ℝ ↦ u (x + s) / s ^ 2 + u (x - s) / s ^ 2) (Ioi t) :=
    hint1.add hint2
  rw [← hconst_int, ← integral_add hint1 hint2, ← integral_sub hint12 hint3]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [secondDiffKernel1D_def]; ring

/-- Dominated-convergence passage from truncated tail integrals `Ioi t` to `halfLaplacian1D u x`. -/
theorem tendsto_integral_Ioi_halfLaplacian1D {u : ℝ → ℝ} {x : ℝ}
    (hk_int : Integrable (secondDiffKernel1D u x)) :
    Tendsto (fun t : ℝ ↦ ∫ s in Ioi t, secondDiffKernel1D u x s) (𝓝[>] 0)
      (𝓝 (halfLaplacian1D u x)) := by
  have hk_Ioi := (integrable_secondDiffKernel1D_iff_integrableOn_Ioi u x).mp hk_int
  rw [halfLaplacian1D_def]
  have hlim : Tendsto (fun t : ℝ ↦ ∫ s in Ioi (0 : ℝ),
      (Ioi t).indicator (secondDiffKernel1D u x) s) (𝓝[>] 0)
      (𝓝 (∫ s in Ioi (0 : ℝ), secondDiffKernel1D u x s)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖secondDiffKernel1D u x s‖)
      (Eventually.of_forall fun t ↦ hk_Ioi.aestronglyMeasurable.indicator measurableSet_Ioi)
      (Eventually.of_forall fun t ↦ .of_forall fun s ↦ norm_indicator_le_norm_self _ s)
      hk_Ioi.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : (0 : ℝ) < s)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hs)]
      with t (_ : (0 : ℝ) < t) (hts : t < s)
    exact (Set.indicator_of_mem (mem_Ioi.mpr hts) _).symm
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : (0 : ℝ) < t)
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right ht.le]

/-- Equivalence between `fracLaplacianPV (1 / 2)` and `fracLaplacian1D (1 / 2)` for
any `u ∈ L^1(ℝ)` whose second-difference kernel is integrable at `x`. -/
theorem fracLaplacianPV_eq_fracLaplacian1D_of_integrable {u : ℝ → ℝ} (hu_int : Integrable u)
    {x : ℝ} (hk_int : Integrable (secondDiffKernel1D u x)) :
    fracLaplacianPV (1 / 2) u x = fracLaplacian1D (1 / 2) u x := by
  have h12 : (Module.finrank ℝ ℝ : ℝ) + 2 * (1 / 2 : ℝ) = 2 := by
    rw [Module.finrank_self ℝ]; norm_num
  have hsymm : ∀ ε : ℝ, 0 < ε →
      (∫ y in (Metric.ball x ε)ᶜ,
        (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * (1 / 2))) =
        -(∫ t in Ioi ε, secondDiffKernel1D u x t) := by
    intro ε hε; rw [h12]
    have hpre_add : (fun h : ℝ ↦ x + h) ⁻¹' (Metric.ball x ε)ᶜ = (Metric.ball (0 : ℝ) ε)ᶜ := by
      ext h; simp [Metric.mem_ball, dist_eq_norm]
    have heq_shift : (∫ y in (Metric.ball x ε)ᶜ, (u x - u y) / ‖x - y‖ ^ (2 : ℝ)) =
        ∫ h in (Metric.ball (0 : ℝ) ε)ᶜ, (u x - u (x + h)) / h ^ 2 := by
      have hmp := (measurePreserving_add_left (volume : Measure ℝ) x).setIntegral_preimage_emb
        (MeasurableEquiv.addLeft x : ℝ ≃ᵐ ℝ).measurableEmbedding
        (fun y : ℝ ↦ (u x - u y) / ‖x - y‖ ^ (2 : ℝ)) (Metric.ball x ε)ᶜ
      rw [hpre_add] at hmp; rw [← hmp]
      refine setIntegral_congr_fun isOpen_ball.isClosed_compl.measurableSet fun h _ ↦ ?_
      rw [show x - (x + h) = -h by ring, norm_neg, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    have hsplit : (Metric.ball (0 : ℝ) ε)ᶜ =ᵐ[volume] (Iio (-ε) ∪ Ioi ε : Set ℝ) := by
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · refine measure_mono_null (t := ({-ε, ε} : Set ℝ)) (fun t ht ↦ ?_)
          (Set.Finite.measure_zero (by simp) volume)
        have h1 : ε ≤ |t| := by simpa [Metric.mem_ball, dist_zero_right] using ht.1
        have h2 : ¬ t < -ε := fun h ↦ ht.2 (Or.inl h)
        have h3 : ¬ ε < t := fun h ↦ ht.2 (Or.inr h)
        simp only [mem_insert_iff, mem_singleton_iff]
        rcases le_abs.mp h1 with h | h <;> [right; left] <;> linarith
      · rw [sdiff_eq_empty.mpr (fun t ht ↦ ?_), measure_empty]
        simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, Metric.mem_ball, dist_zero_right,
          Real.norm_eq_abs, not_lt] at ht ⊢
        rcases ht with ht | ht <;> linarith [neg_le_abs t, le_abs_self t]
    obtain ⟨h1, h2⟩ := integrableOn_shift_div_sq hu_int x hε
    have hc : IntegrableOn (fun s : ℝ ↦ u x / s ^ 2) (Ioi ε) :=
      ((integrableOn_Ioi_inv_sq_local hε).const_mul (u x)).congr
        (.of_forall fun s ↦ by dsimp only; ring)
    have hpos_int : IntegrableOn (fun s : ℝ ↦ (u x - u (x + s)) / s ^ 2) (Ioi ε) :=
      (hc.sub h1).congr (.of_forall fun s ↦ by dsimp only [Pi.sub_apply]; ring)
    have hneg_int_Ioi : IntegrableOn (fun s : ℝ ↦ (u x - u (x - s)) / s ^ 2) (Ioi ε) :=
      (hc.sub h2).congr (.of_forall fun s ↦ by dsimp only [Pi.sub_apply]; ring)
    have hpre_i : Neg.neg ⁻¹' Iio (-ε) = Ioi ε := by
      ext t; simp only [mem_preimage, mem_Iio, mem_Ioi]; constructor <;> intro h <;> linarith
    have hneg_int : IntegrableOn (fun s : ℝ ↦ (u x - u (x + s)) / s ^ 2) (Iio (-ε)) := by
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (s := Iio (-ε))
        (f := fun s : ℝ ↦ (u x - u (x + s)) / s ^ 2)
      rw [hpre_i] at hmp
      exact hmp.mp (hneg_int_Ioi.congr_fun (fun s _ ↦ by
        simp only [Function.comp_apply, neg_sq, sub_eq_add_neg]) measurableSet_Ioi)
    have hneg_eq : ∫ s in Iio (-ε), (u x - u (x + s)) / s ^ 2 =
        ∫ s in Ioi ε, (u x - u (x - s)) / s ^ 2 := by
      have hpre_r : Neg.neg ⁻¹' Ioi ε = Iio (-ε) := by
        ext t; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding (fun s : ℝ ↦ (u x - u (x - s)) / s ^ 2) (Ioi ε)
      rw [hpre_r] at hmp
      simpa [sub_neg_eq_add, neg_sq] using hmp
    have hdisj : Disjoint (Iio (-ε)) (Ioi ε) :=
      Set.disjoint_left.mpr fun t h1 h2 ↦ by linarith [mem_Iio.mp h1, mem_Ioi.mp h2]
    have hadd_pos : (∫ s in Ioi ε, (u x - u (x - s)) / s ^ 2) +
        (∫ s in Ioi ε, (u x - u (x + s)) / s ^ 2) =
        ∫ s in Ioi ε, ((u x - u (x - s)) / s ^ 2 + (u x - u (x + s)) / s ^ 2) :=
      (integral_add hneg_int_Ioi hpos_int).symm
    rw [heq_shift, setIntegral_congr_set hsplit,
      setIntegral_union hdisj measurableSet_Ioi hneg_int hpos_int, hneg_eq, hadd_pos,
      ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [secondDiffKernel1D_def]; ring
  have hraw : Tendsto (fun ε : ℝ ↦ ∫ y in (Metric.ball x ε)ᶜ,
      (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * (1 / 2)))
      (𝓝[>] 0) (𝓝 (-halfLaplacian1D u x)) := by
    refine (tendsto_integral_Ioi_halfLaplacian1D hk_int).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hsymm ε hε).symm
  rw [fracLaplacianPV_def, fracLaplacianRawPV_def, hraw.limUnder_eq,
    Module.finrank_self ℝ, fractionalKernelConst_one_one,
    halfLaplacian1D_eq_neg_pi_mul_fracLaplacian1D hk_int]
  field_simp [Real.pi_ne_zero]

/-- Upper half-plane approach of `1 - (x + y * I)` into `{w : ℂ | w.im < 0}` as `y → 0⁺`. -/
theorem tendsto_one_sub_nhds_im_neg (x : ℝ) :
    Tendsto (fun y : ℝ ↦ 1 - ((x : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝[{w : ℂ | w.im < 0}] (1 - (x : ℂ))) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun y : ℝ ↦ 1 - ((x : ℂ) + (y : ℂ) * Complex.I)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with y hy; simp [mem_Ioi.mp hy]

/-- Upper half-plane approach of `1 + (x + y * I)` into `{w : ℂ | 0 ≤ w.im}` as `y → 0⁺`. -/
theorem tendsto_one_add_nhds_im_nonneg (x : ℝ) :
    Tendsto (fun y : ℝ ↦ 1 + ((x : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝[{w : ℂ | 0 ≤ w.im}] (1 + (x : ℂ))) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun y : ℝ ↦ 1 + ((x : ℂ) + (y : ℂ) * Complex.I)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with y hy; simp [(mem_Ioi.mp hy).le]

/-- Interior boundary limit of `log (1 - z) + log (1 + z)` along `z = x + y * I` for `|x| < 1`. -/
theorem log_one_sub_add_one_add_tendsto_of_abs_lt {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun y : ℝ ↦
        Complex.log (1 - ((x : ℂ) + y * Complex.I)) +
          Complex.log (1 + ((x : ℂ) + y * Complex.I)))
      (𝓝[>] 0) (𝓝 ((Real.log (1 - x ^ 2) : ℝ) : ℂ)) := by
  have h1 := (continuousAt_clog (Or.inl (by simp [(abs_lt.mp hx).2]) :
    1 - (x : ℂ) ∈ Complex.slitPlane)).tendsto.comp
    ((tendsto_one_sub_nhds_im_neg x).mono_right nhdsWithin_le_nhds)
  have h2 := (continuousAt_clog (Or.inl (by simp; linarith [(abs_lt.mp hx).1]) :
    1 + (x : ℂ) ∈ Complex.slitPlane)).tendsto.comp
    ((tendsto_one_add_nhds_im_nonneg x).mono_right nhdsWithin_le_nhds)
  have h1' : Complex.log (1 - (x : ℂ)) = ((Real.log (1 - x) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_log (by linarith [(abs_lt.mp hx).2])]
  have h2' : Complex.log (1 + (x : ℂ)) = ((Real.log (1 + x) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_log (by linarith [(abs_lt.mp hx).1])]
  have hsum : Complex.log (1 - (x : ℂ)) + Complex.log (1 + (x : ℂ)) =
      ((Real.log (1 - x ^ 2) : ℝ) : ℂ) := by
    rw [h1', h2', ← Complex.ofReal_add,
      ← Real.log_mul (by linarith [(abs_lt.mp hx).2]) (by linarith [(abs_lt.mp hx).1])]
    congr 2; ring
  simpa [hsum] using h1.add h2

/-- Right-exterior boundary limit of `log (1 - z) + log (1 + z)` along `z = x + y * I` for
`1 < x`. -/
theorem log_one_sub_add_one_add_tendsto_of_one_lt {x : ℝ} (hx : 1 < x) :
    Tendsto (fun y : ℝ ↦
        Complex.log (1 - ((x : ℂ) + y * Complex.I)) +
          Complex.log (1 + ((x : ℂ) + y * Complex.I)))
      (𝓝[>] 0) (𝓝 ((Real.log (x ^ 2 - 1) : ℂ) - Real.pi * Complex.I)) := by
  have h1 := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
    (by simp [hx]) (by simp)).comp (tendsto_one_sub_nhds_im_neg x)
  have h2 := (continuousAt_clog (Or.inl (by simp; linarith))).tendsto.comp
    ((tendsto_one_add_nhds_im_nonneg x).mono_right nhdsWithin_le_nhds)
  have hnorm : ‖(1 : ℂ) - x‖ = x - 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]; ring
  have h2' : Complex.log (1 + (x : ℂ)) = ((Real.log (1 + x) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_log (by linarith)]
  have hsum : (Real.log ‖(1 : ℂ) - x‖ - Real.pi * Complex.I) + Complex.log (1 + (x : ℂ)) =
      (Real.log (x ^ 2 - 1) : ℂ) - Real.pi * Complex.I := by
    rw [hnorm, h2', sub_add_eq_add_sub, ← Complex.ofReal_add,
      (by rw [← Real.log_mul (by linarith) (by linarith)]; congr 1; ring :
        Real.log (x - 1) + Real.log (1 + x) = Real.log (x ^ 2 - 1))]
  simpa [hsum] using h1.add h2

/-- Left-exterior boundary limit of `log (1 - z) + log (1 + z)` along `z = x + y * I` for
`x < -1`. -/
theorem log_one_sub_add_one_add_tendsto_of_lt_neg_one {x : ℝ} (hx : x < -1) :
    Tendsto (fun y : ℝ ↦
        Complex.log (1 - ((x : ℂ) + y * Complex.I)) +
          Complex.log (1 + ((x : ℂ) + y * Complex.I)))
      (𝓝[>] 0) (𝓝 ((Real.log (x ^ 2 - 1) : ℂ) + Real.pi * Complex.I)) := by
  have h1 := (continuousAt_clog (Or.inl (by simp; linarith))).tendsto.comp
    ((tendsto_one_sub_nhds_im_neg x).mono_right nhdsWithin_le_nhds)
  have h2 := (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
    (by simp; linarith) (by simp)).comp (tendsto_one_add_nhds_im_nonneg x)
  have hnorm : ‖(1 : ℂ) + x‖ = -1 - x := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]; ring
  have h1' : Complex.log (1 - (x : ℂ)) = ((Real.log (1 - x) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_log (by linarith)]
  have hsum : Complex.log (1 - (x : ℂ)) + (Real.log ‖(1 : ℂ) + x‖ + Real.pi * Complex.I) =
      (Real.log (x ^ 2 - 1) : ℂ) + Real.pi * Complex.I := by
    rw [hnorm, h1', ← add_assoc, ← Complex.ofReal_add,
      (by rw [← Real.log_mul (by linarith) (by linarith)]; congr 1; ring :
        Real.log (1 - x) + Real.log (-1 - x) = Real.log (x ^ 2 - 1))]
  simpa [hsum] using h1.add h2

/-- Boundary limit of `(x + y * I) / (1 - (x + y * I) ^ 2)` as `y → 0⁺` for `1 - x ^ 2 ≠ 0`. -/
theorem tendsto_complex_div_one_sub_sq {x : ℝ} (hx : 1 - x ^ 2 ≠ 0) :
    Tendsto (fun y : ℝ ↦ ((x : ℂ) + y * Complex.I) / (1 - ((x : ℂ) + y * Complex.I) ^ 2))
      (𝓝[>] 0) (𝓝 ((x : ℂ) / (1 - (x : ℂ) ^ 2))) := by
  have hx_ne : 1 - (x : ℂ) ^ 2 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr hx
  have hc : ContinuousAt (fun y : ℝ ↦ ((x : ℂ) + y * Complex.I) /
      (1 - ((x : ℂ) + y * Complex.I) ^ 2)) 0 :=
    (by fun_prop : ContinuousAt (fun y : ℝ ↦ (x : ℂ) + y * Complex.I) 0).div
      (by fun_prop) (by simpa using hx_ne)
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- Derivative of the chord logarithm
`u ↦ log ((1 - x * u + √(1 - x ^ 2) * √(1 - u ^ 2)) / |x - u|)` on `(-1, 1) \ {x}`. -/
theorem hasDerivAt_log_chord {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) (hxy : y ≠ x) :
    HasDerivAt
      (fun u : ℝ ↦
        Real.log ((1 - x * u + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - u ^ 2)) / |x - u|))
      (Real.sqrt (1 - x ^ 2) / ((x - y) * Real.sqrt (1 - y ^ 2))) y := by
  have hxpos : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp hx]
  have hypos : 0 < 1 - y ^ 2 := by nlinarith [abs_lt.mp hy]
  have hsy : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr hypos
  have h1xy : 0 < 1 - x * y := by
    have hmul : |x * y| < 1 := by
      rw [abs_mul]; calc |x| * |y| ≤ 1 * |y| := mul_le_mul_of_nonneg_right hx.le (abs_nonneg y)
        _ < 1 := by simpa using hy
    linarith [(abs_lt.mp hmul).2]
  have hnum_pos : 0 < 1 - x * y + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) := by positivity
  have hlog_eq :
      (fun u : ℝ ↦
        Real.log ((1 - x * u + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - u ^ 2)) / |x - u|)) =ᶠ[𝓝 y]
      fun u : ℝ ↦
        Real.log (1 - x * u + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - u ^ 2)) -
          Real.log |x - u| := by
    filter_upwards [(isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).mem_nhds (abs_lt.mp hy),
      eventually_ne_nhds hxy] with u hu hux
    have hmul : |x * u| < 1 := by
      rw [abs_mul]; calc |x| * |u| ≤ 1 * |u| := mul_le_mul_of_nonneg_right hx.le (abs_nonneg u)
        _ < 1 := by simpa using abs_lt.mpr hu
    have h1xu : 0 < 1 - x * u := by linarith [(abs_lt.mp hmul).2]
    exact Real.log_div (by positivity) (abs_ne_zero.mpr (sub_ne_zero.mpr hux.symm))
  refine HasDerivAt.congr_of_eventuallyEq ?_ hlog_eq
  have hd_num : HasDerivAt
      (fun u : ℝ ↦ 1 - x * u + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - u ^ 2))
      (-x + Real.sqrt (1 - x ^ 2) * ((-2 * y) / (2 * Real.sqrt (1 - y ^ 2)))) y := by
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 - x * u) (-x) y := by
      simpa using ((hasDerivAt_id y).const_mul x).const_sub (1 : ℝ)
    have hpoly : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * y) y := by
      convert (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow 2 y) using 1; ring
    exact hlin.add ((hpoly.sqrt hypos.ne').const_mul _)
  have hd_den : HasDerivAt (fun u : ℝ ↦ Real.log |x - u|) (-1 / (x - y)) y := by
    have hlin : HasDerivAt (fun u : ℝ ↦ x - u) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub x
    simpa [Real.log_abs] using hlin.log (sub_ne_zero.mpr hxy.symm)
  convert (hd_num.log hnum_pos.ne').sub hd_den using 1
  field_simp [hnum_pos.ne', hsy.ne', sub_ne_zero.mpr hxy.symm]
  nlinarith [Real.sq_sqrt hxpos.le, Real.sq_sqrt hypos.le]

/-- Derivative of `u ↦ √(1 - u ^ 2) / (x - u)` for `|y| < 1` and `y ≠ x`. -/
theorem hasDerivAt_quot_sqrt {x y : ℝ} (hy : |y| < 1) (hxy : y ≠ x) :
    HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2) / (x - u))
      ((1 - x * y) / ((x - y) ^ 2 * Real.sqrt (1 - y ^ 2))) y := by
  have hypos : 0 < 1 - y ^ 2 := by nlinarith [abs_lt.mp hy]
  have hsy : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr hypos
  have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hpoly : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * y) y := by
    convert (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow 2 y) using 1; ring
  have hlin : HasDerivAt (fun u : ℝ ↦ x - u) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub x
  convert (hpoly.sqrt hypos.ne').div hlin hxy_ne using 1
  field_simp [hsy.ne', hxy_ne]; nlinarith [Real.sq_sqrt hypos.le]

/-- Continuity of the chord logarithm on `[a, b] ⊆ [-1, 1]` avoiding `x ∈ (-1, 1)`. -/
theorem continuousOn_log_chord {x a b : ℝ} (hx : |x| < 1)
    (hab_sub : Icc a b ⊆ Icc (-1) 1) (havoid : x ∉ Icc a b) :
    ContinuousOn (fun u : ℝ ↦
      Real.log ((1 - x * u + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - u ^ 2)) / |x - u|))
      (Icc a b) := by
  refine ContinuousOn.log ?_ ?_
  · refine ContinuousOn.div (by fun_prop) (continuous_const.sub continuous_id).abs.continuousOn
      fun u hu ↦ abs_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ havoid (h ▸ hu))
  · intro u hu
    have hmul : |x * u| < 1 := by
      rw [abs_mul]
      calc |x| * |u| ≤ |x| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr (hab_sub hu)) (abs_nonneg x)
        _ < 1 := by simpa using hx
    have h1xu : 0 < 1 - x * u := by linarith [(abs_lt.mp hmul).2]
    have hnum_pos : 0 < 1 - x * u + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - u ^ 2) := by positivity
    have hden_pos : 0 < |x - u| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ havoid (h ▸ hu))
    exact (div_pos hnum_pos hden_pos).ne'

/-- Vanishing of the symmetric difference quotient
`(√(1 - (x + t)^2) + √(1 - (x - t)^2) - 2 √(1 - x^2)) / t` as `t → 0⁺` for `|x| < 1`. -/
theorem tendsto_secondDiff_sqrt_div_zero {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun t : ℝ ↦ (Real.sqrt (1 - (x + t) ^ 2) + Real.sqrt (1 - (x - t) ^ 2) -
      2 * Real.sqrt (1 - x ^ 2)) / t) (𝓝[>] 0) (𝓝 0) := by
  have hxpos : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp hx]
  have hpoly : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * x) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x) using 1; ring
  have hd := hpoly.sqrt hxpos.ne'
  have h1 : Tendsto (fun t : ℝ ↦ (Real.sqrt (1 - (x + t) ^ 2) - Real.sqrt (1 - x ^ 2)) / t)
      (𝓝[>] 0) (𝓝 ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2)))) := by
    simpa [div_eq_inv_mul] using hd.tendsto_slope_zero_right
  have h2 : Tendsto (fun t : ℝ ↦ (Real.sqrt (1 - (x - t) ^ 2) - Real.sqrt (1 - x ^ 2)) / t)
      (𝓝[>] 0) (𝓝 (-((-2 * x) / (2 * Real.sqrt (1 - x ^ 2))))) := by
    have hcomp : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - (x - t) ^ 2))
        (-((-2 * x) / (2 * Real.sqrt (1 - x ^ 2)))) 0 := by
      have hsub : HasDerivAt (fun t : ℝ ↦ x - t) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub x
      simpa [Function.comp_def] using hd.comp_of_eq 0 hsub (by ring)
    have hle : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht)
    simpa [div_eq_inv_mul, sub_zero, zero_add] using hcomp.tendsto_slope_zero.mono_left hle
  have hsum := h1.add h2; rw [add_neg_cancel] at hsum
  exact hsum.congr fun t ↦ by ring

/-- Vanishing of the symmetric chord-logarithm ratio as `t → 0⁺` for `|x| < 1`. -/
theorem tendsto_log_chord_ratio_zero {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun t : ℝ ↦ Real.log (
      (1 - x * (x + t) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x + t) ^ 2)) /
        (1 - x * (x - t) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x - t) ^ 2))))
      (𝓝[>] 0) (𝓝 0) := by
  have hxpos : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp hx]
  have hlim_val : 1 - x * x + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) = 2 * (1 - x ^ 2) := by
    rw [Real.mul_self_sqrt hxpos.le]; ring
  have hc1 : ContinuousAt (fun t : ℝ ↦
      1 - x * (x + t) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x + t) ^ 2)) 0 := by fun_prop
  have hc2 : ContinuousAt (fun t : ℝ ↦
      1 - x * (x - t) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x - t) ^ 2)) 0 := by fun_prop
  have hdiv : ContinuousAt (fun t : ℝ ↦
      (1 - x * (x + t) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x + t) ^ 2)) /
        (1 - x * (x - t) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x - t) ^ 2))) 0 :=
    hc1.div hc2 (by simp only [sub_zero, hlim_val]; linarith)
  have hrat : Tendsto (fun t : ℝ ↦
      (1 - x * (x + t) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x + t) ^ 2)) /
        (1 - x * (x - t) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x - t) ^ 2)))
      (𝓝[>] 0) (𝓝 1) := by
    have h1 := hdiv.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [add_zero, sub_zero, hlim_val, div_self (by linarith : 2 * (1 - x ^ 2) ≠ 0)] using h1
  simpa [Real.log_one, Function.comp_def] using
    (Real.continuousAt_log one_ne_zero).tendsto.comp hrat

/-- Cancellation of the `t` denominator in the difference of right and left chord logarithms. -/
theorem log_chord_sub_eq_ratio {x t : ℝ} (hx : |x| < 1) (ht0 : 0 < t)
    (ht1 : t < 1 - x) (ht2 : t < 1 + x) :
    Real.log ((1 - x * (x + t) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x + t) ^ 2)) / t) -
      Real.log ((1 - x * (x - t) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x - t) ^ 2)) / t) =
      Real.log ((1 - x * (x + t) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x + t) ^ 2)) /
        (1 - x * (x - t) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x - t) ^ 2))) := by
  have hlog_pos1 : 0 < 1 - x * (x + t) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x + t) ^ 2) := by
    have hxt : |x + t| < 1 := abs_lt.mpr ⟨by linarith [(abs_lt.mp hx).1], by linarith⟩
    have hm : |x * (x + t)| < 1 := by
      rw [abs_mul]
      calc |x| * |x + t| ≤ 1 * |x + t| := mul_le_mul_of_nonneg_right hx.le (abs_nonneg _)
        _ < 1 := by simpa using hxt
    have hnn := mul_nonneg (Real.sqrt_nonneg (1 - x ^ 2)) (Real.sqrt_nonneg (1 - (x + t) ^ 2))
    linarith [(abs_lt.mp hm).2]
  have hlog_pos2 : 0 < 1 - x * (x - t) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (x - t) ^ 2) := by
    have hxt : |x - t| < 1 := abs_lt.mpr ⟨by linarith, by linarith [(abs_lt.mp hx).2]⟩
    have hm : |x * (x - t)| < 1 := by
      rw [abs_mul]
      calc |x| * |x - t| ≤ 1 * |x - t| := mul_le_mul_of_nonneg_right hx.le (abs_nonneg _)
        _ < 1 := by simpa using hxt
    have hnn := mul_nonneg (Real.sqrt_nonneg (1 - x ^ 2)) (Real.sqrt_nonneg (1 - (x - t) ^ 2))
    linarith [(abs_lt.mp hm).2]
  rw [← Real.log_div (div_pos hlog_pos1 ht0).ne' (div_pos hlog_pos2 ht0).ne',
    div_div_div_cancel_right₀ ht0.ne']

end Papers.arxiv_2205_04084
