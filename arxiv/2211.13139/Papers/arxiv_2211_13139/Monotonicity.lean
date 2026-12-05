module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luke Pebody, "Extension of a method of Gilmer", arXiv:2211.13139 (v1),
https://arxiv.org/abs/2211.13139. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Binary Entropy Ratio Monotonicity and Golden-Ratio Inequalities

This module formalizes the binary-entropy ratio monotonicity lemmas from Section 3 of
Luke Pebody, "Extension of a method of Gilmer" (`arXiv:2211.13139v1`, `GilmerPaper.tex`),
together with their continuous extensions to the closed intervals and the golden-ratio threshold
inequalities used in Sections 1–2.

## Main declarations

* Golden-ratio entropy inequalities:
  `Papers.arxiv_2211_13139.binEntropy_lt_binEntropy_two_mul_sub_sq`,
  `binEntropy_le_binEntropy_two_mul_sub_sq`, `binEntropy_sq_lt_binEntropy`,
  `binEntropy_lt_binEntropy_sq`, `binEntropy_le_binEntropy_sq`.
* Monotonicity and continuous extension of $H(x^2) / (x H(x))$ on $[(\sqrt{5} - 1)/2, 1]$:
  `strictMonoOn_binEntropy_sq_div_mul`, `tendsto_binEntropy_sq_div_mul_nhdsLT_one`,
  `binEntropySqDivMulRatio`, `binEntropySqDivMulRatio_def`, `binEntropySqDivMulRatio_of_nonpos`,
  `binEntropySqDivMulRatio_of_one_le`, `binEntropySqDivMulRatio_of_mem_Ioo`,
  `binEntropySqDivMulRatio_zero`, `binEntropySqDivMulRatio_one`,
  `continuousOn_binEntropySqDivMulRatio`, `strictMonoOn_binEntropySqDivMulRatio`.
* Monotonicity and continuous extension of $H(x^2) / H(x)$ on $[0, 1]$:
  `strictMonoOn_binEntropy_sq_div`, `tendsto_binEntropy_sq_div_nhdsGT_zero`,
  `tendsto_binEntropy_sq_div_nhdsLT_one`, `binEntropySqRatio`, `binEntropySqRatio_def`,
  `binEntropySqRatio_of_nonpos`, `binEntropySqRatio_of_one_le`, `binEntropySqRatio_of_mem_Ioo`,
  `binEntropySqRatio_zero`, `binEntropySqRatio_one`, `continuousOn_binEntropySqRatio`,
  `strictMonoOn_binEntropySqRatio`.

## Source correspondence

* `GilmerPaper.tex` (`arXiv:2211.13139v1`):
  * Section 3, `\label{L:turlough}`: `strictMonoOn_binEntropy_sq_div`,
    `strictMonoOn_binEntropySqRatio` (left "To be proven." in the source).
  * Section 3, `\label{L:adric}`: `strictMonoOn_binEntropy_sq_div_mul`,
    `strictMonoOn_binEntropySqDivMulRatio` (left "To be proven." in the source).
  * Sections 1–2 golden-ratio entropy bounds: `binEntropy_lt_binEntropy_two_mul_sub_sq`,
    `binEntropy_le_binEntropy_two_mul_sub_sq`, `binEntropy_sq_lt_binEntropy`.

## Formalization notes

None in Section 3 (both proofs in Section 3 were left "To be proven." in the source).
-/

@[expose] public section

namespace Papers.arxiv_2211_13139

open Filter Set Real
open scoped Topology

/-! ### Elementary logarithmic and golden-ratio helpers -/

private lemma sqrt_five_bounds : (11 / 5 : ℝ) < sqrt 5 ∧ sqrt 5 < 9 / 4 :=
  ⟨lt_sqrt_of_sq_lt (by norm_num), (sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma three_fifths_lt_golden : (3 / 5 : ℝ) < (sqrt 5 - 1) / 2 := by
  linarith [sqrt_five_bounds.1]

private lemma golden_lt_five_eighths : (sqrt 5 - 1) / 2 < (5 / 8 : ℝ) := by
  linarith [sqrt_five_bounds.2]

private lemma five_eighths_lt_one_div_sqrt_two : (5 / 8 : ℝ) < 1 / sqrt 2 := by
  have hsq : sqrt 2 < 8 / 5 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hpos : 0 < sqrt 2 := sqrt_pos.mpr (by norm_num)
  rw [lt_one_div (by norm_num) hpos]
  linarith

private lemma golden_lt_one_div_sqrt_two : (sqrt 5 - 1) / 2 < 1 / sqrt 2 :=
  golden_lt_five_eighths.trans five_eighths_lt_one_div_sqrt_two

private lemma one_div_sqrt_two_lt_one : (1 : ℝ) / sqrt 2 < 1 := by
  have hpos : 0 < sqrt 2 := sqrt_pos.mpr (by norm_num)
  have hgt : 1 < sqrt 2 := lt_sqrt_of_sq_lt (by norm_num)
  exact (div_lt_one hpos).mpr hgt

private lemma golden_sq_eq_one_sub : ((sqrt 5 - 1) / 2) ^ 2 = 1 - (sqrt 5 - 1) / 2 := by
  have hsq : sqrt 5 ^ 2 = 5 := sq_sqrt (by norm_num)
  calc
    ((sqrt 5 - 1) / 2) ^ 2 = (sqrt 5 ^ 2 - 2 * sqrt 5 + 1) / 4 := by ring
    _ = (5 - 2 * sqrt 5 + 1) / 4 := by rw [hsq]
    _ = 1 - (sqrt 5 - 1) / 2 := by ring

private lemma three_sub_sqrt_five_div_two_lt_half : (3 - sqrt 5) / 2 < 2⁻¹ := by
  linarith [sqrt_five_bounds.1]

private lemma two_mul_sub_sq_eq_one_sub_at_threshold :
    2 * ((3 - sqrt 5) / 2) - ((3 - sqrt 5) / 2) ^ 2 = 1 - (3 - sqrt 5) / 2 := by
  have hsq : sqrt 5 ^ 2 = 5 := sq_sqrt (by norm_num)
  calc
    2 * ((3 - sqrt 5) / 2) - ((3 - sqrt 5) / 2) ^ 2
        = (12 - 4 * sqrt 5 - (9 - 6 * sqrt 5 + sqrt 5 ^ 2)) / 4 := by ring
    _ = (12 - 4 * sqrt 5 - (9 - 6 * sqrt 5 + 5)) / 4 := by rw [hsq]
    _ = 1 - (3 - sqrt 5) / 2 := by ring

private lemma binEntropy_eq_neg_mul_log (p : ℝ) :
    binEntropy p = -p * log p - (1 - p) * log (1 - p) := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [negMulLog_def]
  ring

private lemma neg_one_sub_mul_log_one_sub_bounds {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    0 ≤ -(1 - t) * log (1 - t) ∧ -(1 - t) * log (1 - t) ≤ t := by
  have hpos : 0 < 1 - t := sub_pos.mpr ht.2
  have hle : 1 - t ≤ 1 := sub_le_self 1 ht.1
  have hlog : log (1 - t) ≤ 0 := log_nonpos hpos.le hle
  refine ⟨?_, ?_⟩
  · have hmul : (1 - t) * (-log (1 - t)) ≥ 0 := mul_nonneg hpos.le (neg_nonneg.mpr hlog)
    linarith
  · have hinv : -log (1 - t) ≤ (1 - t)⁻¹ - 1 := by
      rw [← log_inv]
      exact log_le_sub_one_of_pos (inv_pos.mpr hpos)
    have hmul := mul_le_mul_of_nonneg_left hinv hpos.le
    have hid : (1 - t) * ((1 - t)⁻¹ - 1) = t := by
      field_simp [hpos.ne']
      ring
    linarith

private lemma two_mul_div_two_add_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    2 * x / (2 + x) ≤ log (1 + x) := by
  let f : ℝ → ℝ := fun t ↦ log (1 + t) - 2 * t / (2 + t)
  have hf_cont : ContinuousOn f (Ici 0) := by
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.log (by fun_prop) fun t ht ↦ by linarith [mem_Ici.mp ht]
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ by linarith [mem_Ici.mp ht]
  have hf_deriv : ∀ t ∈ interior (Ici (0 : ℝ)),
      HasDerivWithinAt f (t ^ 2 / ((1 + t) * (2 + t) ^ 2)) (interior (Ici (0 : ℝ))) t := by
    intro t ht
    simp only [nonempty_Iio, interior_Ici', mem_Ioi] at ht
    have h1 : HasDerivAt (fun s ↦ log (1 + s)) (1 / (1 + t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
      simpa using hlin.log (by linarith)
    have h2 : HasDerivAt (fun s ↦ 2 * s / (2 + s)) (4 / (2 + t) ^ 2) t := by
      have hnum : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      have hden : HasDerivAt (fun s : ℝ ↦ 2 + s) 1 t := by
        simpa using (hasDerivAt_const t (2 : ℝ)).fun_add (hasDerivAt_id t)
      refine (hnum.fun_div hden (by linarith)).congr_deriv ?_
      ring
    refine ((h1.fun_sub h2).congr_deriv ?_).hasDerivWithinAt
    field_simp [show (1 + t : ℝ) ≠ 0 by linarith, show (2 + t : ℝ) ≠ 0 by linarith]
    ring
  have hf_mono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hf_cont hf_deriv fun t ht ↦ ?_
    simp only [nonempty_Iio, interior_Ici', mem_Ioi] at ht
    positivity
  have h0 : f 0 ≤ f x := hf_mono (mem_Ici.mpr le_rfl) hx hx
  simp only [f, add_zero, log_one, mul_zero, zero_div, sub_self, sub_nonneg] at h0
  exact h0

private lemma log_one_add_le_log_two_sub {x : ℝ} (hx : 0 < 1 + x) :
    log (1 + x) ≤ log 2 - (1 - x) / 2 := by
  have hle := log_le_sub_one_of_pos (show 0 < (1 + x) / 2 by positivity)
  rw [log_div hx.ne' (by norm_num)] at hle
  linarith

private lemma neg_log_le_one_sub_sq_div_two_mul {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    -log x ≤ (1 - x ^ 2) / (2 * x) := by
  let f : ℝ → ℝ := fun t ↦ (1 - t ^ 2) / (2 * t) + log t
  have hf_cont : ContinuousOn f (Ioc 0 1) := by
    refine ContinuousOn.add ?_ (continuousOn_log.mono fun t ht ↦ ht.1.ne')
    refine ContinuousOn.div (continuousOn_const.sub (continuousOn_id.pow 2))
      (continuousOn_const.mul continuousOn_id) fun t ht ↦ by linarith [ht.1]
  have hf_deriv : ∀ t ∈ interior (Ioc (0 : ℝ) 1),
      HasDerivWithinAt f (-(1 - t) ^ 2 / (2 * t ^ 2)) (interior (Ioc (0 : ℝ) 1)) t := by
    intro t ht
    rw [interior_Ioc] at ht
    have hnum : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
        ((hasDerivAt_id' t).fun_pow 2).congr_deriv (by ring)
      exact ((hasDerivAt_const t (1 : ℝ)).fun_sub hp).congr_deriv (by ring)
    have hden : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul 2
    have h1 := hnum.fun_div hden (by linarith [ht.1])
    have h2 : HasDerivAt log t⁻¹ t := hasDerivAt_log ht.1.ne'
    refine ((h1.fun_add h2).congr_deriv ?_).hasDerivWithinAt
    field_simp [ht.1.ne']
    ring
  have hf_anti : AntitoneOn f (Ioc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1) hf_cont hf_deriv fun t ht ↦ ?_
    rw [interior_Ioc] at ht
    have hnum : -(1 - t) ^ 2 ≤ 0 := neg_nonpos.mpr (sq_nonneg (1 - t))
    exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  have h1 : f 1 ≤ f x := hf_anti ⟨hx0, hx1⟩ ⟨zero_lt_one, le_rfl⟩ hx1
  simp only [f, one_pow, sub_self, zero_div, log_one, add_zero] at h1
  linarith

private lemma one_sub_add_sq_div_two_add_cube_div_three_le_neg_log {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (1 - x) + (1 - x) ^ 2 / 2 + (1 - x) ^ 3 / 3 ≤ -log x := by
  let f : ℝ → ℝ := fun t ↦ -log t - (1 - t) - (1 - t) ^ 2 / 2 - (1 - t) ^ 3 / 3
  have hf_cont : ContinuousOn f (Ioc 0 1) := by
    have hlog : ContinuousOn (fun t : ℝ ↦ -log t) (Ioc 0 1) :=
      (continuousOn_log.mono fun t (ht : t ∈ Ioc 0 1) ↦ ht.1.ne').neg
    exact ((hlog.sub (by fun_prop)).sub (by fun_prop)).sub (by fun_prop)
  have hf_deriv : ∀ t ∈ interior (Ioc (0 : ℝ) 1),
      HasDerivWithinAt f (-(1 - t) ^ 3 / t) (interior (Ioc (0 : ℝ) 1)) t := by
    intro t ht
    rw [interior_Ioc] at ht
    have hlog : HasDerivAt (fun s : ℝ ↦ -log s) (-t⁻¹) t := (hasDerivAt_log ht.1.ne').fun_neg
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2 / 2) (-(1 - t)) t := by
      have hp := h1.fun_pow 2
      exact (hp.div_const 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 3 / 3) (-(1 - t) ^ 2) t := by
      have hp := h1.fun_pow 3
      exact (hp.div_const 3).congr_deriv (by ring)
    refine ((((hlog.fun_sub h1).fun_sub h2).fun_sub h3).congr_deriv ?_).hasDerivWithinAt
    field_simp [ht.1.ne']
    ring
  have hf_anti : AntitoneOn f (Ioc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1) hf_cont hf_deriv fun t ht ↦ ?_
    rw [interior_Ioc] at ht
    have hnum : -(1 - t) ^ 3 ≤ 0 := neg_nonpos.mpr (pow_nonneg (sub_nonneg.mpr ht.2.le) 3)
    exact div_nonpos_of_nonpos_of_nonneg hnum ht.1.le
  have h1 : f 1 ≤ f x := hf_anti ⟨hx0, hx1⟩ ⟨zero_lt_one, le_rfl⟩ hx1
  simp only [f, log_one, neg_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h1
  linarith

private lemma continuousWithinAt_Iic_of_tendsto_nhdsLT {f : ℝ → ℝ} {b L : ℝ}
    (hb : f b = L) (hlim : Tendsto f (𝓝[<] b) (𝓝 L)) :
    ContinuousWithinAt f (Iic b) b := by
  have hset : Iic b = Iio b ∪ {b} := by
    ext y
    simp [le_iff_lt_or_eq]
  rw [ContinuousWithinAt, hset, nhdsWithin_union, tendsto_sup, nhdsWithin_singleton, hb]
  refine ⟨hlim, ?_⟩
  simpa [hb] using tendsto_pure_nhds f b

private lemma continuousWithinAt_Ici_of_tendsto_nhdsGT {f : ℝ → ℝ} {a L : ℝ}
    (ha : f a = L) (hlim : Tendsto f (𝓝[>] a) (𝓝 L)) :
    ContinuousWithinAt f (Ici a) a := by
  have hset : Ici a = Ioi a ∪ {a} := by
    ext y
    simp [le_iff_lt_or_eq]
  rw [ContinuousWithinAt, hset, nhdsWithin_union, tendsto_sup, nhdsWithin_singleton, ha]
  refine ⟨hlim, ?_⟩
  simpa [ha] using tendsto_pure_nhds f a

/-! ### Golden-ratio threshold inequalities (Sections 1–2) -/

/-- For $\alpha \in (0, (3 - \sqrt{5}) / 2)$, $\mathrm{binEntropy}(\alpha) <
\mathrm{binEntropy}(2\alpha - \alpha^2)$. -/
theorem binEntropy_lt_binEntropy_two_mul_sub_sq {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) ((3 - sqrt 5) / 2)) :
    binEntropy α < binEntropy (2 * α - α ^ 2) := by
  have hα0 : 0 < α := hα.1
  have hα_half : α < 2⁻¹ := hα.2.trans three_sub_sqrt_five_div_two_lt_half
  have hsqrt5 : sqrt 5 < 3 - 2 * α := by linarith [hα.2]
  have hsq : sqrt 5 ^ 2 < (3 - 2 * α) ^ 2 := by nlinarith [sqrt_nonneg 5]
  rw [sq_sqrt (by norm_num)] at hsq
  have hupper : 2 * α - α ^ 2 < 1 - α := by linarith
  have hlower : α < 2 * α - α ^ 2 := by nlinarith
  rcases le_or_gt (2 * α - α ^ 2) 2⁻¹ with hle | hgt
  · exact binEntropy_strictMonoOn ⟨hα0.le, hα_half.le⟩ ⟨by linarith, hle⟩ hlower
  · rw [← binEntropy_one_sub α]
    exact binEntropy_strictAntiOn ⟨hgt.le, by linarith⟩ ⟨by linarith, by linarith⟩ hupper

/-- For $\alpha \in (0, (3 - \sqrt{5}) / 2]$, $\mathrm{binEntropy}(\alpha) \le
\mathrm{binEntropy}(2\alpha - \alpha^2)$. -/
theorem binEntropy_le_binEntropy_two_mul_sub_sq {α : ℝ}
    (hα : α ∈ Ioc (0 : ℝ) ((3 - sqrt 5) / 2)) :
    binEntropy α ≤ binEntropy (2 * α - α ^ 2) := by
  rcases lt_or_eq_of_le hα.2 with hlt | rfl
  · exact (binEntropy_lt_binEntropy_two_mul_sub_sq ⟨hα.1, hlt⟩).le
  · rw [two_mul_sub_sq_eq_one_sub_at_threshold, binEntropy_one_sub]

/-- For $\alpha \in (0, (3 - \sqrt{5}) / 2]$, $\mathrm{binEntropy}(\alpha^2) <
\mathrm{binEntropy}(\alpha)$. -/
theorem binEntropy_sq_lt_binEntropy {α : ℝ}
    (hα : α ∈ Ioc (0 : ℝ) ((3 - sqrt 5) / 2)) :
    binEntropy (α ^ 2) < binEntropy α := by
  have hα_lt : α < 2⁻¹ := hα.2.trans_lt three_sub_sqrt_five_div_two_lt_half
  have hsq_lt : α ^ 2 < α := by nlinarith [hα.1]
  exact binEntropy_strictMonoOn ⟨sq_nonneg α, (hsq_lt.trans hα_lt).le⟩ ⟨hα.1.le, hα_lt.le⟩ hsq_lt

/-- For $\beta \in ((\sqrt{5} - 1) / 2, 1)$, $\mathrm{binEntropy}(\beta) <
\mathrm{binEntropy}(\beta^2)$. -/
theorem binEntropy_lt_binEntropy_sq {β : ℝ}
    (hβ : β ∈ Ioo ((sqrt 5 - 1) / 2) 1) :
    binEntropy β < binEntropy (β ^ 2) := by
  have hα : 1 - β ∈ Ioo (0 : ℝ) ((3 - sqrt 5) / 2) := by
    refine ⟨sub_pos.mpr hβ.2, ?_⟩
    linarith [hβ.1]
  have h := binEntropy_lt_binEntropy_two_mul_sub_sq hα
  rw [binEntropy_one_sub] at h
  rwa [show 2 * (1 - β) - (1 - β) ^ 2 = 1 - β ^ 2 by ring, binEntropy_one_sub] at h

/-- For $\beta \in [(\sqrt{5} - 1) / 2, 1)$, $\mathrm{binEntropy}(\beta) \le
\mathrm{binEntropy}(\beta^2)$. -/
theorem binEntropy_le_binEntropy_sq {β : ℝ}
    (hβ : β ∈ Ico ((sqrt 5 - 1) / 2) 1) :
    binEntropy β ≤ binEntropy (β ^ 2) := by
  have hα : 1 - β ∈ Ioc (0 : ℝ) ((3 - sqrt 5) / 2) := by
    refine ⟨sub_pos.mpr hβ.2, ?_⟩
    linarith [hβ.1]
  have h := binEntropy_le_binEntropy_two_mul_sub_sq hα
  rw [binEntropy_one_sub] at h
  rwa [show 2 * (1 - β) - (1 - β) ^ 2 = 1 - β ^ 2 by ring, binEntropy_one_sub] at h

/-! ### Monotonicity of $H(x^2) / (x H(x))$ on $[(\sqrt{5} - 1)/2, 1]$ -/

private noncomputable def adricNum (x : ℝ) : ℝ :=
  binEntropy (x ^ 2) * (-log (1 - x)) - 2 * binEntropy x * (-log (1 - x ^ 2))

private noncomputable def adricG1 (x : ℝ) : ℝ :=
  -(1 - x) * (-log (1 - x)) ^ 2 + (1 - x) * (-log (1 - x)) * log (1 + x)
    - 2 * x * (-log x) * (-log (1 - x)) + 2 * x * log (1 + x) * (-log x) / (1 - x)

private noncomputable def adricB (x : ℝ) : ℝ :=
  (1 - x) / (1 + x) - log (1 + x) - 2 * (-log x)

private noncomputable def adricC (x : ℝ) : ℝ :=
  log (1 + x) * (1 + 2 * (-log x - (1 - x)) / (1 - x) ^ 2)
    - 2 * x ^ 2 * (-log x) / ((1 - x) * (1 + x))

private lemma adricNum_golden : adricNum ((sqrt 5 - 1) / 2) = 0 := by
  have hsq : ((sqrt 5 - 1) / 2) ^ 2 = 1 - (sqrt 5 - 1) / 2 := golden_sq_eq_one_sub
  have h1 : 1 - ((sqrt 5 - 1) / 2) ^ 2 = (sqrt 5 - 1) / 2 := by linarith
  rw [adricNum, h1, hsq, binEntropy_one_sub, ← hsq, log_pow, Nat.cast_ofNat]
  ring

private lemma adricG1_mul_one_sub_eq_adricNum {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    adricG1 x * (1 - x) = adricNum x := by
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hx1p : 0 < 1 + x := by linarith [hx.1]
  have h1x2 : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  have hlog1x2 : log (1 - x ^ 2) = log (1 - x) + log (1 + x) := by
    rw [h1x2, log_mul hx1.ne' hx1p.ne']
  have hlogx2 : log (x ^ 2) = 2 * log x := by rw [log_pow, Nat.cast_ofNat]
  rw [adricNum, adricG1, binEntropy_eq_neg_mul_log x, binEntropy_eq_neg_mul_log (x ^ 2),
    hlog1x2, hlogx2]
  field_simp [hx1.ne']
  ring

private lemma hasDerivAt_adricG1 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt adricG1 ((-log (1 - x)) ^ 2 + adricB x * (-log (1 - x)) + adricC x) x := by
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hx1p : 0 < 1 + x := by linarith
  have honeSub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  have honeAdd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
  have hu : HasDerivAt (fun t : ℝ ↦ -log (1 - t)) ((1 - x)⁻¹) x := by
    exact (honeSub.log hx1.ne').fun_neg.congr_deriv (by ring)
  have hv : HasDerivAt (fun t : ℝ ↦ log (1 + t)) ((1 + x)⁻¹) x := by
    exact (honeAdd.log hx1p.ne').congr_deriv (by ring)
  have hw : HasDerivAt (fun t : ℝ ↦ -log t) (-x⁻¹) x := (hasDerivAt_log hx0.ne').fun_neg
  have ht1 : HasDerivAt (fun t : ℝ ↦ -(1 - t) * (-log (1 - t)) ^ 2)
      ((-log (1 - x)) ^ 2 - 2 * (-log (1 - x))) x := by
    have hmul := (honeSub.fun_neg).fun_mul (hu.fun_pow 2)
    refine hmul.congr_deriv ?_
    field_simp [hx1.ne']
    ring
  have ht2 : HasDerivAt (fun t : ℝ ↦ (1 - t) * (-log (1 - t)) * log (1 + t))
      (-((-log (1 - x)) * log (1 + x)) + log (1 + x)
        + (1 - x) / (1 + x) * (-log (1 - x))) x := by
    have hmul := (honeSub.fun_mul hu).fun_mul hv
    refine hmul.congr_deriv ?_
    field_simp [hx1.ne', hx1p.ne']
  have ht3 : HasDerivAt (fun t : ℝ ↦ 2 * t * (-log t) * (-log (1 - t)))
      (2 * (-log x) * (-log (1 - x)) - 2 * (-log (1 - x)) + 2 * x * (-log x) / (1 - x)) x := by
    have h2x : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id' x).const_mul 2
    have hmul := (h2x.fun_mul hw).fun_mul hu
    refine hmul.congr_deriv ?_
    field_simp [hx0.ne', hx1.ne']
    ring
  have ht4 : HasDerivAt (fun t : ℝ ↦ 2 * t * log (1 + t) * (-log t) / (1 - t))
      (2 * log (1 + x) * (-log x - (1 - x)) / (1 - x) ^ 2
        + 2 * x * (-log x) / ((1 - x) * (1 + x))) x := by
    have hxw : HasDerivAt (fun t : ℝ ↦ t * (-log t)) (-log x - 1) x := by
      have hm := (hasDerivAt_id' x).fun_mul hw
      refine hm.congr_deriv ?_
      field_simp [hx0.ne']
      ring
    have hq := hxw.fun_div honeSub hx1.ne'
    have hprod := (hv.const_mul 2).fun_mul hq
    have hmul_eq : (fun t : ℝ ↦ 2 * log (1 + t) * (t * (-log t) / (1 - t))) =
        (fun t : ℝ ↦ 2 * t * log (1 + t) * (-log t) / (1 - t)) := by
      ext t
      ring
    have hprod' : HasDerivAt (fun t : ℝ ↦ 2 * t * log (1 + t) * (-log t) / (1 - t))
        (2 * (1 + x)⁻¹ * (x * -log x / (1 - x)) +
          2 * log (1 + x) * (((-log x - 1) * (1 - x) - x * -log x * -1) / (1 - x) ^ 2)) x := by
      simpa only [hmul_eq] using hprod
    refine hprod'.congr_deriv ?_
    field_simp [hx1.ne', hx1p.ne']
    ring
  have hsum := ((ht1.fun_add ht2).fun_sub ht3).fun_add ht4
  refine hsum.congr_deriv ?_
  rw [adricB, adricC]
  field_simp [hx1.ne', hx1p.ne']
  ring

private lemma adric_deriv_poly_pos {x : ℝ} (hx0 : 3 / 5 ≤ x) (hx1 : x < 1) :
    0 < 16 * x ^ 3 * (10 - 7 * x) * (1 + x) ^ 2
      - 3 * (2 + x) * (2 + 2 / 5 * x + 7 / 5 * x ^ 2 - x ^ 3) ^ 2 := by
  let a : ℝ := x - 3 / 5
  let b : ℝ := 1 - x
  have ha : 0 ≤ a := sub_nonneg.mpr hx0
  have hb : 0 < b := sub_pos.mpr hx1
  have hident : 32 * (16 * x ^ 3 * (10 - 7 * x) * (1 + x) ^ 2
      - 3 * (2 + x) * (2 + 2 / 5 * x + 7 / 5 * x ^ 2 - x ^ 3) ^ 2) =
      28644 * b ^ 7 + 1764384 * a * b ^ 6 + 11153901 * a ^ 2 * b ^ 5
        + 30298415 * a ^ 3 * b ^ 4 + 43661350 * a ^ 4 * b ^ 3 + 34774750 * a ^ 5 * b ^ 2
        + 14365625 * a ^ 6 * b + 2371875 * a ^ 7 := by
    simp only [a, b]
    ring
  have hpos : 0 < 28644 * b ^ 7 + 1764384 * a * b ^ 6 + 11153901 * a ^ 2 * b ^ 5
      + 30298415 * a ^ 3 * b ^ 4 + 43661350 * a ^ 4 * b ^ 3 + 34774750 * a ^ 5 * b ^ 2
      + 14365625 * a ^ 6 * b + 2371875 * a ^ 7 := by positivity
  linarith

private lemma adric_deriv_pos {x : ℝ} (hx : x ∈ Ico (3 / 5 : ℝ) 1) :
    0 < (-log (1 - x)) ^ 2 + adricB x * (-log (1 - x)) + adricC x := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hx1 : x < 1 := hx.2
  have hs : 0 < 1 - x := sub_pos.mpr hx1
  have h1p : 0 < 1 + x := by linarith
  have hv_lb : 2 * x / (2 + x) ≤ log (1 + x) := two_mul_div_two_add_le_log_one_add hx0.le
  have hv_ub : log (1 + x) ≤ log 2 - (1 - x) / 2 := log_one_add_le_log_two_sub h1p
  have hw_ub : -log x ≤ (1 - x ^ 2) / (2 * x) := neg_log_le_one_sub_sq_div_two_mul hx0 hx1.le
  have hw_lb : (1 - x) + (1 - x) ^ 2 / 2 + (1 - x) ^ 3 / 3 ≤ -log x :=
    one_sub_add_sq_div_two_add_cube_div_three_le_neg_log hx0 hx1.le
  have hc_term1 : 2 + 2 / 3 * (1 - x) ≤ 1 + 2 * (-log x - (1 - x)) / (1 - x) ^ 2 := by
    have hnum : (1 - x) ^ 2 / 2 + (1 - x) ^ 3 / 3 ≤ -log x - (1 - x) := by linarith
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum zero_le_two)
      (sq_nonneg (1 - x))
    have hid : 2 * ((1 - x) ^ 2 / 2 + (1 - x) ^ 3 / 3) / (1 - x) ^ 2 = 1 + 2 / 3 * (1 - x) := by
      field_simp [hs.ne']
    linarith
  have hc_term2 : 2 * x ^ 2 * (-log x) / ((1 - x) * (1 + x)) ≤ x := by
    have hmul : 2 * x ^ 2 * (-log x) ≤ 2 * x ^ 2 * ((1 - x ^ 2) / (2 * x)) :=
      mul_le_mul_of_nonneg_left hw_ub (by positivity)
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ (1 - x) * (1 + x))
    have hid : 2 * x ^ 2 * ((1 - x ^ 2) / (2 * x)) / ((1 - x) * (1 + x)) = x := by
      field_simp [hx0.ne', hs.ne', h1p.ne']
      ring
    linarith
  have hc_lb : 2 * x / (2 + x) * (2 + 2 / 3 * (1 - x)) - x ≤ adricC x := by
    rw [adricC]
    have hmul : 2 * x / (2 + x) * (2 + 2 / 3 * (1 - x)) ≤
        log (1 + x) * (1 + 2 * (-log x - (1 - x)) / (1 - x) ^ 2) :=
      mul_le_mul hv_lb hc_term1 (by positivity) (log_nonneg (by linarith))
    linarith
  have hb_nonpos : adricB x ≤ 0 := by
    rw [adricB]
    have hrat : (1 - x) / (1 + x) ≤ 2 * x / (2 + x) := by
      rw [div_le_div_iff₀ h1p (by linarith)]
      nlinarith [hx.1]
    have hw_nonneg : 0 ≤ -log x := neg_nonneg.mpr (log_nonpos hx0.le hx1.le)
    linarith
  have hlog2 : log 2 < 7 / 10 := log_two_lt_d9.trans (by norm_num)
  have hneg_b_ub : -adricB x ≤ 7 / 10 - (1 - x) / 2 + (1 - x ^ 2) / x - (1 - x) / (1 + x) := by
    rw [adricB]
    have h2w : 2 * (-log x) ≤ (1 - x ^ 2) / x := by
      have hid : 2 * ((1 - x ^ 2) / (2 * x)) = (1 - x ^ 2) / x := by field_simp [hx0.ne']
      linarith
    linarith
  let bUb : ℝ := 7 / 10 - (1 - x) / 2 + (1 - x ^ 2) / x - (1 - x) / (1 + x)
  have hb_sq : adricB x ^ 2 ≤ bUb ^ 2 := by
    have h0 : 0 ≤ -adricB x := neg_nonneg.mpr hb_nonpos
    have h1 : -adricB x ≤ bUb := hneg_b_ub
    have hbub0 : 0 ≤ bUb := h0.trans h1
    nlinarith [show (-adricB x) ^ 2 = adricB x ^ 2 by ring]
  have hdisc : 0 < 4 * adricC x - adricB x ^ 2 := by
    have hclb_eq : 4 * (2 * x / (2 + x) * (2 + 2 / 3 * (1 - x)) - x) =
        4 * x * (10 - 7 * x) / (3 * (2 + x)) := by
      field_simp [show (2 + x : ℝ) ≠ 0 by linarith]
      ring
    have hbub_eq : bUb = (2 + 2 / 5 * x + 7 / 5 * x ^ 2 - x ^ 3) / (2 * x * (1 + x)) := by
      simp only [bUb]
      field_simp [hx0.ne', h1p.ne']
      ring
    have hgap : 4 * x * (10 - 7 * x) / (3 * (2 + x)) - bUb ^ 2 =
        (16 * x ^ 3 * (10 - 7 * x) * (1 + x) ^ 2
          - 3 * (2 + x) * (2 + 2 / 5 * x + 7 / 5 * x ^ 2 - x ^ 3) ^ 2)
          / (12 * x ^ 2 * (1 + x) ^ 2 * (2 + x)) := by
      rw [hbub_eq]
      field_simp [hx0.ne', h1p.ne', show (2 + x : ℝ) ≠ 0 by linarith]
      ring
    have hnum_pos := adric_deriv_poly_pos hx.1 hx.2
    have hden_pos : 0 < 12 * x ^ 2 * (1 + x) ^ 2 * (2 + x) := by positivity
    have h2 : 0 < 4 * x * (10 - 7 * x) / (3 * (2 + x)) - bUb ^ 2 := by
      rw [hgap]
      exact div_pos hnum_pos hden_pos
    linarith
  have hcomp : (-log (1 - x)) ^ 2 + adricB x * (-log (1 - x)) + adricC x =
      (-log (1 - x) + adricB x / 2) ^ 2 + (4 * adricC x - adricB x ^ 2) / 4 := by ring
  rw [hcomp]
  positivity [sq_nonneg (-log (1 - x) + adricB x / 2)]

private lemma adricG1_strictMonoOn : StrictMonoOn adricG1 (Ico (3 / 5 : ℝ) 1) := by
  have hcont : ContinuousOn adricG1 (Ico (3 / 5 : ℝ) 1) := by
    have hsub : Ico (3 / 5 : ℝ) 1 ⊆ Ioo 0 1 := fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
    intro x hx
    exact (hasDerivAt_adricG1 (hsub hx)).continuousAt.continuousWithinAt
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x ↦ (-log (1 - x)) ^ 2 +
      adricB x * (-log (1 - x)) + adricC x) (convex_Ico (3 / 5) 1) hcont ?_ ?_
  · intro x hx
    rw [interior_Ico] at hx
    exact (hasDerivAt_adricG1 ⟨by linarith [hx.1], hx.2⟩).hasDerivWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    exact adric_deriv_pos ⟨hx.1.le, hx.2⟩

private lemma adricNum_pos {x : ℝ} (hx : x ∈ Ioo ((sqrt 5 - 1) / 2) 1) : 0 < adricNum x := by
  have hφ_mem : (sqrt 5 - 1) / 2 ∈ Ico (3 / 5 : ℝ) 1 :=
    ⟨three_fifths_lt_golden.le, golden_lt_one_div_sqrt_two.trans one_div_sqrt_two_lt_one⟩
  have hx_mem : x ∈ Ico (3 / 5 : ℝ) 1 := ⟨three_fifths_lt_golden.le.trans hx.1.le, hx.2⟩
  have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [three_fifths_lt_golden, hx.1], hx.2⟩
  have hφ01 : (sqrt 5 - 1) / 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [three_fifths_lt_golden], hφ_mem.2⟩
  have hgφ : adricG1 ((sqrt 5 - 1) / 2) = 0 := by
    have hmul := adricG1_mul_one_sub_eq_adricNum hφ01
    rw [adricNum_golden, mul_eq_zero] at hmul
    exact hmul.resolve_right (sub_pos.mpr hφ01.2).ne'
  have hlt : 0 < adricG1 x := hgφ ▸ adricG1_strictMonoOn hφ_mem hx_mem hx.1
  rw [← adricG1_mul_one_sub_eq_adricNum hx01]
  exact mul_pos hlt (sub_pos.mpr hx.2)

/-- For $x \in [(\sqrt{5} - 1) / 2, 1)$, the function $x \mapsto \mathrm{binEntropy}(x^2) /
(x \cdot \mathrm{binEntropy}(x))$ is strictly increasing. -/
theorem strictMonoOn_binEntropy_sq_div_mul :
    StrictMonoOn (fun x : ℝ ↦ binEntropy (x ^ 2) / (x * binEntropy x))
      (Ico ((sqrt 5 - 1) / 2) 1) := by
  have hφ0 : (0 : ℝ) < (sqrt 5 - 1) / 2 := by linarith [three_fifths_lt_golden]
  have hcont : ContinuousOn (fun x : ℝ ↦ binEntropy (x ^ 2) / (x * binEntropy x))
      (Ico ((sqrt 5 - 1) / 2) 1) := by
    refine ContinuousOn.div (binEntropy_continuous.comp (continuous_pow 2)).continuousOn
      (continuous_id.mul binEntropy_continuous).continuousOn fun x hx ↦ ?_
    have hx0 : 0 < x := hφ0.trans_le hx.1
    exact mul_ne_zero hx0.ne' (binEntropy_pos hx0 hx.2).ne'
  refine strictMonoOn_of_hasDerivWithinAt_pos
      (f' := fun x ↦ adricNum x / (x * binEntropy x) ^ 2)
      (convex_Ico ((sqrt 5 - 1) / 2) 1) hcont ?_ ?_
  · intro x hx
    rw [interior_Ico] at hx
    have hx0 : 0 < x := hφ0.trans hx.1
    have hx1 : x < 1 := hx.2
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
    have hx2_lt : x ^ 2 < 1 := by nlinarith
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
      ((hasDerivAt_id' x).fun_pow 2).congr_deriv (by ring)
    have hf1 : HasDerivAt (fun t : ℝ ↦ binEntropy (t ^ 2))
        ((log (1 - x ^ 2) - log (x ^ 2)) * (2 * x)) x :=
      (hasDerivAt_binEntropy hx2_pos.ne' hx2_lt.ne).comp (h := fun t : ℝ ↦ t ^ 2) x hp
    have hf2 : HasDerivAt (fun t : ℝ ↦ t * binEntropy t)
        (1 * binEntropy x + x * (log (1 - x) - log x)) x :=
      (hasDerivAt_id' x).fun_mul (hasDerivAt_binEntropy hx0.ne' hx1.ne)
    have hq := hf1.fun_div hf2 (mul_ne_zero hx0.ne' (binEntropy_pos hx0 hx1).ne')
    refine (hq.congr_deriv ?_).hasDerivWithinAt
    rw [adricNum, binEntropy_eq_neg_mul_log x, binEntropy_eq_neg_mul_log (x ^ 2)]
    ring
  · intro x hx
    rw [interior_Ico] at hx
    have hx0 : 0 < x := hφ0.trans hx.1
    exact div_pos (adricNum_pos hx) (sq_pos_of_pos (mul_pos hx0 (binEntropy_pos hx0 hx.2)))

/-- As $x \to 1^-$, $\mathrm{binEntropy}(x^2) / (x \cdot \mathrm{binEntropy}(x)) \to 2$. -/
theorem tendsto_binEntropy_sq_div_mul_nhdsLT_one :
    Tendsto (fun x : ℝ ↦ binEntropy (x ^ 2) / (x * binEntropy x)) (𝓝[<] 1) (𝓝 2) := by
  let scale : ℝ → ℝ := fun x ↦ (1 - x) * (-log (1 - x))
  have h1mx_tend : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (fun x : ℝ ↦ 1 - x) 1 := continuous_sub_left 1 |>.continuousAt
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_pos.mpr hx
  have hneg_log_top : Tendsto (fun x : ℝ ↦ -log (1 - x)) (𝓝[<] 1) atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp h1mx_tend)
  have hinv_log : Tendsto (fun x : ℝ ↦ (-log (1 - x))⁻¹) (𝓝[<] 1) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hneg_log_top
  have hmem : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT zero_lt_one
  have hnum : Tendsto (fun x : ℝ ↦ binEntropy (x ^ 2) / scale x) (𝓝[<] 1) (𝓝 2) := by
    have ht1 : Tendsto (fun x : ℝ ↦ (-(x ^ 2) * log (x ^ 2)) / scale x) (𝓝[<] 1) (𝓝 0) := by
      refine squeeze_zero' (g := fun x ↦ 2 * (-log (1 - x))⁻¹) ?_ ?_
        (by simpa using hinv_log.const_mul 2)
      · filter_upwards [hmem] with x hx
        have hx2 : 1 - x ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1]⟩
        have hb := (neg_one_sub_mul_log_one_sub_bounds hx2).1
        have h1 : 0 < 1 - x := sub_pos.mpr hx.2
        have h2 : 0 < -log (1 - x) := neg_pos.mpr (log_neg h1 (by linarith [hx.1]))
        rw [show 1 - (1 - x ^ 2) = x ^ 2 by ring] at hb
        exact div_nonneg (by linarith) (mul_pos h1 h2).le
      · filter_upwards [hmem] with x hx
        have hx2 : 1 - x ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1]⟩
        have hb := (neg_one_sub_mul_log_one_sub_bounds hx2).2
        have h1 : 0 < 1 - x := sub_pos.mpr hx.2
        have h2 : 0 < -log (1 - x) := neg_pos.mpr (log_neg h1 (by linarith [hx.1]))
        have hscale_pos : 0 < scale x := mul_pos h1 h2
        rw [show 1 - (1 - x ^ 2) = x ^ 2 by ring] at hb
        have hle1 : -(x ^ 2) * log (x ^ 2) ≤ (1 + x) * (1 - x) := by linarith
        have hdiv1 := div_le_div_of_nonneg_right hle1 hscale_pos.le
        have hid : ((1 + x) * (1 - x)) / scale x = (1 + x) * (-log (1 - x))⁻¹ := by
          simp only [scale]
          field_simp [h1.ne', h2.ne']
        have hle2 : (1 + x) * (-log (1 - x))⁻¹ ≤ 2 * (-log (1 - x))⁻¹ := by
          gcongr
          linarith [hx.2]
        linarith
    have ht2 : Tendsto (fun x : ℝ ↦ (1 + x) * (1 - log (1 + x) * (-log (1 - x))⁻¹))
        (𝓝[<] 1) (𝓝 2) := by
      have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have h1px : Tendsto (fun x : ℝ ↦ 1 + x) (𝓝[<] 1) (𝓝 2) := by
        simpa [one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).add hid
      have hlog1px : Tendsto (fun x : ℝ ↦ log (1 + x)) (𝓝[<] 1) (𝓝 (log 2)) := by
        have hc : ContinuousAt (fun y : ℝ ↦ log (1 + y)) 1 :=
          (continuousAt_log (by norm_num)).comp (continuousAt_const.add continuousAt_id)
        exact (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))).trans_eq (by norm_num)
      have hprod := hlog1px.mul hinv_log
      rw [mul_zero] at hprod
      simpa using h1px.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hprod)
    have hsum : Tendsto (fun x : ℝ ↦ (-(x ^ 2) * log (x ^ 2)) / scale x +
        (1 + x) * (1 - log (1 + x) * (-log (1 - x))⁻¹)) (𝓝[<] 1) (𝓝 2) := by
      simpa using ht1.add ht2
    refine hsum.congr' ?_
    filter_upwards [hmem] with x hx
    have h1 : 0 < 1 - x := sub_pos.mpr hx.2
    have h1p : 0 < 1 + x := by linarith [hx.1]
    have h2 : 0 < -log (1 - x) := neg_pos.mpr (log_neg h1 (by linarith [hx.1]))
    have hlog_ne : log (1 - x) ≠ 0 := neg_ne_zero.mp h2.ne'
    have hlog1x2 : log (1 - x ^ 2) = log (1 - x) + log (1 + x) := by
      rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, log_mul h1.ne' h1p.ne']
    rw [binEntropy_eq_neg_mul_log (x ^ 2), hlog1x2]
    simp only [scale]
    field_simp [h1.ne', hlog_ne]
    ring
  have hden : Tendsto (fun x : ℝ ↦ (x * binEntropy x) / scale x) (𝓝[<] 1) (𝓝 1) := by
    have herr : Tendsto (fun x : ℝ ↦ (-x * log x) / scale x) (𝓝[<] 1) (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hinv_log
      · filter_upwards [hmem] with x hx
        have hx' : 1 - x ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
        have hb := (neg_one_sub_mul_log_one_sub_bounds hx').1
        have h1 : 0 < 1 - x := sub_pos.mpr hx.2
        have h2 : 0 < -log (1 - x) := neg_pos.mpr (log_neg h1 (by linarith [hx.1]))
        rw [show 1 - (1 - x) = x by ring] at hb
        exact div_nonneg (by linarith) (mul_pos h1 h2).le
      · filter_upwards [hmem] with x hx
        have hx' : 1 - x ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
        have hb := (neg_one_sub_mul_log_one_sub_bounds hx').2
        have h1 : 0 < 1 - x := sub_pos.mpr hx.2
        have h2 : 0 < -log (1 - x) := neg_pos.mpr (log_neg h1 (by linarith [hx.1]))
        have hscale_pos : 0 < scale x := mul_pos h1 h2
        rw [show 1 - (1 - x) = x by ring] at hb
        have hdiv := div_le_div_of_nonneg_right hb hscale_pos.le
        have hid : (1 - x) / scale x = (-log (1 - x))⁻¹ := by
          simp only [scale]
          field_simp [h1.ne', h2.ne']
        linarith
    have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hprod : Tendsto (fun x : ℝ ↦ x * ((-x * log x) / scale x + 1)) (𝓝[<] 1) (𝓝 1) := by
      simpa using hid.mul (herr.add (tendsto_const_nhds (x := (1 : ℝ))))
    refine hprod.congr' ?_
    filter_upwards [hmem] with x hx
    have h1 : 0 < 1 - x := sub_pos.mpr hx.2
    have h2 : 0 < -log (1 - x) := neg_pos.mpr (log_neg h1 (by linarith [hx.1]))
    have hlog_ne : log (1 - x) ≠ 0 := neg_ne_zero.mp h2.ne'
    rw [binEntropy_eq_neg_mul_log x]
    simp only [scale]
    field_simp [h1.ne', hlog_ne]
    ring
  have hquot : Tendsto (fun x : ℝ ↦ (binEntropy (x ^ 2) / scale x) /
      ((x * binEntropy x) / scale x)) (𝓝[<] 1) (𝓝 2) := by
    have hq := (hnum.div hden one_ne_zero).congr fun x ↦ Pi.div_apply _ _ x
    rwa [div_one] at hq
  refine hquot.congr' ?_
  filter_upwards [hmem] with x hx
  have h1 : 0 < 1 - x := sub_pos.mpr hx.2
  have h2 : 0 < -log (1 - x) := neg_pos.mpr (log_neg h1 (by linarith [hx.1]))
  have hscale_ne : scale x ≠ 0 := mul_ne_zero h1.ne' h2.ne'
  field_simp [hscale_ne]

/-- Continuous extension of $x \mapsto \mathrm{binEntropy}(x^2) / (x \cdot \mathrm{binEntropy}(x))$
with endpoint value $2$ outside $(0, 1)$. -/
@[pp_nodot] noncomputable def binEntropySqDivMulRatio (x : ℝ) : ℝ :=
  if x ≤ 0 then 2 else if 1 ≤ x then 2 else binEntropy (x ^ 2) / (x * binEntropy x)

/-- Definitional expansion of `binEntropySqDivMulRatio`. -/
theorem binEntropySqDivMulRatio_def (x : ℝ) :
    binEntropySqDivMulRatio x =
      if x ≤ 0 then 2 else if 1 ≤ x then 2 else binEntropy (x ^ 2) / (x * binEntropy x) := rfl

/-- Evaluation of `binEntropySqDivMulRatio` for `x ≤ 0`. -/
theorem binEntropySqDivMulRatio_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    binEntropySqDivMulRatio x = 2 := by
  rw [binEntropySqDivMulRatio_def]
  split_ifs
  rfl

/-- Evaluation of `binEntropySqDivMulRatio` for `1 ≤ x`. -/
theorem binEntropySqDivMulRatio_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    binEntropySqDivMulRatio x = 2 := by
  rw [binEntropySqDivMulRatio_def]
  split_ifs
  · rfl
  · rfl

/-- Evaluation of `binEntropySqDivMulRatio` on `(0, 1)`. -/
theorem binEntropySqDivMulRatio_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    binEntropySqDivMulRatio x = binEntropy (x ^ 2) / (x * binEntropy x) := by
  rw [binEntropySqDivMulRatio_def]
  split_ifs with h1 h2
  · exfalso; linarith [hx.1]
  · exfalso; linarith [hx.2]
  · rfl

/-- Value of `binEntropySqDivMulRatio` at `0`. -/
@[simp, grind =]
theorem binEntropySqDivMulRatio_zero : binEntropySqDivMulRatio 0 = 2 :=
  binEntropySqDivMulRatio_of_nonpos le_rfl

/-- Value of `binEntropySqDivMulRatio` at `1`. -/
@[simp, grind =]
theorem binEntropySqDivMulRatio_one : binEntropySqDivMulRatio 1 = 2 :=
  binEntropySqDivMulRatio_of_one_le le_rfl

/-- `binEntropySqDivMulRatio` is continuous on $[(\sqrt{5} - 1) / 2, 1]$. -/
theorem continuousOn_binEntropySqDivMulRatio :
    ContinuousOn binEntropySqDivMulRatio (Icc ((sqrt 5 - 1) / 2) 1) := by
  have hφ0 : (0 : ℝ) < (sqrt 5 - 1) / 2 := by linarith [three_fifths_lt_golden]
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · have hlim : Tendsto binEntropySqDivMulRatio (𝓝[<] 1) (𝓝 2) := by
      refine tendsto_binEntropy_sq_div_mul_nhdsLT_one.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
      exact (binEntropySqDivMulRatio_of_mem_Ioo hy).symm
    exact (continuousWithinAt_Iic_of_tendsto_nhdsLT binEntropySqDivMulRatio_one hlim).mono
      Icc_subset_Iic_self
  · have hx00 : x ∈ Ioo (0 : ℝ) 1 := ⟨hφ0.trans_le hx.1, hx1⟩
    have hcont : ContinuousAt (fun y : ℝ ↦ binEntropy (y ^ 2) / (y * binEntropy y)) x := by
      refine ContinuousAt.div
        ((binEntropy_continuous.comp (continuous_pow 2)).continuousAt)
        ((continuous_id.mul binEntropy_continuous).continuousAt) ?_
      exact mul_ne_zero hx00.1.ne' (binEntropy_pos hx00.1 hx00.2).ne'
    have hev : binEntropySqDivMulRatio =ᶠ[𝓝 x]
        (fun y : ℝ ↦ binEntropy (y ^ 2) / (y * binEntropy y)) := by
      filter_upwards [Ioo_mem_nhds hx00.1 hx00.2] with y hy
      exact binEntropySqDivMulRatio_of_mem_Ioo hy
    exact (hcont.congr_of_eventuallyEq hev).continuousWithinAt

/-- `binEntropySqDivMulRatio` is strictly increasing on $[(\sqrt{5} - 1) / 2, 1]$. -/
theorem strictMonoOn_binEntropySqDivMulRatio :
    StrictMonoOn binEntropySqDivMulRatio (Icc ((sqrt 5 - 1) / 2) 1) := by
  have hφ0 : (0 : ℝ) < (sqrt 5 - 1) / 2 := by linarith [three_fifths_lt_golden]
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · have hx_lt : x < 1 := hxy
    have hx_mem : x ∈ Ico ((sqrt 5 - 1) / 2) 1 := ⟨hx.1, hx_lt⟩
    let z : ℝ := (x + 1) / 2
    have hxz : x < z := by dsimp only [z]; linarith
    have hz1 : z < 1 := by dsimp only [z]; linarith
    have hz_mem : z ∈ Ico ((sqrt 5 - 1) / 2) 1 := ⟨hx.1.trans hxz.le, hz1⟩
    have hlt_z : binEntropy (x ^ 2) / (x * binEntropy x) <
        binEntropy (z ^ 2) / (z * binEntropy z) :=
      strictMonoOn_binEntropy_sq_div_mul hx_mem hz_mem hxz
    have hle_two : binEntropy (z ^ 2) / (z * binEntropy z) ≤ 2 := by
      refine ge_of_tendsto tendsto_binEntropy_sq_div_mul_nhdsLT_one ?_
      filter_upwards [Ioo_mem_nhdsLT hz1] with w hw
      have hw_mem : w ∈ Ico ((sqrt 5 - 1) / 2) 1 :=
        ⟨hz_mem.1.trans hw.1.le, hw.2⟩
      exact (strictMonoOn_binEntropy_sq_div_mul hz_mem hw_mem hw.1).le
    rw [binEntropySqDivMulRatio_of_mem_Ioo ⟨hφ0.trans_le hx.1, hx_lt⟩,
      binEntropySqDivMulRatio_one]
    exact hlt_z.trans_le hle_two
  · have hx_mem : x ∈ Ico ((sqrt 5 - 1) / 2) 1 := ⟨hx.1, hxy.trans hy1⟩
    have hy_mem : y ∈ Ico ((sqrt 5 - 1) / 2) 1 := ⟨hy.1, hy1⟩
    rw [binEntropySqDivMulRatio_of_mem_Ioo ⟨hφ0.trans_le hx.1, hx_mem.2⟩,
      binEntropySqDivMulRatio_of_mem_Ioo ⟨hφ0.trans_le hy.1, hy1⟩]
    exact strictMonoOn_binEntropy_sq_div_mul hx_mem hy_mem hxy

/-! ### Monotonicity of $H(x^2) / H(x)$ on $[0, 1]$ -/

private noncomputable def turloughA (t : ℝ) : ℝ :=
  t * (log (1 - t) - log t) / binEntropy t

private lemma turloughA_half : turloughA 2⁻¹ = 0 := by
  rw [turloughA, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, sub_self, mul_zero, zero_div]

private lemma hasDerivAt_turloughA {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt turloughA
      ((log t * (t / (1 - t) + log (1 - t)) + log (1 - t) * (1 - log (1 - t)))
        / binEntropy t ^ 2) t := by
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have hH_ne : binEntropy t ≠ 0 := (binEntropy_pos ht0 ht.2).ne'
  have honeSub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have hlog1mt : HasDerivAt (fun s : ℝ ↦ log (1 - s)) (-(1 - t)⁻¹) t :=
    (honeSub.log ht1.ne').congr_deriv (by ring)
  have hlogt : HasDerivAt log t⁻¹ t := hasDerivAt_log ht0.ne'
  have hnum : HasDerivAt (fun s : ℝ ↦ s * (log (1 - s) - log s))
      (1 * (log (1 - t) - log t) + t * (-(1 - t)⁻¹ - t⁻¹)) t :=
    (hasDerivAt_id t).fun_mul (hlog1mt.fun_sub hlogt)
  have hden : HasDerivAt binEntropy (log (1 - t) - log t) t :=
    hasDerivAt_binEntropy ht0.ne' ht.2.ne
  have hq := hnum.fun_div hden hH_ne
  refine hq.congr_deriv ?_
  rw [binEntropy_eq_neg_mul_log t]
  field_simp [ht0.ne', ht1.ne', hH_ne]
  ring

private lemma turloughA_strictAntiOn : StrictAntiOn turloughA (Ioo (0 : ℝ) 1) := by
  have hcont : ContinuousOn turloughA (Ioo 0 1) := by
    intro t ht
    exact (hasDerivAt_turloughA ht).continuousAt.continuousWithinAt
  refine strictAntiOn_of_hasDerivWithinAt_neg
      (f' := fun t ↦ (log t * (t / (1 - t) + log (1 - t)) +
        log (1 - t) * (1 - log (1 - t))) / binEntropy t ^ 2)
      (convex_Ioo 0 1) hcont ?_ ?_
  · intro t ht
    rw [interior_Ioo] at ht
    exact (hasDerivAt_turloughA ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Ioo] at ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hlogt : log t < 0 := log_neg ht0 ht.2
    have hlog1mt : log (1 - t) < 0 := log_neg ht1 (by linarith)
    have hinv : -log (1 - t) ≤ t / (1 - t) := by
      have h := (neg_one_sub_mul_log_one_sub_bounds ⟨ht0.le, ht.2⟩).2
      have hdiv := div_le_div_of_nonneg_right h ht1.le
      have hid : (-(1 - t) * log (1 - t)) / (1 - t) = -log (1 - t) := by
        field_simp [ht1.ne']
      linarith
    have hbr : 0 ≤ t / (1 - t) + log (1 - t) := by linarith
    have hterm1 : log t * (t / (1 - t) + log (1 - t)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hlogt.le hbr
    have hterm2 : log (1 - t) * (1 - log (1 - t)) < 0 :=
      mul_neg_of_neg_of_pos hlog1mt (by linarith)
    have hnum_neg : log t * (t / (1 - t) + log (1 - t)) + log (1 - t) * (1 - log (1 - t)) < 0 :=
      by linarith
    exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos (binEntropy_pos ht0 ht.2))

private lemma turlough_deriv_pos_on_Ioo_inv_sqrt_two {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (1 / sqrt 2)) :
    0 < 2 * turloughA (x ^ 2) - turloughA x := by
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2.trans one_div_sqrt_two_lt_one
  have hx_mem : x ∈ Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
  have hx2_lt : x ^ 2 < x := by nlinarith
  have hx2_mem : x ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hx0, hx2_lt.trans hx1⟩
  have hhalf_mem : (2⁻¹ : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx2_le_half : x ^ 2 ≤ 2⁻¹ := by
    have hsq_le : x ^ 2 ≤ (1 / sqrt 2) ^ 2 := by nlinarith [hx.2]
    have h12 : (1 / sqrt 2) ^ 2 = 2⁻¹ := by
      rw [div_pow, one_pow, sq_sqrt (by norm_num), one_div]
    linarith
  have ha_ge0 : 0 ≤ turloughA (x ^ 2) := by
    rw [← turloughA_half]
    exact turloughA_strictAntiOn.antitoneOn hx2_mem hhalf_mem hx2_le_half
  have ha_gt : turloughA x < turloughA (x ^ 2) :=
    turloughA_strictAntiOn hx2_mem hx_mem hx2_lt
  linarith

private lemma strictMonoOn_binEntropy_sq_div_Ioc_inv_sqrt_two :
    StrictMonoOn (fun x : ℝ ↦ binEntropy (x ^ 2) / binEntropy x) (Ioc 0 (1 / sqrt 2)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ binEntropy (x ^ 2) / binEntropy x)
      (Ioc 0 (1 / sqrt 2)) := by
    refine ContinuousOn.div (binEntropy_continuous.comp (continuous_pow 2)).continuousOn
      binEntropy_continuous.continuousOn fun x hx ↦ ?_
    exact (binEntropy_pos hx.1 (hx.2.trans_lt one_div_sqrt_two_lt_one)).ne'
  refine strictMonoOn_of_hasDerivWithinAt_pos
      (f' := fun x ↦ (binEntropy (x ^ 2) / (x * binEntropy x)) *
        (2 * turloughA (x ^ 2) - turloughA x))
      (convex_Ioc 0 (1 / sqrt 2)) hcont ?_ ?_
  · intro x hx
    rw [interior_Ioc] at hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2.trans one_div_sqrt_two_lt_one
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
    have hx2_lt : x ^ 2 < 1 := by nlinarith
    have hH_ne : binEntropy x ≠ 0 := (binEntropy_pos hx0 hx1).ne'
    have hH2_ne : binEntropy (x ^ 2) ≠ 0 := (binEntropy_pos hx2_pos hx2_lt).ne'
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
      ((hasDerivAt_id' x).fun_pow 2).congr_deriv (by ring)
    have hf1 : HasDerivAt (fun t : ℝ ↦ binEntropy (t ^ 2))
        ((log (1 - x ^ 2) - log (x ^ 2)) * (2 * x)) x :=
      (hasDerivAt_binEntropy hx2_pos.ne' hx2_lt.ne).comp (h := fun t : ℝ ↦ t ^ 2) x hp
    have hf2 : HasDerivAt binEntropy (log (1 - x) - log x) x :=
      hasDerivAt_binEntropy hx0.ne' hx1.ne
    have hq := hf1.fun_div hf2 hH_ne
    refine (hq.congr_deriv ?_).hasDerivWithinAt
    rw [turloughA, turloughA]
    field_simp [hx0.ne', hH_ne, hH2_ne]
  · intro x hx
    rw [interior_Ioc] at hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2.trans one_div_sqrt_two_lt_one
    have hratio : 0 < binEntropy (x ^ 2) / (x * binEntropy x) :=
      div_pos (binEntropy_pos (sq_pos_of_pos hx0) (by nlinarith))
        (mul_pos hx0 (binEntropy_pos hx0 hx1))
    exact mul_pos hratio (turlough_deriv_pos_on_Ioo_inv_sqrt_two hx)

private lemma strictMonoOn_binEntropy_sq_div_Ico_golden :
    StrictMonoOn (fun x : ℝ ↦ binEntropy (x ^ 2) / binEntropy x)
      (Ico ((sqrt 5 - 1) / 2) 1) := by
  have hφ0 : (0 : ℝ) < (sqrt 5 - 1) / 2 := by linarith [three_fifths_lt_golden]
  intro x hx y hy hxy
  have hx0 : 0 < x := hφ0.trans_le hx.1
  have hy0 : 0 < y := hφ0.trans_le hy.1
  have hr_x : 0 < binEntropy (x ^ 2) / (x * binEntropy x) :=
    div_pos (binEntropy_pos (sq_pos_of_pos hx0) (by nlinarith [hx.2]))
      (mul_pos hx0 (binEntropy_pos hx0 hx.2))
  have hr_lt : binEntropy (x ^ 2) / (x * binEntropy x) <
      binEntropy (y ^ 2) / (y * binEntropy y) :=
    strictMonoOn_binEntropy_sq_div_mul hx hy hxy
  have h1 : x * (binEntropy (x ^ 2) / (x * binEntropy x)) <
      y * (binEntropy (x ^ 2) / (x * binEntropy x)) :=
    mul_lt_mul_of_pos_right hxy hr_x
  have h2 : y * (binEntropy (x ^ 2) / (x * binEntropy x)) <
      y * (binEntropy (y ^ 2) / (y * binEntropy y)) :=
    mul_lt_mul_of_pos_left hr_lt hy0
  have heqx : x * (binEntropy (x ^ 2) / (x * binEntropy x)) =
      binEntropy (x ^ 2) / binEntropy x := by
    field_simp [hx0.ne', (binEntropy_pos hx0 hx.2).ne']
  have heqy : y * (binEntropy (y ^ 2) / (y * binEntropy y)) =
      binEntropy (y ^ 2) / binEntropy y := by
    field_simp [hy0.ne', (binEntropy_pos hy0 hy.2).ne']
  linarith [h1.trans h2]

/-- For $x \in (0, 1)$, the function $x \mapsto \mathrm{binEntropy}(x^2) /
\mathrm{binEntropy}(x)$ is strictly increasing. -/
theorem strictMonoOn_binEntropy_sq_div :
    StrictMonoOn (fun x : ℝ ↦ binEntropy (x ^ 2) / binEntropy x) (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rcases le_or_gt y (1 / sqrt 2) with hy_le | hy_gt
  · exact strictMonoOn_binEntropy_sq_div_Ioc_inv_sqrt_two ⟨hx.1, hxy.le.trans hy_le⟩
      ⟨hy.1, hy_le⟩ hxy
  · rcases le_or_gt ((sqrt 5 - 1) / 2) x with hx_ge | hx_lt
    · exact strictMonoOn_binEntropy_sq_div_Ico_golden ⟨hx_ge, hx.2⟩ ⟨hx_ge.trans hxy.le, hy.2⟩
        hxy
    · have hφ_pos : 0 < (sqrt 5 - 1) / 2 := by linarith [three_fifths_lt_golden]
      have hφ_mem1 : (sqrt 5 - 1) / 2 ∈ Ioc 0 (1 / sqrt 2) :=
        ⟨hφ_pos, golden_lt_one_div_sqrt_two.le⟩
      have hφ_mem2 : (sqrt 5 - 1) / 2 ∈ Ico ((sqrt 5 - 1) / 2) 1 :=
        ⟨le_rfl, golden_lt_one_div_sqrt_two.trans one_div_sqrt_two_lt_one⟩
      have h1 := strictMonoOn_binEntropy_sq_div_Ioc_inv_sqrt_two
        ⟨hx.1, hx_lt.le.trans golden_lt_one_div_sqrt_two.le⟩ hφ_mem1 hx_lt
      have h2 := strictMonoOn_binEntropy_sq_div_Ico_golden hφ_mem2
        ⟨golden_lt_one_div_sqrt_two.le.trans hy_gt.le, hy.2⟩
        (golden_lt_one_div_sqrt_two.trans hy_gt)
      exact h1.trans h2

/-- As $x \to 0^+$, $\mathrm{binEntropy}(x^2) / \mathrm{binEntropy}(x) \to 0$. -/
theorem tendsto_binEntropy_sq_div_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ binEntropy (x ^ 2) / binEntropy x) (𝓝[>] 0) (𝓝 0) := by
  let scale : ℝ → ℝ := fun x ↦ x * (-log x)
  have hneg_log_top : Tendsto (fun x : ℝ ↦ -log x) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have hinv_log : Tendsto (fun x : ℝ ↦ (-log x)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hneg_log_top
  have hmem : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hnum : Tendsto (fun x : ℝ ↦ binEntropy (x ^ 2) / scale x) (𝓝[>] 0) (𝓝 0) := by
    have herr : Tendsto (fun x : ℝ ↦ (-(1 - x ^ 2) * log (1 - x ^ 2)) / scale x)
        (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hinv_log
      · filter_upwards [hmem] with x hx
        have hx2 : x ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨sq_nonneg x, by nlinarith [hx.1, hx.2]⟩
        have hb := (neg_one_sub_mul_log_one_sub_bounds hx2).1
        have h1 : 0 < x := hx.1
        have h2 : 0 < -log x := neg_pos.mpr (log_neg hx.1 hx.2)
        exact div_nonneg hb (mul_pos h1 h2).le
      · filter_upwards [hmem] with x hx
        have hx2 : x ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨sq_nonneg x, by nlinarith [hx.1, hx.2]⟩
        have hb := (neg_one_sub_mul_log_one_sub_bounds hx2).2
        have h1 : 0 < x := hx.1
        have h2 : 0 < -log x := neg_pos.mpr (log_neg hx.1 hx.2)
        have hscale_pos : 0 < scale x := mul_pos h1 h2
        have hle1 : -(1 - x ^ 2) * log (1 - x ^ 2) ≤ x := by nlinarith [hx.1, hx.2]
        have hdiv := div_le_div_of_nonneg_right hle1 hscale_pos.le
        have hid : x / scale x = (-log x)⁻¹ := by
          simp only [scale]
          field_simp [h1.ne', h2.ne']
        linarith
    have h2x : Tendsto (fun x : ℝ ↦ 2 * x) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using hid.const_mul 2
    have hsum : Tendsto (fun x : ℝ ↦ 2 * x +
        (-(1 - x ^ 2) * log (1 - x ^ 2)) / scale x) (𝓝[>] 0) (𝓝 0) := by
      simpa using h2x.add herr
    refine hsum.congr' ?_
    filter_upwards [hmem] with x hx
    have h1 : 0 < x := hx.1
    have h2 : 0 < -log x := neg_pos.mpr (log_neg hx.1 hx.2)
    have hlog_ne : log x ≠ 0 := neg_ne_zero.mp h2.ne'
    rw [binEntropy_eq_neg_mul_log (x ^ 2), log_pow, Nat.cast_ofNat]
    simp only [scale]
    field_simp [h1.ne', hlog_ne]
    ring
  have hden : Tendsto (fun x : ℝ ↦ binEntropy x / scale x) (𝓝[>] 0) (𝓝 1) := by
    have herr : Tendsto (fun x : ℝ ↦ (-(1 - x) * log (1 - x)) / scale x) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hinv_log
      · filter_upwards [hmem] with x hx
        have hb := (neg_one_sub_mul_log_one_sub_bounds ⟨hx.1.le, hx.2⟩).1
        have h2 : 0 < -log x := neg_pos.mpr (log_neg hx.1 hx.2)
        exact div_nonneg hb (mul_pos hx.1 h2).le
      · filter_upwards [hmem] with x hx
        have hb := (neg_one_sub_mul_log_one_sub_bounds ⟨hx.1.le, hx.2⟩).2
        have h2 : 0 < -log x := neg_pos.mpr (log_neg hx.1 hx.2)
        have hscale_pos : 0 < scale x := mul_pos hx.1 h2
        have hdiv := div_le_div_of_nonneg_right hb hscale_pos.le
        have hid : x / scale x = (-log x)⁻¹ := by
          simp only [scale]
          field_simp [hx.1.ne', h2.ne']
        linarith
    have hsum : Tendsto (fun x : ℝ ↦ 1 + (-(1 - x) * log (1 - x)) / scale x)
        (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add herr
    refine hsum.congr' ?_
    filter_upwards [hmem] with x hx
    have h2 : 0 < -log x := neg_pos.mpr (log_neg hx.1 hx.2)
    have hlog_ne : log x ≠ 0 := neg_ne_zero.mp h2.ne'
    rw [binEntropy_eq_neg_mul_log x]
    simp only [scale]
    field_simp [hx.1.ne', hlog_ne]
    ring
  have hquot : Tendsto (fun x : ℝ ↦ (binEntropy (x ^ 2) / scale x) / (binEntropy x / scale x))
      (𝓝[>] 0) (𝓝 0) := by
    have hq := (hnum.div hden one_ne_zero).congr fun x ↦ Pi.div_apply _ _ x
    rwa [zero_div] at hq
  refine hquot.congr' ?_
  filter_upwards [hmem] with x hx
  have h2 : 0 < -log x := neg_pos.mpr (log_neg hx.1 hx.2)
  have hscale_ne : scale x ≠ 0 := mul_ne_zero hx.1.ne' h2.ne'
  field_simp [hscale_ne]

/-- As $x \to 1^-$, $\mathrm{binEntropy}(x^2) / \mathrm{binEntropy}(x) \to 2$. -/
theorem tendsto_binEntropy_sq_div_nhdsLT_one :
    Tendsto (fun x : ℝ ↦ binEntropy (x ^ 2) / binEntropy x) (𝓝[<] 1) (𝓝 2) := by
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hprod : Tendsto (fun x : ℝ ↦ x * (binEntropy (x ^ 2) / (x * binEntropy x)))
      (𝓝[<] 1) (𝓝 2) := by
    simpa using hid.mul tendsto_binEntropy_sq_div_mul_nhdsLT_one
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  have hH_ne : binEntropy x ≠ 0 := (binEntropy_pos hx.1 hx.2).ne'
  field_simp [hx.1.ne', hH_ne]

/-- Continuous extension of $x \mapsto \mathrm{binEntropy}(x^2) / \mathrm{binEntropy}(x)$
with endpoint values $0$ for $x \le 0$ and $2$ for $1 \le x$. -/
@[pp_nodot] noncomputable def binEntropySqRatio (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if 1 ≤ x then 2 else binEntropy (x ^ 2) / binEntropy x

/-- Definitional expansion of `binEntropySqRatio`. -/
theorem binEntropySqRatio_def (x : ℝ) :
    binEntropySqRatio x =
      if x ≤ 0 then 0 else if 1 ≤ x then 2 else binEntropy (x ^ 2) / binEntropy x := rfl

/-- Evaluation of `binEntropySqRatio` for `x ≤ 0`. -/
theorem binEntropySqRatio_of_nonpos {x : ℝ} (hx : x ≤ 0) : binEntropySqRatio x = 0 := by
  rw [binEntropySqRatio_def]
  split_ifs
  rfl

/-- Evaluation of `binEntropySqRatio` for `1 ≤ x`. -/
theorem binEntropySqRatio_of_one_le {x : ℝ} (hx : 1 ≤ x) : binEntropySqRatio x = 2 := by
  rw [binEntropySqRatio_def]
  split_ifs
  · exfalso; linarith
  · rfl

/-- Evaluation of `binEntropySqRatio` on `(0, 1)`. -/
theorem binEntropySqRatio_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    binEntropySqRatio x = binEntropy (x ^ 2) / binEntropy x := by
  rw [binEntropySqRatio_def]
  split_ifs with h1 h2
  · exfalso; linarith [hx.1]
  · exfalso; linarith [hx.2]
  · rfl

/-- Value of `binEntropySqRatio` at `0`. -/
@[simp, grind =]
theorem binEntropySqRatio_zero : binEntropySqRatio 0 = 0 :=
  binEntropySqRatio_of_nonpos le_rfl

/-- Value of `binEntropySqRatio` at `1`. -/
@[simp, grind =]
theorem binEntropySqRatio_one : binEntropySqRatio 1 = 2 :=
  binEntropySqRatio_of_one_le le_rfl

/-- `binEntropySqRatio` is continuous on $[0, 1]$. -/
theorem continuousOn_binEntropySqRatio :
    ContinuousOn binEntropySqRatio (Icc (0 : ℝ) 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · have hlim : Tendsto binEntropySqRatio (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_binEntropy_sq_div_nhdsGT_zero.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
      exact (binEntropySqRatio_of_mem_Ioo hy).symm
    exact (continuousWithinAt_Ici_of_tendsto_nhdsGT binEntropySqRatio_zero hlim).mono
      Icc_subset_Ici_self
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · have hlim : Tendsto binEntropySqRatio (𝓝[<] 1) (𝓝 2) := by
        refine tendsto_binEntropy_sq_div_nhdsLT_one.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
        exact (binEntropySqRatio_of_mem_Ioo hy).symm
      exact (continuousWithinAt_Iic_of_tendsto_nhdsLT binEntropySqRatio_one hlim).mono
        Icc_subset_Iic_self
    · have hcont : ContinuousAt (fun y : ℝ ↦ binEntropy (y ^ 2) / binEntropy y) x := by
        refine ContinuousAt.div
          ((binEntropy_continuous.comp (continuous_pow 2)).continuousAt)
          binEntropy_continuous.continuousAt ?_
        exact (binEntropy_pos hx0 hx1).ne'
      have hev : binEntropySqRatio =ᶠ[𝓝 x]
          (fun y : ℝ ↦ binEntropy (y ^ 2) / binEntropy y) := by
        filter_upwards [Ioo_mem_nhds hx0 hx1] with y hy
        exact binEntropySqRatio_of_mem_Ioo hy
      exact (hcont.congr_of_eventuallyEq hev).continuousWithinAt

/-- `binEntropySqRatio` is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_binEntropySqRatio :
    StrictMonoOn binEntropySqRatio (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · simp
    · have hy_mem : y ∈ Ioo (0 : ℝ) 1 := ⟨hxy, hy1⟩
      let z : ℝ := y / 2
      have h0z : 0 < z := by dsimp only [z]; linarith
      have hzy : z < y := by dsimp only [z]; linarith
      have hz_mem : z ∈ Ioo (0 : ℝ) 1 := ⟨h0z, hzy.trans hy1⟩
      have h0_le_z : 0 ≤ binEntropy (z ^ 2) / binEntropy z := by
        refine le_of_tendsto tendsto_binEntropy_sq_div_nhdsGT_zero ?_
        filter_upwards [Ioo_mem_nhdsGT h0z] with w hw
        have hw_mem : w ∈ Ioo (0 : ℝ) 1 := ⟨hw.1, hw.2.trans hz_mem.2⟩
        exact (strictMonoOn_binEntropy_sq_div hw_mem hz_mem hw.2).le
      have hz_lt_y : binEntropy (z ^ 2) / binEntropy z < binEntropy (y ^ 2) / binEntropy y :=
        strictMonoOn_binEntropy_sq_div hz_mem hy_mem hzy
      rw [binEntropySqRatio_zero, binEntropySqRatio_of_mem_Ioo hy_mem]
      exact h0_le_z.trans_lt hz_lt_y
  · rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · have hx_mem : x ∈ Ioo (0 : ℝ) 1 := ⟨hx0, hxy⟩
      let z : ℝ := (x + 1) / 2
      have hxz : x < z := by dsimp only [z]; linarith
      have hz1 : z < 1 := by dsimp only [z]; linarith
      have hz_mem : z ∈ Ioo (0 : ℝ) 1 := ⟨hx0.trans hxz, hz1⟩
      have hx_lt_z : binEntropy (x ^ 2) / binEntropy x < binEntropy (z ^ 2) / binEntropy z :=
        strictMonoOn_binEntropy_sq_div hx_mem hz_mem hxz
      have hz_le_two : binEntropy (z ^ 2) / binEntropy z ≤ 2 := by
        refine ge_of_tendsto tendsto_binEntropy_sq_div_nhdsLT_one ?_
        filter_upwards [Ioo_mem_nhdsLT hz1] with w hw
        have hw_mem : w ∈ Ioo (0 : ℝ) 1 := ⟨hz_mem.1.trans hw.1, hw.2⟩
        exact (strictMonoOn_binEntropy_sq_div hz_mem hw_mem hw.1).le
      rw [binEntropySqRatio_of_mem_Ioo hx_mem, binEntropySqRatio_one]
      exact hx_lt_z.trans_le hz_le_two
    · have hx_mem : x ∈ Ioo (0 : ℝ) 1 := ⟨hx0, hxy.trans hy1⟩
      have hy_mem : y ∈ Ioo (0 : ℝ) 1 := ⟨hx0.trans hxy, hy1⟩
      rw [binEntropySqRatio_of_mem_Ioo hx_mem, binEntropySqRatio_of_mem_Ioo hy_mem]
      exact strictMonoOn_binEntropy_sq_div hx_mem hy_mem hxy

end Papers.arxiv_2211_13139
