module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katsuaki Morisawa, Takiko Sasaki, Hiroyuki
   Takamura, "The combined effect in one space dimension beyond the general theory for nonlinear
   wave equations", arXiv:2205.07198, https://arxiv.org/abs/2205.07198, DOI:
   https://doi.org/10.3934/cpaa.2023040. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07198.LowerBoundNonZeroContraction

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Lower Bound for the Lifespan with Non-Zero Initial Velocity Mass

Proves Theorem `thm:lower-bound_non-zero` (Section 3 of `arXiv:2205.07198v4`): for `A, B > 0`,
`p, q > 1`, `R ≥ 1`, and compactly supported `(f, g) ∈ C^2(ℝ) × C^1(ℝ)` with
`supp f, supp g ⊆ [-R, R]`, there exist `ε₁ > 0` and `c > 0` independent of `ε` such that a
classical `C^2(ℝ × [0, T])` solution of `u_{tt} - u_{xx} = A |u_t|^p + B |u|^q` with initial data
`(ε f, ε g)` exists whenever `0 < ε ≤ ε₁` and `0 < T` satisfies `T ≤ c ε^{-(p-1)}` (for
`p ≤ (q + 1)/2`) or `T ≤ c ε^{-(q-1)/2}` (for `(q + 1)/2 < p`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_07198.thm_lower_bound_non_zero`: Theorem `thm:lower-bound_non-zero`.

## Source correspondence

- Theorem `thm:lower-bound_non-zero` (lines 394–416) and Section 3 (lines 671–998) in
  `MST_arXiv3.tex` (`arXiv:2205.07198v4`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_07198

open MeasureTheory Set

public section

private lemma tendsto_geomTsumLim_pointwise {F : ℕ → ℝ × ℝ → ℝ} {T K r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hdiff : ∀ j x t, t ∈ Icc (0 : ℝ) T → |F (j + 1) (x, t) - F j (x, t)| ≤ K * r ^ j)
    {x t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Filter.Tendsto (fun n ↦ F n (x, t)) Filter.atTop (nhds (geomTsumLim F T (x, t))) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let B : ℝ := max 1 (K / (1 - r))
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hev := (Metric.tendsto_nhds.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1))
    (δ / B) (div_pos hδ hB)
  filter_upwards [hev] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr0 n)] at hn
  rw [Real.dist_eq]
  calc |F n (x, t) - geomTsumLim F T (x, t)|
      ≤ (K / (1 - r)) * r ^ n := abs_sub_geomTsumLim_le hr0 hr1 hdiff n ht
    _ ≤ B * r ^ n := mul_le_mul_of_nonneg_right (le_max_right 1 _) (pow_nonneg hr0 n)
    _ < B * (δ / B) := mul_lt_mul_of_pos_left hn hB
    _ = δ := mul_div_cancel₀ δ (ne_of_gt hB)

private lemma nonZero_limit_isSol {A B p q R T ε M B_pt r₀ : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R) (hT : 0 < T) (hε : 0 < ε)
    (hM : 1 ≤ M) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hr₀0 : 0 ≤ r₀) (hr₀1 : r₀ < 1) (hB_pt : 0 ≤ B_pt)
    (h_norms : ∀ j, normOne T (uSeq A B p q f g ε j) ≤ 3 * M * ε ∧
      normTwo R T (wSeq A B p q f g ε j) ≤ 3 * M * ε ∧
      normOne T (uxSeq A B p q f g ε j) ≤ 3 * M * ε ∧
      normTwo R T (wxSeq A B p q f g ε j) ≤ 3 * M * ε)
    (hu_d : ∀ j x t, t ∈ Icc (0 : ℝ) T →
      |uSeq A B p q f g ε (j + 1) (x, t) - uSeq A B p q f g ε j (x, t)| ≤ B_pt * r₀ ^ j)
    (hw_d : ∀ j x t, t ∈ Icc (0 : ℝ) T →
      |wSeq A B p q f g ε (j + 1) (x, t) - wSeq A B p q f g ε j (x, t)| ≤ B_pt * r₀ ^ j)
    (hux_d : ∀ j x t, t ∈ Icc (0 : ℝ) T →
      |uxSeq A B p q f g ε (j + 1) (x, t) - uxSeq A B p q f g ε j (x, t)| ≤ B_pt * r₀ ^ j)
    (hwx_d : ∀ j x t, t ∈ Icc (0 : ℝ) T →
      |wxSeq A B p q f g ε (j + 1) (x, t) - wxSeq A B p q f g ε j (x, t)| ≤ B_pt * r₀ ^ j)
    (hsupp : HasInitialSupport f g R) :
    ∃ u : ℝ × ℝ → ℝ, IsClassicalWaveSol A B p q f g ε T u := by
  let u := geomTsumLim (uSeq A B p q f g ε) T
  let w := geomTsumLim (wSeq A B p q f g ε) T
  let ux := geomTsumLim (uxSeq A B p q f g ε) T
  let wx := geomTsumLim (wxSeq A B p q f g ε) T
  have hu_c : Continuous u := continuous_geomTsumLim (le_of_lt hT)
    (fun j ↦ (continuous_picardSeqs hp hq hf hg j).1) hr₀0 hr₀1 hu_d
  have hw_c : Continuous w := continuous_geomTsumLim (le_of_lt hT)
    (fun j ↦ (continuous_picardSeqs hp hq hf hg j).2.1) hr₀0 hr₀1 hw_d
  have hux_c : Continuous ux := continuous_geomTsumLim (le_of_lt hT)
    (fun j ↦ (continuous_picardSeqs hp hq hf hg j).2.2.1) hr₀0 hr₀1 hux_d
  have hwx_c : Continuous wx := continuous_geomTsumLim (le_of_lt hT)
    (fun j ↦ (continuous_picardSeqs hp hq hf hg j).2.2.2) hr₀0 hr₀1 hwx_d
  have hux_deriv : ∀ x t, t ∈ Icc (0 : ℝ) T → HasDerivAt (fun y ↦ u (y, t)) (ux (x, t)) x :=
    fun x t ht ↦ hasDerivAt_of_tendsto_uniform
      (hux_c.comp (continuous_id.prodMk continuous_const))
      (fun n ↦ (continuous_picardSeqs hp hq hf hg n).2.2.1.comp
        (continuous_id.prodMk continuous_const))
      (fun n y ↦ (hasDerivAt_picardSeqs_x hp hq hf hg n).1 y t)
      (fun y ↦ tendsto_geomTsumLim_pointwise hr₀0 hr₀1 hu_d ht)
      (fun y ↦ tendstoUniformlyOn_geomTsumLim hr₀0 hr₀1 hux_d ht y) x
  have hwx_deriv : ∀ x t, t ∈ Icc (0 : ℝ) T → HasDerivAt (fun y ↦ w (y, t)) (wx (x, t)) x :=
    fun x t ht ↦ hasDerivAt_of_tendsto_uniform
      (hwx_c.comp (continuous_id.prodMk continuous_const))
      (fun n ↦ (continuous_picardSeqs hp hq hf hg n).2.2.2.comp
        (continuous_id.prodMk continuous_const))
      (fun n y ↦ (hasDerivAt_picardSeqs_x hp hq hf hg n).2 y t)
      (fun y ↦ tendsto_geomTsumLim_pointwise hr₀0 hr₀1 hw_d ht)
      (fun y ↦ tendstoUniformlyOn_geomTsumLim hr₀0 hr₀1 hwx_d ht y) x
  have hu_pt : ∀ j y s, s ∈ Icc (0 : ℝ) T → |uSeq A B p q f g ε j (y, s)| ≤ 3 * M * ε :=
    fun j y s hs ↦ le_trans (abs_le_normOne (continuous_picardSeqs hp hq hf hg j).1.continuousOn
      (picardSeqs_inLightConeOn hp hq (by linarith) hsupp j).1 hs) (h_norms j).1
  have hw_pt : ∀ j y s, s ∈ Icc (0 : ℝ) T → |wSeq A B p q f g ε j (y, s)| ≤ 3 * M * ε := by
    intro j y s hs
    have h1 := abs_le_inv_mul_normTwo (by linarith : 0 < R)
      (continuous_picardSeqs (A := A) (B := B) (ε := ε) hp hq hf hg j).2.1.continuousOn
      (picardSeqs_inLightConeOn (A := A) (B := B) (T := T) (ε := ε) hp hq (by linarith) hsupp j).2.1
      hs (x := y)
    have hR_inv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
    calc |wSeq A B p q f g ε j (y, s)|
        ≤ R⁻¹ * normTwo R T (wSeq A B p q f g ε j) := h1
      _ ≤ 1 * (3 * M * ε) := mul_le_mul hR_inv (h_norms j).2.1
          (normTwo_nonneg (by linarith) (le_of_lt hT)
            (continuous_picardSeqs (A := A) (B := B) (ε := ε) hp hq hf hg j).2.1.continuousOn
            (picardSeqs_inLightConeOn (A := A) (B := B) (T := T) (ε := ε) hp hq
              (by linarith) hsupp j).2.1) zero_le_one
      _ = 3 * M * ε := one_mul _
  have hu_lim_pt : ∀ y s, s ∈ Icc (0 : ℝ) T → |u (y, s)| ≤ 3 * M * ε := fun y s hs ↦
    le_of_tendsto (tendsto_geomTsumLim_pointwise hr₀0 hr₀1 hu_d hs).abs
      (Filter.Eventually.of_forall fun j ↦ hu_pt j y s hs)
  have hw_lim_pt : ∀ y s, s ∈ Icc (0 : ℝ) T → |w (y, s)| ≤ 3 * M * ε := fun y s hs ↦
    le_of_tendsto (tendsto_geomTsumLim_pointwise hr₀0 hr₀1 hw_d hs).abs
      (Filter.Eventually.of_forall fun j ↦ hw_pt j y s hs)
  let srcLim : ℝ × ℝ → ℝ := fun r ↦ A * |w r| ^ p + B * |u r| ^ q
  have hsrcLim_c : Continuous srcLim := (continuous_const.mul (hw_c.abs.rpow_const fun _ ↦
    Or.inr (by linarith))).add (continuous_const.mul (hu_c.abs.rpow_const fun _ ↦
    Or.inr (by linarith)))
  let C_err : ℝ := (2 * A * p * (3 * M * ε) ^ (p - 1) +
    2 * B * q * (3 * M * ε) ^ (q - 1)) * (B_pt / (1 - r₀))
  have hC_err_nn : 0 ≤ C_err := mul_nonneg (by positivity) (div_nonneg hB_pt (by linarith))
  have hsrc_diff : ∀ N y s, s ∈ Icc (0 : ℝ) T →
      |(A * |wSeq A B p q f g ε N (y, s)| ^ p + B * |uSeq A B p q f g ε N (y, s)| ^ q) -
        srcLim (y, s)| ≤ C_err * r₀ ^ N := by
    intro N y s hs
    have hw_err := abs_sub_geomTsumLim_le hr₀0 hr₀1 hw_d N hs (x := y)
    have hu_err := abs_sub_geomTsumLim_le hr₀0 hr₀1 hu_d N hs (x := y)
    have hwp := abs_rpow_sub_abs_rpow_le hp (wSeq A B p q f g ε N (y, s)) (w (y, s))
    have huq := abs_rpow_sub_abs_rpow_le hq (uSeq A B p q f g ε N (y, s)) (u (y, s))
    have hwp1 : |wSeq A B p q f g ε N (y, s)| ^ (p - 1) ≤ (3 * M * ε) ^ (p - 1) :=
      Real.rpow_le_rpow (abs_nonneg _) (hw_pt N y s hs) (by linarith)
    have hwp2 : |w (y, s)| ^ (p - 1) ≤ (3 * M * ε) ^ (p - 1) :=
      Real.rpow_le_rpow (abs_nonneg _) (hw_lim_pt y s hs) (by linarith)
    have huq1 : |uSeq A B p q f g ε N (y, s)| ^ (q - 1) ≤ (3 * M * ε) ^ (q - 1) :=
      Real.rpow_le_rpow (abs_nonneg _) (hu_pt N y s hs) (by linarith)
    have huq2 : |u (y, s)| ^ (q - 1) ≤ (3 * M * ε) ^ (q - 1) :=
      Real.rpow_le_rpow (abs_nonneg _) (hu_lim_pt y s hs) (by linarith)
    have hsplit : (A * |wSeq A B p q f g ε N (y, s)| ^ p +
        B * |uSeq A B p q f g ε N (y, s)| ^ q) - srcLim (y, s) =
        A * (|wSeq A B p q f g ε N (y, s)| ^ p - |w (y, s)| ^ p) +
        B * (|uSeq A B p q f g ε N (y, s)| ^ q - |u (y, s)| ^ q) := by
      dsimp only [srcLim]; ring
    rw [hsplit]
    calc |A * (|wSeq A B p q f g ε N (y, s)| ^ p - |w (y, s)| ^ p) +
          B * (|uSeq A B p q f g ε N (y, s)| ^ q - |u (y, s)| ^ q)|
        ≤ A * |(|wSeq A B p q f g ε N (y, s)| ^ p - |w (y, s)| ^ p)| +
          B * |(|uSeq A B p q f g ε N (y, s)| ^ q - |u (y, s)| ^ q)| := by
          refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_pos hA]
          · rw [abs_mul, abs_of_pos hB]
      _ ≤ A * (p * (2 * (3 * M * ε) ^ (p - 1)) * (B_pt / (1 - r₀) * r₀ ^ N)) +
          B * (q * (2 * (3 * M * ε) ^ (q - 1)) * (B_pt / (1 - r₀) * r₀ ^ N)) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_trans hwp (mul_le_mul
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hw_err
            (abs_nonneg _) (by positivity))) (le_of_lt hA))
            (mul_le_mul_of_nonneg_left (le_trans huq (mul_le_mul
              (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hu_err
              (abs_nonneg _) (by positivity))) (le_of_lt hB))
      _ = C_err * r₀ ^ N := by dsimp only [C_err]; ring
  have hsol_int : IsIntegralWaveSol A B p q f g ε T u w := by
    refine isIntegralWaveSol_iff.mpr ⟨hu_c.continuousOn, hw_c.continuousOn, fun x t ht ↦ ?_,
      fun x t ht ↦ ?_⟩
    · have hlim_lhs : Filter.Tendsto (fun N ↦ uSeq A B p q f g ε (N + 1) (x, t)) Filter.atTop
          (nhds (u (x, t))) :=
        (Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_geomTsumLim_pointwise hr₀0 hr₀1 hu_d ht)
      have hlim_op : Filter.Tendsto (fun N ↦ duhamelOp
          (fun z ↦ A * |wSeq A B p q f g ε N z| ^ p + B * |uSeq A B p q f g ε N z| ^ q) x t)
          Filter.atTop (nhds (duhamelOp srcLim x t)) := by
        rw [Metric.tendsto_nhds]; intro δ hδ
        have h0 : Filter.Tendsto (fun N ↦ t ^ 2 * (C_err * r₀ ^ N)) Filter.atTop (nhds 0) := by
          simpa only [mul_zero] using Filter.Tendsto.const_mul (t ^ 2)
            ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀0 hr₀1).const_mul C_err)
        filter_upwards [(Metric.tendsto_nhds.mp h0) δ hδ] with N hN
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN
        have hsrcN_c : Continuous (fun z ↦ A * |wSeq A B p q f g ε N z| ^ p +
            B * |uSeq A B p q f g ε N z| ^ q) :=
          (continuous_const.mul ((continuous_picardSeqs hp hq hf hg N).2.1.abs.rpow_const
            fun _ ↦ Or.inr (by linarith))).add (continuous_const.mul
            ((continuous_picardSeqs hp hq hf hg N).1.abs.rpow_const fun _ ↦
              Or.inr (by linarith)))
        rw [Real.dist_eq, ← duhamelOp_sub hsrcN_c hsrcLim_c]
        refine lt_of_le_of_lt (abs_duhamelOp_le_sq_mul (hsrcN_c.sub hsrcLim_c) ht.1
          (mul_nonneg hC_err_nn (pow_nonneg hr₀0 N)) fun y s hs ↦
          hsrc_diff N y s ⟨hs.1, le_trans hs.2 ht.2⟩) hN
      have hlim_rhs : Filter.Tendsto (fun N ↦ uSeq A B p q f g ε (N + 1) (x, t)) Filter.atTop
          (nhds (ε * freeWave f g x t + duhamelOp srcLim x t)) := by
        have heq : (fun N ↦ uSeq A B p q f g ε (N + 1) (x, t)) = fun N ↦ ε * freeWave f g x t +
            duhamelOp (fun z ↦ A * |wSeq A B p q f g ε N z| ^ p +
              B * |uSeq A B p q f g ε N z| ^ q) x t := by
          ext N; exact uSeq_succ A B p q f g ε N (x, t)
        rw [heq]; exact tendsto_const_nhds.add hlim_op
      exact tendsto_nhds_unique hlim_lhs hlim_rhs
    · have hlim_lhs : Filter.Tendsto (fun N ↦ wSeq A B p q f g ε (N + 1) (x, t)) Filter.atTop
          (nhds (w (x, t))) :=
        (Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_geomTsumLim_pointwise hr₀0 hr₀1 hw_d ht)
      have hlim_dt : Filter.Tendsto (fun N ↦ duhamelDt
          (fun z ↦ A * |wSeq A B p q f g ε N z| ^ p + B * |uSeq A B p q f g ε N z| ^ q) x t)
          Filter.atTop (nhds (duhamelDt srcLim x t)) := by
        rw [Metric.tendsto_nhds]; intro δ hδ
        have h0 : Filter.Tendsto (fun N ↦ t * (C_err * r₀ ^ N)) Filter.atTop (nhds 0) := by
          simpa only [mul_zero] using Filter.Tendsto.const_mul t
            ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀0 hr₀1).const_mul C_err)
        filter_upwards [(Metric.tendsto_nhds.mp h0) δ hδ] with N hN
        have ht1 : 0 ≤ t := ht.1
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN
        have hsrcN_c : Continuous (fun z ↦ A * |wSeq A B p q f g ε N z| ^ p +
            B * |uSeq A B p q f g ε N z| ^ q) :=
          (continuous_const.mul ((continuous_picardSeqs hp hq hf hg N).2.1.abs.rpow_const
            fun _ ↦ Or.inr (by linarith))).add (continuous_const.mul
            ((continuous_picardSeqs hp hq hf hg N).1.abs.rpow_const fun _ ↦
              Or.inr (by linarith)))
        rw [Real.dist_eq, ← duhamelDt_sub hsrcN_c hsrcLim_c]
        refine lt_of_le_of_lt (abs_duhamelDt_le_mul (hsrcN_c.sub hsrcLim_c) ht.1
          fun y s hs ↦ hsrc_diff N y s ⟨hs.1, le_trans hs.2 ht.2⟩) hN
      have hlim_rhs : Filter.Tendsto (fun N ↦ wSeq A B p q f g ε (N + 1) (x, t)) Filter.atTop
          (nhds (ε * freeWaveDt f g x t + duhamelDt srcLim x t)) := by
        have heq : (fun N ↦ wSeq A B p q f g ε (N + 1) (x, t)) = fun N ↦ ε * freeWaveDt f g x t +
            duhamelDt (fun z ↦ A * |wSeq A B p q f g ε N z| ^ p +
              B * |uSeq A B p q f g ε N z| ^ q) x t := by
          ext N; exact wSeq_succ A B p q f g ε N (x, t)
        rw [heq]; exact tendsto_const_nhds.add hlim_dt
      exact tendsto_nhds_unique hlim_lhs hlim_rhs
  exact ⟨u, (prop_system hp hq hT hf hg (isC1IntegralWaveSol_of_spatial_partials hp hq hT hf hg
    hsol_int hux_c.continuousOn hwx_c.continuousOn hux_deriv hwx_deriv)).2⟩

/-! ### Main Theorem (`thm:lower-bound_non-zero`) -/

/-- **Theorem `thm:lower-bound_non-zero`** (Section 3 of `arXiv:2205.07198v4`):
For `A, B > 0`, `p, q > 1`, `R ≥ 1`, and compactly supported `(f, g) ∈ C^2(ℝ) × C^1(ℝ)` with
`supp f, supp g ⊆ [-R, R]`, there exist `ε₁ > 0` and `c > 0` independent of `ε` such that for
every `0 < ε ≤ ε₁` and `0 < T` satisfying
`T ≤ c ε^{-(p-1)}` (when `p ≤ (q + 1)/2`) or `T ≤ c ε^{-(q-1)/2}` (when `(q + 1)/2 < p`),
there exists a classical `C^2(ℝ × [0, T])` solution `u` of `u_{tt} - u_{xx} = A|u_t|^p + B|u|^q`
with initial data `(ε f, ε g)`. Note that the lower-bound existence argument in Section 3 holds
unconditionally without requiring `\int_{\mathbb{R}} g(x)\,dx ≠ 0`. -/
theorem thm_lower_bound_non_zero {A B p q R : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (hsupp : HasInitialSupport f g R) :
    ∃ ε₁ > 0, ∃ c > 0, ∀ {ε T : ℝ},
      0 < ε → ε ≤ ε₁ → 0 < T →
      T ≤ (if p ≤ (q + 1) / 2 then c * ε ^ (-(p - 1)) else c * ε ^ (-((q - 1) / 2))) →
      ∃ u : ℝ × ℝ → ℝ, IsClassicalWaveSol A B p q f g ε T u := by
  have hRpos : 0 < R := by linarith
  obtain ⟨C₁, hC₁_pos, h₁⟩ := duhamelOp_normOne_le_normTwoPow (p := p) hp hR
  obtain ⟨C₂, hC₂_pos, h₂⟩ := duhamelOp_normOne_le_normOne hR
  obtain ⟨C₃, hC₃_pos, h₃⟩ := duhamelDt_normTwo_le_normTwoPow (p := p) hp hR
  obtain ⟨C₄, hC₄_pos, h₄⟩ := duhamelDt_normTwo_le_normOne hR
  obtain ⟨C₅, hC₅_pos, h₅⟩ := duhamelDt_normOne_le_normTwoPow (p := p) hp hR
  obtain ⟨C₆, hC₆_pos, h₆⟩ := duhamelDt_normOne_le_normOne hR
  let C : ℝ := max (max C₁ C₂) (max C₃ (max C₄ (max C₅ C₆)))
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  have hC₁_le : C₁ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC₂_le : C₂ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC₃_le : C₃ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC₄_le : C₄ ≤ C :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC₅_le : C₅ ≤ C :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hC₆_le : C₆ ≤ C :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  let M : ℝ := nonZeroDataBound R f g
  have hM : 1 ≤ M := one_le_nonZeroDataBound (by linarith) f g
  let C₀ : ℝ := max 1 (max (8 * p * A * C * (3 : ℝ) ^ (p - 1) * M ^ (p - 1))
    (8 * q * B * C * (3 : ℝ) ^ (q - 1) * M ^ (q - 1)))
  have hC₀ : 1 ≤ C₀ := le_max_left _ _
  obtain ⟨ε₁, hε₁, c, hc, hscale⟩ := nonZero_time_scaling hp hq hR hC₀
  refine ⟨ε₁, hε₁, c, hc, fun {ε T} hε _ hT hT_le ↦ ?_⟩
  rename_i hε_le
  obtain ⟨hP_bd, hQ_bd⟩ := hscale hε hε_le hT hT_le
  have hbd_p : 8 * p * A * C * (3 : ℝ) ^ (p - 1) * M ^ (p - 1) * ε ^ (p - 1) * (T + R) ≤ 1 := by
    have hle : 8 * p * A * C * (3 : ℝ) ^ (p - 1) * M ^ (p - 1) ≤ C₀ :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    calc 8 * p * A * C * (3 : ℝ) ^ (p - 1) * M ^ (p - 1) * ε ^ (p - 1) * (T + R)
        ≤ C₀ * ε ^ (p - 1) * (T + R) := by gcongr
      _ ≤ 1 := hP_bd
  have hbd_q :
      8 * q * B * C * (3 : ℝ) ^ (q - 1) * M ^ (q - 1) * ε ^ (q - 1) * (T + R) ^ 2 ≤ 1 := by
    have hle : 8 * q * B * C * (3 : ℝ) ^ (q - 1) * M ^ (q - 1) ≤ C₀ :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    calc 8 * q * B * C * (3 : ℝ) ^ (q - 1) * M ^ (q - 1) * ε ^ (q - 1) * (T + R) ^ 2
        ≤ C₀ * ε ^ (q - 1) * (T + R) ^ 2 := by gcongr
      _ ≤ 1 := hQ_bd
  have hbd_p3 : p * A * C * (3 : ℝ) ^ p * M ^ (p - 1) * ε ^ (p - 1) * (T + R) ≤ 1 := by
    have h3p : (3 : ℝ) ^ p = 3 * (3 : ℝ) ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
    rw [h3p]; linarith
  have hbd_q3 : q * B * C * (3 : ℝ) ^ q * M ^ (q - 1) * ε ^ (q - 1) * (T + R) ^ 2 ≤ 1 := by
    have h3q : (3 : ℝ) ^ q = 3 * (3 : ℝ) ^ (q - 1) := by
      conv_lhs => rw [show q = 1 + (q - 1) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
    rw [h3q]; linarith
  have hC1 : ∀ {v : ℝ × ℝ → ℝ}, ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normOne T (fun r ↦ duhamelOp (fun z ↦ |v z|) r.1 r.2) ≤ C * normTwoPow R T p v * (T + R) :=
    fun hv_c hv_s ↦ le_trans (h₁ hT hv_c hv_s) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₁_le (normTwoPow_nonneg hRpos (le_of_lt hT) hv_c hv_s))
      (by linarith))
  have hC2 : ∀ {v : ℝ × ℝ → ℝ}, ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normOne T (fun r ↦ duhamelOp (fun z ↦ |v z|) r.1 r.2) ≤ C * normOne T v * (T + R) ^ 2 :=
    fun hv_c hv_s ↦ le_trans (h₂ hT hv_c hv_s) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₂_le (normOne_nonneg T _)) (by positivity))
  have hC3 : ∀ {v : ℝ × ℝ → ℝ}, ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normTwo R T (fun r ↦ duhamelDt (fun z ↦ |v z|) r.1 r.2) ≤
        C * normTwoPow R T p v * (T + R) :=
    fun hv_c hv_s ↦ le_trans (h₃ hT hv_c hv_s) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₃_le (normTwoPow_nonneg hRpos (le_of_lt hT) hv_c hv_s))
      (by linarith))
  have hC4 : ∀ {v : ℝ × ℝ → ℝ}, ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normTwo R T (fun r ↦ duhamelDt (fun z ↦ |v z|) r.1 r.2) ≤ C * normOne T v * (T + R) ^ 2 :=
    fun hv_c hv_s ↦ le_trans (h₄ hT hv_c hv_s) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₄_le (normOne_nonneg T _)) (by positivity))
  have hC5 : ∀ {v : ℝ × ℝ → ℝ}, ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normOne T (fun r ↦ duhamelDt (fun z ↦ |v z|) r.1 r.2) ≤ C * normTwoPow R T p v * (T + R) :=
    fun hv_c hv_s ↦ le_trans (h₅ hT hv_c hv_s) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₅_le (normTwoPow_nonneg hRpos (le_of_lt hT) hv_c hv_s))
      (by linarith))
  have hC6 : ∀ {v : ℝ × ℝ → ℝ}, ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normOne T (fun r ↦ duhamelDt (fun z ↦ |v z|) r.1 r.2) ≤ C * normOne T v * (T + R) ^ 2 :=
    fun hv_c hv_s ↦ le_trans (h₆ hT hv_c hv_s) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₆_le (normOne_nonneg T _)) (by positivity))
  have h_norms : ∀ j, normOne T (uSeq A B p q f g ε j) ≤ 3 * M * ε ∧
      normTwo R T (wSeq A B p q f g ε j) ≤ 3 * M * ε ∧
      normOne T (uxSeq A B p q f g ε j) ≤ 3 * M * ε ∧
      normTwo R T (wxSeq A B p q f g ε j) ≤ 3 * M * ε :=
    fun j ↦ nonZero_picard_norms_le hA hB hp hq hR hT hε hC_pos hM rfl hf hg hsupp
      hC1 hC2 hC3 hC4 hC5 hC6 hbd_p3 hbd_q3 j
  obtain ⟨D₁, hD₁, D₂, hD₂, hdiff_uw_ux⟩ := nonZero_diff_uw_ux hA hB hp hq hR hT hε hC_pos hM
    hf hg hsupp hC1 hC2 hC3 hC4 hC5 hC6 hbd_p hbd_q h_norms
  obtain ⟨B₀, hB₀, s, hs0, hs1, hdiff_wx⟩ := nonZero_diff_wx hA hB hp hq hR hT hε hC_pos hM
    hD₁ hD₂ hf hg hsupp hC3 hC4 hbd_p h_norms hdiff_uw_ux
  let r₀ : ℝ := max (1 / 2 : ℝ) s
  have hr₀0 : 0 ≤ r₀ := le_trans (by norm_num) (le_max_left _ _)
  have hr₀1 : r₀ < 1 := max_lt (by norm_num) hs1
  let B_pt : ℝ := max (max D₁ D₂) (max (R⁻¹ * D₁) (R⁻¹ * B₀))
  have hB_pt : 0 ≤ B_pt := le_trans hD₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  have hu_pt : ∀ j x t, t ∈ Icc (0 : ℝ) T →
      |uSeq A B p q f g ε (j + 1) (x, t) - uSeq A B p q f g ε j (x, t)| ≤ B_pt * r₀ ^ j := by
    intro j x t ht
    obtain ⟨hu1_c, _, _, _⟩ := continuous_picardSeqs (A := A) (B := B) (ε := ε) hp hq hf hg
      (j + 1)
    obtain ⟨hu0_c, _, _, _⟩ := continuous_picardSeqs (A := A) (B := B) (ε := ε) hp hq hf hg j
    obtain ⟨hu1_s, _, _, _⟩ := picardSeqs_inLightConeOn (A := A) (B := B) (T := T) (ε := ε)
      hp hq (by linarith) hsupp (j + 1)
    obtain ⟨hu0_s, _, _, _⟩ := picardSeqs_inLightConeOn (A := A) (B := B) (T := T) (ε := ε)
      hp hq (by linarith) hsupp j
    have hpt := abs_le_normOne (hu1_c.sub hu0_c).continuousOn (inLightConeOn_sub hu1_s hu0_s)
      (x := x) ht
    have hpow : (1 / 2 : ℝ) ^ j ≤ r₀ ^ j := pow_le_pow_left₀ (by norm_num) (le_max_left _ _) j
    exact le_trans hpt (le_trans (hdiff_uw_ux j).1 (mul_le_mul
      (le_trans (le_max_left _ _) (le_max_left _ _)) hpow (by positivity) hB_pt))
  have hw_pt : ∀ j x t, t ∈ Icc (0 : ℝ) T →
      |wSeq A B p q f g ε (j + 1) (x, t) - wSeq A B p q f g ε j (x, t)| ≤ B_pt * r₀ ^ j := by
    intro j x t ht
    obtain ⟨_, hw1_c, _, _⟩ := continuous_picardSeqs (A := A) (B := B) (ε := ε) hp hq hf hg
      (j + 1)
    obtain ⟨_, hw0_c, _, _⟩ := continuous_picardSeqs (A := A) (B := B) (ε := ε) hp hq hf hg j
    obtain ⟨_, hw1_s, _, _⟩ := picardSeqs_inLightConeOn (A := A) (B := B) (T := T) (ε := ε)
      hp hq (by linarith) hsupp (j + 1)
    obtain ⟨_, hw0_s, _, _⟩ := picardSeqs_inLightConeOn (A := A) (B := B) (T := T) (ε := ε)
      hp hq (by linarith) hsupp j
    have hpt := abs_le_inv_mul_normTwo hRpos (hw1_c.sub hw0_c).continuousOn
      (inLightConeOn_sub hw1_s hw0_s) (x := x) ht
    have hpow : (1 / 2 : ℝ) ^ j ≤ r₀ ^ j := pow_le_pow_left₀ (by norm_num) (le_max_left _ _) j
    calc |wSeq A B p q f g ε (j + 1) (x, t) - wSeq A B p q f g ε j (x, t)|
        ≤ R⁻¹ * normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 1) z -
            wSeq A B p q f g ε j z) := hpt
      _ ≤ R⁻¹ * (D₁ * (1 / 2 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left (hdiff_uw_ux j).2.1 (by positivity)
      _ = (R⁻¹ * D₁) * (1 / 2 : ℝ) ^ j := by ring
      _ ≤ B_pt * r₀ ^ j := mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _))
          hpow (by positivity) hB_pt
  have hux_pt : ∀ j x t, t ∈ Icc (0 : ℝ) T →
      |uxSeq A B p q f g ε (j + 1) (x, t) - uxSeq A B p q f g ε j (x, t)| ≤ B_pt * r₀ ^ j := by
    intro j x t ht
    obtain ⟨_, _, hux1_c, _⟩ := continuous_picardSeqs (A := A) (B := B) (ε := ε) hp hq hf hg
      (j + 1)
    obtain ⟨_, _, hux0_c, _⟩ := continuous_picardSeqs (A := A) (B := B) (ε := ε) hp hq hf hg j
    obtain ⟨_, _, hux1_s, _⟩ := picardSeqs_inLightConeOn (A := A) (B := B) (T := T) (ε := ε)
      hp hq (by linarith) hsupp (j + 1)
    obtain ⟨_, _, hux0_s, _⟩ := picardSeqs_inLightConeOn (A := A) (B := B) (T := T) (ε := ε)
      hp hq (by linarith) hsupp j
    have hpt := abs_le_normOne (hux1_c.sub hux0_c).continuousOn (inLightConeOn_sub hux1_s hux0_s)
      (x := x) ht
    have hpow : (1 / 2 : ℝ) ^ j ≤ r₀ ^ j := pow_le_pow_left₀ (by norm_num) (le_max_left _ _) j
    exact le_trans hpt (le_trans (hdiff_uw_ux j).2.2 (mul_le_mul
      (le_trans (le_max_right _ _) (le_max_left _ _)) hpow (by positivity) hB_pt))
  have hwx_pt : ∀ j x t, t ∈ Icc (0 : ℝ) T →
      |wxSeq A B p q f g ε (j + 1) (x, t) - wxSeq A B p q f g ε j (x, t)| ≤ B_pt * r₀ ^ j := by
    intro j x t ht
    obtain ⟨_, _, _, hwx1_c⟩ := continuous_picardSeqs (A := A) (B := B) (ε := ε) hp hq hf hg
      (j + 1)
    obtain ⟨_, _, _, hwx0_c⟩ := continuous_picardSeqs (A := A) (B := B) (ε := ε) hp hq hf hg j
    obtain ⟨_, _, _, hwx1_s⟩ := picardSeqs_inLightConeOn (A := A) (B := B) (T := T) (ε := ε)
      hp hq (by linarith) hsupp (j + 1)
    obtain ⟨_, _, _, hwx0_s⟩ := picardSeqs_inLightConeOn (A := A) (B := B) (T := T) (ε := ε)
      hp hq (by linarith) hsupp j
    have hpt := abs_le_inv_mul_normTwo hRpos (hwx1_c.sub hwx0_c).continuousOn
      (inLightConeOn_sub hwx1_s hwx0_s) (x := x) ht
    have hpow : s ^ j ≤ r₀ ^ j := pow_le_pow_left₀ hs0 (le_max_right _ _) j
    calc |wxSeq A B p q f g ε (j + 1) (x, t) - wxSeq A B p q f g ε j (x, t)|
        ≤ R⁻¹ * normTwo R T (fun z ↦ wxSeq A B p q f g ε (j + 1) z -
            wxSeq A B p q f g ε j z) := hpt
      _ ≤ R⁻¹ * (B₀ * s ^ j) := mul_le_mul_of_nonneg_left (hdiff_wx j) (by positivity)
      _ = (R⁻¹ * B₀) * s ^ j := by ring
      _ ≤ B_pt * r₀ ^ j := mul_le_mul (le_trans (le_max_right _ _) (le_max_right _ _))
          hpow (pow_nonneg hs0 j) hB_pt
  exact nonZero_limit_isSol hA hB hp hq hR hT hε hM hf hg hr₀0 hr₀1 hB_pt h_norms
    hu_pt hw_pt hux_pt hwx_pt hsupp

end

end Papers.arxiv_2205_07198
