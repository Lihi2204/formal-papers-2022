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

public import Papers.arxiv_2205_07198.LowerBoundZeroContraction

import Papers.arxiv_2205_07198.NonZeroPicard
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Lifespan Lower Bound for Zero-Mass Initial Velocity (`thm:lower-bound_zero`)

Proves Theorem `thm:lower-bound_zero` (Section 5 of `arXiv:2205.07198v4`): for `A, B > 0`,
`p, q > 1`, `R ≥ 1`, and compactly supported `(f, g) ∈ C^2(ℝ) × C^1(ℝ)` with
`supp f, supp g ⊆ [-R, R]` and `\int_{\mathbb{R}} g(x)\,dx = 0`, there exist `ε₂ > 0` and
`c > 0` independent of `ε` such that a classical `C^2(ℝ × [0, T])` solution of
`u_{tt} - u_{xx} = A |u_t|^p + B |u|^q` with initial data `(ε f, ε g)` exists whenever
`0 < ε ≤ ε₂` and `0 < T` satisfies `T ≤ c ε^{-(p-1)}` (`p ≤ (q+1)/2`),
`T ≤ c ε^{-p(q-1)/(q+1)}` (`(q+1)/2 ≤ p ≤ q`), or `T ≤ c ε^{-q(q-1)/(q+1)}` (`q ≤ p`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_07198.thm_lower_bound_zero`: Theorem `thm:lower-bound_zero`.

## Source correspondence

- Theorem `thm:lower-bound_zero` (lines 419–442) and Section 5 (lines 1173–1970) in
  `MST_arXiv3.tex` (`arXiv:2205.07198v4`).

## Formalization Notes

- None in this module (the Section 5 `InExteriorConeOn` correction in `prop:apriori_linear` is
  documented in `AprioriLinear.lean` and `README.md#formalization-notes`).
-/

namespace Papers.arxiv_2205_07198

open MeasureTheory Set

public section

private lemma zero_tendsto_geomTsumLim_pointwise {F : ℕ → ℝ × ℝ → ℝ} {T K r : ℝ}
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

private lemma zero_limit_isSol {A B p q R T ε M B_nrm B_pt r₀ : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R) (hT : 0 < T) (hε : 0 < ε)
    (hM : 1 ≤ M) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hr₀0 : 0 ≤ r₀) (hr₀1 : r₀ < 1) (hB_nrm : 0 ≤ B_nrm) (hB_pt : 0 ≤ B_pt)
    (hM_bd : M = zeroDataBound R f g)
    (h_norms : ∀ j, normThree R T (zeroUSeq A B p q f g ε j) ≤ B_nrm ∧
      normFour R T (zeroWSeq A B p q f g ε j) ≤ B_nrm ∧
      normThree R T (zeroUxSeq A B p q f g ε j) ≤ B_nrm ∧
      normFour R T (zeroWxSeq A B p q f g ε j) ≤ B_nrm)
    (hU_d : ∀ j x t, t ∈ Icc (0 : ℝ) T →
      |zeroUSeq A B p q f g ε (j + 1) (x, t) - zeroUSeq A B p q f g ε j (x, t)| ≤ B_pt * r₀ ^ j)
    (hW_d : ∀ j x t, t ∈ Icc (0 : ℝ) T →
      |zeroWSeq A B p q f g ε (j + 1) (x, t) - zeroWSeq A B p q f g ε j (x, t)| ≤ B_pt * r₀ ^ j)
    (hUx_d : ∀ j x t, t ∈ Icc (0 : ℝ) T →
      |zeroUxSeq A B p q f g ε (j + 1) (x, t) - zeroUxSeq A B p q f g ε j (x, t)| ≤ B_pt * r₀ ^ j)
    (hWx_d : ∀ j x t, t ∈ Icc (0 : ℝ) T →
      |zeroWxSeq A B p q f g ε (j + 1) (x, t) - zeroWxSeq A B p q f g ε j (x, t)| ≤ B_pt * r₀ ^ j)
    (hsupp : HasInitialSupport f g R) :
    ∃ u : ℝ × ℝ → ℝ, IsClassicalWaveSol A B p q f g ε T u := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  let U := geomTsumLim (zeroUSeq A B p q f g ε) T
  let W := geomTsumLim (zeroWSeq A B p q f g ε) T
  let Ux := geomTsumLim (zeroUxSeq A B p q f g ε) T
  let Wx := geomTsumLim (zeroWxSeq A B p q f g ε) T
  let u : ℝ × ℝ → ℝ := fun r ↦ U r + ε * freeWave f g r.1 r.2
  let w : ℝ × ℝ → ℝ := fun r ↦ W r + ε * freeWaveDt f g r.1 r.2
  let ux : ℝ × ℝ → ℝ := fun r ↦ Ux r + ε * freeWaveDx f g r.1 r.2
  let wx : ℝ × ℝ → ℝ := fun r ↦ Wx r + ε * freeWaveDtx f g r.1 r.2
  have hU_c : Continuous U := continuous_geomTsumLim (le_of_lt hT)
    (fun j ↦ (zeroPicard_continuous hp hq hf hg ε j).1) hr₀0 hr₀1 hU_d
  have hW_c : Continuous W := continuous_geomTsumLim (le_of_lt hT)
    (fun j ↦ (zeroPicard_continuous hp hq hf hg ε j).2.1) hr₀0 hr₀1 hW_d
  have hUx_c : Continuous Ux := continuous_geomTsumLim (le_of_lt hT)
    (fun j ↦ (zeroPicard_continuous hp hq hf hg ε j).2.2.1) hr₀0 hr₀1 hUx_d
  have hWx_c : Continuous Wx := continuous_geomTsumLim (le_of_lt hT)
    (fun j ↦ (zeroPicard_continuous hp hq hf hg ε j).2.2.2) hr₀0 hr₀1 hWx_d
  have hu_c : Continuous u :=
    hU_c.add (continuous_const.mul (continuous_freeWave hf.continuous hg.continuous))
  have hw_c : Continuous w :=
    hW_c.add (continuous_const.mul (continuous_freeWaveDt hf1 hg.continuous))
  have hux_c : Continuous ux :=
    hUx_c.add (continuous_const.mul (continuous_freeWaveDx hf1 hg.continuous))
  have hwx_c : Continuous wx :=
    hWx_c.add (continuous_const.mul (continuous_freeWaveDtx hf hg))
  have hUx_deriv : ∀ x t, t ∈ Icc (0 : ℝ) T → HasDerivAt (fun y ↦ U (y, t)) (Ux (x, t)) x :=
    fun x t ht ↦ hasDerivAt_of_tendsto_uniform
      (hUx_c.comp (continuous_id.prodMk continuous_const))
      (fun n ↦ (zeroPicard_continuous hp hq hf hg ε n).2.2.1.comp
        (continuous_id.prodMk continuous_const))
      (fun n y ↦ (zeroPicard_hasDerivAt_x hp hq hf hg ε n y t).1)
      (fun y ↦ zero_tendsto_geomTsumLim_pointwise hr₀0 hr₀1 hU_d ht)
      (fun y ↦ tendstoUniformlyOn_geomTsumLim hr₀0 hr₀1 hUx_d ht y) x
  have hWx_deriv : ∀ x t, t ∈ Icc (0 : ℝ) T → HasDerivAt (fun y ↦ W (y, t)) (Wx (x, t)) x :=
    fun x t ht ↦ hasDerivAt_of_tendsto_uniform
      (hWx_c.comp (continuous_id.prodMk continuous_const))
      (fun n ↦ (zeroPicard_continuous hp hq hf hg ε n).2.2.2.comp
        (continuous_id.prodMk continuous_const))
      (fun n y ↦ (zeroPicard_hasDerivAt_x hp hq hf hg ε n y t).2)
      (fun y ↦ zero_tendsto_geomTsumLim_pointwise hr₀0 hr₀1 hW_d ht)
      (fun y ↦ tendstoUniformlyOn_geomTsumLim hr₀0 hr₀1 hWx_d ht y) x
  have hux_deriv : ∀ x t, t ∈ Icc (0 : ℝ) T → HasDerivAt (fun y ↦ u (y, t)) (ux (x, t)) x :=
    fun x t ht ↦ (hUx_deriv x t ht).add ((hasDerivAt_freeWave_x hf hg x t).const_mul ε)
  have hwx_deriv : ∀ x t, t ∈ Icc (0 : ℝ) T → HasDerivAt (fun y ↦ w (y, t)) (wx (x, t)) x :=
    fun x t ht ↦ (hWx_deriv x t ht).add ((hasDerivAt_freeWaveDt_x hf hg x t).const_mul ε)
  have hU_pt : ∀ j y s, s ∈ Icc (0 : ℝ) T →
      |zeroUSeq A B p q f g ε j (y, s)| ≤ 2 * (T + R) * B_nrm := fun j y s hs ↦
    le_trans (zero_abs_le_of_normThree hR (le_of_lt hT)
      (zeroPicard_continuous (A := A) (B := B) hp hq hf hg ε j).1.continuousOn
      (zeroPicard_inLightConeOn (A := A) (B := B) (T := T) hp hq (by linarith) hsupp ε j).1 hs)
      (mul_le_mul_of_nonneg_left (h_norms j).1 (by linarith))
  have hW_pt : ∀ j y s, s ∈ Icc (0 : ℝ) T →
      |zeroWSeq A B p q f g ε j (y, s)| ≤ 2 * (T + R) * B_nrm := fun j y s hs ↦
    le_trans (zero_abs_le_of_normFour hR (le_of_lt hT)
      (zeroPicard_continuous (A := A) (B := B) hp hq hf hg ε j).2.1.continuousOn
      (zeroPicard_inLightConeOn (A := A) (B := B) (T := T) hp hq (by linarith) hsupp ε j).2.1 hs)
      (mul_le_mul_of_nonneg_left (h_norms j).2.1 (by linarith))
  let B_sol : ℝ := 2 * (T + R) * B_nrm + ε * M
  have hB_sol : 0 ≤ B_sol := by positivity
  have hu0_pt : ∀ y s, |ε * freeWave f g y s| ≤ ε * M := fun y s ↦ by
    rw [abs_mul, abs_of_pos hε, hM_bd]
    exact mul_le_mul_of_nonneg_left (zero_abs_freeWave_le (by linarith) hf hg hsupp y s)
      (le_of_lt hε)
  have hw0_pt : ∀ y s, |ε * freeWaveDt f g y s| ≤ ε * M := fun y s ↦ by
    rw [abs_mul, abs_of_pos hε, hM_bd]
    exact mul_le_mul_of_nonneg_left (zero_abs_freeWaveDt_le (by linarith) hf hg hsupp y s)
      (le_of_lt hε)
  have hU_lim_pt : ∀ y s, s ∈ Icc (0 : ℝ) T → |U (y, s)| ≤ 2 * (T + R) * B_nrm := fun y s hs ↦
    le_of_tendsto (zero_tendsto_geomTsumLim_pointwise hr₀0 hr₀1 hU_d hs).abs
      (Filter.Eventually.of_forall fun j ↦ hU_pt j y s hs)
  have hW_lim_pt : ∀ y s, s ∈ Icc (0 : ℝ) T → |W (y, s)| ≤ 2 * (T + R) * B_nrm := fun y s hs ↦
    le_of_tendsto (zero_tendsto_geomTsumLim_pointwise hr₀0 hr₀1 hW_d hs).abs
      (Filter.Eventually.of_forall fun j ↦ hW_pt j y s hs)
  have huN_pt : ∀ N y s, s ∈ Icc (0 : ℝ) T →
      |zeroUSeq A B p q f g ε N (y, s) + ε * freeWave f g y s| ≤ B_sol := fun N y s hs ↦
    le_trans (abs_add_le _ _) (add_le_add (hU_pt N y s hs) (hu0_pt y s))
  have hwN_pt : ∀ N y s, s ∈ Icc (0 : ℝ) T →
      |zeroWSeq A B p q f g ε N (y, s) + ε * freeWaveDt f g y s| ≤ B_sol := fun N y s hs ↦
    le_trans (abs_add_le _ _) (add_le_add (hW_pt N y s hs) (hw0_pt y s))
  have hu_lim_pt : ∀ y s, s ∈ Icc (0 : ℝ) T → |u (y, s)| ≤ B_sol := fun y s hs ↦
    le_trans (abs_add_le _ _) (add_le_add (hU_lim_pt y s hs) (hu0_pt y s))
  have hw_lim_pt : ∀ y s, s ∈ Icc (0 : ℝ) T → |w (y, s)| ≤ B_sol := fun y s hs ↦
    le_trans (abs_add_le _ _) (add_le_add (hW_lim_pt y s hs) (hw0_pt y s))
  let srcLim : ℝ × ℝ → ℝ := fun r ↦ A * |w r| ^ p + B * |u r| ^ q
  have hsrcLim_c : Continuous srcLim := (continuous_const.mul (hw_c.abs.rpow_const fun _ ↦
    Or.inr (by linarith))).add (continuous_const.mul (hu_c.abs.rpow_const fun _ ↦
    Or.inr (by linarith)))
  let srcN : ℕ → ℝ × ℝ → ℝ := fun N z ↦
    A * |zeroWSeq A B p q f g ε N z + ε * freeWaveDt f g z.1 z.2| ^ p +
      B * |zeroUSeq A B p q f g ε N z + ε * freeWave f g z.1 z.2| ^ q
  have hsrcN_c : ∀ N, Continuous (srcN N) := fun N ↦
    (continuous_const.mul (((zeroPicard_continuous hp hq hf hg ε N).2.1.add
      (continuous_const.mul (continuous_freeWaveDt hf1 hg.continuous))).abs.rpow_const
      fun _ ↦ Or.inr (by linarith))).add
    (continuous_const.mul (((zeroPicard_continuous hp hq hf hg ε N).1.add
      (continuous_const.mul (continuous_freeWave hf.continuous hg.continuous))).abs.rpow_const
      fun _ ↦ Or.inr (by linarith)))
  let C_err : ℝ :=
    (2 * A * p * B_sol ^ (p - 1) + 2 * B * q * B_sol ^ (q - 1)) * (B_pt / (1 - r₀))
  have hC_err_nn : 0 ≤ C_err := mul_nonneg (by positivity) (div_nonneg hB_pt (by linarith))
  have hsrc_diff : ∀ N y s, s ∈ Icc (0 : ℝ) T →
      |srcN N (y, s) - srcLim (y, s)| ≤ C_err * r₀ ^ N := by
    intro N y s hs
    have hW_err : |zeroWSeq A B p q f g ε N (y, s) - W (y, s)| ≤ (B_pt / (1 - r₀)) * r₀ ^ N :=
      abs_sub_geomTsumLim_le hr₀0 hr₀1 hW_d N hs (x := y)
    have hU_err : |zeroUSeq A B p q f g ε N (y, s) - U (y, s)| ≤ (B_pt / (1 - r₀)) * r₀ ^ N :=
      abs_sub_geomTsumLim_le hr₀0 hr₀1 hU_d N hs (x := y)
    have hwp := abs_rpow_sub_abs_rpow_le hp
      (zeroWSeq A B p q f g ε N (y, s) + ε * freeWaveDt f g y s) (w (y, s))
    have huq := abs_rpow_sub_abs_rpow_le hq
      (zeroUSeq A B p q f g ε N (y, s) + ε * freeWave f g y s) (u (y, s))
    have hw_sub : (zeroWSeq A B p q f g ε N (y, s) + ε * freeWaveDt f g y s) - w (y, s) =
        zeroWSeq A B p q f g ε N (y, s) - W (y, s) := by dsimp only [w]; ring
    have hu_sub : (zeroUSeq A B p q f g ε N (y, s) + ε * freeWave f g y s) - u (y, s) =
        zeroUSeq A B p q f g ε N (y, s) - U (y, s) := by dsimp only [u]; ring
    rw [hw_sub] at hwp
    rw [hu_sub] at huq
    have hwp1 : |zeroWSeq A B p q f g ε N (y, s) + ε * freeWaveDt f g y s| ^ (p - 1) ≤
        B_sol ^ (p - 1) :=
      Real.rpow_le_rpow (abs_nonneg _) (hwN_pt N y s hs) (by linarith)
    have hwp2 : |w (y, s)| ^ (p - 1) ≤ B_sol ^ (p - 1) :=
      Real.rpow_le_rpow (abs_nonneg _) (hw_lim_pt y s hs) (by linarith)
    have huq1 : |zeroUSeq A B p q f g ε N (y, s) + ε * freeWave f g y s| ^ (q - 1) ≤
        B_sol ^ (q - 1) :=
      Real.rpow_le_rpow (abs_nonneg _) (huN_pt N y s hs) (by linarith)
    have huq2 : |u (y, s)| ^ (q - 1) ≤ B_sol ^ (q - 1) :=
      Real.rpow_le_rpow (abs_nonneg _) (hu_lim_pt y s hs) (by linarith)
    have hsplit : srcN N (y, s) - srcLim (y, s) =
        A * (|zeroWSeq A B p q f g ε N (y, s) + ε * freeWaveDt f g y s| ^ p - |w (y, s)| ^ p) +
        B * (|zeroUSeq A B p q f g ε N (y, s) + ε * freeWave f g y s| ^ q - |u (y, s)| ^ q) := by
      dsimp only [srcN, srcLim]; ring
    rw [hsplit]
    calc |A * (|zeroWSeq A B p q f g ε N (y, s) + ε * freeWaveDt f g y s| ^ p - |w (y, s)| ^ p) +
          B * (|zeroUSeq A B p q f g ε N (y, s) + ε * freeWave f g y s| ^ q - |u (y, s)| ^ q)|
        ≤ A * |(|zeroWSeq A B p q f g ε N (y, s) + ε * freeWaveDt f g y s| ^ p -
              |w (y, s)| ^ p)| +
          B * |(|zeroUSeq A B p q f g ε N (y, s) + ε * freeWave f g y s| ^ q -
              |u (y, s)| ^ q)| := by
          refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_pos hA]
          · rw [abs_mul, abs_of_pos hB]
      _ ≤ A * (p * (2 * B_sol ^ (p - 1)) * (B_pt / (1 - r₀) * r₀ ^ N)) +
          B * (q * (2 * B_sol ^ (q - 1)) * (B_pt / (1 - r₀) * r₀ ^ N)) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_trans hwp (mul_le_mul
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hW_err
            (abs_nonneg _) (by positivity))) (le_of_lt hA))
            (mul_le_mul_of_nonneg_left (le_trans huq (mul_le_mul
              (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hU_err
              (abs_nonneg _) (by positivity))) (le_of_lt hB))
      _ = C_err * r₀ ^ N := by dsimp only [C_err]; ring
  have hsol_int : IsIntegralWaveSol A B p q f g ε T u w := by
    refine isIntegralWaveSol_iff.mpr ⟨hu_c.continuousOn, hw_c.continuousOn, fun x t ht ↦ ?_,
      fun x t ht ↦ ?_⟩
    · have hlim_lhs : Filter.Tendsto (fun N ↦ zeroUSeq A B p q f g ε (N + 1) (x, t)) Filter.atTop
          (nhds (U (x, t))) :=
        (Filter.tendsto_add_atTop_iff_nat 1).mpr
          (zero_tendsto_geomTsumLim_pointwise hr₀0 hr₀1 hU_d ht)
      have hlim_op : Filter.Tendsto (fun N ↦ duhamelOp (srcN N) x t) Filter.atTop
          (nhds (duhamelOp srcLim x t)) := by
        rw [Metric.tendsto_nhds]; intro δ hδ
        have h0 : Filter.Tendsto (fun N ↦ t ^ 2 * (C_err * r₀ ^ N)) Filter.atTop (nhds 0) := by
          simpa only [mul_zero] using Filter.Tendsto.const_mul (t ^ 2)
            ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀0 hr₀1).const_mul C_err)
        filter_upwards [(Metric.tendsto_nhds.mp h0) δ hδ] with N hN
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN
        rw [Real.dist_eq, ← duhamelOp_sub (hsrcN_c N) hsrcLim_c]
        refine lt_of_le_of_lt (abs_duhamelOp_le_sq_mul ((hsrcN_c N).sub hsrcLim_c) ht.1
          (mul_nonneg hC_err_nn (pow_nonneg hr₀0 N)) fun y s hs ↦
          hsrc_diff N y s ⟨hs.1, le_trans hs.2 ht.2⟩) hN
      have hlim_rhs : Filter.Tendsto (fun N ↦ zeroUSeq A B p q f g ε (N + 1) (x, t)) Filter.atTop
          (nhds (duhamelOp srcLim x t)) := by
        have heq : (fun N ↦ zeroUSeq A B p q f g ε (N + 1) (x, t)) =
            fun N ↦ duhamelOp (srcN N) x t := by
          ext N; exact zeroUSeq_succ A B p q f g ε N (x, t)
        rw [heq]; exact hlim_op
      have hU_eq : U (x, t) = duhamelOp srcLim x t := tendsto_nhds_unique hlim_lhs hlim_rhs
      dsimp only [u]
      rw [hU_eq, add_comm]
    · have hlim_lhs : Filter.Tendsto (fun N ↦ zeroWSeq A B p q f g ε (N + 1) (x, t)) Filter.atTop
          (nhds (W (x, t))) :=
        (Filter.tendsto_add_atTop_iff_nat 1).mpr
          (zero_tendsto_geomTsumLim_pointwise hr₀0 hr₀1 hW_d ht)
      have hlim_dt : Filter.Tendsto (fun N ↦ duhamelDt (srcN N) x t) Filter.atTop
          (nhds (duhamelDt srcLim x t)) := by
        rw [Metric.tendsto_nhds]; intro δ hδ
        have h0 : Filter.Tendsto (fun N ↦ t * (C_err * r₀ ^ N)) Filter.atTop (nhds 0) := by
          simpa only [mul_zero] using Filter.Tendsto.const_mul t
            ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀0 hr₀1).const_mul C_err)
        filter_upwards [(Metric.tendsto_nhds.mp h0) δ hδ] with N hN
        have ht1 : 0 ≤ t := ht.1
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN
        rw [Real.dist_eq, ← duhamelDt_sub (hsrcN_c N) hsrcLim_c]
        refine lt_of_le_of_lt (abs_duhamelDt_le_mul ((hsrcN_c N).sub hsrcLim_c) ht.1
          fun y s hs ↦ hsrc_diff N y s ⟨hs.1, le_trans hs.2 ht.2⟩) hN
      have hlim_rhs : Filter.Tendsto (fun N ↦ zeroWSeq A B p q f g ε (N + 1) (x, t)) Filter.atTop
          (nhds (duhamelDt srcLim x t)) := by
        have heq : (fun N ↦ zeroWSeq A B p q f g ε (N + 1) (x, t)) =
            fun N ↦ duhamelDt (srcN N) x t := by
          ext N; exact zeroWSeq_succ A B p q f g ε N (x, t)
        rw [heq]; exact hlim_dt
      have hW_eq : W (x, t) = duhamelDt srcLim x t := tendsto_nhds_unique hlim_lhs hlim_rhs
      dsimp only [w]
      rw [hW_eq, add_comm]
  exact ⟨u, (prop_system hp hq hT hf hg (isC1IntegralWaveSol_of_spatial_partials hp hq hT hf hg
    hsol_int hux_c.continuousOn hwx_c.continuousOn hux_deriv hwx_deriv)).2⟩

/-! ### Main Theorem (`thm:lower-bound_zero`) -/

/-- **Theorem `thm:lower-bound_zero`** (Section 5 of `arXiv:2205.07198v4`):
For `A, B > 0`, `p, q > 1`, `R ≥ 1`, and compactly supported `(f, g) ∈ C^2(ℝ) × C^1(ℝ)` with
`supp f, supp g ⊆ [-R, R]` and `\int_{\mathbb{R}} g(x)\,dx = 0`, there exist `ε₂ > 0` and
`c > 0` independent of `ε` such that for every `0 < ε ≤ ε₂` and `0 < T` satisfying
`T ≤ c ε^{-(p-1)}` (`p ≤ (q+1)/2`), `T ≤ c ε^{-p(q-1)/(q+1)}` (`(q+1)/2 ≤ p ≤ q`), or
`T ≤ c ε^{-q(q-1)/(q+1)}` (`q ≤ p`), there exists a classical `C^2(ℝ × [0, T])` solution `u` of
`u_{tt} - u_{xx} = A|u_t|^p + B|u|^q` with initial data `(ε f, ε g)`. -/
theorem thm_lower_bound_zero {A B p q R : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (hsupp : HasInitialSupport f g R)
    (hg_zero : ∫ x, g x = 0) :
    ∃ ε₂ > 0, ∃ c > 0, ∀ {ε T : ℝ}, 0 < ε → ε ≤ ε₂ → 0 < T →
      T ≤ (if p ≤ (q + 1) / 2 then c * ε ^ (-(p - 1))
           else if p ≤ q then c * ε ^ (-(p * (q - 1) / (q + 1)))
           else c * ε ^ (-(q * (q - 1) / (q + 1)))) →
      ∃ u : ℝ × ℝ → ℝ, IsClassicalWaveSol A B p q f g ε T u := by
  obtain ⟨C, hC, hC_prop⟩ := prop_apriori_zero hp hq hR
  let K₀ : ℝ := zeroK0 A B p q R C f g
  have hK₀ : 0 < K₀ := zeroK0_pos hA hB hp hq hR hC
  let α : ℝ := if p ≤ (q + 1) / 2 then p - 1
    else if p ≤ q then p * (q - 1) / (q + 1)
    else q * (q - 1) / (q + 1)
  have hα_pos : 0 < α := (zero_exponent_ineqs hp hq).1
  let c : ℝ := (1 / 2 : ℝ) * K₀⁻¹
  have hc : 0 < c := by positivity
  let ε₂ : ℝ := min 1 ((2 * K₀ * R) ^ (-(1 / α)))
  have hε₂ : 0 < ε₂ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨ε₂, hε₂, c, hc, fun {ε T} hε0 hε_le hT hT_le ↦ ?_⟩
  have hε1 : ε ≤ 1 := le_trans hε_le (min_le_left _ _)
  have hε_rpow : ε ≤ (2 * K₀ * R) ^ (-(1 / α)) := le_trans hε_le (min_le_right _ _)
  have hpow_le : ((2 * K₀ * R) ^ (-(1 / α))) ^ (-α) ≤ ε ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hε0 hε_rpow (by linarith)
  have hpow_eq : ((2 * K₀ * R) ^ (-(1 / α))) ^ (-α) = 2 * K₀ * R := by
    rw [← Real.rpow_mul (by positivity),
      show (-(1 / α)) * (-α) = 1 by field_simp [ne_of_gt hα_pos], Real.rpow_one]
  rw [hpow_eq] at hpow_le
  have hR_bd : R ≤ c * ε ^ (-α) := by
    have hm := mul_le_mul_of_nonneg_left hpow_le (le_of_lt hc)
    have hmul : c * (2 * K₀ * R) = R := by
      dsimp only [c]; field_simp [ne_of_gt hK₀]
    linarith
  have hTR_bd : T + R ≤ K₀⁻¹ * ε ^ (-α) := by
    have hT_α : T ≤ c * ε ^ (-α) := by
      dsimp only [α]
      split_ifs at hT_le ⊢ <;> exact hT_le
    dsimp only [c] at hT_α hR_bd
    linarith
  have hC_bd : ∀ {T₀ : ℝ}, 0 < T₀ → ∀ {U W : ℝ × ℝ → ℝ},
      ContinuousOn U (univ ×ˢ Icc (0 : ℝ) T₀) → InLightConeOn R T₀ U →
      ContinuousOn W (univ ×ˢ Icc (0 : ℝ) T₀) → InLightConeOn R T₀ W →
      normThree R T₀ (fun r ↦ duhamelOp (fun z ↦ |W z| ^ p) r.1 r.2) ≤
        C * (normFour R T₀ W) ^ p * (T₀ + R) ^ p ∧
      normThree R T₀ (fun r ↦ duhamelOp (fun z ↦ |U z| ^ q) r.1 r.2) ≤
        C * (normThree R T₀ U) ^ q * (T₀ + R) ^ (q + 1) ∧
      normFour R T₀ (fun r ↦ duhamelDt (fun z ↦ |W z| ^ p) r.1 r.2) ≤
        C * (normFour R T₀ W) ^ p * (T₀ + R) ^ p ∧
      normFour R T₀ (fun r ↦ duhamelDt (fun z ↦ |U z| ^ q) r.1 r.2) ≤
        C * (normThree R T₀ U) ^ q * (T₀ + R) ^ (q + 1) := by
    intro T₀ hT₀ U W hUc hUs hWc hWs
    have h := hC_prop hT₀ hUc hUs hWc hWs
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have h_norms := zero_iterate_bounds (f := f) (g := g) hA hB hp hq hR hf hg hsupp hg_zero
    hC hC_bd hε0 hε1 hT hTR_bd
  obtain ⟨D₁, hD₁, D₂, hD₂, hdiff_uw_ux⟩ := zero_diff_UW_Ux hA hB hp hq hR hf hg hsupp hg_zero
    hC hε0 hε1 hT hTR_bd h_norms
  obtain ⟨B₀, hB₀, s, hs0, hs1, hdiff_wx⟩ := zero_diff_Wx hA hB hp hq hR hf hg hsupp hg_zero
    hC hε0 hε1 hT hTR_bd hD₁ hD₂ h_norms hdiff_uw_ux
  let r₀ : ℝ := max (1 / 2 : ℝ) s
  have hr₀0 : 0 ≤ r₀ := le_trans (by norm_num) (le_max_left _ _)
  have hr₀1 : r₀ < 1 := max_lt (by norm_num) hs1
  let B_pt : ℝ := max (max (2 * (T + R) * D₁) (2 * (T + R) * D₂)) (2 * (T + R) * B₀)
  have hTR_nn : 0 ≤ 2 * (T + R) := by linarith
  have hB_pt : 0 ≤ B_pt :=
    le_trans (mul_nonneg hTR_nn hD₁) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hU_pt : ∀ j x t, t ∈ Icc (0 : ℝ) T →
      |zeroUSeq A B p q f g ε (j + 1) (x, t) - zeroUSeq A B p q f g ε j (x, t)| ≤
        B_pt * r₀ ^ j := by
    intro j x t ht
    obtain ⟨hU1_c, _, _, _⟩ := zeroPicard_continuous (A := A) (B := B) hp hq hf hg ε (j + 1)
    obtain ⟨hU0_c, _, _, _⟩ := zeroPicard_continuous (A := A) (B := B) hp hq hf hg ε j
    obtain ⟨hU1_s, _, _, _⟩ :=
      zeroPicard_inLightConeOn (A := A) (B := B) (T := T) hp hq (by linarith) hsupp ε (j + 1)
    obtain ⟨hU0_s, _, _, _⟩ :=
      zeroPicard_inLightConeOn (A := A) (B := B) (T := T) hp hq (by linarith) hsupp ε j
    have hpt := zero_abs_le_of_normThree hR (le_of_lt hT) (hU1_c.sub hU0_c).continuousOn
      (zero_inLightConeOn_sub' hU1_s hU0_s) ht (x := x)
    have hpow : (1 / 2 : ℝ) ^ j ≤ r₀ ^ j := pow_le_pow_left₀ (by norm_num) (le_max_left _ _) j
    calc |zeroUSeq A B p q f g ε (j + 1) (x, t) - zeroUSeq A B p q f g ε j (x, t)|
        ≤ (2 * (T + R)) * normThree R T (fun z ↦ zeroUSeq A B p q f g ε (j + 1) z -
            zeroUSeq A B p q f g ε j z) := hpt
      _ ≤ (2 * (T + R)) * (D₁ * (1 / 2 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left (hdiff_uw_ux j).1 hTR_nn
      _ = (2 * (T + R) * D₁) * (1 / 2 : ℝ) ^ j := by ring
      _ ≤ B_pt * r₀ ^ j := mul_le_mul (le_trans (le_max_left _ _) (le_max_left _ _))
          hpow (by positivity) hB_pt
  have hW_pt : ∀ j x t, t ∈ Icc (0 : ℝ) T →
      |zeroWSeq A B p q f g ε (j + 1) (x, t) - zeroWSeq A B p q f g ε j (x, t)| ≤
        B_pt * r₀ ^ j := by
    intro j x t ht
    obtain ⟨_, hW1_c, _, _⟩ := zeroPicard_continuous (A := A) (B := B) hp hq hf hg ε (j + 1)
    obtain ⟨_, hW0_c, _, _⟩ := zeroPicard_continuous (A := A) (B := B) hp hq hf hg ε j
    obtain ⟨_, hW1_s, _, _⟩ :=
      zeroPicard_inLightConeOn (A := A) (B := B) (T := T) hp hq (by linarith) hsupp ε (j + 1)
    obtain ⟨_, hW0_s, _, _⟩ :=
      zeroPicard_inLightConeOn (A := A) (B := B) (T := T) hp hq (by linarith) hsupp ε j
    have hpt := zero_abs_le_of_normFour hR (le_of_lt hT) (hW1_c.sub hW0_c).continuousOn
      (zero_inLightConeOn_sub' hW1_s hW0_s) ht (x := x)
    have hpow : (1 / 2 : ℝ) ^ j ≤ r₀ ^ j := pow_le_pow_left₀ (by norm_num) (le_max_left _ _) j
    calc |zeroWSeq A B p q f g ε (j + 1) (x, t) - zeroWSeq A B p q f g ε j (x, t)|
        ≤ (2 * (T + R)) * normFour R T (fun z ↦ zeroWSeq A B p q f g ε (j + 1) z -
            zeroWSeq A B p q f g ε j z) := hpt
      _ ≤ (2 * (T + R)) * (D₁ * (1 / 2 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left (hdiff_uw_ux j).2.1 hTR_nn
      _ = (2 * (T + R) * D₁) * (1 / 2 : ℝ) ^ j := by ring
      _ ≤ B_pt * r₀ ^ j := mul_le_mul (le_trans (le_max_left _ _) (le_max_left _ _))
          hpow (by positivity) hB_pt
  have hUx_pt : ∀ j x t, t ∈ Icc (0 : ℝ) T →
      |zeroUxSeq A B p q f g ε (j + 1) (x, t) - zeroUxSeq A B p q f g ε j (x, t)| ≤
        B_pt * r₀ ^ j := by
    intro j x t ht
    obtain ⟨_, _, hUx1_c, _⟩ := zeroPicard_continuous (A := A) (B := B) hp hq hf hg ε (j + 1)
    obtain ⟨_, _, hUx0_c, _⟩ := zeroPicard_continuous (A := A) (B := B) hp hq hf hg ε j
    obtain ⟨_, _, hUx1_s, _⟩ :=
      zeroPicard_inLightConeOn (A := A) (B := B) (T := T) hp hq (by linarith) hsupp ε (j + 1)
    obtain ⟨_, _, hUx0_s, _⟩ :=
      zeroPicard_inLightConeOn (A := A) (B := B) (T := T) hp hq (by linarith) hsupp ε j
    have hpt := zero_abs_le_of_normThree hR (le_of_lt hT) (hUx1_c.sub hUx0_c).continuousOn
      (zero_inLightConeOn_sub' hUx1_s hUx0_s) ht (x := x)
    have hpow : (1 / 2 : ℝ) ^ j ≤ r₀ ^ j := pow_le_pow_left₀ (by norm_num) (le_max_left _ _) j
    calc |zeroUxSeq A B p q f g ε (j + 1) (x, t) - zeroUxSeq A B p q f g ε j (x, t)|
        ≤ (2 * (T + R)) * normThree R T (fun z ↦ zeroUxSeq A B p q f g ε (j + 1) z -
            zeroUxSeq A B p q f g ε j z) := hpt
      _ ≤ (2 * (T + R)) * (D₂ * (1 / 2 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left (hdiff_uw_ux j).2.2 hTR_nn
      _ = (2 * (T + R) * D₂) * (1 / 2 : ℝ) ^ j := by ring
      _ ≤ B_pt * r₀ ^ j := mul_le_mul (le_trans (le_max_right _ _) (le_max_left _ _))
          hpow (by positivity) hB_pt
  have hWx_pt : ∀ j x t, t ∈ Icc (0 : ℝ) T →
      |zeroWxSeq A B p q f g ε (j + 1) (x, t) - zeroWxSeq A B p q f g ε j (x, t)| ≤
        B_pt * r₀ ^ j := by
    intro j x t ht
    obtain ⟨_, _, _, hWx1_c⟩ := zeroPicard_continuous (A := A) (B := B) hp hq hf hg ε (j + 1)
    obtain ⟨_, _, _, hWx0_c⟩ := zeroPicard_continuous (A := A) (B := B) hp hq hf hg ε j
    obtain ⟨_, _, _, hWx1_s⟩ :=
      zeroPicard_inLightConeOn (A := A) (B := B) (T := T) hp hq (by linarith) hsupp ε (j + 1)
    obtain ⟨_, _, _, hWx0_s⟩ :=
      zeroPicard_inLightConeOn (A := A) (B := B) (T := T) hp hq (by linarith) hsupp ε j
    have hpt := zero_abs_le_of_normFour hR (le_of_lt hT) (hWx1_c.sub hWx0_c).continuousOn
      (zero_inLightConeOn_sub' hWx1_s hWx0_s) ht (x := x)
    have hpow : s ^ j ≤ r₀ ^ j := pow_le_pow_left₀ hs0 (le_max_right _ _) j
    calc |zeroWxSeq A B p q f g ε (j + 1) (x, t) - zeroWxSeq A B p q f g ε j (x, t)|
        ≤ (2 * (T + R)) * normFour R T (fun z ↦ zeroWxSeq A B p q f g ε (j + 1) z -
            zeroWxSeq A B p q f g ε j z) := hpt
      _ ≤ (2 * (T + R)) * (B₀ * s ^ j) :=
          mul_le_mul_of_nonneg_left (hdiff_wx j) hTR_nn
      _ = (2 * (T + R) * B₀) * s ^ j := by ring
      _ ≤ B_pt * r₀ ^ j := mul_le_mul (le_max_right _ _) hpow (pow_nonneg hs0 j) hB_pt
  let M : ℝ := zeroDataBound R f g
  have hM : 1 ≤ M := one_le_zeroDataBound (by linarith) f g
  let B_nrm : ℝ := 3 * zeroN A B p q R f g * ε ^ (min p q)
  have hN0 : 0 ≤ zeroN A B p q R f g := by linarith [one_le_zeroN A B p q R f g]
  have hB_nrm : 0 ≤ B_nrm := by dsimp only [B_nrm]; positivity
  exact zero_limit_isSol hA hB hp hq hR hT hε0 hM hf hg hr₀0 hr₀1 hB_nrm hB_pt rfl
    h_norms hU_pt hW_pt hUx_pt hWx_pt hsupp

end

end Papers.arxiv_2205_07198
