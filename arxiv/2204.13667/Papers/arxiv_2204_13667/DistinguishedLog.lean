module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Khartov, "On weak convergence of
   quasi-infinitely divisible laws", arXiv:2204.13667 (v1), https://arxiv.org/abs/2204.13667,
   DOI: https://doi.org/10.2140/pjm.2023.322.341. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_13667.StieltjesIntegral

import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Distinguished Complex Logarithm and Characteristic Function Uniformity

Covering-map construction and compact-uniform stability of the distinguished logarithm
$\mathrm{Ln}\,f$, together with compact-interval uniform convergence of characteristic functions
for weakly convergent sequences of distribution functions in `arXiv:2204.13667v1` (Sections 1 & 4).

## Main declarations

* `Papers.arxiv_2204_13667.distinguishedLog`,
  `Papers.arxiv_2204_13667.continuous_distinguishedLog`,
  `Papers.arxiv_2204_13667.distinguishedLog_zero`,
  `Papers.arxiv_2204_13667.exp_distinguishedLog`,
  `Papers.arxiv_2204_13667.re_distinguishedLog`,
  `Papers.arxiv_2204_13667.eq_distinguishedLog_of_continuous_of_exp_eq`,
  `Papers.arxiv_2204_13667.tendstoUniformlyOn_distinguishedLog_Icc`,
  `Papers.arxiv_2204_13667.tendsto_distinguishedLog`.
* `Papers.arxiv_2204_13667.charFunCdf`,
  `Papers.arxiv_2204_13667.tendsto_charFun_of_tendsto_probabilityMeasure`,
  `Papers.arxiv_2204_13667.tendstoUniformlyOn_charFun_Icc`,
  `Papers.arxiv_2204_13667.tendstoUniformlyOn_charFunCdf_Icc`.

## Source correspondence

* `arXiv:2204.13667v1`, Section 1 (`main.tex` lines 110–113): `charFunCdf`,
  `charFunCdf_eq_charFun`.
* `arXiv:2204.13667v1`, Section 4 (`\label{conc_fn_conv}`, `main.tex`
  lines 590–596): `tendsto_charFun_of_tendsto_probabilityMeasure`,
  `tendstoUniformlyOn_charFun_Icc`, `tendsto_charFunCdf_of_weaklyConvergesBV`,
  `tendstoUniformlyOn_charFunCdf_Icc`.
* `arXiv:2204.13667v1`, Section 4 (`\label{def_Lnfn}`, `main.tex` lines
  626–662): `distinguishedLog`, `tendstoUniformlyOn_distinguishedLog_Icc`,
  `tendsto_distinguishedLog`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_13667

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Distinguished complex logarithm along `ℝ` -/

/-- The distinguished logarithm `Φ : ℝ → ℂ` of a continuous nonvanishing function `f : ℝ → ℂ`
with `f 0 = 1`, defined as the unique continuous lift along `Complex.exp : ℂ → ℂ \ {0}` anchored
at `Φ 0 = 0`, and returning `0` outside that domain. -/
noncomputable def distinguishedLog (f : ℝ → ℂ) : ℝ → ℂ :=
  @dite _ (Continuous f ∧ (∀ t : ℝ, f t ≠ 0) ∧ f 0 = 1) (Classical.propDecidable _)
    (fun h ↦ ⇑((Complex.isCoveringMap_exp).existsUnique_continuousMap_lifts
      ⟨fun t ↦ ⟨f t, h.2.1 t⟩, h.1.subtype_mk _⟩ (0 : ℝ) (0 : ℂ)
      (Subtype.ext (by simp [h.2.2]))).choose)
    (fun _ ↦ 0)

private lemma distinguishedLog_eq_choose {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_ne : ∀ t, f t ≠ 0) (hf_zero : f 0 = 1) :
    distinguishedLog f =
      ⇑((Complex.isCoveringMap_exp).existsUnique_continuousMap_lifts
        ⟨fun t ↦ ⟨f t, hf_ne t⟩, hf_cont.subtype_mk _⟩ (0 : ℝ) (0 : ℂ)
        (Subtype.ext (by simp [hf_zero]))).choose := by
  classical exact dite_eq_left ⟨hf_cont, hf_ne, hf_zero⟩

/-- Continuity of `distinguishedLog f` for continuous nonvanishing `f` with `f 0 = 1`. -/
theorem continuous_distinguishedLog {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_ne : ∀ t, f t ≠ 0) (hf_zero : f 0 = 1) : Continuous (distinguishedLog f) := by
  rw [distinguishedLog_eq_choose hf_cont hf_ne hf_zero]; exact ContinuousMap.continuous _

/-- Anchor `distinguishedLog f 0 = 0` for continuous nonvanishing `f` with `f 0 = 1`. -/
theorem distinguishedLog_zero {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_ne : ∀ t, f t ≠ 0) (hf_zero : f 0 = 1) : distinguishedLog f 0 = 0 := by
  rw [distinguishedLog_eq_choose hf_cont hf_ne hf_zero]
  exact ((Complex.isCoveringMap_exp).existsUnique_continuousMap_lifts
    ⟨fun t ↦ ⟨f t, hf_ne t⟩, hf_cont.subtype_mk _⟩ (0 : ℝ) (0 : ℂ)
    (Subtype.ext (by simp [hf_zero]))).choose_spec.1.1

/-- Exponential identity `Complex.exp (distinguishedLog f t) = f t` when `f` is continuous,
nonvanishing, and satisfies `f 0 = 1`. -/
theorem exp_distinguishedLog {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_ne : ∀ t, f t ≠ 0) (hf_zero : f 0 = 1) (t : ℝ) :
    Complex.exp (distinguishedLog f t) = f t := by
  rw [distinguishedLog_eq_choose hf_cont hf_ne hf_zero]
  exact congrArg Subtype.val (congrFun ((Complex.isCoveringMap_exp).existsUnique_continuousMap_lifts
    ⟨fun t ↦ ⟨f t, hf_ne t⟩, hf_cont.subtype_mk _⟩ (0 : ℝ) (0 : ℂ)
    (Subtype.ext (by simp [hf_zero]))).choose_spec.1.2 t)

/-- Real-part formula `(distinguishedLog f t).re = Real.log ‖f t‖` when `f` is continuous,
nonvanishing, and satisfies `f 0 = 1`. -/
theorem re_distinguishedLog {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_ne : ∀ t, f t ≠ 0) (hf_zero : f 0 = 1) (t : ℝ) :
    (distinguishedLog f t).re = Real.log ‖f t‖ := by
  rw [← exp_distinguishedLog hf_cont hf_ne hf_zero t, Complex.norm_exp, Real.log_exp]

/-- Uniqueness of the distinguished logarithm: any continuous `Φ : ℝ → ℂ` with `Φ 0 = 0` and
`Complex.exp (Φ t) = f t` for all `t` coincides with `distinguishedLog f`. -/
theorem eq_distinguishedLog_of_continuous_of_exp_eq {f Φ : ℝ → ℂ} (hΦ_cont : Continuous Φ)
    (hΦ_zero : Φ 0 = 0) (hΦ_exp : ∀ t, Complex.exp (Φ t) = f t) : Φ = distinguishedLog f := by
  have hf_eq : f = fun t ↦ Complex.exp (Φ t) := funext fun t ↦ (hΦ_exp t).symm
  have hf_cont : Continuous f := hf_eq ▸ Complex.continuous_exp.comp hΦ_cont
  have hf_ne : ∀ t, f t ≠ 0 := fun t ↦ hΦ_exp t ▸ Complex.exp_ne_zero (Φ t)
  have hf_zero : f 0 = 1 := by rw [← hΦ_exp 0, hΦ_zero, Complex.exp_zero]
  rw [distinguishedLog_eq_choose hf_cont hf_ne hf_zero]
  exact congrArg DFunLike.coe (((Complex.isCoveringMap_exp).existsUnique_continuousMap_lifts
    ⟨fun t ↦ ⟨f t, hf_ne t⟩, hf_cont.subtype_mk _⟩ (0 : ℝ) (0 : ℂ)
    (Subtype.ext (by simp [hf_zero]))).choose_spec.2
    ⟨Φ, hΦ_cont⟩ ⟨hΦ_zero, funext fun t ↦ Subtype.ext (hΦ_exp t)⟩)

/-- For continuous `Φ : ℝ → ℂ` with `Φ 0 = 0`, `distinguishedLog (t ↦ exp (Φ t)) = Φ`. -/
theorem distinguishedLog_exp_of_continuous {Φ : ℝ → ℂ} (hΦ_cont : Continuous Φ)
    (hΦ_zero : Φ 0 = 0) : distinguishedLog (fun t ↦ Complex.exp (Φ t)) = Φ :=
  (eq_distinguishedLog_of_continuous_of_exp_eq hΦ_cont hΦ_zero (fun _ ↦ rfl)).symm

private lemma eq_zero_on_Icc_of_exp_eq_one {d : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hd_cont : ContinuousOn d (Icc (-T) T)) (hd_zero : d 0 = 0)
    (hd_exp : ∀ t ∈ Icc (-T) T, Complex.exp (d t) = 1) : ∀ t ∈ Icc (-T) T, d t = 0 := by
  have h0_mem : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, by linarith⟩
  let q : ℝ → ℝ := fun t ↦ (d t).im / (2 * Real.pi)
  have hq_cont : ContinuousOn q (Icc (-T) T) :=
    (Complex.continuous_im.comp_continuousOn hd_cont).div_const _
  have hq_zero : q 0 = 0 := by simp [q, hd_zero]
  have hq_int : ∀ t ∈ Icc (-T) T, ∃ k : ℤ, d t = k * (2 * Real.pi * Complex.I) ∧ q t = k :=
    fun t ht ↦ by
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hd_exp t ht)
      have him : (d t).im = k * (2 * Real.pi) := by rw [hk]; simp [mul_assoc]
      refine ⟨k, hk, ?_⟩
      rw [div_eq_iff (mul_ne_zero two_ne_zero Real.pi_ne_zero)]; simpa [q] using him
  intro t ht
  obtain ⟨k, hdt, hqt⟩ := hq_int t ht
  suffices hk0 : k = 0 by simp [hdt, hk0]
  by_contra hk_ne
  rcases lt_or_gt_of_ne hk_ne with hk_neg | hk_pos
  · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
    obtain ⟨s, hs, hqs⟩ := isPreconnected_Icc.intermediate_value ht h0_mem hq_cont
      (show (-1 / 2 : ℝ) ∈ Icc (q t) (q 0) by rw [hqt, hq_zero]; exact ⟨by linarith, by norm_num⟩)
    obtain ⟨m, -, hqm⟩ := hq_int s hs
    have hm : (2 * m : ℤ) = -1 := by exact_mod_cast (by linarith [hqs, hqm] : (2 * (m : ℝ)) = -1)
    omega
  · have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
    obtain ⟨s, hs, hqs⟩ := isPreconnected_Icc.intermediate_value h0_mem ht hq_cont
      (show (1 / 2 : ℝ) ∈ Icc (q 0) (q t) by rw [hq_zero, hqt]; exact ⟨by norm_num, by linarith⟩)
    obtain ⟨m, -, hqm⟩ := hq_int s hs
    have hm : (2 * m : ℤ) = 1 := by exact_mod_cast (by linarith [hqs, hqm] : (2 * (m : ℝ)) = 1)
    omega

/-- Uniform convergence on `[-T, T]` (`0 ≤ T`) of continuous nonvanishing functions `f_seq n`
anchored at `1` implies uniform convergence on `[-T, T]` of their distinguished logarithms. -/
theorem tendstoUniformlyOn_distinguishedLog_Icc {f_seq : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    (hf_seq_cont : ∀ n, Continuous (f_seq n)) (hf_seq_ne : ∀ n t, f_seq n t ≠ 0)
    (hf_seq_zero : ∀ n, f_seq n 0 = 1) (hf_cont : Continuous f) (hf_ne : ∀ t, f t ≠ 0)
    (hf_zero : f 0 = 1) {T : ℝ} (hT : 0 ≤ T)
    (h_unif : TendstoUniformlyOn f_seq f Filter.atTop (Set.Icc (-T) T)) :
    TendstoUniformlyOn (fun n ↦ distinguishedLog (f_seq n)) (distinguishedLog f)
      Filter.atTop (Set.Icc (-T) T) := by
  obtain ⟨t₀, -, ht₀_min⟩ := (isCompact_Icc (a := -T) (b := T)).exists_isMinOn
    (nonempty_Icc.mpr (by linarith)) (continuous_norm.comp hf_cont).continuousOn
  have hm_pos : 0 < ‖f t₀‖ := norm_pos_iff.mpr (hf_ne t₀)
  rw [Metric.tendstoUniformlyOn_iff] at h_unif ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp (continuousAt_clog Complex.one_mem_slitPlane) ε hε
  set δ : ℝ := min (1 / 2) δ₁
  have hδ_pos : 0 < δ := lt_min (by norm_num) hδ₁_pos
  filter_upwards [h_unif (δ * ‖f t₀‖) (mul_pos hδ_pos hm_pos)] with n hn t ht
  let w : ℝ → ℂ := fun s ↦ f_seq n s / f s
  have hw_dist : ∀ s ∈ Icc (-T) T, ‖w s - 1‖ < δ := fun s hs ↦ by
    rw [show w s - 1 = (f_seq n s - f s) / f s from div_sub_one (hf_ne s), norm_div,
      div_lt_iff₀ (norm_pos_iff.mpr (hf_ne s))]
    have hns : ‖f_seq n s - f s‖ < δ * ‖f t₀‖ := by simpa [dist_eq_norm, norm_sub_rev] using hn s hs
    exact hns.trans_le (mul_le_mul_of_nonneg_left (ht₀_min hs) hδ_pos.le)
  have hw_slit : ∀ s ∈ Icc (-T) T, w s ∈ Complex.slitPlane := fun s hs ↦ by
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    have hlt : ‖w s - 1‖ < 1 / 2 := (hw_dist s hs).trans_le (min_le_left _ _)
    have hre := neg_le_of_abs_le (Complex.abs_re_le_norm (w s - 1))
    simp only [Complex.sub_re, Complex.one_re] at hre; linarith
  let d : ℝ → ℂ := fun s ↦ distinguishedLog (f_seq n) s - distinguishedLog f s - Complex.log (w s)
  have hd_cont : ContinuousOn d (Icc (-T) T) :=
    ((continuous_distinguishedLog (hf_seq_cont n) (hf_seq_ne n) (hf_seq_zero n)).sub
      (continuous_distinguishedLog hf_cont hf_ne hf_zero)).continuousOn.sub
      (((hf_seq_cont n).div hf_cont hf_ne).continuousOn.clog hw_slit)
  have hd_zero : d 0 = 0 := by
    simp [d, w, distinguishedLog_zero (hf_seq_cont n) (hf_seq_ne n) (hf_seq_zero n),
      distinguishedLog_zero hf_cont hf_ne hf_zero, hf_seq_zero n, hf_zero]
  have hd_exp : ∀ s ∈ Icc (-T) T, Complex.exp (d s) = 1 := fun s _ ↦ by
    have hws_ne : w s ≠ 0 := div_ne_zero (hf_seq_ne n s) (hf_ne s)
    simp only [d, Complex.exp_sub, exp_distinguishedLog (hf_seq_cont n) (hf_seq_ne n)
      (hf_seq_zero n) s, exp_distinguishedLog hf_cont hf_ne hf_zero s, Complex.exp_log hws_ne]
    exact div_self hws_ne
  have hdiff_eq : distinguishedLog (f_seq n) t - distinguishedLog f t = Complex.log (w t) :=
    sub_eq_zero.mp (eq_zero_on_Icc_of_exp_eq_one hT hd_cont hd_zero hd_exp t ht)
  have hlog_lt : dist (Complex.log (w t)) (Complex.log 1) < ε :=
    hδ₁ ((dist_eq_norm (w t) 1).trans_lt ((hw_dist t ht).trans_le (min_le_right _ _)))
  rw [Complex.log_one, dist_zero_right] at hlog_lt
  rwa [dist_eq_norm, norm_sub_rev, hdiff_eq]

/-- Uniform convergence on every compact interval `[-T, T]` (`0 ≤ T`) of continuous nonvanishing
functions `f_seq n` anchored at `1` implies pointwise convergence of their distinguished
logarithms. -/
theorem tendsto_distinguishedLog {f_seq : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    (hf_seq_cont : ∀ n, Continuous (f_seq n)) (hf_seq_ne : ∀ n t, f_seq n t ≠ 0)
    (hf_seq_zero : ∀ n, f_seq n 0 = 1) (hf_cont : Continuous f) (hf_ne : ∀ t, f t ≠ 0)
    (hf_zero : f 0 = 1)
    (h_unif : ∀ T : ℝ, 0 ≤ T → TendstoUniformlyOn f_seq f Filter.atTop (Set.Icc (-T) T))
    (t : ℝ) :
    Filter.Tendsto (fun n ↦ distinguishedLog (f_seq n) t) Filter.atTop
      (nhds (distinguishedLog f t)) :=
  (tendstoUniformlyOn_distinguishedLog_Icc hf_seq_cont hf_seq_ne hf_seq_zero hf_cont hf_ne hf_zero
    (abs_nonneg t) (h_unif |t| (abs_nonneg t))).tendsto_at ⟨neg_abs_le t, le_abs_self t⟩

/-! ### Characteristic functions of distribution functions and compact-uniform convergence -/

/-- Characteristic function `f(t) = ∫ e^{itx} dF(x)` of a distribution function `F : ℝ → ℝ`,
defined as `fourierStieltjes F t`. -/
noncomputable def charFunCdf (F : ℝ → ℝ) (t : ℝ) : ℂ := fourierStieltjes F t

theorem charFunCdf_def (F : ℝ → ℝ) (t : ℝ) : charFunCdf F t = fourierStieltjes F t := (rfl)

/-- For any cumulative distribution function `hF : IsCdf F`, `charFunCdf F` coincides with
`MeasureTheory.charFun (cdfProbabilityMeasure hF : Measure ℝ)`. -/
theorem charFunCdf_eq_charFun {F : ℝ → ℝ} (hF : IsCdf F) (t : ℝ) :
    charFunCdf F t = MeasureTheory.charFun (cdfProbabilityMeasure hF : Measure ℝ) t := by
  rw [charFunCdf_def, fourierStieltjes_def, stieltjesIntegral_eq_integral_of_isCdf hF,
    coe_cdfProbabilityMeasure, charFun_apply_real]

/-- Continuity of `charFunCdf F` on `ℝ`. -/
@[fun_prop]
theorem continuous_charFunCdf (F : ℝ → ℝ) : Continuous (charFunCdf F) :=
  continuous_fourierStieltjes F

/-- Normalization `charFunCdf F 0 = 1` for every cumulative distribution function `F`. -/
theorem charFunCdf_zero {F : ℝ → ℝ} (hF : IsCdf F) : charFunCdf F 0 = 1 := by
  rw [charFunCdf_def, fourierStieltjes_zero (isRightContBVZeroAtBot_of_isCdf hF),
    limAtTop_of_isCdf hF, Complex.ofReal_one]

/-- Norm bound `‖charFunCdf F t‖ ≤ 1` for every cumulative distribution function `F`. -/
theorem norm_charFunCdf_le_one {F : ℝ → ℝ} (hF : IsCdf F) (t : ℝ) : ‖charFunCdf F t‖ ≤ 1 := by
  rw [charFunCdf_eq_charFun hF]; exact MeasureTheory.norm_charFun_le_one t

/-- Two cumulative distribution functions with identical characteristic functions are equal. -/
theorem eq_of_charFunCdf_eq {F₁ F₂ : ℝ → ℝ} (hF₁ : IsCdf F₁) (hF₂ : IsCdf F₂)
    (h : ∀ t : ℝ, charFunCdf F₁ t = charFunCdf F₂ t) : F₁ = F₂ :=
  (isRightContBVZeroAtBot_of_isCdf hF₁).eq_of_fourierStieltjes_eq
    (isRightContBVZeroAtBot_of_isCdf hF₂) h

/-- Weak convergence of probability measures on `ℝ` implies pointwise convergence of their
characteristic functions. -/
theorem tendsto_charFun_of_tendsto_probabilityMeasure
    {μ_seq : ℕ → MeasureTheory.ProbabilityMeasure ℝ} {μ : MeasureTheory.ProbabilityMeasure ℝ}
    (hμ : Filter.Tendsto μ_seq Filter.atTop (nhds μ)) (t : ℝ) :
    Filter.Tendsto (fun n ↦ MeasureTheory.charFun (μ_seq n : MeasureTheory.Measure ℝ) t)
      Filter.atTop (nhds (MeasureTheory.charFun (μ : MeasureTheory.Measure ℝ) t)) :=
  MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hμ t

private lemma norm_exp_mul_I_sub_le (s t x : ℝ) :
    ‖Complex.exp (↑t * ↑x * Complex.I) - Complex.exp (↑s * ↑x * Complex.I)‖ ≤ |t - s| * |x| := by
  have hfact : Complex.exp (↑t * ↑x * Complex.I) - Complex.exp (↑s * ↑x * Complex.I) =
      Complex.exp (↑s * ↑x * Complex.I) * (Complex.exp (Complex.I * ↑((t - s) * x)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2
    simp only [Complex.ofReal_mul, Complex.ofReal_sub]; ring
  have h1 : ‖Complex.exp (↑s * ↑x * Complex.I)‖ = 1 := by
    simpa [Complex.ofReal_mul] using Complex.norm_exp_ofReal_mul_I (s * x)
  rw [hfact, norm_mul, h1, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (by rw [Real.norm_eq_abs, abs_mul])

private lemma norm_exp_mul_I_sub_le_two (s t x : ℝ) :
    ‖Complex.exp (↑t * ↑x * Complex.I) - Complex.exp (↑s * ↑x * Complex.I)‖ ≤ 2 := by
  have h1 : ‖Complex.exp (↑t * ↑x * Complex.I)‖ = 1 := by
    simpa [Complex.ofReal_mul] using Complex.norm_exp_ofReal_mul_I (t * x)
  have h2 : ‖Complex.exp (↑s * ↑x * Complex.I)‖ = 1 := by
    simpa [Complex.ofReal_mul] using Complex.norm_exp_ofReal_mul_I (s * x)
  linarith [norm_sub_le (Complex.exp (↑t * ↑x * Complex.I)) (Complex.exp (↑s * ↑x * Complex.I))]

private lemma integrable_exp_mul_I (r : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (fun x : ℝ ↦ Complex.exp (↑r * ↑x * Complex.I)) ν :=
  Integrable.mono' (integrable_const (1 : ℝ)) (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun x ↦ by
      simpa [Complex.ofReal_mul] using (Complex.norm_exp_ofReal_mul_I (r * x)).le)

private lemma uniformEquicontinuous_charFun_of_tight {ν : ℕ → Measure ℝ}
    [∀ n, IsProbabilityMeasure (ν n)] (htight : IsTightMeasureSet (Set.range ν)) :
    UniformEquicontinuous (fun n (t : ℝ) ↦ charFun (ν n) t) := by
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  obtain ⟨K, hK_comp, hK_compl⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    htight (ENNReal.ofReal (ε / 6)) (ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨M, hM_bound⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ)
  set M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  have hK_le : ∀ x ∈ K, |x| ≤ M' := fun x hx ↦
    (by simpa [Real.norm_eq_abs] using hM_bound hx : |x| ≤ M).trans (le_max_left M 0)
  refine ⟨ε / (3 * (M' + 1)), by positivity, fun {s t} hst n ↦ ?_⟩
  have hst' : |t - s| < ε / (3 * (M' + 1)) := by simpa [Real.dist_eq, abs_sub_comm] using hst
  have hdiff : charFun (ν n) t - charFun (ν n) s =
      ∫ x, (Complex.exp (↑t * ↑x * Complex.I) - Complex.exp (↑s * ↑x * Complex.I)) ∂(ν n) := by
    rw [charFun_apply_real, charFun_apply_real,
      ← integral_sub (integrable_exp_mul_I t (ν n)) (integrable_exp_mul_I s (ν n))]
  let g : ℝ → ℝ := fun x ↦ ‖Complex.exp (↑t * ↑x * Complex.I) - Complex.exp (↑s * ↑x * Complex.I)‖
  have hg_int : Integrable g (ν n) :=
    Integrable.mono' (integrable_const (2 : ℝ)) (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_exp_mul_I_sub_le_two s t x)
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have h_on_K : ∫ x in K, g x ∂(ν n) ≤ |t - s| * M' := by
    calc
      ∫ x in K, g x ∂(ν n) ≤ ∫ _ in K, |t - s| * M' ∂(ν n) :=
        setIntegral_mono_on hg_int.integrableOn integrableOn_const hK_meas fun x hx ↦
          (norm_exp_mul_I_sub_le s t x).trans
            (mul_le_mul_of_nonneg_left (hK_le x hx) (abs_nonneg _))
      _ = (ν n).real K * (|t - s| * M') := by simp
      _ ≤ 1 * (|t - s| * M') := by
        gcongr; exact (measureReal_mono (Set.subset_univ K)).trans_eq probReal_univ
      _ = |t - s| * M' := one_mul _
  have h_on_Kc : ∫ x in Kᶜ, g x ∂(ν n) ≤ ε / 3 := by
    have h_meas_le : (ν n).real Kᶜ ≤ ε / 6 := by
      rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 6)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK_compl (ν n) ⟨n, rfl⟩)
    calc
      ∫ x in Kᶜ, g x ∂(ν n) ≤ ∫ _ in Kᶜ, (2 : ℝ) ∂(ν n) :=
        setIntegral_mono_on hg_int.integrableOn integrableOn_const hK_meas.compl
          fun x _ ↦ norm_exp_mul_I_sub_le_two s t x
      _ = (ν n).real Kᶜ * 2 := by simp
      _ ≤ (ε / 6) * 2 := by gcongr
      _ = ε / 3 := by ring
  have hM1_pos : 0 < M' + 1 := by linarith
  have hKM : |t - s| * M' < ε / 3 := by
    calc
      |t - s| * M' ≤ |t - s| * (M' + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < (ε / (3 * (M' + 1))) * (M' + 1) := mul_lt_mul_of_pos_right hst' hM1_pos
      _ = ε / 3 := by field_simp
  rw [dist_eq_norm, norm_sub_rev, hdiff]
  calc
    ‖∫ x, (Complex.exp (↑t * ↑x * Complex.I) - Complex.exp (↑s * ↑x * Complex.I)) ∂(ν n)‖
      ≤ ∫ x, g x ∂(ν n) := norm_integral_le_integral_norm _
    _ = (∫ x in K, g x ∂(ν n)) + ∫ x in Kᶜ, g x ∂(ν n) := (integral_add_compl hK_meas hg_int).symm
    _ < ε / 3 + ε / 3 := add_lt_add_of_lt_of_le (h_on_K.trans_lt hKM) h_on_Kc
    _ < ε := by linarith

/-- Weak convergence of probability measures on `ℝ` implies uniform convergence of their
characteristic functions on every compact interval `[-T, T]`. -/
theorem tendstoUniformlyOn_charFun_Icc
    {μ_seq : ℕ → MeasureTheory.ProbabilityMeasure ℝ} {μ : MeasureTheory.ProbabilityMeasure ℝ}
    (hμ : Filter.Tendsto μ_seq Filter.atTop (nhds μ)) (T : ℝ) :
    TendstoUniformlyOn (fun n (t : ℝ) ↦ MeasureTheory.charFun (μ_seq n : MeasureTheory.Measure ℝ) t)
      (MeasureTheory.charFun (μ : MeasureTheory.Measure ℝ)) Filter.atTop (Set.Icc (-T) T) := by
  have hpt := tendsto_charFun_of_tendsto_probabilityMeasure hμ
  have hunif := uniformEquicontinuous_charFun_of_tight
    (isTightMeasureSet_of_tendsto_charFun MeasureTheory.continuous_charFun.continuousAt hpt)
  let F : ℕ → Icc (-T) T → ℂ := fun n x ↦ charFun (μ_seq n : Measure ℝ) (x : ℝ)
  have heq : Equicontinuous F := fun x U hU ↦
    continuous_subtype_val.continuousAt (hunif.equicontinuous (x : ℝ) U hU)
  have : CompactSpace (Icc (-T) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact UniformFun.tendsto_iff_tendstoUniformly.mp
    ((heq.tendsto_uniformFun_iff_pi atTop (charFun (μ : Measure ℝ) ∘ Subtype.val)).mpr
      (tendsto_pi_nhds.mpr fun x ↦ hpt (x : ℝ)))

/-- Weak convergence of cumulative distribution functions implies pointwise convergence of their
characteristic functions. -/
theorem tendsto_charFunCdf_of_weaklyConvergesBV {F_seq : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hw : WeaklyConvergesBV F_seq F) (t : ℝ) :
    Filter.Tendsto (fun n ↦ charFunCdf (F_seq n) t) Filter.atTop (nhds (charFunCdf F t)) :=
  hw.tendsto_fourierStieltjes t

/-- Weak convergence of cumulative distribution functions implies uniform convergence of their
characteristic functions on every compact interval `[-T, T]`. -/
theorem tendstoUniformlyOn_charFunCdf_Icc {F_seq : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hFn : ∀ n, IsCdf (F_seq n)) (hF : IsCdf F) (hw : WeaklyConvergesBV F_seq F) (T : ℝ) :
    TendstoUniformlyOn (fun n ↦ charFunCdf (F_seq n)) (charFunCdf F) Filter.atTop
      (Set.Icc (-T) T) := by
  have hμ := (weaklyConvergesBV_iff_tendsto_probabilityMeasure hFn hF).mp hw
  have hunif := tendstoUniformlyOn_charFun_Icc hμ T
  simpa only [fun n t ↦ (charFunCdf_eq_charFun (hFn n) t).symm,
    show MeasureTheory.charFun (cdfProbabilityMeasure hF : Measure ℝ) = charFunCdf F
      from funext fun t ↦ (charFunCdf_eq_charFun hF t).symm] using hunif

end Papers.arxiv_2204_13667
