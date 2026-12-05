module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bobkov, Gennadiy Chistyakov,
   Friedrich Götze, "Richter's local limit theorem, its refinement, and related results",
   arXiv:2208.09534 (arXiv:2208.09534v2), https://arxiv.org/abs/2208.09534, DOI:
   https://doi.org/10.1007/s10986-023-09598-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09534.StronglySubgaussian
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Variance-Density Uncertainty, Tail Characteristic-Function Supremum, and Statuljavičus's Bound

Formalizes Remark 2.3 ((2.7)), Display (3.2) and its convolution-power extension, and Proposition
3.2 (Statuljavičus's inequality, (3.3)) of S. G. Bobkov, G. P. Chistyakov, and F. Götze, *Richter's
local limit theorem, its refinement, and related results* (`arXiv:2208.09534v2`), under standard
Lean axioms.

## Main declarations

- `one_div_two_sqrt_three_sqrt_variance_le_of_pdf_ae_le`,
  `one_div_twelve_sqrt_variance_le_of_pdf_ae_le`: sharp bound $1 / (2\sqrt{3}\,\sigma) \le M$ and
  bound $1 / (12\,\sigma) \le M$, attained on `uniformMeasure` and `stdUniformLaw`.
- `charFunSupAway`, `charFunSupAway_lt_one_of_absolutelyContinuous`,
  `charFunSupAway_lt_one_of_convolutionPower_absolutelyContinuous`: tail modulus supremum and
  strict bound $< 1$ for $\varepsilon > 0$.
- `charFunSupAway_map_le_exp_statuljavicus`, `norm_charFun_map_le_exp_statuljavicus`:
  Statuljavičus's characteristic-function decay inequality with constant $96$.

## Source correspondence

- `main.tex`:
  - Remark 2.3, (2.7) (lines 522–542): `pos_of_rnDeriv_ae_le`, `pos_of_pdf_ae_le`,
    `abs_tail_sub_le_of_rnDeriv_ae_le`, `one_sub_two_mul_le_tail_of_rnDeriv_ae_le`,
    `one_div_twelve_le_sq_mul_variance_of_rnDeriv_ae_le`, `variance_pos_of_rnDeriv_ae_le`,
    `variance_pos_of_pdf_ae_le`, `one_div_two_sqrt_three_sqrt_variance_le_of_rnDeriv_ae_le`,
    `one_div_two_sqrt_three_sqrt_variance_le_of_pdf_ae_le`,
    `one_div_twelve_sqrt_variance_le_of_rnDeriv_ae_le`,
    `one_div_twelve_sqrt_variance_le_of_pdf_ae_le`, `eLpNormEssSup_pdf_id_uniformMeasure`,
    `eLpNormEssSup_pdf_id_uniformMeasure_eq_sharp`,
    `uniformMeasure_inv_sub_ne_one_div_twelve_sqrt_variance`, `eLpNormEssSup_pdf_id_stdUniformLaw`,
    `stdUniformLaw_sharp_uncertainty_eq`, `stdUniformLaw_ne_one_div_twelve_sqrt_variance`.
  - Display (3.2) and convolution-power remark (lines 595–608): `charFunSupAway`,
    `charFunSupAway_def`, `norm_charFun_le_charFunSupAway`, `charFunSupAway_le_iff`,
    `charFunSupAway_nonneg`, `charFunSupAway_le_one`, `charFunSupAway_anti`,
    `tendsto_charFun_cocompact_of_absolutelyContinuous`,
    `norm_charFun_lt_one_of_absolutelyContinuous`, `exists_norm_charFun_eq_charFunSupAway`,
    `charFunSupAway_lt_one_of_absolutelyContinuous`, `charFunSupAway_map_lt_one`,
    `charFunSupAway_lt_one_of_convolutionPower_absolutelyContinuous`,
    `charFunSupAway_map_lt_one_of_convolutionPower_absolutelyContinuous`.
  - Proposition 3.2, (3.3) (lines 613–620): `norm_charFun_le_exp_statuljavicus_of_rnDeriv_ae_le`,
    `charFunSupAway_le_exp_statuljavicus_of_rnDeriv_ae_le`,
    `norm_charFun_map_le_exp_statuljavicus`, `charFunSupAway_map_le_exp_statuljavicus`.

## Formalization Notes

In `arXiv:2208.09534v2`, Remark 2.3 (lines 522–542) proves $\sigma^2 \ge 1 / 12$ under $M(\xi) = 1$
(yielding $M(\xi) \ge 1 / (2\sqrt{3}\,\sigma)$), states the valid weaker bound $M(\xi) \ge 1 /
(12\,\sigma)$ in (2.7), and remarks on line 529 that equality holds on bounded intervals $(a, b)$.
For $a < b$, `uniformMeasure a b` attains $1 / (2\sqrt{3}\,\sigma) = (b - a)^{-1}$, whereas
$(b - a)^{-1} \ne 1 / (12\,\sigma)$ (`uniformMeasure_inv_sub_ne_one_div_twelve_sqrt_variance`,
`stdUniformLaw_ne_one_div_twelve_sqrt_variance`).
-/

public section

namespace Papers.arxiv_2208_09534

open Complex Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

section UncertaintyBound

private lemma measure_le_ofReal_mul_volume {μ : Measure ℝ} [IsFiniteMeasure μ] {M : ℝ}
    (hμ : μ ≪ volume) (hM : μ.rnDeriv volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M) {s : Set ℝ}
    (hs : MeasurableSet s) : μ s ≤ ENNReal.ofReal M * volume s := by
  calc μ s = (volume.withDensity (μ.rnDeriv volume)) s := by
        rw [Measure.withDensity_rnDeriv_eq μ volume hμ]
    _ ≤ ∫⁻ _ in s, ENNReal.ofReal M :=
        (withDensity_apply _ hs).trans_le (setLIntegral_mono_ae' hs (hM.mono fun _ hx _ ↦ hx))
    _ = ENNReal.ofReal M * volume s := by rw [setLIntegral_const, mul_comm]

/-- Any real a.e. upper bound on the Lebesgue Radon-Nikodym derivative of `μ` is positive. -/
theorem pos_of_rnDeriv_ae_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ}
    (hμ : μ ≪ volume) (hM : μ.rnDeriv volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M) : 0 < M := by
  by_contra hle
  have h1 : μ Set.univ ≤ 0 := by
    simpa [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hle)] using
      measure_le_ofReal_mul_volume hμ hM MeasurableSet.univ
  exact one_ne_zero ((measure_univ (μ := μ)) ▸ nonpos_iff_eq_zero.mp h1)

/-- Any real a.e. upper bound on the Lebesgue probability density of `X` is strictly positive. -/
theorem pos_of_pdf_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} [hPDF : HasPDF X P volume] {M : ℝ}
    (hM : pdf X P volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M) : 0 < M := by
  have := (Measure.isProbabilityMeasure_map_iff hPDF.aemeasurable).mpr ‹_›
  exact pos_of_rnDeriv_ae_le hPDF.absolutelyContinuous (by simpa [pdf_def] using hM)

/-- Tail Lipschitz bound `|μ.real {r₁ ≤ |x - c|} - μ.real {r₂ ≤ |x - c|}| ≤ 2 * M * |r₁ - r₂|`. -/
theorem abs_tail_sub_le_of_rnDeriv_ae_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ}
    (hμ : μ ≪ volume) (hM : μ.rnDeriv volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M)
    (c : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    |μ.real {x : ℝ | r₁ ≤ |x - c|} - μ.real {x : ℝ | r₂ ≤ |x - c|}| ≤ 2 * M * |r₁ - r₂| := by
  have hM_nn : 0 ≤ M := (pos_of_rnDeriv_ae_le hμ hM).le
  wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
  · rw [abs_sub_comm, abs_sub_comm r₁ r₂]; exact this hr₂ hr₁ (le_of_not_ge hle)
  have hmeas_abs : Measurable fun x : ℝ ↦ |x - c| := by fun_prop
  have hmeas₁ : MeasurableSet {x : ℝ | r₁ ≤ |x - c|} := measurableSet_le measurable_const hmeas_abs
  have hmeas₂ : MeasurableSet {x : ℝ | r₂ ≤ |x - c|} := measurableSet_le measurable_const hmeas_abs
  have hsub : {x : ℝ | r₂ ≤ |x - c|} ⊆ {x : ℝ | r₁ ≤ |x - c|} := fun _ hx ↦ hle.trans hx
  have hdiff_sub : {x : ℝ | r₁ ≤ |x - c|} \ {x : ℝ | r₂ ≤ |x - c|} ⊆
      Set.Icc (c - r₂) (c - r₁) ∪ Set.Icc (c + r₁) (c + r₂) := fun x ⟨hx₁, hx₂⟩ ↦ by
    simp only [Set.mem_ofPred_eq, not_le] at hx₁ hx₂
    rcases le_total c x with hcx | hcx
    · rw [abs_of_nonneg (sub_nonneg.mpr hcx)] at hx₁ hx₂; exact Or.inr ⟨by linarith, by linarith⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hcx)] at hx₁ hx₂; exact Or.inl ⟨by linarith, by linarith⟩
  have hvol : volume ({x : ℝ | r₁ ≤ |x - c|} \ {x : ℝ | r₂ ≤ |x - c|}) ≤
      ENNReal.ofReal (2 * (r₂ - r₁)) := by
    refine (measure_mono hdiff_sub).trans ((measure_union_le _ _).trans_eq ?_)
    rw [Real.volume_Icc, Real.volume_Icc, show c - r₁ - (c - r₂) = r₂ - r₁ by ring,
      show c + r₂ - (c + r₁) = r₂ - r₁ by ring,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hle) (sub_nonneg.mpr hle), two_mul]
  have hμ_diff : μ ({x : ℝ | r₁ ≤ |x - c|} \ {x : ℝ | r₂ ≤ |x - c|}) ≤
      ENNReal.ofReal (2 * M * (r₂ - r₁)) :=
    (measure_le_ofReal_mul_volume hμ hM (hmeas₁.diff hmeas₂)).trans
      ((mul_le_mul_right hvol _).trans_eq (by rw [← ENNReal.ofReal_mul hM_nn]; ring_nf))
  rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hsub)), (measureReal_sdiff hsub hmeas₂).symm,
    show |r₁ - r₂| = r₂ - r₁ by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ_diff).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Centered tail lower bound `1 - 2 * M * r ≤ μ.real {x | r ≤ |x - c|}` for `r ≥ 0`. -/
theorem one_sub_two_mul_le_tail_of_rnDeriv_ae_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {M : ℝ} (hμ : μ ≪ volume) (hM : μ.rnDeriv volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M)
    (c : ℝ) {r : ℝ} (hr : 0 ≤ r) : 1 - 2 * M * r ≤ μ.real {x : ℝ | r ≤ |x - c|} := by
  have hlip := abs_tail_sub_le_of_rnDeriv_ae_le hμ hM c le_rfl hr
  rw [show {x : ℝ | (0 : ℝ) ≤ |x - c|} = Set.univ by ext x; simp, probReal_univ, zero_sub, abs_neg,
    abs_of_nonneg hr] at hlip
  linarith [(le_abs_self _).trans hlip]

private lemma lintegral_sq_lower_of_tail_linear {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {h : ℝ → ℝ} (hh_nn : ∀ x, 0 ≤ h x) (hh_meas : Measurable h) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (htail : ∀ u, 0 < u → u ≤ a / b → a - b * u ≤ ν.real {x | u ≤ h x}) :
    ENNReal.ofReal (a ^ 3 / (3 * b ^ 2)) ≤ ∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂ν := by
  have hg_nn : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ 2 * u :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu ↦ by linarith [mem_Ioi.mp hu])
  have hlc := lintegral_comp_eq_lintegral_meas_le_mul ν (f := h) (g := fun u : ℝ ↦ 2 * u)
    (ae_of_all _ hh_nn) hh_meas.aemeasurable
    (fun t _ ↦ (by fun_prop : Continuous fun u : ℝ ↦ 2 * u).intervalIntegrable 0 t) hg_nn
  have h_eval : ∀ x : ℝ, ∫ u in (0 : ℝ)..h x, 2 * u = h x ^ 2 := fun x ↦ by
    have hp := integral_pow (a := (0 : ℝ)) (b := h x) 1; simp only [pow_one, Nat.cast_one] at hp
    rw [intervalIntegral.integral_const_mul, hp]; ring
  simp only [h_eval] at hlc; rw [hlc]
  set U : ℝ := a / b; have hU_pos : 0 < U := div_pos ha hb
  have h1_nn : ∀ u ≤ U, 0 ≤ a - b * u := fun u huU ↦ by
    nlinarith [mul_div_cancel₀ a hb.ne', mul_le_mul_of_nonneg_left huU hb.le]
  have hcont : Continuous (fun u : ℝ ↦ (a - b * u) * (2 * u)) := by fun_prop
  have hnn_on : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 U)] fun u ↦ (a - b * u) * (2 * u) :=
    (ae_restrict_iff' measurableSet_Ioc).mpr
      (ae_of_all _ fun u ⟨hu0, huU⟩ ↦ mul_nonneg (h1_nn u huU) (by linarith))
  have h_poly : ∫ u in (0 : ℝ)..U, (a - b * u) * (2 * u) = a ^ 3 / (3 * b ^ 2) := by
    have hderiv : ∀ u ∈ Set.uIcc 0 U,
        HasDerivAt (fun v : ℝ ↦ a * v ^ 2 - 2 * b * v ^ 3 / 3) ((a - b * u) * (2 * u)) u :=
      fun u _ ↦ (((hasDerivAt_pow 2 u).const_mul a).congr_deriv
        (show a * (2 * u ^ (2 - 1)) = 2 * a * u by ring) |>.sub
          ((((hasDerivAt_pow 3 u).const_mul (2 * b)).div_const 3).congr_deriv
            (show 2 * b * (3 * u ^ (3 - 1)) / 3 = 2 * b * u ^ 2 by ring))).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 U)]
    dsimp only [U]; field_simp [hb.ne']; ring
  rw [← h_poly, intervalIntegral.integral_of_le hU_pos.le,
    ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc hnn_on]
  refine (setLIntegral_mono' measurableSet_Ioc fun u ⟨hu0, huU⟩ ↦ ?_).trans
    (lintegral_mono_set Set.Ioc_subset_Ioi_self)
  rw [ENNReal.ofReal_mul (h1_nn u huU)]
  exact mul_le_mul' ((ENNReal.ofReal_le_ofReal (htail u hu0 huU)).trans_eq
    (ENNReal.ofReal_toReal (measure_ne_top ν _))) le_rfl

/-- Sharp quadratic variance-density bound `1 / 12 ≤ M ^ 2 * variance id μ`. -/
theorem one_div_twelve_le_sq_mul_variance_of_rnDeriv_ae_le {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {M : ℝ} (hμ : μ ≪ volume)
    (hM : μ.rnDeriv volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M) (hmem : MemLp id 2 μ) :
    1 / 12 ≤ M ^ 2 * variance id μ := by
  have hM_pos : 0 < M := pos_of_rnDeriv_ae_le hμ hM; let m : ℝ := ∫ x, x ∂μ
  have hlow := lintegral_sq_lower_of_tail_linear (ν := μ) (h := fun x : ℝ ↦ |x - m|)
    (fun _ ↦ abs_nonneg _) (by fun_prop) one_pos (by positivity : 0 < 2 * M)
    fun u hu0 _ ↦ one_sub_two_mul_le_tail_of_rnDeriv_ae_le hμ hM m hu0.le
  simp_rw [sq_abs] at hlow
  have hevar : ENNReal.ofReal (variance id μ) = ∫⁻ x, ENNReal.ofReal ((x - m) ^ 2) ∂μ := by
    rw [ofReal_variance hmem, evariance_eq_lintegral_ofReal]; rfl
  have h_le_var : 1 ^ 3 / (3 * (2 * M) ^ 2) ≤ variance id μ :=
    (ENNReal.ofReal_le_ofReal_iff (variance_nonneg id μ)).mp (hevar ▸ hlow)
  calc (1 : ℝ) / 12 = M ^ 2 * (1 ^ 3 / (3 * (2 * M) ^ 2)) := by field_simp [hM_pos.ne']; ring
    _ ≤ M ^ 2 * variance id μ := mul_le_mul_of_nonneg_left h_le_var (sq_nonneg M)

/-- Strict positivity of variance under a bounded Lebesgue Radon-Nikodym derivative. -/
theorem variance_pos_of_rnDeriv_ae_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ}
    (hμ : μ ≪ volume) (hM : μ.rnDeriv volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M)
    (hmem : MemLp id 2 μ) : 0 < variance id μ := by
  have h12 := one_div_twelve_le_sq_mul_variance_of_rnDeriv_ae_le hμ hM hmem
  by_contra hle; rw [le_antisymm (not_lt.mp hle) (variance_nonneg id μ), mul_zero] at h12
  norm_num at h12

/-- Strict positivity of variance for a square-integrable random variable with bounded density. -/
theorem variance_pos_of_pdf_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} [hPDF : HasPDF X P volume] {M : ℝ}
    (hM : pdf X P volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M) (hX : MemLp X 2 P) :
    0 < variance X P := by
  have := (Measure.isProbabilityMeasure_map_iff hPDF.aemeasurable).mpr ‹_›
  rw [← variance_id_map hPDF.aemeasurable]
  exact variance_pos_of_rnDeriv_ae_le hPDF.absolutelyContinuous (by simpa [pdf_def] using hM)
    ((memLp_map_measure_iff aestronglyMeasurable_id hPDF.aemeasurable).mpr hX)

/-- Sharp uncertainty bound `1 / (2 * √3 * √(variance id μ)) ≤ M`. -/
theorem one_div_two_sqrt_three_sqrt_variance_le_of_rnDeriv_ae_le {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {M : ℝ} (hμ : μ ≪ volume)
    (hM : μ.rnDeriv volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M) (hmem : MemLp id 2 μ) :
    1 / (2 * Real.sqrt 3 * Real.sqrt (variance id μ)) ≤ M := by
  have hM_pos : 0 < M := pos_of_rnDeriv_ae_le hμ hM
  have hvar_pos : 0 < variance id μ := variance_pos_of_rnDeriv_ae_le hμ hM hmem
  have h12 := one_div_twelve_le_sq_mul_variance_of_rnDeriv_ae_le hμ hM hmem
  have hden_pos : 0 < 2 * Real.sqrt 3 * Real.sqrt (variance id μ) := by positivity
  rw [div_le_iff₀ hden_pos]
  have hsq : 1 ≤ (M * (2 * Real.sqrt 3 * Real.sqrt (variance id μ))) ^ 2 :=
    (by linarith : (1 : ℝ) ≤ 12 * (M ^ 2 * variance id μ)).trans_eq (by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hvar_pos.le]; ring)
  nlinarith [mul_pos hM_pos hden_pos]

/-- Sharp uncertainty bound `1 / (2 * √3 * √(variance X P)) ≤ M` for `X`. -/
theorem one_div_two_sqrt_three_sqrt_variance_le_of_pdf_ae_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} [hPDF : HasPDF X P volume] {M : ℝ}
    (hM : pdf X P volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M) (hX : MemLp X 2 P) :
    1 / (2 * Real.sqrt 3 * Real.sqrt (variance X P)) ≤ M := by
  have := (Measure.isProbabilityMeasure_map_iff hPDF.aemeasurable).mpr ‹_›
  rw [← variance_id_map hPDF.aemeasurable]
  exact one_div_two_sqrt_three_sqrt_variance_le_of_rnDeriv_ae_le hPDF.absolutelyContinuous
    (by simpa [pdf_def] using hM)
    ((memLp_map_measure_iff aestronglyMeasurable_id hPDF.aemeasurable).mpr hX)

/-- Variance-density lower bound `1 / (12 * √(variance id μ)) ≤ M`. -/
theorem one_div_twelve_sqrt_variance_le_of_rnDeriv_ae_le {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {M : ℝ} (hμ : μ ≪ volume)
    (hM : μ.rnDeriv volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M) (hmem : MemLp id 2 μ) :
    1 / (12 * Real.sqrt (variance id μ)) ≤ M := by
  have hvar_pos : 0 < variance id μ := variance_pos_of_rnDeriv_ae_le hμ hM hmem
  have hsqrt3_le : 2 * Real.sqrt 3 ≤ 12 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  exact (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right hsqrt3_le (Real.sqrt_nonneg _))).trans
    (one_div_two_sqrt_three_sqrt_variance_le_of_rnDeriv_ae_le hμ hM hmem)

/-- Variance-density lower bound `1 / (12 * √(variance X P)) ≤ M` for `X`. -/
theorem one_div_twelve_sqrt_variance_le_of_pdf_ae_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} [hPDF : HasPDF X P volume] {M : ℝ}
    (hM : pdf X P volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M) (hX : MemLp X 2 P) :
    1 / (12 * Real.sqrt (variance X P)) ≤ M := by
  have := (Measure.isProbabilityMeasure_map_iff hPDF.aemeasurable).mpr ‹_›
  rw [← variance_id_map hPDF.aemeasurable]
  exact one_div_twelve_sqrt_variance_le_of_rnDeriv_ae_le hPDF.absolutelyContinuous
    (by simpa [pdf_def] using hM)
    ((memLp_map_measure_iff aestronglyMeasurable_id hPDF.aemeasurable).mpr hX)

private lemma sqrt_variance_id_uniformMeasure {a b : ℝ} (hab : a < b) :
    Real.sqrt (variance id (uniformMeasure a b)) = (b - a) / (2 * Real.sqrt 3) := by
  rw [variance_id_uniformMeasure hab, show (12 : ℝ) = (2 * Real.sqrt 3) ^ 2 by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num, ← div_pow, Real.sqrt_sq (by positivity)]

/-- Essential supremum of the Lebesgue density of `uniformMeasure a b` for `a < b`. -/
theorem eLpNormEssSup_pdf_id_uniformMeasure {a b : ℝ} (hab : a < b) :
    eLpNormEssSup (pdf id (uniformMeasure a b) volume) volume = ENNReal.ofReal (b - a)⁻¹ := by
  have hpdf_ae : pdf id (uniformMeasure a b) volume =ᵐ[volume]
      (Set.Ioc a b).indicator (fun _ ↦ ENNReal.ofReal (b - a)⁻¹) := by
    rw [pdf_def, Measure.map_id]; refine rnDeriv_uniformMeasure.trans (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [uniformPDF_eq_ofReal_uniformPDFReal]
    by_cases hx : x ∈ Set.Ioc a b <;> simp [hx]
  have hvol_ne : volume (Set.Ioc a b) ≠ 0 := by
    rw [Real.volume_Ioc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  rw [eLpNormEssSup_congr_ae hpdf_ae,
    eLpNormEssSup_indicator_const_eq (Set.Ioc a b) (ENNReal.ofReal (b - a)⁻¹) hvol_ne]; rfl

/-- Attainment of the sharp uncertainty bound on `uniformMeasure a b` for `a < b`. -/
theorem eLpNormEssSup_pdf_id_uniformMeasure_eq_sharp {a b : ℝ} (hab : a < b) :
    eLpNormEssSup (pdf id (uniformMeasure a b) volume) volume =
      ENNReal.ofReal (1 / (2 * Real.sqrt 3 * Real.sqrt (variance id (uniformMeasure a b)))) := by
  rw [eLpNormEssSup_pdf_id_uniformMeasure hab, sqrt_variance_id_uniformMeasure hab]; congr 1
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'; have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hba, hs3]

/-- Discrepancy `(b - a)⁻¹ ≠ 1 / (12 * √(variance id (uniformMeasure a b)))` for `a < b`. -/
theorem uniformMeasure_inv_sub_ne_one_div_twelve_sqrt_variance {a b : ℝ} (hab : a < b) :
    (b - a)⁻¹ ≠ 1 / (12 * Real.sqrt (variance id (uniformMeasure a b))) := by
  rw [sqrt_variance_id_uniformMeasure hab]; intro heq
  have hba : 0 < b - a := sub_pos.mpr hab; have hs3 : 0 < Real.sqrt 3 := by positivity
  have hmul := congrArg ((b - a) * ·) heq
  rw [mul_inv_cancel₀ hba.ne', show (b - a) * (1 / (12 * ((b - a) / (2 * Real.sqrt 3)))) =
    Real.sqrt 3 / 6 by field_simp [hba.ne', hs3.ne']; ring] at hmul
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Essential supremum of the Lebesgue probability density of `stdUniformLaw`. -/
theorem eLpNormEssSup_pdf_id_stdUniformLaw :
    eLpNormEssSup (pdf (id : ℝ → ℝ) stdUniformLaw volume) volume =
      ENNReal.ofReal (1 / (2 * Real.sqrt 3)) := by
  have hpdf_ae : pdf (id : ℝ → ℝ) stdUniformLaw volume =ᵐ[volume]
      (Set.Ioo (-Real.sqrt 3) (Real.sqrt 3)).indicator
        (fun _ ↦ ENNReal.ofReal (1 / (2 * Real.sqrt 3))) := by
    refine pdf_id_stdUniformLaw_ae_eq.trans (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [stdUniformDensity_def]
    by_cases hx : x ∈ Set.Ioo (-Real.sqrt 3) (Real.sqrt 3) <;> simp [hx]
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hvol_ne : volume (Set.Ioo (-Real.sqrt 3) (Real.sqrt 3)) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  rw [eLpNormEssSup_congr_ae hpdf_ae,
    eLpNormEssSup_indicator_const_eq _ (ENNReal.ofReal (1 / (2 * Real.sqrt 3))) hvol_ne]; rfl

/-- Exact attainment of the sharp uncertainty constant `1 / (2 * √3)` on `stdUniformLaw`. -/
theorem stdUniformLaw_sharp_uncertainty_eq :
    1 / (2 * Real.sqrt 3 * Real.sqrt (variance (id : ℝ → ℝ) stdUniformLaw)) =
      1 / (2 * Real.sqrt 3) := by
  rw [variance_id_stdUniformLaw, Real.sqrt_one, mul_one]

/-- Discrepancy `1 / (2 * √3) ≠ 1 / (12 * √(variance id stdUniformLaw))` on `stdUniformLaw`. -/
theorem stdUniformLaw_ne_one_div_twelve_sqrt_variance :
    1 / (2 * Real.sqrt 3) ≠ 1 / (12 * Real.sqrt (variance (id : ℝ → ℝ) stdUniformLaw)) := by
  rw [variance_id_stdUniformLaw, Real.sqrt_one, mul_one]; intro heq
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  field_simp [hs3_pos.ne'] at heq; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

end UncertaintyBound

section TailCharFunSupremum

/-- Supremum of `‖charFun μ t‖` over frequencies `ε ≤ |t|`. -/
noncomputable def charFunSupAway (μ : Measure ℝ) (ε : ℝ) : ℝ :=
  sSup ((fun t : ℝ ↦ ‖charFun μ t‖) '' {t : ℝ | ε ≤ |t|})

/-- Definitional unfolding of `charFunSupAway`. -/
theorem charFunSupAway_def (μ : Measure ℝ) (ε : ℝ) :
    charFunSupAway μ ε = sSup ((fun t : ℝ ↦ ‖charFun μ t‖) '' {t : ℝ | ε ≤ |t|}) := by rfl

private lemma away_nonempty (ε : ℝ) : {t : ℝ | ε ≤ |t|}.Nonempty :=
  ⟨max ε 0, (le_max_left ε 0).trans (le_abs_self _)⟩

private lemma bddAbove_image_norm_charFun (μ : Measure ℝ) (s : Set ℝ) :
    BddAbove ((fun t : ℝ ↦ ‖charFun μ t‖) '' s) :=
  ⟨μ.real Set.univ, fun _ ⟨t, _, h⟩ ↦ h ▸ norm_charFun_le t⟩

/-- Pointwise bound `‖charFun μ t‖ ≤ charFunSupAway μ ε` for `ε ≤ |t|`. -/
theorem norm_charFun_le_charFunSupAway {μ : Measure ℝ} {ε t : ℝ} (ht : ε ≤ |t|) :
    ‖charFun μ t‖ ≤ charFunSupAway μ ε := le_csSup (bddAbove_image_norm_charFun μ _) ⟨t, ht, rfl⟩

/-- Least-upper-bound characterization of `charFunSupAway`. -/
@[simp, grind =]
theorem charFunSupAway_le_iff {μ : Measure ℝ} {ε B : ℝ} :
    charFunSupAway μ ε ≤ B ↔ ∀ t : ℝ, ε ≤ |t| → ‖charFun μ t‖ ≤ B := by
  rw [charFunSupAway_def,
    csSup_le_iff (bddAbove_image_norm_charFun μ _) ((away_nonempty ε).image _)]
  exact ⟨fun h t ht ↦ h _ ⟨t, ht, rfl⟩, fun h _ ⟨t, ht, heq⟩ ↦ heq ▸ h t ht⟩

/-- Nonnegativity of `charFunSupAway`. -/
theorem charFunSupAway_nonneg (μ : Measure ℝ) (ε : ℝ) : 0 ≤ charFunSupAway μ ε :=
  let ⟨_, ht⟩ := away_nonempty ε; (norm_nonneg _).trans (norm_charFun_le_charFunSupAway ht)

/-- Upper bound `charFunSupAway μ ε ≤ 1` for probability measures. -/
theorem charFunSupAway_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (ε : ℝ) :
    charFunSupAway μ ε ≤ 1 := charFunSupAway_le_iff.mpr fun t _ ↦ norm_charFun_le_one t

/-- Antitonicity of `charFunSupAway` in the cutoff `ε`. -/
theorem charFunSupAway_anti (μ : Measure ℝ) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    charFunSupAway μ ε₂ ≤ charFunSupAway μ ε₁ :=
  charFunSupAway_le_iff.mpr fun _ ht ↦ norm_charFun_le_charFunSupAway (h.trans ht)

private lemma integrable_sin_sq_prod (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ Real.sin (t * (p.1 - p.2) / 2) ^ 2) (μ.prod μ) :=
  Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [Real.sin_sq_le_one (t * (p.1 - p.2) / 2)])

private lemma norm_charFun_sq_eq_one_sub_two_integral_sin_sq (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (t : ℝ) : ‖charFun μ t‖ ^ 2 =
      1 - 2 * ∫ p : ℝ × ℝ, Real.sin (t * (p.1 - p.2) / 2) ^ 2 ∂(μ.prod μ) := by
  have hprod_eq : ((‖charFun μ t‖ : ℂ) ^ 2) =
      ∫ p : ℝ × ℝ, Complex.exp ((t * (p.1 - p.2) : ℝ) * Complex.I) ∂(μ.prod μ) := by
    have hconj : starRingEnd ℂ (charFun μ t) =
        ∫ y : ℝ, Complex.exp ((-(t * y) : ℝ) * Complex.I) ∂μ := by
      rw [← charFun_neg, charFun_apply_real]; congr 1 with y; push_cast; ring_nf
    calc ((‖charFun μ t‖ : ℂ) ^ 2)
        = charFun μ t * starRingEnd ℂ (charFun μ t) := (Complex.mul_conj' (charFun μ t)).symm
      _ = (∫ x : ℝ, Complex.exp ((t * x : ℝ) * Complex.I) ∂μ) *
            (∫ y : ℝ, Complex.exp ((-(t * y) : ℝ) * Complex.I) ∂μ) := by
          rw [hconj, charFun_apply_real]; congr 2 with x; push_cast; ring_nf
      _ = ∫ p : ℝ × ℝ, Complex.exp ((t * p.1 : ℝ) * Complex.I) *
            Complex.exp ((-(t * p.2) : ℝ) * Complex.I) ∂(μ.prod μ) := (integral_prod_mul _ _).symm
      _ = ∫ p : ℝ × ℝ, Complex.exp ((t * (p.1 - p.2) : ℝ) * Complex.I) ∂(μ.prod μ) := by
          congr 1 with p; rw [← Complex.exp_add]; push_cast; ring_nf
  have hint_diff : Integrable
      (fun p : ℝ × ℝ ↦ Complex.exp ((t * (p.1 - p.2) : ℝ) * Complex.I)) (μ.prod μ) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hre : ‖charFun μ t‖ ^ 2 = ∫ p : ℝ × ℝ, Real.cos (t * (p.1 - p.2)) ∂(μ.prod μ) := by
    have h1 := congrArg RCLike.re hprod_eq
    rw [show RCLike.re ((‖charFun μ t‖ : ℂ) ^ 2) = ‖charFun μ t‖ ^ 2 by
        rw [← Complex.ofReal_pow]; rfl, ← integral_re hint_diff] at h1
    rw [h1]; congr 1 with p; exact Complex.exp_ofReal_mul_I_re (t * (p.1 - p.2))
  rw [hre]; simp_rw [fun p : ℝ × ℝ ↦ show Real.cos (t * (p.1 - p.2)) =
      1 - 2 * Real.sin (t * (p.1 - p.2) / 2) ^ 2 by
    rw [show t * (p.1 - p.2) = 2 * (t * (p.1 - p.2) / 2) by ring, Real.cos_two_mul',
      Real.cos_sq']; ring]
  rw [integral_sub (integrable_const 1) ((integrable_sin_sq_prod μ t).const_mul 2),
    integral_const, probReal_univ, one_smul, integral_const_mul]

/-- Riemann-Lebesgue lemma for finite absolutely continuous measures on `ℝ`. -/
theorem tendsto_charFun_cocompact_of_absolutelyContinuous {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ : μ ≪ volume) : Tendsto (charFun μ) (cocompact ℝ) (𝓝 0) := by
  have hwd : volume.withDensity (μ.rnDeriv volume) = μ := Measure.withDensity_rnDeriv_eq μ volume hμ
  let q : ℝ → ℂ := fun x ↦ ((μ.rnDeriv volume x).toReal : ℂ)
  have hc : (-(2 * Real.pi)⁻¹ : ℝ) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  refine ((Real.tendsto_integral_exp_smul_cocompact q).comp
    (Homeomorph.mulLeft₀ (-(2 * Real.pi)⁻¹) hc).isClosedEmbedding.tendsto_cocompact).congr
      fun t ↦ by
    dsimp only [Function.comp_apply, q]; conv_rhs => rw [charFun_apply_real, ← hwd]
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ volume)
      (Measure.rnDeriv_lt_top μ volume)]
    congr 1 with v; rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, Complex.real_smul,
      mul_comm (Complex.exp _)]; congr 2; have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact_mod_cast congrArg (fun u : ℝ ↦ (u : ℂ) * Complex.I)
      (show (2 * Real.pi * -(v * (-(2 * Real.pi)⁻¹ * t)) : ℝ) = t * v by field_simp [hpi])

/-- Pointwise strict bound `‖charFun μ t‖ < 1` for `t ≠ 0` when `μ ≪ volume`. -/
theorem norm_charFun_lt_one_of_absolutelyContinuous {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ ≪ volume) {t : ℝ} (ht : t ≠ 0) : ‖charFun μ t‖ < 1 := by
  refine lt_of_le_of_ne (norm_charFun_le_one t) fun heq ↦ ?_
  have hsq := norm_charFun_sq_eq_one_sub_two_integral_sin_sq μ t; rw [heq, one_pow] at hsq
  have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), Real.sin (t * (p.1 - p.2) / 2) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      (integrable_sin_sq_prod μ t)).mp (by linarith)
  obtain ⟨x₀, hx₀⟩ := ((Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun (by fun_prop) measurable_const)).mp hae_prod).exists
  let S : Set ℝ := {y : ℝ | Real.sin (t * (x₀ - y) / 2) = 0}
  have hS_compl : μ Sᶜ = 0 := ae_iff.mp (hx₀.mono fun _ hy ↦ sq_eq_zero_iff.mp hy)
  have hS_meas : MeasurableSet S := measurableSet_eq_fun (by fun_prop) measurable_const
  have hu : μ (S ∪ Sᶜ) = 1 := by rw [Set.union_compl_self, measure_univ]
  rw [measure_union disjoint_compl_right hS_meas.compl, hS_compl, add_zero] at hu
  have hS_sub : S ⊆ Set.range (fun k : ℤ ↦ x₀ - 2 * (k : ℝ) * Real.pi / t) := fun y hy ↦
    let ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hy; ⟨k, by field_simp [ht]; linarith⟩
  exact one_ne_zero (hu ▸ hμ (((Set.countable_range _).mono hS_sub).measure_zero volume))

/-- Attainment of `charFunSupAway μ ε` at some `|t₀| ≥ ε` when `μ ≪ volume` and `ε > 0`. -/
theorem exists_norm_charFun_eq_charFunSupAway {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℝ, ε ≤ |t₀| ∧ ‖charFun μ t₀‖ = charFunSupAway μ ε := by
  by_cases hzero : charFunSupAway μ ε = 0
  · refine ⟨ε, by rw [abs_of_pos hε], hzero.symm ▸ le_antisymm ?_ (norm_nonneg _)⟩
    exact hzero ▸ norm_charFun_le_charFunSupAway (by rw [abs_of_pos hε])
  have hpos : 0 < charFunSupAway μ ε := lt_of_le_of_ne (charFunSupAway_nonneg μ ε) (Ne.symm hzero)
  have hrl : Tendsto (fun t : ℝ ↦ ‖charFun μ t‖) (cocompact ℝ) (𝓝 0) := by
    simpa using (tendsto_charFun_cocompact_of_absolutelyContinuous hμ).norm
  obtain ⟨C, hC_comp, hC_sub⟩ := Filter.hasBasis_cocompact.mem_iff.mp
    (hrl.eventually (gt_mem_nhds (half_pos hpos)))
  obtain ⟨R₀, hR₀⟩ := hC_comp.isBounded.subset_closedBall (0 : ℝ); let R : ℝ := max ε (max R₀ 0)
  obtain ⟨t₀, ht₀K, ht₀_max⟩ :=
    ((isCompact_Icc (a := -R) (b := -ε)).union (isCompact_Icc (a := ε) (b := R))).exists_isMaxOn
      ⟨R, Or.inr ⟨le_max_left _ _, le_rfl⟩⟩
      (continuous_norm.comp (continuous_charFun (μ := μ))).continuousOn
  have ht₀_away : ε ≤ |t₀| := ht₀K.elim
    (fun ⟨_, h2⟩ ↦ by rw [abs_of_nonpos (by linarith)]; linarith)
    (fun ⟨h1, _⟩ ↦ by rw [abs_of_nonneg (by linarith)]; exact h1)
  refine ⟨t₀, ht₀_away, le_antisymm (norm_charFun_le_charFunSupAway ht₀_away) ?_⟩
  have hbound : charFunSupAway μ ε ≤ max ‖charFun μ t₀‖ (charFunSupAway μ ε / 2) :=
    charFunSupAway_le_iff.mpr fun t ht ↦ by
      by_cases htR : |t| ≤ R
      · refine (ht₀_max ((le_total 0 t).elim (fun h0 ↦ ?_) (fun h0 ↦ ?_))).trans (le_max_left _ _)
        · rw [abs_of_nonneg h0] at ht htR; exact Or.inr ⟨ht, htR⟩
        · rw [abs_of_nonpos h0] at ht htR; exact Or.inl ⟨by linarith, by linarith⟩
      · push Not at htR; refine (hC_sub fun htC ↦ ?_).le.trans (le_max_right _ _)
        have h := hR₀ htC; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h
        linarith [(le_max_left R₀ 0).trans (le_max_right ε _)]
  rcases max_choice ‖charFun μ t₀‖ (charFunSupAway μ ε / 2) with hmax | hmax <;>
    (rw [hmax] at hbound; linarith)

/-- Strict bound `charFunSupAway μ ε < 1` when `μ ≪ volume` and `ε > 0`. -/
theorem charFunSupAway_lt_one_of_absolutelyContinuous {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ ≪ volume) {ε : ℝ} (hε : 0 < ε) : charFunSupAway μ ε < 1 := by
  obtain ⟨t₀, ht₀, hmax⟩ := exists_norm_charFun_eq_charFunSupAway hμ hε
  exact hmax ▸ norm_charFun_lt_one_of_absolutelyContinuous hμ
    fun h0 ↦ by rw [h0, abs_zero] at ht₀; linarith

/-- Strict bound `charFunSupAway (P.map X) ε < 1` under `HasPDF X P volume` for `ε > 0`. -/
theorem charFunSupAway_map_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} [hPDF : HasPDF X P volume] {ε : ℝ} (hε : 0 < ε) :
    charFunSupAway (P.map X) ε < 1 := by
  have := (Measure.isProbabilityMeasure_map_iff hPDF.aemeasurable).mpr ‹_›
  exact charFunSupAway_lt_one_of_absolutelyContinuous hPDF.absolutelyContinuous hε

/-- If `μ.convolutionPower m ≪ volume` (`1 ≤ m`), then `charFunSupAway μ ε < 1` for `ε > 0`. -/
theorem charFunSupAway_lt_one_of_convolutionPower_absolutelyContinuous {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 1 ≤ m)
    (hμm : μ.convolutionPower m ≪ volume) {ε : ℝ} (hε : 0 < ε) : charFunSupAway μ ε < 1 := by
  set δ : ℝ := charFunSupAway (μ.convolutionPower m) ε
  have hlt : δ < 1 := charFunSupAway_lt_one_of_absolutelyContinuous hμm hε
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  refine (charFunSupAway_le_iff (B := δ ^ ((m : ℝ)⁻¹)).mpr fun t ht ↦ ?_).trans_lt
    (Real.rpow_lt_one (charFunSupAway_nonneg _ _) hlt (by positivity))
  have hpow : ‖charFun μ t‖ ^ m ≤ δ := by
    simpa [Measure.charFun_convolutionPower μ m t, norm_pow] using
      norm_charFun_le_charFunSupAway (μ := μ.convolutionPower m) ht
  calc ‖charFun μ t‖ = (‖charFun μ t‖ ^ m) ^ ((m : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
          mul_inv_cancel₀ hm_pos.ne', Real.rpow_one]
    _ ≤ δ ^ ((m : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hpow (by positivity)

/-- Random-variable convolution-power extension for `charFunSupAway (P.map X) ε < 1` (`ε > 0`). -/
theorem charFunSupAway_map_lt_one_of_convolutionPower_absolutelyContinuous {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) {m : ℕ} (hm : 1 ≤ m)
    (hXm : (P.map X).convolutionPower m ≪ volume) {ε : ℝ} (hε : 0 < ε) :
    charFunSupAway (P.map X) ε < 1 := by
  have := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  exact charFunSupAway_lt_one_of_convolutionPower_absolutelyContinuous hm hXm hε

end TailCharFunSupremum

section StatuljavicusInequality

private lemma volume_Icc_zero_pi_abs_sin_le {r : ℝ} (hr0 : 0 ≤ r) :
    volume {u : ℝ | u ∈ Set.Icc 0 Real.pi ∧ |Real.sin u| ≤ Real.sin r} ≤
      ENNReal.ofReal (2 * r) := by
  have hsub : {u : ℝ | u ∈ Set.Icc 0 Real.pi ∧ |Real.sin u| ≤ Real.sin r} ⊆
      Set.Icc 0 r ∪ Set.Icc (Real.pi - r) Real.pi := fun u ⟨⟨hu0, hupi⟩, hsin⟩ ↦ by
    rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hu0, hupi⟩)] at hsin
    rcases le_or_gt u (Real.pi / 2) with hu_half | hu_half
    · exact Or.inl ⟨hu0, le_of_not_gt fun hgt ↦ absurd hsin (not_le_of_gt
        (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hu_half hgt))⟩
    · refine Or.inr ⟨le_of_not_gt fun hlt ↦ ?_, hupi⟩
      have hlt' := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith : Real.pi - u ≤ Real.pi / 2) (by linarith : r < Real.pi - u)
      rw [Real.sin_pi_sub] at hlt'; exact absurd hsin (not_le_of_gt hlt')
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans_eq ?_)
  rw [Real.volume_Icc, Real.volume_Icc, sub_zero, show Real.pi - (Real.pi - r) = r by ring,
    ← ENNReal.ofReal_add hr0 hr0, two_mul]

private lemma volume_Icc_zero_abs_sin_le {L r : ℝ} (hL : 0 ≤ L) (hr0 : 0 ≤ r) :
    volume {u : ℝ | u ∈ Set.Icc 0 L ∧ |Real.sin u| ≤ Real.sin r} ≤
      ENNReal.ofReal ((2 * L + Real.pi) / Real.pi * r) := by
  have hpi : 0 < Real.pi := Real.pi_pos; let m₀ : ℕ := ⌊L / Real.pi⌋₊
  have hm₀_le : (m₀ : ℝ) * Real.pi ≤ L := (le_div_iff₀ hpi).mp (Nat.floor_le (div_nonneg hL hpi.le))
  have hL_lt : L < ((m₀ : ℝ) + 1) * Real.pi :=
    (div_lt_iff₀ hpi).mp (Nat.lt_floor_add_one (L / Real.pi))
  have hsin_shift (k : ℕ) (u : ℝ) : |Real.sin u| = |Real.sin (u + -((k : ℝ) * Real.pi))| := by
    conv_lhs => rw [show u = (u + -((k : ℝ) * Real.pi)) + (k : ℝ) * Real.pi by ring,
      Real.sin_add_nat_mul_pi]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  let S_k : ℕ → Set ℝ := fun k ↦
    {u : ℝ | u ∈ Set.Icc ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) ∧ |Real.sin u| ≤ Real.sin r}
  let R_m : Set ℝ := {u : ℝ | u ∈ Set.Icc ((m₀ : ℝ) * Real.pi) L ∧ |Real.sin u| ≤ Real.sin r}
  have hcov : {u : ℝ | u ∈ Set.Icc 0 L ∧ |Real.sin u| ≤ Real.sin r} ⊆
      (⋃ k ∈ Finset.range m₀, S_k k) ∪ R_m := fun u ⟨⟨hu0, huL⟩, hsin⟩ ↦
    (le_or_gt ((m₀ : ℝ) * Real.pi) u).elim (fun hum ↦ Or.inr ⟨⟨hum, huL⟩, hsin⟩) fun hum ↦
      Or.inl (Set.mem_iUnion₂.mpr ⟨⌊u / Real.pi⌋₊, Finset.mem_range.mpr
        ((Nat.floor_lt (div_nonneg hu0 hpi.le)).mpr ((div_lt_iff₀ hpi).mpr hum)),
        ⟨⟨(le_div_iff₀ hpi).mp (Nat.floor_le (div_nonneg hu0 hpi.le)),
          ((div_lt_iff₀ hpi).mp (Nat.lt_floor_add_one (u / Real.pi))).le⟩, hsin⟩⟩)
  have hSk_le : ∀ k : ℕ, volume (S_k k) ≤ ENNReal.ofReal (2 * r) := fun k ↦
    (measure_mono (s := S_k k) (t := (fun u : ℝ ↦ u + -((k : ℝ) * Real.pi)) ⁻¹'
      {v : ℝ | v ∈ Set.Icc 0 Real.pi ∧ |Real.sin v| ≤ Real.sin r})
      fun u ⟨⟨h1, h2⟩, hsin⟩ ↦ ⟨⟨by linarith, by linarith⟩, hsin_shift k u ▸ hsin⟩).trans
      ((measure_preimage_add_right volume _ _).trans_le (volume_Icc_zero_pi_abs_sin_le hr0))
  have hsum_le : volume (⋃ k ∈ Finset.range m₀, S_k k) ≤ ENNReal.ofReal (2 * (m₀ : ℝ) * r) :=
    (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hSk_le k).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_nsmul]; congr 1; ring))
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
  rcases lt_or_ge (L - (m₀ : ℝ) * Real.pi) (Real.pi / 2) with hθ_half | hθ_half
  · have hRm_le : volume R_m ≤ ENNReal.ofReal r := by
      refine (measure_mono (s := R_m) (t := (fun u : ℝ ↦ u + -((m₀ : ℝ) * Real.pi)) ⁻¹' Set.Icc 0 r)
        fun u ⟨⟨hu1, hu2⟩, hsin⟩ ↦ ?_).trans_eq ((measure_preimage_add_right volume _ _).trans
        (by rw [Real.volume_Icc, sub_zero]))
      rw [hsin_shift m₀ u, abs_of_nonneg
        (Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)] at hsin
      exact ⟨by linarith, le_of_not_gt fun hgt ↦ absurd hsin (not_le_of_gt
        (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hgt))⟩
    have hd : 2 * (m₀ : ℝ) + 1 ≤ (2 * L + Real.pi) / Real.pi := (le_div_iff₀ hpi).mpr (by linarith)
    refine (add_le_add hsum_le hRm_le).trans ?_; rw [← ENNReal.ofReal_add (by positivity) hr0]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · have hRm_le : volume R_m ≤ ENNReal.ofReal (2 * r) :=
      (measure_mono (s := R_m) (t := S_k m₀)
        fun u ⟨⟨hu1, hu2⟩, hsin⟩ ↦ ⟨⟨hu1, by linarith⟩, hsin⟩).trans (hSk_le m₀)
    have hd : 2 * (m₀ : ℝ) + 2 ≤ (2 * L + Real.pi) / Real.pi := (le_div_iff₀ hpi).mpr (by linarith)
    refine (add_le_add hsum_le hRm_le).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)

private lemma volume_Icc_symm_abs_sin_le {L r : ℝ} (hL : 0 ≤ L) (hr0 : 0 ≤ r) :
    volume {u : ℝ | u ∈ Set.Icc (-L) L ∧ |Real.sin u| ≤ Real.sin r} ≤
      ENNReal.ofReal (2 * (2 * L + Real.pi) / Real.pi * r) := by
  let S_pos : Set ℝ := {u : ℝ | u ∈ Set.Icc 0 L ∧ |Real.sin u| ≤ Real.sin r}
  have hcov : {u : ℝ | u ∈ Set.Icc (-L) L ∧ |Real.sin u| ≤ Real.sin r} ⊆
      ((-1 : ℝ) * ·) ⁻¹' S_pos ∪ S_pos := fun u ⟨⟨hu1, hu2⟩, hsin⟩ ↦
    (le_total 0 u).elim (fun hu0 ↦ Or.inr ⟨⟨hu0, hu2⟩, hsin⟩) fun hu0 ↦
      Or.inl ⟨⟨by linarith, by linarith⟩, by simpa [neg_one_mul, Real.sin_neg] using hsin⟩
  have hpos_le := volume_Icc_zero_abs_sin_le hL hr0
  have hnn : 0 ≤ (2 * L + Real.pi) / Real.pi * r := by positivity
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_preimage_mul_left (by norm_num) S_pos, show |(-1 : ℝ)⁻¹| = 1 by norm_num,
    ENNReal.ofReal_one, one_mul]
  exact (add_le_add hpos_le hpos_le).trans_eq (by rw [← ENNReal.ofReal_add hnn hnn]; ring_nf)

private lemma symmDiff_measure_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ}
    (hμ : μ ≪ volume) (hM : μ.rnDeriv volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ((μ.prod μ).map (fun p : ℝ × ℝ ↦ p.1 - p.2)) s ≤ ENNReal.ofReal M * volume s := by
  have hsub : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
  rw [Measure.map_apply hsub hs, Measure.prod_apply_symm (hsub hs)]
  refine (lintegral_mono fun y ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  rw [show (fun x : ℝ ↦ (x, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' s) =
    (fun x : ℝ ↦ x + -y) ⁻¹' s by ext x; simp [sub_eq_add_neg]]
  exact (measure_le_ofReal_mul_volume hμ hM (hs.preimage (by fun_prop))).trans_eq
    (by rw [measure_preimage_add_right volume (-y) s])

private lemma one_half_le_symmDiff_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmem : MemLp id 2 μ) (hvar_pos : 0 < variance id μ) :
    (1 : ℝ) / 2 ≤ ((μ.prod μ).map (fun p : ℝ × ℝ ↦ p.1 - p.2)).real
      (Set.Icc (-2 * Real.sqrt (variance id μ)) (2 * Real.sqrt (variance id μ))) := by
  set σ : ℝ := Real.sqrt (variance id μ); have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar_pos
  let Z : ℝ × ℝ → ℝ := fun p ↦ p.1 - p.2
  have hZ_meas : Measurable Z := measurable_fst.sub measurable_snd
  have hfst := hmem.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))
  have hsnd := hmem.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ))
  have hZ_mem : MemLp Z 2 (μ.prod μ) := hfst.sub hsnd
  have hZ_mean : ∫ p, Z p ∂(μ.prod μ) = 0 := by
    change ∫ p : ℝ × ℝ, (id ∘ Prod.fst) p - (id ∘ Prod.snd) p ∂(μ.prod μ) = 0
    rw [integral_sub (hfst.integrable one_le_two) (hsnd.integrable one_le_two)]
    dsimp only [Function.comp_apply, id_eq]
    have hi1 : ∫ p : ℝ × ℝ, p.1 ∂(μ.prod μ) = ∫ x : ℝ, x ∂μ := by
      simpa using (integral_map measurable_fst.aemeasurable aestronglyMeasurable_id).symm.trans
        (congrArg (∫ x, x ∂·) (measurePreserving_fst (μ := μ) (ν := μ)).map_eq)
    have hi2 : ∫ p : ℝ × ℝ, p.2 ∂(μ.prod μ) = ∫ y : ℝ, y ∂μ := by
      simpa using (integral_map measurable_snd.aemeasurable aestronglyMeasurable_id).symm.trans
        (congrArg (∫ y, y ∂·) (measurePreserving_snd (μ := μ) (ν := μ)).map_eq)
    rw [hi1, hi2, sub_self]
  have hZ_var : variance Z (μ.prod μ) = 2 * σ ^ 2 := by
    rw [show Z = fun p : ℝ × ℝ ↦ id p.1 + (-id) p.2 by ext p; simp [Z, sub_eq_add_neg],
      variance_add_prod hmem hmem.neg, variance_neg, Real.sq_sqrt hvar_pos.le, two_mul]
  have hcheb := meas_ge_le_variance_div_sq hZ_mem (c := 2 * σ) (by positivity)
  rw [hZ_mean, hZ_var, show 2 * σ ^ 2 / (2 * σ) ^ 2 = (1 : ℝ) / 2 by field_simp [hσ_pos.ne']]
    at hcheb; simp_rw [sub_zero] at hcheb
  have htail : (μ.prod μ).real {p : ℝ × ℝ | 2 * σ ≤ |Z p|} ≤ 1 / 2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq (ENNReal.toReal_ofReal (by norm_num))
  rw [map_measureReal_apply hZ_meas measurableSet_Icc]
  refine le_trans ?_ (measureReal_mono fun p (hp : p ∈ {p : ℝ × ℝ | 2 * σ ≤ |Z p|}ᶜ) ↦ ?_)
  · rw [measureReal_compl (measurableSet_le measurable_const (by fun_prop)), probReal_univ]
    linarith
  · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hp
    exact ⟨by linarith [(abs_lt.mp hp).1], by linarith [(abs_lt.mp hp).2]⟩

private lemma statuljavicus_integral_sin_sq_lower {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {M t : ℝ} (hμ : μ ≪ volume) (hM : μ.rnDeriv volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M)
    (hmem : MemLp id 2 μ) (ht : t ≠ 0) :
    |t| ^ 2 / (96 * M ^ 2 * (2 * Real.sqrt (variance id μ) * |t| + Real.pi) ^ 2) ≤
      ∫ p : ℝ × ℝ, Real.sin (t * (p.1 - p.2) / 2) ^ 2 ∂(μ.prod μ) := by
  have hM_pos : 0 < M := pos_of_rnDeriv_ae_le hμ hM
  have hvar_pos : 0 < variance id μ := variance_pos_of_rnDeriv_ae_le hμ hM hmem
  set σ : ℝ := Real.sqrt (variance id μ); have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar_pos
  have hMσ : 1 / (2 * Real.sqrt 3) ≤ M * σ :=
    (show 1 / (2 * Real.sqrt 3) = (1 / (2 * Real.sqrt 3 * σ)) * σ by
      field_simp [hσ_pos.ne']).trans_le (mul_le_mul_of_nonneg_right
        (one_div_two_sqrt_three_sqrt_variance_le_of_rnDeriv_ae_le hμ hM hmem) hσ_pos.le)
  have ht_pos : 0 < |t| := abs_pos.mpr ht; have hpi : 0 < Real.pi := Real.pi_pos
  let ν : Measure ℝ := (μ.prod μ).map (fun p : ℝ × ℝ ↦ p.1 - p.2)
  have hsub_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hsub_meas.aemeasurable).mpr inferInstance
  have hsin_cont : Continuous (fun z : ℝ ↦ Real.sin (t * z / 2) ^ 2) := by fun_prop
  rw [← integral_map hsub_meas.aemeasurable hsin_cont.aestronglyMeasurable]
  set K' : ℝ := 2 * M * (2 * σ * |t| + Real.pi) / |t|; have hK'_pos : 0 < K' := by positivity
  have hK'_ge : 1 / 2 ≤ K' := by
    dsimp only [K']; rw [le_div_iff₀ ht_pos]
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : 1 ≤ (M * σ) * (2 * Real.sqrt 3) := (div_le_iff₀ (by positivity)).mp hMσ
    have h1_lt : 1 < 4 * (M * σ) := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_pos hM_pos hσ_pos]
    linarith [mul_lt_mul_of_pos_right h1_lt ht_pos, mul_pos hM_pos hpi]
  have htail : ∀ u : ℝ, 0 < u → u ≤ (1 / 2) / K' →
      1 / 2 - K' * u ≤ ν.real {z : ℝ | u ≤ |Real.sin (t * z / 2)|} := fun u hu0 huU ↦ by
    have hu1 : u ≤ 1 := huU.trans ((div_le_one hK'_pos).mpr hK'_ge)
    let r : ℝ := Real.pi / 2 * u; have hr0 : 0 ≤ r := by positivity
    have hu_sin : u ≤ Real.sin r :=
      (show u = 2 / Real.pi * r by dsimp only [r]; field_simp [hpi.ne']).trans_le
        (Real.mul_le_sin hr0 (by dsimp only [r]; nlinarith))
    let A_r : Set ℝ := {z : ℝ | z ∈ Set.Icc (-2 * σ) (2 * σ) ∧ |Real.sin (t * z / 2)| ≤ Real.sin r}
    have hAr_meas : MeasurableSet A_r := measurableSet_Icc.inter
      (measurableSet_le (by fun_prop : Measurable fun z : ℝ ↦ |Real.sin (t * z / 2)|)
        measurable_const)
    have hAr_pre : A_r ⊆ ((|t| / 2) * ·) ⁻¹'
        {v : ℝ | v ∈ Set.Icc (-(σ * |t|)) (σ * |t|) ∧ |Real.sin v| ≤ Real.sin r} :=
      fun z ⟨⟨hz1, hz2⟩, hsin⟩ ↦ ⟨⟨by nlinarith, by nlinarith⟩, (le_total 0 t).elim
        (fun ht0 ↦ by simpa [abs_of_nonneg ht0, show t / 2 * z = t * z / 2 by ring] using hsin)
        (fun ht0 ↦ by simpa [abs_of_nonpos ht0, show -t / 2 * z = -(t * z / 2) by ring,
          Real.sin_neg] using hsin)⟩
    have hAr_vol : volume A_r ≤
        ENNReal.ofReal (4 * (2 * σ * |t| + Real.pi) / (Real.pi * |t|) * r) :=
      ((measure_mono hAr_pre).trans_eq (Real.volume_preimage_mul_left (by positivity) _)).trans
        (((mul_le_mul_right (volume_Icc_symm_abs_sin_le (by positivity) hr0) _).trans_eq
          (by rw [mul_comm, show |(|t| / 2)⁻¹| = 2 / |t| by
                rw [abs_of_pos (by positivity)]; field_simp [ht_pos.ne']])).trans_eq
          (by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
              field_simp [ht_pos.ne', hpi.ne']; ring))
    have hAr_ν : ν.real A_r ≤ K' * u := by
      have h1 := (symmDiff_measure_le hμ hM hAr_meas).trans (mul_le_mul_right hAr_vol _)
      rw [← ENNReal.ofReal_mul hM_pos.le, show M * (4 * (2 * σ * |t| + Real.pi) /
        (Real.pi * |t|) * r) = K' * u by dsimp only [r, K']; field_simp [ht_pos.ne', hpi.ne']; ring]
        at h1
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    calc 1 / 2 - K' * u ≤ ν.real (Set.Icc (-2 * σ) (2 * σ)) - ν.real A_r :=
          sub_le_sub (one_half_le_symmDiff_Icc hmem hvar_pos) hAr_ν
      _ = ν.real (Set.Icc (-2 * σ) (2 * σ) \ A_r) := (measureReal_sdiff
          (show A_r ⊆ Set.Icc (-2 * σ) (2 * σ) from fun _ h ↦ h.1) hAr_meas).symm
      _ ≤ ν.real {z : ℝ | u ≤ |Real.sin (t * z / 2)|} := measureReal_mono fun z ⟨hzIcc, hz_not⟩ ↦
          hu_sin.trans (lt_of_not_ge fun hle ↦ hz_not ⟨hzIcc, hle⟩).le
  have hlow := lintegral_sq_lower_of_tail_linear (ν := ν)
    (h := fun z : ℝ ↦ |Real.sin (t * z / 2)|) (fun _ ↦ abs_nonneg _) (by fun_prop)
    (by norm_num : (0 : ℝ) < 1 / 2) hK'_pos htail
  simp_rw [sq_abs] at hlow
  have hsin_int : Integrable (fun z : ℝ ↦ Real.sin (t * z / 2) ^ 2) ν :=
    Integrable.of_bound hsin_cont.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [Real.sin_sq_le_one (t * z / 2)])
  rw [← ofReal_integral_eq_lintegral_ofReal hsin_int (ae_of_all _ fun _ ↦ sq_nonneg _)] at hlow
  have hden_pos : 0 < 2 * σ * |t| + Real.pi := by positivity
  refine (le_of_eq ?_).trans
    ((ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp hlow)
  dsimp only [K']; field_simp [hM_pos.ne', ht_pos.ne', hden_pos.ne']; ring

/-- Pointwise Statuljavičus characteristic-function decay bound at the measure level. -/
theorem norm_charFun_le_exp_statuljavicus_of_rnDeriv_ae_le {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {M ε t : ℝ} (hμ : μ ≪ volume)
    (hM : μ.rnDeriv volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M)
    (hmem : MemLp id 2 μ) (hε : 0 < ε) (ht : ε ≤ |t|) : ‖charFun μ t‖ ≤
      Real.exp (-(ε ^ 2 / (96 * M ^ 2 * (2 * Real.sqrt (variance id μ) * ε + Real.pi) ^ 2))) := by
  have hM_pos : 0 < M := pos_of_rnDeriv_ae_le hμ hM; set σ : ℝ := Real.sqrt (variance id μ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (variance_pos_of_rnDeriv_ae_le hμ hM hmem)
  have ht_pos : 0 < |t| := hε.trans_le ht
  set I : ℝ := ∫ p : ℝ × ℝ, Real.sin (t * (p.1 - p.2) / 2) ^ 2 ∂(μ.prod μ)
  have hchar_sq := norm_charFun_sq_eq_one_sub_two_integral_sin_sq μ t
  have hnorm_le_exp : ‖charFun μ t‖ ≤ Real.exp (-I) := by
    have hexp2 : ‖charFun μ t‖ ^ 2 ≤ Real.exp (-I) ^ 2 :=
      (by linarith : ‖charFun μ t‖ ^ 2 ≤ -2 * I + 1).trans
        ((Real.add_one_le_exp (-2 * I)).trans_eq (by rw [sq, ← Real.exp_add]; congr 1; ring))
    nlinarith [norm_nonneg (charFun μ t), Real.exp_pos (-I)]
  have hmono_sq : ε ^ 2 / (96 * M ^ 2 * (2 * σ * ε + Real.pi) ^ 2) ≤
      |t| ^ 2 / (96 * M ^ 2 * (2 * σ * |t| + Real.pi) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : ε * (2 * σ * |t| + Real.pi) ≤ |t| * (2 * σ * ε + Real.pi) := by nlinarith [Real.pi_pos]
    nlinarith [pow_le_pow_left₀ (by positivity) h 2, sq_nonneg M]
  exact hnorm_le_exp.trans (Real.exp_le_exp.mpr (neg_le_neg
    (hmono_sq.trans (statuljavicus_integral_sin_sq_lower hμ hM hmem (abs_pos.mp ht_pos)))))

/-- Statuljavičus's inequality at the measure level under a bounded Lebesgue density. -/
theorem charFunSupAway_le_exp_statuljavicus_of_rnDeriv_ae_le {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {M ε : ℝ} (hμ : μ ≪ volume)
    (hM : μ.rnDeriv volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M)
    (hmem : MemLp id 2 μ) (hε : 0 < ε) : charFunSupAway μ ε ≤
      Real.exp (-(ε ^ 2 / (96 * M ^ 2 * (2 * Real.sqrt (variance id μ) * ε + Real.pi) ^ 2))) :=
  charFunSupAway_le_iff.mpr fun _ ht ↦
    norm_charFun_le_exp_statuljavicus_of_rnDeriv_ae_le hμ hM hmem hε ht

/-- Pointwise Statuljavičus decay bound for a square-integrable random variable with bounded PDF. -/
theorem norm_charFun_map_le_exp_statuljavicus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} [hPDF : HasPDF X P volume] {M ε t : ℝ}
    (hM : pdf X P volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M) (hX : MemLp X 2 P)
    (hε : 0 < ε) (ht : ε ≤ |t|) : ‖charFun (P.map X) t‖ ≤
      Real.exp (-(ε ^ 2 / (96 * M ^ 2 * (2 * Real.sqrt (variance X P) * ε + Real.pi) ^ 2))) := by
  have := (Measure.isProbabilityMeasure_map_iff hPDF.aemeasurable).mpr ‹_›
  rw [← variance_id_map hPDF.aemeasurable]
  exact norm_charFun_le_exp_statuljavicus_of_rnDeriv_ae_le hPDF.absolutelyContinuous
    (by simpa [pdf_def] using hM)
    ((memLp_map_measure_iff aestronglyMeasurable_id hPDF.aemeasurable).mpr hX) hε ht

/-- Statuljavičus's inequality for a square-integrable real random variable with bounded PDF. -/
theorem charFunSupAway_map_le_exp_statuljavicus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} [hPDF : HasPDF X P volume] {M ε : ℝ}
    (hM : pdf X P volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal M) (hX : MemLp X 2 P) (hε : 0 < ε) :
    charFunSupAway (P.map X) ε ≤
      Real.exp (-(ε ^ 2 / (96 * M ^ 2 * (2 * Real.sqrt (variance X P) * ε + Real.pi) ^ 2))) :=
  charFunSupAway_le_iff.mpr fun _ ht ↦ norm_charFun_map_le_exp_statuljavicus hM hX hε ht

end StatuljavicusInequality

end Papers.arxiv_2208_09534
