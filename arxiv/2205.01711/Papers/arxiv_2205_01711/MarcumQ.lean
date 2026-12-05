module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyadarshi Mukherjee, Constantinos Psomas,
   Ioannis Krikidis, "On the Level Crossing Rate of Fluid Antenna Systems", arXiv:2205.01711
   (v1), https://arxiv.org/abs/2205.01711. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01711.SystemModel
public import TauCeti.Probability.Distributions.NoncentralChi.Basic

/-!
# First-Order Marcum $Q$-Function and Conditional Rician CDF

Formalizes the first-order Marcum $Q$-function $Q_1(a, b)$, its integrability and full-half-line
normalization via `TauCeti.Probability.noncentralChiMeasure`, the zero-noncentrality closed form
$Q_1(0, b) = e^{-b^2 / 2}$, and the conditional Rician CDF integral identity used in the level
crossing rate derivation of Priyadarshi Mukherjee, Constantinos Psomas, and Ioannis Krikidis,
*On the Level Crossing Rate of Fluid Antenna Systems* (`arXiv:2205.01711v1`).

## Main declarations

* `Papers.arxiv_2205_01711.marcumQ1`: first-order Marcum $Q$-function $Q_1(a, b)$.
* `Papers.arxiv_2205_01711.marcumQ1_zero_right`: full-half-line normalization $Q_1(a, 0) = 1$.
* `Papers.arxiv_2205_01711.marcumQ1_zero_left`: zero-noncentrality closed form
  $Q_1(0, b) = e^{-b^2 / 2}$ for $b \ge 0$.
* `Papers.arxiv_2205_01711.one_sub_marcumQ1_eq_integral`: complementarity identity
  $1 - Q_1(a, b) = \int_0^b x \exp(-(x^2 + a^2) / 2) I_0(a x)\, dx$.
* `Papers.arxiv_2205_01711.integral_fasPortConditionalPDF_eq_one_sub_marcumQ1`,
  `Papers.arxiv_2205_01711.setIntegral_fasPortConditionalPDF_Ioc_eq_one_sub_marcumQ1`:
  conditional Rician CDF integral identity for `fasPortConditionalPDF`.

## Source correspondence

* `Draft_SPAWC22.tex` (`arXiv:2205.01711v1`):
  - Section III, Eq. (8) (line 124): `marcumQ1_zero_left`.
  - Appendix A, Eqs. (16)–(17) steps (b)–(c) (lines 234–243): `marcumQ1`,
    `one_sub_marcumQ1_eq_integral`, `integral_fasPortConditionalPDF_eq_one_sub_marcumQ1`,
    `setIntegral_fasPortConditionalPDF_Ioc_eq_one_sub_marcumQ1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2205_01711

/-! ### First-order Marcum $Q$-function $Q_1(a, b)$ and conditional Rician CDF -/

/-- The first-order Marcum $Q$-function
$$Q_1(a, b) = \int_b^\infty x \exp\left(-\frac{x^2 + a^2}{2}\right) I_0(a x)\, dx.$$ -/
def marcumQ1 (a b : ℝ) : ℝ :=
  ∫ x in Ioi b, x * Real.exp (-(x ^ 2 + a ^ 2) / 2) * Real.besselI 0 (a * x)

/-- Unfolds `marcumQ1` to its defining improper integral over $(b, \infty)$. -/
theorem marcumQ1_def (a b : ℝ) :
    marcumQ1 a b =
      ∫ x in Ioi b, x * Real.exp (-(x ^ 2 + a ^ 2) / 2) * Real.besselI 0 (a * x) := by rfl

/-- `marcumQ1` is even in its first argument: $Q_1(\lvert a\rvert, b) = Q_1(a, b)$. -/
@[simp]
theorem marcumQ1_abs_left (a b : ℝ) : marcumQ1 |a| b = marcumQ1 a b := by
  unfold marcumQ1
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [sq_abs]
  congr 1
  rcases abs_cases a with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, neg_mul, besselI_zero_neg]

/-- For $x > 0$, the Marcum $Q_1$ integrand $x \exp(-(x^2 + a^2) / 2) I_0(a x)$ coincides with
`TauCeti`'s standard-scale Rice density `TauCeti.Probability.noncentralChiPDFReal 2 ‖a‖₊ 1 x`. -/
theorem marcumQ1_integrand_eq_noncentralChiPDFReal (a : ℝ) {x : ℝ} (hx : 0 < x) :
    x * Real.exp (-(x ^ 2 + a ^ 2) / 2) * Real.besselI 0 (a * x) =
      TauCeti.Probability.noncentralChiPDFReal 2 ‖a‖₊ 1 x := by
  rw [TauCeti.Probability.noncentralChiPDFReal_two_eq_besselI ‖a‖₊ one_pos hx]
  simp only [div_one, one_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs]
  rcases abs_cases a with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, neg_mul, besselI_zero_neg]

/-- The Marcum $Q_1$ integrand $x \exp(-(x^2 + a^2) / 2) I_0(a x)$ is integrable on $(0, \infty)$.
-/
theorem integrableOn_marcumQ1_integrand_Ioi_zero (a : ℝ) :
    IntegrableOn (fun x ↦ x * Real.exp (-(x ^ 2 + a ^ 2) / 2) * Real.besselI 0 (a * x))
      (Ioi 0) := by
  have hint : IntegrableOn (TauCeti.Probability.noncentralChiPDFReal 2 ‖a‖₊ 1) (Ioi 0) := by
    have hprob := TauCeti.Probability.isProbabilityMeasure_noncentralChiMeasure
      (k := 2) (δ := ‖a‖₊) (s := 1) (by norm_num) one_pos
    have hmeas := TauCeti.Probability.measurable_noncentralChiPDFReal 2 ‖a‖₊ 1
    have hnn := TauCeti.Probability.noncentralChiPDFReal_nonneg 2 ‖a‖₊ 1
    refine ⟨hmeas.aestronglyMeasurable.restrict, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)]
    simp_rw [← TauCeti.Probability.noncentralChiPDF_eq_ofReal]
    rw [← withDensity_apply _ measurableSet_Ioi,
      ← TauCeti.Probability.noncentralChiMeasure_eq_withDensity (by norm_num) one_pos]
    exact measure_lt_top _ _
  refine hint.congr_fun (fun x hx ↦ (marcumQ1_integrand_eq_noncentralChiPDFReal a hx).symm)
    measurableSet_Ioi

/-- The Marcum $Q_1$ integrand is integrable on $(b, \infty)$ for every $b \ge 0$. -/
theorem integrableOn_marcumQ1_integrand_Ioi (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn (fun x ↦ x * Real.exp (-(x ^ 2 + a ^ 2) / 2) * Real.besselI 0 (a * x))
      (Ioi b) :=
  (integrableOn_marcumQ1_integrand_Ioi_zero a).mono_set (Ioi_subset_Ioi hb)

/-- The Marcum $Q_1$ integrand is continuous on $\mathbb{R}$, hence integrable on any bounded
interval. -/
theorem continuous_marcumQ1_integrand (a : ℝ) :
    Continuous (fun x : ℝ ↦ x * Real.exp (-(x ^ 2 + a ^ 2) / 2) * Real.besselI 0 (a * x)) := by
  have h0 : Continuous (Real.besselI 0) := by
    simpa using Real.continuous_besselI_natCast 0
  have hI : Continuous (fun x : ℝ ↦ Real.besselI 0 (a * x)) :=
    h0.comp (continuous_const.mul continuous_id')
  exact ((by fun_prop : Continuous fun x : ℝ ↦ x * Real.exp (-(x ^ 2 + a ^ 2) / 2))).mul hI

/-- Full-half-line normalization of the Rice / Marcum $Q_1$ density:
$$\int_0^\infty x \exp\left(-\frac{x^2 + a^2}{2}\right) I_0(a x)\, dx = 1.$$ -/
@[simp]
theorem marcumQ1_zero_right (a : ℝ) : marcumQ1 a 0 = 1 := by
  unfold marcumQ1
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun x hx ↦ marcumQ1_integrand_eq_noncentralChiPDFReal a hx)]
  have hprob := TauCeti.Probability.isProbabilityMeasure_noncentralChiMeasure
    (k := 2) (δ := ‖a‖₊) (s := 1) (by norm_num) one_pos
  have hmeas := TauCeti.Probability.measurable_noncentralChiPDFReal 2 ‖a‖₊ 1
  have hnn := TauCeti.Probability.noncentralChiPDFReal_nonneg 2 ‖a‖₊ 1
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas.aestronglyMeasurable.restrict]
  simp_rw [← TauCeti.Probability.noncentralChiPDF_eq_ofReal]
  rw [← withDensity_apply _ measurableSet_Ioi,
    ← TauCeti.Probability.noncentralChiMeasure_eq_withDensity (by norm_num) one_pos]
  have hae :
      (Ioi (0 : ℝ) : Set ℝ) =ᵐ[TauCeti.Probability.noncentralChiMeasure 2 ‖a‖₊ 1] univ := by
    filter_upwards [TauCeti.Probability.ae_pos_noncentralChiMeasure (k := 2) (by norm_num) ‖a‖₊ 1]
      with x hx
    simp [hx]
  rw [measure_congr hae, measure_univ, ENNReal.toReal_one]

/-- For $a = 0$ and $b \ge 0$, the first-order Marcum $Q$-function simplifies to
$$Q_1(0, b) = \int_b^\infty x e^{-x^2 / 2}\, dx = e^{-b^2 / 2}.$$ -/
theorem marcumQ1_zero_left {b : ℝ} (hb : 0 ≤ b) :
    marcumQ1 0 b = Real.exp (-b ^ 2 / 2) ∧
      (∫ x in Ioi b, x * Real.exp (-x ^ 2 / 2)) = Real.exp (-b ^ 2 / 2) := by
  have hInt : (∫ x in Ioi b, x * Real.exp (-x ^ 2 / 2)) = Real.exp (-b ^ 2 / 2) := by
    have hderiv : ∀ x ∈ Ici b,
        HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) (x * Real.exp (-x ^ 2 / 2)) x := by
      intro x _
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
        convert hpow.neg.div_const 2 using 1
        ring
      convert h1.exp.neg using 1
      ring
    have hpos : ∀ x ∈ Ioi b, 0 ≤ x * Real.exp (-x ^ 2 / 2) := by
      intro x hx
      have hx0 : 0 ≤ x := hb.trans (le_of_lt hx)
      positivity
    have htend : Tendsto (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
      rw [← neg_zero]
      refine Tendsto.neg ?_
      have hsq : Tendsto (fun t : ℝ ↦ -t ^ 2 / 2) atTop atBot := by
        have h2 : Tendsto (fun t : ℝ ↦ t ^ 2 * (2⁻¹ : ℝ)) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_mul_const (by positivity)
        have h3 : Tendsto (fun t : ℝ ↦ -(t ^ 2 * (2⁻¹ : ℝ))) atTop atBot :=
          tendsto_neg_atTop_atBot.comp h2
        refine h3.congr fun t ↦ by ring
      exact Real.tendsto_exp_atBot.comp hsq
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htend
    linarith
  refine ⟨?_, hInt⟩
  unfold marcumQ1
  simp only [zero_pow two_ne_zero, add_zero, zero_mul, Real.besselI_zero, ↓reduceIte, mul_one]
  exact hInt

/-- Complementarity of the first-order Marcum $Q$-function: for all $a \in \mathbb{R}$ and
$b \ge 0$,
$$1 - Q_1(a, b) = \int_0^b x \exp\left(-\frac{x^2 + a^2}{2}\right) I_0(a x)\, dx.$$ -/
theorem one_sub_marcumQ1_eq_integral (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    1 - marcumQ1 a b =
      ∫ x in (0 : ℝ)..b, x * Real.exp (-(x ^ 2 + a ^ 2) / 2) * Real.besselI 0 (a * x) := by
  set f : ℝ → ℝ := fun x ↦ x * Real.exp (-(x ^ 2 + a ^ 2) / 2) * Real.besselI 0 (a * x)
  have h1 : marcumQ1 a 0 = 1 := marcumQ1_zero_right a
  rw [← h1, marcumQ1_def, marcumQ1_def, intervalIntegral.integral_of_le hb]
  have hunion : Ioc 0 b ∪ Ioi b = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hb
  have hdisj : Disjoint (Ioc 0 b) (Ioi b) := Ioc_disjoint_Ioi_same
  have hint0 : IntegrableOn f (Ioi 0) := integrableOn_marcumQ1_integrand_Ioi_zero a
  have hsplit : (∫ x in Ioi (0 : ℝ), f x) = (∫ x in Ioc 0 b, f x) + (∫ x in Ioi b, f x) := by
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi
      (hint0.mono_set Ioc_subset_Ioi_self) (hint0.mono_set (Ioi_subset_Ioi hb))]
  linarith

/-- Conditional Rician CDF integral identity: for $\sigma > 0$, $\mu^2 < 1$, $x_1 \in \mathbb{R}$,
and $x_{\mathrm{th}} \ge 0$,
$$\int_0^{x_{\mathrm{th}}} \frac{2 x_k}{\sigma^2 (1 - \mu^2)}
  \exp\left(-\frac{x_k^2 + \mu^2 x_1^2}{\sigma^2 (1 - \mu^2)}\right)
  I_0\left(\frac{2 \mu x_1 x_k}{\sigma^2 (1 - \mu^2)}\right) dx_k
= 1 - Q_1\left(\sqrt{\frac{2 \mu^2}{\sigma^2 (1 - \mu^2)}}\, x_1,
  \sqrt{\frac{2}{\sigma^2 (1 - \mu^2)}}\, x_{\mathrm{th}}\right).$$ -/
theorem integral_fasPortConditionalPDF_eq_one_sub_marcumQ1 {σ μ x₁ xth : ℝ}
    (hσ : 0 < σ) (hμ : μ ^ 2 < 1) (hxth : 0 ≤ xth) :
    (∫ xk in (0 : ℝ)..xth, fasPortConditionalPDF σ μ x₁ xk) =
      1 - marcumQ1 (√(2 * μ ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) * x₁)
        (√(2 / (σ ^ 2 * (1 - μ ^ 2))) * xth) := by
  set A : ℝ := σ ^ 2 * (1 - μ ^ 2)
  have hA : 0 < A := mul_pos (sq_pos_of_pos hσ) (sub_pos.mpr hμ)
  set c : ℝ := √(2 / A)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos two_pos hA)
  have hc2 : c ^ 2 = 2 / A := Real.sq_sqrt (div_nonneg two_pos.le hA.le)
  set a : ℝ := √(2 * μ ^ 2 / A) * x₁
  have ha_eq : a = |μ| * c * x₁ := by
    dsimp [a, c]
    rw [show 2 * μ ^ 2 / A = μ ^ 2 * (2 / A) by ring,
      Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq_eq_abs]
  have ha2 : a ^ 2 / 2 = μ ^ 2 * x₁ ^ 2 / A := by
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hhb : 0 ≤ c * xth := mul_nonneg hc.le hxth
  rw [one_sub_marcumQ1_eq_integral a hhb]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ t * Real.exp (-(t ^ 2 + a ^ 2) / 2) * Real.besselI 0 (a * t)) hc.ne'
    (a := 0) (b := xth)
  simp only [mul_zero, smul_eq_mul] at hcomp
  have hcomp' : (∫ x in (0 : ℝ)..c * xth,
      x * Real.exp (-(x ^ 2 + a ^ 2) / 2) * Real.besselI 0 (a * x)) =
      ∫ xk in (0 : ℝ)..xth,
        c * ((c * xk) * Real.exp (-((c * xk) ^ 2 + a ^ 2) / 2) *
          Real.besselI 0 (a * (c * xk))) := by
    rw [intervalIntegral.integral_const_mul, hcomp, mul_inv_cancel_left₀ hc.ne']
  rw [hcomp']
  refine intervalIntegral.integral_congr fun xk _ ↦ ?_
  rw [← fasPortConditionalPDF_abs_corr, fasPortConditionalPDF_def]
  have hA_abs : σ ^ 2 * (1 - |μ| ^ 2) = A := by
    dsimp [A]
    rw [sq_abs]
  rw [hA_abs]
  have h_pref : c * (c * xk) = 2 * xk / A := by
    calc c * (c * xk) = c ^ 2 * xk := by ring
      _ = 2 * xk / A := by rw [hc2]; ring
  have h_exp : -((c * xk) ^ 2 + a ^ 2) / 2 = -(xk ^ 2 + |μ| ^ 2 * x₁ ^ 2) / A := by
    rw [sq_abs, mul_pow, hc2]
    have : a ^ 2 = 2 * (μ ^ 2 * x₁ ^ 2 / A) := by linarith [ha2]
    rw [this]
    ring
  have h_bess : a * (c * xk) = 2 * |μ| * x₁ * xk / A := by
    rw [ha_eq]
    calc |μ| * c * x₁ * (c * xk) = c ^ 2 * |μ| * x₁ * xk := by ring
      _ = 2 * |μ| * x₁ * xk / A := by rw [hc2]; ring
  rw [h_exp, h_bess]
  calc 2 * xk / A * Real.exp (-(xk ^ 2 + |μ| ^ 2 * x₁ ^ 2) / A) *
        Real.besselI 0 (2 * |μ| * x₁ * xk / A)
      = (c * (c * xk)) * Real.exp (-(xk ^ 2 + |μ| ^ 2 * x₁ ^ 2) / A) *
          Real.besselI 0 (2 * |μ| * x₁ * xk / A) := by rw [h_pref]
    _ = c * (c * xk * Real.exp (-(xk ^ 2 + |μ| ^ 2 * x₁ ^ 2) / A) *
          Real.besselI 0 (2 * |μ| * x₁ * xk / A)) := by ring

/-- Set-integral version of `integral_fasPortConditionalPDF_eq_one_sub_marcumQ1` over
`Ioc 0 xth`. -/
theorem setIntegral_fasPortConditionalPDF_Ioc_eq_one_sub_marcumQ1 {σ μ x₁ xth : ℝ}
    (hσ : 0 < σ) (hμ : μ ^ 2 < 1) (hxth : 0 ≤ xth) :
    (∫ xk in Ioc 0 xth, fasPortConditionalPDF σ μ x₁ xk) =
      1 - marcumQ1 (√(2 * μ ^ 2 / (σ ^ 2 * (1 - μ ^ 2))) * x₁)
        (√(2 / (σ ^ 2 * (1 - μ ^ 2))) * xth) := by
  rw [← intervalIntegral.integral_of_le hxth]
  exact integral_fasPortConditionalPDF_eq_one_sub_marcumQ1 hσ hμ hxth

end Papers.arxiv_2205_01711
