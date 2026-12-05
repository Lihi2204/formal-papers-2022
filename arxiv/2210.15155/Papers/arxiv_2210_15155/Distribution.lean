module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Kreer, Ayse Kizilersu, Jake Guscott,
   Lukas Christopher Schmitz, Anthony W. Thomas, "Maximum likelihood estimation for
   left-truncated log-logistic distributions with a given truncation point", arXiv:2210.15155
   (v1), https://arxiv.org/abs/2210.15155. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Pareto
public import TauCeti.Probability.Distributions.LogLogistic.Basic

/-!
# Left-Truncated Log-Logistic Distributions and Scaling Property

Formalizes Section 1 and Section 2.1 of Kreer, Kizilersu, Guscott, Schmitz, and Thomas
(`arXiv:2210.15155v1`), building directly on `TauCeti.Probability.logLogisticMeasure` and
`TauCeti.Probability.logLogisticPDFReal`.

## Main declarations

- `leftTruncLogLogisticPDFReal`: left-truncated log-logistic density
  $f_{LT}(x \mid \alpha, \beta; x_L)$
- `leftTruncLogLogisticCDFReal`: left-truncated log-logistic cumulative distribution function
- `leftTruncLogLogisticMeasure`: conditioned log-logistic law $\mathrm{LL}(\alpha, \beta; x_L)$
- `leftTruncLogLogisticQuantile`: inverse-CDF quantile transformation
- `leftTruncLogLogisticCDFReal_scale`, `map_mul_leftTruncLogLogisticMeasure`,
  `hasLaw_mul_leftTruncLogLogisticMeasure`: scaling property (Lemma 1)

## Source correspondence

- `loglogistic_paper_final.tex`, Section 1, Eqs. (1)–(3)
  (`eq:pdf_trunc`, `eq:cdf_trunc`, `eq:Xll_trunc`), lines 95–113.
- `loglogistic_paper_final.tex`, Section 2.1, Lemma 1
  (Scaling Property), lines 127–145.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_15155

open MeasureTheory ProbabilityTheory Set

public section

/-- Real-valued probability density function $f_{LT}(x \mid \alpha, \beta; x_L)$ of the
left-truncated log-logistic distribution with scale $\alpha > 0$, shape $\beta > 0$, and
truncation point $x_L \ge 0$, supported on $(x_L, \infty)$. -/
noncomputable def leftTruncLogLogisticPDFReal (α β xL x : ℝ) : ℝ :=
  if xL < x then (1 + (xL / α) ^ β) * TauCeti.Probability.logLogisticPDFReal α β x else 0

/-- Definitional equation for `leftTruncLogLogisticPDFReal`. -/
theorem leftTruncLogLogisticPDFReal_def (α β xL x : ℝ) :
    leftTruncLogLogisticPDFReal α β xL x =
      if xL < x then (1 + (xL / α) ^ β) * TauCeti.Probability.logLogisticPDFReal α β x else 0 := by
  unfold leftTruncLogLogisticPDFReal
  rfl

/-- Below or at the truncation point $x_L$, `leftTruncLogLogisticPDFReal` vanishes. -/
@[simp]
theorem leftTruncLogLogisticPDFReal_of_le {α β xL x : ℝ} (hx : x ≤ xL) :
    leftTruncLogLogisticPDFReal α β xL x = 0 := by
  rw [leftTruncLogLogisticPDFReal_def]
  exact ite_eq_right fun h ↦ absurd h (not_lt_of_ge hx)

/-- Strictly above the truncation point $x_L$, `leftTruncLogLogisticPDFReal` rescales
`TauCeti.Probability.logLogisticPDFReal` by $1 + (x_L/\alpha)^\beta$. -/
theorem leftTruncLogLogisticPDFReal_of_gt {α β xL x : ℝ} (hx : xL < x) :
    leftTruncLogLogisticPDFReal α β xL x =
      (1 + (xL / α) ^ β) * TauCeti.Probability.logLogisticPDFReal α β x := by
  rw [leftTruncLogLogisticPDFReal_def]
  exact ite_eq_left hx

/-- Explicit closed-form density formula for $x > x_L \ge 0$ and $\alpha, \beta > 0$. -/
theorem leftTruncLogLogisticPDFReal_eq_formula {α β xL x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hxL : 0 ≤ xL) (hx : xL < x) :
    leftTruncLogLogisticPDFReal α β xL x =
      (1 + (xL / α) ^ β) * (β / α) * (x / α) ^ (β - 1) / (1 + (x / α) ^ β) ^ 2 := by
  have hx0 : 0 < x := lt_of_le_of_lt hxL hx
  rw [leftTruncLogLogisticPDFReal_of_gt hx,
    TauCeti.Probability.logLogisticPDFReal_of_pos hα hβ hx0]
  ring

/-- Relation between the left-truncated density and the untruncated survival function
$1 - F(x_L \mid \alpha, \beta)$. -/
theorem leftTruncLogLogisticPDFReal_div_one_sub_cdf {α β xL x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hxL : 0 ≤ xL) (hx : xL < x) :
    leftTruncLogLogisticPDFReal α β xL x =
      TauCeti.Probability.logLogisticPDFReal α β x /
        (1 - cdf (TauCeti.Probability.logLogisticMeasure α β) xL) := by
  rw [leftTruncLogLogisticPDFReal_of_gt hx,
    TauCeti.Probability.one_sub_cdf_logLogisticMeasure hα hβ hxL, div_inv_eq_mul, mul_comm]

/-- Positivity of `leftTruncLogLogisticPDFReal` for $x > x_L \ge 0$ and $\alpha, \beta > 0$. -/
theorem leftTruncLogLogisticPDFReal_pos {α β xL x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hxL : 0 ≤ xL) (hx : xL < x) :
    0 < leftTruncLogLogisticPDFReal α β xL x := by
  have hx0 : 0 < x := lt_of_le_of_lt hxL hx
  rw [leftTruncLogLogisticPDFReal_of_gt hx]
  have h1 : 0 < 1 + (xL / α) ^ β := by
    have : 0 ≤ (xL / α) ^ β := Real.rpow_nonneg (div_nonneg hxL hα.le) β
    linarith
  exact mul_pos h1 (TauCeti.Probability.logLogisticPDFReal_pos hα hβ hx0)

/-- Non-negativity of `leftTruncLogLogisticPDFReal` for $\alpha, \beta > 0$ and $x_L \ge 0$. -/
theorem leftTruncLogLogisticPDFReal_nonneg {α β xL : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hxL : 0 ≤ xL) (x : ℝ) :
    0 ≤ leftTruncLogLogisticPDFReal α β xL x := by
  by_cases hx : xL < x
  · exact (leftTruncLogLogisticPDFReal_pos hα hβ hxL hx).le
  · rw [leftTruncLogLogisticPDFReal_of_le (not_lt.mp hx)]

/-- Measurability of `leftTruncLogLogisticPDFReal α β xL`. -/
theorem measurable_leftTruncLogLogisticPDFReal (α β xL : ℝ) :
    Measurable (leftTruncLogLogisticPDFReal α β xL) := by
  unfold leftTruncLogLogisticPDFReal
  exact Measurable.ite measurableSet_Ioi
    ((TauCeti.Probability.measurable_logLogisticPDFReal α β).const_mul _)
    measurable_const

/-- Cumulative distribution function $F_{LT}(x \mid \alpha, \beta; x_L)$ of the left-truncated
log-logistic distribution, vanishing for $x \le x_L$. -/
noncomputable def leftTruncLogLogisticCDFReal (α β xL x : ℝ) : ℝ :=
  if x ≤ xL then 0 else ((x / α) ^ β - (xL / α) ^ β) / (1 + (x / α) ^ β)

/-- Definitional equation for `leftTruncLogLogisticCDFReal`. -/
theorem leftTruncLogLogisticCDFReal_def (α β xL x : ℝ) :
    leftTruncLogLogisticCDFReal α β xL x =
      if x ≤ xL then 0 else ((x / α) ^ β - (xL / α) ^ β) / (1 + (x / α) ^ β) := by
  unfold leftTruncLogLogisticCDFReal
  rfl

/-- Below or at $x_L$, `leftTruncLogLogisticCDFReal` is zero. -/
@[simp]
theorem leftTruncLogLogisticCDFReal_of_le {α β xL x : ℝ} (hx : x ≤ xL) :
    leftTruncLogLogisticCDFReal α β xL x = 0 := by
  rw [leftTruncLogLogisticCDFReal_def]
  exact ite_eq_left hx

/-- Strictly above $x_L$, `leftTruncLogLogisticCDFReal` equals
$\frac{(x/\alpha)^\beta - (x_L/\alpha)^\beta}{1 + (x/\alpha)^\beta}$. -/
theorem leftTruncLogLogisticCDFReal_of_gt {α β xL x : ℝ} (hx : xL < x) :
    leftTruncLogLogisticCDFReal α β xL x =
      ((x / α) ^ β - (xL / α) ^ β) / (1 + (x / α) ^ β) := by
  rw [leftTruncLogLogisticCDFReal_def]
  exact ite_eq_right fun h ↦ absurd h (not_le_of_gt hx)

/-- Agreement of `leftTruncLogLogisticCDFReal` with the conditioned untruncated CDF
$(F(x) - F(x_L)) / (1 - F(x_L))$ for $\alpha, \beta > 0$ and $0 \le x_L < x$. -/
theorem leftTruncLogLogisticCDFReal_eq_cond_cdf {α β xL x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hxL : 0 ≤ xL) (hx : xL < x) :
    leftTruncLogLogisticCDFReal α β xL x =
      (cdf (TauCeti.Probability.logLogisticMeasure α β) x -
        cdf (TauCeti.Probability.logLogisticMeasure α β) xL) /
        (1 - cdf (TauCeti.Probability.logLogisticMeasure α β) xL) := by
  have hx0 : 0 ≤ x := le_trans hxL hx.le
  rw [leftTruncLogLogisticCDFReal_of_gt hx,
    TauCeti.Probability.one_sub_cdf_logLogisticMeasure hα hβ hxL]
  have h1 : cdf (TauCeti.Probability.logLogisticMeasure α β) x = 1 - (1 + (x / α) ^ β)⁻¹ := by
    linarith [TauCeti.Probability.one_sub_cdf_logLogisticMeasure hα hβ hx0]
  have h2 : cdf (TauCeti.Probability.logLogisticMeasure α β) xL = 1 - (1 + (xL / α) ^ β)⁻¹ := by
    linarith [TauCeti.Probability.one_sub_cdf_logLogisticMeasure hα hβ hxL]
  rw [h1, h2]
  have ha : 0 < 1 + (x / α) ^ β := by
    have : 0 ≤ (x / α) ^ β := Real.rpow_nonneg (div_nonneg hx0 hα.le) β
    linarith
  have hb : 0 < 1 + (xL / α) ^ β := by
    have : 0 ≤ (xL / α) ^ β := Real.rpow_nonneg (div_nonneg hxL hα.le) β
    linarith
  field_simp [ha.ne', hb.ne']
  ring

/-- Probability measure $\mathrm{LL}(\alpha, \beta; x_L)$ obtained by conditioning
`TauCeti.Probability.logLogisticMeasure α β` on the open half-line $(x_L, \infty)$. -/
noncomputable def leftTruncLogLogisticMeasure (α β xL : ℝ) : Measure ℝ :=
  (TauCeti.Probability.logLogisticMeasure α β)[|Ioi xL]

/-- Definitional equation for `leftTruncLogLogisticMeasure`. -/
theorem leftTruncLogLogisticMeasure_def (α β xL : ℝ) :
    leftTruncLogLogisticMeasure α β xL = (TauCeti.Probability.logLogisticMeasure α β)[|Ioi xL] := by
  unfold leftTruncLogLogisticMeasure
  rfl

/-- Inverse-CDF quantile function generating a left-truncated log-logistic variate
$X(U) = \alpha \left(\frac{U + \eta}{1 - U}\right)^{1/\beta}$ from $U \in (0, 1)$, where
$\eta = (x_L / \alpha)^\beta$. -/
noncomputable def leftTruncLogLogisticQuantile (α β xL u : ℝ) : ℝ :=
  α * ((u + (xL / α) ^ β) / (1 - u)) ^ β⁻¹

/-- Definitional equation for `leftTruncLogLogisticQuantile`. -/
theorem leftTruncLogLogisticQuantile_def (α β xL u : ℝ) :
    leftTruncLogLogisticQuantile α β xL u = α * ((u + (xL / α) ^ β) / (1 - u)) ^ β⁻¹ := by
  unfold leftTruncLogLogisticQuantile
  rfl

/-- Equivalence of the two forms in Eq. (3) (`eq:Xll_trunc`):
$\left(\frac{\alpha^\beta u + x_L^\beta}{1 - u}\right)^{1/\beta}
= \alpha \left(\frac{u + \eta}{1 - u}\right)^{1/\beta}$. -/
theorem leftTruncLogLogisticQuantile_eq_pow {α β xL u : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hxL : 0 ≤ xL) (hu₀ : 0 < u) (hu₁ : u < 1) :
    leftTruncLogLogisticQuantile α β xL u =
      ((α ^ β * u + xL ^ β) / (1 - u)) ^ β⁻¹ := by
  rw [leftTruncLogLogisticQuantile_def]
  have h1u : 0 < 1 - u := sub_pos.mpr hu₁
  have hαβ : 0 < α ^ β := Real.rpow_pos_of_pos hα β
  have hq : 0 ≤ (u + (xL / α) ^ β) / (1 - u) := by
    refine div_nonneg ?_ h1u.le
    exact add_nonneg hu₀.le (Real.rpow_nonneg (div_nonneg hxL hα.le) β)
  have h_id : (α ^ β * u + xL ^ β) / (1 - u) = α ^ β * ((u + (xL / α) ^ β) / (1 - u)) := by
    rw [Real.div_rpow hxL hα.le]
    field_simp [h1u.ne', hαβ.ne']
  rw [h_id, Real.mul_rpow hαβ.le hq, ← Real.rpow_mul hα.le, mul_inv_cancel₀ hβ.ne',
    Real.rpow_one]

/-- Exact right-inverse property $F_{LT}(Q_{LT}(u)) = u$ for $u \in (0, 1)$. -/
theorem leftTruncLogLogisticCDFReal_quantile {α β xL u : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hxL : 0 ≤ xL) (hu₀ : 0 < u) (hu₁ : u < 1) :
    leftTruncLogLogisticCDFReal α β xL (leftTruncLogLogisticQuantile α β xL u) = u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu₁
  have hη : 0 ≤ (xL / α) ^ β := Real.rpow_nonneg (div_nonneg hxL hα.le) β
  have hratio : 0 < (u + (xL / α) ^ β) / (1 - u) := div_pos (by linarith) h1u
  have hq_pos : 0 < leftTruncLogLogisticQuantile α β xL u :=
    mul_pos hα (Real.rpow_pos_of_pos hratio β⁻¹)
  have hpow : (leftTruncLogLogisticQuantile α β xL u / α) ^ β =
      (u + (xL / α) ^ β) / (1 - u) := by
    rw [leftTruncLogLogisticQuantile_def, mul_div_cancel_left₀ _ hα.ne',
      ← Real.rpow_mul hratio.le, inv_mul_cancel₀ hβ.ne', Real.rpow_one]
  have hgt : xL < leftTruncLogLogisticQuantile α β xL u := by
    by_contra hle
    have hle' : leftTruncLogLogisticQuantile α β xL u ≤ xL := not_lt.mp hle
    have h1 : (leftTruncLogLogisticQuantile α β xL u / α) ^ β ≤ (xL / α) ^ β :=
      Real.rpow_le_rpow (div_nonneg hq_pos.le hα.le)
        (div_le_div_of_nonneg_right hle' hα.le) hβ.le
    rw [hpow, div_le_iff₀ h1u] at h1
    nlinarith
  rw [leftTruncLogLogisticCDFReal_of_gt hgt, hpow]
  have hden : 1 + (u + (xL / α) ^ β) / (1 - u) ≠ 0 := by
    have : 0 < 1 + (u + (xL / α) ^ β) / (1 - u) := by linarith
    exact this.ne'
  field_simp [h1u.ne', hden]
  ring

/-- **Lemma 1 (Scaling Property, CDF form)**: for any $k > 0$,
$F_{LT}(x \mid k\alpha, \beta; k x_L) = F_{LT}(x/k \mid \alpha, \beta; x_L)$. -/
theorem leftTruncLogLogisticCDFReal_scale {k : ℝ} (hk : 0 < k) (α β xL x : ℝ) :
    leftTruncLogLogisticCDFReal (k * α) β (k * xL) x =
      leftTruncLogLogisticCDFReal α β xL (x / k) := by
  by_cases hx : x ≤ k * xL
  · have hx' : x / k ≤ xL := (div_le_iff₀ hk).mpr (by simpa [mul_comm] using hx)
    rw [leftTruncLogLogisticCDFReal_of_le hx, leftTruncLogLogisticCDFReal_of_le hx']
  · have hxgt : k * xL < x := not_le.mp hx
    have hxgt' : xL < x / k := (lt_div_iff₀ hk).mpr (by simpa [mul_comm] using hxgt)
    rw [leftTruncLogLogisticCDFReal_of_gt hxgt, leftTruncLogLogisticCDFReal_of_gt hxgt']
    have h1 : x / (k * α) = (x / k) / α := by field_simp [hk.ne']
    have h2 : (k * xL) / (k * α) = xL / α := mul_div_mul_left xL α hk.ne'
    rw [h1, h2]

/-- **Lemma 1 (Scaling Property, PDF form)**: for any $k > 0$,
$f_{LT}(x \mid k\alpha, \beta; k x_L) = k^{-1} f_{LT}(x/k \mid \alpha, \beta; x_L)$. -/
theorem leftTruncLogLogisticPDFReal_scale {k : ℝ} (hk : 0 < k)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {xL : ℝ} (hxL : 0 ≤ xL) (x : ℝ) :
    leftTruncLogLogisticPDFReal (k * α) β (k * xL) x =
      k⁻¹ * leftTruncLogLogisticPDFReal α β xL (x / k) := by
  by_cases hx : x ≤ k * xL
  · have hx' : x / k ≤ xL := (div_le_iff₀ hk).mpr (by simpa [mul_comm] using hx)
    rw [leftTruncLogLogisticPDFReal_of_le hx, leftTruncLogLogisticPDFReal_of_le hx', mul_zero]
  · have hxgt : k * xL < x := not_le.mp hx
    have hxgt' : xL < x / k := (lt_div_iff₀ hk).mpr (by simpa [mul_comm] using hxgt)
    rw [leftTruncLogLogisticPDFReal_eq_formula (mul_pos hk hα) hβ (mul_nonneg hk.le hxL) hxgt,
      leftTruncLogLogisticPDFReal_eq_formula hα hβ hxL hxgt']
    have h1 : x / (k * α) = (x / k) / α := by field_simp [hk.ne']
    have h2 : (k * xL) / (k * α) = xL / α := mul_div_mul_left xL α hk.ne'
    rw [h1, h2]
    field_simp [hk.ne', hα.ne']

/-- **Lemma 1 (Scaling Property, measure pushforward)**: scaling
`leftTruncLogLogisticMeasure α β xL` by $k > 0$ yields
`leftTruncLogLogisticMeasure (k * α) β (k * xL)`. -/
theorem map_mul_leftTruncLogLogisticMeasure {k : ℝ} (hk : 0 < k) (α β xL : ℝ) :
    (leftTruncLogLogisticMeasure α β xL).map (k * ·) =
      leftTruncLogLogisticMeasure (k * α) β (k * xL) := by
  rw [leftTruncLogLogisticMeasure_def, leftTruncLogLogisticMeasure_def,
    ← TauCeti.Probability.map_mul_logLogisticMeasure hk α β]
  have h_emb : MeasurableEmbedding (fun x : ℝ ↦ k * x) :=
    (Homeomorph.mulLeft₀ k hk.ne').measurableEmbedding
  have h_pre : (fun x : ℝ ↦ k * x) ⁻¹' Ioi (k * xL) = Ioi xL := by
    ext x
    simp [mul_lt_mul_iff_right₀ hk]
  ext s hs
  rw [Measure.map_apply h_emb.measurable hs, cond_apply measurableSet_Ioi,
    cond_apply measurableSet_Ioi, Measure.map_apply h_emb.measurable measurableSet_Ioi,
    Measure.map_apply h_emb.measurable (measurableSet_Ioi.inter hs), Set.preimage_inter, h_pre]

/-- **Lemma 1 (Scaling Property, random variables)**: if $X \sim \mathrm{LL}(\alpha, \beta; x_L)$
and $k > 0$, then $kX \sim \mathrm{LL}(k\alpha, \beta; kx_L)$. -/
theorem hasLaw_mul_leftTruncLogLogisticMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {α β xL k : ℝ} (hk : 0 < k)
    (hX : HasLaw X (leftTruncLogLogisticMeasure α β xL) P) :
    HasLaw (fun ω ↦ k * X ω) (leftTruncLogLogisticMeasure (k * α) β (k * xL)) P := by
  rw [← map_mul_leftTruncLogLogisticMeasure hk]
  exact (hasLaw_map (measurable_const.mul measurable_id).aemeasurable).comp hX

end

end Papers.arxiv_2210_15155
