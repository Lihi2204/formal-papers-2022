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

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Papers.arxiv_2210_15155.Distribution
public import Papers.arxiv_2210_15155.Likelihood

import Papers.arxiv_2210_15155.MainTheorems

/-!
# Goodness-of-Fit Statistics, Critical-Value Interpolation, and Scale Recovery

Formalizes Section 3 and the scale recovery relation of Section 4.1 of Kreer, Kizilersu, Guscott,
Schmitz, and Thomas (`arXiv:2210.15155v1`), connecting `leftTruncLogLogisticMeasure` to the
Kolmogorov–Smirnov and Anderson–Darling goodness-of-fit statistics, truncation percentage $p$,
critical-value interpolation formula (`eq:interpol`), and scale recovery
$\hat{\alpha} = \hat{\lambda}^{1/\hat{\beta}}$.

## Main declarations

- `isProbabilityMeasure_leftTruncLogLogisticMeasure`, `cdf_leftTruncLogLogisticMeasure`,
  `continuous_leftTruncLogLogisticCDFReal`, `leftTruncLogLogisticCDFReal_lt_one`,
  `leftTruncLogLogisticCDFReal_pos`, `leftTruncLogLogisticLambdaCDFReal`,
  `leftTruncLogLogisticLambdaCDFReal_rpow_eq`: probability-measure and $\lambda$-CDF bridge
- `ksStatLiteral`, `ksStatOrder`, `ksStatScaled`,
  `kolmogorovSmirnovDist_empirical_eq_ksStatOrder`, `ksStatScaled_scale`,
  `ksStatLiteral_second_branch_neg_example`,
  `ksStatLiteral_lt_kolmogorovSmirnovDist_example`: KS distance (`eq:KS`)
- `andersonDarlingStat`, `andersonDarlingStat_scale`: Anderson–Darling statistic (`eq:AD`)
- `truncationPct`, `truncationPct_eq_cdf`, `truncationPct_eq_inv`: truncation percentage $p$
- `InterpolCoeffs`, `gofCriticalInterpol`, `adCoeffs85`–`adCoeffs99`, `ksCoeffs85`–`ksCoeffs99`:
  interpolation formula (`eq:interpol`) and Table `tab:theta` coefficients
- `scaleFromLambda`, `scaleFromLambda_rpow`: scale recovery
  $\hat{\alpha} = \hat{\lambda}^{1/\hat{\beta}}$

## Source correspondence

- `loglogistic_paper_final.tex`: Sec. 3.1, Eqs. (`eq:KS`),
  (`eq:AD`), lines 385–410; Sec. 3.2, `eq:interpol`, lines 411–457; Sec. 4.1, lines 486–489;
  Appendix Table `tab:theta`, lines 1200–1215.
- Both Eq. (`eq:KS`) and Eq. (`eq:AD`) tacitly treat the sample $X_0 \le \dots \le X_{N-1}$ as
  sorted in ascending order (`Monotone X`); `ksStatOrder_unsorted_ne_example` illustrates why
  `Monotone X` is needed in `kolmogorovSmirnovDist_empirical_eq_ksStatOrder`.

## Formalization Notes

- Minor discrepancy in Eq. (`eq:KS`) (line 395): the second term inside the maximum is written as
  $\frac{i-1}{N} - F(X_i \mid \hat{\lambda}, \hat{\beta})$ instead of
  $F(X_i \mid \hat{\lambda}, \hat{\beta}) - \frac{i-1}{N}$. Because $(i-1)/N - F(X_i) <
  i/N - F(X_i)$, the second branch is always strictly dominated and negative on small/moderate
  indices, causing `ksStatLiteral` to strictly underestimate `kolmogorovSmirnovDist` even on a
  sorted $N = 3$ sample evaluated at its genuine global MLE
  (`ksStatLiteral_second_branch_neg_example`, `ksStatLiteral_lt_kolmogorovSmirnovDist_example`).
  Replacing the second branch with $F(X_i) - (i-1)/N$ (`ksStatOrder`) recovers
  `kolmogorovSmirnovDist` exactly (`kolmogorovSmirnovDist_empirical_eq_ksStatOrder`).
-/

namespace Papers.arxiv_2210_15155

open Filter MeasureTheory ProbabilityTheory Set Topology

public section

/-! ### Measure and CDF Bridge for `leftTruncLogLogisticMeasure` -/

private lemma logLogisticMeasure_real_Ioi {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (xL : ℝ) :
    (TauCeti.Probability.logLogisticMeasure α β).real (Ioi xL) =
      1 - cdf (TauCeti.Probability.logLogisticMeasure α β) xL := by
  have hprob := TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure hα hβ
  rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic,
    measureReal_def, measure_univ, ENNReal.toReal_one, cdf_eq_real]

private lemma logLogisticMeasure_Ioi_ne_zero {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {xL : ℝ} (hxL : 0 ≤ xL) :
    TauCeti.Probability.logLogisticMeasure α β (Ioi xL) ≠ 0 := by
  have hreal : (TauCeti.Probability.logLogisticMeasure α β).real (Ioi xL) =
      (1 + (xL / α) ^ β)⁻¹ := by
    rw [logLogisticMeasure_real_Ioi hα hβ xL,
      TauCeti.Probability.one_sub_cdf_logLogisticMeasure hα hβ hxL]
  have hpos : 0 < (1 + (xL / α) ^ β)⁻¹ := by
    have : 0 ≤ (xL / α) ^ β := Real.rpow_nonneg (div_nonneg hxL hα.le) β
    positivity
  intro h0
  rw [measureReal_def, h0, ENNReal.toReal_zero] at hreal
  linarith

/-- For $\alpha, \beta > 0$ and $x_L \ge 0$, `leftTruncLogLogisticMeasure α β xL` is a Borel
probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_leftTruncLogLogisticMeasure {α β xL : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hxL : 0 ≤ xL) :
    IsProbabilityMeasure (leftTruncLogLogisticMeasure α β xL) := by
  have hprob := TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure hα hβ
  rw [leftTruncLogLogisticMeasure_def]
  exact ProbabilityTheory.cond_isProbabilityMeasure
    (logLogisticMeasure_Ioi_ne_zero hα hβ hxL)

/-- Agreement of the measure-theoretic CDF
`ProbabilityTheory.cdf (leftTruncLogLogisticMeasure α β xL)` with the explicit formula
`leftTruncLogLogisticCDFReal α β xL` for $\alpha, \beta > 0$ and $x_L \ge 0$. -/
theorem cdf_leftTruncLogLogisticMeasure {α β xL : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hxL : 0 ≤ xL) (x : ℝ) :
    cdf (leftTruncLogLogisticMeasure α β xL) x = leftTruncLogLogisticCDFReal α β xL x := by
  have hprob_lt := isProbabilityMeasure_leftTruncLogLogisticMeasure hα hβ hxL
  have hprob_ll := TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure hα hβ
  rw [cdf_eq_real, measureReal_def, leftTruncLogLogisticMeasure_def,
    cond_apply measurableSet_Ioi, ENNReal.toReal_mul, ENNReal.toReal_inv]
  by_cases hx : x ≤ xL
  · rw [Set.Ioi_inter_Iic, Set.Ioc_eq_empty (not_lt.mpr hx), measure_empty, ENNReal.toReal_zero,
      mul_zero, leftTruncLogLogisticCDFReal_of_le hx]
  · have hxgt : xL < x := lt_of_not_ge hx
    rw [Set.Ioi_inter_Iic, ← measureReal_def, ← measureReal_def,
      (TauCeti.Probability.logLogisticMeasure α β).measureReal_Ioc_eq_cdf_sub hxgt.le,
      logLogisticMeasure_real_Ioi hα hβ xL, ← div_eq_inv_mul,
      ← leftTruncLogLogisticCDFReal_eq_cond_cdf hα hβ hxL hxgt]

/-- Continuity of `leftTruncLogLogisticCDFReal α β xL` on $\mathbb{R}$ for $\alpha, \beta > 0$
and $x_L \ge 0$. -/
theorem continuous_leftTruncLogLogisticCDFReal {α β xL : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hxL : 0 ≤ xL) :
    Continuous (leftTruncLogLogisticCDFReal α β xL) := by
  let g : ℝ → ℝ := fun x ↦ ((x / α) ^ β - (xL / α) ^ β) / (1 + (x / α) ^ β)
  have hg_cont : ContinuousOn g (Ici xL) := by
    have hrpow : Continuous (fun x : ℝ ↦ (x / α) ^ β) :=
      (continuous_id.div_const α).rpow_const fun _ ↦ Or.inr hβ.le
    refine ContinuousOn.div (hrpow.sub continuous_const).continuousOn
      (continuous_const.add hrpow).continuousOn fun x hx ↦ ?_
    have hx0 : 0 ≤ x := le_trans hxL hx
    have hpow : 0 ≤ (x / α) ^ β := Real.rpow_nonneg (div_nonneg hx0 hα.le) β
    linarith
  have hle_cont : ContinuousOn (leftTruncLogLogisticCDFReal α β xL) (Iic xL) :=
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Iic xL)).congr
      fun _ hx ↦ leftTruncLogLogisticCDFReal_of_le hx
  have hge_cont : ContinuousOn (leftTruncLogLogisticCDFReal α β xL) (Ici xL) := by
    refine hg_cont.congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hlt
    · simp [g]
    · exact leftTruncLogLogisticCDFReal_of_gt hlt
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := xL)]
  exact hle_cont.union_of_isClosed hge_cont isClosed_Iic isClosed_Ici

/-- Strict upper bound $F_{LT}(x \mid \alpha, \beta; x_L) < 1$ on all of $\mathbb{R}$ for
$\alpha, \beta > 0$ and $x_L \ge 0$. -/
theorem leftTruncLogLogisticCDFReal_lt_one {α β xL : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hxL : 0 ≤ xL) (x : ℝ) :
    leftTruncLogLogisticCDFReal α β xL x < 1 := by
  by_cases hx : x ≤ xL
  · rw [leftTruncLogLogisticCDFReal_of_le hx]; exact zero_lt_one
  · have hxgt : xL < x := lt_of_not_ge hx
    have hx0 : 0 ≤ x := hxL.trans hxgt.le
    have hsurv : 0 < 1 - cdf (TauCeti.Probability.logLogisticMeasure α β) xL := by
      have : 0 ≤ (xL / α) ^ β := Real.rpow_nonneg (div_nonneg hxL hα.le) β
      rw [TauCeti.Probability.one_sub_cdf_logLogisticMeasure hα hβ hxL]; positivity
    have hcdfx : cdf (TauCeti.Probability.logLogisticMeasure α β) x < 1 := by
      have : 0 ≤ (x / α) ^ β := Real.rpow_nonneg (div_nonneg hx0 hα.le) β
      linarith [TauCeti.Probability.one_sub_cdf_logLogisticMeasure hα hβ hx0,
        show (0 : ℝ) < (1 + (x / α) ^ β)⁻¹ by positivity]
    rw [leftTruncLogLogisticCDFReal_eq_cond_cdf hα hβ hxL hxgt, div_lt_one hsurv]
    linarith

/-- Strict positivity $0 < F_{LT}(x \mid \alpha, \beta; x_L)$ for $x > x_L \ge 0$ and
$\alpha, \beta > 0$. -/
theorem leftTruncLogLogisticCDFReal_pos {α β xL : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hxL : 0 ≤ xL) {x : ℝ} (hx : xL < x) :
    0 < leftTruncLogLogisticCDFReal α β xL x := by
  have hlt : (xL / α) ^ β < (x / α) ^ β :=
    Real.rpow_lt_rpow (div_nonneg hxL hα.le) (div_lt_div_of_pos_right hx hα) hβ
  have hpowx : 0 ≤ (x / α) ^ β := Real.rpow_nonneg (div_nonneg (hxL.trans hx.le) hα.le) β
  rw [leftTruncLogLogisticCDFReal_of_gt hx]
  exact div_pos (sub_pos.mpr hlt) (by linarith)

/-- Non-negativity of `leftTruncLogLogisticCDFReal` for $\alpha, \beta > 0$ and $x_L \ge 0$. -/
theorem leftTruncLogLogisticCDFReal_nonneg {α β xL : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hxL : 0 ≤ xL) (x : ℝ) :
    0 ≤ leftTruncLogLogisticCDFReal α β xL x := by
  rw [← cdf_leftTruncLogLogisticMeasure hα hβ hxL]
  exact cdf_nonneg _ x

/-- Monotonicity of `leftTruncLogLogisticCDFReal` for $\alpha, \beta > 0$ and $x_L \ge 0$. -/
theorem monotone_leftTruncLogLogisticCDFReal {α β xL : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hxL : 0 ≤ xL) :
    Monotone (leftTruncLogLogisticCDFReal α β xL) := by
  intro x y hxy
  rw [← cdf_leftTruncLogLogisticMeasure hα hβ hxL x,
    ← cdf_leftTruncLogLogisticMeasure hα hβ hxL y]
  exact (cdf (leftTruncLogLogisticMeasure α β xL)).mono hxy

/-- Reparametrized left-truncated log-logistic cumulative distribution function
$F_{LT}(x \mid \lambda, \beta; x_L)$ with $\lambda = \alpha^\beta > 0$. -/
noncomputable def leftTruncLogLogisticLambdaCDFReal (lam β xL x : ℝ) : ℝ :=
  if x ≤ xL then 0 else (x ^ β / lam - xL ^ β / lam) / (1 + x ^ β / lam)

/-- Definitional equation for `leftTruncLogLogisticLambdaCDFReal`. -/
theorem leftTruncLogLogisticLambdaCDFReal_def (lam β xL x : ℝ) :
    leftTruncLogLogisticLambdaCDFReal lam β xL x =
      if x ≤ xL then 0 else (x ^ β / lam - xL ^ β / lam) / (1 + x ^ β / lam) := by
  unfold leftTruncLogLogisticLambdaCDFReal; rfl

/-- Below or at $x_L$, `leftTruncLogLogisticLambdaCDFReal` vanishes. -/
@[simp]
theorem leftTruncLogLogisticLambdaCDFReal_of_le {lam β xL x : ℝ} (hx : x ≤ xL) :
    leftTruncLogLogisticLambdaCDFReal lam β xL x = 0 := by
  rw [leftTruncLogLogisticLambdaCDFReal_def]; exact ite_eq_left hx

/-- Strictly above $x_L$, `leftTruncLogLogisticLambdaCDFReal` evaluates to
$(x^\beta/\lambda - x_L^\beta/\lambda)/(1 + x^\beta/\lambda)$. -/
theorem leftTruncLogLogisticLambdaCDFReal_of_gt {lam β xL x : ℝ} (hx : xL < x) :
    leftTruncLogLogisticLambdaCDFReal lam β xL x =
      (x ^ β / lam - xL ^ β / lam) / (1 + x ^ β / lam) := by
  rw [leftTruncLogLogisticLambdaCDFReal_def]; exact ite_eq_right (not_le_of_gt hx)

/-- Agreement of `leftTruncLogLogisticLambdaCDFReal lam β xL x` with
`leftTruncLogLogisticCDFReal (lam ^ β⁻¹) β xL x` for $\lambda, \beta > 0$ and $x_L \ge 0$. -/
theorem leftTruncLogLogisticLambdaCDFReal_rpow_eq {lam β xL : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) (hxL : 0 ≤ xL) (x : ℝ) :
    leftTruncLogLogisticLambdaCDFReal lam β xL x =
      leftTruncLogLogisticCDFReal (lam ^ β⁻¹) β xL x := by
  by_cases hx : x ≤ xL
  · rw [leftTruncLogLogisticLambdaCDFReal_of_le hx, leftTruncLogLogisticCDFReal_of_le hx]
  · have hxgt : xL < x := lt_of_not_ge hx
    have hx0 : 0 < x := lt_of_le_of_lt hxL hxgt
    have hα : 0 < lam ^ β⁻¹ := Real.rpow_pos_of_pos hlam β⁻¹
    have hαβ : (lam ^ β⁻¹) ^ β = lam := by
      rw [← Real.rpow_mul hlam.le, inv_mul_cancel₀ hβ.ne', Real.rpow_one]
    rw [leftTruncLogLogisticLambdaCDFReal_of_gt hxgt, leftTruncLogLogisticCDFReal_of_gt hxgt,
      Real.div_rpow hx0.le hα.le, Real.div_rpow hxL hα.le, hαβ]

/-! ### Kolmogorov–Smirnov Distance (Eq. `eq:KS`, Case 1 Minor Repair) -/

/-- Literal Kolmogorov–Smirnov expression from Eq. (`eq:KS`) (line 395), using `Fin.val`:
$\max_{0 \le i < N} \max\left(\frac{i + 1}{N} - F(X_i), \frac{i}{N} - F(X_i)\right)$.
Its second branch omits a sign reversal relative to $F(X_i) - \frac{i}{N}$. -/
noncomputable def ksStatLiteral {N : ℕ} (X : Fin N → ℝ) (F : ℝ → ℝ) : ℝ :=
  if h : 0 < N then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun i : Fin N ↦
      max (((i.val : ℝ) + 1) / N - F (X i)) ((i.val : ℝ) / N - F (X i))
  else 0

/-- Definitional equation for `ksStatLiteral`. -/
theorem ksStatLiteral_def {N : ℕ} (X : Fin N → ℝ) (F : ℝ → ℝ) :
    ksStatLiteral X F =
      if h : 0 < N then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun i : Fin N ↦
          max (((i.val : ℝ) + 1) / N - F (X i)) ((i.val : ℝ) / N - F (X i))
      else 0 := by
  unfold ksStatLiteral; rfl

/-- Evaluation of `ksStatLiteral` for $N > 0$. -/
theorem ksStatLiteral_of_pos {N : ℕ} (hN : 0 < N) (X : Fin N → ℝ) (F : ℝ → ℝ) :
    ksStatLiteral X F =
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i : Fin N ↦
        max (((i.val : ℝ) + 1) / N - F (X i)) ((i.val : ℝ) / N - F (X i)) := by
  rw [ksStatLiteral_def]; exact dite_eq_left hN

/-- Because $i/N - F(X_i) < (i+1)/N - F(X_i)$ for every $i$, the second branch in Eq. (`eq:KS`)
is strictly dominated and `ksStatLiteral` reduces to $\max_i ((i+1)/N - F(X_i))$. -/
theorem ksStatLiteral_eq_sup_succ_sub {N : ℕ} (hN : 0 < N) (X : Fin N → ℝ) (F : ℝ → ℝ) :
    ksStatLiteral X F =
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i : Fin N ↦
        ((i.val : ℝ) + 1) / N - F (X i) := by
  rw [ksStatLiteral_of_pos hN]
  refine Finset.sup'_congr _ rfl fun i _ ↦ max_eq_left ?_
  exact sub_le_sub_right (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)) _

/-- On any nonempty sample against `leftTruncLogLogisticCDFReal`, `ksStatLiteral` is strictly
positive (because the last index gives $1 - F(X_{N-1}) > 0$). -/
theorem ksStatLiteral_pos {N : ℕ} (hN : 0 < N) (X : Fin N → ℝ)
    {α β xL : ℝ} (hα : 0 < α) (hβ : 0 < β) (hxL : 0 ≤ xL) :
    0 < ksStatLiteral X (leftTruncLogLogisticCDFReal α β xL) := by
  rw [ksStatLiteral_eq_sup_succ_sub hN]
  let iLast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hlast := Finset.le_sup' (fun i : Fin N ↦ ((i.val : ℝ) + 1) / N -
    leftTruncLogLogisticCDFReal α β xL (X i)) (Finset.mem_univ iLast)
  have h1 : ((iLast.val : ℝ) + 1) / N = 1 := by
    have hi : (iLast.val : ℝ) + 1 = N := by
      exact_mod_cast (by simp [iLast]; omega : iLast.val + 1 = N)
    rw [hi, div_self (Nat.cast_ne_zero.mpr hN.ne')]
  linarith [h1 ▸ sub_pos.mpr (leftTruncLogLogisticCDFReal_lt_one hα hβ hxL (X iLast))]

/-- Repaired Kolmogorov–Smirnov order-statistic formula:
$\max_{0 \le i < N} \max\left(\frac{i + 1}{N} - F(X_i), F(X_i) - \frac{i}{N}\right)$. -/
noncomputable def ksStatOrder {N : ℕ} (X : Fin N → ℝ) (F : ℝ → ℝ) : ℝ :=
  if h : 0 < N then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun i : Fin N ↦
      max (((i.val : ℝ) + 1) / N - F (X i)) (F (X i) - (i.val : ℝ) / N)
  else 0

/-- Definitional equation for `ksStatOrder`. -/
theorem ksStatOrder_def {N : ℕ} (X : Fin N → ℝ) (F : ℝ → ℝ) :
    ksStatOrder X F =
      if h : 0 < N then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun i : Fin N ↦
          max (((i.val : ℝ) + 1) / N - F (X i)) (F (X i) - (i.val : ℝ) / N)
      else 0 := by
  unfold ksStatOrder; rfl

/-- Evaluation of `ksStatOrder` for $N > 0$. -/
theorem ksStatOrder_of_pos {N : ℕ} (hN : 0 < N) (X : Fin N → ℝ) (F : ℝ → ℝ) :
    ksStatOrder X F =
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i : Fin N ↦
        max (((i.val : ℝ) + 1) / N - F (X i)) (F (X i) - (i.val : ℝ) / N) := by
  rw [ksStatOrder_def]; exact dite_eq_left hN

/-- Scaled Kolmogorov–Smirnov test statistic $\sqrt{N}\, D_{\mathrm{KS}}(\hat{P}_X,
\mathrm{LL}(\alpha, \beta; x_L))$ (Section 3.1, line 399). -/
noncomputable def ksStatScaled {N : ℕ} (X : Fin N → ℝ) (α β xL : ℝ) : ℝ :=
  if h : 0 < N then
    Real.sqrt N * ProbabilityTheory.kolmogorovSmirnovDist
      (@TauCeti.Probability.empiricalMeasureOfFintype ℝ _ (Fin N) _
        (Fin.pos_iff_nonempty.mp h) X : Measure ℝ)
      (leftTruncLogLogisticMeasure α β xL)
  else 0

/-- Definitional equation for `ksStatScaled`. -/
theorem ksStatScaled_def {N : ℕ} (X : Fin N → ℝ) (α β xL : ℝ) :
    ksStatScaled X α β xL =
      if h : 0 < N then
        Real.sqrt N * ProbabilityTheory.kolmogorovSmirnovDist
          (@TauCeti.Probability.empiricalMeasureOfFintype ℝ _ (Fin N) _
            (Fin.pos_iff_nonempty.mp h) X : Measure ℝ)
          (leftTruncLogLogisticMeasure α β xL)
      else 0 := by
  unfold ksStatScaled; rfl

/-- Evaluation of `ksStatScaled` when `Fin N` is nonempty. -/
theorem ksStatScaled_eq_of_nonempty {N : ℕ} [Nonempty (Fin N)]
    (X : Fin N → ℝ) (α β xL : ℝ) :
    ksStatScaled X α β xL =
      Real.sqrt N * ProbabilityTheory.kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype X : Measure ℝ)
        (leftTruncLogLogisticMeasure α β xL) := by
  rw [ksStatScaled_def]; exact dite_eq_left (Fin.pos_iff_nonempty.mpr inferInstance)

private lemma empiricalCdf_le_of_lt {N : ℕ} [Nonempty (Fin N)] {X : Fin N → ℝ} (hX : Monotone X)
    (i : Fin N) {t : ℝ} (ht : t < X i) :
    ProbabilityTheory.empiricalCdfOfFintype X t ≤ (i.val : ℝ) / N := by
  rw [ProbabilityTheory.empiricalCdfOfFintype_apply, Fintype.card_fin]
  have hsub : (Finset.univ.filter fun j : Fin N ↦ X j ≤ t) ⊆ Finset.Iio i := by
    intro j hj
    rw [Finset.mem_Iio]
    by_contra hji
    linarith [hX (not_lt.mp hji), (Finset.mem_filter.mp hj).2]
  have hsum : (∑ j : Fin N, (Iic t).indicator (1 : ℝ → ℝ) (X j)) =
      ((Finset.univ.filter fun j : Fin N ↦ X j ≤ t).card : ℝ) := by
    rw [Finset.sum_indicator_eq_sum_filter]; simp
  have hcard : (Finset.univ.filter fun j : Fin N ↦ X j ≤ t).card ≤ i.val :=
    (Finset.card_le_card hsub).trans_eq (Fin.card_Iio i)
  rw [hsum, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg N)

private lemma succ_div_le_empiricalCdf_self {N : ℕ} [Nonempty (Fin N)] {X : Fin N → ℝ}
    (hX : Monotone X) (i : Fin N) :
    ((i.val : ℝ) + 1) / N ≤ ProbabilityTheory.empiricalCdfOfFintype X (X i) := by
  rw [ProbabilityTheory.empiricalCdfOfFintype_apply, Fintype.card_fin]
  have hsub : Finset.Iic i ⊆ Finset.univ.filter fun j : Fin N ↦ X j ≤ X i := fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hX (Finset.mem_Iic.mp hj)⟩
  have hsum : (∑ j : Fin N, (Iic (X i)).indicator (1 : ℝ → ℝ) (X j)) =
      ((Finset.univ.filter fun j : Fin N ↦ X j ≤ X i).card : ℝ) := by
    rw [Finset.sum_indicator_eq_sum_filter]; simp
  have hcard : i.val + 1 ≤ (Finset.univ.filter fun j : Fin N ↦ X j ≤ X i).card :=
    (Fin.card_Iic i).symm.trans_le (Finset.card_le_card hsub)
  rw [hsum, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg N)

private lemma ksStatOrder_nonneg_of_cdf {N : ℕ} (hN : 0 < N) (X : Fin N → ℝ)
    {ν : Measure ℝ} : 0 ≤ ksStatOrder X (cdf ν) := by
  rw [ksStatOrder_of_pos hN]
  let i0 : Fin N := ⟨0, hN⟩
  have hle := Finset.le_sup' (fun i : Fin N ↦
    max (((i.val : ℝ) + 1) / N - cdf ν (X i)) (cdf ν (X i) - (i.val : ℝ) / N))
    (Finset.mem_univ i0)
  have h0 : 0 ≤ cdf ν (X i0) - (i0.val : ℝ) / N := by simpa [i0] using cdf_nonneg ν (X i0)
  exact h0.trans ((le_max_right _ _).trans hle)

private lemma kolmogorovSmirnovDist_empirical_eq_ksStatOrder_of_continuous {N : ℕ}
    (hN : 0 < N) {X : Fin N → ℝ} (hX : Monotone X)
    (ν : Measure ℝ) (hcont : Continuous (cdf ν)) :
    ProbabilityTheory.kolmogorovSmirnovDist
      (@TauCeti.Probability.empiricalMeasureOfFintype ℝ _ (Fin N) _
        (Fin.pos_iff_nonempty.mp hN) X : Measure ℝ) ν =
      ksStatOrder X (cdf ν) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let g : Fin N → ℝ := fun i ↦
    max (((i.val : ℝ) + 1) / N - cdf ν (X i)) (cdf ν (X i) - (i.val : ℝ) / N)
  apply le_antisymm
  · rw [ProbabilityTheory.kolmogorovSmirnovDist_le_iff]
    intro t
    change |ProbabilityTheory.empiricalCdfOfFintype X t - cdf ν t| ≤ ksStatOrder X (cdf ν)
    have hks_nn : 0 ≤ ksStatOrder X (cdf ν) := ksStatOrder_nonneg_of_cdf hN X
    rw [ksStatOrder_of_pos hN] at hks_nn ⊢
    let S := Finset.univ.filter fun j : Fin N ↦ X j ≤ t
    have hemp : ProbabilityTheory.empiricalCdfOfFintype X t = (S.card : ℝ) / N := by
      rw [ProbabilityTheory.empiricalCdfOfFintype_apply, Fintype.card_fin,
        Finset.sum_indicator_eq_sum_filter]
      simp [S, div_eq_inv_mul]
    have hk_le : S.card ≤ N := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun j ↦ X j ≤ t)
    rw [hemp, abs_sub_le_iff]
    constructor
    · by_cases hk0 : S.card = 0
      · linarith [cdf_nonneg ν t, show (S.card : ℝ) / N = 0 by simp [hk0]]
      · let i0 : Fin N := ⟨S.card - 1, by omega⟩
        have hi0_le : X i0 ≤ t := by
          by_contra hgt
          have hsub : S ⊆ Finset.Iio i0 := fun j hj ↦ Finset.mem_Iio.mpr <| by
            by_contra hji
            linarith [hX (not_lt.mp hji), (Finset.mem_filter.mp hj).2, lt_of_not_ge hgt]
          have hcard := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio i0)
          simp only [i0] at hcard; omega
        have hb0 : ((i0.val : ℝ) + 1) / N - cdf ν (X i0) ≤ Finset.univ.sup' _ g :=
          (le_max_left _ _).trans (Finset.le_sup' g (Finset.mem_univ i0))
        have hi0_val : (i0.val : ℝ) + 1 = (S.card : ℝ) := by
          exact_mod_cast (by simp [i0]; omega : i0.val + 1 = S.card)
        linarith [hi0_val ▸ hb0, (cdf ν).mono hi0_le]
    · by_cases hkN : S.card = N
      · have h1 : (S.card : ℝ) / N = 1 := by
          rw [hkN, div_self (Nat.cast_ne_zero.mpr hN.ne')]
        linarith [cdf_le_one ν t]
      · let i1 : Fin N := ⟨S.card, lt_of_le_of_ne hk_le hkN⟩
        have hi1_gt : t < X i1 := by
          by_contra hle
          have hsub : Finset.Iic i1 ⊆ S := fun j hj ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, (hX (Finset.mem_Iic.mp hj)).trans (not_lt.mp hle)⟩
          have hcard := (Fin.card_Iic i1).symm.trans_le (Finset.card_le_card hsub)
          simp only [i1] at hcard; omega
        have hb1 : cdf ν (X i1) - (i1.val : ℝ) / N ≤ Finset.univ.sup' _ g :=
          (le_max_right _ _).trans (Finset.le_sup' g (Finset.mem_univ i1))
        linarith [(by simp [i1] : (i1.val : ℝ) = S.card) ▸ hb1, (cdf ν).mono hi1_gt.le]
  · rw [ksStatOrder_of_pos hN]
    refine Finset.sup'_le _ _ fun i _ ↦ max_le ?_ ?_
    · have h1 := succ_div_le_empiricalCdf_self hX i
      have h2 := ProbabilityTheory.abs_cdf_sub_le_kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype X : Measure ℝ) ν (X i)
      change |ProbabilityTheory.empiricalCdfOfFintype X (X i) - cdf ν (X i)| ≤ _ at h2
      linarith [(abs_le.mp h2).2]
    · let seq : ℕ → ℝ := fun n ↦ X i - ((n : ℝ) + 1)⁻¹
      have hseq_tendsto : Tendsto seq atTop (𝓝 (X i)) := by
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [seq] using tendsto_const_nhds.sub hinv
      refine le_of_tendsto ((hcont.continuousAt.tendsto.comp hseq_tendsto).sub_const _)
        (Filter.Eventually.of_forall fun n ↦ ?_)
      dsimp only [Function.comp_def]
      have h1 := empiricalCdf_le_of_lt hX i (show seq n < X i by
        have : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity); linarith)
      have h2 := ProbabilityTheory.abs_cdf_sub_le_kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype X : Measure ℝ) ν (seq n)
      change |ProbabilityTheory.empiricalCdfOfFintype X (seq n) - cdf ν (seq n)| ≤ _ at h2
      linarith [(abs_le.mp h2).1]

/-- **Case 1 sharp repair of Eq. (`eq:KS`)**: for any nonempty monotone sample
$X_0 \le \dots \le X_{N-1}$ and $\alpha, \beta > 0$, $x_L \ge 0$, the exact Kolmogorov–Smirnov
distance `ProbabilityTheory.kolmogorovSmirnovDist` against `leftTruncLogLogisticMeasure α β xL`
equals `ksStatOrder X (leftTruncLogLogisticCDFReal α β xL)`. -/
theorem kolmogorovSmirnovDist_empirical_eq_ksStatOrder {N : ℕ} (hN : 0 < N)
    {X : Fin N → ℝ} (hX : Monotone X) {α β xL : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hxL : 0 ≤ xL) :
    ProbabilityTheory.kolmogorovSmirnovDist
      (@TauCeti.Probability.empiricalMeasureOfFintype ℝ _ (Fin N) _
        (Fin.pos_iff_nonempty.mp hN) X : Measure ℝ)
      (leftTruncLogLogisticMeasure α β xL) =
      ksStatOrder X (leftTruncLogLogisticCDFReal α β xL) := by
  have hcdf_eq : cdf (leftTruncLogLogisticMeasure α β xL) =
      leftTruncLogLogisticCDFReal α β xL :=
    funext (cdf_leftTruncLogLogisticMeasure hα hβ hxL)
  have hcont : Continuous (cdf (leftTruncLogLogisticMeasure α β xL)) :=
    hcdf_eq ▸ continuous_leftTruncLogLogisticCDFReal hα hβ hxL
  rw [kolmogorovSmirnovDist_empirical_eq_ksStatOrder_of_continuous hN hX _ hcont, hcdf_eq]

private lemma cdf_map_mul_of_pos_of_prob {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {k : ℝ} (hk : 0 < k) (t : ℝ) :
    cdf (μ.map (k * ·)) t = cdf μ (t / k) := by
  have hm : Measurable (fun x : ℝ ↦ k * x) := measurable_const.mul measurable_id
  have hprob : IsProbabilityMeasure (μ.map (k * ·)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩
  have hpre : (fun x : ℝ ↦ k * x) ⁻¹' Iic t = Iic (t / k) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, le_div_iff₀ hk, mul_comm]
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply hm measurableSet_Iic, hpre]

private lemma cdf_zero_div {k : ℝ} (hk : 0 < k) (t : ℝ) :
    cdf (0 : Measure ℝ) t = cdf (0 : Measure ℝ) (t / k) := by
  have h : 0 ≤ t ↔ 0 ≤ t / k := ⟨fun ht ↦ div_nonneg ht hk.le, fun ht ↦ by
    simpa [div_mul_cancel₀ t hk.ne'] using mul_nonneg ht hk.le⟩
  simp [ProbabilityTheory.cdf_zero, h]

private lemma kolmogorovSmirnovDist_map_mul {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    {k : ℝ} (hk : 0 < k) (hcdfν : ∀ t : ℝ, cdf (ν.map (k * ·)) t = cdf ν (t / k)) :
    ProbabilityTheory.kolmogorovSmirnovDist (μ.map (k * ·)) (ν.map (k * ·)) =
      ProbabilityTheory.kolmogorovSmirnovDist μ ν := by
  apply le_antisymm <;> rw [ProbabilityTheory.kolmogorovSmirnovDist_le_iff] <;> intro t
  · rw [cdf_map_mul_of_pos_of_prob hk t, hcdfν t]
    exact ProbabilityTheory.abs_cdf_sub_le_kolmogorovSmirnovDist _ _ (t / k)
  · have h := ProbabilityTheory.abs_cdf_sub_le_kolmogorovSmirnovDist
      (μ.map (k * ·)) (ν.map (k * ·)) (k * t)
    rwa [cdf_map_mul_of_pos_of_prob hk (k * t), hcdfν (k * t),
      mul_div_cancel_left₀ t hk.ne'] at h

/-- Scaling invariance of the scaled Kolmogorov–Smirnov statistic $\sqrt{N} D$: rescaling both the
sample $X$ and $(\alpha, x_L)$ by $k > 0$ leaves `ksStatScaled` unchanged. -/
theorem ksStatScaled_scale {N : ℕ} {k : ℝ} (hk : 0 < k)
    (X : Fin N → ℝ) (α β xL : ℝ) :
    ksStatScaled (fun i ↦ k * X i) (k * α) β (k * xL) = ksStatScaled X α β xL := by
  by_cases hN : 0 < N
  · have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    rw [ksStatScaled_eq_of_nonempty, ksStatScaled_eq_of_nonempty]
    congr 1
    have hμ_map : (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ k * X i) : Measure ℝ) =
        (TauCeti.Probability.empiricalMeasureOfFintype X : Measure ℝ).map (k * ·) := by
      have hm : Measurable (fun x : ℝ ↦ k * x) := measurable_const.mul measurable_id
      simpa [Function.comp_def] using (congrArg (fun m : ProbabilityMeasure ℝ ↦ (m : Measure ℝ))
        (TauCeti.Probability.map_empiricalMeasureOfFintype hm X)).symm
    have hν_map : leftTruncLogLogisticMeasure (k * α) β (k * xL) =
        (leftTruncLogLogisticMeasure α β xL).map (k * ·) :=
      (map_mul_leftTruncLogLogisticMeasure hk α β xL).symm
    rw [hμ_map, hν_map]
    by_cases hpos : 0 < α ∧ 0 < β
    · have hprobν : IsProbabilityMeasure (leftTruncLogLogisticMeasure α β xL) := by
        have hprob_ll := TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure hpos.1 hpos.2
        have hne : TauCeti.Probability.logLogisticMeasure α β (Ioi xL) ≠ 0 := by
          by_cases hxL : 0 ≤ xL
          · exact logLogisticMeasure_Ioi_ne_zero hpos.1 hpos.2 hxL
          · have hsub : Ioi (0 : ℝ) ⊆ Ioi xL := Set.Ioi_subset_Ioi (not_le.mp hxL).le
            have h1 : TauCeti.Probability.logLogisticMeasure α β (Ioi 0) = 1 := by
              rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _),
                TauCeti.Probability.logLogisticMeasure_Iic_zero, measure_univ]
              simp
            intro h0
            have h0' : TauCeti.Probability.logLogisticMeasure α β (Ioi 0) = 0 :=
              le_antisymm (h0 ▸ measure_mono hsub) (by simp)
            exact one_ne_zero (h1 ▸ h0')
        rw [leftTruncLogLogisticMeasure_def]
        exact ProbabilityTheory.cond_isProbabilityMeasure hne
      exact kolmogorovSmirnovDist_map_mul hk (cdf_map_mul_of_pos_of_prob hk)
    · have hν0 : leftTruncLogLogisticMeasure α β xL = 0 := by
        simp [leftTruncLogLogisticMeasure_def,
          TauCeti.Probability.logLogisticMeasure_of_not_pos hpos]
      exact kolmogorovSmirnovDist_map_mul hk fun t ↦ by
        rw [hν0, Measure.map_zero]
        exact cdf_zero_div hk t
  · simp only [ksStatScaled_def, dite_eq_right hN]

/-- Concrete witness that ascending order (`Monotone X`) is required in
`kolmogorovSmirnovDist_empirical_eq_ksStatOrder`: for the unsorted sample $X = ![10, 2]$,
`ksStatOrder` differs from `kolmogorovSmirnovDist`. -/
theorem ksStatOrder_unsorted_ne_example :
    ksStatOrder (![10, 2] : Fin 2 → ℝ) (leftTruncLogLogisticCDFReal 1 1 1) ≠
      ProbabilityTheory.kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (![10, 2] : Fin 2 → ℝ) : Measure ℝ)
        (leftTruncLogLogisticMeasure 1 1 1) := by
  have hF10 : leftTruncLogLogisticCDFReal 1 1 1 10 = 9 / 11 := by
    rw [leftTruncLogLogisticCDFReal_of_gt (by norm_num)]; norm_num
  have hF2 : leftTruncLogLogisticCDFReal 1 1 1 2 = 1 / 3 := by
    rw [leftTruncLogLogisticCDFReal_of_gt (by norm_num)]; norm_num
  have hord : 9 / 11 ≤
      ksStatOrder (![10, 2] : Fin 2 → ℝ) (leftTruncLogLogisticCDFReal 1 1 1) := by
    rw [ksStatOrder_of_pos (by decide : 0 < 2)]
    refine le_trans (by simp [hF10]) (Finset.le_sup' (fun i : Fin 2 ↦
      max (((i.val : ℝ) + 1) / 2 - leftTruncLogLogisticCDFReal 1 1 1 (![10, 2] i))
        (leftTruncLogLogisticCDFReal 1 1 1 (![10, 2] i) - (i.val : ℝ) / 2))
      (Finset.mem_univ (0 : Fin 2)))
  have hswap : (TauCeti.Probability.empiricalMeasureOfFintype (![10, 2] : Fin 2 → ℝ) :
        Measure ℝ) =
      (TauCeti.Probability.empiricalMeasureOfFintype (![2, 10] : Fin 2 → ℝ) : Measure ℝ) := by
    have heq : (![10, 2] : Fin 2 → ℝ) ∘ Equiv.swap (0 : Fin 2) 1 = ![2, 10] := by
      ext i; fin_cases i <;> rfl
    rw [← heq, TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv]
  have hmono : Monotone (![2, 10] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
  have hks : ProbabilityTheory.kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (![10, 2] : Fin 2 → ℝ) : Measure ℝ)
      (leftTruncLogLogisticMeasure 1 1 1) ≤ 1 / 3 := by
    rw [hswap, kolmogorovSmirnovDist_empirical_eq_ksStatOrder (by decide : 0 < 2) hmono
      zero_lt_one zero_lt_one zero_le_one, ksStatOrder_of_pos (by decide : 0 < 2)]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i <;> simp [hF10, hF2] <;> norm_num
  intro h
  linarith

/-! ### Anderson–Darling Test Statistic (Eq. `eq:AD`) -/

/-- Anderson–Darling test statistic $A^2$ (Eq. `eq:AD`, line 404), indexed over `i : Fin N` via
$2i + 1$ and reversed index `Fin.rev i` (matching $2j - 1$ and $N - j + 1$ for
$1 \le j \le N$). -/
noncomputable def andersonDarlingStat {N : ℕ} (X : Fin N → ℝ) (F : ℝ → ℝ) : ℝ :=
  -(N : ℝ) - (N : ℝ)⁻¹ * ∑ i : Fin N,
    (2 * (i.val : ℝ) + 1) * (Real.log (F (X i)) + Real.log (1 - F (X (Fin.rev i))))

/-- Definitional equation for `andersonDarlingStat`. -/
theorem andersonDarlingStat_def {N : ℕ} (X : Fin N → ℝ) (F : ℝ → ℝ) :
    andersonDarlingStat X F =
      -(N : ℝ) - (N : ℝ)⁻¹ * ∑ i : Fin N,
        (2 * (i.val : ℝ) + 1) * (Real.log (F (X i)) + Real.log (1 - F (X (Fin.rev i)))) := by
  unfold andersonDarlingStat; rfl

/-- On any sample strictly above the truncation threshold $x_L \ge 0$, every logarithm argument
entering `andersonDarlingStat` lies strictly in $(0, 1)$. -/
theorem andersonDarlingStat_log_arg_pos {N : ℕ} {X : Fin N → ℝ} {α β xL : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hxL : 0 ≤ xL) (hX : ∀ i, xL < X i) (i : Fin N) :
    0 < leftTruncLogLogisticCDFReal α β xL (X i) ∧
      0 < 1 - leftTruncLogLogisticCDFReal α β xL (X (Fin.rev i)) :=
  ⟨leftTruncLogLogisticCDFReal_pos hα hβ hxL (hX i),
    sub_pos.mpr (leftTruncLogLogisticCDFReal_lt_one hα hβ hxL _)⟩

/-- Scaling invariance of the Anderson–Darling statistic `andersonDarlingStat` under rescaling
$(X, \alpha, x_L) \mapsto (kX, k\alpha, kx_L)$ for any $k > 0$. -/
theorem andersonDarlingStat_scale {N : ℕ} {k : ℝ} (hk : 0 < k)
    (X : Fin N → ℝ) (α β xL : ℝ) :
    andersonDarlingStat (fun i ↦ k * X i) (leftTruncLogLogisticCDFReal (k * α) β (k * xL)) =
      andersonDarlingStat X (leftTruncLogLogisticCDFReal α β xL) := by
  simp_rw [andersonDarlingStat_def, leftTruncLogLogisticCDFReal_scale hk,
    mul_div_cancel_left₀ _ hk.ne']

/-! ### Truncation Percentage, Critical-Value Interpolation, and Scale Recovery -/

/-- Truncation percentage $p = 1 - \frac{1}{1 + \lambda^{-1}}$ (Section 3.2, line 436),
measuring the probability mass of the untruncated distribution lost below $x_L$ (normalized to
$x_L = 1$, where $\eta = \lambda^{-1}$). -/
noncomputable def truncationPct (lam : ℝ) : ℝ :=
  1 - (1 + lam⁻¹)⁻¹

/-- Definitional equation for `truncationPct`. -/
theorem truncationPct_def (lam : ℝ) :
    truncationPct lam = 1 - (1 + lam⁻¹)⁻¹ := by
  unfold truncationPct; rfl

/-- Simplified algebraic form $p = (1 + \lambda)^{-1}$ for $\lambda > 0$. -/
theorem truncationPct_eq_inv {lam : ℝ} (hlam : 0 < lam) :
    truncationPct lam = (1 + lam)⁻¹ := by
  rw [truncationPct_def]
  have h1 : 1 + lam ≠ 0 := by linarith
  have h2 : 1 + lam⁻¹ ≠ 0 := by linarith [inv_pos.mpr hlam]
  field_simp [hlam.ne', h1, h2]
  ring

/-- Equality of `truncationPct lam` with the untruncated log-logistic CDF
$F(x_L \mid \alpha, \beta)$ for $\lambda = (\alpha / x_L)^\beta$ and $\alpha, \beta, x_L > 0$. -/
theorem truncationPct_eq_cdf {α β xL lam : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hxL : 0 < xL) (hlam : lam = (α / xL) ^ β) :
    truncationPct lam = cdf (TauCeti.Probability.logLogisticMeasure α β) xL := by
  have hsurv := TauCeti.Probability.one_sub_cdf_logLogisticMeasure hα hβ hxL.le
  have hinv : lam⁻¹ = (xL / α) ^ β := by
    rw [hlam, ← Real.inv_rpow (div_nonneg hα.le hxL.le), inv_div]
  rw [truncationPct_def, hinv]
  linarith

/-- Nine regression parameters $(\theta_1, \dots, \theta_9)$ entering the critical-value
interpolation formula Eq. (`eq:interpol`) (Table `tab:theta`). -/
@[ext]
structure InterpolCoeffs where
  /-- Linear $\eta$ numerator coefficient $\theta_1$. -/
  θ₁ : ℝ
  /-- Square-root $\eta^{1/2}$ numerator coefficient $\theta_2$. -/
  θ₂ : ℝ
  /-- Constant numerator coefficient $\theta_3$. -/
  θ₃ : ℝ
  /-- Square-root $\eta^{1/2}$ denominator coefficient $\theta_4$. -/
  θ₄ : ℝ
  /-- Constant denominator coefficient $\theta_5$. -/
  θ₅ : ℝ
  /-- Cross term $(\eta/N)^{1/2}$ coefficient $\theta_6$. -/
  θ₆ : ℝ
  /-- Higher-order $\eta^{3/2}$ coefficient $\theta_7$. -/
  θ₇ : ℝ
  /-- Inverse-root sample-size $N^{-1/2}$ coefficient $\theta_8$. -/
  θ₈ : ℝ
  /-- Inverse sample-size $N^{-1}$ coefficient $\theta_9$. -/
  θ₉ : ℝ

/-- Critical-value interpolation formula for the goodness-of-fit test statistics KS ($\sqrt{N}D$)
and AD ($A^2$) from Eq. (`eq:interpol`) (line 447):
$\frac{\theta_1 \eta + \theta_2 \eta^{1/2} + \theta_3}{\theta_4 \eta^{1/2} + \theta_5 + \eta} +
\theta_6 (\eta/N)^{1/2} + \theta_7 \eta^{3/2} + \theta_8 / N^{1/2} + \theta_9 / N$. -/
noncomputable def gofCriticalInterpol (c : InterpolCoeffs) (eta : ℝ) (N : ℕ) : ℝ :=
  (c.θ₁ * eta + c.θ₂ * eta ^ (1 / 2 : ℝ) + c.θ₃) /
    (c.θ₄ * eta ^ (1 / 2 : ℝ) + c.θ₅ + eta) +
    c.θ₆ * (eta / N) ^ (1 / 2 : ℝ) + c.θ₇ * eta ^ (3 / 2 : ℝ) +
    c.θ₈ / (N : ℝ) ^ (1 / 2 : ℝ) + c.θ₉ / N

/-- Definitional equation for `gofCriticalInterpol`. -/
theorem gofCriticalInterpol_def (c : InterpolCoeffs) (eta : ℝ) (N : ℕ) :
    gofCriticalInterpol c eta N =
      (c.θ₁ * eta + c.θ₂ * eta ^ (1 / 2 : ℝ) + c.θ₃) /
        (c.θ₄ * eta ^ (1 / 2 : ℝ) + c.θ₅ + eta) +
        c.θ₆ * (eta / N) ^ (1 / 2 : ℝ) + c.θ₇ * eta ^ (3 / 2 : ℝ) +
        c.θ₈ / (N : ℝ) ^ (1 / 2 : ℝ) + c.θ₉ / N := by
  unfold gofCriticalInterpol; rfl

/-- Untruncated limit ($\eta = 0$) of `gofCriticalInterpol`. -/
theorem gofCriticalInterpol_zero (c : InterpolCoeffs) (N : ℕ) :
    gofCriticalInterpol c 0 N =
      c.θ₃ / c.θ₅ + c.θ₈ / Real.sqrt N + c.θ₉ / N := by
  rw [gofCriticalInterpol_def, Real.sqrt_eq_rpow]
  have h32 : (3 / 2 : ℝ) ≠ 0 := by norm_num
  simp [Real.zero_rpow h32, one_div]

/-- Table `tab:theta`, row 1: Anderson–Darling ($A^2$) coefficients at significance level 85%. -/
def adCoeffs85 : InterpolCoeffs :=
  ⟨0.5644, -0.0026, 0.1307, 0.0406, 0.2612, -0.0432, 0.0001, 0.0350, -0.1715⟩

/-- Table `tab:theta`, row 2: Anderson–Darling ($A^2$) coefficients at significance level 90%. -/
def adCoeffs90 : InterpolCoeffs :=
  ⟨0.6390, -0.0005, 0.1540, 0.0361, 0.2750, -0.0497, 0.0000, 0.0398, -0.2066⟩

/-- Table `tab:theta`, row 3: Anderson–Darling ($A^2$) coefficients at significance level 95%. -/
def adCoeffs95 : InterpolCoeffs :=
  ⟨0.7669, -0.0189, 0.1927, 0.0094, 0.2914, -0.0641, 0.0001, 0.0494, -0.2364⟩

/-- Table `tab:theta`, row 4: Anderson–Darling ($A^2$) coefficients at significance level 99%. -/
def adCoeffs99 : InterpolCoeffs :=
  ⟨1.0714, -0.0589, 0.2933, 0.0301, 0.3272, -0.0943, 0.0002, 0.0598, -0.1787⟩

/-- Table `tab:theta`, row 5: Kolmogorov–Smirnov ($\sqrt{n}D$) coefficients at level 85%. -/
def ksCoeffs85 : InterpolCoeffs :=
  ⟨0.7421, -0.0492, 0.1565, -0.0517, 0.2210, -0.0238, 0.0000, 0.1492, -0.2115⟩

/-- Table `tab:theta`, row 6: Kolmogorov–Smirnov ($\sqrt{n}D$) coefficients at level 90%. -/
def ksCoeffs90 : InterpolCoeffs :=
  ⟨0.7821, -0.0818, 0.1742, -0.0917, 0.2336, -0.0298, 0.0001, 0.1500, -0.2723⟩

/-- Table `tab:theta`, row 7: Kolmogorov–Smirnov ($\sqrt{n}D$) coefficients at level 95%. -/
def ksCoeffs95 : InterpolCoeffs :=
  ⟨0.8443, -0.1204, 0.1987, -0.1318, 0.2470, -0.0298, 0.0001, 0.1417, -0.3753⟩

/-- Table `tab:theta`, row 8: Kolmogorov–Smirnov ($\sqrt{n}D$) coefficients at level 99%. -/
def ksCoeffs99 : InterpolCoeffs :=
  ⟨0.9711, -0.1729, 0.2672, -0.1687, 0.2895, -0.0392, 0.0001, 0.1416, -0.5325⟩

/-- Recovery of the original scale parameter $\hat{\alpha} = \hat{\lambda}^{1/\hat{\beta}}$ from
the reparametrized estimate $(\hat{\lambda}, \hat{\beta})$ (Section 4.1, line 488). -/
noncomputable def scaleFromLambda (lam β : ℝ) : ℝ :=
  lam ^ β⁻¹

/-- Definitional equation for `scaleFromLambda`. -/
theorem scaleFromLambda_def (lam β : ℝ) :
    scaleFromLambda lam β = lam ^ β⁻¹ := by
  unfold scaleFromLambda; rfl

/-- Positivity of `scaleFromLambda lam β` when $\lambda > 0$. -/
theorem scaleFromLambda_pos {lam : ℝ} (hlam : 0 < lam) (β : ℝ) :
    0 < scaleFromLambda lam β := by
  rw [scaleFromLambda_def]; exact Real.rpow_pos_of_pos hlam β⁻¹

/-- Exact inversion identity $(\lambda^{1/\beta})^\beta = \lambda$ for $\lambda > 0$ and
$\beta > 0$. -/
theorem scaleFromLambda_rpow {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) :
    (scaleFromLambda lam β) ^ β = lam := by
  rw [scaleFromLambda_def, ← Real.rpow_mul hlam.le, inv_mul_cancel₀ hβ.ne', Real.rpow_one]

/-- Inverse scale recovery $(\alpha^\beta)^{1/\beta} = \alpha$ for $\alpha > 0$ and
$\beta > 0$. -/
theorem scaleFromLambda_rpow_inv {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    scaleFromLambda (α ^ β) β = α := by
  rw [scaleFromLambda_def, ← Real.rpow_mul hα.le, mul_inv_cancel₀ hβ.ne', Real.rpow_one]

/-! ### Genuine-MLE Counterexample for Literal Eq. (`eq:KS`) -/

private lemma ks_counterexample_sample_props :
    let X : Fin 3 → ℝ := ![Real.exp (1 / 40), Real.exp 10, Real.exp (10 + 1 / 40)]
    StrictMono X ∧ Monotone X ∧ (∀ i, 1 < X i) ∧ (∃ i j, X i ≠ X j) ∧
      sampleLogSum X = 401 / 20 ∧ betaZero X = 60 / 401 ∧ betaCrit X < betaZero X := by
  intro X
  have h0 : X 0 = Real.exp (1 / 40) := rfl
  have h1 : X 1 = Real.exp 10 := rfl
  have h2 : X 2 = Real.exp (10 + 1 / 40) := rfl
  have h01 : X 0 < X 1 := h0 ▸ h1 ▸ Real.exp_strictMono (by norm_num)
  have h02 : X 0 < X 2 := h0 ▸ h2 ▸ Real.exp_strictMono (by norm_num)
  have h12 : X 1 < X 2 := h1 ▸ h2 ▸ Real.exp_strictMono (by norm_num)
  have hstrict : StrictMono X := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact h01 | exact h02 | exact h12
  have hmono : Monotone X := hstrict.monotone
  have hX : ∀ i, 1 < X i := fun i ↦ by
    fin_cases i
    · exact Real.one_lt_exp_iff.mpr (by norm_num)
    · exact Real.one_lt_exp_iff.mpr (by norm_num)
    · exact Real.one_lt_exp_iff.mpr (by norm_num)
  have hdiff : ∃ i j, X i ≠ X j := ⟨0, 1, (hstrict (by decide : (0 : Fin 3) < 1)).ne⟩
  have hS : sampleLogSum X = 401 / 20 := by
    rw [sampleLogSum_def, Fin.sum_univ_three, h0, h1, h2]
    simp_rw [Real.log_exp]
    norm_num
  have hβ₀ : betaZero X = 60 / 401 := by
    rw [betaZero_def, hS]
    norm_num
  have hpow0 : X 0 ^ (-betaZero X) = Real.exp (-3 / 802) := by
    rw [h0, hβ₀, ← Real.exp_mul]; congr 1; norm_num
  have hpow1 : X 1 ^ (-betaZero X) = Real.exp (-600 / 401) := by
    rw [h1, hβ₀, ← Real.exp_mul]; congr 1; norm_num
  have hpow2 : X 2 ^ (-betaZero X) = Real.exp (-1203 / 802) := by
    rw [h2, hβ₀, ← Real.exp_mul]; congr 1; norm_num
  have hexp0 : Real.exp (-3 / 802) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hexp_ge : 43 / 10 ≤ Real.exp (600 / 401) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 600 / 401) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have hexp1 : Real.exp (-600 / 401) ≤ 10 / 43 := by
    rw [show (-600 / 401 : ℝ) = -(600 / 401) by ring, Real.exp_neg]
    calc
      (Real.exp (600 / 401))⁻¹ ≤ (43 / 10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp_ge
      _ = 10 / 43 := by norm_num
  have hexp2 : Real.exp (-1203 / 802) ≤ 10 / 43 :=
    (Real.exp_le_exp.mpr (by norm_num)).trans hexp1
  have hq : sampleInvPowerMean X (betaZero X) < 1 / 2 := by
    rw [sampleInvPowerMean_def, Fin.sum_univ_three, hpow0, hpow1, hpow2]
    push_cast
    linarith
  exact ⟨hstrict, hmono, hX, hdiff, hS, hβ₀, (betaCrit_lt_iff (by decide) hX (betaZero X)).mpr hq⟩

private lemma ks_counterexample_of_mle {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (hscoreL : mleScoreLambda (![Real.exp (1 / 40), Real.exp 10, Real.exp (10 + 1 / 40)] :
      Fin 3 → ℝ) 1 lam β = 0)
    (hscoreB : mleScoreBeta (![Real.exp (1 / 40), Real.exp 10, Real.exp (10 + 1 / 40)] :
      Fin 3 → ℝ) 1 lam β = 0) :
    let X : Fin 3 → ℝ := ![Real.exp (1 / 40), Real.exp 10, Real.exp (10 + 1 / 40)]
    let α := scaleFromLambda lam β
    ((0 : ℝ) / 3 - leftTruncLogLogisticCDFReal α β 1 (X 0) < 0) ∧
      ((1 : ℝ) / 3 - leftTruncLogLogisticCDFReal α β 1 (X 1) < 0) ∧
      ksStatLiteral X (leftTruncLogLogisticCDFReal α β 1) <
        ProbabilityTheory.kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype X : Measure ℝ)
          (leftTruncLogLogisticMeasure α β 1) := by
  intro X α
  obtain ⟨hstrict, hmono, hX, _, hS, _, _⟩ := ks_counterexample_sample_props
  have h0 : X 0 = Real.exp (1 / 40) := rfl
  have h1 : X 1 = Real.exp 10 := rfl
  have h2 : X 2 = Real.exp (10 + 1 / 40) := rfl
  have hα : 0 < α := scaleFromLambda_pos hlam β
  have hαβ : α ^ β = lam := scaleFromLambda_rpow hlam hβ
  have hX0 : ∀ i, 0 < X i := fun i ↦ zero_lt_one.trans (hX i)
  let F : Fin 3 → ℝ := fun i ↦ leftTruncLogLogisticCDFReal α β 1 (X i)
  let w : Fin 3 → ℝ := fun i ↦ (X i) ^ β / (lam + (X i) ^ β)
  have hden : ∀ i, 0 < lam + (X i) ^ β := fun i ↦
    add_pos hlam (Real.rpow_pos_of_pos (hX0 i) β)
  have hF_eq : ∀ i, F i = ((X i) ^ β - 1) / (lam + (X i) ^ β) := fun i ↦ by
    dsimp [F]
    rw [leftTruncLogLogisticCDFReal_of_gt (hX i), Real.div_rpow (hX0 i).le hα.le,
      Real.div_rpow zero_le_one hα.le, Real.one_rpow, hαβ]
    field_simp [hlam.ne', (hden i).ne']
  have hF_one_sub : ∀ i, 1 - F i = (lam + 1) / (lam + (X i) ^ β) := fun i ↦ by
    rw [hF_eq i]; field_simp [(hden i).ne']; ring
  have hw_eq : ∀ i, ((X i) ^ β / lam) / (1 + (X i) ^ β / lam) = w i := fun i ↦ by
    dsimp [w]; field_simp [hlam.ne', (hden i).ne']
  have hw_pos : ∀ i, 0 < w i := fun i ↦
    div_pos (Real.rpow_pos_of_pos (hX0 i) β) (hden i)
  have hw_lt_one : ∀ i, w i < 1 := fun i ↦
    (div_lt_one (hden i)).mpr (lt_add_of_pos_left _ hlam)
  have hw_sum : w 0 + w 1 + w 2 = (3 / 2 : ℝ) * (1 + 1 / (lam + 1)) := by
    change mleScoreLambda X 1 lam β = 0 at hscoreL
    rw [mleScoreLambda_def] at hscoreL
    simp_rw [hw_eq] at hscoreL
    rw [Fin.sum_univ_three] at hscoreL
    simp only [Real.one_rpow] at hscoreL
    have hlam1 : 0 < lam + 1 := by linarith
    have h1term : (1 / lam) / (1 + 1 / lam) = 1 / (lam + 1) := by
      field_simp [hlam.ne', hlam1.ne']
    rw [h1term] at hscoreL
    push_cast at hscoreL
    linarith
  have hF_sum : F 0 + F 1 + F 2 = 3 / 2 := by
    have hlam1 : 0 < lam + 1 := by linarith
    have hrel : ∀ i, 1 - F i = ((lam + 1) / lam) * (1 - w i) := fun i ↦ by
      rw [hF_one_sub i]; dsimp [w]; field_simp [hlam.ne', (hden i).ne']; ring
    have hsum1 : (1 - F 0) + (1 - F 1) + (1 - F 2) =
        ((lam + 1) / lam) * ((1 - w 0) + (1 - w 1) + (1 - w 2)) := by
      rw [hrel 0, hrel 1, hrel 2]; ring
    have h1w : (1 - w 0) + (1 - w 1) + (1 - w 2) = (3 / 2 : ℝ) * (lam / (lam + 1)) := by
      rw [show (1 - w 0) + (1 - w 1) + (1 - w 2) = 3 - (w 0 + w 1 + w 2) by ring, hw_sum]
      field_simp [hlam1.ne']; ring
    rw [h1w] at hsum1
    have hcancel : ((lam + 1) / lam) * ((3 / 2 : ℝ) * (lam / (lam + 1))) = 3 / 2 := by
      field_simp [hlam.ne', hlam1.ne']
    linarith
  have hF_pos : ∀ i, 0 < F i := fun i ↦
    leftTruncLogLogisticCDFReal_pos hα hβ zero_le_one (hX i)
  have hF_lt_one : ∀ i, F i < 1 := fun i ↦
    leftTruncLogLogisticCDFReal_lt_one hα hβ zero_le_one (X i)
  have hX_pow_mono : Monotone (fun i ↦ (X i) ^ β) := fun i j hij ↦
    Real.rpow_le_rpow (hX0 i).le (hmono hij) hβ.le
  have hF_mono : Monotone F := fun i j hij ↦
    monotone_leftTruncLogLogisticCDFReal hα hβ zero_le_one (hmono hij)
  have hscoreB' : β⁻¹ + 401 / 60 = (2 / 3 : ℝ) * ∑ i : Fin 3, w i * Real.log (X i) := by
    change mleScoreBeta X 1 lam β = 0 at hscoreB
    rw [mleScoreBeta_def, Real.log_one, mul_zero, zero_div, zero_add] at hscoreB
    simp_rw [hw_eq] at hscoreB
    have hS' : ∑ i : Fin 3, Real.log (X i) = 401 / 20 := by
      rw [← sampleLogSum_def]; exact hS
    push_cast at hscoreB
    rw [hS'] at hscoreB
    linarith
  have hβ_lb : 60 / 401 < β := by
    have hlog_pos : ∀ i, 0 < Real.log (X i) := fun i ↦ Real.log_pos (hX i)
    have hlt_sum : ∑ i : Fin 3, w i * Real.log (X i) < ∑ i : Fin 3, Real.log (X i) :=
      Finset.sum_lt_sum (fun i _ ↦ (mul_le_of_le_one_left (hlog_pos i).le (hw_lt_one i).le))
        ⟨0, Finset.mem_univ 0, mul_lt_of_lt_one_left (hlog_pos 0) (hw_lt_one 0)⟩
    have hS' : ∑ i : Fin 3, Real.log (X i) = 401 / 20 := by
      rw [← sampleLogSum_def]; exact hS
    rw [hS'] at hlt_sum
    have hinv : β⁻¹ < 401 / 60 := by linarith
    rw [← inv_inv β]
    exact (by norm_num : (60 / 401 : ℝ) = (401 / 60)⁻¹).trans_lt
      ((inv_lt_inv₀ (by norm_num) (inv_pos.mpr hβ)).mpr hinv)
  have hlam_lb : X 1 ^ β - 4 < 3 * lam := by
    have hF1_lt : F 1 < 3 / 4 := by
      have h12 : F 1 ≤ F 2 := hF_mono (by decide : (1 : Fin 3) ≤ 2)
      linarith [hF_pos 0]
    have h1F1 : 1 / 4 < (lam + 1) / (lam + X 1 ^ β) := by rw [← hF_one_sub 1]; linarith
    have hmul : 1 / 4 * (lam + X 1 ^ β) < lam + 1 := (lt_div_iff₀ (hden 1)).mp h1F1
    linarith
  have hlam_10 : 1 / 10 < lam := by
    have hexp_ge : 43 / 10 ≤ Real.exp (600 / 401) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 600 / 401) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        at hsum
      norm_num at hsum; linarith
    have hX1_pow : 43 / 10 < X 1 ^ β := by
      rw [h1, ← Real.exp_mul]
      exact hexp_ge.trans_lt (Real.exp_lt_exp.mpr (by linarith))
    linarith
  have hβ_ub : β < 3 / 5 := by
    by_contra hle
    have hβ_ge : 3 / 5 ≤ β := not_lt.mp hle
    have hX1_ge25 : 25 ≤ X 1 ^ β := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        at hsum
      norm_num at hsum
      rw [h1, ← Real.exp_mul]
      exact hsum.trans (Real.exp_le_exp.mpr (by linarith))
    have hlam_big : X 1 ^ β / 6 < lam := by linarith
    have h0_pow : X 0 ^ β = Real.exp (β / 40) := by
      rw [h0, ← Real.exp_mul]; congr 1; ring
    have h1_pow : X 1 ^ β = Real.exp (10 * β) := by
      rw [h1, ← Real.exp_mul]
    have hexp5 : 91 ≤ Real.exp 5 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 6
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        at hsum
      norm_num at hsum; linarith
    have hw0_lt : w 0 < 1 / 10 := by
      have h1_lt : w 0 < X 0 ^ β / lam := by
        dsimp [w]
        exact div_lt_div_of_pos_left (Real.rpow_pos_of_pos (hX0 0) β) hlam
          (by linarith [Real.rpow_pos_of_pos (hX0 0) β])
      have h2_lt : X 0 ^ β / lam < 6 * Real.exp (-(399 / 40 * β)) := by
        rw [div_lt_iff₀ hlam, h0_pow]
        have hmul : 6 * Real.exp (-(399 / 40 * β)) * lam >
            6 * Real.exp (-(399 / 40 * β)) * (X 1 ^ β / 6) :=
          mul_lt_mul_of_pos_left hlam_big (mul_pos (by norm_num) (Real.exp_pos _))
        have hid : 6 * Real.exp (-(399 / 40 * β)) * (X 1 ^ β / 6) = Real.exp (β / 40) := by
          rw [h1_pow]
          calc
            6 * Real.exp (-(399 / 40 * β)) * (Real.exp (10 * β) / 6)
                = Real.exp (-(399 / 40 * β)) * Real.exp (10 * β) := by ring
            _ = Real.exp (-(399 / 40 * β) + 10 * β) := (Real.exp_add _ _).symm
            _ = Real.exp (β / 40) := by congr 1; ring
        linarith
      have hexp_le : Real.exp (-(399 / 40 * β)) ≤ (91 : ℝ)⁻¹ := by
        have hle5 : -(399 / 40 * β) ≤ -5 := by linarith
        calc
          Real.exp (-(399 / 40 * β)) ≤ Real.exp (-5) := Real.exp_le_exp.mpr hle5
          _ = (Real.exp 5)⁻¹ := Real.exp_neg 5
          _ ≤ (91 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp5
      linarith
    have hw12 : 7 / 5 < w 1 + w 2 := by
      have hlam1 : 0 < lam + 1 := by linarith
      have h32 : 3 / 2 < w 0 + w 1 + w 2 := by
        rw [hw_sum]; linarith [inv_pos.mpr hlam1, one_div_pos.mpr hlam1]
      linarith
    have hlog0 : Real.log (X 0) = 1 / 40 := by rw [h0, Real.log_exp]
    have hlog1 : Real.log (X 1) = 10 := by rw [h1, Real.log_exp]
    have hlog2 : Real.log (X 2) = 10 + 1 / 40 := by rw [h2, Real.log_exp]
    rw [Fin.sum_univ_three, hlog0, hlog1, hlog2] at hscoreB'
    have h0nn : 0 ≤ w 0 * (1 / 40) := mul_nonneg (hw_pos 0).le (by norm_num)
    have h2nn : 0 ≤ w 2 * (1 / 40) := mul_nonneg (hw_pos 2).le (by norm_num)
    have hinv_gt : 5 / 3 < β⁻¹ := by linarith
    have hlt35 : β < 3 / 5 := by
      rw [← inv_inv β]
      exact ((inv_lt_inv₀ (inv_pos.mpr hβ) (by norm_num)).mpr hinv_gt).trans_eq (by norm_num)
    linarith
  have hexp_3_200 : Real.exp (3 / 200) ≤ 200 / 197 := by
    have hle := Real.add_one_le_exp (-3 / 200 : ℝ)
    rw [show (-3 / 200 : ℝ) = -(3 / 200) by ring, Real.exp_neg] at hle
    calc
      Real.exp (3 / 200) = ((Real.exp (3 / 200))⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ (197 / 200 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 200 / 197 := by norm_num
  have hF0_ub : F 0 ≤ 30 / 197 := by
    have hX0_ub : X 0 ^ β ≤ 200 / 197 := by
      rw [h0, ← Real.exp_mul]
      exact (Real.exp_le_exp.mpr (by linarith)).trans hexp_3_200
    have hF0_le : F 0 ≤ (X 0 ^ β - 1) / lam := by
      rw [hF_eq 0]
      have hsub_nn : 0 ≤ X 0 ^ β - 1 := sub_nonneg.mpr (Real.one_le_rpow (hX 0).le hβ.le)
      exact div_le_div_of_nonneg_left hsub_nn hlam
        (by linarith [Real.rpow_pos_of_pos (hX0 0) β])
    have hnum_le : (X 0 ^ β - 1) / lam ≤ (200 / 197 - 1) / (1 / 10) := by
      calc
        (X 0 ^ β - 1) / lam ≤ (200 / 197 - 1) / lam :=
          div_le_div_of_nonneg_right (by linarith) hlam.le
        _ ≤ (200 / 197 - 1) / (1 / 10) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlam_10.le
    linarith
  have hF1_lb : 2 / 3 < F 1 := by
    have hratio1 : (1 - F 1) / (1 - F 2) = (lam + X 2 ^ β) / (lam + X 1 ^ β) := by
      rw [hF_one_sub 1, hF_one_sub 2]
      have hlam1 : 0 < lam + 1 := by linarith
      field_simp [hlam1.ne', (hden 1).ne', (hden 2).ne']
    have hratio2 : (lam + X 2 ^ β) / (lam + X 1 ^ β) ≤ X 2 ^ β / X 1 ^ β := by
      rw [div_le_div_iff₀ (hden 1) (Real.rpow_pos_of_pos (hX0 1) β)]
      have h12 : X 1 ^ β ≤ X 2 ^ β := hX_pow_mono (by decide : (1 : Fin 3) ≤ 2)
      nlinarith
    have hratio3 : X 2 ^ β / X 1 ^ β ≤ 200 / 197 := by
      rw [h2, h1, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_sub]
      refine (Real.exp_le_exp.mpr ?_).trans hexp_3_200
      linarith
    have h1F2_pos : 0 < 1 - F 2 := sub_pos.mpr (hF_lt_one 2)
    have hcomp : 1 - F 1 ≤ (200 / 197) * (1 - F 2) := by
      have h := hratio1 ▸ hratio2.trans hratio3
      exact (div_le_iff₀ h1F2_pos).mp h
    have hsum12 : (1 - F 1) + (1 - F 2) = 1 / 2 + F 0 := by linarith
    have hF1_upper : (397 / 200 : ℝ) * (1 - F 1) ≤ 1 / 2 + 30 / 197 := by linarith
    linarith
  have hneg0 : (0 : ℝ) / 3 - F 0 < 0 := by linarith [hF_pos 0]
  have hneg1 : (1 : ℝ) / 3 - F 1 < 0 := by linarith
  have hlit_lt : ksStatLiteral X (leftTruncLogLogisticCDFReal α β 1) < F 1 - 1 / 3 := by
    rw [ksStatLiteral_eq_sup_succ_sub (by decide : 0 < 3)]
    have hle_max : Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ (fun i : Fin 3 ↦
        ((i.val : ℝ) + 1) / (3 : ℕ) - leftTruncLogLogisticCDFReal α β 1 (X i)) ≤
        max (1 / 3 - F 0) (max (2 / 3 - F 1) (1 - F 2)) := by
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i
      · exact le_trans (le_of_eq (by dsimp [F]; norm_num)) (le_max_left _ _)
      · exact le_trans (le_of_eq (by dsimp [F]; norm_num))
          (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (le_of_eq (by dsimp [F]; norm_num))
          (le_trans (le_max_right _ _) (le_max_right _ _))
    have hmax_lt : max (1 / 3 - F 0) (max (2 / 3 - F 1) (1 - F 2)) < F 1 - 1 / 3 :=
      max_lt (by linarith [hF_pos 0]) (max_lt (by linarith) (by linarith))
    exact hle_max.trans_lt hmax_lt
  have hks_ge : F 1 - 1 / 3 ≤
      ProbabilityTheory.kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype X : Measure ℝ)
        (leftTruncLogLogisticMeasure α β 1) := by
    rw [kolmogorovSmirnovDist_empirical_eq_ksStatOrder (by decide : 0 < 3) hmono
      hα hβ zero_le_one, ksStatOrder_of_pos (by decide : 0 < 3)]
    have h13 : ((1 : Fin 3).val : ℝ) / (3 : ℕ) = 1 / 3 := by norm_num
    refine le_trans ?_ (Finset.le_sup' (fun i : Fin 3 ↦
      max (((i.val : ℝ) + 1) / (3 : ℕ) - leftTruncLogLogisticCDFReal α β 1 (X i))
        (leftTruncLogLogisticCDFReal α β 1 (X i) - (i.val : ℝ) / (3 : ℕ)))
      (Finset.mem_univ (1 : Fin 3)))
    dsimp [F]
    rw [← h13]
    exact le_max_right _ _
  exact ⟨hneg0, hneg1, hlit_lt.trans_le hks_ge⟩

/-- Concrete witness for the literal Eq. (`eq:KS`) discrepancy under all standing and local MLE
hypotheses: for the sorted distinct sample $X = (e^{1/40}, e^{10}, e^{10 + 1/40})$ and any
interior MLE $(\hat{\lambda}, \hat{\beta}) \in (0, \infty)^2$ solving the first-order MLE
equations, the second branch $\frac{i-1}{N} - F(X_i)$ (for `0`-indexed `i = 0, 1`) is strictly
negative and `ksStatLiteral` strictly underestimates `kolmogorovSmirnovDist`. -/
theorem ksStatLiteral_second_branch_neg_example :
    let X : Fin 3 → ℝ := ![Real.exp (1 / 40), Real.exp 10, Real.exp (10 + 1 / 40)]
    Monotone X ∧ (∀ i, 1 < X i) ∧ (∃ i j, X i ≠ X j) ∧ betaCrit X < betaZero X ∧
      ∀ lam_hat β_hat : ℝ, 0 < lam_hat → 0 < β_hat →
        mleScoreLambda X 1 lam_hat β_hat = 0 → mleScoreBeta X 1 lam_hat β_hat = 0 →
        let α_hat := scaleFromLambda lam_hat β_hat
        ((0 : ℝ) / 3 - leftTruncLogLogisticCDFReal α_hat β_hat 1 (X 0) < 0) ∧
          ((1 : ℝ) / 3 - leftTruncLogLogisticCDFReal α_hat β_hat 1 (X 1) < 0) ∧
          ksStatLiteral X (leftTruncLogLogisticCDFReal α_hat β_hat 1) <
            ProbabilityTheory.kolmogorovSmirnovDist
              (TauCeti.Probability.empiricalMeasureOfFintype X : Measure ℝ)
              (leftTruncLogLogisticMeasure α_hat β_hat 1) := by
  intro X
  obtain ⟨_, hmono, hX, hdiff, _, _, hcrit⟩ := ks_counterexample_sample_props
  exact ⟨hmono, hX, hdiff, hcrit, fun _ _ hlam hβ hsL hsB ↦
    ks_counterexample_of_mle hlam hβ hsL hsB⟩

/-- Concrete genuine-MLE counterexample showing that the literal Eq. (`eq:KS`) formula strictly
underestimates the true Kolmogorov–Smirnov distance `ProbabilityTheory.kolmogorovSmirnovDist`:
for the sorted distinct sample $X = (e^{1/40}, e^{10}, e^{10 + 1/40})$, a global interior MLE
$(\hat{\lambda}, \hat{\beta}) \in (0, \infty)^2$ exists satisfying all standing and local MLE
equations, yet the second branch is strictly negative and
`ksStatLiteral < kolmogorovSmirnovDist`. -/
theorem ksStatLiteral_lt_kolmogorovSmirnovDist_example :
    let X : Fin 3 → ℝ := ![Real.exp (1 / 40), Real.exp 10, Real.exp (10 + 1 / 40)]
    Monotone X ∧ (∀ i, 1 < X i) ∧ (∃ i j, X i ≠ X j) ∧ betaCrit X < betaZero X ∧
      ∃ lam_hat β_hat : ℝ, 0 < lam_hat ∧ 0 < β_hat ∧
        mleScoreLambda X 1 lam_hat β_hat = 0 ∧ mleScoreBeta X 1 lam_hat β_hat = 0 ∧
        IsMaxOn (fun p : ℝ × ℝ ↦ objectivePhi X p.1 p.2) (Ici 0 ×ˢ Ioi 0) (lam_hat, β_hat) ∧
        IsMaxOn (fun p : ℝ × ℝ ↦ logLikLT X 1 p.1 p.2) (Ioi 0 ×ˢ Ioi 0) (lam_hat, β_hat) ∧
        let α_hat := scaleFromLambda lam_hat β_hat
        ((0 : ℝ) / 3 - leftTruncLogLogisticCDFReal α_hat β_hat 1 (X 0) < 0) ∧
          ((1 : ℝ) / 3 - leftTruncLogLogisticCDFReal α_hat β_hat 1 (X 1) < 0) ∧
          ksStatLiteral X (leftTruncLogLogisticCDFReal α_hat β_hat 1) <
            ProbabilityTheory.kolmogorovSmirnovDist
              (TauCeti.Probability.empiricalMeasureOfFintype X : Measure ℝ)
              (leftTruncLogLogisticMeasure α_hat β_hat 1) := by
  intro X
  obtain ⟨_, hmono, hX, hdiff, _, _, hcrit⟩ := ks_counterexample_sample_props
  obtain ⟨lam_hat, β_hat, hlam, hβ, _, _, hsL, hsB, _, hmax_phi, hmax_ll⟩ :=
    exists_global_max_objectivePhi_of_betaCrit_lt_betaZero hX hdiff hcrit
  obtain ⟨hneg0, hneg1, hlt⟩ := ks_counterexample_of_mle hlam hβ hsL hsB
  exact ⟨hmono, hX, hdiff, hcrit, lam_hat, β_hat, hlam, hβ, hsL, hsB, hmax_phi, hmax_ll,
    hneg0, hneg1, hlt⟩

end

end Papers.arxiv_2210_15155
