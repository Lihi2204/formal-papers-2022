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

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2210_15155.Distribution

/-!
# Log-Likelihood Function, First-Order MLE Equations, and Threshold Quantities

Formalizes Sections 2.2–2.3 and the threshold definitions of Section 5.1 of Kreer, Kizilersu,
Guscott, Schmitz, and Thomas (`arXiv:2210.15155v1`), including the reparametrization
$\lambda = \alpha^\beta$, the log-likelihood $\ln L_{LT}$, its partial derivatives yielding the
first-order MLE equations, the normalized objective function $\varphi(\lambda, \beta)$ at $x_L = 1$,
and the threshold shape parameters $\beta_0$ and $\beta_C$.

## Main declarations

- `leftTruncLogLogisticLambdaPDFReal`: reparametrized density $f_{LT}(x \mid \lambda, \beta; x_L)$
- `logLikLT`: left-truncated log-logistic log-likelihood $\ln L_{LT}(X \mid \lambda, \beta; x_L)$
- `mleScoreLambda`, `mleScoreBeta`: first-order MLE score expressions
- `hasDerivAt_logLikLT_lambda`, `hasDerivAt_logLikLT_beta`: exact partial derivatives of
  $\ln L_{LT}$
- `sampleLogSum`, `betaZero`, `sampleInvPowerMean`, `betaCrit`: sample statistics $S$, $\beta_0$,
  $q(\beta)$, and the unique critical threshold $\beta_C$
- `objectivePhi`: normalized objective function $\varphi(\lambda, \beta)$ on
  $[0, \infty) \times (0, \infty)$

## Source correspondence

- `loglogistic_paper_final.tex`, Section 2.2, Eqs. (4)–(7)
  (`eq:pdf_trunc_lambda`, `eq:ML2`, `eq:lambda`, `eq:beta_new`), lines 151–201.
- `loglogistic_paper_final.tex`, Section 2.3, Eqs. (8)–(10)
  (`eq:objective`, `eq:betastar`, `eq:beta0`), lines 207–232.
- `loglogistic_paper_final.tex`, Lemma `thm:Lambda` (1)–(2) and
  Eq. (`eq:varphi_lambda_is_0`), lines 580, 704–746.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_15155

open Filter Topology

public section

/-- Reparametrized left-truncated log-logistic probability density function
$f_{LT}(x \mid \lambda, \beta; x_L)$ with $\lambda = \alpha^\beta > 0$
(Eq. `eq:pdf_trunc_lambda`). -/
noncomputable def leftTruncLogLogisticLambdaPDFReal (lam β xL x : ℝ) : ℝ :=
  if xL < x then (1 + xL ^ β / lam) * (β / lam) * x ^ (β - 1) / (1 + x ^ β / lam) ^ 2 else 0

/-- Definitional equation for `leftTruncLogLogisticLambdaPDFReal`. -/
theorem leftTruncLogLogisticLambdaPDFReal_def (lam β xL x : ℝ) :
    leftTruncLogLogisticLambdaPDFReal lam β xL x =
      if xL < x then (1 + xL ^ β / lam) * (β / lam) * x ^ (β - 1) / (1 + x ^ β / lam) ^ 2
      else 0 := by
  unfold leftTruncLogLogisticLambdaPDFReal
  rfl

/-- Evaluation of `leftTruncLogLogisticLambdaPDFReal` for $x > x_L$. -/
theorem leftTruncLogLogisticLambdaPDFReal_of_gt {lam β xL x : ℝ} (hx : xL < x) :
    leftTruncLogLogisticLambdaPDFReal lam β xL x =
      (1 + xL ^ β / lam) * (β / lam) * x ^ (β - 1) / (1 + x ^ β / lam) ^ 2 := by
  rw [leftTruncLogLogisticLambdaPDFReal_def]
  exact ite_eq_left hx

/-- Agreement of `leftTruncLogLogisticLambdaPDFReal lam β xL x` with
`leftTruncLogLogisticPDFReal (lam ^ β⁻¹) β xL x` for $\lambda, \beta > 0$ and $x_L \ge 0$. -/
theorem leftTruncLogLogisticLambdaPDFReal_rpow_eq {lam β xL : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) (hxL : 0 ≤ xL) (x : ℝ) :
    leftTruncLogLogisticLambdaPDFReal lam β xL x =
      leftTruncLogLogisticPDFReal (lam ^ β⁻¹) β xL x := by
  by_cases hx : xL < x
  · have hx0 : 0 < x := lt_of_le_of_lt hxL hx
    have hα : 0 < lam ^ β⁻¹ := Real.rpow_pos_of_pos hlam β⁻¹
    have hαβ : (lam ^ β⁻¹) ^ β = lam := by
      rw [← Real.rpow_mul hlam.le, inv_mul_cancel₀ hβ.ne', Real.rpow_one]
    have hαβ1 : (lam ^ (1 / β)) ^ β = lam := by
      simpa [one_div] using hαβ
    rw [leftTruncLogLogisticLambdaPDFReal_of_gt hx,
      leftTruncLogLogisticPDFReal_eq_formula hα hβ hxL hx,
      Real.div_rpow hxL hα.le, Real.div_rpow hx0.le hα.le, hαβ,
      Real.div_rpow hx0.le hα.le, ← Real.rpow_mul hlam.le]
    have hexp : β⁻¹ * (β - 1) = 1 - β⁻¹ := by field_simp [hβ.ne']
    rw [hexp, Real.rpow_sub hlam, Real.rpow_one]
    field_simp [hlam.ne', hα.ne']
    rw [hαβ1]
    ring
  · have hle : x ≤ xL := not_lt.mp hx
    rw [leftTruncLogLogisticLambdaPDFReal_def,
      ite_eq_right (fun h ↦ absurd h hx), leftTruncLogLogisticPDFReal_of_le hle]

/-- Left-truncated log-logistic log-likelihood function $\ln L_{LT}(X \mid \lambda, \beta; x_L)$
for a sample $X : \mathrm{Fin}\, N \to \mathbb{R}$ (Eq. `eq:ML2`). -/
noncomputable def logLikLT {N : ℕ} (X : Fin N → ℝ) (xL lam β : ℝ) : ℝ :=
  (N : ℝ) * Real.log (1 + xL ^ β / lam) + (N : ℝ) * Real.log β - (N : ℝ) * Real.log lam +
    (β - 1) * ∑ i : Fin N, Real.log (X i) -
    2 * ∑ i : Fin N, Real.log (1 + (X i) ^ β / lam)

/-- Definitional equation for `logLikLT`. -/
theorem logLikLT_def {N : ℕ} (X : Fin N → ℝ) (xL lam β : ℝ) :
    logLikLT X xL lam β =
      (N : ℝ) * Real.log (1 + xL ^ β / lam) + (N : ℝ) * Real.log β - (N : ℝ) * Real.log lam +
        (β - 1) * ∑ i : Fin N, Real.log (X i) -
        2 * ∑ i : Fin N, Real.log (1 + (X i) ^ β / lam) := by
  unfold logLikLT
  rfl

/-- `logLikLT` equals $\sum_{i=1}^N \ln f_{LT}(X_i \mid \lambda, \beta; x_L)$
when $x_L > 0$, $X_i > x_L$, and $\lambda, \beta > 0$. -/
theorem logLikLT_eq_sum_log_pdf {N : ℕ} {X : Fin N → ℝ} {xL lam β : ℝ}
    (hxL : 0 < xL) (hX : ∀ i, xL < X i) (hlam : 0 < lam) (hβ : 0 < β) :
    logLikLT X xL lam β =
      ∑ i : Fin N, Real.log (leftTruncLogLogisticLambdaPDFReal lam β xL (X i)) := by
  have h1 : 0 < 1 + xL ^ β / lam := by
    have : 0 < xL ^ β / lam := div_pos (Real.rpow_pos_of_pos hxL β) hlam
    linarith
  have hterm : ∀ i : Fin N,
      Real.log (leftTruncLogLogisticLambdaPDFReal lam β xL (X i)) =
        Real.log (1 + xL ^ β / lam) + Real.log β - Real.log lam +
          (β - 1) * Real.log (X i) - 2 * Real.log (1 + (X i) ^ β / lam) := by
    intro i
    have hXi : 0 < X i := lt_trans hxL (hX i)
    have h2 : 0 < 1 + (X i) ^ β / lam := by
      have : 0 < (X i) ^ β / lam := div_pos (Real.rpow_pos_of_pos hXi β) hlam
      linarith
    rw [leftTruncLogLogisticLambdaPDFReal_of_gt (hX i),
      Real.log_div (mul_ne_zero (mul_ne_zero h1.ne' (div_ne_zero hβ.ne' hlam.ne'))
        (Real.rpow_pos_of_pos hXi (β - 1)).ne') (pow_ne_zero 2 h2.ne'),
      Real.log_mul (mul_ne_zero h1.ne' (div_ne_zero hβ.ne' hlam.ne'))
        (Real.rpow_pos_of_pos hXi (β - 1)).ne',
      Real.log_mul h1.ne' (div_ne_zero hβ.ne' hlam.ne'),
      Real.log_div hβ.ne' hlam.ne', Real.log_rpow hXi, Real.log_pow]
    push_cast
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [logLikLT_def]
  ring

/-- Normalized $\lambda$-score expression appearing on the right-hand side of the first MLE
equation (Eq. `eq:lambda`). -/
noncomputable def mleScoreLambda {N : ℕ} (X : Fin N → ℝ) (xL lam β : ℝ) : ℝ :=
  (2 / (N : ℝ)) * ∑ i : Fin N, ((X i) ^ β / lam) / (1 + (X i) ^ β / lam) - 1 -
    (xL ^ β / lam) / (1 + xL ^ β / lam)

/-- Definitional equation for `mleScoreLambda`. -/
theorem mleScoreLambda_def {N : ℕ} (X : Fin N → ℝ) (xL lam β : ℝ) :
    mleScoreLambda X xL lam β =
      (2 / (N : ℝ)) * ∑ i : Fin N, ((X i) ^ β / lam) / (1 + (X i) ^ β / lam) - 1 -
        (xL ^ β / lam) / (1 + xL ^ β / lam) := by
  unfold mleScoreLambda
  rfl

/-- Normalized $\beta$-score expression appearing on the right-hand side of the second MLE
equation (Eq. `eq:beta_new`). -/
noncomputable def mleScoreBeta {N : ℕ} (X : Fin N → ℝ) (xL lam β : ℝ) : ℝ :=
  ((xL ^ β / lam) * Real.log xL) / (1 + xL ^ β / lam) + β⁻¹ +
    (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (X i) -
    (2 / (N : ℝ)) * ∑ i : Fin N, (((X i) ^ β / lam) / (1 + (X i) ^ β / lam)) * Real.log (X i)

/-- Definitional equation for `mleScoreBeta`. -/
theorem mleScoreBeta_def {N : ℕ} (X : Fin N → ℝ) (xL lam β : ℝ) :
    mleScoreBeta X xL lam β =
      ((xL ^ β / lam) * Real.log xL) / (1 + xL ^ β / lam) + β⁻¹ +
        (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (X i) -
        (2 / (N : ℝ)) * ∑ i : Fin N,
          (((X i) ^ β / lam) / (1 + (X i) ^ β / lam)) * Real.log (X i) := by
  unfold mleScoreBeta
  rfl

private lemma hasDerivAt_log_one_add_div {c l : ℝ} (hc : 0 ≤ c) (hl : 0 < l) :
    HasDerivAt (fun t ↦ Real.log (1 + c / t)) (-(c / l) / (l * (1 + c / l))) l := by
  have h1 : HasDerivAt (fun t ↦ 1 + c / t) (-c / l ^ 2) l := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hl.ne').const_mul c |>.const_add 1
  have hpos : 0 < 1 + c / l := by linarith [div_nonneg hc hl.le]
  convert h1.log hpos.ne' using 1
  field_simp [hl.ne', hpos.ne']

/-- Partial derivative of $\ln L_{LT}$ with respect to $\lambda > 0$ (deriving Eq. `eq:lambda`). -/
theorem hasDerivAt_logLikLT_lambda {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} {xL lam β : ℝ}
    (hxL : 0 < xL) (hX : ∀ i, 0 < X i) (hlam : 0 < lam) :
    HasDerivAt (fun l ↦ logLikLT X xL l β) ((N : ℝ) / lam * mleScoreLambda X xL lam β) lam := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hxL_nonneg : 0 ≤ xL ^ β := (Real.rpow_pos_of_pos hxL β).le
  have hd1 := (hasDerivAt_log_one_add_div hxL_nonneg hlam).const_mul (N : ℝ)
  have hd2 : HasDerivAt (fun _ : ℝ ↦ (N : ℝ) * Real.log β) 0 lam := hasDerivAt_const lam _
  have hd3 := (Real.hasDerivAt_log hlam.ne').const_mul (N : ℝ)
  have hd4 : HasDerivAt (fun _ : ℝ ↦ (β - 1) * ∑ i : Fin N, Real.log (X i)) 0 lam :=
    hasDerivAt_const lam _
  have hd5 : HasDerivAt (fun l ↦ 2 * ∑ i : Fin N, Real.log (1 + (X i) ^ β / l))
      (2 * ∑ i : Fin N, -((X i) ^ β / lam) / (lam * (1 + (X i) ^ β / lam))) lam := by
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ?_).const_mul 2
    exact hasDerivAt_log_one_add_div (Real.rpow_pos_of_pos (hX i) β).le hlam
  have hcomb := (((hd1.fun_add hd2).fun_sub hd3).fun_add hd4).fun_sub hd5
  have hfun : (fun l ↦ (N : ℝ) * Real.log (1 + xL ^ β / l) + (N : ℝ) * Real.log β -
      (N : ℝ) * Real.log l + (β - 1) * ∑ i : Fin N, Real.log (X i) -
      2 * ∑ i : Fin N, Real.log (1 + (X i) ^ β / l)) = (fun l ↦ logLikLT X xL l β) := by
    ext l
    rw [logLikLT_def]
  rw [hfun] at hcomb
  convert hcomb using 1
  rw [mleScoreLambda_def]
  simp only [mul_sub, Finset.mul_sum]
  have h1 : 1 + xL ^ β / lam ≠ 0 := by linarith [div_pos (Real.rpow_pos_of_pos hxL β) hlam]
  have hsum : ∑ i : Fin N, (N : ℝ) / lam * ((2 / (N : ℝ)) *
      (((X i) ^ β / lam) / (1 + (X i) ^ β / lam))) =
      -(∑ i : Fin N, 2 * (-((X i) ^ β / lam) / (lam * (1 + (X i) ^ β / lam)))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpos : 1 + (X i) ^ β / lam ≠ 0 := by
      linarith [div_pos (Real.rpow_pos_of_pos (hX i) β) hlam]
    field_simp [hN0, hlam.ne', hpos]
  rw [hsum]
  have h0 : (N : ℝ) / lam * 1 + (N : ℝ) / lam * ((xL ^ β / lam) / (1 + xL ^ β / lam)) =
      -((N : ℝ) * (-(xL ^ β / lam) / (lam * (1 + xL ^ β / lam))) + 0 - (N : ℝ) * lam⁻¹ + 0) := by
    field_simp [hlam.ne', h1]
    ring
  linarith

private lemma hasDerivAt_log_one_add_rpow_div {x lam b : ℝ} (hx : 0 < x) (hlam : 0 < lam) :
    HasDerivAt (fun t ↦ Real.log (1 + x ^ t / lam))
      (((x ^ b / lam) * Real.log x) / (1 + x ^ b / lam)) b := by
  have h1 : HasDerivAt (fun t ↦ 1 + x ^ t / lam) ((x ^ b * Real.log x) / lam) b := by
    convert ((hasDerivAt_id' b).const_rpow hx).div_const lam |>.const_add 1 using 1
    simp [div_eq_mul_inv, mul_comm]
  have hpos : 0 < 1 + x ^ b / lam := by
    linarith [div_pos (Real.rpow_pos_of_pos hx b) hlam]
  convert h1.log hpos.ne' using 1
  field_simp [hlam.ne', hpos.ne']

/-- Partial derivative of $\ln L_{LT}$ with respect to $\beta > 0$ (deriving Eq. `eq:beta_new`). -/
theorem hasDerivAt_logLikLT_beta {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} {xL lam β : ℝ}
    (hxL : 0 < xL) (hX : ∀ i, 0 < X i) (hlam : 0 < lam) (hβ : 0 < β) :
    HasDerivAt (fun b ↦ logLikLT X xL lam b) ((N : ℝ) * mleScoreBeta X xL lam β) β := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hd1 := (hasDerivAt_log_one_add_rpow_div hxL hlam (b := β)).const_mul (N : ℝ)
  have hd2 := (Real.hasDerivAt_log hβ.ne').const_mul (N : ℝ)
  have hd3 : HasDerivAt (fun _ : ℝ ↦ (N : ℝ) * Real.log lam) 0 β := hasDerivAt_const β _
  have hd4 : HasDerivAt (fun b ↦ (b - 1) * ∑ i : Fin N, Real.log (X i))
      (∑ i : Fin N, Real.log (X i)) β := by
    simpa using ((hasDerivAt_id β).sub_const 1).mul_const (∑ i : Fin N, Real.log (X i))
  have hd5 : HasDerivAt (fun b ↦ 2 * ∑ i : Fin N, Real.log (1 + (X i) ^ b / lam))
      (2 * ∑ i : Fin N, (((X i) ^ β / lam) * Real.log (X i)) / (1 + (X i) ^ β / lam)) β := by
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ?_).const_mul 2
    exact hasDerivAt_log_one_add_rpow_div (hX i) hlam (b := β)
  have hcomb := (((hd1.fun_add hd2).fun_sub hd3).fun_add hd4).fun_sub hd5
  have hfun : (fun b ↦ (N : ℝ) * Real.log (1 + xL ^ b / lam) + (N : ℝ) * Real.log b -
      (N : ℝ) * Real.log lam + (b - 1) * ∑ i : Fin N, Real.log (X i) -
      2 * ∑ i : Fin N, Real.log (1 + (X i) ^ b / lam)) = (fun b ↦ logLikLT X xL lam b) := by
    ext b
    rw [logLikLT_def]
  rw [hfun] at hcomb
  convert hcomb using 1
  rw [mleScoreBeta_def]
  field_simp [hN0]
  ring

/-- Sample log-sum $S = \sum_{i=1}^N \ln X_i$ (Section 2.2, line 193). -/
noncomputable def sampleLogSum {N : ℕ} (X : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, Real.log (X i)

/-- Definitional equation for `sampleLogSum`. -/
theorem sampleLogSum_def {N : ℕ} (X : Fin N → ℝ) :
    sampleLogSum X = ∑ i : Fin N, Real.log (X i) := by
  unfold sampleLogSum
  rfl

/-- Positivity of `sampleLogSum X` when $N \ge 1$ and $X_i > 1$ for all $i$. -/
theorem sampleLogSum_pos {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) :
    0 < sampleLogSum X := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [sampleLogSum_def]
  exact Finset.sum_pos (fun i _ ↦ Real.log_pos (hX i)) Finset.univ_nonempty

/-- Boundary shape parameter $\beta_0 = N / S = \left(\frac{1}{N}\sum_{i=1}^N \ln X_i\right)^{-1}$
(Eq. `eq:beta0`). -/
noncomputable def betaZero {N : ℕ} (X : Fin N → ℝ) : ℝ :=
  (N : ℝ) / sampleLogSum X

/-- Definitional equation for `betaZero`. -/
theorem betaZero_def {N : ℕ} (X : Fin N → ℝ) :
    betaZero X = (N : ℝ) / sampleLogSum X := by
  unfold betaZero
  rfl

/-- Positivity of $\beta_0$ when $N \ge 1$ and $X_i > 1$ for all $i$. -/
theorem betaZero_pos {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) :
    0 < betaZero X :=
  div_pos (Nat.cast_pos.mpr hN) (sampleLogSum_pos hN hX)

/-- Defining reciprocal equation $\beta_0^{-1} = \frac{1}{N}\sum_{i=1}^N \ln X_i$
(Eq. `eq:beta0`). -/
theorem inv_betaZero_eq {N : ℕ} (X : Fin N → ℝ) :
    (betaZero X)⁻¹ = (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (X i) := by
  rw [betaZero_def, sampleLogSum_def, inv_div]
  ring

/-- Normalized objective function $\varphi(\lambda, \beta)$ at $x_L = 1$ (Eq. `eq:objective` for
$\lambda > 0$, extended continuously to $\lambda = 0$ via Eq. `eq:varphi_lambda_is_0`). -/
noncomputable def objectivePhi {N : ℕ} (X : Fin N → ℝ) (lam β : ℝ) : ℝ :=
  if lam ≤ 0 then
    (N : ℝ) * Real.log β - β * sampleLogSum X
  else
    (N : ℝ) * Real.log (1 + 1 / lam) + (N : ℝ) * Real.log β - (N : ℝ) * Real.log lam +
      β * sampleLogSum X - 2 * ∑ i : Fin N, Real.log (1 + (X i) ^ β / lam)

/-- Value of $\varphi(0, \beta) = N \ln \beta - \beta S$ on the boundary $\lambda = 0$
(Eq. `eq:varphi_lambda_is_0`). -/
@[simp]
theorem objectivePhi_zero {N : ℕ} (X : Fin N → ℝ) (β : ℝ) :
    objectivePhi X 0 β = (N : ℝ) * Real.log β - β * sampleLogSum X := by
  unfold objectivePhi
  exact ite_eq_left le_rfl

/-- Value of $\varphi(\lambda, \beta)$ for $\lambda > 0$ (Eq. `eq:objective`). -/
theorem objectivePhi_of_pos {N : ℕ} (X : Fin N → ℝ) {lam : ℝ} (hlam : 0 < lam) (β : ℝ) :
    objectivePhi X lam β =
      (N : ℝ) * Real.log (1 + 1 / lam) + (N : ℝ) * Real.log β - (N : ℝ) * Real.log lam +
        β * sampleLogSum X - 2 * ∑ i : Fin N, Real.log (1 + (X i) ^ β / lam) := by
  unfold objectivePhi
  exact ite_eq_right fun h ↦ absurd h (not_le_of_gt hlam)

/-- Identity $\varphi(\lambda, \beta) = \ln L_{LT}(X \mid \lambda, \beta; 1) + S$
for $\lambda > 0$. -/
theorem objectivePhi_eq_logLikLT_add {N : ℕ} (X : Fin N → ℝ) {lam : ℝ} (hlam : 0 < lam) (β : ℝ) :
    objectivePhi X lam β = logLikLT X 1 lam β + sampleLogSum X := by
  rw [objectivePhi_of_pos X hlam, logLikLT_def, sampleLogSum_def, Real.one_rpow]
  ring

/-- Partial derivative of $\varphi(\lambda, \beta)$ with respect to $\lambda > 0$. -/
theorem hasDerivAt_objectivePhi_lambda {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} (hX : ∀ i, 0 < X i)
    {lam : ℝ} (hlam : 0 < lam) (β : ℝ) :
    HasDerivAt (fun l ↦ objectivePhi X l β) ((N : ℝ) / lam * mleScoreLambda X 1 lam β) lam := by
  have hd :=
    (hasDerivAt_logLikLT_lambda hN zero_lt_one hX hlam (β := β)).add_const (sampleLogSum X)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hlam] with l hl
  exact objectivePhi_eq_logLikLT_add X hl β

/-- Partial derivative of $\varphi(\lambda, \beta)$ with respect to $\beta > 0$
for $\lambda > 0$. -/
theorem hasDerivAt_objectivePhi_beta {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} (hX : ∀ i, 0 < X i)
    {lam : ℝ} (hlam : 0 < lam) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (fun b ↦ objectivePhi X lam b) ((N : ℝ) * mleScoreBeta X 1 lam β) β := by
  have hd := (hasDerivAt_logLikLT_beta hN zero_lt_one hX hlam hβ).add_const (sampleLogSum X)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards with b
  exact objectivePhi_eq_logLikLT_add X hlam b

/-- Partial derivative of the boundary profile $\varphi(0, \beta)$ with respect to $\beta > 0$. -/
theorem hasDerivAt_objectivePhi_zero_beta {N : ℕ} {X : Fin N → ℝ} {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (fun b ↦ objectivePhi X 0 b) ((N : ℝ) * (β⁻¹ - (betaZero X)⁻¹)) β := by
  have hd := ((Real.hasDerivAt_log hβ.ne').const_mul (N : ℝ)).fun_sub
    ((hasDerivAt_id' β).mul_const (sampleLogSum X))
  have hfun : (fun b ↦ (N : ℝ) * Real.log b - b * sampleLogSum X) =
      (fun b ↦ objectivePhi X 0 b) := by
    ext b
    simp
  rw [hfun] at hd
  convert hd using 1
  rw [betaZero_def, inv_div]
  by_cases hN : (N : ℝ) = 0
  · have hN0 : N = 0 := Nat.cast_eq_zero.mp hN
    subst hN0
    simp [sampleLogSum_def]
  · field_simp [hN]

/-- Auxiliary decreasing function
$q(\beta \mid X_1, \dots, X_N) = \frac{1}{N}\sum_{i=1}^N X_i^{-\beta}$
from Lemma `thm:Lambda` (line 708). -/
noncomputable def sampleInvPowerMean {N : ℕ} (X : Fin N → ℝ) (β : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (X i) ^ (-β)

/-- Definitional equation for `sampleInvPowerMean`. -/
theorem sampleInvPowerMean_def {N : ℕ} (X : Fin N → ℝ) (β : ℝ) :
    sampleInvPowerMean X β = (1 / (N : ℝ)) * ∑ i : Fin N, (X i) ^ (-β) := by
  unfold sampleInvPowerMean
  rfl

/-- Continuity of `sampleInvPowerMean X` on $\mathbb{R}$ when $X_i > 0$ for all $i$. -/
theorem continuous_sampleInvPowerMean {N : ℕ} {X : Fin N → ℝ} (hX : ∀ i, 0 < X i) :
    Continuous (sampleInvPowerMean X) := by
  unfold sampleInvPowerMean
  refine continuous_const.mul ?_
  classical
  induction (Finset.univ : Finset (Fin N)) using Finset.induction with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (Continuous.rpow continuous_const continuous_neg fun _ ↦ Or.inl (hX a).ne').add ih

/-- **Lemma `thm:Lambda` (1)**: $q(\cdot \mid X_1, \dots, X_N)$ is strictly decreasing
on $\mathbb{R}$ whenever $N \ge 1$ and $X_i > 1$ for all $i$. -/
theorem strictAnti_sampleInvPowerMean {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) :
    StrictAnti (sampleInvPowerMean X) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  intro a b hab
  rw [sampleInvPowerMean_def, sampleInvPowerMean_def]
  refine mul_lt_mul_of_pos_left ?_ (div_pos zero_lt_one (Nat.cast_pos.mpr hN))
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
  exact Real.rpow_lt_rpow_of_exponent_lt (hX i) (neg_lt_neg hab)

/-- Limit $\lim_{\beta \to 0} q(\beta \mid X_1, \dots, X_N) = 1$ when $N \ge 1$ and $X_i > 0$. -/
theorem tendsto_sampleInvPowerMean_zero {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} (hX : ∀ i, 0 < X i) :
    Tendsto (sampleInvPowerMean X) (𝓝 0) (𝓝 1) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h0 : sampleInvPowerMean X 0 = 1 := by
    rw [sampleInvPowerMean_def]
    simp [hN0]
  rw [← h0]
  exact (continuous_sampleInvPowerMean hX).continuousAt

/-- Limit $\lim_{\beta \to +\infty} q(\beta \mid X_1, \dots, X_N) = 0$ when $X_i > 1$
for all $i$. -/
theorem tendsto_sampleInvPowerMean_atTop {N : ℕ} {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) :
    Tendsto (sampleInvPowerMean X) atTop (𝓝 0) := by
  have hsum : Tendsto (fun β : ℝ ↦ ∑ i : Fin N, (X i) ^ (-β)) atTop (𝓝 0) := by
    classical
    induction (Finset.univ : Finset (Fin N)) using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hterm : Tendsto (fun β : ℝ ↦ (X a) ^ (-β)) atTop (𝓝 0) := by
        have hpos : 0 ≤ X a := (lt_trans zero_lt_one (hX a)).le
        simp_rw [Real.rpow_neg hpos]
        exact (tendsto_rpow_atTop_of_base_gt_one (X a) (hX a)).inv_tendsto_atTop
      simpa using hterm.add ih
  have hmul := hsum.const_mul (1 / (N : ℝ))
  rw [mul_zero] at hmul
  exact hmul

/-- **Lemma `thm:Lambda` (2) / Eq. (`eq:betastar`)**: for $N \ge 1$ and $X_i > 1$, there exists a
unique $\beta_C > 0$ such that $q(\beta_C \mid X_1, \dots, X_N) = 1/2$. -/
theorem existsUnique_betaCrit {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) :
    ∃! β : ℝ, 0 < β ∧ sampleInvPowerMean X β = 1 / 2 := by
  have hcont := continuous_sampleInvPowerMean fun i ↦ lt_trans zero_lt_one (hX i)
  have hanti := strictAnti_sampleInvPowerMean hN hX
  have h0 : sampleInvPowerMean X 0 = 1 := by
    rw [sampleInvPowerMean_def]
    simp [Nat.cast_ne_zero.mpr hN.ne']
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.mp
    ((tendsto_order.mp (tendsto_sampleInvPowerMean_atTop hX)).2 (1 / 2) (by norm_num))
  let B₀ := max 1 b₁
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 b₁)
  have hB₀_val : sampleInvPowerMean X B₀ < 1 / 2 := hb₁ B₀ (le_max_right 1 b₁)
  have hivt : (1 / 2 : ℝ) ∈ Set.Icc (sampleInvPowerMean X B₀) (sampleInvPowerMean X 0) :=
    ⟨hB₀_val.le, by linarith⟩
  obtain ⟨β, hβmem, hβeq⟩ :=
    intermediate_value_Icc' hB₀_pos.le hcont.continuousOn hivt
  have hβ_pos : 0 < β := by
    refine lt_of_le_of_ne hβmem.1 ?_
    rintro rfl
    linarith
  refine ⟨β, ⟨hβ_pos, hβeq⟩, fun β' ⟨_, hβ'eq⟩ ↦ hanti.injective (hβ'eq.trans hβeq.symm)⟩

/-- Threshold shape parameter $\beta_C > 0$ defined as the unique positive root of
$q(\beta_C \mid X_1, \dots, X_N) = 1/2$ (Eq. `eq:betastar`). -/
noncomputable def betaCrit {N : ℕ} (X : Fin N → ℝ) : ℝ :=
  Classical.epsilon fun β : ℝ ↦ 0 < β ∧ sampleInvPowerMean X β = 1 / 2

/-- Positivity of $\beta_C$ when $N \ge 1$ and $X_i > 1$ for all $i$. -/
theorem betaCrit_pos {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) :
    0 < betaCrit X :=
  (Classical.epsilon_spec (existsUnique_betaCrit hN hX).exists).1

/-- Defining equation $\frac{1}{N}\sum_{i=1}^N X_i^{-\beta_C} = \frac{1}{2}$ (Eq. `eq:betastar`). -/
theorem sampleInvPowerMean_betaCrit {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) :
    sampleInvPowerMean X (betaCrit X) = 1 / 2 :=
  (Classical.epsilon_spec (existsUnique_betaCrit hN hX).exists).2

/-- Uniqueness characterization of $\beta_C$. -/
theorem betaCrit_unique {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} (hX : ∀ i, 1 < X i)
    {β : ℝ} (hβ : 0 < β) (heq : sampleInvPowerMean X β = 1 / 2) :
    β = betaCrit X :=
  (existsUnique_betaCrit hN hX).unique ⟨hβ, heq⟩
    ⟨betaCrit_pos hN hX, sampleInvPowerMean_betaCrit hN hX⟩

/-- Equivalence $\beta < \beta_C \iff 1/2 < q(\beta)$. -/
theorem lt_betaCrit_iff {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) (β : ℝ) :
    β < betaCrit X ↔ 1 / 2 < sampleInvPowerMean X β := by
  rw [← sampleInvPowerMean_betaCrit hN hX]
  exact (strictAnti_sampleInvPowerMean hN hX).lt_iff_gt.symm

/-- Equivalence $\beta_C < \beta \iff q(\beta) < 1/2$. -/
theorem betaCrit_lt_iff {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} (hX : ∀ i, 1 < X i) (β : ℝ) :
    betaCrit X < β ↔ sampleInvPowerMean X β < 1 / 2 := by
  rw [← sampleInvPowerMean_betaCrit hN hX]
  exact (strictAnti_sampleInvPowerMean hN hX).lt_iff_gt.symm

end

end Papers.arxiv_2210_15155
