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

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Papers.arxiv_2210_15155.Likelihood

/-!
# Pareto Degeneration Limit of Left-Truncated Log-Logistic Distributions

Formalizes Lemma `thm:Pareto` of Kreer, Kizilersu, Guscott, Schmitz, and Thomas
(`arXiv:2210.15155v1`), establishing that as $\alpha \to 0^+$ (equivalently $\lambda = \alpha^\beta
\to 0^+$) for fixed truncation threshold $x_L > 0$ and shape parameter $\beta > 0$:

1. The left-truncated log-logistic density $f_{LT}(\cdot \mid \alpha, \beta; x_L)$ converges
   pointwise for $x > x_L$ (and almost everywhere on $\mathbb{R}$) to the Pareto density
   $g(x \mid \beta) = (\beta / x_L)(x / x_L)^{-(1+\beta)}$ (`ProbabilityTheory.paretoPDFReal`),
   is uniformly dominated on $(0, x_L]$ by $2 g(\cdot \mid \beta)$, and therefore converges to
   $g(\cdot \mid \beta)$ in $L^1(\mathbb{R})$.
2. In the first-order maximum likelihood system, the $\lambda$-score equation becomes redundant
   ($\lim_{\lambda \to 0^+} \mathrm{score}_\lambda = 0$) while the $\beta$-score equation
   simplifies to the classical Pareto maximum likelihood equation
   $\beta^{-1} = \frac{1}{N} \sum_{i=1}^N \ln(X_i / x_L)$, reducing at $x_L = 1$ to
   $\beta = \beta_0$.

## Main declarations

- `paretoPDFReal_eq_formula`: agreement of `ProbabilityTheory.paretoPDFReal xL β x` with
  Eq. (`eq:Pareto_pdf`)
- `integrable_paretoPDFReal`: Lebesgue integrability of `ProbabilityTheory.paretoPDFReal xL β`
- `tendsto_leftTruncLogLogisticPDFReal_paretoPDFReal`: pointwise convergence on $(x_L, \infty)$
- `leftTruncLogLogisticPDFReal_le_two_mul_paretoPDFReal`: uniform integrable domination for
  $0 < \alpha \le x_L$
- `tendsto_integral_abs_sub_paretoPDFReal`, `tendsto_integral_abs_sub_paretoPDFReal_seq`,
  `tendsto_integral_abs_sub_paretoPDFReal_lambda`: $L^1$-convergence as $\alpha \to 0^+$ and
  $\lambda \to 0^+$
- `tendsto_mleScoreLambda_right_zero`, `tendsto_mleScoreBeta_right_zero`, `pareto_mle_limit_iff`,
  `pareto_mle_limit_one_iff`: limiting MLE equations as $\lambda \to 0^+$

## Source correspondence

- `loglogistic_paper_final.tex`, Section 5.2, Lemma `thm:Pareto`
  (1)–(2) and Eqs. (`eq:Pareto_pdf`), (`eq:beta_Pareto1`), lines 1018–1082.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_15155

open Filter MeasureTheory ProbabilityTheory Topology

public section

/-- Below the truncation threshold $x_L$, `ProbabilityTheory.paretoPDFReal xL β` vanishes. -/
private lemma paretoPDFReal_of_lt {xL β x : ℝ} (hx : x < xL) :
    ProbabilityTheory.paretoPDFReal xL β x = 0 := by
  rw [ProbabilityTheory.paretoPDFReal, ite_eq_right (not_le.mpr hx)]

/-- Agreement of `ProbabilityTheory.paretoPDFReal xL β x` with Eq. (`eq:Pareto_pdf`):
$g(x \mid \beta) = (\beta / x_L) (x / x_L)^{-(1 + \beta)}$ for $0 < x_L < x$. -/
theorem paretoPDFReal_eq_formula {xL β x : ℝ} (hxL : 0 < xL) (hx : xL < x) :
    ProbabilityTheory.paretoPDFReal xL β x = (β / xL) * (x / xL) ^ (-(1 + β)) := by
  have hx0 : 0 < x := lt_trans hxL hx
  rw [ProbabilityTheory.paretoPDFReal, ite_eq_left hx.le,
    Real.div_rpow hx0.le hxL.le, Real.rpow_neg hxL.le, Real.rpow_add hxL, Real.rpow_one]
  have h1 : -(1 + β) = -(β + 1) := by ring
  rw [h1]
  field_simp [hxL.ne', (Real.rpow_pos_of_pos hxL β).ne']

/-- Lebesgue integrability of `ProbabilityTheory.paretoPDFReal xL β` for $0 < x_L$ and
$0 < \beta$. -/
theorem integrable_paretoPDFReal {xL β : ℝ} (hxL : 0 < xL) (hβ : 0 < β) :
    Integrable (ProbabilityTheory.paretoPDFReal xL β) := by
  refine ⟨(ProbabilityTheory.stronglyMeasurable_paretoPDFReal xL β).aestronglyMeasurable, ?_⟩
  have h_enorm :
      (∫⁻ x, ‖ProbabilityTheory.paretoPDFReal xL β x‖ₑ) =
        ∫⁻ x, ProbabilityTheory.paretoPDF xL β x := by
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal (ProbabilityTheory.paretoPDFReal_nonneg hxL.le hβ.le x),
      ProbabilityTheory.paretoPDF]
  rw [HasFiniteIntegral, h_enorm, ProbabilityTheory.lintegral_paretoPDF_eq_one hxL hβ]
  exact ENNReal.one_lt_top

/-- Exact algebraic factorization of `leftTruncLogLogisticPDFReal α β xL x` in terms of
`ProbabilityTheory.paretoPDFReal xL β x` for $0 < \alpha$, $0 < \beta$, and $0 < x_L < x$. -/
private lemma leftTruncLogLogisticPDFReal_eq_mul_paretoPDFReal {α β xL x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hxL : 0 < xL) (hx : xL < x) :
    leftTruncLogLogisticPDFReal α β xL x =
      ((α ^ β + xL ^ β) / xL ^ β) * (x ^ β / (α ^ β + x ^ β)) ^ 2 *
        ProbabilityTheory.paretoPDFReal xL β x := by
  have hx0 : 0 < x := lt_trans hxL hx
  rw [leftTruncLogLogisticPDFReal_eq_formula hα hβ hxL.le hx,
    ProbabilityTheory.paretoPDFReal, ite_eq_left hx.le,
    Real.div_rpow hxL.le hα.le, Real.div_rpow hx0.le hα.le, Real.div_rpow hx0.le hα.le]
  have hα_split : α * α ^ (β - 1) = α ^ β := by
    conv_rhs => rw [← sub_add_cancel β 1, Real.rpow_add hα, Real.rpow_one]
    ring
  have hx_split : x ^ (β - 1) = x ^ (2 * β) * x ^ (-(β + 1)) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hx_two : x ^ (2 * β) = (x ^ β) ^ 2 := by
    rw [mul_comm, Real.rpow_mul hx0.le, Real.rpow_two]
  have hαβ : 0 < α ^ β := Real.rpow_pos_of_pos hα β
  have hxLβ : 0 < xL ^ β := Real.rpow_pos_of_pos hxL β
  have hxβ : 0 < x ^ β := Real.rpow_pos_of_pos hx0 β
  have hden1 : α ^ β + x ^ β ≠ 0 := by linarith
  have hden2 : 1 + x ^ β / α ^ β ≠ 0 := by
    have : 0 < x ^ β / α ^ β := div_pos hxβ hαβ
    linarith
  have h1 : (1 + xL ^ β / α ^ β) * (β / α) * (x ^ (β - 1) / α ^ (β - 1)) /
      (1 + x ^ β / α ^ β) ^ 2 =
      ((α ^ β + xL ^ β) * (β * x ^ (β - 1))) / (α ^ β + x ^ β) ^ 2 := by
    calc
      (1 + xL ^ β / α ^ β) * (β / α) * (x ^ (β - 1) / α ^ (β - 1)) /
          (1 + x ^ β / α ^ β) ^ 2
        = ((α ^ β + xL ^ β) * (β * x ^ (β - 1)) * (α ^ β) ^ 2) /
            ((α ^ β * (α * α ^ (β - 1))) * (α ^ β + x ^ β) ^ 2) := by
          field_simp [hα.ne', hαβ.ne', hden1, hden2]
      _ = ((α ^ β + xL ^ β) * (β * x ^ (β - 1))) / (α ^ β + x ^ β) ^ 2 := by
          rw [hα_split]
          field_simp [hαβ.ne', hden1]
  rw [h1, hx_split, hx_two]
  field_simp [hxLβ.ne', hden1]

/-- For $r > 0$, $t \mapsto t^r$ sends `𝓝[>] 0` into `𝓝[>] 0`. -/
private lemma tendsto_rpow_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ t ^ r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : Tendsto (fun t : ℝ ↦ t ^ r) (𝓝 0) (𝓝 ((0 : ℝ) ^ r)) :=
      (Real.continuous_rpow_const hr.le).tendsto 0
    rw [Real.zero_rpow hr.ne'] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact Real.rpow_pos_of_pos ht r

/-- **Lemma `thm:Pareto` (1) (pointwise limit)**: for $0 < x_L < x$ and $\beta > 0$,
$f_{LT}(x \mid \alpha, \beta; x_L) \to g(x \mid \beta)$ as $\alpha \to 0^+$. -/
theorem tendsto_leftTruncLogLogisticPDFReal_paretoPDFReal {xL β x : ℝ}
    (hxL : 0 < xL) (hβ : 0 < β) (hx : xL < x) :
    Tendsto (fun α ↦ leftTruncLogLogisticPDFReal α β xL x) (𝓝[>] 0)
      (𝓝 (ProbabilityTheory.paretoPDFReal xL β x)) := by
  have hx0 : 0 < x := lt_trans hxL hx
  have hxLβ : 0 < xL ^ β := Real.rpow_pos_of_pos hxL β
  have hxβ : 0 < x ^ β := Real.rpow_pos_of_pos hx0 β
  have hαβ : Tendsto (fun α : ℝ ↦ α ^ β) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_nhdsGT_zero hβ).mono_right nhdsWithin_le_nhds
  have h_num : Tendsto (fun α : ℝ ↦ (α ^ β + xL ^ β) / xL ^ β) (𝓝[>] 0) (𝓝 1) := by
    have h1 := (hαβ.add_const (xL ^ β)).div_const (xL ^ β)
    simpa [hxLβ.ne'] using h1
  have h_den : Tendsto (fun α : ℝ ↦ (x ^ β / (α ^ β + x ^ β)) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun α : ℝ ↦ x ^ β / (α ^ β + x ^ β)) (𝓝[>] 0) (𝓝 1) := by
      have h2 : Tendsto (fun α : ℝ ↦ x ^ β / (α ^ β + x ^ β)) (𝓝[>] 0) (𝓝 (x ^ β / (0 + x ^ β))) :=
        (tendsto_const_nhds (x := x ^ β)).div (hαβ.add_const (x ^ β)) (by linarith)
      simpa [hxβ.ne'] using h2
    simpa using h1.pow 2
  have h_prod :
      Tendsto
        (fun α : ℝ ↦ ((α ^ β + xL ^ β) / xL ^ β) * (x ^ β / (α ^ β + x ^ β)) ^ 2 *
          ProbabilityTheory.paretoPDFReal xL β x)
        (𝓝[>] 0) (𝓝 (ProbabilityTheory.paretoPDFReal xL β x)) := by
    simpa using (h_num.mul h_den).mul_const (ProbabilityTheory.paretoPDFReal xL β x)
  refine h_prod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  exact (leftTruncLogLogisticPDFReal_eq_mul_paretoPDFReal hα hβ hxL hx).symm

/-- Almost-everywhere pointwise convergence of $f_{LT}(\cdot \mid \alpha, \beta; x_L)$ to
$g(\cdot \mid \beta)$ as $\alpha \to 0^+$. -/
theorem ae_tendsto_leftTruncLogLogisticPDFReal_paretoPDFReal {xL β : ℝ}
    (hxL : 0 < xL) (hβ : 0 < β) :
    ∀ᵐ x ∂volume,
      Tendsto (fun α ↦ leftTruncLogLogisticPDFReal α β xL x) (𝓝[>] 0)
        (𝓝 (ProbabilityTheory.paretoPDFReal xL β x)) := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton xL)] with x hx
  rcases lt_trichotomy x xL with hlt | rfl | hgt
  · have h_eq : (fun α ↦ leftTruncLogLogisticPDFReal α β xL x) = fun _ ↦ 0 := by
      ext α
      exact leftTruncLogLogisticPDFReal_of_le hlt.le
    rw [h_eq, paretoPDFReal_of_lt hlt]
    exact tendsto_const_nhds
  · exact absurd rfl hx
  · exact tendsto_leftTruncLogLogisticPDFReal_paretoPDFReal hxL hβ hgt

/-- **Lemma `thm:Pareto` (1) (uniform integrable domination)**: for $0 < \alpha \le x_L$,
$\beta > 0$, and all $x \in \mathbb{R}$,
$0 \le f_{LT}(x \mid \alpha, \beta; x_L) \le 2 g(x \mid \beta)$. -/
theorem leftTruncLogLogisticPDFReal_le_two_mul_paretoPDFReal {xL β α : ℝ}
    (hxL : 0 < xL) (hβ : 0 < β) (hα : 0 < α) (hαxL : α ≤ xL) (x : ℝ) :
    0 ≤ leftTruncLogLogisticPDFReal α β xL x ∧
      leftTruncLogLogisticPDFReal α β xL x ≤ 2 * ProbabilityTheory.paretoPDFReal xL β x := by
  refine ⟨leftTruncLogLogisticPDFReal_nonneg hα hβ hxL.le x, ?_⟩
  by_cases hx : xL < x
  · have hx0 : 0 < x := lt_trans hxL hx
    have hαβ : 0 < α ^ β := Real.rpow_pos_of_pos hα β
    have hxLβ : 0 < xL ^ β := Real.rpow_pos_of_pos hxL β
    have hxβ : 0 < x ^ β := Real.rpow_pos_of_pos hx0 β
    have h_le1 : α ^ β ≤ xL ^ β := Real.rpow_le_rpow hα.le hαxL hβ.le
    have h_fac1_nonneg : 0 ≤ (α ^ β + xL ^ β) / xL ^ β :=
      div_nonneg (by linarith) hxLβ.le
    have h_fac1_le : (α ^ β + xL ^ β) / xL ^ β ≤ 2 := by
      rw [div_le_iff₀ hxLβ]
      linarith
    have h_ratio_nonneg : 0 ≤ x ^ β / (α ^ β + x ^ β) :=
      div_nonneg hxβ.le (by linarith)
    have h_ratio_le : x ^ β / (α ^ β + x ^ β) ≤ 1 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h_fac2_le : (x ^ β / (α ^ β + x ^ β)) ^ 2 ≤ 1 := by
      nlinarith
    have h_fac2_nonneg : 0 ≤ (x ^ β / (α ^ β + x ^ β)) ^ 2 := sq_nonneg _
    have h_prod_le :
        ((α ^ β + xL ^ β) / xL ^ β) * (x ^ β / (α ^ β + x ^ β)) ^ 2 ≤ 2 := by
      nlinarith
    rw [leftTruncLogLogisticPDFReal_eq_mul_paretoPDFReal hα hβ hxL hx]
    exact mul_le_mul_of_nonneg_right h_prod_le
      (ProbabilityTheory.paretoPDFReal_nonneg hxL.le hβ.le x)
  · rw [leftTruncLogLogisticPDFReal_of_le (not_lt.mp hx)]
    exact mul_nonneg (by norm_num) (ProbabilityTheory.paretoPDFReal_nonneg hxL.le hβ.le x)

/-- Pointwise integrable domination of the $L^1$-error $|f_{LT}(x \mid \alpha, \beta; x_L) -
g(x \mid \beta)| \le g(x \mid \beta)$ whenever $0 < \alpha \le x_L$. -/
theorem abs_sub_paretoPDFReal_le {xL β α : ℝ}
    (hxL : 0 < xL) (hβ : 0 < β) (hα : 0 < α) (hαxL : α ≤ xL) (x : ℝ) :
    |leftTruncLogLogisticPDFReal α β xL x - ProbabilityTheory.paretoPDFReal xL β x| ≤
      ProbabilityTheory.paretoPDFReal xL β x := by
  obtain ⟨h0, h2⟩ := leftTruncLogLogisticPDFReal_le_two_mul_paretoPDFReal hxL hβ hα hαxL x
  have hg : 0 ≤ ProbabilityTheory.paretoPDFReal xL β x :=
    ProbabilityTheory.paretoPDFReal_nonneg hxL.le hβ.le x
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Lemma `thm:Pareto` (1) ($L^1$-convergence as $\alpha \to 0^+$)**:
$\lim_{\alpha \to 0^+} \int_{\mathbb{R}} |f_{LT}(x \mid \alpha, \beta; x_L) - g(x \mid \beta)|\,dx
= 0$ for all $x_L > 0$ and $\beta > 0$. -/
theorem tendsto_integral_abs_sub_paretoPDFReal {xL β : ℝ} (hxL : 0 < xL) (hβ : 0 < β) :
    Tendsto
      (fun α ↦
        ∫ x, |leftTruncLogLogisticPDFReal α β xL x - ProbabilityTheory.paretoPDFReal xL β x|)
      (𝓝[>] 0) (𝓝 0) := by
  have h_dct :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (l := 𝓝[>] (0 : ℝ))
      (F := fun α x ↦
        |leftTruncLogLogisticPDFReal α β xL x - ProbabilityTheory.paretoPDFReal xL β x|)
      (f := fun _ : ℝ ↦ (0 : ℝ))
      (bound := ProbabilityTheory.paretoPDFReal xL β)
      (Eventually.of_forall fun α ↦
        ((measurable_leftTruncLogLogisticPDFReal α β xL).sub
          (ProbabilityTheory.measurable_paretoPDFReal xL β)).norm.aestronglyMeasurable)
      ?_ (integrable_paretoPDFReal hxL hβ) ?_
  · simpa using h_dct
  · filter_upwards [Ioo_mem_nhdsGT hxL] with α hα
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_sub_paretoPDFReal_le hxL hβ hα.1 hα.2.le x
  · filter_upwards [ae_tendsto_leftTruncLogLogisticPDFReal_paretoPDFReal hxL hβ] with x hx
    simpa using (hx.sub_const (ProbabilityTheory.paretoPDFReal xL β x)).abs

/-- Sequential $L^1$-convergence for any sequence $\alpha_n > 0$ with $\alpha_n \to 0$. -/
theorem tendsto_integral_abs_sub_paretoPDFReal_seq {xL β : ℝ} (hxL : 0 < xL) (hβ : 0 < β)
    {α : ℕ → ℝ} (hα_pos : ∀ n, 0 < α n) (hα_lim : Tendsto α atTop (𝓝 0)) :
    Tendsto
      (fun n ↦
        ∫ x,
          |leftTruncLogLogisticPDFReal (α n) β xL x - ProbabilityTheory.paretoPDFReal xL β x|)
      atTop (𝓝 0) :=
  (tendsto_integral_abs_sub_paretoPDFReal hxL hβ).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hα_lim
      (Eventually.of_forall hα_pos))

/-- **Lemma `thm:Pareto` (1) ($L^1$-convergence as $\lambda \to 0^+$)**:
$\lim_{\lambda \to 0^+} \int_{\mathbb{R}} |f_{LT}(x \mid \lambda, \beta; x_L) -
g(x \mid \beta)|\,dx = 0$ for all $x_L > 0$ and $\beta > 0$. -/
theorem tendsto_integral_abs_sub_paretoPDFReal_lambda {xL β : ℝ} (hxL : 0 < xL) (hβ : 0 < β) :
    Tendsto
      (fun lam ↦
        ∫ x,
          |leftTruncLogLogisticLambdaPDFReal lam β xL x -
            ProbabilityTheory.paretoPDFReal xL β x|)
      (𝓝[>] 0) (𝓝 0) := by
  have hcomp :
      Tendsto
        (fun lam : ℝ ↦
          ∫ x,
            |leftTruncLogLogisticPDFReal (lam ^ β⁻¹) β xL x -
              ProbabilityTheory.paretoPDFReal xL β x|)
        (𝓝[>] 0) (𝓝 0) :=
    (tendsto_integral_abs_sub_paretoPDFReal hxL hβ).comp
      (tendsto_rpow_nhdsGT_zero (inv_pos.mpr hβ))
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [leftTruncLogLogisticLambdaPDFReal_rpow_eq hlam hβ hxL.le x]

/-- Asymptotic limit $\lim_{\lambda \to 0^+} \frac{c/\lambda}{1 + c/\lambda} = 1$
for any $c > 0$. -/
private lemma tendsto_div_one_add_div_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun lam : ℝ ↦ (c / lam) / (1 + c / lam)) (𝓝[>] 0) (𝓝 1) := by
  have hlim : Tendsto (fun lam : ℝ ↦ c / (lam + c)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun lam : ℝ ↦ c / (lam + c)) (𝓝[>] 0) (𝓝 (c / (0 + c))) :=
      (tendsto_const_nhds (x := c)).div
        ((continuous_add_const c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (by linarith)
    simpa [hc.ne'] using h1
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  have hlam' : 0 < lam := Set.mem_Ioi.mp hlam
  have hden : lam + c ≠ 0 := by linarith
  have hden' : 1 + c / lam ≠ 0 := by
    have : 0 < c / lam := div_pos hc hlam'
    linarith
  field_simp [hlam'.ne', hden, hden']

/-- **Lemma `thm:Pareto` (2) (first MLE equation redundancy)**: for $N \ge 1$, $x_L > 0$, and
$X_i > 0$, $\lim_{\lambda \to 0^+} \mathrm{score}_\lambda(X \mid x_L, \lambda, \beta) = 0$. -/
theorem tendsto_mleScoreLambda_right_zero {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} {xL β : ℝ}
    (hxL : 0 < xL) (hX : ∀ i, 0 < X i) :
    Tendsto (fun lam ↦ mleScoreLambda X xL lam β) (𝓝[>] 0) (𝓝 0) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum :
      Tendsto (fun lam ↦ ∑ i : Fin N, ((X i) ^ β / lam) / (1 + (X i) ^ β / lam))
        (𝓝[>] 0) (𝓝 (N : ℝ)) := by
    have h1 : Tendsto (fun lam ↦ ∑ i ∈ (Finset.univ : Finset (Fin N)),
        ((X i) ^ β / lam) / (1 + (X i) ^ β / lam))
        (𝓝[>] 0) (𝓝 (∑ _i ∈ (Finset.univ : Finset (Fin N)), (1 : ℝ))) := by
      classical
      induction (Finset.univ : Finset (Fin N)) using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (tendsto_div_one_add_div_nhdsGT_zero (Real.rpow_pos_of_pos (hX a) β)).add ih
    simpa using h1
  have hxL_term :
      Tendsto (fun lam ↦ (xL ^ β / lam) / (1 + xL ^ β / lam)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_div_one_add_div_nhdsGT_zero (Real.rpow_pos_of_pos hxL β)
  have h_all :
      Tendsto
        (fun lam ↦
          (2 / (N : ℝ)) * ∑ i : Fin N, ((X i) ^ β / lam) / (1 + (X i) ^ β / lam) - 1 -
            (xL ^ β / lam) / (1 + xL ^ β / lam))
        (𝓝[>] 0) (𝓝 ((2 / (N : ℝ)) * (N : ℝ) - 1 - 1)) :=
    ((hsum.const_mul (2 / (N : ℝ))).sub_const 1).sub hxL_term
  have hval : (2 / (N : ℝ)) * (N : ℝ) - 1 - 1 = 0 := by
    field_simp [hN0]
    ring
  rw [hval] at h_all
  simpa [mleScoreLambda_def] using h_all

/-- First MLE equation redundancy in the $\alpha \to 0^+$ parametrization ($\lambda = \alpha^\beta$)
for $\beta > 0$. -/
theorem tendsto_mleScoreLambda_alpha_right_zero {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} {xL β : ℝ}
    (hxL : 0 < xL) (hX : ∀ i, 0 < X i) (hβ : 0 < β) :
    Tendsto (fun α ↦ mleScoreLambda X xL (α ^ β) β) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_mleScoreLambda_right_zero hN hxL hX).comp (tendsto_rpow_nhdsGT_zero hβ)

/-- **Lemma `thm:Pareto` (2) (second MLE equation limit)**: for $N \ge 1$, $x_L > 0$, and
$X_i > 0$, $\lim_{\lambda \to 0^+} \mathrm{score}_\beta(X \mid x_L, \lambda, \beta) =
\beta^{-1} - \frac{1}{N} \sum_{i=1}^N \ln(X_i / x_L)$. -/
theorem tendsto_mleScoreBeta_right_zero {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} {xL β : ℝ}
    (hxL : 0 < xL) (hX : ∀ i, 0 < X i) :
    Tendsto (fun lam ↦ mleScoreBeta X xL lam β) (𝓝[>] 0)
      (𝓝 (β⁻¹ - (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (X i / xL))) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hxL_term :
      Tendsto (fun lam ↦ ((xL ^ β / lam) * Real.log xL) / (1 + xL ^ β / lam))
        (𝓝[>] 0) (𝓝 (Real.log xL)) := by
    have h1 := (tendsto_div_one_add_div_nhdsGT_zero
      (Real.rpow_pos_of_pos hxL β)).mul_const (Real.log xL)
    have h_eq :
        (fun lam ↦ ((xL ^ β / lam) * Real.log xL) / (1 + xL ^ β / lam)) =
          (fun lam ↦ ((xL ^ β / lam) / (1 + xL ^ β / lam)) * Real.log xL) := by
      ext lam
      ring
    rw [h_eq]
    simpa using h1
  have hsum :
      Tendsto
        (fun lam ↦
          ∑ i : Fin N, (((X i) ^ β / lam) / (1 + (X i) ^ β / lam)) * Real.log (X i))
        (𝓝[>] 0) (𝓝 (∑ i : Fin N, Real.log (X i))) := by
    have h1 : Tendsto (fun lam ↦ ∑ i ∈ (Finset.univ : Finset (Fin N)),
        (((X i) ^ β / lam) / (1 + (X i) ^ β / lam)) * Real.log (X i))
        (𝓝[>] 0) (𝓝 (∑ i ∈ (Finset.univ : Finset (Fin N)), Real.log (X i))) := by
      classical
      induction (Finset.univ : Finset (Fin N)) using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa using ((tendsto_div_one_add_div_nhdsGT_zero
          (Real.rpow_pos_of_pos (hX a) β)).mul_const (Real.log (X a))).add ih
    simpa using h1
  have h_all :
      Tendsto
        (fun lam ↦
          ((xL ^ β / lam) * Real.log xL) / (1 + xL ^ β / lam) + β⁻¹ +
            (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (X i) -
            (2 / (N : ℝ)) *
              ∑ i : Fin N, (((X i) ^ β / lam) / (1 + (X i) ^ β / lam)) * Real.log (X i))
        (𝓝[>] 0)
        (𝓝 (Real.log xL + β⁻¹ + (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (X i) -
          (2 / (N : ℝ)) * ∑ i : Fin N, Real.log (X i))) :=
    ((hxL_term.add_const β⁻¹).add_const ((1 / (N : ℝ)) * ∑ i : Fin N, Real.log (X i))).sub
      (hsum.const_mul (2 / (N : ℝ)))
  have h_log_sum :
      (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (X i / xL) =
        (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (X i) - Real.log xL := by
    have hterms : ∀ i : Fin N, Real.log (X i / xL) = Real.log (X i) - Real.log xL :=
      fun i ↦ Real.log_div (hX i).ne' hxL.ne'
    simp_rw [hterms, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN0]
  have hval :
      Real.log xL + β⁻¹ + (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (X i) -
        (2 / (N : ℝ)) * ∑ i : Fin N, Real.log (X i) =
        β⁻¹ - (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (X i / xL) := by
    rw [h_log_sum]
    ring
  rw [hval] at h_all
  simpa [mleScoreBeta_def] using h_all

/-- Second MLE equation limit in the $\alpha \to 0^+$ parametrization ($\lambda = \alpha^\beta$)
for $\beta > 0$. -/
theorem tendsto_mleScoreBeta_alpha_right_zero {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ} {xL β : ℝ}
    (hxL : 0 < xL) (hX : ∀ i, 0 < X i) (hβ : 0 < β) :
    Tendsto (fun α ↦ mleScoreBeta X xL (α ^ β) β) (𝓝[>] 0)
      (𝓝 (β⁻¹ - (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (X i / xL))) :=
  (tendsto_mleScoreBeta_right_zero hN hxL hX).comp (tendsto_rpow_nhdsGT_zero hβ)

/-- **Lemma `thm:Pareto` (2) (Eq. `eq:beta_Pareto1`)**: vanishing of the limiting $\beta$-score
equation holds if and only if $\beta^{-1} = \frac{1}{N} \sum_{i=1}^N \ln(X_i / x_L)$. -/
theorem pareto_mle_limit_iff {N : ℕ} (X : Fin N → ℝ) (xL β : ℝ) :
    β⁻¹ - (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (X i / xL) = 0 ↔
      β⁻¹ = (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (X i / xL) :=
  sub_eq_zero

/-- At the normalized truncation point $x_L = 1$ with $N \ge 1$ and $X_i > 1$, the limiting
Pareto MLE equation holds if and only if $\beta = \beta_0$. -/
theorem pareto_mle_limit_one_iff {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) (β : ℝ) :
    β⁻¹ - (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (X i / 1) = 0 ↔ β = betaZero X := by
  have hβ₀ : 0 < betaZero X := betaZero_pos hN hX
  simp_rw [div_one]
  rw [sub_eq_zero, ← inv_betaZero_eq, inv_inj]

end

end Papers.arxiv_2210_15155
