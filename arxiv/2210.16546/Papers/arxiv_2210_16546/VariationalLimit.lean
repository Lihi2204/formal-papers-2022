module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Yu. Panov, "On the structure of weak
   solutions to the Riemann problem for degenerate nonlinear diffusion equation",
   arXiv:2210.16546v1, https://arxiv.org/abs/2210.16546. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16546.DegenerateOptimality
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rescaled Entropy, Continuous Variational Functional, and Euler-Lagrange Equation

This module formalizes Remark 1 from Evgeny Yu. Panov,
*On the structure of weak solutions to the Riemann problem for degenerate nonlinear diffusion
equation* (`arXiv:2210.16546v1`), together with concrete multi-phase and variational non-vacuity
benchmarks.

## Main declarations

* `Papers.arxiv_2210_16546.rescaledEntropyConstant`,
  `Papers.arxiv_2210_16546.rescaledEntropyTerm`,
  `Papers.arxiv_2210_16546.rescaledEntropy`,
  `Papers.arxiv_2210_16546.rescaledEntropy_eq_degenerateEntropy_add_const`, and
  `Papers.arxiv_2210_16546.isMinOn_rescaledEntropy_iff`: the rescaled discrete entropy
  $E_1(\bar\xi)$ (`\label{ent1}`, `main.tex`, lines 161–165), differing from $E(\bar\xi)$ by an
  explicit $\bar\xi$-independent constant.
* `Papers.arxiv_2210_16546.tendsto_heatError_diff_quotient`: difference-quotient limit
  $\frac{F(\xi(u+h)/a) - F(\xi(u)/a)}{h / a} \to F'(\xi(u)/a)\,\xi'(u)$ motivating `main.tex`,
  line 168.
* `Papers.arxiv_2210_16546.log_deriv_heatError_mul_eq`,
  `Papers.arxiv_2210_16546.log_deriv_heatError_mul_literal_counterexample`,
  `Papers.arxiv_2210_16546.rawVariationalFunctional`,
  `Papers.arxiv_2210_16546.variationalFunctional`, and
  `Papers.arxiv_2210_16546.rawVariationalFunctional_eq_variationalFunctional_add_const`: the
  normalized logarithmic simplification identity (`main.tex`, line 172), a counterexample to the
  unnormalized literal formula omitting $-\ln(2\sqrt{\pi})$, and the exact integral relation
  between `main.tex`, line 168 and the continuous variational functional
  $$J(\xi) = -\int_{u_-}^{u_+} (a(u))^2 \ln(\xi'(u))\,du +
    \frac{1}{4}\int_{u_-}^{u_+} (\xi(u))^2\,du$$
  (`\label{var}`, `main.tex`, line 176).
* `Papers.arxiv_2210_16546.strictConvex_variationalLagrangian` and
  `Papers.arxiv_2210_16546.strictConvex_variationalFunctional`: pointwise and integral strict
  convexity of $J(\xi)$ (`main.tex`, line 178).
* `Papers.arxiv_2210_16546.hasDerivAt_variationalFunctional_perturbation`,
  `Papers.arxiv_2210_16546.hasDerivAt_variationalFunctional_eq_eulerLagrange_integral`,
  `Papers.arxiv_2210_16546.hasDerivAt_variationalFunctional_zero_of_eulerLagrangeEquation`,
  `Papers.arxiv_2210_16546.eulerLagrangeEquation_of_firstVariation_zero`, and
  `Papers.arxiv_2210_16546.eulerLagrangeEquation_iff_selfSimilar_diffusion_ode`: first variation
  of `variationalFunctional`, integration by parts via FTC, bidirectional equivalence between
  stationarity of $J(\xi)$ and the Euler-Lagrange equation `\label{EL}`, and transformation under
  $u'(\xi) = 1 / \xi'(u(\xi))$ to the self-similar diffusion ODE $(a^2 u')' = -\xi u'/2$
  (`main.tex`, lines 178–188).
* `Papers.arxiv_2210_16546.threePhase_existsUnique_solution`,
  `Papers.arxiv_2210_16546.threePhaseBoundaryDegenerate_existsUnique_solution`, and
  `Papers.arxiv_2210_16546.variationalFunctional_strictConvex_benchmark`: concrete intended-domain
  instantiations verifying joint non-vacuity.

## Source correspondence

* `\label{ent1}`, `\label{EL}` (`main.tex`,
  lines 161–188): Remark 1 rescaled entropy, continuous variational functional, strict convexity,
  first variation, Euler-Lagrange equation, and reduction to the self-similar diffusion ODE.

## Formalization notes

* `main.tex`, line 172 (and line 117): the displayed identity
  $\ln(F'(\xi(u)/a(u))\,\xi'(u)) = -\xi(u)^2 / (4 a^2(u)) + \ln \xi'(u)$ omits the additive
  normalization constant $-\ln(2\sqrt{\pi}) \neq 0$ coming from
  $F'(s) = \frac{1}{2\sqrt{\pi}} e^{-s^2 / 4}$. This shifts the raw integral (`main.tex`, line 168)
  relative to `\label{var}` (`main.tex`, line 176) by the $\xi$-independent constant
  $\ln(2\sqrt{\pi}) \int_{u_-}^{u_+} a(u)^2\,du$, leaving minimizers and `\label{EL}` unchanged.
  See `log_deriv_heatError_mul_literal_counterexample`, `log_deriv_heatError_mul_eq`,
  `rawVariationalFunctional_eq_variationalFunctional_add_const`, and
  `Papers/arxiv_2210_16546/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_16546

open MeasureTheory Filter Set Real TauCeti.Real
open scoped Topology BigOperators

/-! ### Remark 1: Rescaled discrete entropy $E_1(\bar\xi)$ (`\label{ent1}`, `main.tex`,
lines 161–165) -/

/-- The additive rescaling constant from Remark 1 (`main.tex`, line 162):
$$\sum_{k : a_k > 0} a_k^2 (u_{k+1} - u_k) \ln\left(\frac{u_{k+1} - u_k}{a_k}\right).$$ -/
def rescaledEntropyConstant {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => a k ≠ 0),
    (a k) ^ 2 * (u k.succ - u k.castSucc) * Real.log ((u k.succ - u k.castSucc) / a k)

/-- The $k$-th summand of the rescaled discrete entropy $E_1(\bar\xi)$ (`\label{ent1}`, `main.tex`,
lines 163–165):
$$E_{1, k}(\bar\xi) = \begin{cases}
  -a_k^2 (u_{k+1} - u_k)
    \ln\left(\dfrac{F(\xi_{k+1}/a_k) - F(\xi_k/a_k)}{(u_{k+1} - u_k)/a_k}\right),
    & a_k > 0, \\
  (u_{k+1} - u_k) \xi_k^2 / 4, & a_k = 0.
\end{cases}$$ -/
def rescaledEntropyTerm {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ)
    (ξ : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  if a k = 0 then
    (u k.succ - u k.castSucc) * (degeneratePhaseCoord ξ k) ^ 2 / 4
  else
    -(a k) ^ 2 * (u k.succ - u k.castSucc) *
      Real.log ((rightPhaseErf a ξ k - leftPhaseErf a ξ k) / ((u k.succ - u k.castSucc) / a k))

/-- The rescaled discrete entropy $E_1(\bar\xi)$ (`\label{ent1}`, `main.tex`, lines 163–165). -/
def rescaledEntropy {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ)
    (ξ : Fin n → ℝ) : ℝ :=
  ∑ k : Fin (n + 1), rescaledEntropyTerm u a ξ k

theorem rescaledEntropy_def {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ)
    (ξ : Fin n → ℝ) :
    rescaledEntropy u a ξ = ∑ k : Fin (n + 1), rescaledEntropyTerm u a ξ k := by rfl

/-- Adding `rescaledEntropyConstant u a` to `degenerateEntropy u a ξ` yields
`rescaledEntropy u a ξ` (`\label{ent1}`, `main.tex`, lines 162–165). -/
theorem rescaledEntropy_eq_degenerateEntropy_add_const {m : ℕ} {u : Fin (m + 3) → ℝ}
    (hu : StrictMono u) {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k)
    {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ degeneratePhaseDomain a) :
    rescaledEntropy u a ξ = degenerateEntropy u a ξ + rescaledEntropyConstant u a := by
  rw [rescaledEntropy_def, degenerateEntropy_def, rescaledEntropyConstant]
  have hsplit1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin (m + 2) => a k ≠ 0) (fun k => rescaledEntropyTerm u a ξ k)).symm
  have hsplit2 := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin (m + 2) => a k ≠ 0) (fun k => degenerateEntropyTerm u a ξ k)).symm
  rw [hsplit1, hsplit2]
  have hdeg :
      ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 2) => ¬a k ≠ 0),
        rescaledEntropyTerm u a ξ k =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 2) => ¬a k ≠ 0),
        degenerateEntropyTerm u a ξ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : a k = 0 := by simpa using (Finset.mem_filter.1 hk).2
    rw [degenerateEntropyTerm_of_eq_zero u a ξ hk0]
    simp [rescaledEntropyTerm, hk0]
  have hnondeg :
      ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 2) => a k ≠ 0),
        rescaledEntropyTerm u a ξ k =
      (∑ k ∈ Finset.univ.filter (fun k : Fin (m + 2) => a k ≠ 0),
        degenerateEntropyTerm u a ξ k) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin (m + 2) => a k ≠ 0),
        (a k) ^ 2 * (u k.succ - u k.castSucc) * Real.log ((u k.succ - u k.castSucc) / a k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkne : a k ≠ 0 := (Finset.mem_filter.1 hk).2
    have hak : 0 < a k := lt_of_le_of_ne (ha k) (Ne.symm hkne)
    have hu' : 0 < u k.succ - u k.castSucc := sub_pos.2 (hu Fin.castSucc_lt_succ)
    have hratio : 0 < (u k.succ - u k.castSucc) / a k := div_pos hu' hak
    have hdiff_pos := phaseErfDiff_pos_of_mem_degeneratePhaseDomain ha hξ hkne
    rw [degenerateEntropyTerm_of_ne_zero u a ξ hkne, phaseEntropyTerm_def]
    simp only [rescaledEntropyTerm, hkne, ↓reduceIte]
    rw [Real.log_div hdiff_pos.ne' hratio.ne']
    ring
  rw [hdeg, hnondeg]
  ring

/-- Since `rescaledEntropy` differs from `degenerateEntropy` by an additive constant on
`degeneratePhaseDomain a`, it has the exact same global minimizers (`main.tex`, lines 162–165). -/
theorem isMinOn_rescaledEntropy_iff {m : ℕ} {u : Fin (m + 3) → ℝ} (hu : StrictMono u)
    {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k)
    {ξ₀ : Fin (m + 1) → ℝ} (hξ₀ : ξ₀ ∈ degeneratePhaseDomain a) :
    IsMinOn (rescaledEntropy u a) (degeneratePhaseDomain a) ξ₀ ↔
      IsMinOn (degenerateEntropy u a) (degeneratePhaseDomain a) ξ₀ := by
  constructor <;> intro hmin ξ hξ
  · have h : rescaledEntropy u a ξ₀ ≤ rescaledEntropy u a ξ := hmin hξ
    change degenerateEntropy u a ξ₀ ≤ degenerateEntropy u a ξ
    rw [rescaledEntropy_eq_degenerateEntropy_add_const hu ha hξ₀,
      rescaledEntropy_eq_degenerateEntropy_add_const hu ha hξ] at h
    linarith
  · have h : degenerateEntropy u a ξ₀ ≤ degenerateEntropy u a ξ := hmin hξ
    change rescaledEntropy u a ξ₀ ≤ rescaledEntropy u a ξ
    rw [rescaledEntropy_eq_degenerateEntropy_add_const hu ha hξ₀,
      rescaledEntropy_eq_degenerateEntropy_add_const hu ha hξ]
    linarith

/-! ### Continuous variational functional $J(\xi)$ (`\label{var}`, `main.tex`, lines 166–178) -/

/-- Chain-rule derivative of $s \mapsto F(\xi(s) / a)$ for $a \neq 0$, yielding the continuum limit
of the discrete increments in `\label{ent1}` (`main.tex`, lines 166–168). -/
theorem hasDerivAt_heatError_comp_div {ξ : ℝ → ℝ} {a u ξ' : ℝ}
    (hξ : HasDerivAt ξ ξ' u) :
    HasDerivAt (fun s : ℝ => heatError (ξ s / a))
      (deriv heatError (ξ u / a) * (ξ' / a)) u := by
  have hF : HasDerivAt heatError (deriv heatError (ξ u / a)) (ξ u / a) :=
    (hasDerivAt_heatError (ξ u / a)).congr_deriv (deriv_heatError _).symm
  exact hF.comp u (hξ.div_const a)

/-- Difference-quotient limit motivating the continuum limit from `\label{ent1}` (`main.tex`,
line 164) to `main.tex`, line 168: for $a > 0$ and differentiable $\xi$ at $u$,
$$\lim_{h \to 0} \frac{F(\xi(u + h) / a) - F(\xi(u) / a)}{h / a} =
  F'(\xi(u) / a)\,\xi'(u).$$ -/
theorem tendsto_heatError_diff_quotient {ξ : ℝ → ℝ} {a u ξ' : ℝ}
    (ha : 0 < a) (hξ : HasDerivAt ξ ξ' u) :
    Tendsto (fun h : ℝ => (heatError (ξ (u + h) / a) - heatError (ξ u / a)) / (h / a))
      (𝓝[≠] 0) (𝓝 (deriv heatError (ξ u / a) * ξ')) := by
  have hderiv := hasDerivAt_heatError_comp_div (a := a) hξ
  have hslope : Tendsto (fun h : ℝ => (heatError (ξ (u + h) / a) - heatError (ξ u / a)) / h)
      (𝓝[≠] 0) (𝓝 (deriv heatError (ξ u / a) * (ξ' / a))) := by
    simpa [slope_def_field, div_eq_inv_mul] using hderiv.tendsto_slope_zero
  have hmul := hslope.const_mul a
  have hval : a * (deriv heatError (ξ u / a) * (ξ' / a)) = deriv heatError (ξ u / a) * ξ' := by
    field_simp [ha.ne']
  rw [hval] at hmul
  refine hmul.congr fun h => ?_
  field_simp [ha.ne']

/-- The normalized logarithmic identity in Remark 1 (`main.tex`, line 172):
for $a \neq 0$ and $\xi' > 0$,
$$\ln(F'(\xi / a)\,\xi') = \ln F'(\xi / a) + \ln \xi' =
  -\frac{\xi^2}{4 a^2} + \ln \xi' - \ln(2\sqrt{\pi}).$$
See `log_deriv_heatError_mul_literal_counterexample` and `README.md` (`## Formalization Notes`)
regarding the additive normalization term $-\ln(2\sqrt{\pi})$. -/
theorem log_deriv_heatError_mul_eq {a : ℝ} (ha : a ≠ 0) (ξ : ℝ) {ξ' : ℝ} (hξ' : 0 < ξ') :
    Real.log (deriv heatError (ξ / a) * ξ') =
      -ξ ^ 2 / (4 * a ^ 2) + Real.log ξ' - Real.log (2 * √π) := by
  have hF' : 0 < deriv heatError (ξ / a) := deriv_heatError_pos (ξ / a)
  have hpi : 0 < 2 * √π := by positivity
  rw [Real.log_mul hF'.ne' hξ'.ne', deriv_heatError, Real.log_mul (one_div_ne_zero hpi.ne')
    (Real.exp_pos _).ne', one_div, Real.log_inv, Real.log_exp]
  have hdiv : -(ξ / a) ^ 2 / 4 = -ξ ^ 2 / (4 * a ^ 2) := by
    rw [div_pow]
    field_simp [ha]
  rw [hdiv]
  ring

/-- Counterexample to the literal unnormalized display
$\ln(F'(\xi / a)\,\xi') = -\xi^2 / (4 a^2) + \ln \xi'$ in `main.tex`, line 172
(`arXiv:2210.16546v1`): at $a = 1$, $\xi = 0$, $\xi' = 1$, the left-hand side equals
$-\ln(2\sqrt{\pi}) < 0$ whereas the right-hand side equals $0$. -/
theorem log_deriv_heatError_mul_literal_counterexample :
    Real.log (deriv heatError ((0 : ℝ) / 1) * 1) ≠
      -(0 : ℝ) ^ 2 / (4 * (1 : ℝ) ^ 2) + Real.log 1 := by
  rw [log_deriv_heatError_mul_eq (a := 1) one_ne_zero 0 zero_lt_one]
  have hpi : (1 : ℝ) < 2 * √π := by
    have h1 : (1 : ℝ) < π := one_lt_two.trans_le Real.two_le_pi
    have h2 : (1 : ℝ) < √π := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one h1
    linarith
  have hlog_pos : 0 < Real.log (2 * √π) := Real.log_pos hpi
  simp only [zero_pow two_ne_zero, neg_zero, zero_div, Real.log_one, zero_add, zero_sub]
  linarith

/-- Multiplying the logarithmic identity (`main.tex`, line 172) by $-a^2$ shows that the raw
nondegenerate integrand $-a^2 \ln(F'(\xi/a)\,\xi')$ simplifies to
$-a^2 \ln \xi' + \xi^2 / 4 + a^2 \ln(2\sqrt{\pi})$. -/
theorem neg_sq_mul_log_deriv_heatError_mul_eq {a ξ ξ' : ℝ} (ha : 0 < a) (hξ' : 0 < ξ') :
    -a ^ 2 * Real.log (deriv heatError (ξ / a) * ξ') =
      -a ^ 2 * Real.log ξ' + ξ ^ 2 / 4 + a ^ 2 * Real.log (2 * √π) := by
  have hne : a ^ 2 ≠ 0 := (sq_pos_of_pos ha).ne'
  rw [log_deriv_heatError_mul_eq ha.ne' ξ hξ']
  have hcancel : -a ^ 2 * (-ξ ^ 2 / (4 * a ^ 2)) = ξ ^ 2 / 4 := by
    field_simp [hne]
  linarith

/-- The simplified pointwise Lagrangian of the variational functional $J(\xi)$ (`\label{var}`,
`main.tex`, line 176):
$$L(a, \xi, \xi') = -a^2 \ln \xi' + \frac{\xi^2}{4}.$$ -/
def variationalLagrangian (aVal xiVal xiDerivVal : ℝ) : ℝ :=
  -aVal ^ 2 * Real.log xiDerivVal + xiVal ^ 2 / 4

theorem variationalLagrangian_def (aVal xiVal xiDerivVal : ℝ) :
    variationalLagrangian aVal xiVal xiDerivVal =
      -aVal ^ 2 * Real.log xiDerivVal + xiVal ^ 2 / 4 := by rfl

/-- When $a = 0$, the unified Lagrangian `variationalLagrangian 0 ξ ξ'` reduces to the degenerate
quadratic integrand $\xi^2 / 4$ (`main.tex`, lines 168 and 176). -/
@[simp]
theorem variationalLagrangian_zero_left (xiVal xiDerivVal : ℝ) :
    variationalLagrangian 0 xiVal xiDerivVal = xiVal ^ 2 / 4 := by
  simp [variationalLagrangian]

/-- The raw continuum limit functional from Remark 1 (`main.tex`, line 168) prior to dropping the
$\xi$-independent normalization constant $\ln(2\sqrt{\pi}) \int_{u_-}^{u_+} a(u)^2\,du$:
$$J_{\mathrm{raw}}(\xi) =
  -\int_{\{a > 0\}} a(u)^2 \ln(F'(\xi(u)/a(u))\,\xi'(u))\,du +
  \int_{\{a = 0\}} \frac{\xi(u)^2}{4}\,du.$$ -/
def rawVariationalFunctional (uMinus uPlus : ℝ) (a ξ : ℝ → ℝ) : ℝ :=
  ∫ u in uMinus..uPlus,
    if a u = 0 then (ξ u) ^ 2 / 4
    else -(a u) ^ 2 * Real.log (deriv heatError (ξ u / a u) * deriv ξ u)

theorem rawVariationalFunctional_def (uMinus uPlus : ℝ) (a ξ : ℝ → ℝ) :
    rawVariationalFunctional uMinus uPlus a ξ =
      ∫ u in uMinus..uPlus,
        if a u = 0 then (ξ u) ^ 2 / 4
        else -(a u) ^ 2 * Real.log (deriv heatError (ξ u / a u) * deriv ξ u) := by
  rfl

/-- The continuous variational functional $J(\xi)$ (`\label{var}`, `main.tex`, line 176):
$$J(\xi) = -\int_{u_-}^{u_+} (a(u))^2 \ln(\xi'(u))\,du +
  \frac{1}{4}\int_{u_-}^{u_+} (\xi(u))^2\,du.$$ -/
def variationalFunctional (uMinus uPlus : ℝ) (a ξ : ℝ → ℝ) : ℝ :=
  (∫ u in uMinus..uPlus, -(a u) ^ 2 * Real.log (deriv ξ u)) +
    (1 / 4 : ℝ) * ∫ u in uMinus..uPlus, (ξ u) ^ 2

theorem variationalFunctional_def (uMinus uPlus : ℝ) (a ξ : ℝ → ℝ) :
    variationalFunctional uMinus uPlus a ξ =
      (∫ u in uMinus..uPlus, -(a u) ^ 2 * Real.log (deriv ξ u)) +
        (1 / 4 : ℝ) * ∫ u in uMinus..uPlus, (ξ u) ^ 2 := by rfl

/-- Representation of `variationalFunctional uMinus uPlus a ξ` as the single interval integral of
`variationalLagrangian (a u) (ξ u) (deriv ξ u)`. -/
theorem variationalFunctional_eq_integral_variationalLagrangian
    {uMinus uPlus : ℝ} {a ξ : ℝ → ℝ}
    (hint1 : IntervalIntegrable (fun u => -(a u) ^ 2 * Real.log (deriv ξ u)) volume uMinus uPlus)
    (hint2 : IntervalIntegrable (fun u => (ξ u) ^ 2) volume uMinus uPlus) :
    variationalFunctional uMinus uPlus a ξ =
      ∫ u in uMinus..uPlus, variationalLagrangian (a u) (ξ u) (deriv ξ u) := by
  rw [variationalFunctional_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hint1 (hint2.const_mul (1 / 4 : ℝ))]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [variationalLagrangian_def]
  ring

/-- Exact integral relation between the raw limit functional (`main.tex`, line 168) and the
simplified variational functional `\label{var}` (`main.tex`, line 176): they differ by the
$\xi$-independent additive constant $\ln(2\sqrt{\pi}) \int_{u_-}^{u_+} (a(u))^2\,du$. -/
theorem rawVariationalFunctional_eq_variationalFunctional_add_const
    {uMinus uPlus : ℝ} (hu : uMinus ≤ uPlus) {a ξ : ℝ → ℝ}
    (ha : ∀ u ∈ Icc uMinus uPlus, 0 ≤ a u)
    (hξ' : ∀ u ∈ Icc uMinus uPlus, 0 < deriv ξ u)
    (hint1 : IntervalIntegrable (fun u => -(a u) ^ 2 * Real.log (deriv ξ u)) volume uMinus uPlus)
    (hint2 : IntervalIntegrable (fun u => (ξ u) ^ 2) volume uMinus uPlus)
    (hint3 : IntervalIntegrable (fun u => (a u) ^ 2) volume uMinus uPlus) :
    rawVariationalFunctional uMinus uPlus a ξ =
      variationalFunctional uMinus uPlus a ξ +
        Real.log (2 * √π) * ∫ u in uMinus..uPlus, (a u) ^ 2 := by
  rw [variationalFunctional_eq_integral_variationalLagrangian hint1 hint2,
    ← intervalIntegral.integral_const_mul]
  have hintL : IntervalIntegrable
      (fun u => variationalLagrangian (a u) (ξ u) (deriv ξ u)) volume uMinus uPlus := by
    have hsum := hint1.add (hint2.const_mul (1 / 4 : ℝ))
    refine hsum.congr fun u _ => ?_
    rw [variationalLagrangian_def]
    ring
  rw [← intervalIntegral.integral_add hintL (hint3.const_mul (Real.log (2 * √π))),
    rawVariationalFunctional_def]
  refine intervalIntegral.integral_congr fun u hu' => ?_
  have hu_icc : u ∈ Icc uMinus uPlus := by rwa [Set.uIcc_of_le hu] at hu'
  split_ifs with ha0
  · rw [variationalLagrangian_def, ha0]
    ring
  · have ha_pos : 0 < a u := lt_of_le_of_ne (ha u hu_icc) (Ne.symm ha0)
    rw [neg_sq_mul_log_deriv_heatError_mul_eq ha_pos (hξ' u hu_icc), variationalLagrangian_def]
    ring

/-! ### Strict convexity of the Lagrangian and variational functional (`main.tex`, line 178) -/

/-- Strict convexity of $y \mapsto -\ln y$ on $(0, +\infty)$. -/
theorem strictConvexOn_neg_log_Ioi :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun y : ℝ => -Real.log y) := by
  have hderiv1 : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun s : ℝ => -Real.log s) (-y⁻¹) y := by
    intro y hy
    exact (Real.hasDerivAt_log (mem_Ioi.1 hy).ne').neg
  have hderiv2 : ∀ y ∈ Ioi (0 : ℝ),
      HasDerivAt (deriv (fun s : ℝ => -Real.log s)) ((y ^ 2)⁻¹) y := by
    intro y hy
    have heq : deriv (fun s : ℝ => -Real.log s) =ᶠ[𝓝 y] fun s : ℝ => -s⁻¹ := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with s hs
      exact (hderiv1 s hs).deriv
    have hinv : HasDerivAt (fun s : ℝ => -s⁻¹) ((y ^ 2)⁻¹) y := by
      have h1 := (hasDerivAt_inv (mem_Ioi.1 hy).ne').neg
      exact h1.congr_deriv (neg_neg _)
    exact hinv.congr_of_eventuallyEq heq
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0) ?_ fun y hy => ?_
  · intro y hy
    exact (hderiv1 y hy).continuousAt.continuousWithinAt
  · change 0 < deriv (deriv (fun s : ℝ => -Real.log s)) y
    rw [(hderiv2 y hy).deriv]
    have hy' : 0 < y := mem_Ioi.1 hy
    positivity

/-- Convexity of the variational Lagrangian `variationalLagrangian aVal` on
$\mathbb{R} \times (0, +\infty)$. -/
theorem convex_variationalLagrangian (aVal : ℝ)
    {x₁ x₂ y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : t₁ + t₂ = 1) :
    variationalLagrangian aVal (t₁ * x₁ + t₂ * x₂) (t₁ * y₁ + t₂ * y₂) ≤
      t₁ * variationalLagrangian aVal x₁ y₁ + t₂ * variationalLagrangian aVal x₂ y₂ := by
  have hlog :
      -Real.log (t₁ * y₁ + t₂ * y₂) ≤ t₁ * (-Real.log y₁) + t₂ * (-Real.log y₂) := by
    have h := strictConvexOn_neg_log_Ioi.convexOn.2 hy₁ hy₂ ht₁ ht₂ ht
    simpa only [smul_eq_mul] using h
  have hlog_scaled :
      aVal ^ 2 * (-Real.log (t₁ * y₁ + t₂ * y₂)) ≤
        aVal ^ 2 * (t₁ * (-Real.log y₁) + t₂ * (-Real.log y₂)) :=
    mul_le_mul_of_nonneg_left hlog (sq_nonneg aVal)
  have hquad :
      (t₁ * x₁ + t₂ * x₂) ^ 2 / 4 ≤ t₁ * (x₁ ^ 2 / 4) + t₂ * (x₂ ^ 2 / 4) := by
    have h := (strictConvexOn_quad_quarter (c := 1) zero_lt_one).convexOn.2 trivial trivial
      ht₁ ht₂ ht (x := x₁) (y := x₂)
    simpa only [one_mul, smul_eq_mul] using h
  simp only [variationalLagrangian_def]
  linarith

/-- Strict convexity of the variational Lagrangian `variationalLagrangian aVal` with respect to
$(\xi, \xi') \in \mathbb{R} \times (0, +\infty)$ whenever $\xi_1 \neq \xi_2$ (`main.tex`,
line 178). -/
theorem strictConvex_variationalLagrangian (aVal : ℝ)
    {x₁ x₂ y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : x₁ ≠ x₂)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (ht : t₁ + t₂ = 1) :
    variationalLagrangian aVal (t₁ * x₁ + t₂ * x₂) (t₁ * y₁ + t₂ * y₂) <
      t₁ * variationalLagrangian aVal x₁ y₁ + t₂ * variationalLagrangian aVal x₂ y₂ := by
  have hlog :
      -Real.log (t₁ * y₁ + t₂ * y₂) ≤ t₁ * (-Real.log y₁) + t₂ * (-Real.log y₂) := by
    have h := strictConvexOn_neg_log_Ioi.convexOn.2 hy₁ hy₂ ht₁.le ht₂.le ht
    simpa only [smul_eq_mul] using h
  have hlog_scaled :
      aVal ^ 2 * (-Real.log (t₁ * y₁ + t₂ * y₂)) ≤
        aVal ^ 2 * (t₁ * (-Real.log y₁) + t₂ * (-Real.log y₂)) :=
    mul_le_mul_of_nonneg_left hlog (sq_nonneg aVal)
  have hquad :
      (t₁ * x₁ + t₂ * x₂) ^ 2 / 4 < t₁ * (x₁ ^ 2 / 4) + t₂ * (x₂ ^ 2 / 4) := by
    have h := (strictConvexOn_quad_quarter (c := 1) zero_lt_one).2 trivial trivial hx ht₁ ht₂ ht
    simpa only [one_mul, smul_eq_mul] using h
  simp only [variationalLagrangian_def]
  linarith

/-- **Strict convexity of the continuous variational functional $J(\xi)$** (`\label{var}`,
`main.tex`, line 178): for $u_- < u_+$, continuous $a$ on $[u_-, u_+]$, and distinct $C^1$
strictly increasing functions $\xi_1, \xi_2$ on $[u_-, u_+]$ ($\xi_1' > 0, \xi_2' > 0$),
$$J(t_1 \xi_1 + t_2 \xi_2) < t_1 J(\xi_1) + t_2 J(\xi_2)$$
for all $t_1, t_2 > 0$ with $t_1 + t_2 = 1$. -/
theorem strictConvex_variationalFunctional {uMinus uPlus : ℝ} (hu : uMinus < uPlus)
    {a ξ₁ ξ₂ : ℝ → ℝ}
    (ha : ContinuousOn a (Icc uMinus uPlus))
    (hξ₁_diff : ∀ u ∈ Icc uMinus uPlus, DifferentiableAt ℝ ξ₁ u)
    (hξ₂_diff : ∀ u ∈ Icc uMinus uPlus, DifferentiableAt ℝ ξ₂ u)
    (hξ₁'_cont : ContinuousOn (deriv ξ₁) (Icc uMinus uPlus))
    (hξ₂'_cont : ContinuousOn (deriv ξ₂) (Icc uMinus uPlus))
    (hξ₁'_pos : ∀ u ∈ Icc uMinus uPlus, 0 < deriv ξ₁ u)
    (hξ₂'_pos : ∀ u ∈ Icc uMinus uPlus, 0 < deriv ξ₂ u)
    (hne : ∃ u ∈ Icc uMinus uPlus, ξ₁ u ≠ ξ₂ u)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (ht : t₁ + t₂ = 1) :
    variationalFunctional uMinus uPlus a (fun u => t₁ * ξ₁ u + t₂ * ξ₂ u) <
      t₁ * variationalFunctional uMinus uPlus a ξ₁ +
        t₂ * variationalFunctional uMinus uPlus a ξ₂ := by
  let ξc : ℝ → ℝ := fun u => t₁ * ξ₁ u + t₂ * ξ₂ u
  have hξ₁_cont : ContinuousOn ξ₁ (Icc uMinus uPlus) :=
    fun u hu' => (hξ₁_diff u hu').continuousAt.continuousWithinAt
  have hξ₂_cont : ContinuousOn ξ₂ (Icc uMinus uPlus) :=
    fun u hu' => (hξ₂_diff u hu').continuousAt.continuousWithinAt
  have hξc_deriv : ∀ u ∈ Icc uMinus uPlus, deriv ξc u = t₁ * deriv ξ₁ u + t₂ * deriv ξ₂ u := by
    intro u hu'
    have h1 := ((hξ₁_diff u hu').hasDerivAt.const_mul t₁).add
      ((hξ₂_diff u hu').hasDerivAt.const_mul t₂)
    exact h1.deriv
  have hξc'_cont : ContinuousOn (deriv ξc) (Icc uMinus uPlus) :=
    ((hξ₁'_cont.const_mul t₁).add (hξ₂'_cont.const_mul t₂)).congr fun u hu' => hξc_deriv u hu'
  have hξc'_pos : ∀ u ∈ Icc uMinus uPlus, 0 < deriv ξc u := by
    intro u hu'
    rw [hξc_deriv u hu']
    exact add_pos (mul_pos ht₁ (hξ₁'_pos u hu')) (mul_pos ht₂ (hξ₂'_pos u hu'))
  have hcont_log : ∀ (f : ℝ → ℝ), ContinuousOn (deriv f) (Icc uMinus uPlus) →
      (∀ u ∈ Icc uMinus uPlus, 0 < deriv f u) →
      ContinuousOn (fun u => -(a u) ^ 2 * Real.log (deriv f u)) (Icc uMinus uPlus) := by
    intro f hf_cont hf_pos
    exact ((ha.pow 2).neg).mul (hf_cont.log fun u hu' => (hf_pos u hu').ne')
  have hcont_L : ∀ (f : ℝ → ℝ), ContinuousOn f (Icc uMinus uPlus) →
      ContinuousOn (deriv f) (Icc uMinus uPlus) →
      (∀ u ∈ Icc uMinus uPlus, 0 < deriv f u) →
      ContinuousOn (fun u => variationalLagrangian (a u) (f u) (deriv f u))
        (Icc uMinus uPlus) := by
    intro f hf hf' hf'pos
    refine ((hcont_log f hf' hf'pos).add ((hf.pow 2).div_const 4)).congr fun u _ => ?_
    rw [variationalLagrangian_def]
    rfl
  have hcont_ξc : ContinuousOn ξc (Icc uMinus uPlus) :=
    (hξ₁_cont.const_mul t₁).add (hξ₂_cont.const_mul t₂)
  have hu_le : uMinus ≤ uPlus := hu.le
  have hint_log1 : IntervalIntegrable (fun u => -(a u) ^ 2 * Real.log (deriv ξ₁ u))
      volume uMinus uPlus :=
    (hcont_log ξ₁ hξ₁'_cont hξ₁'_pos).intervalIntegrable_of_Icc hu_le
  have hint_log2 : IntervalIntegrable (fun u => -(a u) ^ 2 * Real.log (deriv ξ₂ u))
      volume uMinus uPlus :=
    (hcont_log ξ₂ hξ₂'_cont hξ₂'_pos).intervalIntegrable_of_Icc hu_le
  have hint_logc : IntervalIntegrable (fun u => -(a u) ^ 2 * Real.log (deriv ξc u))
      volume uMinus uPlus :=
    (hcont_log ξc hξc'_cont hξc'_pos).intervalIntegrable_of_Icc hu_le
  have hint_sq1 : IntervalIntegrable (fun u => (ξ₁ u) ^ 2) volume uMinus uPlus :=
    (hξ₁_cont.pow 2).intervalIntegrable_of_Icc hu_le
  have hint_sq2 : IntervalIntegrable (fun u => (ξ₂ u) ^ 2) volume uMinus uPlus :=
    (hξ₂_cont.pow 2).intervalIntegrable_of_Icc hu_le
  have hint_sqc : IntervalIntegrable (fun u => (ξc u) ^ 2) volume uMinus uPlus :=
    (hcont_ξc.pow 2).intervalIntegrable_of_Icc hu_le
  change variationalFunctional uMinus uPlus a ξc <
    t₁ * variationalFunctional uMinus uPlus a ξ₁ + t₂ * variationalFunctional uMinus uPlus a ξ₂
  rw [variationalFunctional_eq_integral_variationalLagrangian hint_logc hint_sqc,
    variationalFunctional_eq_integral_variationalLagrangian hint_log1 hint_sq1,
    variationalFunctional_eq_integral_variationalLagrangian hint_log2 hint_sq2,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  have hL1_cont := hcont_L ξ₁ hξ₁_cont hξ₁'_cont hξ₁'_pos
  have hL2_cont := hcont_L ξ₂ hξ₂_cont hξ₂'_cont hξ₂'_pos
  have hLc_cont := hcont_L ξc hcont_ξc hξc'_cont hξc'_pos
  rw [← intervalIntegral.integral_add
    ((hL1_cont.const_mul t₁).intervalIntegrable_of_Icc hu_le)
    ((hL2_cont.const_mul t₂).intervalIntegrable_of_Icc hu_le)]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hu
    hLc_cont ((hL1_cont.const_mul t₁).add (hL2_cont.const_mul t₂)) ?_ ?_
  · intro u hu'
    have hu_icc : u ∈ Icc uMinus uPlus := ⟨hu'.1.le, hu'.2⟩
    rw [hξc_deriv u hu_icc]
    exact convex_variationalLagrangian (a u) (hξ₁'_pos u hu_icc) (hξ₂'_pos u hu_icc)
      ht₁.le ht₂.le ht
  · rcases hne with ⟨u₀, hu₀, hne₀⟩
    refine ⟨u₀, hu₀, ?_⟩
    rw [hξc_deriv u₀ hu₀]
    exact strictConvex_variationalLagrangian (a u₀) (hξ₁'_pos u₀ hu₀) (hξ₂'_pos u₀ hu₀)
      hne₀ ht₁ ht₂ ht

/-! ### First variation, Euler-Lagrange equation, and self-similar ODE
(`main.tex`, lines 178–188) -/

/-- Directional derivative of the pointwise Lagrangian
$\varepsilon \mapsto L(a, \xi + \varepsilon \eta, \xi' + \varepsilon \eta')$ at $\varepsilon = 0$:
$$\frac{d}{d\varepsilon}\Big|_{\varepsilon = 0}
  \left(-a^2 \ln(\xi' + \varepsilon \eta') + \frac{(\xi + \varepsilon \eta)^2}{4}\right) =
  -\frac{a^2}{\xi'}\,\eta' + \frac{\xi}{2}\,\eta.$$ -/
theorem hasDerivAt_variationalLagrangian_perturbation (aVal x y h h' : ℝ) (hy : 0 < y) :
    HasDerivAt
      (fun ε : ℝ => variationalLagrangian aVal (x + ε * h) (y + ε * h'))
      (-(aVal ^ 2 / y) * h' + (x / 2) * h) 0 := by
  have hlin1 : HasDerivAt (fun ε : ℝ => y + ε * h') h' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h').const_add y
  have hy0 : y + (0 : ℝ) * h' ≠ 0 := by
    simpa using hy.ne'
  have hlog : HasDerivAt (fun ε : ℝ => Real.log (y + ε * h')) (h' / y) 0 := by
    have h := hlin1.log hy0
    simpa using h
  have hterm1 : HasDerivAt (fun ε : ℝ => -aVal ^ 2 * Real.log (y + ε * h'))
      (-(aVal ^ 2 / y) * h') 0 := by
    refine (hlog.const_mul (-aVal ^ 2)).congr_deriv ?_
    ring
  have hlin2 : HasDerivAt (fun ε : ℝ => x + ε * h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h).const_add x
  have hpow : HasDerivAt (fun s : ℝ => s ^ 2 / 4) (x / 2) (x + (0 : ℝ) * h) := by
    have hp := ((hasDerivAt_pow 2 (x + (0 : ℝ) * h)).div_const (4 : ℝ))
    refine hp.congr_deriv ?_
    ring
  have hcomp := hpow.comp (0 : ℝ) hlin2
  have hterm2 : HasDerivAt (fun ε : ℝ => (x + ε * h) ^ 2 / 4) ((x / 2) * h) 0 := hcomp
  exact hterm1.add hterm2

/-- Integration-by-parts decomposition of the first-variation integrand (`main.tex`,
lines 178–181):
$$-\frac{a(u)^2}{\xi'(u)}\,\eta'(u) + \frac{\xi(u)}{2}\,\eta(u) =
  \left(\frac{\xi(u)}{2} + \left(\frac{a(u)^2}{\xi'(u)}\right)'\right)\eta(u) -
  \left(\frac{a(u)^2}{\xi'(u)}\,\eta(u)\right)'.$$ -/
theorem firstVariation_integrand_eq_eulerLagrange_sub_totalDeriv
    {q η : ℝ → ℝ} {u x q' η' : ℝ}
    (hq : HasDerivAt q q' u) (hη : HasDerivAt η η' u) :
    -q u * η' + (x / 2) * η u =
      (x / 2 + q') * η u - deriv (fun s => q s * η s) u := by
  have hprod : deriv (fun s => q s * η s) u = q' * η u + q u * η' :=
    (hq.mul hη).deriv
  rw [hprod]
  ring

/-- The Euler-Lagrange equation (`\label{EL}`, `main.tex`, line 180) for the variational
functional $J(\xi)$:
$$\frac{\xi(u)}{2} + \left(\frac{(a(u))^2}{\xi'(u)}\right)' = 0.$$ -/
def eulerLagrangeEquation (a ξ : ℝ → ℝ) (u : ℝ) : Prop :=
  ξ u / 2 + deriv (fun s => (a s) ^ 2 / deriv ξ s) u = 0

theorem eulerLagrangeEquation_def (a ξ : ℝ → ℝ) (u : ℝ) :
    eulerLagrangeEquation a ξ u ↔
      ξ u / 2 + deriv (fun s => (a s) ^ 2 / deriv ξ s) u = 0 := Iff.rfl

/-- Along a solution of `eulerLagrangeEquation a ξ u`, the first-variation integrand of $J(\xi)$
in direction $\eta$ reduces to the exact total derivative $-\frac{d}{du}((a(u)^2/\xi'(u))\eta(u))$
(`main.tex`, lines 178–181). -/
theorem firstVariation_integrand_eq_neg_totalDeriv_of_eulerLagrangeEquation
    {a ξ η : ℝ → ℝ} {u : ℝ}
    (hq : DifferentiableAt ℝ (fun s => (a s) ^ 2 / deriv ξ s) u)
    (hη : DifferentiableAt ℝ η u)
    (hEL : eulerLagrangeEquation a ξ u) :
    -((a u) ^ 2 / deriv ξ u) * deriv η u + (ξ u / 2) * η u =
      -deriv (fun s => ((a s) ^ 2 / deriv ξ s) * η s) u := by
  have hdecomp := firstVariation_integrand_eq_eulerLagrange_sub_totalDeriv
    (x := ξ u) hq.hasDerivAt hη.hasDerivAt
  rw [eulerLagrangeEquation_def] at hEL
  rw [hdecomp, hEL, zero_mul, zero_sub]

/-- Quadratic remainder bound $|\ln(1 + z) - z| \le 2 z^2$ for $|z| \le 1 / 2$. -/
private theorem abs_log_one_add_sub_le {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |Real.log (1 + z) - z| ≤ 2 * z ^ 2 := by
  have hbounds := abs_le.1 hz
  have hpos : 0 < 1 + z := by linarith
  have hhalf : (1 / 2 : ℝ) ≤ 1 + z := by linarith
  have hupper : Real.log (1 + z) - z ≤ 0 := by
    have h1 := Real.log_le_sub_one_of_pos hpos
    linarith
  have hlower : -(2 * z ^ 2) ≤ Real.log (1 + z) - z := by
    have h1 := Real.one_sub_inv_le_log_of_pos hpos
    have hdiff : z - (1 - (1 + z)⁻¹) = z ^ 2 / (1 + z) := by
      field_simp [hpos.ne']
      ring
    have hle : z ^ 2 / (1 + z) ≤ 2 * z ^ 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith [sq_nonneg z]
    linarith
  exact abs_le.2 ⟨hlower, hupper.trans (by positivity)⟩

/-- **First variation of `variationalFunctional`** (`\label{var}`, `main.tex`, lines 176–181):
for $u_- \le u_+$, continuous $a$ on $[u_-, u_+]$, and $C^1$ functions $\xi, \eta$ on $[u_-, u_+]$
with $\xi' > 0$,
$$\frac{d}{d\varepsilon}\Big|_{\varepsilon = 0} J(\xi + \varepsilon \eta) =
  \int_{u_-}^{u_+} \left(-\frac{(a(u))^2}{\xi'(u)}\,\eta'(u) +
    \frac{\xi(u)}{2}\,\eta(u)\right)\,du.$$ -/
theorem hasDerivAt_variationalFunctional_perturbation
    {uMinus uPlus : ℝ} (hu : uMinus ≤ uPlus)
    {a ξ η : ℝ → ℝ}
    (ha : ContinuousOn a (Icc uMinus uPlus))
    (hξ_diff : ∀ u ∈ Icc uMinus uPlus, DifferentiableAt ℝ ξ u)
    (hξ'_cont : ContinuousOn (deriv ξ) (Icc uMinus uPlus))
    (hξ'_pos : ∀ u ∈ Icc uMinus uPlus, 0 < deriv ξ u)
    (hη_diff : ∀ u ∈ Icc uMinus uPlus, DifferentiableAt ℝ η u)
    (hη'_cont : ContinuousOn (deriv η) (Icc uMinus uPlus)) :
    HasDerivAt (fun ε : ℝ => variationalFunctional uMinus uPlus a (fun u => ξ u + ε * η u))
      (∫ u in uMinus..uPlus,
        -((a u) ^ 2 / deriv ξ u) * deriv η u + (ξ u / 2) * η u) 0 := by
  have hξ_cont : ContinuousOn ξ (Icc uMinus uPlus) :=
    fun u hu' => (hξ_diff u hu').continuousAt.continuousWithinAt
  have hη_cont : ContinuousOn η (Icc uMinus uPlus) :=
    fun u hu' => (hη_diff u hu').continuousAt.continuousWithinAt
  have hIcc_ne : (Icc uMinus uPlus).Nonempty := ⟨uMinus, le_rfl, hu⟩
  -- Part 1: exact derivative of the quadratic term (1/4) ∫ (ξ + ε η)²
  have hint_ξ2 : IntervalIntegrable (fun u => (ξ u) ^ 2) volume uMinus uPlus :=
    (hξ_cont.pow 2).intervalIntegrable_of_Icc hu
  have hint_ξη : IntervalIntegrable (fun u => ξ u * η u) volume uMinus uPlus :=
    (hξ_cont.mul hη_cont).intervalIntegrable_of_Icc hu
  have hint_η2 : IntervalIntegrable (fun u => (η u) ^ 2) volume uMinus uPlus :=
    (hη_cont.pow 2).intervalIntegrable_of_Icc hu
  have hquad_eq :
      (fun ε : ℝ => (1 / 4 : ℝ) * ∫ u in uMinus..uPlus, (ξ u + ε * η u) ^ 2) =
        fun ε : ℝ =>
          (1 / 4 : ℝ) * ((∫ u in uMinus..uPlus, (ξ u) ^ 2) +
            2 * ε * (∫ u in uMinus..uPlus, ξ u * η u) +
            ε ^ 2 * (∫ u in uMinus..uPlus, (η u) ^ 2)) := by
    ext ε
    congr 1
    have hpt : ∀ u, (ξ u + ε * η u) ^ 2 =
        (ξ u) ^ 2 + (2 * ε) * (ξ u * η u) + ε ^ 2 * (η u) ^ 2 := fun u => by ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_add
      (hint_ξ2.add (hint_ξη.const_mul (2 * ε))) (hint_η2.const_mul (ε ^ 2)),
      intervalIntegral.integral_add hint_ξ2 (hint_ξη.const_mul (2 * ε)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hquad_deriv :
      HasDerivAt (fun ε : ℝ => (1 / 4 : ℝ) * ∫ u in uMinus..uPlus, (ξ u + ε * η u) ^ 2)
        (∫ u in uMinus..uPlus, (ξ u / 2) * η u) 0 := by
    rw [hquad_eq]
    have h1 : HasDerivAt (fun ε : ℝ => 2 * ε * (∫ u in uMinus..uPlus, ξ u * η u))
        (2 * (∫ u in uMinus..uPlus, ξ u * η u)) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).mul_const
        (∫ u in uMinus..uPlus, ξ u * η u)
      simpa using h
    have h2 : HasDerivAt (fun ε : ℝ => ε ^ 2 * (∫ u in uMinus..uPlus, (η u) ^ 2)) 0 0 := by
      have h := (hasDerivAt_pow 2 (0 : ℝ)).mul_const (∫ u in uMinus..uPlus, (η u) ^ 2)
      simpa using h
    have h3 := ((h1.const_add (∫ u in uMinus..uPlus, (ξ u) ^ 2)).add h2).const_mul (1 / 4 : ℝ)
    refine h3.congr_deriv ?_
    have hfactor : (∫ u in uMinus..uPlus, (ξ u / 2) * η u) =
        (1 / 2 : ℝ) * ∫ u in uMinus..uPlus, ξ u * η u := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      ring
    rw [hfactor]
    ring
  -- Part 2: derivative of the logarithmic term ∫ -(a u)² log(ξ'(u) + ε η'(u))
  obtain ⟨u_min, hu_min_mem, hu_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hξ'_cont
  obtain ⟨u_max, _, hu_max⟩ :=
    isCompact_Icc.exists_isMaxOn hIcc_ne (continuous_abs.comp_continuousOn hη'_cont)
  obtain ⟨u_a, _, hu_a⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne (ha.pow 2)
  let m : ℝ := deriv ξ u_min
  let M : ℝ := |deriv η u_max|
  let A : ℝ := (a u_a) ^ 2
  have hm_pos : 0 < m := hξ'_pos u_min hu_min_mem
  have hM_nonneg : 0 ≤ M := abs_nonneg _
  have hA_nonneg : 0 ≤ A := sq_nonneg _
  let δ : ℝ := m / (2 * (M + 1))
  have hδ_pos : 0 < δ := by positivity
  let L_log : ℝ := ∫ u in uMinus..uPlus, -((a u) ^ 2 / deriv ξ u) * deriv η u
  let g : ℝ → ℝ := fun ε =>
    ∫ u in uMinus..uPlus, -(a u) ^ 2 * Real.log (deriv (fun s => ξ s + ε * η s) u)
  have hg0 : g 0 = ∫ u in uMinus..uPlus, -(a u) ^ 2 * Real.log (deriv ξ u) := by
    dsimp only [g]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp
  have hlog_deriv : HasDerivAt g L_log 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hC_nonneg : 0 ≤ A * (2 * (M / m) ^ 2) * |uPlus - uMinus| := by positivity
    have hbound : ∀ ε : ℝ, ε ≠ 0 → |ε| ≤ δ →
        ‖ε⁻¹ • (g (0 + ε) - g 0) - L_log‖ ≤ (A * (2 * (M / m) ^ 2) * |uPlus - uMinus|) * |ε| := by
      intro ε hε_ne hε_le
      have hderiv_pert : ∀ u ∈ Icc uMinus uPlus,
          deriv (fun s => ξ s + ε * η s) u = deriv ξ u + ε * deriv η u := by
        intro u hu'
        exact ((hξ_diff u hu').hasDerivAt.add ((hη_diff u hu').hasDerivAt.const_mul ε)).deriv
      have hz_bound : ∀ u ∈ Icc uMinus uPlus, |ε * deriv η u / deriv ξ u| ≤ 1 / 2 := by
        intro u hu'
        have hm_u : m ≤ deriv ξ u := hu_min hu'
        have hM_u : |deriv η u| ≤ M := hu_max hu'
        have hξu_pos : 0 < deriv ξ u := hξ'_pos u hu'
        rw [abs_div, abs_mul, abs_of_pos hξu_pos, div_le_iff₀ hξu_pos]
        have h1 : |ε| * |deriv η u| ≤ δ * M :=
          mul_le_mul hε_le hM_u (abs_nonneg _) hδ_pos.le
        have h2 : δ * M ≤ m / 2 := by
          dsimp only [δ]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
        linarith
      have hpert_pos : ∀ u ∈ Icc uMinus uPlus, 0 < deriv ξ u + ε * deriv η u := by
        intro u hu'
        have hξu_pos : 0 < deriv ξ u := hξ'_pos u hu'
        have hz := (abs_le.1 (hz_bound u hu')).1
        have hmul := (le_div_iff₀ hξu_pos).1 hz
        linarith
      have hint_gε : IntervalIntegrable
          (fun u => -(a u) ^ 2 * Real.log (deriv (fun s => ξ s + ε * η s) u))
          volume uMinus uPlus := by
        have hcont_pert : ContinuousOn (deriv (fun s => ξ s + ε * η s)) (Icc uMinus uPlus) :=
          (hξ'_cont.add (hη'_cont.const_mul ε)).congr fun u hu' => hderiv_pert u hu'
        have hcont : ContinuousOn
            (fun u => -(a u) ^ 2 * Real.log (deriv (fun s => ξ s + ε * η s) u))
            (Icc uMinus uPlus) :=
          ((ha.pow 2).neg).mul (hcont_pert.log fun u hu' => by
            rw [hderiv_pert u hu']; exact (hpert_pos u hu').ne')
        exact hcont.intervalIntegrable_of_Icc hu
      have hint_g0 : IntervalIntegrable
          (fun u => -(a u) ^ 2 * Real.log (deriv ξ u)) volume uMinus uPlus :=
        (((ha.pow 2).neg).mul
          (hξ'_cont.log fun u hu' => (hξ'_pos u hu').ne')).intervalIntegrable_of_Icc hu
      have hint_L : IntervalIntegrable
          (fun u => -((a u) ^ 2 / deriv ξ u) * deriv η u) volume uMinus uPlus :=
        ((((ha.pow 2).div hξ'_cont fun u hu' => (hξ'_pos u hu').ne').neg).mul
          hη'_cont).intervalIntegrable_of_Icc hu
      have hdiff_eq :
          ε⁻¹ • (g (0 + ε) - g 0) - L_log =
            ∫ u in uMinus..uPlus,
              ε⁻¹ * (-(a u) ^ 2 * Real.log (deriv (fun s => ξ s + ε * η s) u) -
                -(a u) ^ 2 * Real.log (deriv ξ u)) -
                -((a u) ^ 2 / deriv ξ u) * deriv η u := by
        simp only [zero_add, smul_eq_mul, g, hg0, L_log]
        rw [← intervalIntegral.integral_sub hint_gε hint_g0,
          ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub ((hint_gε.sub hint_g0).const_mul ε⁻¹) hint_L]
      rw [hdiff_eq]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := A * (2 * (M / m) ^ 2) * |ε|) (a := uMinus) (b := uPlus)
        (f := fun u =>
          ε⁻¹ * (-(a u) ^ 2 * Real.log (deriv (fun s => ξ s + ε * η s) u) -
            -(a u) ^ 2 * Real.log (deriv ξ u)) -
            -((a u) ^ 2 / deriv ξ u) * deriv η u) ?_
      · calc
          ‖∫ u in uMinus..uPlus,
              ε⁻¹ * (-(a u) ^ 2 * Real.log (deriv (fun s => ξ s + ε * η s) u) -
                -(a u) ^ 2 * Real.log (deriv ξ u)) -
                -((a u) ^ 2 / deriv ξ u) * deriv η u‖
              ≤ A * (2 * (M / m) ^ 2) * |ε| * |uPlus - uMinus| := hnorm
          _ = (A * (2 * (M / m) ^ 2) * |uPlus - uMinus|) * |ε| := by ring
      · intro u hu'
        have hu_icc : u ∈ Icc uMinus uPlus :=
          ⟨(Set.uIoc_of_le hu ▸ hu').1.le, (Set.uIoc_of_le hu ▸ hu').2⟩
        have hξu_pos : 0 < deriv ξ u := hξ'_pos u hu_icc
        let z : ℝ := ε * deriv η u / deriv ξ u
        have hlog_eq : Real.log (deriv (fun s => ξ s + ε * η s) u) - Real.log (deriv ξ u) =
            Real.log (1 + z) := by
          rw [hderiv_pert u hu_icc, ← Real.log_div (hpert_pos u hu_icc).ne' hξu_pos.ne']
          congr 1
          dsimp only [z]
          field_simp [hξu_pos.ne']
        have hsimp :
            ε⁻¹ * (-(a u) ^ 2 * Real.log (deriv (fun s => ξ s + ε * η s) u) -
              -(a u) ^ 2 * Real.log (deriv ξ u)) -
              -((a u) ^ 2 / deriv ξ u) * deriv η u =
              -(a u) ^ 2 * ε⁻¹ * (Real.log (1 + z) - z) := by
          have h1 : -(a u) ^ 2 * Real.log (deriv (fun s => ξ s + ε * η s) u) -
              -(a u) ^ 2 * Real.log (deriv ξ u) = -(a u) ^ 2 * Real.log (1 + z) := by
            rw [← hlog_eq]; ring
          rw [h1]
          dsimp only [z]
          field_simp [hε_ne, hξu_pos.ne']
          ring
        rw [hsimp, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (a u)),
          abs_inv]
        have hrem := abs_log_one_add_sub_le (hz_bound u hu_icc)
        have hz_le : |z| ≤ |ε| * (M / m) := by
          dsimp only [z]
          rw [abs_div, abs_mul, abs_of_pos hξu_pos]
          have hM_u : |deriv η u| ≤ M := hu_max hu_icc
          have hm_u : m ≤ deriv ξ u := hu_min hu_icc
          have hdiv_le : |deriv η u| / deriv ξ u ≤ M / m :=
            div_le_div₀ hM_nonneg hM_u hm_pos hm_u
          calc
            |ε| * |deriv η u| / deriv ξ u = |ε| * (|deriv η u| / deriv ξ u) := by ring
            _ ≤ |ε| * (M / m) := mul_le_mul_of_nonneg_left hdiv_le (abs_nonneg ε)
        have hrem2 : |Real.log (1 + z) - z| ≤ 2 * (|ε| ^ 2 * (M / m) ^ 2) := by
          have hsq : z ^ 2 ≤ (|ε| * (M / m)) ^ 2 := by
            rw [← sq_abs z]
            exact pow_le_pow_left₀ (abs_nonneg z) hz_le 2
          calc
            |Real.log (1 + z) - z| ≤ 2 * z ^ 2 := hrem
            _ ≤ 2 * (|ε| * (M / m)) ^ 2 := by linarith
            _ = 2 * (|ε| ^ 2 * (M / m) ^ 2) := by ring
        have hA_u : (a u) ^ 2 ≤ A := hu_a hu_icc
        have hstep1 : (a u) ^ 2 * |ε|⁻¹ * |Real.log (1 + z) - z| ≤
            (a u) ^ 2 * |ε|⁻¹ * (2 * (|ε| ^ 2 * (M / m) ^ 2)) :=
          mul_le_mul_of_nonneg_left hrem2 (by positivity)
        have hstep2 : (a u) ^ 2 * |ε|⁻¹ * (2 * (|ε| ^ 2 * (M / m) ^ 2)) =
            (a u) ^ 2 * (2 * (M / m) ^ 2) * |ε| := by
          have hε_abs_ne : |ε| ≠ 0 := abs_ne_zero.2 hε_ne
          field_simp [hε_abs_ne]
        calc
          (a u) ^ 2 * |ε|⁻¹ * |Real.log (1 + z) - z|
              ≤ (a u) ^ 2 * (2 * (M / m) ^ 2) * |ε| := hstep2 ▸ hstep1
          _ ≤ A * (2 * (M / m) ^ 2) * |ε| := by
              have hnn : 0 ≤ 2 * (M / m) ^ 2 * |ε| := by positivity
              have h := mul_le_mul_of_nonneg_right hA_u hnn
              linarith
    have hzero_lim : Tendsto (fun ε : ℝ => (A * (2 * (M / m) ^ 2) * |uPlus - uMinus|) * |ε|)
        (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ => (A * (2 * (M / m) ^ 2) * |uPlus - uMinus|) * |ε|)
          (𝓝 0) (𝓝 ((A * (2 * (M / m) ^ 2) * |uPlus - uMinus|) * |(0 : ℝ)|)) :=
        (continuous_const.mul continuous_abs).continuousAt.tendsto
      simp only [abs_zero, mul_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hzero_lim |> tendsto_sub_nhds_zero_iff.1
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos)] with ε hε_ne hε_ball
    exact hbound ε hε_ne (le_of_lt (by simpa [Real.dist_eq] using hε_ball))
  -- Combine logarithmic and quadratic parts
  have hsum := hlog_deriv.add hquad_deriv
  have hint_L1 : IntervalIntegrable
      (fun u => -((a u) ^ 2 / deriv ξ u) * deriv η u) volume uMinus uPlus :=
    ((((ha.pow 2).div hξ'_cont fun u hu' => (hξ'_pos u hu').ne').neg).mul
      hη'_cont).intervalIntegrable_of_Icc hu
  have hint_L2 : IntervalIntegrable (fun u => (ξ u / 2) * η u) volume uMinus uPlus :=
    ((hξ_cont.div_const 2).mul hη_cont).intervalIntegrable_of_Icc hu
  have hfn_eq :
      (fun ε : ℝ => variationalFunctional uMinus uPlus a (fun u => ξ u + ε * η u)) =
        g + fun ε : ℝ => (1 / 4 : ℝ) * ∫ u in uMinus..uPlus, (ξ u + ε * η u) ^ 2 := by
    ext ε
    rfl
  rw [hfn_eq]
  exact hsum.congr_deriv (intervalIntegral.integral_add hint_L1 hint_L2).symm

/-- **Integrated first variation via FTC** (`\label{EL}`, `main.tex`, lines 178–181): for any $C^1$
perturbation $\eta$ vanishing at the endpoints $\eta(u_-) = \eta(u_+) = 0$, integration by parts
reduces the first variation of `variationalFunctional` to
$$\frac{d}{d\varepsilon}\Big|_{\varepsilon = 0} J(\xi + \varepsilon \eta) =
  \int_{u_-}^{u_+} \left(\frac{\xi(u)}{2} + \left(\frac{(a(u))^2}{\xi'(u)}\right)'\right)
    \eta(u)\,du.$$ -/
theorem hasDerivAt_variationalFunctional_eq_eulerLagrange_integral
    {uMinus uPlus : ℝ} (hu : uMinus ≤ uPlus)
    {a ξ η : ℝ → ℝ}
    (ha : ContinuousOn a (Icc uMinus uPlus))
    (hξ_diff : ∀ u ∈ Icc uMinus uPlus, DifferentiableAt ℝ ξ u)
    (hξ'_cont : ContinuousOn (deriv ξ) (Icc uMinus uPlus))
    (hξ'_pos : ∀ u ∈ Icc uMinus uPlus, 0 < deriv ξ u)
    (hq_diff : ∀ u ∈ Icc uMinus uPlus, DifferentiableAt ℝ (fun s => (a s) ^ 2 / deriv ξ s) u)
    (hq'_cont : ContinuousOn (deriv (fun s => (a s) ^ 2 / deriv ξ s)) (Icc uMinus uPlus))
    (hη_diff : ∀ u ∈ Icc uMinus uPlus, DifferentiableAt ℝ η u)
    (hη'_cont : ContinuousOn (deriv η) (Icc uMinus uPlus))
    (hη_left : η uMinus = 0) (hη_right : η uPlus = 0) :
    HasDerivAt (fun ε : ℝ => variationalFunctional uMinus uPlus a (fun u => ξ u + ε * η u))
      (∫ u in uMinus..uPlus,
        (ξ u / 2 + deriv (fun s => (a s) ^ 2 / deriv ξ s) u) * η u) 0 := by
  have hbase := hasDerivAt_variationalFunctional_perturbation hu ha hξ_diff hξ'_cont hξ'_pos
    hη_diff hη'_cont
  refine hbase.congr_deriv ?_
  let q : ℝ → ℝ := fun s => (a s) ^ 2 / deriv ξ s
  have hξ_cont : ContinuousOn ξ (Icc uMinus uPlus) :=
    fun u hu' => (hξ_diff u hu').continuousAt.continuousWithinAt
  have hη_cont : ContinuousOn η (Icc uMinus uPlus) :=
    fun u hu' => (hη_diff u hu').continuousAt.continuousWithinAt
  have hq_cont : ContinuousOn q (Icc uMinus uPlus) :=
    fun u hu' => (hq_diff u hu').continuousAt.continuousWithinAt
  have hprod_deriv : ∀ u ∈ Icc uMinus uPlus,
      deriv (fun s => q s * η s) u = deriv q u * η u + q u * deriv η u := fun u hu' =>
    ((hq_diff u hu').hasDerivAt.mul (hη_diff u hu').hasDerivAt).deriv
  have hint_EL : IntervalIntegrable (fun u => (ξ u / 2 + deriv q u) * η u) volume uMinus uPlus :=
    (((hξ_cont.div_const 2).add hq'_cont).mul hη_cont).intervalIntegrable_of_Icc hu
  have hint_tot : IntervalIntegrable (fun u => deriv (fun s => q s * η s) u)
      volume uMinus uPlus := by
    have hcont : ContinuousOn (fun u => deriv (fun s => q s * η s) u) (Icc uMinus uPlus) :=
      ((hq'_cont.mul hη_cont).add (hq_cont.mul hη'_cont)).congr fun u hu' => hprod_deriv u hu'
    exact hcont.intervalIntegrable_of_Icc hu
  have hftc : ∫ u in uMinus..uPlus, deriv (fun s => q s * η s) u = 0 := by
    have h := intervalIntegral.integral_deriv_eq_sub (f := fun s => q s * η s)
      (a := uMinus) (b := uPlus)
      (fun u hu' =>
        ((hq_diff u (by rwa [Set.uIcc_of_le hu] at hu')).hasDerivAt.mul
          (hη_diff u (by rwa [Set.uIcc_of_le hu] at hu')).hasDerivAt).differentiableAt)
      hint_tot
    rw [h]
    simp [hη_left, hη_right]
  have hcongr :
      (∫ u in uMinus..uPlus, -((a u) ^ 2 / deriv ξ u) * deriv η u + (ξ u / 2) * η u) =
        ∫ u in uMinus..uPlus,
          ((ξ u / 2 + deriv q u) * η u - deriv (fun s => q s * η s) u) := by
    refine intervalIntegral.integral_congr fun u hu' => ?_
    have hu_icc : u ∈ Icc uMinus uPlus := by rwa [Set.uIcc_of_le hu] at hu'
    exact firstVariation_integrand_eq_eulerLagrange_sub_totalDeriv
      (x := ξ u) (hq_diff u hu_icc).hasDerivAt (hη_diff u hu_icc).hasDerivAt
  rw [hcongr, intervalIntegral.integral_sub hint_EL hint_tot, hftc, sub_zero]

/-- **Sufficiency of the Euler-Lagrange equation `\label{EL}`** (`main.tex`, lines 178–181): if
$\xi$ satisfies `eulerLagrangeEquation a ξ u` on $[u_-, u_+]$, then the first variation of
`variationalFunctional uMinus uPlus a` at $\xi$ vanishes for every $C^1$ perturbation $\eta$ with
$\eta(u_-) = \eta(u_+) = 0$. -/
theorem hasDerivAt_variationalFunctional_zero_of_eulerLagrangeEquation
    {uMinus uPlus : ℝ} (hu : uMinus ≤ uPlus)
    {a ξ η : ℝ → ℝ}
    (ha : ContinuousOn a (Icc uMinus uPlus))
    (hξ_diff : ∀ u ∈ Icc uMinus uPlus, DifferentiableAt ℝ ξ u)
    (hξ'_cont : ContinuousOn (deriv ξ) (Icc uMinus uPlus))
    (hξ'_pos : ∀ u ∈ Icc uMinus uPlus, 0 < deriv ξ u)
    (hq_diff : ∀ u ∈ Icc uMinus uPlus, DifferentiableAt ℝ (fun s => (a s) ^ 2 / deriv ξ s) u)
    (hq'_cont : ContinuousOn (deriv (fun s => (a s) ^ 2 / deriv ξ s)) (Icc uMinus uPlus))
    (hη_diff : ∀ u ∈ Icc uMinus uPlus, DifferentiableAt ℝ η u)
    (hη'_cont : ContinuousOn (deriv η) (Icc uMinus uPlus))
    (hη_left : η uMinus = 0) (hη_right : η uPlus = 0)
    (hEL : ∀ u ∈ Icc uMinus uPlus, eulerLagrangeEquation a ξ u) :
    HasDerivAt
      (fun ε : ℝ => variationalFunctional uMinus uPlus a (fun u => ξ u + ε * η u)) 0 0 := by
  have h := hasDerivAt_variationalFunctional_eq_eulerLagrange_integral hu ha hξ_diff hξ'_cont
    hξ'_pos hq_diff hq'_cont hη_diff hη'_cont hη_left hη_right
  refine h.congr_deriv ?_
  have hzero :
      (∫ u in uMinus..uPlus,
        (ξ u / 2 + deriv (fun s => (a s) ^ 2 / deriv ξ s) u) * η u) =
      ∫ _ in uMinus..uPlus, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu' => ?_
    have hu_icc : u ∈ Icc uMinus uPlus := by rwa [Set.uIcc_of_le hu] at hu'
    rw [(eulerLagrangeEquation_def a ξ u).1 (hEL u hu_icc), zero_mul]
  rw [hzero, intervalIntegral.integral_zero]

/-- Explicit $C^1$ polynomial bump function supported in $(u_0 - \delta, u_0 + \delta)$. -/
private def c1Bump (u₀ δ x : ℝ) : ℝ :=
  if |x - u₀| < δ then (δ ^ 2 - (x - u₀) ^ 2) ^ 2 else 0

private def c1BumpDeriv (u₀ δ x : ℝ) : ℝ :=
  if |x - u₀| < δ then -4 * (x - u₀) * (δ ^ 2 - (x - u₀) ^ 2) else 0

private theorem hasDerivAt_c1Bump (u₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (c1Bump u₀ δ) (c1BumpDeriv u₀ δ x) x := by
  rcases lt_trichotomy |x - u₀| δ with hlt | heq | hgt
  · have hopen : {y : ℝ | |y - u₀| < δ} ∈ 𝓝 x :=
      (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
        continuous_const).mem_nhds hlt
    have hev : c1Bump u₀ δ =ᶠ[𝓝 x] fun y => (δ ^ 2 - (y - u₀) ^ 2) ^ 2 := by
      filter_upwards [hopen] with y hy
      simp [c1Bump, hy]
    have hpoly : HasDerivAt (fun y : ℝ => (δ ^ 2 - (y - u₀) ^ 2) ^ 2)
        (-4 * (x - u₀) * (δ ^ 2 - (x - u₀) ^ 2)) x := by
      have h1 : HasDerivAt (fun y : ℝ => (y - u₀) ^ 2) (2 * (x - u₀)) x := by
        have h := ((hasDerivAt_id x).sub_const u₀).pow 2
        refine h.congr_deriv ?_
        simp only [id_eq]
        ring
      have h2 : HasDerivAt (fun y : ℝ => δ ^ 2 - (y - u₀) ^ 2) (-(2 * (x - u₀))) x :=
        h1.const_sub (δ ^ 2)
      refine (h2.pow 2).congr_deriv ?_
      ring
    simpa [c1BumpDeriv, hlt] using hpoly.congr_of_eventuallyEq hev
  · have hval0 : c1Bump u₀ δ x = 0 := by simp [c1Bump, heq]
    have hd0 : c1BumpDeriv u₀ δ x = 0 := by simp [c1BumpDeriv, heq]
    rw [hd0, hasDerivAt_iff_tendsto_slope_zero]
    have hsq : (x - u₀) ^ 2 = δ ^ 2 := by rw [← sq_abs (x - u₀), heq]
    have hbound : ∀ t : ℝ, t ≠ 0 → |t| ≤ 1 →
        ‖t⁻¹ • (c1Bump u₀ δ (x + t) - c1Bump u₀ δ x) - 0‖ ≤ (2 * δ + 1) ^ 2 * |t| := by
      intro t ht_ne ht_le
      rw [hval0, sub_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases hlt : |x + t - u₀| < δ
      · simp only [c1Bump, hlt, ↓reduceIte]
        have hfac : δ ^ 2 - (x + t - u₀) ^ 2 = -(t * (2 * (x - u₀) + t)) := by
          linarith [hsq]
        have hnn : 0 ≤ t ^ 2 * (2 * (x - u₀) + t) ^ 2 := by positivity
        rw [hfac, neg_sq, mul_pow, abs_of_nonneg hnn]
        have htri : |2 * (x - u₀) + t| ≤ 2 * δ + 1 := by
          calc
            |2 * (x - u₀) + t| ≤ |2 * (x - u₀)| + |t| := abs_add_le _ _
            _ = 2 * |x - u₀| + |t| := by rw [abs_mul, abs_of_pos two_pos]
            _ = 2 * δ + |t| := by rw [heq]
            _ ≤ 2 * δ + 1 := by linarith
        have hsq2 : (2 * (x - u₀) + t) ^ 2 ≤ (2 * δ + 1) ^ 2 := by
          rw [← sq_abs (2 * (x - u₀) + t)]
          exact pow_le_pow_left₀ (abs_nonneg _) htri 2
        have ht_abs_ne : |t| ≠ 0 := abs_ne_zero.2 ht_ne
        calc
          |t|⁻¹ * (t ^ 2 * (2 * (x - u₀) + t) ^ 2)
              = |t| * (2 * (x - u₀) + t) ^ 2 := by
                rw [← sq_abs t]; field_simp [ht_abs_ne]
          _ ≤ |t| * (2 * δ + 1) ^ 2 := mul_le_mul_of_nonneg_left hsq2 (abs_nonneg t)
          _ = (2 * δ + 1) ^ 2 * |t| := by ring
      · simp only [c1Bump, hlt, ↓reduceIte, abs_zero, mul_zero]
        positivity
    have hlim : Tendsto (fun t : ℝ => (2 * δ + 1) ^ 2 * |t|) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => (2 * δ + 1) ^ 2 * |t|) (𝓝 0)
          (𝓝 ((2 * δ + 1) ^ 2 * |(0 : ℝ)|)) :=
        (continuous_const.mul continuous_abs).continuousAt.tendsto
      simp only [abs_zero, mul_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim |> tendsto_sub_nhds_zero_iff.1
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with t ht_ne ht_ball
    exact hbound t ht_ne (le_of_lt (by simpa [Real.dist_eq] using ht_ball))
  · have hopen : {y : ℝ | δ < |y - u₀|} ∈ 𝓝 x :=
      (isOpen_lt continuous_const
        (continuous_abs.comp (continuous_id.sub continuous_const))).mem_nhds hgt
    have hev : c1Bump u₀ δ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen] with y hy
      simp [c1Bump, not_lt.2 hy.le]
    simpa [c1BumpDeriv, not_lt.2 hgt.le] using
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

private theorem continuous_c1BumpDeriv (u₀ : ℝ) (δ : ℝ) :
    Continuous (c1BumpDeriv u₀ δ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy |x - u₀| δ with hlt | heq | hgt
  · have hopen : {y : ℝ | |y - u₀| < δ} ∈ 𝓝 x :=
      (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
        continuous_const).mem_nhds hlt
    have hev : c1BumpDeriv u₀ δ =ᶠ[𝓝 x] fun y => -4 * (y - u₀) * (δ ^ 2 - (y - u₀) ^ 2) := by
      filter_upwards [hopen] with y hy
      simp [c1BumpDeriv, hy]
    have hcont : ContinuousAt (fun y : ℝ => -4 * (y - u₀) * (δ ^ 2 - (y - u₀) ^ 2)) x := by
      fun_prop
    exact hcont.congr hev.symm
  · rw [ContinuousAt, show c1BumpDeriv u₀ δ x = 0 by simp [c1BumpDeriv, heq]]
    have hpoly : Tendsto (fun y : ℝ => |-4 * (y - u₀) * (δ ^ 2 - (y - u₀) ^ 2)|) (𝓝 x) (𝓝 0) := by
      have hcont : Continuous (fun y : ℝ => |-4 * (y - u₀) * (δ ^ 2 - (y - u₀) ^ 2)|) := by
        fun_prop
      have hval : |-4 * (x - u₀) * (δ ^ 2 - (x - u₀) ^ 2)| = 0 := by
        have hsq : (x - u₀) ^ 2 = δ ^ 2 := by rw [← sq_abs (x - u₀), heq]
        simp [hsq]
      rw [← hval]
      exact hcont.continuousAt.tendsto
    refine squeeze_zero_norm (fun y => ?_) hpoly
    rw [Real.norm_eq_abs]
    dsimp only [c1BumpDeriv]
    split_ifs
    · exact le_rfl
    · rw [abs_zero]
      exact abs_nonneg _
  · have hopen : {y : ℝ | δ < |y - u₀|} ∈ 𝓝 x :=
      (isOpen_lt continuous_const
        (continuous_abs.comp (continuous_id.sub continuous_const))).mem_nhds hgt
    have hev : c1BumpDeriv u₀ δ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen] with y hy
      simp [c1BumpDeriv, not_lt.2 hy.le]
    exact continuousAt_const.congr hev.symm

/-- **Necessity of the Euler-Lagrange equation `\label{EL}`** (Fundamental Lemma of Calculus of
Variations, `main.tex`, lines 178–181): if $u_- < u_+$ and the first variation of
`variationalFunctional uMinus uPlus a` at $\xi$ vanishes for every $C^1$ perturbation $\eta$ with
$\eta(u_-) = \eta(u_+) = 0$, then $\xi$ satisfies `eulerLagrangeEquation a ξ u` for all
$u \in [u_-, u_+]$. -/
theorem eulerLagrangeEquation_of_firstVariation_zero
    {uMinus uPlus : ℝ} (hu : uMinus < uPlus)
    {a ξ : ℝ → ℝ}
    (ha : ContinuousOn a (Icc uMinus uPlus))
    (hξ_diff : ∀ u ∈ Icc uMinus uPlus, DifferentiableAt ℝ ξ u)
    (hξ'_cont : ContinuousOn (deriv ξ) (Icc uMinus uPlus))
    (hξ'_pos : ∀ u ∈ Icc uMinus uPlus, 0 < deriv ξ u)
    (hq_diff : ∀ u ∈ Icc uMinus uPlus, DifferentiableAt ℝ (fun s => (a s) ^ 2 / deriv ξ s) u)
    (hq'_cont : ContinuousOn (deriv (fun s => (a s) ^ 2 / deriv ξ s)) (Icc uMinus uPlus))
    (hstat : ∀ η : ℝ → ℝ,
      (∀ u ∈ Icc uMinus uPlus, DifferentiableAt ℝ η u) →
      ContinuousOn (deriv η) (Icc uMinus uPlus) →
      η uMinus = 0 → η uPlus = 0 →
      HasDerivAt (fun ε : ℝ => variationalFunctional uMinus uPlus a (fun u => ξ u + ε * η u))
        0 0) :
    ∀ u ∈ Icc uMinus uPlus, eulerLagrangeEquation a ξ u := by
  let f : ℝ → ℝ := fun u => ξ u / 2 + deriv (fun s => (a s) ^ 2 / deriv ξ s) u
  have hξ_cont : ContinuousOn ξ (Icc uMinus uPlus) :=
    fun u hu' => (hξ_diff u hu').continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn f (Icc uMinus uPlus) := (hξ_cont.div_const 2).add hq'_cont
  have hioo : ∀ u₀ ∈ Ioo uMinus uPlus, f u₀ = 0 := by
    intro u₀ hu₀
    by_contra hne
    have hpos_or_neg : 0 < |f u₀| := abs_pos.2 hne
    have hf_nhds : ContinuousAt f u₀ := hf_cont.continuousAt (Icc_mem_nhds hu₀.1 hu₀.2)
    let sgn : ℝ := if 0 < f u₀ then 1 else -1
    have hsgn_pos : 0 < sgn * f u₀ := by
      dsimp only [sgn]
      split_ifs with hpos
      · linarith
      · have hneg : f u₀ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
        linarith
    have hcont_sf : ContinuousAt (fun u => sgn * f u) u₀ := continuousAt_const.mul hf_nhds
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1
      (hcont_sf.eventually (lt_mem_nhds hsgn_pos))
    let δ : ℝ := min δ₁ (min (u₀ - uMinus) (uPlus - u₀))
    have hδ_pos : 0 < δ := lt_min hδ₁ (lt_min (sub_pos.2 hu₀.1) (sub_pos.2 hu₀.2))
    let η : ℝ → ℝ := fun u => sgn * c1Bump u₀ δ u
    have hη_deriv : ∀ u, HasDerivAt η (sgn * c1BumpDeriv u₀ δ u) u := fun u =>
      (hasDerivAt_c1Bump u₀ hδ_pos u).const_mul sgn
    have hη_diff : ∀ u ∈ Icc uMinus uPlus, DifferentiableAt ℝ η u := fun u _ =>
      (hη_deriv u).differentiableAt
    have hη'_cont : ContinuousOn (deriv η) (Icc uMinus uPlus) := by
      have heq : deriv η = fun u => sgn * c1BumpDeriv u₀ δ u := funext fun u => (hη_deriv u).deriv
      rw [heq]
      exact (continuous_const.mul (continuous_c1BumpDeriv u₀ δ)).continuousOn
    have hη_left : η uMinus = 0 := by
      have hge : δ ≤ |uMinus - u₀| := by
        have h1 : δ ≤ u₀ - uMinus := (min_le_right _ _).trans (min_le_left _ _)
        rw [abs_of_neg (sub_neg.2 hu₀.1)]
        linarith
      simp [η, c1Bump, not_lt.2 hge]
    have hη_right : η uPlus = 0 := by
      have hge : δ ≤ |uPlus - u₀| := by
        have h1 : δ ≤ uPlus - u₀ := (min_le_right _ _).trans (min_le_right _ _)
        rw [abs_of_pos (sub_pos.2 hu₀.2)]
        exact h1
      simp [η, c1Bump, not_lt.2 hge]
    have hderiv0 := hstat η hη_diff hη'_cont hη_left hη_right
    have hderivI := hasDerivAt_variationalFunctional_eq_eulerLagrange_integral hu.le ha hξ_diff
      hξ'_cont hξ'_pos hq_diff hq'_cont hη_diff hη'_cont hη_left hη_right
    have hint_zero : ∫ u in uMinus..uPlus, f u * η u = 0 := hderivI.unique hderiv0
    have hη_cont : ContinuousOn η (Icc uMinus uPlus) :=
      fun u hu' => (hη_diff u hu').continuousAt.continuousWithinAt
    have hnonneg : ∀ u ∈ Ioc uMinus uPlus, (0 : ℝ) ≤ f u * η u := by
      intro u _
      dsimp only [η, c1Bump]
      split_ifs with hlt
      · have hdist : dist u u₀ < δ₁ := by
          rw [Real.dist_eq]
          exact hlt.trans_le (min_le_left _ _)
        have hsf : 0 < sgn * f u := hball hdist
        have hprod : f u * (sgn * (δ ^ 2 - (u - u₀) ^ 2) ^ 2) =
            (sgn * f u) * (δ ^ 2 - (u - u₀) ^ 2) ^ 2 := by ring
        rw [hprod]
        exact mul_nonneg hsf.le (sq_nonneg _)
      · simp
    have hpos_at : (0 : ℝ) < f u₀ * η u₀ := by
      dsimp only [η, c1Bump]
      rw [sub_self, abs_zero, ite_eq_left hδ_pos, zero_pow two_ne_zero, sub_zero]
      have hprod : f u₀ * (sgn * (δ ^ 2) ^ 2) = (sgn * f u₀) * (δ ^ 2) ^ 2 := by ring
      rw [hprod]
      positivity
    have hlt_int := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hu
      (f := fun _ => (0 : ℝ)) (g := fun u => f u * η u)
      continuousOn_const (hf_cont.mul hη_cont) hnonneg ⟨u₀, ⟨hu₀.1.le, hu₀.2.le⟩, hpos_at⟩
    rw [intervalIntegral.integral_zero, hint_zero] at hlt_int
    exact lt_irrefl 0 hlt_int
  intro u hu_icc
  rw [eulerLagrangeEquation_def]
  change f u = 0
  have hmem_cl : u ∈ closure (Ioo uMinus uPlus) := by
    rw [closure_Ioo hu.ne]
    exact hu_icc
  have hcont_within : ContinuousWithinAt f (Ioo uMinus uPlus) u :=
    (hf_cont u hu_icc).mono Ioo_subset_Icc_self
  have hlim : Tendsto f (𝓝[Ioo uMinus uPlus] u) (𝓝 (f u)) := hcont_within
  have hlim0 : Tendsto f (𝓝[Ioo uMinus uPlus] u) (𝓝 0) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with y hy; exact (hioo y hy).symm)
  have hnebot : (𝓝[Ioo uMinus uPlus] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem_cl
  exact tendsto_nhds_unique hlim hlim0

/-- Functional equivalence between the Euler-Lagrange equation `\label{EL}`
$$\frac{\xi(u)}{2} + \left(\frac{a(u)^2}{\xi'(u)}\right)'_u = 0$$
at $u = u(\xi)$ and the self-similar nonlinear diffusion ODE
$$\frac{d}{d\xi}\bigl((a(u(\xi)))^2 u'(\xi)\bigr) = -\frac{\xi}{2}\,u'(\xi)$$
for differentiable inverse profiles $\xi, u : \mathbb{R} \to \mathbb{R}$ satisfying
$\xi(u(x)) = x$ and $u'(s) = 1 / \xi'(u(s))$ with $u'(x) \neq 0$ (`main.tex`, lines 180–187). -/
theorem eulerLagrangeEquation_iff_selfSimilar_diffusion_ode
    {a ξ uFunc : ℝ → ℝ} {x : ℝ}
    (hinv_xi : ξ (uFunc x) = x)
    (hinv_deriv : ∀ s, deriv uFunc s = 1 / deriv ξ (uFunc s))
    (hq_diff : DifferentiableAt ℝ (fun u => (a u) ^ 2 / deriv ξ u) (uFunc x))
    (hu_diff : DifferentiableAt ℝ uFunc x)
    (hu_ne : deriv uFunc x ≠ 0) :
    eulerLagrangeEquation a ξ (uFunc x) ↔
      deriv (fun s => (a (uFunc s)) ^ 2 * deriv uFunc s) x = -x * deriv uFunc x / 2 := by
  rw [eulerLagrangeEquation_def, hinv_xi]
  have hfun_eq : (fun s => (a (uFunc s)) ^ 2 * deriv uFunc s) =
      (fun u => (a u) ^ 2 / deriv ξ u) ∘ uFunc := by
    ext s
    dsimp only [Function.comp_apply]
    rw [hinv_deriv s, mul_one_div]
  have hchain : deriv (fun s => (a (uFunc s)) ^ 2 * deriv uFunc s) x =
      deriv (fun u => (a u) ^ 2 / deriv ξ u) (uFunc x) * deriv uFunc x := by
    rw [hfun_eq]
    exact deriv_comp x hq_diff hu_diff
  rw [hchain]
  constructor
  · intro h
    have h1 : deriv (fun u => (a u) ^ 2 / deriv ξ u) (uFunc x) = -x / 2 := by linarith
    rw [h1]
    ring
  · intro h
    have h1 : (x / 2 + deriv (fun u => (a u) ^ 2 / deriv ξ u) (uFunc x)) * deriv uFunc x = 0 := by
      calc
        (x / 2 + deriv (fun u => (a u) ^ 2 / deriv ξ u) (uFunc x)) * deriv uFunc x =
            (x / 2) * deriv uFunc x +
              deriv (fun u => (a u) ^ 2 / deriv ξ u) (uFunc x) * deriv uFunc x := by ring
        _ = (x / 2) * deriv uFunc x + (-x * deriv uFunc x / 2) := by rw [h]
        _ = 0 := by ring
    exact (mul_eq_zero.1 h1).resolve_right hu_ne

/-! ### Concrete intended-domain non-vacuity benchmarks -/

/-- Phase threshold values $u_0 = 0 < u_1 = 1 < u_2 = 2 < u_3 = 3$ for a 3-phase Riemann problem
($n = 2$ phase transition lines $\xi_1 < \xi_2$). -/
def threePhaseThresholds : Fin 4 → ℝ :=
  ![0, 1, 2, 3]

theorem strictMono_threePhaseThresholds : StrictMono threePhaseThresholds := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | (dsimp [threePhaseThresholds]; norm_num)

/-- Positive diffusion coefficients $a_0 = 1, a_1 = 2, a_2 = 1$ for a 3-phase nondegenerate
Riemann problem (`main.tex`, line 52). -/
def threePhaseDiffusions : Fin 3 → ℝ :=
  ![1, 2, 1]

theorem threePhaseDiffusions_pos (k : Fin 3) : 0 < threePhaseDiffusions k := by
  fin_cases k <;> (dsimp [threePhaseDiffusions]; norm_num)

/-- Joint non-vacuity of the main nondegenerate existence and uniqueness theorem on the concrete
3-phase Riemann problem: there exists a unique phase-transition vector
$(\xi_1, \xi_2) \in \Omega_2$ minimizing `phaseEntropy` and solving the nonlinear flux-balance
system. -/
theorem threePhase_existsUnique_solution :
    (∃! ξ₀ : Fin 2 → ℝ,
      ξ₀ ∈ orderedPhaseDomain 2 ∧
        IsMinOn (phaseEntropy threePhaseThresholds threePhaseDiffusions)
          (orderedPhaseDomain 2) ξ₀) ∧
    (∃! ξ₀ : Fin 2 → ℝ,
      ξ₀ ∈ orderedPhaseDomain 2 ∧
        nondegenerateFluxBalance threePhaseThresholds threePhaseDiffusions ξ₀) :=
  ⟨existsUnique_isMinOn_phaseEntropy strictMono_threePhaseThresholds threePhaseDiffusions_pos,
    existsUnique_nondegenerateFluxBalance strictMono_threePhaseThresholds threePhaseDiffusions_pos⟩

/-- Boundary-degenerate diffusion coefficients $a_0 = 0, a_1 = 2, a_2 = 0$ for a 3-phase Stefan-type
Riemann problem (`main.tex`, lines 134–145). -/
def threePhaseDegenerateDiffusions : Fin 3 → ℝ :=
  ![0, 2, 0]

theorem threePhaseDegenerateDiffusions_nonneg (k : Fin 3) :
    0 ≤ threePhaseDegenerateDiffusions k := by
  fin_cases k <;> (dsimp [threePhaseDegenerateDiffusions]; norm_num)

theorem threePhaseDegenerateDiffusions_inner_pos (j : Fin 1) :
    0 < threePhaseDegenerateDiffusions j.castSucc.succ := by
  fin_cases j
  dsimp [threePhaseDegenerateDiffusions]
  norm_num

theorem threePhaseDegenerateDiffusions_adj_ne (k : Fin 2) :
    threePhaseDegenerateDiffusions k.castSucc ≠ threePhaseDegenerateDiffusions k.succ := by
  fin_cases k <;> (dsimp [threePhaseDegenerateDiffusions]; norm_num)

/-- Non-vacuity of the boundary-degenerate Stefan problem ($a_0 = 0, a_1 = 2, a_2 = 0$):
`degenerateEntropy` is strictly convex on $\Omega_2$ and admits a unique minimizer satisfying both
`leftBoundaryStefanJump` and `rightBoundaryStefanJump` (`main.tex`, lines 134–145). -/
theorem threePhaseBoundaryDegenerate_existsUnique_solution :
    degeneratePhaseDomain threePhaseDegenerateDiffusions = orderedPhaseDomain 2 ∧
      StrictConvexOn ℝ (orderedPhaseDomain 2)
        (degenerateEntropy threePhaseThresholds threePhaseDegenerateDiffusions) ∧
      (∃! ξ₀ : Fin 2 → ℝ,
        ξ₀ ∈ orderedPhaseDomain 2 ∧
          leftBoundaryStefanJump threePhaseThresholds threePhaseDegenerateDiffusions ξ₀ ∧
          rightBoundaryStefanJump threePhaseThresholds threePhaseDegenerateDiffusions ξ₀) := by
  have hdom := degeneratePhaseDomain_eq_orderedPhaseDomain_of_inner_pos
    threePhaseDegenerateDiffusions_inner_pos
  have ha0 : threePhaseDegenerateDiffusions 0 = 0 := by dsimp [threePhaseDegenerateDiffusions]
  have ha1 : threePhaseDegenerateDiffusions 1 ≠ 0 := by
    dsimp [threePhaseDegenerateDiffusions]; norm_num
  have ha2 : threePhaseDegenerateDiffusions (Fin.last 2) = 0 := by
    dsimp [threePhaseDegenerateDiffusions]
  have ha1' : threePhaseDegenerateDiffusions (Fin.last 1).castSucc ≠ 0 := by
    dsimp [threePhaseDegenerateDiffusions]; norm_num
  refine ⟨hdom, ?_, ?_⟩
  · rw [← hdom]
    exact strictConvexOn_degenerateEntropy strictMono_threePhaseThresholds
      threePhaseDegenerateDiffusions_nonneg
  · obtain ⟨ξ₀, ⟨hξ₀, hpart₀⟩, hunique⟩ :=
      existsUnique_degenerateEntropyPartial_zero_of_inner_pos strictMono_threePhaseThresholds
        threePhaseDegenerateDiffusions_nonneg threePhaseDegenerateDiffusions_inner_pos
    refine ⟨ξ₀, ⟨hξ₀,
      (degenerateEntropyPartial_zero_eq_zero_iff_leftBoundaryStefanJump
        threePhaseThresholds ha0 ha1 ξ₀).1 (hpart₀ 0),
      (degenerateEntropyPartial_last_eq_zero_iff_rightBoundaryStefanJump
        threePhaseThresholds ha2 ha1' ξ₀).1 (hpart₀ (Fin.last 1))⟩, ?_⟩
    rintro ξ ⟨hξ, hleft, hright⟩
    refine hunique ξ ⟨hξ, fun i => ?_⟩
    fin_cases i
    · exact (degenerateEntropyPartial_zero_eq_zero_iff_leftBoundaryStefanJump
        threePhaseThresholds ha0 ha1 ξ).2 hleft
    · exact (degenerateEntropyPartial_last_eq_zero_iff_rightBoundaryStefanJump
        threePhaseThresholds ha2 ha1' ξ).2 hright

/-- Joint non-vacuity of `strictConvex_variationalFunctional` on $[0, 1]$ with $a \equiv 1$,
$\xi_1(u) = u$, $\xi_2(u) = 2u$, and $t_1 = t_2 = 1 / 2$. -/
theorem variationalFunctional_strictConvex_benchmark :
    variationalFunctional 0 1 (fun _ => 1) (fun u => (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * (2 * u)) <
      (1 / 2 : ℝ) * variationalFunctional 0 1 (fun _ => 1) (fun u => u) +
        (1 / 2 : ℝ) * variationalFunctional 0 1 (fun _ => 1) (fun u => 2 * u) := by
  have hd1 : deriv (id : ℝ → ℝ) = fun _ => 1 := funext fun u => (hasDerivAt_id u).deriv
  have hd2 : deriv (fun u : ℝ => 2 * u) = fun _ => 2 := funext fun u => by
    have h := ((hasDerivAt_id u).const_mul (2 : ℝ)).deriv
    simpa only [id_eq, mul_one] using h
  exact strictConvex_variationalFunctional zero_lt_one continuousOn_const
    (fun u _ => differentiableAt_id)
    (fun u _ => differentiableAt_id.const_mul (2 : ℝ))
    (by rw [hd1]; exact continuousOn_const)
    (by rw [hd2]; exact continuousOn_const)
    (fun u _ => by rw [hd1]; exact zero_lt_one)
    (fun u _ => by rw [hd2]; exact two_pos)
    ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2210_16546

end
