module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Pitera, Łukasz Stettner,
   "Discrete-time risk sensitive portfolio optimization with proportional transaction costs",
   arXiv:2201.02828 (v1), https://arxiv.org/abs/2201.02828. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2201_02828.ControlObjective

import Mathlib.Probability.Independence.InfinitePi

/-!
# Numerical Examples, Policy Iteration Operator, and Markowitz Comparison

This module formalizes Section 6 (, `main.tex:705-846`) of Marcin Pitera and
Łukasz Stettner, *"Discrete-time risk sensitive portfolio optimization with proportional
transaction costs"* (`arXiv:2201.02828v1`).

## Main declarations

- `Papers.arxiv_2201_02828.policyIterationOp`,
  `Papers.arxiv_2201_02828.policyIterationOp_mono`,
  `Papers.arxiv_2201_02828.policyIterationOp_add_const`: the policy iteration Bellman operator $T$
  from `\eqref{eq:ex.T}` together with monotonicity and cash-translation equivariance.
- `Papers.arxiv_2201_02828.example1CostBuy`,
  `Papers.arxiv_2201_02828.example1CostSell`,
  `Papers.arxiv_2201_02828.example1Measure`,
  `Papers.arxiv_2201_02828.isValidLogReturnModel_example1`,
  `Papers.arxiv_2201_02828.relativeShift_example1_atomUp`,
  `Papers.arxiv_2201_02828.relativeShift_example1_atomDown`,
  `policyIterationOp_example1_eq_univariateOp`: Example 6.1, verifying `\eqref{A.1}` and
  reducing $T$ to `\eqref{eq:toy2}`.
- `Papers.arxiv_2201_02828.example2Mean`, `Papers.arxiv_2201_02828.example2Cov`,
  `Papers.arxiv_2201_02828.example2Cov_posDef`,
  `Papers.arxiv_2201_02828.isValidLogReturnModel_of_gaussian`,
  `Papers.arxiv_2201_02828.gaussianReturnLaw_fullSupport`,
  `Papers.arxiv_2201_02828.gaussianReturnLaw_satisfiesA2`,
  `example2MarkowitzOpt_not_minimizer`: Example 6.2, proving strict positive definiteness of
  $\Sigma$, standing assumptions
  `\eqref{A.1}` and `\eqref{A.2}` (via its strictly positive Gaussian Lebesgue density), and exact
  global optimality of $\pi^* = (83/224, 45/112, 51/224)$ for the Markowitz problem
  `\eqref{eq:ex2:markowitz}`.

## Source correspondence

- `\eqref{eq:ex.T}`: `policyIterationOp`, `satisfiesBellman0_iff_policyIterationOp`,
  `policyIterationOp_mono`, `policyIterationOp_add_const`
- Example 6.1 (, `\eqref{eq:toy1}`, `\eqref{eq:toy2}`, `main.tex:717-731`):
  `example1CostBuy`, `example1CostSell`, `example1Gamma`, `example1StepLaw`, `example1Measure`,
  `isValidCostRates_example1`, `isValidLogReturnModel_example1`, `example1Portfolio`,
  `relativeShift_example1_atomUp`, `relativeShift_example1_atomDown`, `example1UnivariateOp`,
  `policyIterationOp_example1_eq_univariateOp`
- Example 6.2 (, `\eqref{eq:3dim1}`, `\eqref{eq:ex2:markowitz}`,
  `main.tex:779-806`): `example2Mean`, `example2Cov`, `example2Gamma`, `example2CostBuy`,
  `example2CostSell`, `isValidCostRates_example2`, `example2Cov_isSymm`,
  `example2Cov_dotProduct_mulVec_pos`, `example2Cov_posDef`, `gaussianReturnLaw`,
  `isValidLogReturnModel_of_gaussian`, `gaussianReturnLaw_fullSupport`,
  `gaussianReturnLaw_satisfiesA2`, `example2Measure`, `isValidLogReturnModel_example2`,
  `example2_fullSupport`, `example2MarkowitzObj`, `example2MarkowitzOpt`,
  `example2MarkowitzObj_le_of_mem_portfolioSimplex`,
  `eq_example2MarkowitzOpt_of_example2MarkowitzObj_eq`, `example2MarkowitzOpt_not_minimizer`

## Formalization Notes

- In `\eqref{eq:ex2:markowitz}` (`main.tex:804`), the text writes
  $\pi^* := \arg\min_{\pi \in \mathcal{S}}(\pi^T \mu + \frac{\gamma}{2} \pi^T \Sigma \pi)$ for
  $\gamma = -5 < 0$, whereas the stated solution $\pi^* \approx (0.3705357, 0.4017857, 0.2276786)$
  (`main.tex:806`) is the unique global maximizer on $\mathcal{S}$ (matching the second-order
  Taylor approximation $\mu^\gamma(X) \approx \mathbb{E}[X] + \frac{\gamma}{2}\mathrm{Var}[X]$ to
  the maximization problem `\eqref{eq:obj1}`). At the vertex $(1, 0, 0) \in \mathcal{S}$, the
  objective evaluates to $-0.0035 < 941/896000 \approx 0.001050223$ at $\pi^*$
  (`example2MarkowitzOpt_not_minimizer`).
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal MatrixOrder

namespace Papers.arxiv_2201_02828

/-! ### 1. Policy iteration Bellman operator `\eqref{eq:ex.T}` -/

section PolicyIteration

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Policy iteration Bellman operator $T$ from `\eqref{eq:ex.T}` (`main.tex:709`):
$Tv(\pi) = \sup_{\pi' \in \mathcal{S}} \mu^\gamma(\ln\langle \pi', w(1)\rangle + \ln s(\pi, \pi') +
v(G(\pi', w(1))))$. -/
noncomputable def policyIterationOp (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ) (γ : ℝ)
    (r₁ : Ω → Fin d → ℝ) (v : (Fin d → ℝ) → ℝ) (π : Fin d → ℝ) : ℝ :=
  sSup ((fun π' ↦ entropicUtility P γ (fun ω ↦
    Real.log (π' ⬝ᵥ expVec (r₁ ω)) + Real.log (capitalDecay c h π π') +
      v (relativeShift π' (expVec (r₁ ω))))) '' PortfolioSimplex d)

lemma policyIterationOp_def (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ) (γ : ℝ)
    (r₁ : Ω → Fin d → ℝ) (v : (Fin d → ℝ) → ℝ) (π : Fin d → ℝ) :
    policyIterationOp P c h γ r₁ v π =
      sSup ((fun π' ↦ entropicUtility P γ (fun ω ↦
        Real.log (π' ⬝ᵥ expVec (r₁ ω)) + Real.log (capitalDecay c h π π') +
          v (relativeShift π' (expVec (r₁ ω))))) '' PortfolioSimplex d) :=
  rfl

/-- Equivalence between the stationary Bellman equation `\eqref{eq:Bellman0}` and the fixed-point
equation $\lambda + v(\pi) = Tv(\pi)$ for the policy iteration operator `\eqref{eq:ex.T}`. -/
lemma satisfiesBellman0_iff_policyIterationOp (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ) (γ : ℝ)
    (r₁ : Ω → Fin d → ℝ) (lam : ℝ) (v : (Fin d → ℝ) → ℝ) :
    SatisfiesBellman0 P c h γ r₁ lam v ↔
      ∀ π ∈ PortfolioSimplex d, lam + v π = policyIterationOp P c h γ r₁ v π :=
  Iff.rfl

private lemma integrable_exp_mul_extrema_of_single {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {γ : ℝ} {r₁ : Ω → Fin d → ℝ}
    (hmeas : Measurable r₁) (hexp : ∀ i, Integrable (fun ω ↦ Real.exp (γ * r₁ ω i)) P) :
    Integrable (fun ω ↦ Real.exp (γ * maxLogReturn (r₁ ω))) P ∧
      Integrable (fun ω ↦ Real.exp (γ * minLogReturn (r₁ ω))) P := by
  have h_sum : Integrable (fun ω ↦ ∑ i : Fin d, Real.exp (γ * r₁ ω i)) P := by
    have h_sub : ∀ s : Finset (Fin d), Integrable (fun ω ↦ ∑ i ∈ s, Real.exp (γ * r₁ ω i)) P := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hexp a).add ih
    exact h_sub Finset.univ
  refine ⟨h_sum.mono' ((Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_maxLogReturn.comp hmeas))).aestronglyMeasurable) ?_,
    h_sum.mono' ((Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_minLogReturn.comp hmeas))).aestronglyMeasurable) ?_⟩
  · filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty (r₁ ω) with ⟨i₀, _, hi₀⟩
    rw [maxLogReturn_def, hi₀]
    exact Finset.single_le_sum (f := fun i : Fin d ↦ Real.exp (γ * r₁ ω i))
      (fun _ _ ↦ le_of_lt (Real.exp_pos _)) (Finset.mem_univ i₀)
  · filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty (r₁ ω) with ⟨i₀, _, hi₀⟩
    rw [minLogReturn_def, hi₀]
    exact Finset.single_le_sum (f := fun i : Fin d ↦ Real.exp (γ * r₁ ω i))
      (fun _ _ ↦ le_of_lt (Real.exp_pos _)) (Finset.mem_univ i₀)

private lemma integrable_exp_bellmanStep {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h)
    {γ : ℝ} {r₁ : Ω → Fin d → ℝ} (hmeas : Measurable r₁)
    (hexp : ∀ i, Integrable (fun ω ↦ Real.exp (γ * r₁ ω i)) P)
    {v : (Fin d → ℝ) → ℝ} (hv_meas : Measurable v)
    {M : ℝ} (hv_bdd : ∀ x ∈ PortfolioSimplex d, |v x| ≤ M)
    {π π' : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) (hπ' : π' ∈ PortfolioSimplex d) :
    Integrable (fun ω ↦ Real.exp (γ * (Real.log (π' ⬝ᵥ expVec (r₁ ω)) +
      Real.log (capitalDecay c h π π') + v (relativeShift π' (expVec (r₁ ω)))))) P := by
  have h_ext := integrable_exp_mul_extrema_of_single hmeas hexp
  have h_step_meas : Measurable (fun ω ↦ Real.log (π' ⬝ᵥ expVec (r₁ ω)) +
      Real.log (capitalDecay c h π π') + v (relativeShift π' (expVec (r₁ ω)))) :=
    ((Measurable.log (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul
      (Real.continuous_exp.measurable.comp ((measurable_pi_apply i).comp hmeas)))).add
      measurable_const).add (hv_meas.comp
      (measurable_relativeShift_expVec.comp (measurable_const.prodMk hmeas)))
  rcases le_total γ 0 with hγ | hγ
  · refine (h_ext.2.const_mul (Real.exp (γ * (Real.log (capitalDecayLowerBound c h) - M)))).mono'
      ((Real.continuous_exp.measurable.comp
        (measurable_const.mul h_step_meas)).aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, ← mul_add]
    have h_low := minLogReturn_add_log_lower_le_step hch hπ hπ' (r₁ ω)
    have h_v := (abs_le.mp (hv_bdd _ (relativeShift_expVec_mem_portfolioSimplex hπ' (r₁ ω)))).1
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) hγ)
  · refine (h_ext.1.const_mul (Real.exp (γ * M))).mono'
      ((Real.continuous_exp.measurable.comp
        (measurable_const.mul h_step_meas)).aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, ← mul_add]
    have h_hi := step_le_maxLogReturn hch hπ hπ' (r₁ ω)
    have h_v := (abs_le.mp (hv_bdd _ (relativeShift_expVec_mem_portfolioSimplex hπ' (r₁ ω)))).2
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hγ)

private lemma bddAbove_bellmanStep_image {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h)
    {γ : ℝ} (hγ : γ ≠ 0) {r₁ : Ω → Fin d → ℝ} (hmeas : Measurable r₁)
    (hexp : ∀ i, Integrable (fun ω ↦ Real.exp (γ * r₁ ω i)) P)
    {v : (Fin d → ℝ) → ℝ} (hv_meas : Measurable v)
    {M : ℝ} (hv_bdd : ∀ x ∈ PortfolioSimplex d, |v x| ≤ M)
    {π : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) :
    BddAbove ((fun π' ↦ entropicUtility P γ (fun ω ↦
      Real.log (π' ⬝ᵥ expVec (r₁ ω)) + Real.log (capitalDecay c h π π') +
        v (relativeShift π' (expVec (r₁ ω))))) '' PortfolioSimplex d) := by
  have hY : Integrable (fun ω ↦ Real.exp (γ * (maxLogReturn (r₁ ω) + M))) P := by
    simpa [mul_add, Real.exp_add, mul_comm (Real.exp (γ * M))] using
      (integrable_exp_mul_extrema_of_single hmeas hexp).1.const_mul (Real.exp (γ * M))
  refine ⟨entropicUtility P γ (fun ω ↦ maxLogReturn (r₁ ω) + M), ?_⟩
  rintro _ ⟨π', hπ', rfl⟩
  refine entropicUtility_mono P hγ
    (integrable_exp_bellmanStep hch hmeas hexp hv_meas hv_bdd hπ hπ') hY fun ω ↦ ?_
  have h_hi := step_le_maxLogReturn hch hπ hπ' (r₁ ω)
  have h_v := (abs_le.mp (hv_bdd _ (relativeShift_expVec_mem_portfolioSimplex hπ' (r₁ ω)))).2
  linarith

/-- Monotonicity of the policy iteration Bellman operator $T$ (`\eqref{eq:ex.T}`): if
$v_1 \le v_2$ on $\mathcal{S}$ for bounded measurable continuation values $v_1, v_2$, then
$Tv_1(\pi) \le Tv_2(\pi)$ for every $\pi \in \mathcal{S}$. -/
theorem policyIterationOp_mono {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h)
    {γ : ℝ} (hγ : γ ≠ 0) {r₁ : Ω → Fin d → ℝ} (hmeas : Measurable r₁)
    (hexp : ∀ i, Integrable (fun ω ↦ Real.exp (γ * r₁ ω i)) P)
    {v₁ v₂ : (Fin d → ℝ) → ℝ} (hv₁_meas : Measurable v₁) (hv₂_meas : Measurable v₂)
    {M : ℝ} (hv₁_bdd : ∀ x ∈ PortfolioSimplex d, |v₁ x| ≤ M)
    (hv₂_bdd : ∀ x ∈ PortfolioSimplex d, |v₂ x| ≤ M)
    (hle : ∀ x ∈ PortfolioSimplex d, v₁ x ≤ v₂ x)
    {π : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) :
    policyIterationOp P c h γ r₁ v₁ π ≤ policyIterationOp P c h γ r₁ v₂ π := by
  rw [policyIterationOp_def, policyIterationOp_def]
  refine csSup_le ((portfolioSimplex_nonempty d).image _) ?_
  rintro _ ⟨π', hπ', rfl⟩
  refine le_trans ?_ (le_csSup (bddAbove_bellmanStep_image hch hγ hmeas hexp hv₂_meas hv₂_bdd hπ)
    (Set.mem_image_of_mem _ hπ'))
  refine entropicUtility_mono P hγ
    (integrable_exp_bellmanStep hch hmeas hexp hv₁_meas hv₁_bdd hπ hπ')
    (integrable_exp_bellmanStep hch hmeas hexp hv₂_meas hv₂_bdd hπ hπ') fun ω ↦ ?_
  linarith [hle _ (relativeShift_expVec_mem_portfolioSimplex hπ' (r₁ ω))]

/-- Cash-translation equivariance of the policy iteration Bellman operator $T$ (`\eqref{eq:ex.T}`):
$T(v + a)(\pi) = Tv(\pi) + a$ for any scalar shift $a \in \mathbb{R}$. -/
theorem policyIterationOp_add_const {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h)
    {γ : ℝ} (hγ : γ ≠ 0) {r₁ : Ω → Fin d → ℝ} (hmeas : Measurable r₁)
    (hexp : ∀ i, Integrable (fun ω ↦ Real.exp (γ * r₁ ω i)) P)
    {v : (Fin d → ℝ) → ℝ} (hv_meas : Measurable v)
    {M : ℝ} (hv_bdd : ∀ x ∈ PortfolioSimplex d, |v x| ≤ M)
    (a : ℝ) {π : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) :
    policyIterationOp P c h γ r₁ (fun x ↦ v x + a) π =
      policyIterationOp P c h γ r₁ v π + a := by
  have hv_shift_bdd : ∀ x ∈ PortfolioSimplex d, |v x + a| ≤ M + |a| := fun x hx ↦
    le_trans (abs_add_le (v x) a) (add_le_add_left (hv_bdd x hx) |a|)
  have h_pt : ∀ π' ∈ PortfolioSimplex d,
      entropicUtility P γ (fun ω ↦ Real.log (π' ⬝ᵥ expVec (r₁ ω)) +
        Real.log (capitalDecay c h π π') + (v (relativeShift π' (expVec (r₁ ω))) + a)) =
      entropicUtility P γ (fun ω ↦ Real.log (π' ⬝ᵥ expVec (r₁ ω)) +
        Real.log (capitalDecay c h π π') + v (relativeShift π' (expVec (r₁ ω)))) + a := by
    intro π' hπ'
    simp_rw [← add_assoc]
    exact entropicUtility_add_const P hγ
      (integrable_exp_bellmanStep hch hmeas hexp hv_meas hv_bdd hπ hπ') a
  rw [policyIterationOp_def, policyIterationOp_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ((portfolioSimplex_nonempty d).image _) ?_
    rintro _ ⟨π', hπ', rfl⟩
    dsimp only
    rw [h_pt π' hπ']
    exact add_le_add_left
      (le_csSup (bddAbove_bellmanStep_image hch hγ hmeas hexp hv_meas hv_bdd hπ)
        (Set.mem_image_of_mem _ hπ')) a
  · refine le_sub_iff_add_le.mp (csSup_le ((portfolioSimplex_nonempty d).image _) ?_)
    rintro _ ⟨π', hπ', rfl⟩
    dsimp only
    rw [le_sub_iff_add_le, ← h_pt π' hπ']
    exact le_csSup
      (bddAbove_bellmanStep_image hch hγ hmeas hexp (hv_meas.add measurable_const) hv_shift_bdd hπ)
      (Set.mem_image_of_mem _ hπ')

end PolicyIteration

/-! ### 2. Example 6.1: Two-asset discrete-state model (, `main.tex:717-731`) -/

section Example1

/-- Purchase transaction cost rate vector $c = (0.1, 0.2)$ in Example 6.1 (`main.tex:722`). -/
def example1CostBuy : Fin 2 → ℝ := ![0.1, 0.2]

/-- Sale transaction cost rate vector $h = (0.2, 0.1)$ in Example 6.1 (`main.tex:722`). -/
def example1CostSell : Fin 2 → ℝ := ![0.2, 0.1]

/-- Risk-sensitivity parameter $\gamma = -0.5$ in Example 6.1 (`main.tex:718`). -/
def example1Gamma : ℝ := -0.5

/-- Verification that the transaction cost rates $c = (0.1, 0.2)$ and $h = (0.2, 0.1)$ in
Example 6.1 satisfy $0 < c_i, h_i < 1$. -/
lemma isValidCostRates_example1 : IsValidCostRates example1CostBuy example1CostSell := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;>
    simp [example1CostBuy, example1CostSell] <;> norm_num

/-- First equally likely log-return realization $(\ln 1.5, \ln 0.5)$ in `\eqref{eq:toy1}`
(`main.tex:720`). -/
noncomputable def example1AtomUp : Fin 2 → ℝ := ![Real.log 1.5, Real.log 0.5]

/-- Second equally likely log-return realization $(\ln 0.6, \ln 1.8)$ in `\eqref{eq:toy1}`
(`main.tex:720`). -/
noncomputable def example1AtomDown : Fin 2 → ℝ := ![Real.log 0.6, Real.log 1.8]

/-- Single-period log-return distribution `\eqref{eq:toy1}` placing mass $1/2$ on
$(\ln 1.5, \ln 0.5)$ and mass $1/2$ on $(\ln 0.6, \ln 1.8)$ (`main.tex:720`). -/
noncomputable def example1StepLaw : Measure (Fin 2 → ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac example1AtomUp +
    (1 / 2 : ℝ≥0∞) • Measure.dirac example1AtomDown

instance isProbabilityMeasure_example1StepLaw : IsProbabilityMeasure example1StepLaw where
  measure_univ := by simp [example1StepLaw, ENNReal.inv_two_add_inv_two]

/-- Canonical i.i.d. product probability measure $\mathbb{P}$ for the two-point log-return
sequence $\{r(t)\}_{t \in \mathbb{N}}$ in Example 6.1 (`\eqref{eq:toy1}`). -/
noncomputable def example1Measure : Measure (ℕ → Fin 2 → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ example1StepLaw)

instance isProbabilityMeasure_example1Measure : IsProbabilityMeasure example1Measure := by
  unfold example1Measure
  infer_instance

/-- Coordinate log-return process $r(t)(\omega) = \omega(t)$ on the canonical product space of
Example 6.1. -/
def example1Return (t : ℕ) (ω : ℕ → Fin 2 → ℝ) : Fin 2 → ℝ := ω t

private lemma integrable_example1StepLaw (f : (Fin 2 → ℝ) → ℝ) :
    Integrable f example1StepLaw := by
  refine Integrable.add_measure ?_ ?_ <;>
    exact (integrable_dirac (by simp)).smul_measure (by norm_num)

private lemma integral_example1Return_zero {f : (Fin 2 → ℝ) → ℝ} (hf : Measurable f) :
    ∫ ω, f (example1Return 0 ω) ∂example1Measure =
      (1 / 2 : ℝ) * f example1AtomUp + (1 / 2 : ℝ) * f example1AtomDown := by
  change ∫ ω, f (ω 0) ∂example1Measure = _
  have hlaw : example1Measure.map (fun ω : ℕ → Fin 2 → ℝ ↦ ω 0) = example1StepLaw := by
    simp only [example1Measure]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ example1StepLaw) 0
  have hint_up : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac example1AtomUp) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hint_down : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac example1AtomDown) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [← integral_map (measurable_pi_apply 0).aemeasurable
    (by rw [hlaw]; exact hf.aestronglyMeasurable), hlaw]
  simp only [example1StepLaw, integral_add_measure hint_up hint_down, integral_smul_measure,
    integral_dirac, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]

/-- Verification that the two-point log-return process in Example 6.1 satisfies standing
assumption `\eqref{A.1}` (`main.tex:722`). -/
theorem isValidLogReturnModel_example1 :
    IsValidLogReturnModel example1Measure 2 example1Gamma example1Return where
  measurable t := measurable_pi_apply t
  indep := iIndepFun_infinitePi fun _ ↦ measurable_id
  identDistrib t :=
    { aemeasurable_fst := (measurable_pi_apply t).aemeasurable
      aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
      map_eq := by
        simp only [example1Measure]
        change Measure.map (fun ω : ℕ → Fin 2 → ℝ ↦ ω t) _ =
          Measure.map (fun ω : ℕ → Fin 2 → ℝ ↦ ω 0) _
        rw [Measure.infinitePi_map_eval (fun _ : ℕ ↦ example1StepLaw) t,
          Measure.infinitePi_map_eval (fun _ : ℕ ↦ example1StepLaw) 0] }
  integrable_return i := by
    have hg0 : Measurable (fun ω : ℕ → Fin 2 → ℝ ↦ ω 0) := measurable_pi_apply 0
    have h_step := integrable_example1StepLaw (fun x : Fin 2 → ℝ ↦ x i)
    rw [← Measure.infinitePi_map_eval (fun _ : ℕ ↦ example1StepLaw) 0] at h_step
    exact h_step.comp_measurable hg0
  integrable_exp_return i := by
    have hg0 : Measurable (fun ω : ℕ → Fin 2 → ℝ ↦ ω 0) := measurable_pi_apply 0
    have h_step := integrable_example1StepLaw
      (fun x : Fin 2 → ℝ ↦ Real.exp (example1Gamma * x i))
    rw [← Measure.infinitePi_map_eval (fun _ : ℕ ↦ example1StepLaw) 0] at h_step
    exact h_step.comp_measurable hg0

/-- Univariate parametrization $\tilde{\pi}(p) = (p, 1 - p)$ of the 2-asset portfolio simplex
(`main.tex:722`). -/
def example1Portfolio (p : ℝ) : Fin 2 → ℝ := ![p, 1 - p]

lemma example1Portfolio_def (p : ℝ) : example1Portfolio p = ![p, 1 - p] := rfl

lemma example1Portfolio_mem_iff {p : ℝ} :
    example1Portfolio p ∈ PortfolioSimplex 2 ↔ p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [mem_portfolioSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two]
  simp only [example1Portfolio, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc,
    sub_nonneg, add_sub_cancel, and_true]

lemma exists_example1Portfolio_of_mem {π : Fin 2 → ℝ} (hπ : π ∈ PortfolioSimplex 2) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, π = example1Portfolio p := by
  have hx := mem_portfolioSimplex_iff.mp hπ
  have hsum : π 0 + π 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
  refine ⟨π 0, ⟨hx.1 0, by linarith [hx.1 1]⟩, ?_⟩
  ext i
  fin_cases i
  · simp [example1Portfolio]
  · simp [example1Portfolio]; linarith

lemma expVec_example1AtomUp : expVec example1AtomUp = ![1.5, 0.5] := by
  ext i
  fin_cases i
  · simp [expVec_apply, example1AtomUp, Real.exp_log (by norm_num : (0 : ℝ) < 1.5)]
  · simp [expVec_apply, example1AtomUp, Real.exp_log (by norm_num : (0 : ℝ) < 0.5)]

lemma expVec_example1AtomDown : expVec example1AtomDown = ![0.6, 1.8] := by
  ext i
  fin_cases i
  · simp [expVec_apply, example1AtomDown, Real.exp_log (by norm_num : (0 : ℝ) < 0.6)]
  · simp [expVec_apply, example1AtomDown, Real.exp_log (by norm_num : (0 : ℝ) < 1.8)]

/-- Inner product $\langle \tilde{\pi}(p'), e^{r_{\mathrm{up}}}\rangle = 0.5 + p'$ in Example 6.1
(`main.tex:730`). -/
lemma example1Portfolio_dotProduct_expVec_atomUp (p' : ℝ) :
    example1Portfolio p' ⬝ᵥ expVec example1AtomUp = 0.5 + p' := by
  rw [expVec_example1AtomUp]
  simp only [dotProduct, Fin.sum_univ_two, example1Portfolio, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Inner product $\langle \tilde{\pi}(p'), e^{r_{\mathrm{down}}}\rangle = 1.8 - 1.2 p'$ in
Example 6.1 (`main.tex:730`). -/
lemma example1Portfolio_dotProduct_expVec_atomDown (p' : ℝ) :
    example1Portfolio p' ⬝ᵥ expVec example1AtomDown = 1.8 - 1.2 * p' := by
  rw [expVec_example1AtomDown]
  simp only [dotProduct, Fin.sum_univ_two, example1Portfolio, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Exact pre-rebalancing weight shift $G(\tilde{\pi}(p'), e^{r_{\mathrm{up}}}) =
\tilde{\pi}\!\left(\frac{3p'}{2p'+1}\right)$ in Example 6.1 (`main.tex:730`). -/
theorem relativeShift_example1_atomUp {p' : ℝ} (hp' : p' ∈ Set.Icc (0 : ℝ) 1) :
    relativeShift (example1Portfolio p') (expVec example1AtomUp) =
      example1Portfolio (3 * p' / (2 * p' + 1)) := by
  have hden2 : 2 * p' + 1 ≠ 0 := by linarith [hp'.1]
  ext i
  fin_cases i
  · simp only [relativeShift_apply, expVec_example1AtomUp, example1Portfolio,
      Fin.zero_eta, Matrix.cons_val_zero, dotProduct, Fin.sum_univ_two, Matrix.cons_val_one]
    rw [div_eq_div_iff (by linarith [hp'.1]) hden2]; ring
  · simp only [relativeShift_apply, expVec_example1AtomUp, example1Portfolio,
      Fin.mk_one, Matrix.cons_val_one, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero]
    rw [show 1 - 3 * p' / (2 * p' + 1) = (1 - p') / (2 * p' + 1) by
      rw [one_sub_div hden2]; ring, div_eq_div_iff (by linarith [hp'.1]) hden2]
    ring

/-- Exact pre-rebalancing weight shift $G(\tilde{\pi}(p'), e^{r_{\mathrm{down}}}) =
\tilde{\pi}\!\left(\frac{p'}{3-2p'}\right)$ in Example 6.1 (`main.tex:730`). -/
theorem relativeShift_example1_atomDown {p' : ℝ} (hp' : p' ∈ Set.Icc (0 : ℝ) 1) :
    relativeShift (example1Portfolio p') (expVec example1AtomDown) =
      example1Portfolio (p' / (3 - 2 * p')) := by
  have hden2 : 3 - 2 * p' ≠ 0 := by linarith [hp'.2]
  ext i
  fin_cases i
  · simp only [relativeShift_apply, expVec_example1AtomDown, example1Portfolio,
      Fin.zero_eta, Matrix.cons_val_zero, dotProduct, Fin.sum_univ_two, Matrix.cons_val_one]
    rw [div_eq_div_iff (by linarith [hp'.2]) hden2]; ring
  · simp only [relativeShift_apply, expVec_example1AtomDown, example1Portfolio,
      Fin.mk_one, Matrix.cons_val_one, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero]
    rw [show 1 - p' / (3 - 2 * p') = (3 - 3 * p') / (3 - 2 * p') by
      rw [one_sub_div hden2]; ring, div_eq_div_iff (by linarith [hp'.2]) hden2]
    ring

/-- Univariate policy iteration operator `\eqref{eq:toy2}` (`main.tex:730`) acting on
$\tilde{v}(p) = v(p, 1 - p)$ for Example 6.1. -/
noncomputable def example1UnivariateOp (v_tilde : ℝ → ℝ) (p : ℝ) : ℝ :=
  sSup ((fun p' ↦
    Real.log (capitalDecay example1CostBuy example1CostSell
      (example1Portfolio p) (example1Portfolio p')) -
    Real.log 2 / example1Gamma +
    example1Gamma⁻¹ * Real.log (
      Real.exp (example1Gamma * Real.log (0.5 + p') +
        example1Gamma * v_tilde (3 * p' / (2 * p' + 1))) +
      Real.exp (example1Gamma * Real.log (1.8 - 1.2 * p') +
        example1Gamma * v_tilde (p' / (3 - 2 * p'))))) '' Set.Icc (0 : ℝ) 1)

lemma example1UnivariateOp_def (v_tilde : ℝ → ℝ) (p : ℝ) :
    example1UnivariateOp v_tilde p =
      sSup ((fun p' ↦
        Real.log (capitalDecay example1CostBuy example1CostSell
          (example1Portfolio p) (example1Portfolio p')) -
        Real.log 2 / example1Gamma +
        example1Gamma⁻¹ * Real.log (
          Real.exp (example1Gamma * Real.log (0.5 + p') +
            example1Gamma * v_tilde (3 * p' / (2 * p' + 1))) +
          Real.exp (example1Gamma * Real.log (1.8 - 1.2 * p') +
            example1Gamma * v_tilde (p' / (3 - 2 * p'))))) '' Set.Icc (0 : ℝ) 1) :=
  rfl

/-- Exact reduction of the 2-asset policy iteration operator `\eqref{eq:ex.T}` to the univariate
Bellman operator `\eqref{eq:toy2}` (`main.tex:730`) in Example 6.1 for any measurable value
function $v$. -/
theorem policyIterationOp_example1_eq_univariateOp {v : (Fin 2 → ℝ) → ℝ} (hv : Measurable v)
    {p : ℝ} (_hp : p ∈ Set.Icc (0 : ℝ) 1) :
    policyIterationOp example1Measure example1CostBuy example1CostSell example1Gamma
      (example1Return 0) v (example1Portfolio p) =
      example1UnivariateOp (fun q ↦ v (example1Portfolio q)) p := by
  have hγ_ne : example1Gamma ≠ 0 := by norm_num [example1Gamma]
  have h_obj : ∀ p' ∈ Set.Icc (0 : ℝ) 1,
      entropicUtility example1Measure example1Gamma (fun ω ↦
        Real.log (example1Portfolio p' ⬝ᵥ expVec (example1Return 0 ω)) +
          Real.log (capitalDecay example1CostBuy example1CostSell
            (example1Portfolio p) (example1Portfolio p')) +
          v (relativeShift (example1Portfolio p') (expVec (example1Return 0 ω)))) =
      Real.log (capitalDecay example1CostBuy example1CostSell
          (example1Portfolio p) (example1Portfolio p')) -
        Real.log 2 / example1Gamma +
        example1Gamma⁻¹ * Real.log (
          Real.exp (example1Gamma * Real.log (0.5 + p') +
            example1Gamma * v (example1Portfolio (3 * p' / (2 * p' + 1)))) +
          Real.exp (example1Gamma * Real.log (1.8 - 1.2 * p') +
            example1Gamma * v (example1Portfolio (p' / (3 - 2 * p'))))) := by
    intro p' hp'
    set ls := Real.log (capitalDecay example1CostBuy example1CostSell
      (example1Portfolio p) (example1Portfolio p'))
    set E₁ := Real.exp (example1Gamma * Real.log (0.5 + p') +
      example1Gamma * v (example1Portfolio (3 * p' / (2 * p' + 1))))
    set E₂ := Real.exp (example1Gamma * Real.log (1.8 - 1.2 * p') +
      example1Gamma * v (example1Portfolio (p' / (3 - 2 * p'))))
    have hE_pos : 0 < E₁ + E₂ := add_pos (Real.exp_pos _) (Real.exp_pos _)
    have hf_meas : Measurable (fun r : Fin 2 → ℝ ↦ Real.exp (example1Gamma *
        (Real.log (example1Portfolio p' ⬝ᵥ expVec r) + ls +
          v (relativeShift (example1Portfolio p') (expVec r))))) := by
      refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
      refine ((Measurable.log ?_).add measurable_const).add (hv.comp ?_)
      · exact Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_pi_apply i))
      · exact measurable_relativeShift_expVec.comp (measurable_const.prodMk measurable_id)
    rw [entropicUtility_eq_inv_mul_log example1Measure hγ_ne,
      integral_example1Return_zero hf_meas]
    have h_up : Real.exp (example1Gamma * (Real.log (example1Portfolio p' ⬝ᵥ
          expVec example1AtomUp) + ls +
        v (relativeShift (example1Portfolio p') (expVec example1AtomUp)))) =
        Real.exp (example1Gamma * ls) * E₁ := by
      rw [example1Portfolio_dotProduct_expVec_atomUp, relativeShift_example1_atomUp hp',
        ← Real.exp_add]; congr 1; ring
    have h_down : Real.exp (example1Gamma * (Real.log (example1Portfolio p' ⬝ᵥ
          expVec example1AtomDown) + ls +
        v (relativeShift (example1Portfolio p') (expVec example1AtomDown)))) =
        Real.exp (example1Gamma * ls) * E₂ := by
      rw [example1Portfolio_dotProduct_expVec_atomDown, relativeShift_example1_atomDown hp',
        ← Real.exp_add]; congr 1; ring
    rw [h_up, h_down, show (1 / 2 : ℝ) * (Real.exp (example1Gamma * ls) * E₁) +
        (1 / 2 : ℝ) * (Real.exp (example1Gamma * ls) * E₂) =
        Real.exp (example1Gamma * ls) * (2⁻¹ * (E₁ + E₂)) by ring,
      Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (mul_pos (by norm_num) hE_pos)),
      Real.log_exp, Real.log_mul (by norm_num) (ne_of_gt hE_pos), Real.log_inv,
      mul_add, mul_add, show example1Gamma⁻¹ * (example1Gamma * ls) = ls by
        rw [← mul_assoc, inv_mul_cancel₀ hγ_ne, one_mul], div_eq_mul_inv]
    ring
  have h_img : (fun π' ↦ entropicUtility example1Measure example1Gamma (fun ω ↦
      Real.log (π' ⬝ᵥ expVec (example1Return 0 ω)) +
        Real.log (capitalDecay example1CostBuy example1CostSell (example1Portfolio p) π') +
        v (relativeShift π' (expVec (example1Return 0 ω))))) '' PortfolioSimplex 2 =
      (fun p' ↦
        Real.log (capitalDecay example1CostBuy example1CostSell
          (example1Portfolio p) (example1Portfolio p')) -
        Real.log 2 / example1Gamma +
        example1Gamma⁻¹ * Real.log (
          Real.exp (example1Gamma * Real.log (0.5 + p') +
            example1Gamma * v (example1Portfolio (3 * p' / (2 * p' + 1)))) +
          Real.exp (example1Gamma * Real.log (1.8 - 1.2 * p') +
            example1Gamma * v (example1Portfolio (p' / (3 - 2 * p')))))) '' Set.Icc (0 : ℝ) 1 := by
    ext y
    constructor
    · rintro ⟨π', hπ', rfl⟩
      rcases exists_example1Portfolio_of_mem hπ' with ⟨p', hp', rfl⟩
      exact ⟨p', hp', (h_obj p' hp').symm⟩
    · rintro ⟨p', hp', rfl⟩
      exact ⟨example1Portfolio p', example1Portfolio_mem_iff.mpr hp', h_obj p' hp'⟩
  rw [policyIterationOp_def, example1UnivariateOp_def, h_img]

end Example1

/-! ### 3. Example 6.2: Three-asset correlated Gaussian model -/

section Example2

/-- Drift vector $\mu = 0.001 \cdot (2.5, 1.5, 2.0)$ in Example 6.2 (`\eqref{eq:3dim1}`,
`main.tex:782`). -/
noncomputable def example2Mean : Fin 3 → ℝ := ![5 / 2000, 3 / 2000, 4 / 2000]

/-- Covariance matrix
$\Sigma = 0.0008 \cdot \begin{bmatrix} 3.0 & -1.0 & -0.5 \\ -1.0 & 1.5 & 0.5 \\
-0.5 & 0.5 & 2.0 \end{bmatrix}$ in Example 6.2 (`\eqref{eq:3dim1}`, `main.tex:782-787`). -/
noncomputable def example2Cov : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 1250 : ℝ) • !![3, -1, -(1 / 2); -1, 3 / 2, 1 / 2; -(1 / 2), 1 / 2, 2]

/-- Risk-sensitivity parameter $\gamma = -5$ in Example 6.2 (`main.tex:789`). -/
def example2Gamma : ℝ := -5

/-- Purchase transaction cost rate vector $c = 0.004 \cdot (2.0, 1.6, 1.0)$ in Example 6.2
(`main.tex:789`). -/
noncomputable def example2CostBuy : Fin 3 → ℝ := (1 / 250 : ℝ) • ![2, 8 / 5, 1]

/-- Sale transaction cost rate vector $h = 0.004 \cdot (1.0, 1.6, 2.0)$ in Example 6.2
(`main.tex:789`). -/
noncomputable def example2CostSell : Fin 3 → ℝ := (1 / 250 : ℝ) • ![1, 8 / 5, 2]

/-- Verification that the transaction cost rates in Example 6.2 satisfy $0 < c_i, h_i < 1$. -/
lemma isValidCostRates_example2 : IsValidCostRates example2CostBuy example2CostSell := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;>
    simp [example2CostBuy, example2CostSell] <;> norm_num

/-- Symmetry of the covariance matrix $\Sigma$ in Example 6.2. -/
lemma example2Cov_isSymm : example2Cov.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [example2Cov]

/-- Exact Cholesky sum-of-squares decomposition of the quadratic form $x^T \Sigma x$ in
Example 6.2. -/
lemma example2Cov_quadForm_eq (x : Fin 3 → ℝ) :
    x ⬝ᵥ (example2Cov *ᵥ x) =
      (1 / 1250 : ℝ) * (3 * (x 0 - x 1 / 3 - x 2 / 6) ^ 2 +
        (7 / 6) * (x 1 + 2 * x 2 / 7) ^ 2 + (51 / 28) * x 2 ^ 2) := by
  simp [dotProduct, mulVec, Fin.sum_univ_three, example2Cov]
  ring

/-- Strict positivity $x^T \Sigma x > 0$ for all nonzero $x \in \mathbb{R}^3$ in Example 6.2. -/
theorem example2Cov_dotProduct_mulVec_pos {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (example2Cov *ᵥ x) := by
  rw [example2Cov_quadForm_eq]
  have h0 : 0 ≤ 3 * (x 0 - x 1 / 3 - x 2 / 6) ^ 2 := by positivity
  have h1 : 0 ≤ (7 / 6 : ℝ) * (x 1 + 2 * x 2 / 7) ^ 2 := by positivity
  have h2 : 0 ≤ (51 / 28 : ℝ) * x 2 ^ 2 := by positivity
  refine mul_pos (by norm_num) ?_
  by_contra h_not_pos
  push Not at h_not_pos
  have hsq0 : x 0 - x 1 / 3 - x 2 / 6 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hsq1 : x 1 + 2 * x 2 / 7 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hsq2 : x 2 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  apply hx
  ext i
  fin_cases i <;> simp <;> linarith

/-- The covariance matrix $\Sigma$ in Example 6.2 (`\eqref{eq:3dim1}`) is positive definite. -/
theorem example2Cov_posDef : example2Cov.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr example2Cov_isSymm)
    fun _ hx ↦ by simpa using example2Cov_dotProduct_mulVec_pos hx

/-- Multivariate Gaussian distribution $\mathcal{N}(\mu, S)$ on $\mathbb{R}^d =
\mathrm{Fin}\,d \to \mathbb{R}$, obtained by pushing forward Mathlib's
`ProbabilityTheory.multivariateGaussian` along `WithLp.ofLp`. -/
noncomputable def gaussianReturnLaw {d : ℕ} (μ : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) : Measure (Fin d → ℝ) :=
  (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 μ) S).map WithLp.ofLp

instance isProbabilityMeasure_gaussianReturnLaw {d : ℕ} (μ : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) : IsProbabilityMeasure (gaussianReturnLaw μ S) :=
  ⟨by rw [gaussianReturnLaw,
    Measure.map_apply (WithLp.measurable_ofLp 2 (Fin d → ℝ)) MeasurableSet.univ]; simp⟩

/-- Any i.i.d. log-return sequence $\{r(t)\}_{t \in \mathbb{N}}$ with multivariate Gaussian
marginal distribution $\mathcal{N}(\mu, S)$ satisfies standing assumption `\eqref{A.1}`
(finite mean and finite moment generating function at every $\gamma \in \mathbb{R}$;
`main.tex:789`). -/
theorem isValidLogReturnModel_of_gaussian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (μ : Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ) (γ : ℝ)
    {r : ℕ → Ω → Fin d → ℝ}
    (hmeas : ∀ t, Measurable (r t))
    (hindep : ProbabilityTheory.iIndepFun r P)
    (hident : ∀ t, ProbabilityTheory.IdentDistrib (r t) (r 0) P P)
    (hlaw : P.map (r 0) = gaussianReturnLaw μ S) :
    IsValidLogReturnModel P d γ r where
  measurable := hmeas
  indep := hindep
  identDistrib := hident
  integrable_return i := by
    let γ_E := ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 μ) S
    have h_dual : Integrable ((fun x : Fin d → ℝ ↦ x i) ∘ WithLp.ofLp) γ_E :=
      IsGaussian.integrable_dual γ_E (EuclideanSpace.proj (𝕜 := ℝ) i)
    have h_int_map : Integrable (fun x : Fin d → ℝ ↦ x i) (P.map (r 0)) := by
      rw [hlaw, gaussianReturnLaw]
      exact (integrable_map_equiv (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
        (fun x : Fin d → ℝ ↦ x i)).mpr h_dual
    exact h_int_map.comp_measurable (hmeas 0)
  integrable_exp_return i := by
    let γ_E := ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 μ) S
    let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.proj (𝕜 := ℝ) i
    have hf : Measurable (fun x : Fin d → ℝ ↦ x i) := measurable_pi_apply i
    have h_law_i : (P.map (r 0)).map (fun x : Fin d → ℝ ↦ x i) =
        gaussianReal (γ_E[L]) (Var[L; γ_E]).toNNReal := by
      rw [hlaw, gaussianReturnLaw, Measure.map_map hf
        (WithLp.measurable_ofLp 2 (Fin d → ℝ)), ← IsGaussian.map_eq_gaussianReal L]; rfl
    have h_exp_gauss :=
      integrable_exp_mul_gaussianReal (μ := γ_E[L]) (v := (Var[L; γ_E]).toNNReal) γ
    have h_exp_map : Integrable (fun x : Fin d → ℝ ↦ Real.exp (γ * x i)) (P.map (r 0)) := by
      rw [← h_law_i] at h_exp_gauss
      exact h_exp_gauss.comp_measurable hf
    exact h_exp_map.comp_measurable (hmeas 0)

private noncomputable def gaussianAffineHomeo {d : ℕ} (μ : Fin d → ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    (Fin d → ℝ) ≃ₜ (Fin d → ℝ) := by
  have h_sqrt_sq : CFC.sqrt S * CFC.sqrt S = S :=
    CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have h_inj : Function.Injective (CFC.sqrt S).toLin' := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx
    have hSx : S *ᵥ x = 0 := by
      rw [← h_sqrt_sq, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    exact hS.mulVec_injective (hSx.trans (Matrix.mulVec_zero S).symm)
  exact (LinearEquiv.ofInjectiveEndo (CFC.sqrt S).toLin'
    h_inj).toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addLeft μ)

private lemma gaussianAffineHomeo_apply {d : ℕ} (μ : Fin d → ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (x : Fin d → ℝ) :
    gaussianAffineHomeo μ hS x = μ + (CFC.sqrt S) *ᵥ x := by
  simp [gaussianAffineHomeo, Matrix.toLin'_apply, add_comm μ]

private lemma gaussianReturnLaw_eq_map_affineHomeo {d : ℕ} (μ : Fin d → ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    gaussianReturnLaw μ S =
      (Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)).map (gaussianAffineHomeo μ hS) := by
  rw [gaussianReturnLaw, ProbabilityTheory.multivariateGaussian,
    ← ProbabilityTheory.map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

/-- When $S$ is positive definite, the multivariate Gaussian law $\mathcal{N}(\mu, S)$
on $\mathbb{R}^d$ assigns strictly positive probability to every nonempty open set (full support
on $\mathbb{R}^d$; `main.tex:789`). -/
theorem isOpenPosMeasure_gaussianReturnLaw {d : ℕ} (μ : Fin d → ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    (gaussianReturnLaw μ S).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨y, hy⟩ ↦ ?_⟩
  rw [gaussianReturnLaw_eq_map_affineHomeo μ hS,
    Measure.map_apply (gaussianAffineHomeo μ hS).continuous.measurable hU.measurableSet]
  set φ := gaussianAffineHomeo μ hS
  rcases isOpen_pi_iff.mp (hU.preimage φ.continuous) (φ.symm y) (by simp [hy]) with
    ⟨J, u, hu, hJu_sub⟩
  let u' : Fin d → Set ℝ := fun i ↦ if i ∈ J then u i else Set.univ
  have hu'_sub : Set.pi Set.univ u' ⊆ φ ⁻¹' U := fun x hx ↦ hJu_sub fun i hi ↦ by
    have hxi := hx i (Set.mem_univ i)
    simp only [Finset.mem_coe] at hi
    simp only [u', hi, ↓reduceIte] at hxi
    exact hxi
  have h_pi_pos : 0 < (Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)) (Set.pi Set.univ u') := by
    rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    by_cases hi : i ∈ J
    · simp only [u', hi, ↓reduceIte]
      have hvol : 0 < volume (u i) := (hu i hi).1.measure_pos volume ⟨φ.symm y i, (hu i hi).2⟩
      exact fun h0 ↦ (ne_of_gt hvol) (gaussianReal_absolutelyContinuous' 0 one_ne_zero h0)
    · simp [u', hi]
  exact ne_of_gt (lt_of_lt_of_le h_pi_pos (measure_mono hu'_sub))

/-- Explicit full-support corollary: every nonempty open subset $U \subseteq \mathbb{R}^d$ has
strictly positive $\mathcal{N}(\mu, S)$-measure whenever $S$ is positive definite. -/
theorem gaussianReturnLaw_fullSupport {d : ℕ} (μ : Fin d → ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < gaussianReturnLaw μ S U := by
  have := isOpenPosMeasure_gaussianReturnLaw μ hS
  exact hU.measure_pos (gaussianReturnLaw μ S) hne

private lemma measure_pi_mono_fin : ∀ {d : ℕ} {μ ν : Fin d → Measure ℝ}
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)],
    (∀ i, μ i ≤ ν i) → Measure.pi μ ≤ Measure.pi ν
  | 0, _, _, _, _, _ => by
      rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | _ + 1, μ, ν, _, _, h => by
      rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).map_eq,
        ← ((measurePreserving_piFinSuccAbove ν 0).symm).map_eq]
      exact Measure.map_mono
        (Measure.prod_mono (h 0) (measure_pi_mono_fin fun j ↦ h (Fin.succ j))) (by fun_prop)

/-- Doeblin minorization / mixing condition `\eqref{A.2}` (`main.tex:570`, `main.tex:789`):
for every $\delta > 0$, there exists $\eta \in (0, 1)$ such that
$\mathbb{P}[G(\pi, e^{r(1)}) \in A] - \mathbb{P}[G(\pi', e^{r(1)}) \in A] \le 1 - \eta < 1$
for all $\pi, \pi' \in \mathcal{S}_\delta$ and all measurable sets $A \subseteq \mathbb{R}^d$. -/
theorem gaussianReturnLaw_satisfiesA2 {d : ℕ} [NeZero d] (μ : Fin d → ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {δ : ℝ} (hδ_pos : 0 < δ) :
    ∃ η ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (A : Set (Fin d → ℝ)), MeasurableSet A →
        ∀ π ∈ PortfolioSimplexDelta d δ, ∀ π' ∈ PortfolioSimplexDelta d δ,
          (gaussianReturnLaw μ S).real {r | relativeShift π (expVec r) ∈ A} -
            (gaussianReturnLaw μ S).real {r | relativeShift π' (expVec r) ∈ A} ≤ 1 - η := by
  let φ := gaussianAffineHomeo μ hS
  have h_log_cont : ContinuousOn (fun π : Fin d → ℝ ↦ φ.symm (fun i ↦ -Real.log (π i)))
      (PortfolioSimplexDelta d δ) :=
    φ.symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i ↦
      ContinuousOn.neg (ContinuousOn.log (continuous_apply i).continuousOn fun _ hπ ↦
        ne_of_gt (lt_of_lt_of_le hδ_pos ((mem_portfolioSimplexDelta_iff.mp hπ).2 i))))
  rcases (isCompact_portfolioSimplexDelta d δ).bddAbove_image
    (continuous_norm.comp_continuousOn h_log_cont) with ⟨R₀, hR₀⟩
  set R := max R₀ 0
  have hR : ∀ π ∈ PortfolioSimplexDelta d δ, ∀ i : Fin d,
      |φ.symm (fun j ↦ -Real.log (π j)) i| ≤ R := fun π hπ i ↦ by
    rw [← Real.norm_eq_abs]
    exact le_trans (norm_le_pi_norm (φ.symm (fun j ↦ -Real.log (π j))) i)
      (le_trans (hR₀ (Set.mem_image_of_mem _ hπ)) (le_max_left _ _))
  let I_box : Set (Fin d → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1
  have hI_meas : MeasurableSet I_box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let baseShift : (Fin d → ℝ) → Fin d → ℝ :=
    fun u ↦ relativeShift (uniformWeight d) (expVec (φ u - φ 0))
  have h_base_meas : Measurable baseShift :=
    measurable_relativeShift_expVec.comp
      (measurable_const.prodMk (φ.continuous.measurable.sub measurable_const))
  let ν : Measure (Fin d → ℝ) :=
    ((2 : ℝ≥0∞)⁻¹ ^ d) • ((volume.restrict I_box).map baseShift)
  have hν_univ : ν Set.univ = 1 := by
    have h_vol : volume I_box = (2 : ℝ≥0∞) ^ d := by
      rw [volume_pi_pi]; simp [Real.volume_Icc]; norm_num
    simp only [ν, smul_apply, Measure.map_apply h_base_meas MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ, h_vol, smul_eq_mul]
    rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  have : IsProbabilityMeasure ν := ⟨hν_univ⟩
  set c₀ : ℝ := gaussianPDFReal 0 1 (R + 1)
  have hc₀_pos : 0 < c₀ := gaussianPDFReal_pos 0 1 (R + 1) one_ne_zero
  set α : ℝ := (2 * c₀) ^ d
  have hα_pos : 0 < α := pow_pos (by positivity) d
  have h_shift_id : ∀ (π : Fin d → ℝ) (hπ : π ∈ PortfolioSimplexDelta d δ) (u : Fin d → ℝ),
      relativeShift π (expVec (φ (φ.symm (fun j ↦ -Real.log (π j)) + u))) = baseShift u := by
    intro π hπ u
    have hπ_pos : ∀ i, 0 < π i := fun i ↦
      lt_of_lt_of_le hδ_pos ((mem_portfolioSimplexDelta_iff.mp hπ).2 i)
    have h_aff : φ (φ.symm (fun j ↦ -Real.log (π j)) + u) =
        (fun j ↦ -Real.log (π j)) + (φ u - φ 0) := by
      have h_lin := gaussianAffineHomeo_apply μ hS
      have h_cancel := φ.apply_symm_apply (fun j ↦ -Real.log (π j))
      dsimp only [φ]
      rw [h_lin, Matrix.mulVec_add]
      have h_b := h_lin (φ.symm (fun j ↦ -Real.log (π j)))
      have h_u := h_lin u
      have h_0 := h_lin 0
      rw [Matrix.mulVec_zero, add_zero] at h_0
      ext i
      have hbi : (μ + (CFC.sqrt S) *ᵥ (φ.symm fun j ↦ -Real.log (π j))) i = -Real.log (π i) :=
        congr_fun (h_b.symm.trans h_cancel) i
      simp only [Pi.add_apply, Pi.sub_apply, h_u, h_0] at hbi ⊢
      linarith
    ext i
    simp only [baseShift, relativeShift_apply, expVec_apply, h_aff, Pi.add_apply, Real.exp_add,
      Real.exp_neg, Real.exp_log (hπ_pos _), uniformWeight_apply, dotProduct]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have h_term : ∀ j : Fin d, π j * ((π j)⁻¹ * Real.exp ((φ u - φ 0) j)) =
        Real.exp ((φ u - φ 0) j) := fun j ↦ by
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (hπ_pos j)), one_mul]
    simp_rw [h_term]
    have h_sum_pos : 0 < ∑ j : Fin d, Real.exp ((φ u - φ 0) j) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    rw [show (∑ j : Fin d, (d : ℝ)⁻¹ * Real.exp ((φ u - φ 0) j)) =
        (d : ℝ)⁻¹ * ∑ j : Fin d, Real.exp ((φ u - φ 0) j) by rw [Finset.mul_sum]]
    field_simp [hd_ne, ne_of_gt h_sum_pos]
  let I₁ : Set ℝ := Set.Icc (-R - 1) (R + 1)
  let ν₁ : Measure ℝ := ENNReal.ofReal c₀ • (volume.restrict I₁)
  have : IsFiniteMeasure ν₁ := ⟨by
    simp only [ν₁, I₁, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  have h_1d : ν₁ ≤ gaussianReal 0 1 := by
    refine Measure.le_iff.mpr fun E hE ↦ ?_
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ hE]
    simp only [ν₁, smul_apply, smul_eq_mul, Measure.restrict_apply hE]
    calc ENNReal.ofReal c₀ * volume (E ∩ I₁)
        = ∫⁻ _ in E ∩ I₁, ENNReal.ofReal c₀ ∂volume := by
            rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
      _ ≤ ∫⁻ t in E ∩ I₁, gaussianPDF 0 1 t ∂volume := by
            refine lintegral_mono_ae (ae_restrict_of_forall_mem (hE.inter measurableSet_Icc)
              fun t ht ↦ ?_)
            rw [gaussianPDF, ENNReal.ofReal_le_ofReal_iff (gaussianPDFReal_nonneg _ _ _)]
            simp only [c₀, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, neg_div]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            have ht_abs : |t| ≤ R + 1 := abs_le.mpr ⟨by linarith [ht.2.1], ht.2.2⟩
            have ht_sq : t ^ 2 ≤ (R + 1) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
            linarith
      _ ≤ ∫⁻ t in E, gaussianPDF 0 1 t ∂volume := lintegral_mono_set Set.inter_subset_left
  have h_pi_ν₁ : Measure.pi (fun _ : Fin d ↦ ν₁) =
      (ENNReal.ofReal c₀ ^ d) • (volume.restrict (Set.pi Set.univ fun _ : Fin d ↦ I₁)) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    simp only [ν₁, smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hs),
      Measure.restrict_apply (hs _), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← Set.pi_inter_distrib, ← volume_pi_pi]
  have h_minor : ∀ (A : Set (Fin d → ℝ)) (hA : MeasurableSet A)
      (π : Fin d → ℝ) (hπ : π ∈ PortfolioSimplexDelta d δ),
      α * ν.real A ≤ (gaussianReturnLaw μ S).real {r | relativeShift π (expVec r) ∈ A} := by
    intro A hA π hπ
    set b := φ.symm (fun j ↦ -Real.log (π j))
    let γ₀ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
    set T := I_box ∩ baseShift ⁻¹' A
    have h_meas_set : MeasurableSet {r | relativeShift π (expVec r) ∈ A} :=
      hA.preimage (measurable_relativeShift_expVec.comp (measurable_const.prodMk measurable_id))
    rw [gaussianReturnLaw_eq_map_affineHomeo μ hS]
    simp only [Measure.real,
      Measure.map_apply (gaussianAffineHomeo μ hS).continuous.measurable h_meas_set]
    have h_sub : (fun u ↦ b + u) '' T ⊆
        (gaussianAffineHomeo μ hS) ⁻¹' {r | relativeShift π (expVec r) ∈ A} := by
      rintro _ ⟨u, ⟨_, huA⟩, rfl⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      change relativeShift π (expVec (φ (b + u))) ∈ A
      rw [h_shift_id π hπ u]
      exact huA
    have h_img_box : (fun u ↦ b + u) '' T ⊆ Set.pi Set.univ (fun _ : Fin d ↦ I₁) := by
      rintro _ ⟨u, hu, rfl⟩ i _
      dsimp only [Pi.add_apply, I₁, Set.mem_Icc]
      have hui : -1 ≤ u i ∧ u i ≤ 1 := hu.1 i (Set.mem_univ i)
      have hbi : -R ≤ b i ∧ b i ≤ R := abs_le.mp (hR π hπ i)
      exact ⟨by linarith, by linarith⟩
    have h_box_le : ENNReal.ofReal (c₀ ^ d) * (volume.restrict I_box).map baseShift A ≤
        γ₀ ((fun u ↦ b + u) '' T) := by
      calc ENNReal.ofReal (c₀ ^ d) * (volume.restrict I_box).map baseShift A
          = ENNReal.ofReal c₀ ^ d * volume ((fun u ↦ b + u) '' T) := by
              rw [ENNReal.ofReal_pow (le_of_lt hc₀_pos),
                Measure.map_apply h_base_meas hA, Measure.restrict_apply (hA.preimage h_base_meas),
                Set.inter_comm,
                show (fun u ↦ b + u) '' T = (fun u ↦ (-b) + u) ⁻¹' T by
                  ext u; simp [add_comm],
                measure_preimage_add volume (-b) T]
        _ = (Measure.pi (fun _ : Fin d ↦ ν₁)) ((fun u ↦ b + u) '' T) := by
              rw [h_pi_ν₁, smul_apply, smul_eq_mul,
                Measure.restrict_apply' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
                Set.inter_eq_left.mpr h_img_box]
        _ ≤ γ₀ ((fun u ↦ b + u) '' T) :=
              measure_pi_mono_fin (fun _ : Fin d ↦ h_1d) _
    have h_enn : ENNReal.ofReal (α * (ν A).toReal) ≤
        γ₀ ((gaussianAffineHomeo μ hS) ⁻¹' {r | relativeShift π (expVec r) ∈ A}) := by
      rw [ENNReal.ofReal_mul (le_of_lt hα_pos),
        ENNReal.ofReal_toReal (measure_ne_top ν A),
        show ENNReal.ofReal α * ν A =
          ENNReal.ofReal (c₀ ^ d) * (volume.restrict I_box).map baseShift A by
          dsimp only [α, ν]
          rw [ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * c₀),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_pow,
            smul_apply, smul_eq_mul, ← mul_assoc,
            show (2 : ℝ≥0∞) ^ d * ENNReal.ofReal c₀ ^ d * 2⁻¹ ^ d =
              ((2 : ℝ≥0∞) * 2⁻¹) ^ d * ENNReal.ofReal c₀ ^ d by ring,
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul,
            ENNReal.ofReal_pow (le_of_lt hc₀_pos)]]
      exact le_trans h_box_le (measure_mono h_sub)
    rw [← ENNReal.toReal_ofReal (mul_nonneg (le_of_lt hα_pos) ENNReal.toReal_nonneg)]
    exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top γ₀ _)).mpr h_enn
  set η := min (α / 2) (1 / 2)
  refine ⟨η, ⟨lt_min (half_pos hα_pos) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩, fun A hA π hπ π' hπ' ↦ ?_⟩
  have h_compl : (gaussianReturnLaw μ S).real {r | relativeShift π (expVec r) ∈ A} +
      (gaussianReturnLaw μ S).real {r | relativeShift π (expVec r) ∈ Aᶜ} = 1 := by
    have h_disj : Disjoint {r | relativeShift π (expVec r) ∈ A}
        {r | relativeShift π (expVec r) ∈ Aᶜ} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1
    have h_union : {r | relativeShift π (expVec r) ∈ A} ∪
        {r | relativeShift π (expVec r) ∈ Aᶜ} = Set.univ := by ext r; simp [em]
    have h_m2 : MeasurableSet {r | relativeShift π (expVec r) ∈ Aᶜ} :=
      hA.compl.preimage
        (measurable_relativeShift_expVec.comp (measurable_const.prodMk measurable_id))
    rw [← measureReal_union h_disj h_m2, h_union, probReal_univ]
  have h1 := h_minor Aᶜ hA.compl π hπ
  have h2 := h_minor A hA π' hπ'
  have hν_sum : ν.real A + ν.real Aᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hA.compl, Set.union_compl_self, probReal_univ]
  have hη_le : η ≤ α := le_trans (min_le_left _ _) (half_le_self (le_of_lt hα_pos))
  nlinarith

/-- Canonical i.i.d. product probability measure for the three-dimensional correlated Gaussian
log-return sequence $\{r(t)\}_{t \in \mathbb{N}}$ in Example 6.2 (`\eqref{eq:3dim1}`). -/
noncomputable def example2Measure : Measure (ℕ → Fin 3 → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReturnLaw example2Mean example2Cov)

instance isProbabilityMeasure_example2Measure : IsProbabilityMeasure example2Measure := by
  unfold example2Measure
  infer_instance

/-- Coordinate log-return process $r(t)(\omega) = \omega(t)$ on the canonical Gaussian product
space of Example 6.2. -/
def example2Return (t : ℕ) (ω : ℕ → Fin 3 → ℝ) : Fin 3 → ℝ := ω t

/-- Verification of standing assumption `\eqref{A.1}` for the three-asset correlated Gaussian
model of Example 6.2 (`main.tex:789`). -/
theorem isValidLogReturnModel_example2 :
    IsValidLogReturnModel example2Measure 3 example2Gamma example2Return :=
  isValidLogReturnModel_of_gaussian example2Measure example2Mean example2Cov example2Gamma
    (fun t ↦ measurable_pi_apply t)
    (iIndepFun_infinitePi fun _ ↦ measurable_id)
    (fun t ↦
      { aemeasurable_fst := (measurable_pi_apply t).aemeasurable
        aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
        map_eq := by
          simp only [example2Measure]
          change Measure.map (fun ω : ℕ → Fin 3 → ℝ ↦ ω t) _ =
            Measure.map (fun ω : ℕ → Fin 3 → ℝ ↦ ω 0) _
          rw [Measure.infinitePi_map_eval
              (fun _ : ℕ ↦ gaussianReturnLaw example2Mean example2Cov) t,
            Measure.infinitePi_map_eval
              (fun _ : ℕ ↦ gaussianReturnLaw example2Mean example2Cov) 0] })
    (by
      simp only [example2Measure]
      exact Measure.infinitePi_map_eval
        (fun _ : ℕ ↦ gaussianReturnLaw example2Mean example2Cov) 0)

/-- Full support on $\mathbb{R}^3$ for the single-period Gaussian return law in Example 6.2
(`main.tex:789`). -/
theorem example2_fullSupport {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < gaussianReturnLaw example2Mean example2Cov U :=
  gaussianReturnLaw_fullSupport example2Mean example2Cov_posDef hU hne

/-- Markowitz quadratic objective $\pi^T \mu + \frac{\gamma}{2} \pi^T \Sigma \pi$ from
`\eqref{eq:ex2:markowitz}` (`main.tex:804`) in Example 6.2. -/
noncomputable def example2MarkowitzObj (π : Fin 3 → ℝ) : ℝ :=
  π ⬝ᵥ example2Mean + (example2Gamma / 2) * (π ⬝ᵥ (example2Cov *ᵥ π))

lemma example2MarkowitzObj_def (π : Fin 3 → ℝ) :
    example2MarkowitzObj π =
      π ⬝ᵥ example2Mean + (example2Gamma / 2) * (π ⬝ᵥ (example2Cov *ᵥ π)) :=
  rfl

/-- Exact rational optimal Markowitz portfolio
$\pi^* = (83/224, 45/112, 51/224) \approx (0.3705357, 0.4017857, 0.2276786)$ in Example 6.2
(`main.tex:806`). -/
noncomputable def example2MarkowitzOpt : Fin 3 → ℝ := ![83 / 224, 45 / 112, 51 / 224]

lemma example2MarkowitzOpt_mem_portfolioSimplex :
    example2MarkowitzOpt ∈ PortfolioSimplex 3 := by
  rw [mem_portfolioSimplex_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [example2MarkowitzOpt] <;> norm_num
  · simp [Fin.sum_univ_three, example2MarkowitzOpt]
    norm_num

/-- Exact quadratic completion identity around $\pi^* = (83/224, 45/112, 51/224)$ on the
portfolio simplex $\mathcal{S}$: for every $\pi \in \mathcal{S}$,
$f(\pi^*) - f(\pi) = \frac{5}{2} (\pi - \pi^*)^T \Sigma (\pi - \pi^*)$. -/
lemma example2MarkowitzObj_sub_eq {π : Fin 3 → ℝ} (hπ : π ∈ PortfolioSimplex 3) :
    example2MarkowitzObj example2MarkowitzOpt - example2MarkowitzObj π =
      (5 / 2 : ℝ) *
        ((π - example2MarkowitzOpt) ⬝ᵥ (example2Cov *ᵥ (π - example2MarkowitzOpt))) := by
  have hsum : π 0 + π 1 + π 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using sum_eq_one_of_mem_portfolioSimplex hπ
  simp [example2MarkowitzObj_def, dotProduct, mulVec, Fin.sum_univ_three, example2Mean,
    example2Cov, example2Gamma, example2MarkowitzOpt]
  linear_combination (-13 / 112000 : ℝ) * hsum

/-- Global optimality of $\pi^* = (83/224, 45/112, 51/224)$ on $\mathcal{S}$ for the Markowitz
maximization problem in Example 6.2 (`main.tex:804-806`). -/
theorem example2MarkowitzObj_le_of_mem_portfolioSimplex {π : Fin 3 → ℝ}
    (hπ : π ∈ PortfolioSimplex 3) :
    example2MarkowitzObj π ≤ example2MarkowitzObj example2MarkowitzOpt := by
  have h_diff := example2MarkowitzObj_sub_eq hπ
  have h_nonneg : 0 ≤ (π - example2MarkowitzOpt) ⬝ᵥ (example2Cov *ᵥ (π - example2MarkowitzOpt)) :=
    by simpa using example2Cov_posDef.posSemidef.dotProduct_mulVec_nonneg (π - example2MarkowitzOpt)
  linarith

/-- Uniqueness of the global Markowitz maximizer $\pi^* = (83/224, 45/112, 51/224)$ on
$\mathcal{S}$ in Example 6.2. -/
theorem eq_example2MarkowitzOpt_of_example2MarkowitzObj_eq {π : Fin 3 → ℝ}
    (hπ : π ∈ PortfolioSimplex 3)
    (heq : example2MarkowitzObj π = example2MarkowitzObj example2MarkowitzOpt) :
    π = example2MarkowitzOpt := by
  have h_diff := example2MarkowitzObj_sub_eq hπ
  rw [heq, sub_self] at h_diff
  have h_zero : (π - example2MarkowitzOpt) ⬝ᵥ (example2Cov *ᵥ (π - example2MarkowitzOpt)) = 0 := by
    linarith
  by_contra hne
  have h_pos := example2Cov_dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

/-- **Erratum counterexample for `\eqref{eq:ex2:markowitz}` (`main.tex:804`)**: under the literal
$\arg\min$ written in `\eqref{eq:ex2:markowitz}` with $\gamma = -5$, the vertex
$(1, 0, 0) \in \mathcal{S}$ attains $-0.0035$, strictly smaller than the value $941/896000$
attained at $\pi^* = (83/224, 45/112, 51/224)$, confirming that `\eqref{eq:ex2:markowitz}` is a
sign typo for $\arg\max$. -/
theorem example2MarkowitzOpt_not_minimizer :
    (![1, 0, 0] : Fin 3 → ℝ) ∈ PortfolioSimplex 3 ∧
      example2MarkowitzObj ![1, 0, 0] < example2MarkowitzObj example2MarkowitzOpt := by
  refine ⟨?_, ?_⟩
  · rw [mem_portfolioSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp
    · simp [Fin.sum_univ_three]
  · simp [example2MarkowitzObj_def, dotProduct, mulVec, Fin.sum_univ_three,
      example2Mean, example2Cov, example2Gamma, example2MarkowitzOpt]
    norm_num

end Example2

end Papers.arxiv_2201_02828
