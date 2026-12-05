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

public import Papers.arxiv_2201_02828.ControlObjective

import PaperLib.MeasureTheory.Constructions.MeasurableSelection
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Basic
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Bellman Verification Kernel, Finite-Horizon Bounds, and Measurable Selectors

This module formalizes finite-horizon exponential integrability, the Bellman verification upper
bound, measurable Bellman selector existence via Kuratowski–Ryll-Nardzewski selection, and optimal
Markov strategy attainment for both the recursive Bellman equation `\eqref{eq:iteration}` (Theorem
4.2) and the stationary Bellman equation `\eqref{eq:Bellman0.2}` (Theorems 4.3 and 5.3) of
Marcin Pitera and Łukasz Stettner, *"Discrete-time risk sensitive portfolio optimization with
proportional transaction costs"* (`arXiv:2201.02828v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_02828.bellmanKernel`: single-step Bellman kernel
  $\mu^\gamma(\ln \langle \pi', w(1)\rangle + \ln s(\pi, \pi') + \gamma^{-1} v'(G(\pi', w(1))))$.
- `Papers.arxiv_2201_02828.integrable_exp_sum_stepLogWealth`,
  `Papers.arxiv_2201_02828.integrable_exp_sum_stepLogWealth_add_v`: finite-horizon exponential
  integrability for admissible strategies and bounded Borel value functions.
- `Papers.arxiv_2201_02828.bellman_verification_upper`,
  `Papers.arxiv_2201_02828.longRunObjective_le_of_satisfiesRecursiveBellman`: Bellman
  verification upper bounds for `\eqref{eq:iteration}`.
- `Papers.arxiv_2201_02828.exists_measurable_bellmanSelector`: existence of Borel measurable
  Bellman selectors on $\mathcal{S}$ via Kuratowski–Ryll-Nardzewski selection.

## Source correspondence

- Recursive Bellman verification upper bounds and selectors (`main.tex:463-501`):
  `bellman_verification_upper`, `longRunObjective_le_of_satisfiesRecursiveBellman`,
  `exists_measurable_bellmanSelector`
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2201_02828

/-! ### 1. Bellman kernel, simplex continuity, and uniform bounds -/

section BellmanKernel

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Single-step Bellman kernel
$\mu^\gamma(\ln \langle \pi', e^{r_1}\rangle + \ln s(\pi, \pi') +
\gamma^{-1} v'(G(\pi', e^{r_1})))$. -/
@[expose] noncomputable def bellmanKernel (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ) (γ : ℝ)
    (r₁ : Ω → Fin d → ℝ) (v' : (Fin d → ℝ) → ℝ) (π π' : Fin d → ℝ) : ℝ :=
  entropicUtility P γ (fun ω ↦
    Real.log (π' ⬝ᵥ expVec (r₁ ω)) + Real.log (capitalDecay c h π π') +
      γ⁻¹ * v' (relativeShift π' (expVec (r₁ ω))))

lemma bellmanKernel_def (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ) (γ : ℝ)
    (r₁ : Ω → Fin d → ℝ) (v' : (Fin d → ℝ) → ℝ) (π π' : Fin d → ℝ) :
    bellmanKernel P c h γ r₁ v' π π' = entropicUtility P γ (fun ω ↦
      Real.log (π' ⬝ᵥ expVec (r₁ ω)) + Real.log (capitalDecay c h π π') +
        γ⁻¹ * v' (relativeShift π' (expVec (r₁ ω)))) := rfl

lemma exists_abs_bound_of_continuousOn_portfolioSimplex {d : ℕ}
    {v : (Fin d → ℝ) → ℝ} (hv : ContinuousOn v (PortfolioSimplex d)) :
    ∃ B : ℝ, ∀ π ∈ PortfolioSimplex d, |v π| ≤ B :=
  let ⟨B, hB⟩ := ((isCompact_portfolioSimplex d).image_of_continuousOn hv.abs).bddAbove
  ⟨B, fun _ hπ ↦ hB (Set.mem_image_of_mem _ hπ)⟩

lemma measurable_domRestrict_of_continuousOn {d : ℕ} {v : (Fin d → ℝ) → ℝ}
    (hv : ContinuousOn v (PortfolioSimplex d)) :
    Measurable ((PortfolioSimplex d).domRestrict v) :=
  (continuousOn_iff_continuous_domRestrict.mp hv).measurable

private lemma integrable_exp_mul_add_const {P : Measure Ω} {γ c : ℝ} {f : Ω → ℝ}
    (hf : Integrable (fun ω ↦ Real.exp (γ * f ω)) P) :
    Integrable (fun ω ↦ Real.exp (γ * (f ω + c))) P := by
  have h_eq : (fun ω ↦ Real.exp (γ * (f ω + c))) = fun ω ↦ Real.exp (γ * c) * Real.exp (γ * f ω) :=
    funext fun ω ↦ by rw [mul_add, ← Real.exp_add, add_comm]
  rw [h_eq]; exact hf.const_mul _

private lemma mul_inv_mul_le_of_abs_le {γ x B : ℝ} (hx : |x| ≤ B) : γ * (γ⁻¹ * x) ≤ B := by
  by_cases hγ0 : γ = 0
  · subst hγ0; simp [(abs_nonneg x).trans hx]
  · rw [← mul_assoc, mul_inv_cancel₀ hγ0, one_mul]; exact (le_abs_self x).trans hx

private lemma measurable_log_dotProduct_expVec {α : Type*} [MeasurableSpace α] {d : ℕ}
    {f g : α → Fin d → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ Real.log (f a ⬝ᵥ expVec (g a))) :=
  Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).comp hf).mul
      (Real.continuous_exp.measurable.comp ((measurable_pi_apply i).comp hg)))

private lemma measurable_shift_subtype {α : Type*} [MeasurableSpace α] {d : ℕ}
    {f g : α → Fin d → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfS : ∀ a, f a ∈ PortfolioSimplex d) :
    Measurable (fun a ↦ (⟨relativeShift (f a) (expVec (g a)),
      relativeShift_expVec_mem_portfolioSimplex (hfS a) (g a)⟩ : PortfolioSimplex d)) :=
  (measurable_relativeShift_expVec.comp (hf.prodMk hg)).subtype_mk

private lemma measurable_capitalDecay_comp {α : Type*} [MeasurableSpace α]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h)
    {f g : α → Fin d → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfS : ∀ a, f a ∈ PortfolioSimplex d) (hgS : ∀ a, g a ∈ PortfolioSimplex d) :
    Measurable (fun a ↦ capitalDecay c h (f a) (g a)) := by
  classical
  let S2 : Set ((Fin d → ℝ) × (Fin d → ℝ)) := PortfolioSimplex d ×ˢ PortfolioSimplex d
  have hS2 : MeasurableSet S2 :=
    ((isClosed_portfolioSimplex d).prod (isClosed_portfolioSimplex d)).measurableSet
  have h_pw : Measurable (S2.piecewise
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ capitalDecay c h p.1 p.2) (fun _ ↦ 0)) :=
    (continuousOn_capitalDecay hch).measurable_piecewise continuousOn_const hS2
  have h_eq : (fun a ↦ capitalDecay c h (f a) (g a)) = fun a ↦ S2.piecewise
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ capitalDecay c h p.1 p.2) (fun _ ↦ 0) (f a, g a) :=
    funext fun a ↦ by
      simp only [Set.piecewise, S2, Set.mem_prod, hfS a, hgS a, and_self, ↓reduceIte]
  rw [h_eq]; exact h_pw.comp (hf.prodMk hg)

private lemma integrable_exp_r_minMax {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {γ : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    {r₁ : Ω → Fin d → ℝ} (hr₁ : IdentDistrib r₁ (r 0) P P) :
    Integrable (fun ω ↦ Real.exp (γ * minLogReturn (r₁ ω))) P ∧
      Integrable (fun ω ↦ Real.exp (γ * maxLogReturn (r₁ ω))) P := by
  have hγ_mem : γ ∈ Set.Icc (min 0 γ) (max 0 γ) := ⟨min_le_right 0 γ, le_max_right 0 γ⟩
  exact ⟨(hr₁.comp (Real.continuous_exp.measurable.comp
      (measurable_minLogReturn.const_mul γ))).integrable_iff.mpr
      (hr.integrable_exp_minLogReturn (δ := γ) hγ_mem),
    (hr₁.comp (Real.continuous_exp.measurable.comp
      (measurable_maxLogReturn.const_mul γ))).integrable_iff.mpr
      (hr.integrable_exp_maxLogReturn (δ := γ) hγ_mem)⟩

private lemma entropicUtility_comp_identDistrib {P : Measure Ω} {d : ℕ} {γ : ℝ} (hγ : γ ≠ 0)
    {r₁ r₂ : Ω → Fin d → ℝ} (hr₁ : Measurable r₁) (hr₂ : Measurable r₂)
    (h_id : IdentDistrib r₁ r₂ P P) {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) :
    entropicUtility P γ (fun ω ↦ f (r₁ ω)) = entropicUtility P γ (fun ω ↦ f (r₂ ω)) := by
  rw [entropicUtility_eq_inv_mul_log P hγ, entropicUtility_eq_inv_mul_log P hγ]
  have hm : Measurable (fun u : Fin d → ℝ ↦ Real.exp (γ * f u)) :=
    Real.continuous_exp.measurable.comp (hf.const_mul γ)
  rw [← integral_map hr₁.aemeasurable hm.aestronglyMeasurable,
    ← integral_map hr₂.aemeasurable hm.aestronglyMeasurable, h_id.map_eq]

private lemma measurable_bellmanStepArg {d : ℕ} {c h : Fin d → ℝ} {γ : ℝ}
    {r₁ : Ω → Fin d → ℝ} (hr₁ : Measurable r₁) {v' : (Fin d → ℝ) → ℝ}
    (hv' : Measurable ((PortfolioSimplex d).domRestrict v'))
    (π : Fin d → ℝ) {π' : Fin d → ℝ} (hπ' : π' ∈ PortfolioSimplex d) :
    Measurable (fun ω ↦ Real.log (π' ⬝ᵥ expVec (r₁ ω)) + Real.log (capitalDecay c h π π') +
      γ⁻¹ * v' (relativeShift π' (expVec (r₁ ω)))) :=
  ((measurable_log_dotProduct_expVec measurable_const hr₁).add measurable_const).add
    ((hv'.comp (measurable_shift_subtype measurable_const hr₁ fun _ ↦ hπ')).const_mul γ⁻¹)

private lemma exp_mul_add_le_exp_max {γ lo x hi t B : ℝ}
    (hlo : lo ≤ x) (hhi : x ≤ hi) (ht : t ≤ B) :
    Real.exp (γ * x + t) ≤ Real.exp B * (Real.exp (γ * lo) + Real.exp (γ * hi)) := by
  have hγx : γ * x ≤ max (γ * lo) (γ * hi) := by
    rcases le_total γ 0 with hγ | hγ
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left hlo hγ)
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hhi hγ)
  calc Real.exp (γ * x + t)
      ≤ Real.exp (B + max (γ * lo) (γ * hi)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp B * Real.exp (max (γ * lo) (γ * hi)) := Real.exp_add _ _
    _ ≤ Real.exp B * (Real.exp (γ * lo) + Real.exp (γ * hi)) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
        rcases le_total (γ * lo) (γ * hi) with h | h
        · rw [max_eq_right h]; linarith [Real.exp_pos (γ * lo)]
        · rw [max_eq_left h]; linarith [Real.exp_pos (γ * hi)]

private lemma exp_mul_step_add_le {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h)
    {γ B : ℝ} {π π' u : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) (hπ' : π' ∈ PortfolioSimplex d)
    {t : ℝ} (ht : t ≤ B) :
    Real.exp (γ * (Real.log (π' ⬝ᵥ expVec u) + Real.log (capitalDecay c h π π')) + t) ≤
      Real.exp (B + |γ * Real.log (capitalDecayLowerBound c h)|) *
        (Real.exp (γ * minLogReturn u) + Real.exp (γ * maxLogReturn u)) := by
  have h1 := exp_mul_add_le_exp_max (γ := γ) (minLogReturn_add_log_lower_le_step hch hπ hπ' u)
    (step_le_maxLogReturn hch hπ hπ' u) ht
  let a : ℝ := |γ * Real.log (capitalDecayLowerBound c h)|
  have h_lo : Real.exp (γ * (minLogReturn u + Real.log (capitalDecayLowerBound c h))) ≤
      Real.exp a * Real.exp (γ * minLogReturn u) := by
    rw [mul_add, Real.exp_add, mul_comm (Real.exp (γ * minLogReturn u))]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_abs_self _))
      (le_of_lt (Real.exp_pos _))
  have h_hi : Real.exp (γ * maxLogReturn u) ≤ Real.exp a * Real.exp (γ * maxLogReturn u) :=
    le_mul_of_one_le_left (le_of_lt (Real.exp_pos _)) (Real.one_le_exp (abs_nonneg _))
  calc _ ≤ Real.exp B * (Real.exp (γ * (minLogReturn u + Real.log (capitalDecayLowerBound c h))) +
          Real.exp (γ * maxLogReturn u)) := h1
    _ ≤ Real.exp B * (Real.exp a * (Real.exp (γ * minLogReturn u) +
          Real.exp (γ * maxLogReturn u))) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (Real.exp_pos _))
    _ = Real.exp (B + a) * (Real.exp (γ * minLogReturn u) + Real.exp (γ * maxLogReturn u)) := by
        rw [Real.exp_add, mul_assoc]

private lemma integrable_exp_bellmanKernelArg {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ}
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) {r₁ : Ω → Fin d → ℝ}
    (hr₁_meas : Measurable r₁) (hr₁ : IdentDistrib r₁ (r 0) P P) {v' : (Fin d → ℝ) → ℝ}
    (hv'_meas : Measurable ((PortfolioSimplex d).domRestrict v')) {B : ℝ}
    (hv'_bdd : ∀ x ∈ PortfolioSimplex d, |v' x| ≤ B) {π π' : Fin d → ℝ}
    (hπ : π ∈ PortfolioSimplex d) (hπ' : π' ∈ PortfolioSimplex d) :
    Integrable (fun ω ↦ Real.exp (γ * (Real.log (π' ⬝ᵥ expVec (r₁ ω)) +
      Real.log (capitalDecay c h π π') + γ⁻¹ * v' (relativeShift π' (expVec (r₁ ω)))))) P := by
  obtain ⟨h_min_int, h_max_int⟩ := integrable_exp_r_minMax hr hr₁
  refine ((h_min_int.add h_max_int).const_mul
    (Real.exp (B + |γ * Real.log (capitalDecayLowerBound c h)|))).mono'
    (Real.continuous_exp.measurable.comp
      ((measurable_bellmanStepArg hr₁_meas hv'_meas π hπ').const_mul γ)).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_add]
  exact exp_mul_step_add_le hch hπ hπ'
    (mul_inv_mul_le_of_abs_le (hv'_bdd _ (relativeShift_expVec_mem_portfolioSimplex hπ' (r₁ ω))))

private lemma bellmanKernel_bounds {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ ≠ 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) {r₁ : Ω → Fin d → ℝ}
    (hr₁_meas : Measurable r₁) (hr₁ : IdentDistrib r₁ (r 0) P P) {v' : (Fin d → ℝ) → ℝ}
    (hv'_meas : Measurable ((PortfolioSimplex d).domRestrict v')) {B : ℝ}
    (hv'_bdd : ∀ x ∈ PortfolioSimplex d, |v' x| ≤ B) {π π' : Fin d → ℝ}
    (hπ : π ∈ PortfolioSimplex d) (hπ' : π' ∈ PortfolioSimplex d) :
    entropicUtility P γ (fun ω ↦ minLogReturn (r 0 ω)) +
        Real.log (capitalDecayLowerBound c h) - |γ|⁻¹ * B ≤ bellmanKernel P c h γ r₁ v' π π' ∧
      bellmanKernel P c h γ r₁ v' π π' ≤
        entropicUtility P γ (fun ω ↦ maxLogReturn (r 0 ω)) + |γ|⁻¹ * B := by
  obtain ⟨h_min_int, h_max_int⟩ := integrable_exp_r_minMax hr hr₁
  have h_mid_int := integrable_exp_bellmanKernelArg hch hr hr₁_meas hr₁ hv'_meas hv'_bdd hπ hπ'
  have h_inv_bd : ∀ ω, |γ⁻¹ * v' (relativeShift π' (expVec (r₁ ω)))| ≤ |γ|⁻¹ * B := fun ω ↦ by
    rw [abs_mul, abs_inv]
    exact mul_le_mul_of_nonneg_left
      (hv'_bdd _ (relativeShift_expVec_mem_portfolioSimplex hπ' (r₁ ω)))
      (inv_nonneg.mpr (abs_nonneg γ))
  have h_mu_lo := entropicUtility_mono P hγ
    (integrable_exp_mul_add_const (c := Real.log (capitalDecayLowerBound c h) - |γ|⁻¹ * B)
      h_min_int)
    h_mid_int fun ω ↦ by
      linarith [minLogReturn_add_log_lower_le_step hch hπ hπ' (r₁ ω), (abs_le.mp (h_inv_bd ω)).1]
  rw [entropicUtility_add_const P hγ h_min_int _,
    entropicUtility_comp_identDistrib hγ hr₁_meas (hr.measurable 0) hr₁
      measurable_minLogReturn] at h_mu_lo
  have h_mu_hi := entropicUtility_mono P hγ h_mid_int
    (integrable_exp_mul_add_const (c := |γ|⁻¹ * B) h_max_int) fun ω ↦ by
      linarith [step_le_maxLogReturn hch hπ hπ' (r₁ ω), (abs_le.mp (h_inv_bd ω)).2]
  rw [entropicUtility_add_const P hγ h_max_int _,
    entropicUtility_comp_identDistrib hγ hr₁_meas (hr.measurable 0) hr₁
      measurable_maxLogReturn] at h_mu_hi
  rw [bellmanKernel_def]; exact ⟨by linarith, h_mu_hi⟩

private lemma bddAbove_bellmanKernel {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ ≠ 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) {r₁ : Ω → Fin d → ℝ}
    (hr₁_meas : Measurable r₁) (hr₁ : IdentDistrib r₁ (r 0) P P) {v' : (Fin d → ℝ) → ℝ}
    (hv'_meas : Measurable ((PortfolioSimplex d).domRestrict v'))
    {B : ℝ} (hv'_bdd : ∀ x ∈ PortfolioSimplex d, |v' x| ≤ B)
    {π : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) :
    BddAbove ((fun π' ↦ bellmanKernel P c h γ r₁ v' π π') '' PortfolioSimplex d) :=
  ⟨entropicUtility P γ (fun ω ↦ maxLogReturn (r 0 ω)) + |γ|⁻¹ * B, by
    rintro _ ⟨_, hπ', rfl⟩
    exact (bellmanKernel_bounds hch hγ hr hr₁_meas hr₁ hv'_meas hv'_bdd hπ hπ').2⟩

lemma satisfiesRecursiveBellman_congr_identDistrib {P : Measure Ω}
    {d : ℕ} {c h : Fin d → ℝ} {γ : ℝ} (hγ : γ ≠ 0) {r₁ r₂ : Ω → Fin d → ℝ}
    (hr₁ : Measurable r₁) (hr₂ : Measurable r₂) (h_id : IdentDistrib r₁ r₂ P P)
    {lam : ℕ → ℝ} {v : ℕ → (Fin d → ℝ) → ℝ}
    (hv_meas : ∀ n, Measurable ((PortfolioSimplex d).domRestrict (v n)))
    (hsol : SatisfiesRecursiveBellman P c h γ r₁ lam v) :
    SatisfiesRecursiveBellman P c h γ r₂ lam v := by
  intro n π hπ
  have h_eq : ∀ π' ∈ PortfolioSimplex d,
      bellmanKernel P c h γ r₁ (v (n + 1)) π π' =
        bellmanKernel P c h γ r₂ (v (n + 1)) π π' := fun π' hπ' ↦
    entropicUtility_comp_identDistrib hγ hr₁ hr₂ h_id
      (measurable_bellmanStepArg measurable_id (hv_meas (n + 1)) π hπ')
  have h_img :
      ((fun π' ↦ bellmanKernel P c h γ r₁ (v (n + 1)) π π') '' PortfolioSimplex d) =
        ((fun π' ↦ bellmanKernel P c h γ r₂ (v (n + 1)) π π') '' PortfolioSimplex d) := by
    ext y; exact ⟨fun ⟨π', hπ', hy⟩ ↦ ⟨π', hπ', hy ▸ (h_eq π' hπ').symm⟩,
      fun ⟨π', hπ', hy⟩ ↦ ⟨π', hπ', hy ▸ h_eq π' hπ'⟩⟩
  have hsol' := hsol n π hπ
  change v n π + lam n = γ * sSup ((fun π' ↦ bellmanKernel P c h γ r₁ (v (n + 1)) π π') ''
    PortfolioSimplex d) at hsol'
  rwa [h_img] at hsol'

private lemma integrable_exp_tiltTerm {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {γ : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    {r₁ : Ω → Fin d → ℝ} (hr₁_meas : Measurable r₁) (hr₁ : IdentDistrib r₁ (r 0) P P)
    {v' : (Fin d → ℝ) → ℝ} (hv'_meas : Measurable ((PortfolioSimplex d).domRestrict v'))
    {B : ℝ} (hv'_bdd : ∀ x ∈ PortfolioSimplex d, |v' x| ≤ B)
    {π' : Fin d → ℝ} (hπ' : π' ∈ PortfolioSimplex d) :
    Integrable (fun ω ↦ Real.exp (γ * Real.log (π' ⬝ᵥ expVec (r₁ ω)) +
      v' (relativeShift π' (expVec (r₁ ω))))) P := by
  obtain ⟨h_min_int, h_max_int⟩ := integrable_exp_r_minMax hr hr₁
  refine ((h_min_int.add h_max_int).const_mul (Real.exp B)).mono'
    (Real.continuous_exp.measurable.comp
      (((measurable_log_dotProduct_expVec measurable_const hr₁_meas).const_mul γ).add
        (hv'_meas.comp (measurable_shift_subtype measurable_const hr₁_meas
          fun _ ↦ hπ')))).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_mul_add_le_exp_max (minLogReturn_le_log_dotProduct_expVec hπ' (r₁ ω))
    (log_dotProduct_expVec_le_maxLogReturn hπ' (r₁ ω))
    ((le_abs_self _).trans (hv'_bdd _ (relativeShift_expVec_mem_portfolioSimplex hπ' (r₁ ω))))

private lemma bellmanKernel_eq_log_decay_add {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] (c h : Fin d → ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) {r₁ : Ω → Fin d → ℝ}
    (hr₁_meas : Measurable r₁) (hr₁ : IdentDistrib r₁ (r 0) P P) {v' : (Fin d → ℝ) → ℝ}
    (hv'_meas : Measurable ((PortfolioSimplex d).domRestrict v')) {B : ℝ}
    (hv'_bdd : ∀ x ∈ PortfolioSimplex d, |v' x| ≤ B) (π : Fin d → ℝ) {π' : Fin d → ℝ}
    (hπ' : π' ∈ PortfolioSimplex d) :
    bellmanKernel P c h γ r₁ v' π π' = Real.log (capitalDecay c h π π') +
      γ⁻¹ * Real.log (∫ ω, Real.exp (γ * Real.log (π' ⬝ᵥ expVec (r₁ ω)) +
        v' (relativeShift π' (expVec (r₁ ω)))) ∂P) := by
  have hint := integrable_exp_tiltTerm hr hr₁_meas hr₁ hv'_meas hv'_bdd hπ'
  have h_fac : (fun ω ↦ Real.exp (γ * (Real.log (π' ⬝ᵥ expVec (r₁ ω)) +
      Real.log (capitalDecay c h π π') + γ⁻¹ * v' (relativeShift π' (expVec (r₁ ω)))))) =
      fun ω ↦ Real.exp (γ * Real.log (capitalDecay c h π π')) *
        Real.exp (γ * Real.log (π' ⬝ᵥ expVec (r₁ ω)) +
          v' (relativeShift π' (expVec (r₁ ω)))) := by
    ext ω; rw [← Real.exp_add]; congr 1
    calc _ = γ * Real.log (capitalDecay c h π π') + (γ * Real.log (π' ⬝ᵥ expVec (r₁ ω)) +
          (γ * γ⁻¹) * v' (relativeShift π' (expVec (r₁ ω)))) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hγ, one_mul]
  rw [bellmanKernel_def, entropicUtility_eq_inv_mul_log P hγ, h_fac, integral_const_mul,
    Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (integral_exp_pos hint)), Real.log_exp,
    mul_add, ← mul_assoc, inv_mul_cancel₀ hγ, one_mul]

private lemma continuousOn_bellmanKernel {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ ≠ 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) {r₁ : Ω → Fin d → ℝ}
    (hr₁_meas : Measurable r₁) (hr₁ : IdentDistrib r₁ (r 0) P P) {v' : (Fin d → ℝ) → ℝ}
    (hv'_cont : ContinuousOn v' (PortfolioSimplex d)) :
    ContinuousOn (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ bellmanKernel P c h γ r₁ v' p.1 p.2)
      (PortfolioSimplex d ×ˢ PortfolioSimplex d) := by
  obtain ⟨B, hv'_bdd⟩ := exists_abs_bound_of_continuousOn_portfolioSimplex hv'_cont
  have hv'_meas := measurable_domRestrict_of_continuousOn hv'_cont
  have h_int_cont : Continuous fun π' : PortfolioSimplex d ↦
      ∫ ω, Real.exp (γ * Real.log (π'.1 ⬝ᵥ expVec (r₁ ω)) +
        v' (relativeShift π'.1 (expVec (r₁ ω)))) ∂P := by
    rw [continuous_iff_seqContinuous]; intro u π₀ hu
    obtain ⟨h_min_int, h_max_int⟩ := integrable_exp_r_minMax hr hr₁
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ Real.exp B *
        (Real.exp (γ * minLogReturn (r₁ ω)) + Real.exp (γ * maxLogReturn (r₁ ω))))
      (fun n ↦ (integrable_exp_tiltTerm hr hr₁_meas hr₁ hv'_meas hv'_bdd
        (u n).2).aestronglyMeasurable)
      ((h_min_int.add h_max_int).const_mul (Real.exp B)) ?_ ?_
    · intro n; filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact exp_mul_add_le_exp_max (minLogReturn_le_log_dotProduct_expVec (u n).2 (r₁ ω))
        (log_dotProduct_expVec_le_maxLogReturn (u n).2 (r₁ ω))
        ((le_abs_self _).trans
          (hv'_bdd _ (relativeShift_expVec_mem_portfolioSimplex (u n).2 (r₁ ω))))
    · filter_upwards with ω
      have hu_val : Tendsto (fun n ↦ (u n).1) atTop (nhds π₀.1) :=
        continuous_subtype_val.continuousAt.tendsto.comp hu
      have h_log : Tendsto (fun n ↦ γ * Real.log ((u n).1 ⬝ᵥ expVec (r₁ ω))) atTop
          (nhds (γ * Real.log (π₀.1 ⬝ᵥ expVec (r₁ ω)))) :=
        tendsto_const_nhds.mul ((Real.continuousAt_log
          (ne_of_gt (dotProduct_expVec_pos π₀.2 (r₁ ω)))).tendsto.comp
          ((continuous_finsetSum Finset.univ fun i _ ↦
            (continuous_apply i).mul continuous_const).continuousAt.tendsto.comp hu_val))
      have h_shift : Tendsto (fun n ↦ relativeShift (u n).1 (expVec (r₁ ω)))
          atTop (nhds (relativeShift π₀.1 (expVec (r₁ ω)))) :=
        ((continuousOn_relativeShift_expVec (r₁ ω)).continuousWithinAt π₀.2).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_val
            (Eventually.of_forall fun n ↦ (u n).2))
      have hv_lim : Tendsto (fun n ↦ v' (relativeShift (u n).1 (expVec (r₁ ω))))
          atTop (nhds (v' (relativeShift π₀.1 (expVec (r₁ ω))))) :=
        (hv'_cont.continuousWithinAt
          (relativeShift_expVec_mem_portfolioSimplex π₀.2 (r₁ ω))).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_shift
            (Eventually.of_forall fun n ↦
              relativeShift_expVec_mem_portfolioSimplex (u n).2 (r₁ ω)))
      exact Real.continuous_exp.continuousAt.tendsto.comp (h_log.add hv_lim)
  have h_tilt_cont : ContinuousOn (fun π' : Fin d → ℝ ↦
      γ⁻¹ * Real.log (∫ ω, Real.exp (γ * Real.log (π' ⬝ᵥ expVec (r₁ ω)) +
        v' (relativeShift π' (expVec (r₁ ω)))) ∂P)) (PortfolioSimplex d) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_const.mul (h_int_cont.log fun π' ↦
      ne_of_gt (integral_exp_pos (integrable_exp_tiltTerm hr hr₁_meas hr₁ hv'_meas hv'_bdd π'.2)))
  exact ((continuousOn_log_capitalDecay hch).add
    (h_tilt_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)).congr fun p hp ↦
      bellmanKernel_eq_log_decay_add c h hγ hr hr₁_meas hr₁ hv'_meas hv'_bdd p.1 hp.2

end BellmanKernel

/-! ### 2. Finite-horizon exponential integrability for admissible strategies -/

section FiniteHorizonIntegrability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Truncated log-return history vector $(r(0), \dots, r(n))$ on $\Omega$. -/
def histVec {d : ℕ} (r : ℕ → Ω → Fin d → ℝ) (n : ℕ) (ω : Ω) :
    Fin (n + 1) → Fin d → ℝ := fun k ↦ r k.val ω

omit [MeasurableSpace Ω] in
lemma histVec_def {d : ℕ} (r : ℕ → Ω → Fin d → ℝ) (n : ℕ) (ω : Ω) :
    histVec r n ω = fun k ↦ r k.val ω := by rfl

lemma measurable_histVec {d : ℕ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : ∀ t, Measurable (r t)) (n : ℕ) : Measurable (histVec r n) :=
  measurable_pi_iff.mpr fun k ↦ hr k.val

lemma indepFun_histVec_succ {P : Measure Ω} {d : ℕ} {r : ℕ → Ω → Fin d → ℝ}
    (h_indep : iIndepFun r P) (hr_meas : ∀ t, Measurable (r t)) (n : ℕ) :
    IndepFun (histVec r n) (r (n + 1)) P := by
  have h_fin := h_indep.indepFun_finset (Finset.range (n + 1)) {n + 1}
    (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) hr_meas
  let φ : (↥(Finset.range (n + 1)) → Fin d → ℝ) → (Fin (n + 1) → Fin d → ℝ) :=
    fun f k ↦ f ⟨k.1, Finset.mem_range.mpr k.2⟩
  let ψ : (↥({n + 1} : Finset ℕ) → Fin d → ℝ) → Fin d → ℝ :=
    fun g ↦ g ⟨n + 1, Finset.mem_singleton_self (n + 1)⟩
  have hφ : Measurable φ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hψ : Measurable ψ := measurable_pi_apply _
  exact h_fin.comp hφ hψ

/-- Pre-rebalancing portfolio weight $\pi(n-)$ as a function of log-return history. -/
noncomputable def histPreWeight {d : ℕ} (π₀ : Fin d → ℝ) (π : AdmissibleStrategy d) :
    ∀ n : ℕ, (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ
  | 0, _ => π₀
  | n + 1, H => relativeShift (π.policy n (fun k ↦ H k.castSucc)) (expVec (H (Fin.last (n + 1))))

@[simp]
lemma histPreWeight_zero {d : ℕ} (π₀ : Fin d → ℝ) (π : AdmissibleStrategy d)
    (H : Fin 1 → Fin d → ℝ) : histPreWeight π₀ π 0 H = π₀ := by rfl

@[simp]
lemma histPreWeight_succ {d : ℕ} (π₀ : Fin d → ℝ) (π : AdmissibleStrategy d) (n : ℕ)
    (H : Fin (n + 2) → Fin d → ℝ) :
    histPreWeight π₀ π (n + 1) H =
      relativeShift (π.policy n (fun k ↦ H k.castSucc)) (expVec (H (Fin.last (n + 1)))) := by rfl

lemma histPreWeight_mem_portfolioSimplex {d : ℕ} {π₀ : Fin d → ℝ}
    (hπ₀ : π₀ ∈ PortfolioSimplex d) (π : AdmissibleStrategy d) :
    ∀ (n : ℕ) (H : Fin (n + 1) → Fin d → ℝ), histPreWeight π₀ π n H ∈ PortfolioSimplex d
  | 0, _ => hπ₀
  | n + 1, _ => relativeShift_expVec_mem_portfolioSimplex (π.mem_simplex n _) _

lemma measurable_histPreWeight {d : ℕ} (π₀ : Fin d → ℝ) (π : AdmissibleStrategy d) :
    ∀ n : ℕ, Measurable (histPreWeight π₀ π n)
  | 0 => measurable_const
  | n + 1 =>
      have h_pref : Measurable (fun H : Fin (n + 2) → Fin d → ℝ ↦
          fun k : Fin (n + 1) ↦ H k.castSucc) :=
        measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.castSucc
      measurable_relativeShift_expVec.comp
        (((π.measurable_policy n).comp h_pref).prodMk (measurable_pi_apply _))

omit [MeasurableSpace Ω] in
lemma histPreWeight_histVec_eq {d : ℕ} (π₀ : Fin d → ℝ) (π : AdmissibleStrategy d)
    (r : ℕ → Ω → Fin d → ℝ) :
    ∀ (n : ℕ) (ω : Ω), histPreWeight π₀ π n (histVec r n ω) = preWeight π₀ π r n ω
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- Cumulative controlled log-wealth $\sum_{t<n} Z_t(\pi)$ as a function of history. -/
noncomputable def histSumLogWealth {d : ℕ} (c h π₀ : Fin d → ℝ) (π : AdmissibleStrategy d) :
    ∀ n : ℕ, (Fin (n + 1) → Fin d → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, H =>
      let H_prev : Fin (n + 1) → Fin d → ℝ := fun k ↦ H k.castSucc
      histSumLogWealth c h π₀ π n H_prev +
        (Real.log (π.policy n H_prev ⬝ᵥ expVec (H (Fin.last (n + 1)))) +
          Real.log (capitalDecay c h (histPreWeight π₀ π n H_prev) (π.policy n H_prev)))

private lemma measurable_histSumLogWealth {d : ℕ} [NeZero d] {c h : Fin d → ℝ}
    (hch : IsValidCostRates c h) {π₀ : Fin d → ℝ} (hπ₀ : π₀ ∈ PortfolioSimplex d)
    (π : AdmissibleStrategy d) : ∀ n : ℕ, Measurable (histSumLogWealth c h π₀ π n)
  | 0 => measurable_const
  | n + 1 =>
      have h_pref : Measurable (fun H : Fin (n + 2) → Fin d → ℝ ↦
          fun k : Fin (n + 1) ↦ H k.castSucc) :=
        measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.castSucc
      have h_pol : Measurable (fun H : Fin (n + 2) → Fin d → ℝ ↦
          π.policy n (fun k ↦ H k.castSucc)) := (π.measurable_policy n).comp h_pref
      ((measurable_histSumLogWealth hch hπ₀ π n).comp h_pref).add
        ((measurable_log_dotProduct_expVec h_pol (measurable_pi_apply (Fin.last (n + 1)))).add
          (Real.measurable_log.comp (measurable_capitalDecay_comp hch
            ((measurable_histPreWeight π₀ π n).comp h_pref) h_pol
            (fun _ ↦ histPreWeight_mem_portfolioSimplex hπ₀ π n _)
            (fun _ ↦ π.mem_simplex n _))))

omit [MeasurableSpace Ω] in
private lemma histSumLogWealth_histVec_eq {d : ℕ} (c h π₀ : Fin d → ℝ)
    (π : AdmissibleStrategy d) (r : ℕ → Ω → Fin d → ℝ) :
    ∀ (n : ℕ) (ω : Ω),
      histSumLogWealth c h π₀ π n (histVec r n ω) =
        ∑ t ∈ Finset.range n, stepLogWealth c h π₀ π r t ω
  | 0, _ => by simp [histSumLogWealth]
  | n + 1, ω => by
      rw [Finset.sum_range_succ]
      have h_ih := histSumLogWealth_histVec_eq c h π₀ π r n ω
      have h_pre := histPreWeight_histVec_eq π₀ π r n ω
      change histSumLogWealth c h π₀ π n (histVec r n ω) +
        (Real.log (π.eval r n ω ⬝ᵥ expVec (r (n + 1) ω)) +
          Real.log (capitalDecay c h (histPreWeight π₀ π n (histVec r n ω)) (π.eval r n ω))) = _
      rw [h_ih, h_pre]; rfl

omit [MeasurableSpace Ω] in
lemma stepLogWealth_bounds {d : ℕ} [NeZero d] {c h π₀ : Fin d → ℝ}
    (hch : IsValidCostRates c h) (hπ₀ : π₀ ∈ PortfolioSimplex d) (π : AdmissibleStrategy d)
    (r : ℕ → Ω → Fin d → ℝ) (t : ℕ) (ω : Ω) :
    minLogReturn (r (t + 1) ω) + Real.log (capitalDecayLowerBound c h) ≤
        stepLogWealth c h π₀ π r t ω ∧
      stepLogWealth c h π₀ π r t ω ≤ maxLogReturn (r (t + 1) ω) :=
  ⟨minLogReturn_add_log_lower_le_step hch (preWeight_mem_portfolioSimplex hπ₀ π r t ω)
      (π.mem_simplex t _) (r (t + 1) ω),
    step_le_maxLogReturn hch (preWeight_mem_portfolioSimplex hπ₀ π r t ω)
      (π.mem_simplex t _) (r (t + 1) ω)⟩

lemma measurable_sum_stepLogWealth {d : ℕ} [NeZero d] {c h π₀ : Fin d → ℝ}
    (hch : IsValidCostRates c h) (hπ₀ : π₀ ∈ PortfolioSimplex d) (π : AdmissibleStrategy d)
    {r : ℕ → Ω → Fin d → ℝ} (hr_meas : ∀ t, Measurable (r t)) (n : ℕ) :
    Measurable (fun ω ↦ ∑ t ∈ Finset.range n, stepLogWealth c h π₀ π r t ω) := by
  have h_eq : (fun ω ↦ ∑ t ∈ Finset.range n, stepLogWealth c h π₀ π r t ω) =
      fun ω ↦ histSumLogWealth c h π₀ π n (histVec r n ω) :=
    funext fun ω ↦ (histSumLogWealth_histVec_eq c h π₀ π r n ω).symm
  rw [h_eq]; exact (measurable_histSumLogWealth hch hπ₀ π n).comp (measurable_histVec hr_meas n)

lemma integrable_exp_sum_comp {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {γ : ℝ} {r : ℕ → Ω → Fin d → ℝ} (h_indep : iIndepFun r P)
    (hr_meas : ∀ t, Measurable (r t)) (hr_id : ∀ t, IdentDistrib (r t) (r 0) P P)
    {f : (Fin d → ℝ) → ℝ} (hf : Measurable f)
    (hf0 : Integrable (fun ω ↦ Real.exp (γ * f (r 0 ω))) P) (n : ℕ) :
    Integrable (fun ω ↦ Real.exp (γ * ∑ t ∈ Finset.range n, f (r (t + 1) ω))) P := by
  have h_ind : iIndepFun (fun t ω ↦ f (r t ω)) P := h_indep.comp (fun _ ↦ f) (fun _ ↦ hf)
  have h_int_ico : Integrable (fun ω ↦
      Real.exp (γ * (∑ s ∈ Finset.Ico 1 (n + 1), fun ω ↦ f (r s ω)) ω)) P :=
    h_ind.integrable_exp_mul_sum (s := Finset.Ico 1 (n + 1)) (fun t ↦ hf.comp (hr_meas t))
      fun s _ ↦ ((hr_id s).comp (Real.continuous_exp.measurable.comp
        (hf.const_mul γ))).integrable_iff.mpr hf0
  have h_eq : (fun ω ↦ Real.exp (γ * ∑ t ∈ Finset.range n, f (r (t + 1) ω))) =
      fun ω ↦ Real.exp (γ * (∑ s ∈ Finset.Ico 1 (n + 1), fun ω ↦ f (r s ω)) ω) := by
    ext ω; rw [Finset.sum_apply, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_right]
    simp only [add_comm]
  rwa [h_eq]

/-- For any admissible strategy $\pi$ and horizon $n \in \mathbb{N}$, the exponential of the
cumulative finite-horizon log-wealth $\exp(\gamma \sum_{t=0}^{n-1} Z_t(\pi))$ is integrable. -/
theorem integrable_exp_sum_stepLogWealth {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h)
    {γ : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    {π₀ : Fin d → ℝ} (hπ₀ : π₀ ∈ PortfolioSimplex d)
    (π : AdmissibleStrategy d) (n : ℕ) :
    Integrable (fun ω ↦ Real.exp (γ * ∑ t ∈ Finset.range n, stepLogWealth c h π₀ π r t ω)) P := by
  have hr0 := integrable_exp_r_minMax hr (IdentDistrib.refl (hr.measurable 0).aemeasurable)
  have h_meas : Measurable (fun ω ↦ Real.exp (γ *
      ∑ t ∈ Finset.range n, stepLogWealth c h π₀ π r t ω)) :=
    Real.continuous_exp.measurable.comp
      ((measurable_sum_stepLogWealth hch hπ₀ π hr.measurable n).const_mul γ)
  rcases le_total γ 0 with hγ_neg | hγ_pos
  · let C : ℝ := Real.exp (γ * ((n : ℝ) * Real.log (capitalDecayLowerBound c h)))
    refine ((integrable_exp_sum_comp hr.indep hr.measurable hr.identDistrib
      measurable_minLogReturn hr0.1 n).const_mul C).mono' h_meas.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h_lo_sum : (∑ t ∈ Finset.range n, minLogReturn (r (t + 1) ω)) +
        (n : ℝ) * Real.log (capitalDecayLowerBound c h) ≤
        ∑ t ∈ Finset.range n, stepLogWealth c h π₀ π r t ω := by
      have h_pt := Finset.sum_le_sum (s := Finset.range n)
        fun t _ ↦ (stepLogWealth_bounds hch hπ₀ π r t ω).1
      rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h_pt
    have h_mul := mul_le_mul_of_nonpos_left h_lo_sum hγ_neg
    rw [mul_add] at h_mul
    calc _ ≤ Real.exp (γ * ∑ t ∈ Finset.range n, minLogReturn (r (t + 1) ω) +
            γ * ((n : ℝ) * Real.log (capitalDecayLowerBound c h))) := Real.exp_le_exp.mpr h_mul
      _ = C * Real.exp (γ * ∑ t ∈ Finset.range n, minLogReturn (r (t + 1) ω)) := by
          rw [Real.exp_add, mul_comm]
  · refine (integrable_exp_sum_comp hr.indep hr.measurable hr.identDistrib
      measurable_maxLogReturn hr0.2 n).mono' h_meas.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.range n) fun t _ ↦ (stepLogWealth_bounds hch hπ₀ π r t ω).2)
      hγ_pos)

/-- Finite-horizon exponential integrability including a bounded measurable terminal value
function $v'$ on $\mathcal{S}$:
$\exp(\gamma (\sum_{t=0}^{n-1} Z_t(\pi) + \gamma^{-1} v'(\pi(n-))))$ is integrable. -/
theorem integrable_exp_sum_stepLogWealth_add_v {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h)
    {γ : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    {π₀ : Fin d → ℝ} (hπ₀ : π₀ ∈ PortfolioSimplex d)
    (π : AdmissibleStrategy d) (n : ℕ) {v' : (Fin d → ℝ) → ℝ}
    (hv'_meas : Measurable ((PortfolioSimplex d).domRestrict v'))
    {B : ℝ} (hv'_bdd : ∀ x ∈ PortfolioSimplex d, |v' x| ≤ B) :
    Integrable (fun ω ↦ Real.exp (γ *
      (∑ t ∈ Finset.range n, stepLogWealth c h π₀ π r t ω +
        γ⁻¹ * v' (preWeight π₀ π r n ω)))) P := by
  have h_pre_m : Measurable (fun ω ↦ preWeight π₀ π r n ω) := by
    have h_eq : (fun ω ↦ preWeight π₀ π r n ω) = fun ω ↦ histPreWeight π₀ π n (histVec r n ω) :=
      funext fun ω ↦ (histPreWeight_histVec_eq π₀ π r n ω).symm
    rw [h_eq]; exact (measurable_histPreWeight π₀ π n).comp (measurable_histVec hr.measurable n)
  have h_pre_sub : Measurable (fun ω ↦
      (⟨preWeight π₀ π r n ω, preWeight_mem_portfolioSimplex hπ₀ π r n ω⟩ :
        PortfolioSimplex d)) := h_pre_m.subtype_mk
  have h_meas : Measurable (fun ω ↦ Real.exp (γ * (∑ t ∈ Finset.range n,
      stepLogWealth c h π₀ π r t ω + γ⁻¹ * v' (preWeight π₀ π r n ω)))) :=
    Real.continuous_exp.measurable.comp
      (((measurable_sum_stepLogWealth hch hπ₀ π hr.measurable n).add
        ((hv'_meas.comp h_pre_sub).const_mul γ⁻¹)).const_mul γ)
  refine ((integrable_exp_sum_stepLogWealth hch hr hπ₀ π n).const_mul (Real.exp B)).mono'
    h_meas.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_add, Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_inv_mul_le_of_abs_le (γ := γ)
      (hv'_bdd _ (preWeight_mem_portfolioSimplex hπ₀ π r n ω))))
    (le_of_lt (Real.exp_pos _))

end FiniteHorizonIntegrability

/-! ### 3. Fubini one-step identity and Bellman verification upper bound -/

section BellmanVerification

variable {Ω : Type*} [MeasurableSpace Ω]

lemma integral_exp_horizon_succ {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ ≠ 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) {r₁ : Ω → Fin d → ℝ}
    (hr₁_meas : Measurable r₁) (hr₁ : IdentDistrib r₁ (r 0) P P)
    {π₀ : Fin d → ℝ} (hπ₀ : π₀ ∈ PortfolioSimplex d) (π : AdmissibleStrategy d) (n : ℕ)
    {v' : (Fin d → ℝ) → ℝ} (hv'_meas : Measurable ((PortfolioSimplex d).domRestrict v'))
    {B : ℝ} (hv'_bdd : ∀ x ∈ PortfolioSimplex d, |v' x| ≤ B) :
    ∫ ω, Real.exp (γ * (∑ t ∈ Finset.range (n + 1), stepLogWealth c h π₀ π r t ω +
        γ⁻¹ * v' (preWeight π₀ π r (n + 1) ω))) ∂P =
      ∫ H, Real.exp (γ * histSumLogWealth c h π₀ π n H) *
        Real.exp (γ * bellmanKernel P c h γ r₁ v'
          (histPreWeight π₀ π n H) (π.policy n H)) ∂(P.map (histVec r n)) ∧
      Integrable (fun H ↦ Real.exp (γ * histSumLogWealth c h π₀ π n H) *
        Real.exp (γ * bellmanKernel P c h γ r₁ v'
          (histPreWeight π₀ π n H) (π.policy n H))) (P.map (histVec r n)) := by
  let X := histVec r n; let Y := r (n + 1)
  have hX : Measurable X := measurable_histVec hr.measurable n
  have hY : Measurable Y := hr.measurable (n + 1)
  have h_map_prod : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp
      (indepFun_histVec_succ hr.indep hr.measurable n)
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  let A : (Fin (n + 1) → Fin d → ℝ) → ℝ := histSumLogWealth c h π₀ π n
  let K : (Fin (n + 1) → Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun H u ↦
    Real.log (π.policy n H ⬝ᵥ expVec u) +
      Real.log (capitalDecay c h (histPreWeight π₀ π n H) (π.policy n H)) +
      γ⁻¹ * v' (relativeShift (π.policy n H) (expVec u))
  let F : (Fin (n + 1) → Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun p ↦
    Real.exp (γ * (A p.1 + K p.1 p.2))
  have hA_meas : Measurable A := measurable_histSumLogWealth hch hπ₀ π n
  have hK_meas : Measurable (fun p : (Fin (n + 1) → Fin d → ℝ) × (Fin d → ℝ) ↦ K p.1 p.2) := by
    have h_pol : Measurable (fun p : (Fin (n + 1) → Fin d → ℝ) × (Fin d → ℝ) ↦
        π.policy n p.1) := (π.measurable_policy n).comp measurable_fst
    exact ((measurable_log_dotProduct_expVec h_pol measurable_snd).add
      (Real.measurable_log.comp (measurable_capitalDecay_comp hch
        ((measurable_histPreWeight π₀ π n).comp measurable_fst) h_pol
        (fun p ↦ histPreWeight_mem_portfolioSimplex hπ₀ π n p.1)
        (fun p ↦ π.mem_simplex n p.1)))).add
      ((hv'_meas.comp (measurable_shift_subtype h_pol measurable_snd
        (fun p ↦ π.mem_simplex n p.1))).const_mul γ⁻¹)
  have hF_meas : Measurable F :=
    Real.continuous_exp.measurable.comp (((hA_meas.comp measurable_fst).add hK_meas).const_mul γ)
  have h_left_int : Integrable (fun H ↦ Real.exp (γ * A H)) (P.map X) := by
    have hmA : Measurable (fun H ↦ Real.exp (γ * A H)) :=
      Real.continuous_exp.measurable.comp (hA_meas.const_mul γ)
    rw [integrable_map_measure hmA.aestronglyMeasurable hX.aemeasurable]
    change Integrable (fun ω ↦ Real.exp (γ * A (X ω))) P
    have h_eq : (fun ω ↦ Real.exp (γ * A (X ω))) =
        fun ω ↦ Real.exp (γ * ∑ t ∈ Finset.range n, stepLogWealth c h π₀ π r t ω) :=
      funext fun ω ↦ by simp only [A, X, histSumLogWealth_histVec_eq]
    rw [h_eq]; exact integrable_exp_sum_stepLogWealth hch hr hπ₀ π n
  let C : ℝ := B + |γ * Real.log (capitalDecayLowerBound c h)|
  let ψ : (Fin d → ℝ) → ℝ := fun u ↦
    Real.exp C * (Real.exp (γ * minLogReturn u) + Real.exp (γ * maxLogReturn u))
  have h_right_int : Integrable ψ (P.map Y) := by
    have hψ_meas : Measurable ψ :=
      ((Real.continuous_exp.measurable.comp (measurable_minLogReturn.const_mul γ)).add
        (Real.continuous_exp.measurable.comp (measurable_maxLogReturn.const_mul γ))).const_mul _
    rw [integrable_map_measure hψ_meas.aestronglyMeasurable hY.aemeasurable]
    obtain ⟨h_min_int, h_max_int⟩ := integrable_exp_r_minMax hr (hr.identDistrib (n + 1))
    exact (h_min_int.add h_max_int).const_mul (Real.exp C)
  have hF_int : Integrable F ((P.map X).prod (P.map Y)) := by
    refine (h_left_int.mul_prod h_right_int).mono' hF_meas.aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h_v_mul := mul_inv_mul_le_of_abs_le (γ := γ)
      (hv'_bdd _ (relativeShift_expVec_mem_portfolioSimplex (π.mem_simplex n p.1) p.2))
    have h_exp_K : Real.exp (γ * K p.1 p.2) ≤ ψ p.2 := by
      dsimp only [K, ψ, C]; rw [mul_add]
      exact exp_mul_step_add_le hch (histPreWeight_mem_portfolioSimplex hπ₀ π n p.1)
        (π.mem_simplex n p.1) h_v_mul
    calc F p = Real.exp (γ * A p.1) * Real.exp (γ * K p.1 p.2) := by
          dsimp only [F]; rw [mul_add, Real.exp_add]
      _ ≤ Real.exp (γ * A p.1) * ψ p.2 :=
          mul_le_mul_of_nonneg_left h_exp_K (le_of_lt (Real.exp_pos _))
  have h_pt_eq : (fun ω ↦ Real.exp (γ * (∑ t ∈ Finset.range (n + 1),
      stepLogWealth c h π₀ π r t ω + γ⁻¹ * v' (preWeight π₀ π r (n + 1) ω)))) =
      fun ω ↦ F (X ω, Y ω) := by
    ext ω
    rw [Finset.sum_range_succ, ← histSumLogWealth_histVec_eq c h π₀ π r n ω]
    have h_pre := histPreWeight_histVec_eq π₀ π r n ω
    change Real.exp (γ * (A (X ω) + (Real.log (π.eval r n ω ⬝ᵥ expVec (Y ω)) +
      Real.log (capitalDecay c h (preWeight π₀ π r n ω) (π.eval r n ω))) +
      γ⁻¹ * v' (relativeShift (π.eval r n ω) (expVec (Y ω))))) = _
    rw [← h_pre]
    change Real.exp (γ * (A (X ω) + (Real.log (π.policy n (X ω) ⬝ᵥ expVec (Y ω)) +
      Real.log (capitalDecay c h (histPreWeight π₀ π n (X ω)) (π.policy n (X ω)))) +
      γ⁻¹ * v' (relativeShift (π.policy n (X ω)) (expVec (Y ω))))) = _
    congr 1; ring
  have h_map_eq : ∫ ω, F (X ω, Y ω) ∂P = ∫ p, F p ∂((P.map X).prod (P.map Y)) := by
    rw [← h_map_prod]
    exact (integral_map (hX.prodMk hY).aemeasurable hF_meas.aestronglyMeasurable).symm
  have h_inner_eq : ∀ H, ∫ u, F (H, u) ∂(P.map Y) = Real.exp (γ * A H) *
      Real.exp (γ * bellmanKernel P c h γ r₁ v' (histPreWeight π₀ π n H) (π.policy n H)) := by
    intro H
    have h_rew : (fun u ↦ F (H, u)) = fun u ↦ Real.exp (γ * A H) * Real.exp (γ * K H u) :=
      funext fun u ↦ by dsimp only [F]; rw [mul_add, Real.exp_add]
    rw [h_rew, integral_const_mul]; congr 1
    have h_map_Y : P.map Y = P.map r₁ := by rw [(hr.identDistrib (n + 1)).map_eq, hr₁.map_eq]
    have hg_meas : Measurable (fun u ↦ Real.exp (γ * K H u)) :=
      Real.continuous_exp.measurable.comp ((measurable_bellmanStepArg measurable_id hv'_meas
        (histPreWeight π₀ π n H) (π.mem_simplex n H)).const_mul γ)
    rw [h_map_Y, integral_map hr₁_meas.aemeasurable hg_meas.aestronglyMeasurable]
    have hint_arg := integrable_exp_bellmanKernelArg hch hr hr₁_meas hr₁ hv'_meas hv'_bdd
      (histPreWeight_mem_portfolioSimplex hπ₀ π n H) (π.mem_simplex n H)
    have h_bk_eq : γ * bellmanKernel P c h γ r₁ v' (histPreWeight π₀ π n H) (π.policy n H) =
        Real.log (∫ ω, Real.exp (γ * K H (r₁ ω)) ∂P) := by
      rw [bellmanKernel_def, entropicUtility_eq_inv_mul_log P hγ, ← mul_assoc,
        mul_inv_cancel₀ hγ, one_mul]
    rw [h_bk_eq, Real.exp_log (integral_exp_pos hint_arg)]
  refine ⟨?_, ?_⟩
  · rw [h_pt_eq, h_map_eq, integral_prod F hF_int]; simp_rw [h_inner_eq]; rfl
  · rw [← funext h_inner_eq]; exact hF_int.integral_prod_left

private lemma measurable_exp_hist {d : ℕ} [NeZero d] {c h π₀ : Fin d → ℝ}
    (hch : IsValidCostRates c h) (hπ₀ : π₀ ∈ PortfolioSimplex d) (π : AdmissibleStrategy d)
    (γ : ℝ) {v_k : (Fin d → ℝ) → ℝ} (hv_meas : Measurable ((PortfolioSimplex d).domRestrict v_k))
    (k : ℕ) :
    Measurable (fun H ↦ Real.exp (γ * (histSumLogWealth c h π₀ π k H +
      γ⁻¹ * v_k (histPreWeight π₀ π k H)))) :=
  Real.continuous_exp.measurable.comp
    (((measurable_histSumLogWealth hch hπ₀ π k).add
      ((hv_meas.comp ((measurable_histPreWeight π₀ π k).subtype_mk
        (f := fun H ↦ histPreWeight π₀ π k H)
        (h := fun H ↦ histPreWeight_mem_portfolioSimplex hπ₀ π k H))).const_mul γ⁻¹)).const_mul γ)

lemma integral_exp_hist_eq {P : Measure Ω} {d : ℕ} [NeZero d] {c h π₀ : Fin d → ℝ}
    (hch : IsValidCostRates c h) (hπ₀ : π₀ ∈ PortfolioSimplex d) (π : AdmissibleStrategy d)
    {γ : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr_meas : ∀ t, Measurable (r t))
    {v_k : (Fin d → ℝ) → ℝ} (hv_meas : Measurable ((PortfolioSimplex d).domRestrict v_k))
    (k : ℕ) :
    ∫ H, Real.exp (γ * (histSumLogWealth c h π₀ π k H +
        γ⁻¹ * v_k (histPreWeight π₀ π k H))) ∂(P.map (histVec r k)) =
      ∫ ω, Real.exp (γ * (∑ t ∈ Finset.range k, stepLogWealth c h π₀ π r t ω +
        γ⁻¹ * v_k (preWeight π₀ π r k ω))) ∂P := by
  rw [integral_map (measurable_histVec hr_meas k).aemeasurable
    (measurable_exp_hist hch hπ₀ π γ hv_meas k).aestronglyMeasurable]
  congr 1; ext ω; simp only [histSumLogWealth_histVec_eq, histPreWeight_histVec_eq]

private lemma integrable_exp_hist {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) {π₀ : Fin d → ℝ} (hπ₀ : π₀ ∈ PortfolioSimplex d)
    (π : AdmissibleStrategy d) {v_k : (Fin d → ℝ) → ℝ}
    (hv_meas : Measurable ((PortfolioSimplex d).domRestrict v_k))
    {B : ℝ} (hv_bdd : ∀ x ∈ PortfolioSimplex d, |v_k x| ≤ B) (k : ℕ) :
    Integrable (fun H ↦ Real.exp (γ * (histSumLogWealth c h π₀ π k H +
      γ⁻¹ * v_k (histPreWeight π₀ π k H)))) (P.map (histVec r k)) := by
  rw [integrable_map_measure (measurable_exp_hist hch hπ₀ π γ hv_meas k).aestronglyMeasurable
    (measurable_histVec hr.measurable k).aemeasurable]
  have h_rew : (fun ω ↦ Real.exp (γ * (histSumLogWealth c h π₀ π k (histVec r k ω) +
      γ⁻¹ * v_k (histPreWeight π₀ π k (histVec r k ω))))) =
      fun ω ↦ Real.exp (γ * (∑ t ∈ Finset.range k, stepLogWealth c h π₀ π r t ω +
        γ⁻¹ * v_k (preWeight π₀ π r k ω))) :=
    funext fun ω ↦ by simp only [histSumLogWealth_histVec_eq, histPreWeight_histVec_eq]
  change Integrable (fun ω ↦ Real.exp (γ * (histSumLogWealth c h π₀ π k (histVec r k ω) +
    γ⁻¹ * v_k (histPreWeight π₀ π k (histVec r k ω))))) P
  rw [h_rew]; exact integrable_exp_sum_stepLogWealth_add_v hch hr hπ₀ π k hv_meas hv_bdd

lemma log_integral_exp_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {c h : Fin d → ℝ} {γ : ℝ} (hγ : γ ≠ 0) {r : ℕ → Ω → Fin d → ℝ}
    {π₀ : Fin d → ℝ} (π : AdmissibleStrategy d) (v₀ : (Fin d → ℝ) → ℝ) :
    Real.log (∫ ω, Real.exp (γ * (∑ t ∈ Finset.range 0, stepLogWealth c h π₀ π r t ω +
      γ⁻¹ * v₀ (preWeight π₀ π r 0 ω))) ∂P) = v₀ π₀ := by
  have h0 : ∀ ω, preWeight π₀ π r 0 ω = π₀ := fun _ ↦ rfl
  have h_eq : (fun ω : Ω ↦ Real.exp (γ * (∑ t ∈ Finset.range 0,
      stepLogWealth c h π₀ π r t ω + γ⁻¹ * v₀ (preWeight π₀ π r 0 ω)))) =
      fun _ ↦ Real.exp (v₀ π₀) := funext fun ω ↦ by
    simp only [Finset.sum_range_zero, h0, zero_add, ← mul_assoc, mul_inv_cancel₀ hγ, one_mul]
  rw [h_eq, integral_const, probReal_univ, one_smul, Real.log_exp]

private lemma entropicUtility_horizon_bound_step {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ ≠ 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) {r₁ : Ω → Fin d → ℝ}
    (hr₁_meas : Measurable r₁) (hr₁ : IdentDistrib r₁ (r 0) P P) {lam : ℕ → ℝ}
    {v : ℕ → (Fin d → ℝ) → ℝ} (hv_meas : ∀ n, Measurable ((PortfolioSimplex d).domRestrict (v n)))
    {B : ℝ} (hv_bdd : ∀ n, ∀ x ∈ PortfolioSimplex d, |v n x| ≤ B)
    (hsol : SatisfiesRecursiveBellman P c h γ r₁ lam v)
    {π₀ : Fin d → ℝ} (hπ₀ : π₀ ∈ PortfolioSimplex d) (π : AdmissibleStrategy d) (n : ℕ) :
    entropicUtility P γ (fun ω ↦
      ∑ t ∈ Finset.range n, stepLogWealth c h π₀ π r t ω +
        γ⁻¹ * v n (preWeight π₀ π r n ω)) ≤
      γ⁻¹ * (v 0 π₀ + ∑ t ∈ Finset.range n, lam t) := by
  let I : ℕ → ℝ := fun k ↦ ∫ ω, Real.exp (γ *
    (∑ t ∈ Finset.range k, stepLogWealth c h π₀ π r t ω +
      γ⁻¹ * v k (preWeight π₀ π r k ω))) ∂P
  have hI_pos : ∀ k, 0 < I k := fun k ↦
    integral_exp_pos (integrable_exp_sum_stepLogWealth_add_v hch hr hπ₀ π k (hv_meas k) (hv_bdd k))
  have h_log_step : ∀ k : ℕ,
      (0 < γ → Real.log (I (k + 1)) ≤ lam k + Real.log (I k)) ∧
      (γ < 0 → lam k + Real.log (I k) ≤ Real.log (I (k + 1))) := fun k ↦ by
    obtain ⟨h_eq, h_lhs_int⟩ := integral_exp_horizon_succ hch hγ hr hr₁_meas hr₁ hπ₀ π k
      (hv_meas (k + 1)) (hv_bdd (k + 1))
    have h_rhs_int : Integrable (fun H ↦ Real.exp (lam k) * Real.exp (γ *
        (histSumLogWealth c h π₀ π k H + γ⁻¹ * v k (histPreWeight π₀ π k H))))
        (P.map (histVec r k)) :=
      (integrable_exp_hist hch hr hπ₀ π (hv_meas k) (hv_bdd k) k).const_mul _
    have h_rhs_val : ∫ H, Real.exp (lam k) * Real.exp (γ *
        (histSumLogWealth c h π₀ π k H + γ⁻¹ * v k (histPreWeight π₀ π k H)))
        ∂(P.map (histVec r k)) = Real.exp (lam k) * I k := by
      rw [integral_const_mul, integral_exp_hist_eq hch hπ₀ π hr.measurable (hv_meas k) k]
    have h_kernel_le : ∀ H,
        bellmanKernel P c h γ r₁ (v (k + 1)) (histPreWeight π₀ π k H) (π.policy k H) ≤
          γ⁻¹ * (v k (histPreWeight π₀ π k H) + lam k) := fun H ↦ by
      have hπ_pre := histPreWeight_mem_portfolioSimplex hπ₀ π k H
      have h_sup := le_csSup (bddAbove_bellmanKernel hch hγ hr hr₁_meas hr₁ (hv_meas (k + 1))
        (hv_bdd (k + 1)) hπ_pre) (Set.mem_image_of_mem _ (π.mem_simplex k H))
      have h_sol_k := hsol k (histPreWeight π₀ π k H) hπ_pre
      simp only [bellmanKernel] at h_sup ⊢
      calc entropicUtility P γ _ ≤ sSup _ := h_sup
        _ = γ⁻¹ * (γ * sSup _) := by rw [← mul_assoc, inv_mul_cancel₀ hγ, one_mul]
        _ = γ⁻¹ * (v k (histPreWeight π₀ π k H) + lam k) := by rw [← h_sol_k]
    have h_exp_prod : ∀ H, Real.exp (lam k) * Real.exp (γ *
        (histSumLogWealth c h π₀ π k H + γ⁻¹ * v k (histPreWeight π₀ π k H))) =
        Real.exp (γ * histSumLogWealth c h π₀ π k H) *
          Real.exp (v k (histPreWeight π₀ π k H) + lam k) := fun H ↦ by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hγ, one_mul]; ring
    refine ⟨fun hγ_pos ↦ ?_, fun hγ_neg ↦ ?_⟩
    · have h_int_le : I (k + 1) ≤ Real.exp (lam k) * I k := by
        dsimp only [I]; rw [h_eq, ← h_rhs_val]
        refine integral_mono h_lhs_int h_rhs_int fun H ↦ ?_
        rw [h_exp_prod H]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_of_lt (Real.exp_pos _))
        have h_mul := mul_le_mul_of_nonneg_left (h_kernel_le H) (le_of_lt hγ_pos)
        rwa [← mul_assoc, mul_inv_cancel₀ hγ, one_mul] at h_mul
      have hlog := Real.log_le_log (hI_pos (k + 1)) h_int_le
      rwa [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (hI_pos k)), Real.log_exp] at hlog
    · have h_int_le : Real.exp (lam k) * I k ≤ I (k + 1) := by
        dsimp only [I]; rw [h_eq, ← h_rhs_val]
        refine integral_mono h_rhs_int h_lhs_int fun H ↦ ?_
        rw [h_exp_prod H]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_of_lt (Real.exp_pos _))
        have h_mul := mul_le_mul_of_nonpos_left (h_kernel_le H) (le_of_lt hγ_neg)
        rwa [← mul_assoc, mul_inv_cancel₀ hγ, one_mul] at h_mul
      have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) (hI_pos k)) h_int_le
      rwa [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (hI_pos k)), Real.log_exp] at hlog
  have hI_zero : Real.log (I 0) = v 0 π₀ := log_integral_exp_zero hγ π (v 0)
  have h_log_ind : ∀ k : ℕ,
      (0 < γ → Real.log (I k) ≤ v 0 π₀ + ∑ t ∈ Finset.range k, lam t) ∧
      (γ < 0 → v 0 π₀ + ∑ t ∈ Finset.range k, lam t ≤ Real.log (I k)) := fun k ↦ by
    induction k with
    | zero => simp [hI_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      exact ⟨fun h ↦ by linarith [(h_log_step k).1 h, ih.1 h],
        fun h ↦ by linarith [(h_log_step k).2 h, ih.2 h]⟩
  rw [entropicUtility_eq_inv_mul_log P hγ]
  change γ⁻¹ * Real.log (I n) ≤ γ⁻¹ * (v 0 π₀ + ∑ t ∈ Finset.range n, lam t)
  rcases lt_or_gt_of_ne hγ with hγ_neg | hγ_pos
  · exact mul_le_mul_of_nonpos_left ((h_log_ind n).2 hγ_neg) (inv_nonpos.mpr (le_of_lt hγ_neg))
  · exact mul_le_mul_of_nonneg_left ((h_log_ind n).1 hγ_pos) (inv_nonneg.mpr (le_of_lt hγ_pos))

/-- **Bellman verification upper bound (finite horizon)**: if $(\lambda, v)$ solves the
recursive Bellman equation `\eqref{eq:iteration}` with bounded Borel $v^{(n)}$ on $\mathcal{S}$,
then for every admissible strategy $\pi$ and every $n \in \mathbb{N}$,
$\mu^\gamma(\sum_{t=0}^{n-1} Z_t(\pi) + \gamma^{-1} v^{(n)}(\pi(n-))) \le
\gamma^{-1}(v^{(0)}(\pi_0) + \sum_{t=0}^{n-1} \lambda^{(t)})$. -/
theorem bellman_verification_upper {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ ≠ 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) {r₁ : Ω → Fin d → ℝ}
    (hr₁_meas : Measurable r₁) (hr₁ : IdentDistrib r₁ (r 0) P P) {lam : ℕ → ℝ}
    {v : ℕ → (Fin d → ℝ) → ℝ} (hv_meas : ∀ n, Measurable ((PortfolioSimplex d).domRestrict (v n)))
    {B : ℝ} (hv_bdd : ∀ n, ∀ π ∈ PortfolioSimplex d, |v n π| ≤ B)
    (hsol : SatisfiesRecursiveBellman P c h γ r₁ lam v)
    {π₀ : Fin d → ℝ} (hπ₀ : π₀ ∈ PortfolioSimplex d) (π : AdmissibleStrategy d) (n : ℕ) :
    entropicUtility P γ (fun ω ↦
      ∑ t ∈ Finset.range n, stepLogWealth c h π₀ π r t ω +
        γ⁻¹ * v n (preWeight π₀ π r n ω)) ≤
      γ⁻¹ * (v 0 π₀ + ∑ t ∈ Finset.range n, lam t) :=
  entropicUtility_horizon_bound_step hch hγ hr hr₁_meas hr₁ hv_meas hv_bdd hsol hπ₀ π n

private lemma entropicUtility_sum_comp_iid {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {γ : ℝ} (hγ : γ ≠ 0) {r : ℕ → Ω → Fin d → ℝ}
    (h_indep : iIndepFun r P) (hr_meas : ∀ t, Measurable (r t))
    (hr_id : ∀ t, IdentDistrib (r t) (r 0) P P)
    {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable (fun ω ↦ Real.exp (γ * f (r 0 ω))) P) (k : ℕ) :
    Integrable (fun ω ↦ Real.exp (γ * ∑ t ∈ Finset.range k, f (r (t + 1) ω))) P ∧
      entropicUtility P γ (fun ω ↦ ∑ t ∈ Finset.range k, f (r (t + 1) ω)) =
        (k : ℝ) * entropicUtility P γ (fun ω ↦ f (r 0 ω)) := by
  refine ⟨integrable_exp_sum_comp h_indep hr_meas hr_id hf_meas hf_int k, ?_⟩
  induction k with
  | zero => simp [entropicUtility_const P hγ 0]
  | succ k ih =>
    have h_ind_f : iIndepFun (fun t ω ↦ f (r t ω)) P := h_indep.comp (fun _ ↦ f) (fun _ ↦ hf_meas)
    have h_ind : IndepFun
        (fun ω ↦ ∑ t ∈ Finset.range k, f (r (t + 1) ω)) (fun ω ↦ f (r (k + 1) ω)) P := by
      have h_fin := h_ind_f.indepFun_finset (Finset.Ico 1 (k + 1)) {k + 1}
        (Finset.disjoint_singleton_right.mpr (by simp)) (fun _ ↦ hf_meas.comp (hr_meas _))
      let φ : (↥(Finset.Ico 1 (k + 1)) → ℝ) → ℝ := fun g ↦
        ∑ t : Fin k, g ⟨t.1 + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
      let ψ : (↥({k + 1} : Finset ℕ) → ℝ) → ℝ :=
        fun g ↦ g ⟨k + 1, Finset.mem_singleton_self (k + 1)⟩
      have hφ : Measurable φ := Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_pi_apply _
      have hψ : Measurable ψ := measurable_pi_apply _
      have h_eq1 : (fun ω ↦ ∑ t ∈ Finset.range k, f (r (t + 1) ω)) =
          φ ∘ (fun ω (i : ↥(Finset.Ico 1 (k + 1))) ↦ f (r i.1 ω)) := by
        ext ω; simp [φ, Finset.sum_range]
      rw [h_eq1]; exact h_fin.comp hφ hψ
    have hm : Measurable (fun u : Fin d → ℝ ↦ Real.exp (γ * f u)) :=
      Real.continuous_exp.measurable.comp (hf_meas.const_mul γ)
    have h_k1_int : Integrable (fun ω ↦ Real.exp (γ * f (r (k + 1) ω))) P :=
      ((hr_id (k + 1)).comp hm).integrable_iff.mpr hf_int
    have h_k1_eu := entropicUtility_comp_identDistrib hγ (hr_meas (k + 1)) (hr_meas 0)
      (hr_id (k + 1)) hf_meas
    simp_rw [Finset.sum_range_succ]
    rw [entropicUtility_add_of_indepFun P hγ h_ind
      (integrable_exp_sum_comp h_indep hr_meas hr_id hf_meas hf_int k) h_k1_int,
      ih, h_k1_eu, Nat.cast_succ]
    ring

lemma finiteHorizon_objective_bounds {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ ≠ 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    {π₀ : Fin d → ℝ} (hπ₀ : π₀ ∈ PortfolioSimplex d) (π : AdmissibleStrategy d) :
    ∃ M : ℝ, ∀ n : ℕ, |(n : ℝ)⁻¹ * entropicUtility P γ
      (fun ω ↦ ∑ t ∈ Finset.range n, stepLogWealth c h π₀ π r t ω)| ≤ M := by
  have hr0 := integrable_exp_r_minMax hr (IdentDistrib.refl (hr.measurable 0).aemeasurable)
  let mLo := entropicUtility P γ (fun ω ↦ minLogReturn (r 0 ω)) +
    Real.log (capitalDecayLowerBound c h)
  let mHi := entropicUtility P γ (fun ω ↦ maxLogReturn (r 0 ω))
  refine ⟨max |mLo| |mHi|, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [le_max_of_le_left (abs_nonneg mLo)]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have h_min_sum := entropicUtility_sum_comp_iid hγ hr.indep hr.measurable hr.identDistrib
    measurable_minLogReturn hr0.1 n
  have h_max_sum := entropicUtility_sum_comp_iid hγ hr.indep hr.measurable hr.identDistrib
    measurable_maxLogReturn hr0.2 n
  have h_mu_lo := entropicUtility_mono P hγ (integrable_exp_mul_add_const h_min_sum.1)
    (integrable_exp_sum_stepLogWealth hch hr hπ₀ π n) fun ω ↦ by
      have h_pt := Finset.sum_le_sum (s := Finset.range n)
        fun t _ ↦ (stepLogWealth_bounds hch hπ₀ π r t ω).1
      rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h_pt
  rw [entropicUtility_add_const P hγ h_min_sum.1 _, h_min_sum.2] at h_mu_lo
  have h_mu_hi := entropicUtility_mono P hγ (integrable_exp_sum_stepLogWealth hch hr hπ₀ π n)
    h_max_sum.1 fun ω ↦ Finset.sum_le_sum (s := Finset.range n)
      fun t _ ↦ (stepLogWealth_bounds hch hπ₀ π r t ω).2
  rw [h_max_sum.2] at h_mu_hi
  have h_div_lo : mLo ≤ (n : ℝ)⁻¹ * entropicUtility P γ
      (fun ω ↦ ∑ t ∈ Finset.range n, stepLogWealth c h π₀ π r t ω) := by
    have h1 := mul_le_mul_of_nonneg_left h_mu_lo (inv_nonneg.mpr (le_of_lt hn_pos))
    have h2 : (n : ℝ)⁻¹ * ((n : ℝ) * entropicUtility P γ (fun ω ↦ minLogReturn (r 0 ω)) +
        (n : ℝ) * Real.log (capitalDecayLowerBound c h)) = mLo := by
      dsimp only [mLo]; field_simp [ne_of_gt hn_pos]
    linarith
  have h_div_hi : (n : ℝ)⁻¹ * entropicUtility P γ
      (fun ω ↦ ∑ t ∈ Finset.range n, stepLogWealth c h π₀ π r t ω) ≤ mHi := by
    have h1 := mul_le_mul_of_nonneg_left h_mu_hi (inv_nonneg.mpr (le_of_lt hn_pos))
    have h2 : (n : ℝ)⁻¹ * ((n : ℝ) * entropicUtility P γ (fun ω ↦ maxLogReturn (r 0 ω))) = mHi := by
      dsimp only [mHi]; field_simp [ne_of_gt hn_pos]
    linarith
  rw [abs_le]
  exact ⟨le_trans (neg_le_neg (le_max_of_le_left (neg_le_abs _))) (by linarith [neg_abs_le mLo]),
    h_div_hi.trans (le_max_of_le_right (le_abs_self mHi))⟩

lemma abs_avg_lam_le_of_satisfiesRecursiveBellman {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ ≠ 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) {r₁ : Ω → Fin d → ℝ}
    (hr₁_meas : Measurable r₁) (hr₁ : IdentDistrib r₁ (r 0) P P) {lam : ℕ → ℝ}
    {v : ℕ → (Fin d → ℝ) → ℝ} (hv_meas : ∀ n, Measurable ((PortfolioSimplex d).domRestrict (v n)))
    {B : ℝ} (hv_bdd : ∀ n, ∀ π ∈ PortfolioSimplex d, |v n π| ≤ B)
    (hsol : SatisfiesRecursiveBellman P c h γ r₁ lam v) :
    ∃ M : ℝ, ∀ n : ℕ, |(γ * (n : ℝ))⁻¹ * ∑ t ∈ Finset.range n, lam t| ≤ M := by
  let lo := entropicUtility P γ (fun ω ↦ minLogReturn (r 0 ω)) +
    Real.log (capitalDecayLowerBound c h) - |γ|⁻¹ * B
  let hi := entropicUtility P γ (fun ω ↦ maxLogReturn (r 0 ω)) + |γ|⁻¹ * B
  let Mlam := B + |γ| * max |lo| |hi|
  have hMlam : ∀ n : ℕ, |lam n| ≤ Mlam := fun n ↦ by
    rcases portfolioSimplex_nonempty d with ⟨π₀, hπ₀⟩
    have h_bdd := bddAbove_bellmanKernel hch hγ hr hr₁_meas hr₁ (hv_meas (n + 1))
      (hv_bdd (n + 1)) hπ₀
    have h_sup_le : sSup ((fun π' ↦ bellmanKernel P c h γ r₁ (v (n + 1)) π₀ π') ''
        PortfolioSimplex d) ≤ hi := csSup_le ((portfolioSimplex_nonempty d).image _)
      fun _ ⟨π', hπ', h_eq⟩ ↦ h_eq ▸ (bellmanKernel_bounds hch hγ hr hr₁_meas hr₁
        (hv_meas (n + 1)) (hv_bdd (n + 1)) hπ₀ hπ').2
    have h_le_sup : lo ≤ sSup ((fun π' ↦ bellmanKernel P c h γ r₁ (v (n + 1)) π₀ π') ''
        PortfolioSimplex d) := le_trans (bellmanKernel_bounds hch hγ hr hr₁_meas hr₁
      (hv_meas (n + 1)) (hv_bdd (n + 1)) hπ₀ hπ₀).1 (le_csSup h_bdd (Set.mem_image_of_mem _ hπ₀))
    have h_sup_abs : |sSup ((fun π' ↦ bellmanKernel P c h γ r₁ (v (n + 1)) π₀ π') ''
        PortfolioSimplex d)| ≤ max |lo| |hi| := by
      rw [abs_le]; exact ⟨le_trans (neg_le_neg (le_max_of_le_left (neg_le_abs _)))
        (by linarith [neg_abs_le lo]), h_sup_le.trans (le_max_of_le_right (le_abs_self hi))⟩
    calc |lam n| = |(v n π₀ + lam n) - v n π₀| := by ring_nf
      _ ≤ |v n π₀ + lam n| + |v n π₀| := abs_sub _ _
      _ ≤ |γ| * max |lo| |hi| + B := by
          rw [hsol n π₀ hπ₀, abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left h_sup_abs (abs_nonneg γ)) (hv_bdd n π₀ hπ₀)
      _ = Mlam := add_comm _ _
  refine ⟨|γ|⁻¹ * Mlam, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mul_nonneg (inv_nonneg.mpr (abs_nonneg γ)) ((abs_nonneg _).trans (hMlam 0))]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [abs_mul, abs_inv, abs_mul, abs_of_pos hn_pos, mul_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg γ))
  calc (n : ℝ)⁻¹ * |∑ t ∈ Finset.range n, lam t|
      ≤ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, |lam t| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (le_of_lt hn_pos))
    _ ≤ (n : ℝ)⁻¹ * ∑ _t ∈ Finset.range n, Mlam :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hMlam t)
          (inv_nonneg.mpr (le_of_lt hn_pos))
    _ = Mlam := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          inv_mul_cancel_left₀ (ne_of_gt hn_pos)]

lemma isBoundedUnder_seq_of_abs_le {a : ℕ → ℝ} {M : ℝ} (ha : ∀ n, |a n| ≤ M) :
    IsBoundedUnder (· ≥ ·) atTop a ∧ IsBoundedUnder (· ≤ ·) atTop a :=
  ⟨⟨-M, eventually_atTop.mpr ⟨0, fun n _ ↦ (abs_le.mp (ha n)).1⟩⟩,
   ⟨M, eventually_atTop.mpr ⟨0, fun n _ ↦ (abs_le.mp (ha n)).2⟩⟩⟩

lemma liminf_le_liminf_add_const_of_tendsto_zero {a b : ℕ → ℝ} {C : ℝ}
    (ha_bdd : IsBoundedUnder (· ≥ ·) atTop a)
    (hb_bdd : IsBoundedUnder (· ≥ ·) atTop b ∧ IsBoundedUnder (· ≤ ·) atTop b)
    (h_le : ∀ᶠ n : ℕ in atTop, a n ≤ b n + C / (n : ℝ)) :
    liminf a atTop ≤ liminf b atTop := by
  have hd : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hd) ε hε
  have hd_ev : ∀ᶠ n : ℕ in atTop, C / (n : ℝ) ≤ ε :=
    eventually_atTop.mpr ⟨N, fun n hn ↦ by
      have hlt := hN n hn; rw [Real.dist_eq, sub_zero, abs_lt] at hlt; linarith⟩
  have h_ev : ∀ᶠ n : ℕ in atTop, a n ≤ b n + ε := (h_le.and hd_ev).mono fun _ ⟨h1, h2⟩ ↦ by linarith
  rcases hb_bdd.2 with ⟨U, hU⟩
  rw [Filter.eventually_map] at hU
  have h_bdd_add : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ b n + ε) :=
    ⟨U + ε, Filter.eventually_map.mpr (hU.mono fun _ hn ↦ by linarith)⟩
  have h_lim := liminf_le_liminf h_ev ha_bdd h_bdd_add.isCoboundedUnder_flip
  rwa [liminf_add_const atTop b ε hb_bdd.2.isCoboundedUnder_flip hb_bdd.1] at h_lim

lemma abs_entropicUtility_sub_add_v_le {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ ≠ 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) {π₀ : Fin d → ℝ}
    (hπ₀ : π₀ ∈ PortfolioSimplex d) (π : AdmissibleStrategy d) (n : ℕ)
    {v' : (Fin d → ℝ) → ℝ} (hv'_meas : Measurable ((PortfolioSimplex d).domRestrict v'))
    {B : ℝ} (hv'_bdd : ∀ x ∈ PortfolioSimplex d, |v' x| ≤ B) :
    |entropicUtility P γ (fun ω ↦ ∑ t ∈ Finset.range n, stepLogWealth c h π₀ π r t ω) -
      entropicUtility P γ (fun ω ↦ ∑ t ∈ Finset.range n, stepLogWealth c h π₀ π r t ω +
        γ⁻¹ * v' (preWeight π₀ π r n ω))| ≤ |γ|⁻¹ * B := by
  let C : ℝ := |γ|⁻¹ * B
  have h_sum_int := integrable_exp_sum_stepLogWealth hch hr hπ₀ π n
  have h_sumv_int := integrable_exp_sum_stepLogWealth_add_v hch hr hπ₀ π n hv'_meas hv'_bdd
  have h_v_bd : ∀ ω, |γ⁻¹ * v' (preWeight π₀ π r n ω)| ≤ C := fun ω ↦ by
    rw [abs_mul, abs_inv]
    exact mul_le_mul_of_nonneg_left
      (hv'_bdd _ (preWeight_mem_portfolioSimplex hπ₀ π r n ω)) (inv_nonneg.mpr (abs_nonneg γ))
  have h_lo := entropicUtility_mono P hγ (integrable_exp_mul_add_const (c := -C) h_sum_int)
    h_sumv_int fun ω ↦ by linarith [(abs_le.mp (h_v_bd ω)).1]
  have h_hi := entropicUtility_mono P hγ h_sumv_int
    (integrable_exp_mul_add_const (c := C) h_sum_int) fun ω ↦ by linarith [(abs_le.mp (h_v_bd ω)).2]
  rw [entropicUtility_add_const P hγ h_sum_int (-C)] at h_lo
  rw [entropicUtility_add_const P hγ h_sum_int C] at h_hi
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- **Bellman verification upper bound (long-run objective)**: for every admissible strategy $\pi$,
$J(\pi) \le \liminf_{n \to \infty} (\gamma n)^{-1} \sum_{t=0}^{n-1} \lambda^{(t)}$. -/
theorem longRunObjective_le_of_satisfiesRecursiveBellman {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ ≠ 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) {r₁ : Ω → Fin d → ℝ}
    (hr₁_meas : Measurable r₁) (hr₁ : IdentDistrib r₁ (r 0) P P) {lam : ℕ → ℝ}
    {v : ℕ → (Fin d → ℝ) → ℝ} (hv_meas : ∀ n, Measurable ((PortfolioSimplex d).domRestrict (v n)))
    {B : ℝ} (hv_bdd : ∀ n, ∀ π ∈ PortfolioSimplex d, |v n π| ≤ B)
    (hsol : SatisfiesRecursiveBellman P c h γ r₁ lam v)
    {π₀ : Fin d → ℝ} (hπ₀ : π₀ ∈ PortfolioSimplex d) (π : AdmissibleStrategy d) :
    longRunObjective P c h γ π₀ r π ≤
      liminf (fun n : ℕ ↦ (γ * (n : ℝ))⁻¹ * ∑ t ∈ Finset.range n, lam t) atTop := by
  obtain ⟨Ma, hMa⟩ := finiteHorizon_objective_bounds hch hγ hr hπ₀ π
  obtain ⟨Mb, hb_abs⟩ := abs_avg_lam_le_of_satisfiesRecursiveBellman hch hγ hr hr₁_meas hr₁
    hv_meas hv_bdd hsol
  let Ctot : ℝ := γ⁻¹ * v 0 π₀ + |γ|⁻¹ * B
  have h_step_le : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * entropicUtility P γ
        (fun ω ↦ ∑ t ∈ Finset.range n, stepLogWealth c h π₀ π r t ω) ≤
        (γ * (n : ℝ))⁻¹ * ∑ t ∈ Finset.range n, lam t + Ctot / (n : ℝ) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have h_ver := bellman_verification_upper hch hγ hr hr₁_meas hr₁ hv_meas hv_bdd hsol hπ₀ π n
    have h_diff := (abs_le.mp (abs_entropicUtility_sub_add_v_le hch hγ hr hπ₀ π n
      (hv_meas n) (hv_bdd n))).2
    have h_mul := mul_le_mul_of_nonneg_left (by linarith : entropicUtility P γ
        (fun ω ↦ ∑ t ∈ Finset.range n, stepLogWealth c h π₀ π r t ω) ≤
        γ⁻¹ * (v 0 π₀ + ∑ t ∈ Finset.range n, lam t) + |γ|⁻¹ * B)
      (inv_nonneg.mpr (le_of_lt hn_pos))
    have h_id : (n : ℝ)⁻¹ * (γ⁻¹ * (v 0 π₀ + ∑ t ∈ Finset.range n, lam t) + |γ|⁻¹ * B) =
        (γ * (n : ℝ))⁻¹ * ∑ t ∈ Finset.range n, lam t + Ctot / (n : ℝ) := by
      dsimp only [Ctot]; rw [mul_inv, div_eq_mul_inv]; ring
    linarith
  exact liminf_le_liminf_add_const_of_tendsto_zero
    (isBoundedUnder_seq_of_abs_le hMa).1 (isBoundedUnder_seq_of_abs_le hb_abs) h_step_le

end BellmanVerification

/-! ### 4. Kuratowski–Ryll-Nardzewski measurable Bellman selectors -/

section MeasurableSelector

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma isOpen_eq_iUnion_closed_infDist {Y : Type*} [PseudoMetricSpace Y]
    {U : Set Y} (hU : IsOpen U) (hUc_ne : Uᶜ.Nonempty) :
    U = ⋃ n : ℕ, {y : Y | ((n : ℝ) + 1)⁻¹ ≤ Metric.infDist y Uᶜ} := by
  ext y; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; constructor
  · intro hy
    have hy_not_cl : y ∉ closure Uᶜ := by
      rw [hU.isClosed_compl.closure_eq]; exact Set.notMem_compl_iff.mpr hy
    obtain ⟨n, hn⟩ :=
      exists_nat_one_div_lt ((Metric.infDist_pos_iff_notMem_closure hUc_ne).mp hy_not_cl)
    exact ⟨n, by simpa only [one_div] using le_of_lt hn⟩
  · rintro ⟨n, hn⟩; by_contra hy_not
    have h0 : Metric.infDist y Uᶜ = 0 := Metric.infDist_zero_of_mem hy_not
    have h_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    linarith

private lemma continuous_bellmanSup {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ ≠ 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) {r₁ : Ω → Fin d → ℝ}
    (hr₁_meas : Measurable r₁) (hr₁ : IdentDistrib r₁ (r 0) P P)
    {v' : (Fin d → ℝ) → ℝ} (hv'_cont : ContinuousOn v' (PortfolioSimplex d)) :
    Continuous (fun π : PortfolioSimplex d ↦
      sSup ((fun π' ↦ bellmanKernel P c h γ r₁ v' π.1 π') '' PortfolioSimplex d)) := by
  obtain ⟨B, hv'_bdd⟩ := exists_abs_bound_of_continuousOn_portfolioSimplex hv'_cont
  have hv'_meas := measurable_domRestrict_of_continuousOn hv'_cont
  rw [Metric.continuous_iff]; intro π₀ ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp
    (uniformContinuousOn_log_capitalDecay hch) (ε / 2) (half_pos hε)
  refine ⟨η, hη_pos, fun π h_dist ↦ ?_⟩
  have h_pt_diff : ∀ π' ∈ PortfolioSimplex d,
      |bellmanKernel P c h γ r₁ v' π.1 π' - bellmanKernel P c h γ r₁ v' π₀.1 π'| < ε / 2 := by
    intro π' hπ'
    have h_pair : dist (π.1, π') (π₀.1, π') < η := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Subtype.dist_eq] using h_dist, by simpa using hη_pos⟩
    have h_log := hη (π.1, π') ⟨π.2, hπ'⟩ (π₀.1, π') ⟨π₀.2, hπ'⟩ h_pair
    rw [Real.dist_eq] at h_log
    have h_sub : bellmanKernel P c h γ r₁ v' π.1 π' - bellmanKernel P c h γ r₁ v' π₀.1 π' =
        Real.log (capitalDecay c h π.1 π') - Real.log (capitalDecay c h π₀.1 π') := by
      rw [bellmanKernel_eq_log_decay_add c h hγ hr hr₁_meas hr₁ hv'_meas hv'_bdd π.1 hπ',
        bellmanKernel_eq_log_decay_add c h hγ hr hr₁_meas hr₁ hv'_meas hv'_bdd π₀.1 hπ']; ring
    rwa [h_sub]
  have h_bdd1 := bddAbove_bellmanKernel hch hγ hr hr₁_meas hr₁ hv'_meas hv'_bdd π.2
  have h_bdd2 := bddAbove_bellmanKernel hch hγ hr hr₁_meas hr₁ hv'_meas hv'_bdd π₀.2
  have h_le1 : sSup ((fun π' ↦ bellmanKernel P c h γ r₁ v' π.1 π') '' PortfolioSimplex d) ≤
      sSup ((fun π' ↦ bellmanKernel P c h γ r₁ v' π₀.1 π') '' PortfolioSimplex d) + ε / 2 :=
    csSup_le ((portfolioSimplex_nonempty d).image _) fun _ ⟨π', hπ', h_eq⟩ ↦ by
      rw [← h_eq]; linarith [(abs_lt.mp (h_pt_diff π' hπ')).2,
        le_csSup h_bdd2 (Set.mem_image_of_mem (fun q ↦ bellmanKernel P c h γ r₁ v' π₀.1 q) hπ')]
  have h_le2 : sSup ((fun π' ↦ bellmanKernel P c h γ r₁ v' π₀.1 π') '' PortfolioSimplex d) ≤
      sSup ((fun π' ↦ bellmanKernel P c h γ r₁ v' π.1 π') '' PortfolioSimplex d) + ε / 2 :=
    csSup_le ((portfolioSimplex_nonempty d).image _) fun _ ⟨π', hπ', h_eq⟩ ↦ by
      rw [← h_eq]; linarith [(abs_lt.mp (h_pt_diff π' hπ')).1,
        le_csSup h_bdd1 (Set.mem_image_of_mem (fun q ↦ bellmanKernel P c h γ r₁ v' π.1 q) hπ')]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma isEffrosMeasurable_bellmanArgmax {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ ≠ 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) {r₁ : Ω → Fin d → ℝ}
    (hr₁_meas : Measurable r₁) (hr₁ : IdentDistrib r₁ (r 0) P P)
    {v' : (Fin d → ℝ) → ℝ} (hv'_cont : ContinuousOn v' (PortfolioSimplex d)) :
    let M : PortfolioSimplex d → ℝ := fun π ↦
      sSup ((fun π' ↦ bellmanKernel P c h γ r₁ v' π.1 π') '' PortfolioSimplex d)
    let Φ : PortfolioSimplex d → Set (Fin d → ℝ) := fun π ↦
      {π' ∈ PortfolioSimplex d | bellmanKernel P c h γ r₁ v' π.1 π' = M π}
    (∀ π, (Φ π).Nonempty) ∧ (∀ π, IsClosed (Φ π)) ∧ IsEffrosMeasurable Φ := by
  intro M Φ
  have hK_cont := continuousOn_bellmanKernel hch hγ hr hr₁_meas hr₁ hv'_cont
  have hM_cont := continuous_bellmanSup hch hγ hr hr₁_meas hr₁ hv'_cont
  have : CompactSpace (PortfolioSimplex d) :=
    isCompact_iff_compactSpace.mp (isCompact_portfolioSimplex d)
  have h_slice : ∀ π : PortfolioSimplex d,
      Continuous (fun π' : PortfolioSimplex d ↦ bellmanKernel P c h γ r₁ v' π.1 π'.1) :=
    fun π ↦ hK_cont.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      fun π' ↦ ⟨π.2, π'.2⟩
  have h_ne : ∀ π : PortfolioSimplex d, (Φ π).Nonempty := fun π ↦ by
    have hK_slice : ContinuousOn (fun π' ↦ bellmanKernel P c h γ r₁ v' π.1 π')
        (PortfolioSimplex d) := continuousOn_iff_continuous_domRestrict.mpr (h_slice π)
    rcases exists_maxOn_portfolioSimplex hK_slice with ⟨π_star, hπ_star, _, h_eq⟩
    exact ⟨π_star, hπ_star, h_eq⟩
  have h_closed : ∀ π : PortfolioSimplex d, IsClosed (Φ π) := fun π ↦ by
    have h_img_eq : Φ π = Subtype.val '' {π' : PortfolioSimplex d |
        bellmanKernel P c h γ r₁ v' π.1 π'.1 = M π} := by
      ext π'; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨π', h1⟩, h2, rfl⟩, fun ⟨⟨_, hq⟩, h2, rfl⟩ ↦ ⟨hq, h2⟩⟩
    rw [h_img_eq]
    exact ((isClosed_eq (h_slice π) continuous_const).isCompact.image
      continuous_subtype_val).isClosed
  have h_pre_closed : ∀ A : Set (Fin d → ℝ),
      IsClosed A → IsClosed (SetValuedMap.preimage Φ A) := fun A hA ↦ by
    have hK_prod_cont : Continuous (fun p : PortfolioSimplex d × PortfolioSimplex d ↦
        bellmanKernel P c h γ r₁ v' p.1.1 p.2.1) :=
      hK_cont.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) fun p ↦ ⟨p.1.2, p.2.2⟩
    let G : Set (PortfolioSimplex d × PortfolioSimplex d) :=
      {p | bellmanKernel P c h γ r₁ v' p.1.1 p.2.1 = M p.1}
    let B_set : Set (PortfolioSimplex d × PortfolioSimplex d) := {p | p.2.1 ∈ A}
    have h_pre_eq : SetValuedMap.preimage Φ A = Prod.fst '' (G ∩ B_set) := by
      ext π
      simp only [SetValuedMap.mem_preimage_iff, Set.mem_inter_iff, Set.mem_image,
        Prod.exists, G, B_set, Φ]
      exact ⟨fun ⟨π', ⟨hπ'_S, hK_eq⟩, hπ'_A⟩ ↦ ⟨π, ⟨π', hπ'_S⟩, ⟨hK_eq, hπ'_A⟩, rfl⟩,
        fun ⟨_, π', ⟨hK_eq, hπ'_A⟩, rfl⟩ ↦ ⟨π'.1, ⟨π'.2, hK_eq⟩, hπ'_A⟩⟩
    rw [h_pre_eq]
    exact (((isClosed_eq hK_prod_cont (hM_cont.comp continuous_fst)).inter
      (hA.preimage (continuous_subtype_val.comp continuous_snd))).isCompact.image
      continuous_fst).isClosed
  refine ⟨h_ne, h_closed, fun U hU ↦ ?_⟩
  by_cases hU_univ : U = Set.univ
  · rw [hU_univ, SetValuedMap.preimage_univ, SetValuedMap.dom_eq_univ_of_nonempty h_ne]
    exact MeasurableSet.univ
  · have hUc_ne : Uᶜ.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h_emp ↦ hU_univ (Set.compl_empty_iff.mp h_emp)
    rw [isOpen_eq_iUnion_closed_infDist hU hUc_ne, SetValuedMap.preimage_iUnion]
    exact MeasurableSet.iUnion fun n ↦ (h_pre_closed _
      (isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ))).measurableSet

/-- **Measurable Bellman selector theorem**: for any continuous value function $v'$ on
$\mathcal{S}$, there exists a Borel-measurable map $\mathrm{sel} : \mathbb{R}^d \to \mathcal{S}$
attaining the supremum in `bellmanKernel` at every $\pi \in \mathcal{S}$. -/
theorem exists_measurable_bellmanSelector {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ ≠ 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) {r₁ : Ω → Fin d → ℝ}
    (hr₁_meas : Measurable r₁) (hr₁ : IdentDistrib r₁ (r 0) P P)
    {v' : (Fin d → ℝ) → ℝ} (hv'_cont : ContinuousOn v' (PortfolioSimplex d)) :
    ∃ sel : (Fin d → ℝ) → Fin d → ℝ,
      Measurable sel ∧
      (∀ π, sel π ∈ PortfolioSimplex d) ∧
      ∀ π ∈ PortfolioSimplex d,
        bellmanKernel P c h γ r₁ v' π (sel π) =
          sSup ((fun π' ↦ bellmanKernel P c h γ r₁ v' π π') '' PortfolioSimplex d) := by
  classical
  obtain ⟨h_ne, h_closed, h_effros⟩ :=
    isEffrosMeasurable_bellmanArgmax hch hγ hr hr₁_meas hr₁ hv'_cont
  let sel₀ : PortfolioSimplex d → Fin d → ℝ := measurableSelection h_ne h_closed h_effros
  let sel : (Fin d → ℝ) → Fin d → ℝ := fun π ↦
    if hπ : π ∈ PortfolioSimplex d then sel₀ ⟨π, hπ⟩ else uniformWeight d
  have h_sel_mem : ∀ {π} (hπ : π ∈ PortfolioSimplex d), sel π = sel₀ ⟨π, hπ⟩ :=
    fun hπ ↦ by dsimp only [sel]; split_ifs; rfl
  have h_sel_not : ∀ {π}, π ∉ PortfolioSimplex d → sel π = uniformWeight d :=
    fun hπ ↦ by dsimp only [sel]; split_ifs; rfl
  refine ⟨sel, ?_, ?_, ?_⟩
  · intro A hA
    have h_emb := MeasurableEmbedding.subtype_coe (isClosed_portfolioSimplex d).measurableSet
    have h_img : MeasurableSet ((↑) '' (sel₀ ⁻¹' A) : Set (Fin d → ℝ)) :=
      h_emb.measurableSet_image.mpr ((measurable_measurableSelection h_ne h_closed h_effros) hA)
    have h_mem_iff : ∀ {π} (hπ : π ∈ PortfolioSimplex d),
        sel₀ ⟨π, hπ⟩ ∈ A ↔ π ∈ ((↑) '' (sel₀ ⁻¹' A) : Set (Fin d → ℝ)) := fun {π} hπ ↦
      ⟨fun h ↦ ⟨⟨π, hπ⟩, h, rfl⟩,
        fun ⟨q, hq, heq⟩ ↦ by obtain rfl : q = ⟨π, hπ⟩ := Subtype.ext heq; exact hq⟩
    by_cases hu : uniformWeight d ∈ A
    · have h_pre : sel ⁻¹' A = ((↑) '' (sel₀ ⁻¹' A)) ∪ (PortfolioSimplex d)ᶜ := by
        ext π; by_cases hπ : π ∈ PortfolioSimplex d
        · simp only [Set.mem_preimage, h_sel_mem hπ, Set.mem_union, Set.mem_compl_iff,
            hπ, not_true_eq_false, or_false]; exact h_mem_iff hπ
        · simp only [Set.mem_preimage, h_sel_not hπ, Set.mem_union, Set.mem_compl_iff,
            hπ, not_false_eq_true, or_true, iff_true]; exact hu
      rw [h_pre]; exact h_img.union (isClosed_portfolioSimplex d).measurableSet.compl
    · have h_pre : sel ⁻¹' A = ((↑) '' (sel₀ ⁻¹' A)) := by
        ext π; by_cases hπ : π ∈ PortfolioSimplex d
        · simp only [Set.mem_preimage, h_sel_mem hπ]; exact h_mem_iff hπ
        · simp only [Set.mem_preimage, h_sel_not hπ, Set.mem_image]
          exact ⟨fun h ↦ (hu h).elim, fun ⟨q, _, heq⟩ ↦ False.elim (hπ (heq ▸ q.2))⟩
      rwa [h_pre]
  · intro π; by_cases hπ : π ∈ PortfolioSimplex d
    · rw [h_sel_mem hπ]; exact (measurableSelection_mem h_ne h_closed h_effros ⟨π, hπ⟩).1
    · rw [h_sel_not hπ]; exact uniformWeight_mem_portfolioSimplex d
  · intro π hπ; rw [h_sel_mem hπ]; exact (measurableSelection_mem h_ne h_closed h_effros ⟨π, hπ⟩).2

end MeasurableSelector


end Papers.arxiv_2201_02828
