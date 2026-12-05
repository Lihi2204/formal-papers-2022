module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Persio, Yuri Kondratiev, Viktorya
   Vardanyan, "Diffusion Approximation for Transport Equations with Dissipative Drifts for Time
   Dependent Coefficients", arXiv:2211.03839, https://arxiv.org/abs/2211.03839. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03839.Defs

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.Martingale.ConvexComposition
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Probability.Martingale.MaximalInequality.Basic

/-!
# Section 3: Zeroth Order Approximation under Uniform Lipschitz and Linear Growth Conditions

This module formalizes Section 3 ("Zeroth Order Approximation", lines 146–259) of Luca Di Persio,
Yuri Kondratiev, and Viktorya Vardanyan, *Diffusion Approximation for Transport Equations with
Dissipative Drifts for Time Dependent Coefficients* (`arXiv:2211.03839v1`), proving Theorem 3.1
together with every intermediate estimate in its proof.

## Main declarations

* `Papers.arxiv_2211_03839.one_add_integral_norm_sq_le`: Equation `(1.5)` (`\label{(1.5)}`,
  lines 170–187), bounding $1 + \mathbb{E}[\|X^\varepsilon(t)\|^2]$ via Itô's formula and
  Grönwall's lemma.
* `Papers.arxiv_2211_03839.zerothOrderLipschitzBound`,
  `Papers.arxiv_2211_03839.monotone_zerothOrderLipschitzBound`,
  `Papers.arxiv_2211_03839.zerothOrderLipschitzBound_nonneg`: explicit monotone increasing
  function $a(t)$ expressed in terms of $K_T$, $L_T$, and $\mathbb{E}[\|x_0\|^2]$.
* `Papers.arxiv_2211_03839.integral_norm_sq_sub_ode_le`,
  `Papers.arxiv_2211_03839.integral_norm_sq_sub_ode_le_eps_sq`: Theorem 3.1 Part 1 (lines
  162, 189–213), proving $\mathbb{E}[\|X^\varepsilon(t) - x(t)\|^2] \le \varepsilon^2 a(t)$.
* `Papers.arxiv_2211_03839.sSup_norm_sub_ode_le`: Equation `(1.6)` (`\label{(1.6)}`,
  lines 215–221), decomposing $\sup_{0 \le s \le t} \|X^\varepsilon(s) - x(s)\|$ into drift and
  stochastic integral contributions.
* `Papers.arxiv_2211_03839.measureReal_drift_integral_gt_le`: Equation `(1.7)` (`\label{(1.7)}`,
  lines 222–234), bounding the drift tail via Chebyshev and Cauchy–Schwarz.
* `Papers.arxiv_2211_03839.kolmogorov_vector_itoIntegral_ineq`: Equation
  `\eqref{KolmogorovIntegral}` (lines 237–239), generalized Kolmogorov maximal inequality for
  vector multi-Brownian Itô integrals with exact constant $1 / C^2$.
* `Papers.arxiv_2211_03839.measureReal_diffusion_sSup_gt_le`: Equation `(1.8)` (`\label{(1.8)}`,
  lines 241–248), bounding the stochastic integral tail.
* `Papers.arxiv_2211_03839.theorem_zeroth_order_lipschitz_of_le`,
  `Papers.arxiv_2211_03839.theorem_zeroth_order_lipschitz`: Theorem 3.1 (`\label{Theorem 1.2}`,
  lines 150–167).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_03839

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### Private Helpers -/

section Helpers

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}

private lemma integrableOn_const_Ioc (c : ℝ) (T : ℝ≥0) :
    IntegrableOn (fun _ : ℝ≥0 ↦ c) (Set.Ioc 0 T) nnvolume := by
  rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
  exact integrable_const c

private lemma integrableOn_exp_mul_coe_Ioc (α : ℝ) (T : ℝ≥0) :
    IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (α * (s : ℝ))) (Set.Ioc 0 T) nnvolume := by
  have hcont : Continuous (fun s : ℝ≥0 ↦ Real.exp (α * (s : ℝ))) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)
  exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self

omit [IsProbabilityMeasure P] in
private lemma integrable_norm_sq_of_memLp_coord {Y : Ω → EuclideanSpace ℝ n}
    (hY : ∀ i : n, MemLp (fun ω ↦ (Y ω).ofLp i) 2 P) :
    Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P := by
  have hrew : (fun ω ↦ ‖Y ω‖ ^ 2) = fun ω ↦ ∑ i : n, ((Y ω).ofLp i) ^ 2 := by
    ext ω
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hrew]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hY i).integrable_sq

omit [IsProbabilityMeasure P] in
private lemma brownianIntegrable_const_mul {c : ℝ} {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) :
    BrownianIntegrable ℱ P (fun s ω ↦ c * H s ω) := by
  refine ⟨hH.1.const_mul c, fun T ↦ ?_⟩
  have hrew : Function.uncurry (fun s ω ↦ c * H s ω) = fun p ↦ c * Function.uncurry H p := rfl
  rw [hrew]
  exact (hH.2 T).const_mul c

omit [IsProbabilityMeasure P] in
private lemma brownianIntegrable_of_const_mul_ne_zero {c : ℝ} (hc : c ≠ 0) {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P (fun s ω ↦ c * H s ω)) :
    BrownianIntegrable ℱ P H := by
  have hrew : H = fun s ω ↦ c⁻¹ * (c * H s ω) := by
    ext s ω; rw [inv_mul_cancel_left₀ hc]
  rw [hrew]
  exact brownianIntegrable_const_mul hH

private lemma integrable_isVectorMultiItoProcess_drift_diff_prod
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b) (T : ℝ≥0) :
    Integrable (fun p : ℝ≥0 × Ω ↦
      2 * ⟪X p.1 p.2, a p.1 p.2⟫_ℝ + ∑ k : ι, ‖b k p.1 p.2‖ ^ 2)
      ((timeMeasure T).prod P) := by
  classical
  have h := hX.integrable_quadForm_const_integrand hW_cont (1 : Matrix n n ℝ) T
  refine h.congr (.of_forall fun p ↦ ?_)
  have h1 : (X p.1 p.2).ofLp ⬝ᵥ ((1 : Matrix n n ℝ) *ᵥ (a p.1 p.2).ofLp) =
      ⟪X p.1 p.2, a p.1 p.2⟫_ℝ := by
    rw [Matrix.one_mulVec, PiLp.inner_apply]
    simp only [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm]
  have h2 (k : ι) : (b k p.1 p.2).ofLp ⬝ᵥ ((1 : Matrix n n ℝ) *ᵥ (b k p.1 p.2).ofLp) =
      ‖b k p.1 p.2‖ ^ 2 := by
    rw [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  simp only [h1, h2]

omit [IsProbabilityMeasure P] in
private lemma martingale_finset_sum {κ : Type*} (s : Finset κ)
    {M : κ → ℝ≥0 → Ω → ℝ} (hM : ∀ k ∈ s, Martingale (M k) ℱ P) :
    Martingale (fun t ω ↦ ∑ k ∈ s, M k t ω) ℱ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact martingale_zero ℝ ℱ P
  | insert a s ha ih =>
    have h1 := hM a (Finset.mem_insert_self a s)
    have h2 := ih fun k hk ↦ hM k (Finset.mem_insert_of_mem hk)
    have hadd := h1.add h2
    have hrew : M a + (fun t ω ↦ ∑ k ∈ s, M k t ω) =
        fun t ω ↦ ∑ k ∈ insert a s, M k t ω := by
      ext t ω; simp [Finset.sum_insert ha]
    rwa [hrew] at hadd

omit [IsProbabilityMeasure P] in
private lemma submartingale_finset_sum {κ : Type*} (s : Finset κ)
    {S : κ → ℝ≥0 → Ω → ℝ} (hS : ∀ k ∈ s, Submartingale (S k) ℱ P) :
    Submartingale (fun t ω ↦ ∑ k ∈ s, S k t ω) ℱ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (martingale_zero ℝ ℱ P).submartingale
  | insert a s ha ih =>
    have h1 := hS a (Finset.mem_insert_self a s)
    have h2 := ih fun k hk ↦ hS k (Finset.mem_insert_of_mem hk)
    have hadd := h1.add h2
    have hrew : S a + (fun t ω ↦ ∑ k ∈ s, S k t ω) =
        fun t ω ↦ ∑ k ∈ insert a s, S k t ω := by
      ext t ω; simp [Finset.sum_insert ha]
    rwa [hrew] at hadd

end Helpers

/-! ### 1. Equation `(1.5)`: Uniform Second-Moment Bound -/

section MomentBound

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}

/-- **Equation `(1.5)` (`\label{(1.5)}`, lines 170–187)**:
Under the linear growth condition `HasLinearGrowthCoeff T K_T b σ`, any strong $L^2$ solution
$X^\varepsilon$ of the perturbed SDE satisfies
$$1 + \mathbb{E}[\|X^\varepsilon(t)\|^2] \le
  (1 + \mathbb{E}[\|x_0\|^2]) \exp\big((2 K_T + \varepsilon^2 K_T^2) t\big)$$
for all $t \in [0, T]$. -/
theorem one_add_integral_norm_sq_le
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {T : ℝ≥0} {K_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hlin : HasLinearGrowthCoeff T K_T b σ)
    {ε : ℝ} {x₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsPerturbedSDESolution ℱ W P hW b σ ε x₀ X)
    {t : ℝ≥0} (ht : t ≤ T) :
    1 + ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤
      (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) * Real.exp ((2 * K_T + ε ^ 2 * K_T ^ 2) * (t : ℝ)) := by
  let m (s : ℝ≥0) : ℝ := 1 + ∫ ω, ‖X s ω‖ ^ 2 ∂P
  have hα : 0 ≤ 2 * K_T + ε ^ 2 * K_T ^ 2 :=
    add_nonneg (by linarith [(hasLinearGrowthCoeff_iff.mp hlin).1]) (by positivity)
  have hm_int : IntegrableOn m (Set.Ioc 0 T) nnvolume :=
    (integrableOn_const_Ioc 1 T).add
      (integrableOn_integral_norm_sq_isVectorMultiItoProcess hW_cont hX.isVectorMultiItoProcess T)
  have hineq : ∀ u ≤ T,
      m u ≤ (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) +
        (2 * K_T + ε ^ 2 * K_T ^ 2) * ∫ s in Set.Ioc 0 u, m s ∂nnvolume := by
    intro u hu
    have hito := hX.integral_norm_sq_sub_eq hW_cont hW_orth u
    have hjoint := integrable_isVectorMultiItoProcess_drift_diff_prod hW_cont
      hX.isVectorMultiItoProcess u
    have hjoint' : Integrable (fun p : ℝ≥0 × Ω ↦
        2 * ⟪X p.1 p.2, b p.1 (X p.1 p.2)⟫_ℝ + ε ^ 2 * diffusionNormSq σ p.1 (X p.1 p.2))
        ((timeMeasure u).prod P) := by
      refine hjoint.congr (.of_forall fun p ↦ ?_)
      dsimp only
      rw [diffusionNormSq_apply, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hL_int : IntegrableOn (fun s ↦
        ∫ ω, (2 * ⟪X s ω, b s (X s ω)⟫_ℝ + ε ^ 2 * diffusionNormSq σ s (X s ω)) ∂P)
        (Set.Ioc 0 u) nnvolume := by
      rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
      exact hjoint'.integral_prod_left
    have hR_int : IntegrableOn (fun s ↦ (2 * K_T + ε ^ 2 * K_T ^ 2) * m s)
        (Set.Ioc 0 u) nnvolume :=
      (hm_int.mono_set (Set.Ioc_subset_Ioc_right hu)).const_mul _
    have houter :
        (∫ s in Set.Ioc 0 u,
          (∫ ω, (2 * ⟪X s ω, b s (X s ω)⟫_ℝ + ε ^ 2 * diffusionNormSq σ s (X s ω)) ∂P) ∂nnvolume) ≤
        ∫ s in Set.Ioc 0 u, ((2 * K_T + ε ^ 2 * K_T ^ 2) * m s) ∂nnvolume := by
      refine integral_mono_ae hL_int hR_int ?_
      have hae_int : ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 u)),
          Integrable (fun ω ↦
            2 * ⟪X s ω, b s (X s ω)⟫_ℝ + ε ^ 2 * diffusionNormSq σ s (X s ω)) P := by
        rw [← timeMeasure_eq_nnvolume_restrict]
        exact hjoint'.prod_right_ae
      filter_upwards [hae_int, ae_restrict_mem measurableSet_Ioc] with s hs_int hs_mem
      have hsT : s ≤ T := hs_mem.2.trans hu
      have hX_sq : Integrable (fun ω ↦ ‖X s ω‖ ^ 2) P :=
        integrable_norm_sq_of_memLp_coord fun i ↦ (hX.coord i).memLp_X s
      have hRHS_int : Integrable (fun ω ↦
          (2 * K_T + ε ^ 2 * K_T ^ 2) * (1 + ‖X s ω‖ ^ 2)) P :=
        ((integrable_const (1 : ℝ)).add hX_sq).const_mul _
      have hpt (ω : Ω) :
          2 * ⟪X s ω, b s (X s ω)⟫_ℝ + ε ^ 2 * diffusionNormSq σ s (X s ω) ≤
            (2 * K_T + ε ^ 2 * K_T ^ 2) * (1 + ‖X s ω‖ ^ 2) := by
        have h1 := hlin.inner_drift_le hsT (X s ω)
        have h2 := hlin.diffusionNormSq_le hsT (X s ω)
        have h3 : ε ^ 2 * diffusionNormSq σ s (X s ω) ≤
            ε ^ 2 * (K_T ^ 2 * (1 + ‖X s ω‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg ε)
        linarith
      calc ∫ ω, (2 * ⟪X s ω, b s (X s ω)⟫_ℝ + ε ^ 2 * diffusionNormSq σ s (X s ω)) ∂P
          ≤ ∫ ω, ((2 * K_T + ε ^ 2 * K_T ^ 2) * (1 + ‖X s ω‖ ^ 2)) ∂P :=
              integral_mono hs_int hRHS_int hpt
        _ = (2 * K_T + ε ^ 2 * K_T ^ 2) * m s := by
              rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hX_sq,
                integral_const, probReal_univ, one_smul]
    rw [integral_const_mul] at houter
    dsimp only [m]
    linarith
  exact gronwall_lemma_Ioc hα hm_int hineq t ht

end MomentBound

/-! ### 2. Explicit Monotone Bound and Theorem 3.1 Part 1 -/

section PartOne

/-- Explicit monotone increasing bound $a(t)$ from Theorem 3.1 (lines 165, 206–213):
$$a(t) = e^{2 L_T t} K_T^2 \int_0^t (1 + \mathbb{E}[\|x_0\|^2]) e^{(2 K_T + K_T^2) s}\,ds.$$ -/
def zerothOrderLipschitzBound (K_T L_T E_x₀_sq : ℝ) (t : ℝ≥0) : ℝ :=
  Real.exp (2 * L_T * (t : ℝ)) * K_T ^ 2 *
    ∫ s in Set.Ioc 0 t, (1 + E_x₀_sq) * Real.exp ((2 * K_T + K_T ^ 2) * (s : ℝ)) ∂nnvolume

/-- Definitional unfolding of `zerothOrderLipschitzBound`. -/
theorem zerothOrderLipschitzBound_def (K_T L_T E_x₀_sq : ℝ) :
    zerothOrderLipschitzBound K_T L_T E_x₀_sq = fun (t : ℝ≥0) ↦
      Real.exp (2 * L_T * (t : ℝ)) * K_T ^ 2 *
        ∫ s in Set.Ioc 0 t,
          (1 + E_x₀_sq) * Real.exp ((2 * K_T + K_T ^ 2) * (s : ℝ)) ∂nnvolume := by rfl

/-- Pointwise evaluation of `zerothOrderLipschitzBound`. -/
@[simp, grind =]
theorem zerothOrderLipschitzBound_apply (K_T L_T E_x₀_sq : ℝ) (t : ℝ≥0) :
    zerothOrderLipschitzBound K_T L_T E_x₀_sq t =
      Real.exp (2 * L_T * (t : ℝ)) * K_T ^ 2 *
        ∫ s in Set.Ioc 0 t,
          (1 + E_x₀_sq) * Real.exp ((2 * K_T + K_T ^ 2) * (s : ℝ)) ∂nnvolume := by rfl

/-- Nonnegativity of `zerothOrderLipschitzBound` whenever `0 ≤ E_x₀_sq`. -/
theorem zerothOrderLipschitzBound_nonneg {K_T L_T E_x₀_sq : ℝ} (hE : 0 ≤ E_x₀_sq) (t : ℝ≥0) :
    0 ≤ zerothOrderLipschitzBound K_T L_T E_x₀_sq t := by
  rw [zerothOrderLipschitzBound_apply]
  refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) ?_
  exact setIntegral_nonneg measurableSet_Ioc fun s _ ↦
    mul_nonneg (by linarith) (Real.exp_pos _).le

/-- Monotonicity of `zerothOrderLipschitzBound` on `ℝ≥0` whenever `0 ≤ L_T` and `0 ≤ E_x₀_sq`. -/
theorem monotone_zerothOrderLipschitzBound {K_T L_T E_x₀_sq : ℝ}
    (hL : 0 ≤ L_T) (hE : 0 ≤ E_x₀_sq) :
    Monotone (zerothOrderLipschitzBound K_T L_T E_x₀_sq) := by
  intro t₁ t₂ hle
  rw [zerothOrderLipschitzBound_apply, zerothOrderLipschitzBound_apply]
  have hexp : Real.exp (2 * L_T * (t₁ : ℝ)) ≤ Real.exp (2 * L_T * (t₂ : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hle) (by linarith)
  have hint_nn :
      0 ≤ ∫ s in Set.Ioc 0 t₁,
        (1 + E_x₀_sq) * Real.exp ((2 * K_T + K_T ^ 2) * (s : ℝ)) ∂nnvolume :=
    setIntegral_nonneg measurableSet_Ioc fun s _ ↦ mul_nonneg (by linarith) (Real.exp_pos _).le
  have hint_le :
      (∫ s in Set.Ioc 0 t₁,
        (1 + E_x₀_sq) * Real.exp ((2 * K_T + K_T ^ 2) * (s : ℝ)) ∂nnvolume) ≤
      ∫ s in Set.Ioc 0 t₂,
        (1 + E_x₀_sq) * Real.exp ((2 * K_T + K_T ^ 2) * (s : ℝ)) ∂nnvolume := by
    refine setIntegral_mono_set
      ((integrableOn_exp_mul_coe_Ioc (2 * K_T + K_T ^ 2) t₂).const_mul (1 + E_x₀_sq)) ?_ ?_
    · exact Eventually.of_forall fun s ↦ mul_nonneg (by linarith) (Real.exp_pos _).le
    · exact Eventually.of_forall (Set.Ioc_subset_Ioc_right hle)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hexp (sq_nonneg K_T)) hint_le hint_nn
    (mul_nonneg (Real.exp_pos _).le (sq_nonneg K_T))

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}

/-- **Theorem 3.1 Part 1 (exact $\varepsilon$-dependent form, lines 189–209)**:
For every $\varepsilon \in \mathbb{R}$ and $t \in [0, T]$,
$$\mathbb{E}[\|X^\varepsilon(t) - x(t)\|^2] \le
  \varepsilon^2 e^{2 L_T t} K_T^2
    \int_0^t (1 + \mathbb{E}[\|x_0\|^2]) e^{(2 K_T + \varepsilon^2 K_T^2) s}\,ds.$$ -/
theorem integral_norm_sq_sub_ode_le
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {T : ℝ≥0} {K_T L_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hlin : HasLinearGrowthCoeff T K_T b σ)
    (hlip : HasUniformLipschitzCoeff T L_T b σ)
    {ε : ℝ} {x₀ : Ω → EuclideanSpace ℝ n} {X x : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsPerturbedSDESolution ℱ W P hW b σ ε x₀ X)
    (hx : IsODESolution ℱ P b x₀ x)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖X t ω - x t ω‖ ^ 2 ∂P ≤
      ε ^ 2 * (Real.exp (2 * L_T * (t : ℝ)) * K_T ^ 2 *
        ∫ s in Set.Ioc 0 t,
          (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) *
            Real.exp ((2 * K_T + ε ^ 2 * K_T ^ 2) * (s : ℝ)) ∂nnvolume) := by
  have hdiff := hX.sub_ode_isVectorMultiItoProcess hW_cont hx
  let m (s : ℝ≥0) : ℝ := ∫ ω, ‖X s ω - x s ω‖ ^ 2 ∂P
  let g (s : ℝ≥0) : ℝ := 1 + ∫ ω, ‖X s ω‖ ^ 2 ∂P
  have hm_int : IntegrableOn m (Set.Ioc 0 t) nnvolume := by
    simpa only [m, Pi.sub_apply] using
      integrableOn_integral_norm_sq_isVectorMultiItoProcess hW_cont hdiff t
  have hg_int : IntegrableOn g (Set.Ioc 0 t) nnvolume :=
    (integrableOn_const_Ioc 1 t).add
      (integrableOn_integral_norm_sq_isVectorMultiItoProcess hW_cont hX.isVectorMultiItoProcess t)
  let C : ℝ := ε ^ 2 * K_T ^ 2 * ∫ s in Set.Ioc 0 t, g s ∂nnvolume
  have hα : 0 ≤ 2 * L_T := by linarith [(hasUniformLipschitzCoeff_iff.mp hlip).1]
  have hineq : ∀ u ≤ t, m u ≤ C + (2 * L_T) * ∫ s in Set.Ioc 0 u, m s ∂nnvolume := by
    intro u hu
    have hito := hX.integral_norm_sq_sub_ode_eq hW_cont hW_orth hx u
    have hjoint := integrable_isVectorMultiItoProcess_drift_diff_prod hW_cont hdiff u
    have hjoint' : Integrable (fun p : ℝ≥0 × Ω ↦
        2 * ⟪X p.1 p.2 - x p.1 p.2, b p.1 (X p.1 p.2) - b p.1 (x p.1 p.2)⟫_ℝ +
          ε ^ 2 * diffusionNormSq σ p.1 (X p.1 p.2))
        ((timeMeasure u).prod P) := by
      refine hjoint.congr (.of_forall fun p ↦ ?_)
      simp only [Pi.sub_apply, diffusionNormSq_apply, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hL_int : IntegrableOn (fun s ↦
        ∫ ω, (2 * ⟪X s ω - x s ω, b s (X s ω) - b s (x s ω)⟫_ℝ +
          ε ^ 2 * diffusionNormSq σ s (X s ω)) ∂P)
        (Set.Ioc 0 u) nnvolume := by
      rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
      exact hjoint'.integral_prod_left
    have hR_int : IntegrableOn (fun s ↦ 2 * L_T * m s + ε ^ 2 * K_T ^ 2 * g s)
        (Set.Ioc 0 u) nnvolume :=
      ((hm_int.mono_set (Set.Ioc_subset_Ioc_right hu)).const_mul _).add
        ((hg_int.mono_set (Set.Ioc_subset_Ioc_right hu)).const_mul _)
    have houter :
        (∫ s in Set.Ioc 0 u,
          (∫ ω, (2 * ⟪X s ω - x s ω, b s (X s ω) - b s (x s ω)⟫_ℝ +
            ε ^ 2 * diffusionNormSq σ s (X s ω)) ∂P) ∂nnvolume) ≤
        ∫ s in Set.Ioc 0 u, (2 * L_T * m s + ε ^ 2 * K_T ^ 2 * g s) ∂nnvolume := by
      refine integral_mono_ae hL_int hR_int ?_
      have hae_int : ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 u)),
          Integrable (fun ω ↦
            2 * ⟪X s ω - x s ω, b s (X s ω) - b s (x s ω)⟫_ℝ +
              ε ^ 2 * diffusionNormSq σ s (X s ω)) P := by
        rw [← timeMeasure_eq_nnvolume_restrict]
        exact hjoint'.prod_right_ae
      filter_upwards [hae_int, ae_restrict_mem measurableSet_Ioc] with s hs_int hs_mem
      have hsT : s ≤ T := (hs_mem.2.trans hu).trans ht
      have hdiff_sq : Integrable (fun ω ↦ ‖X s ω - x s ω‖ ^ 2) P :=
        integrable_norm_sq_of_memLp_coord fun i ↦ by
          simpa only [Pi.sub_apply] using (hdiff i).memLp_X s
      have hX_sq : Integrable (fun ω ↦ ‖X s ω‖ ^ 2) P :=
        integrable_norm_sq_of_memLp_coord fun i ↦ (hX.coord i).memLp_X s
      have h1X : Integrable (fun ω ↦ 1 + ‖X s ω‖ ^ 2) P :=
        (integrable_const (1 : ℝ)).add hX_sq
      have hRHS_int : Integrable (fun ω ↦
          2 * L_T * ‖X s ω - x s ω‖ ^ 2 + ε ^ 2 * K_T ^ 2 * (1 + ‖X s ω‖ ^ 2)) P :=
        (hdiff_sq.const_mul _).add (h1X.const_mul _)
      have hpt (ω : Ω) :
          2 * ⟪X s ω - x s ω, b s (X s ω) - b s (x s ω)⟫_ℝ +
            ε ^ 2 * diffusionNormSq σ s (X s ω) ≤
          2 * L_T * ‖X s ω - x s ω‖ ^ 2 + ε ^ 2 * K_T ^ 2 * (1 + ‖X s ω‖ ^ 2) := by
        have h1 := hlip.inner_drift_sub_le hsT (X s ω) (x s ω)
        have h2 := hlin.diffusionNormSq_le hsT (X s ω)
        have h3 : ε ^ 2 * diffusionNormSq σ s (X s ω) ≤
            ε ^ 2 * (K_T ^ 2 * (1 + ‖X s ω‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg ε)
        linarith
      calc ∫ ω, (2 * ⟪X s ω - x s ω, b s (X s ω) - b s (x s ω)⟫_ℝ +
              ε ^ 2 * diffusionNormSq σ s (X s ω)) ∂P
          ≤ ∫ ω, (2 * L_T * ‖X s ω - x s ω‖ ^ 2 +
              ε ^ 2 * K_T ^ 2 * (1 + ‖X s ω‖ ^ 2)) ∂P :=
              integral_mono hs_int hRHS_int hpt
        _ = 2 * L_T * m s + ε ^ 2 * K_T ^ 2 * g s := by
              rw [integral_add (hdiff_sq.const_mul _) (h1X.const_mul _),
                integral_const_mul, integral_const_mul,
                integral_add (integrable_const (1 : ℝ)) hX_sq,
                integral_const, probReal_univ, one_smul]
    have hsplit :
        (∫ s in Set.Ioc 0 u, (2 * L_T * m s + ε ^ 2 * K_T ^ 2 * g s) ∂nnvolume) =
          (2 * L_T) * (∫ s in Set.Ioc 0 u, m s ∂nnvolume) +
            ε ^ 2 * K_T ^ 2 * (∫ s in Set.Ioc 0 u, g s ∂nnvolume) := by
      rw [integral_add ((hm_int.mono_set (Set.Ioc_subset_Ioc_right hu)).const_mul _)
        ((hg_int.mono_set (Set.Ioc_subset_Ioc_right hu)).const_mul _),
        integral_const_mul, integral_const_mul]
    have hg_mono : (∫ s in Set.Ioc 0 u, g s ∂nnvolume) ≤ ∫ s in Set.Ioc 0 t, g s ∂nnvolume := by
      refine setIntegral_mono_set hg_int ?_ ?_
      · exact Eventually.of_forall fun s ↦ by
          dsimp only [g, Pi.zero_apply]
          have hnn : 0 ≤ ∫ ω, ‖X s ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
          linarith
      · exact Eventually.of_forall (Set.Ioc_subset_Ioc_right hu)
    have hC_ge : ε ^ 2 * K_T ^ 2 * (∫ s in Set.Ioc 0 u, g s ∂nnvolume) ≤ C :=
      mul_le_mul_of_nonneg_left hg_mono (by positivity)
    dsimp only [m]
    rw [hito]
    linarith [houter, hsplit, hC_ge]
  have hgron := gronwall_lemma_Ioc hα hm_int hineq t le_rfl
  have hg_bound :
      (∫ s in Set.Ioc 0 t, g s ∂nnvolume) ≤
      ∫ s in Set.Ioc 0 t,
        (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) *
          Real.exp ((2 * K_T + ε ^ 2 * K_T ^ 2) * (s : ℝ)) ∂nnvolume := by
    refine setIntegral_mono_on hg_int
      ((integrableOn_exp_mul_coe_Ioc (2 * K_T + ε ^ 2 * K_T ^ 2) t).const_mul _)
      measurableSet_Ioc fun s hs ↦ ?_
    exact one_add_integral_norm_sq_le hW_cont hW_orth hlin hX (hs.2.trans ht)
  have hcoef_nn : 0 ≤ ε ^ 2 * K_T ^ 2 * Real.exp (2 * L_T * (t : ℝ)) := by positivity
  calc ∫ ω, ‖X t ω - x t ω‖ ^ 2 ∂P
      ≤ C * Real.exp (2 * L_T * (t : ℝ)) := hgron
    _ = (ε ^ 2 * K_T ^ 2 * Real.exp (2 * L_T * (t : ℝ))) *
          ∫ s in Set.Ioc 0 t, g s ∂nnvolume := by dsimp only [C]; ring
    _ ≤ (ε ^ 2 * K_T ^ 2 * Real.exp (2 * L_T * (t : ℝ))) *
          ∫ s in Set.Ioc 0 t,
            (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) *
              Real.exp ((2 * K_T + ε ^ 2 * K_T ^ 2) * (s : ℝ)) ∂nnvolume :=
          mul_le_mul_of_nonneg_left hg_bound hcoef_nn
    _ = ε ^ 2 * (Real.exp (2 * L_T * (t : ℝ)) * K_T ^ 2 *
          ∫ s in Set.Ioc 0 t,
            (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) *
              Real.exp ((2 * K_T + ε ^ 2 * K_T ^ 2) * (s : ℝ)) ∂nnvolume) := by ring

/-- **Theorem 3.1 Part 1 (uniform bound for $|\varepsilon| \le 1$, lines 162, 206–213)**:
For $|\varepsilon| \le 1$ and $t \in [0, T]$,
$$\mathbb{E}[\|X^\varepsilon(t) - x(t)\|^2] \le
  \varepsilon^2 \cdot \mathrm{zerothOrderLipschitzBound}(K_T, L_T, \mathbb{E}[\|x_0\|^2], t).$$ -/
theorem integral_norm_sq_sub_ode_le_eps_sq
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {T : ℝ≥0} {K_T L_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hlin : HasLinearGrowthCoeff T K_T b σ)
    (hlip : HasUniformLipschitzCoeff T L_T b σ)
    {ε : ℝ} (hε : |ε| ≤ 1)
    {x₀ : Ω → EuclideanSpace ℝ n} {X x : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsPerturbedSDESolution ℱ W P hW b σ ε x₀ X)
    (hx : IsODESolution ℱ P b x₀ x)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖X t ω - x t ω‖ ^ 2 ∂P ≤
      ε ^ 2 * zerothOrderLipschitzBound K_T L_T (∫ ω, ‖x₀ ω‖ ^ 2 ∂P) t := by
  have h1 := integral_norm_sq_sub_ode_le hW_cont hW_orth hlin hlip hX hx ht
  have hε_sq : ε ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact (sq_le_one_iff₀ (abs_nonneg ε)).mpr hε
  have hE_nn : 0 ≤ ∫ ω, ‖x₀ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hint_le :
      (∫ s in Set.Ioc 0 t,
        (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) *
          Real.exp ((2 * K_T + ε ^ 2 * K_T ^ 2) * (s : ℝ)) ∂nnvolume) ≤
      ∫ s in Set.Ioc 0 t,
        (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) *
          Real.exp ((2 * K_T + K_T ^ 2) * (s : ℝ)) ∂nnvolume := by
    refine setIntegral_mono_on
      ((integrableOn_exp_mul_coe_Ioc (2 * K_T + ε ^ 2 * K_T ^ 2) t).const_mul _)
      ((integrableOn_exp_mul_coe_Ioc (2 * K_T + K_T ^ 2) t).const_mul _)
      measurableSet_Ioc fun s _ ↦ ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
    refine mul_le_mul_of_nonneg_right ?_ s.coe_nonneg
    nlinarith [sq_nonneg K_T]
  rw [zerothOrderLipschitzBound_apply]
  refine h1.trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hint_le (mul_nonneg (Real.exp_pos _).le (sq_nonneg K_T)))
    (sq_nonneg ε)

end PartOne

/-! ### 3. Equation `(1.6)`: Pathwise Supremum Decomposition -/

section PathwiseSupremum

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}

private lemma euclideanSpace_eq_sum_single [DecidableEq n] (v : EuclideanSpace ℝ n) :
    v = ∑ i : n, (v.ofLp i) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

private lemma integrableOn_vec_of_coord {f : ℝ≥0 → EuclideanSpace ℝ n} {S : Set ℝ≥0}
    (hf : ∀ i : n, IntegrableOn (fun s ↦ (f s).ofLp i) S nnvolume) :
    IntegrableOn f S nnvolume := by
  classical
  have hrew : f = fun s ↦ ∑ i : n, ((f s).ofLp i) • EuclideanSpace.single i (1 : ℝ) :=
    funext fun s ↦ euclideanSpace_eq_sum_single (f s)
  rw [hrew]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hf i).smul_const _

private lemma integral_vec_ofLp {f : ℝ≥0 → EuclideanSpace ℝ n} {S : Set ℝ≥0}
    (hf : ∀ i : n, IntegrableOn (fun s ↦ (f s).ofLp i) S nnvolume) (j : n) :
    (∫ s in S, f s ∂nnvolume).ofLp j = ∫ s in S, (f s).ofLp j ∂nnvolume := by
  classical
  have hrew : f = fun s ↦ ∑ i : n, ((f s).ofLp i) • EuclideanSpace.single i (1 : ℝ) :=
    funext fun s ↦ euclideanSpace_eq_sum_single (f s)
  have hsum : ∫ s in S, f s ∂nnvolume =
      ∑ i : n, (∫ s in S, (f s).ofLp i ∂nnvolume) • EuclideanSpace.single i (1 : ℝ) := by
    conv_lhs => rw [hrew]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hf i).smul_const _]
    refine Finset.sum_congr rfl fun i _ ↦ integral_smul_const _ _
  rw [hsum]
  simp [Pi.single_apply]

private lemma ae_forall_integrableOn_of_brownianIntegrable {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 T) nnvolume := by
  have hnat : ∀ m : ℕ, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 (m : ℝ≥0)) nnvolume := by
    intro m
    have hint : Integrable (Function.uncurry H) ((timeMeasure (m : ℝ≥0)).prod P) :=
      (hH.memLp_timeMeasure (m : ℝ≥0)).integrable one_le_two
    filter_upwards [hint.prod_left_ae] with ω hω
    rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
    exact hω
  filter_upwards [ae_all_iff.mpr hnat] with ω hω T
  obtain ⟨m, hm⟩ := exists_nat_ge T
  exact (hω m).mono_set (Set.Ioc_subset_Ioc_right hm)

/-- **Equation `(1.6)` (`\label{(1.6)}`, lines 215–221)**:
Almost surely, the pathwise supremum of $\|X^\varepsilon(s) - x(s)\|$ over $s \in [0, t]$ is
bounded by the drift integral plus $|\varepsilon|$ times the pathwise supremum of the stochastic
integral:
$$\sup_{0 \le s \le t} \|X^\varepsilon(s) - x(s)\| \le
  \int_0^t \|b(s, X^\varepsilon(s)) - b(s, x(s))\|\,ds +
  |\varepsilon| \sup_{0 \le s \le t}
    \Big\|\sum_{k \in \iota} \int_0^s \sigma_k(v, X^\varepsilon(v))\,dW_k(v)\Big\|.$$ -/
theorem sSup_norm_sub_ode_le
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {ε : ℝ} {x₀ : Ω → EuclideanSpace ℝ n} {X x : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsPerturbedSDESolution ℱ W P hW b σ ε x₀ X)
    (hx : IsODESolution ℱ P b x₀ x) (t : ℝ≥0) :
    ∀ᵐ ω ∂P,
      sSup ((fun s ↦ ‖X s ω - x s ω‖) '' Set.Icc 0 t) ≤
        (∫ s in Set.Ioc 0 t, ‖b s (X s ω) - b s (x s ω)‖ ∂nnvolume) +
        |ε| * sSup ((fun s ↦ ‖WithLp.toLp 2 (fun i : n ↦
          ∑ k : ι, (hW k).itoIntegral (fun v ω' ↦ (σ k v (X v ω')).ofLp i) s ω)‖) ''
          Set.Icc 0 t) := by
  have hdiff := hX.sub_ode_isVectorMultiItoProcess hW_cont hx
  have hcont_diff : ∀ᵐ ω ∂P, ∀ i : n, Continuous (fun s ↦ (X s ω - x s ω).ofLp i) :=
    ae_all_iff.mpr fun i ↦ by simpa only [Pi.sub_apply] using (hdiff i).ae_continuous_X
  have hint_drift : ∀ᵐ ω ∂P, ∀ i : n, ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ (b s (X s ω) - b s (x s ω)).ofLp i) (Set.Ioc 0 T) nnvolume :=
    ae_all_iff.mpr fun i ↦
      ae_forall_integrableOn_of_brownianIntegrable (hdiff i).brownianIntegrable_drift
  have hae_q : ∀ᵐ ω ∂P, ∀ (q : ℚ) (i : n),
      (X (Real.toNNReal (q : ℝ)) ω - x (Real.toNNReal (q : ℝ)) ω).ofLp i =
        (∫ v in Set.Ioc 0 (Real.toNNReal (q : ℝ)),
          (b v (X v ω) - b v (x v ω)).ofLp i ∂nnvolume) +
          ∑ k : ι, (hW k).itoIntegral
            (fun v ω' ↦ ε * (σ k v (X v ω')).ofLp i) (Real.toNNReal (q : ℝ)) ω := by
    refine ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun i ↦ ?_
    filter_upwards [(hdiff i).ae_eq (Real.toNNReal (q : ℝ))] with ω hω
    simpa only [Pi.sub_apply, Pi.zero_apply, WithLp.ofLp_zero, zero_add,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using hω
  have hsurj : Function.Surjective Real.toNNReal := fun x ↦ ⟨(x : ℝ), Real.toNNReal_coe⟩
  have hdense : DenseRange (fun q : ℚ ↦ Real.toNNReal (q : ℝ)) :=
    hsurj.denseRange.comp (Rat.denseRange_cast (𝕜 := ℝ)) continuous_real_toNNReal
  by_cases hε : ε = 0
  · subst hε
    have hI0 : ∀ᵐ ω ∂P, ∀ (i : n) (k : ι), ∀ s : ℝ≥0,
        (hW k).itoIntegral (fun v ω' ↦ (0 : ℝ) * (σ k v (X v ω')).ofLp i) s ω = 0 := by
      refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ ?_
      have h0eq : (fun v ω' ↦ (0 : ℝ) * (σ k v (X v ω')).ofLp i) = 0 := by ext v ω'; simp
      rw [h0eq]
      exact (hW k).itoIntegral_zero_indist (hW_cont k)
    filter_upwards [hcont_diff, hint_drift, hae_q, hI0] with ω hcd hid hq hzero
    have hEq_all (s : ℝ≥0) :
        X s ω - x s ω = ∫ v in Set.Ioc 0 s, (b v (X v ω) - b v (x v ω)) ∂nnvolume := by
      ext i
      rw [integral_vec_ofLp (fun j ↦ hid j s) i]
      have hLHS : Continuous (fun u : ℝ≥0 ↦ (X u ω - x u ω).ofLp i) := hcd i
      have hRHS : Continuous (fun u : ℝ≥0 ↦
          ∫ v in Set.Ioc 0 u, (b v (X v ω) - b v (x v ω)).ofLp i ∂nnvolume) :=
        continuous_integral_Ioc_of_forall_integrable (hid i)
      have heq_fn : (fun u : ℝ≥0 ↦ (X u ω - x u ω).ofLp i) =
          fun u : ℝ≥0 ↦ ∫ v in Set.Ioc 0 u, (b v (X v ω) - b v (x v ω)).ofLp i ∂nnvolume := by
        refine hdense.equalizer hLHS hRHS (funext fun q ↦ ?_)
        dsimp only [Function.comp_apply]
        have hqi := hq q i
        have hsum0 : ∑ k : ι,
            (hW k).itoIntegral (fun v ω' ↦ (0 : ℝ) * (σ k v (X v ω')).ofLp i)
              (Real.toNNReal (q : ℝ)) ω = 0 :=
          Finset.sum_eq_zero fun k _ ↦ hzero i k (Real.toNNReal (q : ℝ))
        rw [hsum0, add_zero] at hqi
        exact hqi
      exact congrFun heq_fn s
    rw [abs_zero, zero_mul, add_zero]
    refine csSup_le ⟨‖X 0 ω - x 0 ω‖, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    rw [hEq_all s]
    have hint_t : IntegrableOn (fun v ↦ ‖b v (X v ω) - b v (x v ω)‖) (Set.Ioc 0 t) nnvolume :=
      (integrableOn_vec_of_coord fun j ↦ hid j t).norm
    calc ‖∫ v in Set.Ioc 0 s, (b v (X v ω) - b v (x v ω)) ∂nnvolume‖
        ≤ ∫ v in Set.Ioc 0 s, ‖b v (X v ω) - b v (x v ω)‖ ∂nnvolume :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ v in Set.Ioc 0 t, ‖b v (X v ω) - b v (x v ω)‖ ∂nnvolume :=
            setIntegral_mono_set hint_t (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall (Set.Ioc_subset_Ioc_right hs.2))
  · have hσ_bi (k : ι) (i : n) :
        BrownianIntegrable ℱ P (fun v ω' ↦ (σ k v (X v ω')).ofLp i) :=
      brownianIntegrable_of_const_mul_ne_zero hε ((hX.coord i).brownianIntegrable_diff k)
    have hcmul : ∀ᵐ ω ∂P, ∀ (i : n) (k : ι) (s : ℝ≥0),
        (hW k).itoIntegral (fun v ω' ↦ ε * (σ k v (X v ω')).ofLp i) s ω =
          ε * (hW k).itoIntegral (fun v ω' ↦ (σ k v (X v ω')).ofLp i) s ω :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦
        (hW k).itoIntegral_const_mul_indist (hW_cont k) (hσ_bi k i) ε
    have hcont_I : ∀ᵐ ω ∂P, ∀ (i : n) (k : ι),
        Continuous (fun s ↦ (hW k).itoIntegral (fun v ω' ↦ (σ k v (X v ω')).ofLp i) s ω) :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦
        (hW k).ae_continuous_itoIntegral (hW_cont k) (hσ_bi k i)
    filter_upwards [hcont_diff, hint_drift, hae_q, hcmul, hcont_I] with ω hcd hid hq hcm hci
    let M (s : ℝ≥0) : EuclideanSpace ℝ n :=
      WithLp.toLp 2 (fun i : n ↦
        ∑ k : ι, (hW k).itoIntegral (fun v ω' ↦ (σ k v (X v ω')).ofLp i) s ω)
    have hM_cont : Continuous M :=
      (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).comp
        (continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun k _ ↦ hci i k)
    have hEq_all (s : ℝ≥0) :
        X s ω - x s ω =
          (∫ v in Set.Ioc 0 s, (b v (X v ω) - b v (x v ω)) ∂nnvolume) + ε • M s := by
      ext i
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M]
      rw [integral_vec_ofLp (fun j ↦ hid j s) i]
      have hLHS : Continuous (fun u : ℝ≥0 ↦ (X u ω - x u ω).ofLp i) := hcd i
      have hRHS : Continuous (fun u : ℝ≥0 ↦
          (∫ v in Set.Ioc 0 u, (b v (X v ω) - b v (x v ω)).ofLp i ∂nnvolume) +
            ε * ∑ k : ι, (hW k).itoIntegral (fun v ω' ↦ (σ k v (X v ω')).ofLp i) u ω) :=
        (continuous_integral_Ioc_of_forall_integrable (hid i)).add
          (continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦ hci i k))
      have heq_fn : (fun u : ℝ≥0 ↦ (X u ω - x u ω).ofLp i) =
          fun u : ℝ≥0 ↦
            (∫ v in Set.Ioc 0 u, (b v (X v ω) - b v (x v ω)).ofLp i ∂nnvolume) +
              ε * ∑ k : ι, (hW k).itoIntegral (fun v ω' ↦ (σ k v (X v ω')).ofLp i) u ω := by
        refine hdense.equalizer hLHS hRHS (funext fun q ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [hq q i, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ hcm i k (Real.toNNReal (q : ℝ))
      exact congrFun heq_fn s
    have hbdd_M : BddAbove ((fun s ↦ ‖M s‖) '' Set.Icc 0 t) :=
      (isCompact_Icc.image (continuous_norm.comp hM_cont)).bddAbove
    have hint_t : IntegrableOn (fun v ↦ ‖b v (X v ω) - b v (x v ω)‖) (Set.Ioc 0 t) nnvolume :=
      (integrableOn_vec_of_coord fun j ↦ hid j t).norm
    refine csSup_le ⟨‖X 0 ω - x 0 ω‖, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    rw [hEq_all s]
    have h1 : ‖∫ v in Set.Ioc 0 s, (b v (X v ω) - b v (x v ω)) ∂nnvolume‖ ≤
        ∫ v in Set.Ioc 0 t, ‖b v (X v ω) - b v (x v ω)‖ ∂nnvolume :=
      (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_set hint_t (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall (Set.Ioc_subset_Ioc_right hs.2)))
    have h2 : ‖ε • M s‖ ≤ |ε| * sSup ((fun u ↦ ‖M u‖) '' Set.Icc 0 t) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd_M ⟨s, hs, rfl⟩) (abs_nonneg ε)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

end PathwiseSupremum

/-! ### 4. Equation `(1.7)`: Drift Tail Estimate -/

section DriftTail

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}

private lemma measureReal_gt_le_inv_sq_mul_integral_sq {ξ : Ω → ℝ}
    (hξ_sq_int : Integrable (fun ω ↦ (ξ ω) ^ 2) P)
    {c : ℝ} (hc : 0 < c) :
    P.real {ω | c < ξ ω} ≤ c⁻¹ ^ 2 * ∫ ω, (ξ ω) ^ 2 ∂P := by
  have hsub : {ω | c < ξ ω} ⊆ {ω | c ^ 2 ≤ (ξ ω) ^ 2} := by
    intro ω hω
    exact (pow_le_pow_left₀ hc.le hω.le 2)
  have hcheb := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg (ξ ω))
    hξ_sq_int (c ^ 2)
  have hmono : P.real {ω | c < ξ ω} ≤ P.real {ω | c ^ 2 ≤ (ξ ω) ^ 2} :=
    measureReal_mono hsub
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hreal : c ^ 2 * P.real {ω | c ^ 2 ≤ (ξ ω) ^ 2} ≤ ∫ ω, (ξ ω) ^ 2 ∂P := by
    have h1 := hcheb
    rwa [Measure.real]
  have hdiv : P.real {ω | c ^ 2 ≤ (ξ ω) ^ 2} ≤ c⁻¹ ^ 2 * ∫ ω, (ξ ω) ^ 2 ∂P := by
    rw [inv_pow]
    calc P.real {ω | c ^ 2 ≤ (ξ ω) ^ 2}
        = (c ^ 2)⁻¹ * (c ^ 2 * P.real {ω | c ^ 2 ≤ (ξ ω) ^ 2}) := by field_simp
      _ ≤ (c ^ 2)⁻¹ * ∫ ω, (ξ ω) ^ 2 ∂P :=
            mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hc2.le)
  exact hmono.trans hdiv

/-- **Equation `(1.7)` (`\label{(1.7)}`, lines 222–234)**:
By Chebyshev's inequality, Cauchy–Schwarz, the uniform Lipschitz condition, and Theorem 3.1 Part 1,
for $t \le T$, $\delta > 0$, and $|\varepsilon| \le 1$,
$$P\Big\{\int_0^t \|b(s, X^\varepsilon(s)) - b(s, x(s))\|\,ds > \frac{\delta}{2}\Big\} \le
  4 t L_T^2 \delta^{-2} \varepsilon^2 \int_0^t a(s)\,ds.$$ -/
theorem measureReal_drift_integral_gt_le
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {T : ℝ≥0} {K_T L_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hlin : HasLinearGrowthCoeff T K_T b σ)
    (hlip : HasUniformLipschitzCoeff T L_T b σ)
    {ε : ℝ} (hε : |ε| ≤ 1)
    {x₀ : Ω → EuclideanSpace ℝ n} {X x : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsPerturbedSDESolution ℱ W P hW b σ ε x₀ X)
    (hx : IsODESolution ℱ P b x₀ x)
    {t : ℝ≥0} (ht : t ≤ T) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | δ / 2 < ∫ s in Set.Ioc 0 t, ‖b s (X s ω) - b s (x s ω)‖ ∂nnvolume} ≤
      4 * (t : ℝ) * L_T ^ 2 * δ⁻¹ ^ 2 * ε ^ 2 *
        ∫ s in Set.Ioc 0 t,
          zerothOrderLipschitzBound K_T L_T (∫ ω, ‖x₀ ω‖ ^ 2 ∂P) s ∂nnvolume := by
  have hdiff := hX.sub_ode_isVectorMultiItoProcess hW_cont hx
  let g (s : ℝ≥0) (ω : Ω) : ℝ := ‖b s (X s ω) - b s (x s ω)‖
  let ξ (ω : Ω) : ℝ := ∫ s in Set.Ioc 0 t, g s ω ∂nnvolume
  have hg_sq_int : Integrable (fun p : ℝ≥0 × Ω ↦ (g p.1 p.2) ^ 2) ((timeMeasure t).prod P) := by
    have hrew : (fun p : ℝ≥0 × Ω ↦ (g p.1 p.2) ^ 2) =
        fun p ↦ ∑ i : n, ((b p.1 (X p.1 p.2) - b p.1 (x p.1 p.2)).ofLp i) ^ 2 := by
      ext p
      dsimp only [g]
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      ((hdiff i).brownianIntegrable_drift.memLp_timeMeasure t).integrable_sq
  have hg_aem : AEStronglyMeasurable (Function.uncurry g) ((timeMeasure t).prod P) := by
    have hsum_aem : AEStronglyMeasurable
        (∑ i : n, fun p : ℝ≥0 × Ω ↦ ((b p.1 (X p.1 p.2) - b p.1 (x p.1 p.2)).ofLp i) ^ 2)
        ((timeMeasure t).prod P) :=
      Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
        ((hdiff i).brownianIntegrable_drift.memLp_timeMeasure t).aestronglyMeasurable.pow 2
    have hrew : Function.uncurry g =
        fun p : ℝ≥0 × Ω ↦ Real.sqrt
          ((∑ i : n, fun q : ℝ≥0 × Ω ↦
            ((b q.1 (X q.1 q.2) - b q.1 (x q.1 q.2)).ofLp i) ^ 2) p) := by
      ext p
      dsimp only [Function.uncurry, g]
      rw [Finset.sum_apply, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    rw [hrew]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hsum_aem
  have hg_memLp : MemLp (Function.uncurry g) 2 ((timeMeasure t).prod P) :=
    (memLp_two_iff_integrable_sq hg_aem).mpr hg_sq_int
  have hg_int : Integrable (Function.uncurry g) ((timeMeasure t).prod P) :=
    hg_memLp.integrable one_le_two
  have hξ_aem : AEStronglyMeasurable ξ P := by
    have hrew : ξ = fun ω ↦ ∫ s, Function.uncurry g (s, ω) ∂(timeMeasure t) := by
      ext ω; simp [ξ, timeMeasure_eq_nnvolume_restrict]
    rw [hrew]
    exact hg_int.integral_prod_right.aestronglyMeasurable
  have hCS : ∀ᵐ ω ∂P, (ξ ω) ^ 2 ≤ (t : ℝ) * ∫ s in Set.Ioc 0 t, (g s ω) ^ 2 ∂nnvolume := by
    filter_upwards [hg_sq_int.prod_left_ae, hg_int.prod_left_ae] with ω hω_sq hω_int
    have hmem : MemLp (fun s ↦ g s ω) 2 (timeMeasure t) :=
      (memLp_two_iff_integrable_sq hω_int.aestronglyMeasurable).mpr hω_sq
    have hcs := sq_setIntegral_Ioc_abs_le hmem
    simpa only [ξ, g, abs_of_nonneg (norm_nonneg _)] using hcs
  have hdom_int : Integrable (fun ω ↦ (t : ℝ) * ∫ s in Set.Ioc 0 t, (g s ω) ^ 2 ∂nnvolume) P := by
    simp_rw [← timeMeasure_eq_nnvolume_restrict]
    exact hg_sq_int.integral_prod_right.const_mul (t : ℝ)
  have hξ_sq_int : Integrable (fun ω ↦ (ξ ω) ^ 2) P := by
    refine hdom_int.mono' (hξ_aem.pow 2) ?_
    filter_upwards [hCS] with ω hω
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hcheb := measureReal_gt_le_inv_sq_mul_integral_sq hξ_sq_int (half_pos hδ)
  have hfubini :
      (∫ ω, (∫ s in Set.Ioc 0 t, (g s ω) ^ 2 ∂nnvolume) ∂P) =
      ∫ s in Set.Ioc 0 t, (∫ ω, (g s ω) ^ 2 ∂P) ∂nnvolume := by
    simp_rw [← timeMeasure_eq_nnvolume_restrict]
    exact (integral_integral_swap hg_sq_int).symm
  have hbound_int :
      (∫ s in Set.Ioc 0 t, (∫ ω, (g s ω) ^ 2 ∂P) ∂nnvolume) ≤
      L_T ^ 2 * ε ^ 2 * ∫ s in Set.Ioc 0 t,
        zerothOrderLipschitzBound K_T L_T (∫ ω, ‖x₀ ω‖ ^ 2 ∂P) s ∂nnvolume := by
    have hL_int : IntegrableOn (fun s ↦ ∫ ω, (g s ω) ^ 2 ∂P) (Set.Ioc 0 t) nnvolume := by
      rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
      exact hg_sq_int.integral_prod_left
    have ha_cont : Continuous (zerothOrderLipschitzBound K_T L_T (∫ ω, ‖x₀ ω‖ ^ 2 ∂P)) := by
      rw [zerothOrderLipschitzBound_def]
      refine ((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul
        continuous_const).mul ?_
      exact continuous_integral_Ioc_of_forall_integrable fun S ↦
        (integrableOn_exp_mul_coe_Ioc (2 * K_T + K_T ^ 2) S).const_mul _
    have ha_int : IntegrableOn (zerothOrderLipschitzBound K_T L_T (∫ ω, ‖x₀ ω‖ ^ 2 ∂P))
        (Set.Ioc 0 t) nnvolume :=
      (ha_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    rw [← integral_const_mul]
    refine integral_mono_ae hL_int (ha_int.const_mul _) ?_
    have hae_g : ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 t)),
        Integrable (fun ω ↦ (g s ω) ^ 2) P := by
      rw [← timeMeasure_eq_nnvolume_restrict]
      exact hg_sq_int.prod_right_ae
    filter_upwards [hae_g, ae_restrict_mem measurableSet_Ioc] with s hs_int hs_mem
    have hsT : s ≤ T := hs_mem.2.trans ht
    have hdiff_sq : Integrable (fun ω ↦ ‖X s ω - x s ω‖ ^ 2) P :=
      integrable_norm_sq_of_memLp_coord fun i ↦ by
        simpa only [Pi.sub_apply] using (hdiff i).memLp_X s
    calc ∫ ω, (g s ω) ^ 2 ∂P
        ≤ ∫ ω, (L_T ^ 2 * ‖X s ω - x s ω‖ ^ 2) ∂P :=
            integral_mono hs_int (hdiff_sq.const_mul _) fun ω ↦
              hlip.norm_drift_sub_sq_le hsT (X s ω) (x s ω)
      _ = L_T ^ 2 * ∫ ω, ‖X s ω - x s ω‖ ^ 2 ∂P := integral_const_mul _ _
      _ ≤ L_T ^ 2 * (ε ^ 2 * zerothOrderLipschitzBound K_T L_T (∫ ω, ‖x₀ ω‖ ^ 2 ∂P) s) :=
            mul_le_mul_of_nonneg_left
              (integral_norm_sq_sub_ode_le_eps_sq hW_cont hW_orth hlin hlip hε hX hx hsT)
              (sq_nonneg L_T)
      _ = L_T ^ 2 * ε ^ 2 * zerothOrderLipschitzBound K_T L_T (∫ ω, ‖x₀ ω‖ ^ 2 ∂P) s := by ring
  have hE_le :
      (∫ ω, (ξ ω) ^ 2 ∂P) ≤
      (t : ℝ) * L_T ^ 2 * ε ^ 2 * ∫ s in Set.Ioc 0 t,
        zerothOrderLipschitzBound K_T L_T (∫ ω, ‖x₀ ω‖ ^ 2 ∂P) s ∂nnvolume := by
    calc ∫ ω, (ξ ω) ^ 2 ∂P
        ≤ ∫ ω, ((t : ℝ) * ∫ s in Set.Ioc 0 t, (g s ω) ^ 2 ∂nnvolume) ∂P :=
            integral_mono_ae hξ_sq_int hdom_int hCS
      _ = (t : ℝ) * ∫ ω, (∫ s in Set.Ioc 0 t, (g s ω) ^ 2 ∂nnvolume) ∂P :=
            integral_const_mul _ _
      _ = (t : ℝ) * ∫ s in Set.Ioc 0 t, (∫ ω, (g s ω) ^ 2 ∂P) ∂nnvolume := by rw [hfubini]
      _ ≤ (t : ℝ) * (L_T ^ 2 * ε ^ 2 * ∫ s in Set.Ioc 0 t,
            zerothOrderLipschitzBound K_T L_T (∫ ω, ‖x₀ ω‖ ^ 2 ∂P) s ∂nnvolume) :=
            mul_le_mul_of_nonneg_left hbound_int t.coe_nonneg
      _ = (t : ℝ) * L_T ^ 2 * ε ^ 2 * ∫ s in Set.Ioc 0 t,
            zerothOrderLipschitzBound K_T L_T (∫ ω, ‖x₀ ω‖ ^ 2 ∂P) s ∂nnvolume := by ring
  have hinv : (δ / 2)⁻¹ ^ 2 = 4 * δ⁻¹ ^ 2 := by
    have hδ0 : δ ≠ 0 := hδ.ne'
    field_simp
    ring
  calc P.real {ω | δ / 2 < ξ ω}
      ≤ (δ / 2)⁻¹ ^ 2 * ∫ ω, (ξ ω) ^ 2 ∂P := hcheb
    _ = (4 * δ⁻¹ ^ 2) * ∫ ω, (ξ ω) ^ 2 ∂P := by rw [hinv]
    _ ≤ (4 * δ⁻¹ ^ 2) * ((t : ℝ) * L_T ^ 2 * ε ^ 2 * ∫ s in Set.Ioc 0 t,
          zerothOrderLipschitzBound K_T L_T (∫ ω, ‖x₀ ω‖ ^ 2 ∂P) s ∂nnvolume) :=
          mul_le_mul_of_nonneg_left hE_le (by positivity)
    _ = 4 * (t : ℝ) * L_T ^ 2 * δ⁻¹ ^ 2 * ε ^ 2 * ∫ s in Set.Ioc 0 t,
          zerothOrderLipschitzBound K_T L_T (∫ ω, ‖x₀ ω‖ ^ 2 ∂P) s ∂nnvolume := by ring

end DriftTail

/-! ### 5. Generalized Kolmogorov Inequality and Equation `(1.8)` -/

section DiffusionTail

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}

omit [Fintype n] [IsProbabilityMeasure P] in
private lemma isVectorMultiItoProcess_itoIntegral
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (H : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (hH : ∀ k i, BrownianIntegrable ℱ P (fun s ω ↦ (H k s ω).ofLp i)) :
    IsVectorMultiItoProcess ℱ W P hW
      (fun s ω ↦ WithLp.toLp 2 (fun i : n ↦
        ∑ k : ι, (hW k).itoIntegral (fun v ω' ↦ (H k v ω').ofLp i) s ω))
      0 0 H := by
  have h0_bi : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) := by
    refine ⟨stronglyMeasurable_zero, fun T ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    have hu0 : Function.uncurry (0 : ℝ≥0 → Ω → ℝ) = 0 := by ext ⟨t, ω⟩; rfl
    rw [hu0]; exact MemLp.zero
  intro i
  rw [isMultiItoProcess_iff]
  refine ⟨stronglyMeasurable_zero, MemLp.zero, ?_, ?_, ?_, h0_bi, fun k ↦ hH k i, ?_⟩
  · have hsum : StronglyMeasurable[ℱ.predictable]
        (∑ k : ι, Function.uncurry ((hW k).itoIntegral (fun v ω' ↦ (H k v ω').ofLp i))) :=
      Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
        (hW k).isStronglyPredictable_itoIntegral (hW_cont k) (hH k i)
    have hrew : Function.uncurry (fun s ω ↦
        ∑ k : ι, (hW k).itoIntegral (fun v ω' ↦ (H k v ω').ofLp i) s ω) =
        ∑ k : ι, Function.uncurry ((hW k).itoIntegral (fun v ω' ↦ (H k v ω').ofLp i)) := by
      ext ⟨s, ω⟩; simp [Finset.sum_apply]
    have hpred : IsStronglyPredictable ℱ
        (fun s ω ↦ ∑ k : ι, (hW k).itoIntegral (fun v ω' ↦ (H k v ω').ofLp i) s ω) := by
      change StronglyMeasurable[ℱ.predictable] (Function.uncurry (fun s ω ↦
        ∑ k : ι, (hW k).itoIntegral (fun v ω' ↦ (H k v ω').ofLp i) s ω))
      exact hrew ▸ hsum
    exact hpred
  · filter_upwards [ae_all_iff.mpr fun k : ι ↦
      (hW k).ae_continuous_itoIntegral (hW_cont k) (hH k i)] with ω hω
    exact continuous_finsetSum Finset.univ fun k _ ↦ hω k
  · intro s
    exact memLp_finsetSum Finset.univ fun k _ ↦
      (hW k).memLp_itoIntegral (hW_cont k) (hH k i) s
  · intro s
    exact Eventually.of_forall fun ω ↦ by simp

/-- **Generalized Kolmogorov inequality (`\eqref{KolmogorovIntegral}`, lines 237–239)**:
For any vector-valued `BrownianIntegrable` integrand $H$ driven by cross-orthogonal continuous
filtered Brownian motions and any threshold $C > 0$,
$$P\Big\{\sup_{0 \le s \le t}
  \Big\|\sum_{k \in \iota} \int_0^s H_k(v)\,dW_k(v)\Big\| > C\Big\}
  \le \frac{1}{C^2} \int_0^t \mathbb{E}\Big[\sum_{k \in \iota} \|H_k(s)\|^2\Big]\,ds.$$ -/
theorem kolmogorov_vector_itoIntegral_ineq
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    (H : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (hH : ∀ k i, BrownianIntegrable ℱ P (fun s ω ↦ (H k s ω).ofLp i))
    {C : ℝ} (hC : 0 < C) (t : ℝ≥0) :
    P.real {ω | C < sSup ((fun s ↦ ‖WithLp.toLp 2 (fun i : n ↦
      ∑ k : ι, (hW k).itoIntegral (fun v ω' ↦ (H k v ω').ofLp i) s ω)‖) '' Set.Icc 0 t)} ≤
      (1 / C ^ 2) * ∫ s in Set.Ioc 0 t, (∫ ω, ∑ k : ι, ‖H k s ω‖ ^ 2 ∂P) ∂nnvolume := by
  let M (s : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ n :=
    WithLp.toLp 2 (fun i : n ↦
      ∑ k : ι, (hW k).itoIntegral (fun v ω' ↦ (H k v ω').ofLp i) s ω)
  let Mcoord (i : n) (s : ℝ≥0) (ω : Ω) : ℝ :=
    ∑ k : ι, (hW k).itoIntegral (fun v ω' ↦ (H k v ω').ofLp i) s ω
  have hMcoord_mart (i : n) : Martingale (Mcoord i) ℱ P :=
    martingale_finset_sum Finset.univ fun k _ ↦
      (hW k).martingale_itoIntegral (hW_cont k) (hH k i)
  have hMcoord_sq_sub (i : n) : Submartingale (fun s ω ↦ (Mcoord i s ω) ^ 2) ℱ P :=
    (hMcoord_mart i).submartingale_convex_comp (Even.convexOn_pow (by decide : Even 2))
      (continuous_pow 2) fun s ↦
        (memLp_finsetSum Finset.univ fun k _ ↦
          (hW k).memLp_itoIntegral (hW_cont k) (hH k i) s).integrable_sq
  have hS_eq : (fun s ω ↦ ‖M s ω‖ ^ 2) = fun s ω ↦ ∑ i : n, (Mcoord i s ω) ^ 2 := by
    ext s ω
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [M, Mcoord, Real.norm_eq_abs, sq_abs]
  have hS_sub : Submartingale (fun s ω ↦ ‖M s ω‖ ^ 2) ℱ P := by
    rw [hS_eq]
    exact submartingale_finset_sum Finset.univ fun i _ ↦ hMcoord_sq_sub i
  have hS_cont : ∀ᵐ ω ∂P, ∀ s < t,
      ContinuousWithinAt (fun u ↦ ‖M u ω‖ ^ 2) (Set.Ioi s) s := by
    have hcont_all : ∀ᵐ ω ∂P, ∀ i : n, ∀ k : ι,
        Continuous (fun u ↦ (hW k).itoIntegral (fun v ω' ↦ (H k v ω').ofLp i) u ω) :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦
        (hW k).ae_continuous_itoIntegral (hW_cont k) (hH k i)
    filter_upwards [hcont_all] with ω hω s _
    have hc : Continuous (fun u ↦ ‖M u ω‖ ^ 2) := by
      have hrew : (fun u ↦ ‖M u ω‖ ^ 2) = fun u ↦ ∑ i : n, (Mcoord i u ω) ^ 2 := by
        ext u; exact congrFun (congrFun hS_eq u) ω
      rw [hrew]
      exact continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_finsetSum Finset.univ fun k _ ↦ hω i k).pow 2
    exact hc.continuousWithinAt
  let c : ℝ≥0 := ⟨C ^ 2, sq_nonneg C⟩
  have hdoob := hS_sub.mul_measure_exists_le_lt_le
    (fun s ω ↦ sq_nonneg ‖M s ω‖) hS_cont c
  have hset : {ω | C < sSup ((fun s ↦ ‖M s ω‖) '' Set.Icc 0 t)} ⊆
      {ω | ∃ s ≤ t, (c : ℝ) < ‖M s ω‖ ^ 2} := by
    intro ω hω
    change C < sSup ((fun s ↦ ‖M s ω‖) '' Set.Icc 0 t) at hω
    have hbdd : BddAbove ((fun s ↦ ‖M s ω‖) '' Set.Icc 0 t) := by
      by_contra hnb
      rw [Real.sSup_of_not_bddAbove hnb] at hω
      linarith
    have hne : ((fun s ↦ ‖M s ω‖) '' Set.Icc 0 t).Nonempty :=
      ⟨‖M 0 ω‖, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, hlt⟩ := (lt_csSup_iff hbdd hne).mp hω
    refine ⟨s, hs.2, ?_⟩
    exact pow_lt_pow_left₀ hlt hC.le (by decide)
  have hmeas_le :
      (c : ℝ≥0∞) * P {ω | C < sSup ((fun s ↦ ‖M s ω‖) '' Set.Icc 0 t)} ≤
        ENNReal.ofReal (∫ ω, ‖M t ω‖ ^ 2 ∂P) := by
    calc (c : ℝ≥0∞) * P {ω | C < sSup ((fun s ↦ ‖M s ω‖) '' Set.Icc 0 t)}
        ≤ (c : ℝ≥0∞) * P {ω | ∃ s ≤ t, (c : ℝ) < ‖M s ω‖ ^ 2} := by gcongr
      _ ≤ ENNReal.ofReal (∫ ω, ‖M t ω‖ ^ 2 ∂P) := hdoob
  have hreal :
      C ^ 2 * P.real {ω | C < sSup ((fun s ↦ ‖M s ω‖) '' Set.Icc 0 t)} ≤
        ∫ ω, ‖M t ω‖ ^ 2 ∂P := by
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at htoReal
    exact htoReal
  have hM_ito := isVectorMultiItoProcess_itoIntegral (hW := hW) hW_cont H hH
  have hisom := integral_norm_sq_isVectorMultiItoProcess_sub_eq hW_cont hW_orth hM_ito t
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, sub_zero, inner_zero_right, mul_zero, zero_add] at hisom
  rw [hisom] at hreal
  have hC2 : 0 < C ^ 2 := sq_pos_of_pos hC
  calc P.real {ω | C < sSup ((fun s ↦ ‖M s ω‖) '' Set.Icc 0 t)}
      = (1 / C ^ 2) * (C ^ 2 * P.real {ω | C < sSup ((fun s ↦ ‖M s ω‖) '' Set.Icc 0 t)}) := by
          field_simp
    _ ≤ (1 / C ^ 2) * ∫ s in Set.Ioc 0 t, (∫ ω, ∑ k : ι, ‖H k s ω‖ ^ 2 ∂P) ∂nnvolume :=
          mul_le_mul_of_nonneg_left hreal (by positivity)

/-- **Equation `(1.8)` (`\label{(1.8)}`, lines 241–248)**:
Applying the generalized Kolmogorov inequality to $\sigma(v, X^\varepsilon(v))$ at threshold
$C = \delta / (2 |\varepsilon|)$, together with the linear growth condition and Equation `(1.5)`,
yields for all $\varepsilon \in \mathbb{R}$, $t \le T$, and $\delta > 0$:
$$P\Big\{|\varepsilon| \sup_{0 \le s \le t}
  \Big\|\sum_{k \in \iota} \int_0^s \sigma_k(v, X^\varepsilon(v))\,dW_k(v)\Big\|
    > \frac{\delta}{2}\Big\}
  \le 4 \varepsilon^2 \delta^{-2} K_T^2 (1 + \mathbb{E}[\|x_0\|^2])
    \int_0^t \exp\big((2 K_T + \varepsilon^2 K_T^2) s\big)\,ds.$$ -/
theorem measureReal_diffusion_sSup_gt_le
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {T : ℝ≥0} {K_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hlin : HasLinearGrowthCoeff T K_T b σ)
    {ε : ℝ} {x₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsPerturbedSDESolution ℱ W P hW b σ ε x₀ X)
    {t : ℝ≥0} (ht : t ≤ T) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | δ / 2 < |ε| * sSup ((fun s ↦ ‖WithLp.toLp 2 (fun i : n ↦
      ∑ k : ι, (hW k).itoIntegral (fun v ω' ↦ (σ k v (X v ω')).ofLp i) s ω)‖) ''
      Set.Icc 0 t)} ≤
      4 * ε ^ 2 * δ⁻¹ ^ 2 * K_T ^ 2 * (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) *
        ∫ s in Set.Ioc 0 t, Real.exp ((2 * K_T + ε ^ 2 * K_T ^ 2) * (s : ℝ)) ∂nnvolume := by
  by_cases hε : ε = 0
  · subst hε
    have hempty : {ω | δ / 2 < |(0 : ℝ)| * sSup ((fun s ↦ ‖WithLp.toLp 2 (fun i : n ↦
        ∑ k : ι, (hW k).itoIntegral (fun v ω' ↦ (σ k v (X v ω')).ofLp i) s ω)‖) ''
        Set.Icc 0 t)} = ∅ := by
      ext ω; simp [not_lt_of_ge (half_pos hδ).le]
    rw [hempty, measureReal_empty]
    simp
  · have hσ_bi (k : ι) (i : n) :
        BrownianIntegrable ℱ P (fun s ω ↦ (σ k s (X s ω)).ofLp i) :=
      brownianIntegrable_of_const_mul_ne_zero hε ((hX.coord i).brownianIntegrable_diff k)
    have hε_pos : 0 < |ε| := abs_pos.mpr hε
    have hC_pos : 0 < δ / (2 * |ε|) := div_pos hδ (by positivity)
    have hset : {ω | δ / 2 < |ε| * sSup ((fun s ↦ ‖WithLp.toLp 2 (fun i : n ↦
        ∑ k : ι, (hW k).itoIntegral (fun v ω' ↦ (σ k v (X v ω')).ofLp i) s ω)‖) ''
        Set.Icc 0 t)} =
      {ω | δ / (2 * |ε|) < sSup ((fun s ↦ ‖WithLp.toLp 2 (fun i : n ↦
        ∑ k : ι, (hW k).itoIntegral (fun v ω' ↦ (σ k v (X v ω')).ofLp i) s ω)‖) ''
        Set.Icc 0 t)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hε_pos),
        div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
      constructor <;> intro h <;> nlinarith
    rw [hset]
    have hkolm := kolmogorov_vector_itoIntegral_ineq hW_cont hW_orth
      (fun k s ω ↦ σ k s (X s ω)) hσ_bi hC_pos t
    have hσ_sq_int : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ k : ι, ‖σ k p.1 (X p.1 p.2)‖ ^ 2)
        ((timeMeasure t).prod P) := by
      refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
      have hrew : (fun p : ℝ≥0 × Ω ↦ ‖σ k p.1 (X p.1 p.2)‖ ^ 2) =
          fun p ↦ ∑ i : n, ((σ k p.1 (X p.1 p.2)).ofLp i) ^ 2 := by
        ext p
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
      rw [hrew]
      exact integrable_finsetSum Finset.univ fun i _ ↦
        ((hσ_bi k i).memLp_timeMeasure t).integrable_sq
    have hL_int : IntegrableOn (fun s ↦ ∫ ω, ∑ k : ι, ‖σ k s (X s ω)‖ ^ 2 ∂P)
        (Set.Ioc 0 t) nnvolume := by
      rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
      exact hσ_sq_int.integral_prod_left
    have hR_int : IntegrableOn (fun s : ℝ≥0 ↦
        K_T ^ 2 * ((1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) *
          Real.exp ((2 * K_T + ε ^ 2 * K_T ^ 2) * (s : ℝ))))
        (Set.Ioc 0 t) nnvolume :=
      ((integrableOn_exp_mul_coe_Ioc (2 * K_T + ε ^ 2 * K_T ^ 2) t).const_mul _).const_mul _
    have hint_le :
        (∫ s in Set.Ioc 0 t, (∫ ω, ∑ k : ι, ‖σ k s (X s ω)‖ ^ 2 ∂P) ∂nnvolume) ≤
        K_T ^ 2 * (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) *
          ∫ s in Set.Ioc 0 t, Real.exp ((2 * K_T + ε ^ 2 * K_T ^ 2) * (s : ℝ)) ∂nnvolume := by
      have h1 :
          (∫ s in Set.Ioc 0 t, (∫ ω, ∑ k : ι, ‖σ k s (X s ω)‖ ^ 2 ∂P) ∂nnvolume) ≤
          ∫ s in Set.Ioc 0 t, (K_T ^ 2 * ((1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) *
            Real.exp ((2 * K_T + ε ^ 2 * K_T ^ 2) * (s : ℝ)))) ∂nnvolume := by
        refine integral_mono_ae hL_int hR_int ?_
        have hae_σ : ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 t)),
            Integrable (fun ω ↦ ∑ k : ι, ‖σ k s (X s ω)‖ ^ 2) P := by
          rw [← timeMeasure_eq_nnvolume_restrict]
          exact hσ_sq_int.prod_right_ae
        filter_upwards [hae_σ, ae_restrict_mem measurableSet_Ioc] with s hs_int hs_mem
        have hsT : s ≤ T := hs_mem.2.trans ht
        have hX_sq : Integrable (fun ω ↦ ‖X s ω‖ ^ 2) P :=
          integrable_norm_sq_of_memLp_coord fun i ↦ (hX.coord i).memLp_X s
        calc ∫ ω, ∑ k : ι, ‖σ k s (X s ω)‖ ^ 2 ∂P
            ≤ ∫ ω, (K_T ^ 2 * (1 + ‖X s ω‖ ^ 2)) ∂P :=
                integral_mono hs_int (((integrable_const (1 : ℝ)).add hX_sq).const_mul _) fun ω ↦ by
                  simpa only [diffusionNormSq_apply] using hlin.diffusionNormSq_le hsT (X s ω)
          _ = K_T ^ 2 * (1 + ∫ ω, ‖X s ω‖ ^ 2 ∂P) := by
                rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hX_sq,
                  integral_const, probReal_univ, one_smul]
          _ ≤ K_T ^ 2 * ((1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) *
                Real.exp ((2 * K_T + ε ^ 2 * K_T ^ 2) * (s : ℝ))) :=
                mul_le_mul_of_nonneg_left
                  (one_add_integral_norm_sq_le hW_cont hW_orth hlin hX hsT) (sq_nonneg K_T)
      have h2 :
          (∫ s in Set.Ioc 0 t, (K_T ^ 2 * ((1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) *
            Real.exp ((2 * K_T + ε ^ 2 * K_T ^ 2) * (s : ℝ)))) ∂nnvolume) =
          K_T ^ 2 * (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) *
            ∫ s in Set.Ioc 0 t, Real.exp ((2 * K_T + ε ^ 2 * K_T ^ 2) * (s : ℝ)) ∂nnvolume := by
        rw [integral_const_mul, integral_const_mul, mul_assoc]
      exact h1.trans_eq h2
    have hconst : 1 / (δ / (2 * |ε|)) ^ 2 = 4 * ε ^ 2 * δ⁻¹ ^ 2 := by
      have hδ0 : δ ≠ 0 := hδ.ne'
      have hεa : |ε| ≠ 0 := hε_pos.ne'
      rw [div_pow, one_div_div, mul_pow, sq_abs]
      field_simp
      ring
    calc P.real {ω | δ / (2 * |ε|) < sSup ((fun s ↦ ‖WithLp.toLp 2 (fun i : n ↦
          ∑ k : ι, (hW k).itoIntegral (fun v ω' ↦ (σ k v (X v ω')).ofLp i) s ω)‖) ''
          Set.Icc 0 t)}
        ≤ (1 / (δ / (2 * |ε|)) ^ 2) *
            ∫ s in Set.Ioc 0 t, (∫ ω, ∑ k : ι, ‖σ k s (X s ω)‖ ^ 2 ∂P) ∂nnvolume := hkolm
      _ = (4 * ε ^ 2 * δ⁻¹ ^ 2) *
            ∫ s in Set.Ioc 0 t, (∫ ω, ∑ k : ι, ‖σ k s (X s ω)‖ ^ 2 ∂P) ∂nnvolume := by
            rw [hconst]
      _ ≤ (4 * ε ^ 2 * δ⁻¹ ^ 2) * (K_T ^ 2 * (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) *
            ∫ s in Set.Ioc 0 t, Real.exp ((2 * K_T + ε ^ 2 * K_T ^ 2) * (s : ℝ)) ∂nnvolume) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = 4 * ε ^ 2 * δ⁻¹ ^ 2 * K_T ^ 2 * (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) *
            ∫ s in Set.Ioc 0 t, Real.exp ((2 * K_T + ε ^ 2 * K_T ^ 2) * (s : ℝ)) ∂nnvolume := by
            ring

end DiffusionTail

/-! ### 6. Theorem 3.1: Zeroth Order Approximation -/

section MainTheorem

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}

/-- **Theorem 3.1 (`\label{Theorem 1.2}`, single-horizon form on $[0, T]$, lines 150–167)**:
Given linear growth `HasLinearGrowthCoeff T K_T b σ` and uniform Lipschitz continuity
`HasUniformLipschitzCoeff T L_T b σ` on $[0, T]$, for every $t \le T$ and $\delta > 0$:
1. There exists a monotone increasing function $a : \mathbb{R}_{\ge 0} \to \mathbb{R}$ such that
   $\mathbb{E}[\|X^\varepsilon(s) - x(s)\|^2] \le \varepsilon^2 a(s)$ for all $|\varepsilon| \le 1$
   and $s \le t$.
2. $\lim_{\varepsilon \to 0} P\{\sup_{0 \le s \le t} \|X^\varepsilon(s) - x(s)\| > \delta\} = 0$. -/
theorem theorem_zeroth_order_lipschitz_of_le
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {T : ℝ≥0} {K_T L_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hlin : HasLinearGrowthCoeff T K_T b σ)
    (hlip : HasUniformLipschitzCoeff T L_T b σ)
    {x₀ : Ω → EuclideanSpace ℝ n}
    {X : ℝ → ℝ≥0 → Ω → EuclideanSpace ℝ n} {x : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : ∀ ε : ℝ, |ε| ≤ 1 → IsPerturbedSDESolution ℱ W P hW b σ ε x₀ (X ε))
    (hx : IsODESolution ℱ P b x₀ x)
    {t : ℝ≥0} (ht : t ≤ T) {δ : ℝ} (hδ : 0 < δ) :
    (∃ a : ℝ≥0 → ℝ, Monotone a ∧
      ∀ ε : ℝ, |ε| ≤ 1 → ∀ s ≤ t, ∫ ω, ‖X ε s ω - x s ω‖ ^ 2 ∂P ≤ ε ^ 2 * a s) ∧
    Tendsto (fun ε : ℝ ↦
      P.real {ω | δ < sSup ((fun s ↦ ‖X ε s ω - x s ω‖) '' Set.Icc 0 t)}) (𝓝 0) (𝓝 0) := by
  have hE_nn : 0 ≤ ∫ ω, ‖x₀ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨⟨zerothOrderLipschitzBound K_T L_T (∫ ω, ‖x₀ ω‖ ^ 2 ∂P),
    monotone_zerothOrderLipschitzBound (hasUniformLipschitzCoeff_iff.mp hlip).1 hE_nn,
    fun ε hε s hs ↦ integral_norm_sq_sub_ode_le_eps_sq hW_cont hW_orth hlin hlip hε
      (hX ε hε) hx (hs.trans ht)⟩, ?_⟩
  let C₁ : ℝ := 4 * (t : ℝ) * L_T ^ 2 * δ⁻¹ ^ 2 *
    ∫ s in Set.Ioc 0 t, zerothOrderLipschitzBound K_T L_T (∫ ω, ‖x₀ ω‖ ^ 2 ∂P) s ∂nnvolume
  let C₂ : ℝ := 4 * δ⁻¹ ^ 2 * K_T ^ 2 * (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) *
    ∫ s in Set.Ioc 0 t, Real.exp ((2 * K_T + K_T ^ 2) * (s : ℝ)) ∂nnvolume
  have hlim : Tendsto (fun ε : ℝ ↦ ε ^ 2 * (C₁ + C₂)) (𝓝 0) (𝓝 0) := by
    have h := ((continuous_pow 2).tendsto (0 : ℝ)).mul_const (C₁ + C₂)
    simpa using h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
  have hnbhd : ∀ᶠ ε : ℝ in 𝓝 0, |ε| ≤ 1 := by
    have hmem : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    exact Filter.mem_of_superset hmem fun ε hε ↦ abs_le.mpr hε
  filter_upwards [hnbhd] with ε hε
  let A : Set Ω :=
    {ω | δ / 2 < ∫ s in Set.Ioc 0 t, ‖b s (X ε s ω) - b s (x s ω)‖ ∂nnvolume}
  let B : Set Ω :=
    {ω | δ / 2 < |ε| * sSup ((fun s ↦ ‖WithLp.toLp 2 (fun i : n ↦
      ∑ k : ι, (hW k).itoIntegral (fun v ω' ↦ (σ k v (X ε v ω')).ofLp i) s ω)‖) ''
      Set.Icc 0 t)}
  have hsub_ae :
      ({ω | δ < sSup ((fun s ↦ ‖X ε s ω - x s ω‖) '' Set.Icc 0 t)} : Set Ω) ≤ᵐ[P]
        (A ∪ B : Set Ω) := by
    filter_upwards [sSup_norm_sub_ode_le hW_cont (hX ε hε) hx t] with ω hω hlt
    by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt, A, B] at hnot
    linarith [hω, hnot.1, hnot.2]
  have hmono_ae : P.real {ω | δ < sSup ((fun s ↦ ‖X ε s ω - x s ω‖) '' Set.Icc 0 t)} ≤
      P.real (A ∪ B) := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)
  have hunion : P.real {ω | δ < sSup ((fun s ↦ ‖X ε s ω - x s ω‖) '' Set.Icc 0 t)} ≤
      P.real A + P.real B :=
    hmono_ae.trans (measureReal_union_le A B)
  have hA : P.real A ≤ ε ^ 2 * C₁ := by
    have h := measureReal_drift_integral_gt_le hW_cont hW_orth hlin hlip hε (hX ε hε) hx ht hδ
    exact h.trans_eq (by dsimp only [C₁]; ring)
  have hB : P.real B ≤ ε ^ 2 * C₂ := by
    have h := measureReal_diffusion_sSup_gt_le hW_cont hW_orth hlin (hX ε hε) ht hδ
    have hε_sq : ε ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact (sq_le_one_iff₀ (abs_nonneg ε)).mpr hε
    have hexp_int :
        (∫ s in Set.Ioc 0 t, Real.exp ((2 * K_T + ε ^ 2 * K_T ^ 2) * (s : ℝ)) ∂nnvolume) ≤
        ∫ s in Set.Ioc 0 t, Real.exp ((2 * K_T + K_T ^ 2) * (s : ℝ)) ∂nnvolume := by
      refine setIntegral_mono_on
        (integrableOn_exp_mul_coe_Ioc (2 * K_T + ε ^ 2 * K_T ^ 2) t)
        (integrableOn_exp_mul_coe_Ioc (2 * K_T + K_T ^ 2) t)
        measurableSet_Ioc fun s _ ↦ Real.exp_le_exp.mpr ?_
      refine mul_le_mul_of_nonneg_right ?_ s.coe_nonneg
      nlinarith [sq_nonneg K_T]
    have hcoef_nn : 0 ≤ 4 * ε ^ 2 * δ⁻¹ ^ 2 * K_T ^ 2 * (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) := by
      have h1 : 0 ≤ 1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P := by linarith
      positivity
    calc P.real B
        ≤ 4 * ε ^ 2 * δ⁻¹ ^ 2 * K_T ^ 2 * (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) *
            ∫ s in Set.Ioc 0 t, Real.exp ((2 * K_T + ε ^ 2 * K_T ^ 2) * (s : ℝ)) ∂nnvolume := h
      _ ≤ 4 * ε ^ 2 * δ⁻¹ ^ 2 * K_T ^ 2 * (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) *
            ∫ s in Set.Ioc 0 t, Real.exp ((2 * K_T + K_T ^ 2) * (s : ℝ)) ∂nnvolume :=
            mul_le_mul_of_nonneg_left hexp_int hcoef_nn
      _ = ε ^ 2 * C₂ := by dsimp only [C₂]; ring
  linarith

/-- **Theorem 3.1 (`\label{Theorem 1.2}`, lines 150–167)**:
Assume that for every horizon $T \ge 0$ there exist constants $K_T$ and $L_T$ satisfying the
linear growth condition `\eqref{boundedness}` and the uniform Lipschitz condition
`\eqref{Lipschitz}` on $[0, T]$. Then for all $t \in \mathbb{R}_{\ge 0}$ and $\delta > 0$:
1. There exists a monotone increasing function $a : \mathbb{R}_{\ge 0} \to \mathbb{R}$ such that
   $\mathbb{E}[\|X^\varepsilon(s) - x(s)\|^2] \le \varepsilon^2 a(s)$ for all $|\varepsilon| \le 1$
   and $s \le t$.
2. $\lim_{\varepsilon \to 0} P\{\sup_{0 \le s \le t} \|X^\varepsilon(s) - x(s)\| > \delta\} = 0$. -/
theorem theorem_zeroth_order_lipschitz
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hlin : ∀ T : ℝ≥0, ∃ K_T : ℝ, HasLinearGrowthCoeff T K_T b σ)
    (hlip : ∀ T : ℝ≥0, ∃ L_T : ℝ, HasUniformLipschitzCoeff T L_T b σ)
    {x₀ : Ω → EuclideanSpace ℝ n}
    {X : ℝ → ℝ≥0 → Ω → EuclideanSpace ℝ n} {x : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : ∀ ε : ℝ, |ε| ≤ 1 → IsPerturbedSDESolution ℱ W P hW b σ ε x₀ (X ε))
    (hx : IsODESolution ℱ P b x₀ x)
    (t : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    (∃ a : ℝ≥0 → ℝ, Monotone a ∧
      ∀ ε : ℝ, |ε| ≤ 1 → ∀ s ≤ t, ∫ ω, ‖X ε s ω - x s ω‖ ^ 2 ∂P ≤ ε ^ 2 * a s) ∧
    Tendsto (fun ε : ℝ ↦
      P.real {ω | δ < sSup ((fun s ↦ ‖X ε s ω - x s ω‖) '' Set.Icc 0 t)}) (𝓝 0) (𝓝 0) := by
  obtain ⟨K_T, hlin_t⟩ := hlin t
  obtain ⟨L_T, hlip_t⟩ := hlip t
  exact theorem_zeroth_order_lipschitz_of_le hW_cont hW_orth hlin_t hlip_t hX hx le_rfl hδ

end MainTheorem

end Papers.arxiv_2211_03839

end
end
