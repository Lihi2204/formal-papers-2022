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

public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import Papers.arxiv_2211_03839.Defs
public import Papers.arxiv_2211_03839.LipschitzSDEPicard

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Section 4.1: Local Strong Solutions, Ball Exit Agreement (Theorem 4.1), and Uniqueness

This module formalizes local strong solutions for perturbed stochastic differential equations and
unperturbed ordinary differential equations, the ball exit time $\tau_i$ and ball indicator
$\gamma_1$, Theorem 4.1 (`\label{Theorem 2 GS}`, `main.tex`, lines 267–324), and the uniqueness
half of Theorem 4.2 (`\label{Existence, Uniqueness}`, `main.tex`, lines 409–429) of Luca Di Persio,
Yuri Kondratiev, and Viktorya Vardanyan, *Diffusion Approximation for Transport Equations with
Dissipative Drifts for Time Dependent Coefficients* (`arXiv:2211.03839v1`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_03839.IsLocalPerturbedSDESolution`,
  `Papers.arxiv_2211_03839.IsPerturbedSDESolution.isLocalPerturbedSDESolution`,
  `Papers.arxiv_2211_03839.IsLocalPerturbedSDESolution.zero_ae_eq`,
  `Papers.arxiv_2211_03839.IsLocalPerturbedSDESolution.isPerturbedSDESolution_of_bounded`:
  local strong solutions of the perturbed SDE using `LocallyBrownianIntegrable` and
  `localItoIntegral`, together with conversions to and from global $L^2$ solutions.
* `Papers.arxiv_2211_03839.IsLocalODESolution`,
  `Papers.arxiv_2211_03839.IsODESolution.isLocalODESolution`,
  `Papers.arxiv_2211_03839.IsLocalODESolution.isLocalPerturbedSDESolution_zero`:
  local strong solutions of the unperturbed ODE.
* `Papers.arxiv_2211_03839.ballExitTime`, `Papers.arxiv_2211_03839.ballIndicator`:
  first ball-exit horizon $\tau_i$ and running ball-membership indicator $\gamma_1(t)$ from
  Theorem 4.1 (`main.tex`, lines 284–289).
* `Papers.arxiv_2211_03839.local_agreement_of_ball_agree`,
  `Papers.arxiv_2211_03839.theorem_local_agreement_lipschitz`,
  `Papers.arxiv_2211_03839.theorem_local_agreement_lipschitz_ae`,
  `Papers.arxiv_2211_03839.local_agreement_lipschitz_of_init_ball`,
  `Papers.arxiv_2211_03839.ae_eq_trunc_on_ballExitTime`:
  Theorem 4.1 and local agreement up to ball exit times for general local
  and radially truncated solutions.
* `Papers.arxiv_2211_03839.dissipative_sde_uniqueness`,
  `Papers.arxiv_2211_03839.dissipative_sde_uniqueness_ae`,
  `Papers.arxiv_2211_03839.dissipative_sde_indist`,
  `Papers.arxiv_2211_03839.dissipative_ode_uniqueness`,
  `Papers.arxiv_2211_03839.dissipative_ode_uniqueness_ae`,
  `Papers.arxiv_2211_03839.dissipative_ode_indist`:
  pathwise uniqueness under local Lipschitz continuity (Theorem 4.2 uniqueness, `main.tex`,
  lines 409–428, and its $\varepsilon = 0$ ODE specialization).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_03839

open MeasureTheory ProbabilityTheory Filter Set Finset Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### 1. Local Strong Solutions of Perturbed SDEs and Unperturbed ODEs -/

section LocalSolutions

variable {Ω n ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- Local strong solution of the perturbed stochastic differential equation (Equation (2)),
where the drift $b(s, X(s))$ is pathwise integrable on every $[0, T]$ and
each diffusion column $\varepsilon \sigma_k(s, X(s))$ is `LocallyBrownianIntegrable` rather than
globally square-integrable. -/
def IsLocalPerturbedSDESolution (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (ε : ℝ) (x₀ : Ω → EuclideanSpace ℝ n) (X : ℝ≥0 → Ω → EuclideanSpace ℝ n) : Prop :=
  StronglyMeasurable[ℱ 0] x₀ ∧
  IsStronglyPredictable ℱ X ∧
  (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
  (∀ i : n, ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
    IntegrableOn (fun s ↦ (b s (X s ω)).ofLp i) (Set.Ioc 0 T) nnvolume) ∧
  (∀ k : ι, ∀ i : n, LocallyBrownianIntegrable ℱ P (fun s ω ↦ ε * (σ k s (X s ω)).ofLp i)) ∧
  ∀ i : n, ∀ t : ℝ≥0,
    (fun ω ↦ (X t ω).ofLp i) =ᵐ[P] fun ω ↦
      (x₀ ω).ofLp i + (∫ s in Set.Ioc 0 t, (b s (X s ω)).ofLp i ∂nnvolume) +
        ∑ k : ι, (hW k).localItoIntegral (fun s ω' ↦ ε * (σ k s (X s ω')).ofLp i) t ω

/-- Definitional unfolding of `IsLocalPerturbedSDESolution`. -/
theorem isLocalPerturbedSDESolution_def (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (ε : ℝ) (x₀ : Ω → EuclideanSpace ℝ n) (X : ℝ≥0 → Ω → EuclideanSpace ℝ n) :
    IsLocalPerturbedSDESolution ℱ W P hW b σ ε x₀ X =
      (StronglyMeasurable[ℱ 0] x₀ ∧
      IsStronglyPredictable ℱ X ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
      (∀ i : n, ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
        IntegrableOn (fun s ↦ (b s (X s ω)).ofLp i) (Set.Ioc 0 T) nnvolume) ∧
      (∀ k : ι, ∀ i : n, LocallyBrownianIntegrable ℱ P (fun s ω ↦ ε * (σ k s (X s ω)).ofLp i)) ∧
      ∀ i : n, ∀ t : ℝ≥0,
        (fun ω ↦ (X t ω).ofLp i) =ᵐ[P] fun ω ↦
          (x₀ ω).ofLp i + (∫ s in Set.Ioc 0 t, (b s (X s ω)).ofLp i ∂nnvolume) +
            ∑ k : ι, (hW k).localItoIntegral (fun s ω' ↦ ε * (σ k s (X s ω')).ofLp i) t ω) := by
  rfl

/-- Definitional `↔` characterization of `IsLocalPerturbedSDESolution`. -/
@[simp, grind =]
theorem isLocalPerturbedSDESolution_iff {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {ε : ℝ} {x₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} :
    IsLocalPerturbedSDESolution ℱ W P hW b σ ε x₀ X ↔
      StronglyMeasurable[ℱ 0] x₀ ∧
      IsStronglyPredictable ℱ X ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
      (∀ i : n, ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
        IntegrableOn (fun s ↦ (b s (X s ω)).ofLp i) (Set.Ioc 0 T) nnvolume) ∧
      (∀ k : ι, ∀ i : n, LocallyBrownianIntegrable ℱ P (fun s ω ↦ ε * (σ k s (X s ω)).ofLp i)) ∧
      ∀ i : n, ∀ t : ℝ≥0,
        (fun ω ↦ (X t ω).ofLp i) =ᵐ[P] fun ω ↦
          (x₀ ω).ofLp i + (∫ s in Set.Ioc 0 t, (b s (X s ω)).ofLp i ∂nnvolume) +
            ∑ k : ι, (hW k).localItoIntegral (fun s ω' ↦ ε * (σ k s (X s ω')).ofLp i) t ω := by
  rfl

/-- Every global $L^2$ perturbed SDE solution is a local perturbed SDE solution. -/
theorem IsPerturbedSDESolution.isLocalPerturbedSDESolution [Finite n]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [SFinite P]
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {ε : ℝ} {x₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsPerturbedSDESolution ℱ W P hW b σ ε x₀ X) :
    IsLocalPerturbedSDESolution ℱ W P hW b σ ε x₀ X := by
  rw [isLocalPerturbedSDESolution_iff]
  refine ⟨hX.isVectorMultiItoProcess.stronglyMeasurable_init,
    hX.isVectorMultiItoProcess.isStronglyPredictable,
    hX.isVectorMultiItoProcess.ae_continuous,
    fun i ↦ (hX.coord i).brownianIntegrable_drift.locallyBrownianIntegrable.ae_integrableOn,
    fun k i ↦ ((hX.coord i).brownianIntegrable_diff k).locallyBrownianIntegrable, fun i t ↦ ?_⟩
  filter_upwards [hX.ae_eq_coord t i,
    ae_all_iff.mpr fun k : ι ↦
      ((hW k).localItoIntegral_eq_itoIntegral_indist (hW_cont k)
        ((hX.coord i).brownianIntegrable_diff k)).ae_eq_eval t] with ω hxt hloc
  rw [hxt]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ (hloc k).symm

/-- Any local perturbed SDE solution agrees with its initial condition at time `0` almost surely. -/
theorem IsLocalPerturbedSDESolution.zero_ae_eq [Countable n]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {ε : ℝ} {x₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsLocalPerturbedSDESolution ℱ W P hW b σ ε x₀ X) :
    X 0 =ᵐ[P] x₀ := by
  rw [isLocalPerturbedSDESolution_iff] at hX
  obtain ⟨_, _, _, _, hσ_loc, heq⟩ := hX
  filter_upwards [ae_all_iff.mpr fun i : n ↦ heq i 0,
    ae_all_iff.mpr fun i : n ↦ ae_all_iff.mpr fun k : ι ↦
      (hW k).localItoIntegral_zero_time_ae_eq (hW_cont k) (hσ_loc k i)] with ω h0 hI0
  ext i
  have hi := h0 i
  have hsum : ∑ k : ι,
      (hW k).localItoIntegral (fun s ω' ↦ ε * (σ k s (X s ω')).ofLp i) 0 ω = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hI0 i k
  simp only [Set.Ioc_self, Measure.restrict_empty, integral_zero_measure, add_zero, hsum] at hi
  exact hi

/-- A local perturbed SDE solution whose coefficients are uniformly bounded on $[0, T] \times
\mathbb{R}^r$ for every $T \ge 0$, with jointly measurable drift and square-integrable initial
condition, is automatically a global $L^2$ perturbed SDE solution `IsPerturbedSDESolution`. -/
theorem IsLocalPerturbedSDESolution.isPerturbedSDESolution_of_bounded [Fintype n]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {ε : ℝ} {x₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsLocalPerturbedSDESolution ℱ W P hW b σ ε x₀ X)
    (hx₀_lp : MemLp x₀ 2 P)
    (hb_meas : Measurable (Function.uncurry b))
    (hb_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ≤ T, ∀ x : EuclideanSpace ℝ n, ‖b s x‖ ≤ C)
    (hσ_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ k : ι, ∀ s ≤ T, ∀ x : EuclideanSpace ℝ n, ‖σ k s x‖ ≤ C) :
    IsPerturbedSDESolution ℱ W P hW b σ ε x₀ X := by
  rw [isLocalPerturbedSDESolution_iff] at hX
  obtain ⟨hx₀_sm, hX_pred, hX_cont, hb_int, hσ_loc, heq⟩ := hX
  have hcoord_cont (i : n) : Continuous (fun v : EuclideanSpace ℝ n ↦ v.ofLp i) :=
    PiLp.continuous_apply 2 (fun _ : n ↦ ℝ) i
  have hpair_meas : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (p.1, X p.1 p.2)) :=
    (ℱ.measurable_fst_predictable).prodMk hX_pred.measurable
  have hb_pred (i : n) : IsStronglyPredictable ℱ (fun s ω ↦ (b s (X s ω)).ofLp i) :=
    ((hcoord_cont i).measurable.comp (hb_meas.comp hpair_meas)).stronglyMeasurable
  have hb_bi (i : n) : BrownianIntegrable ℱ P (fun s ω ↦ (b s (X s ω)).ofLp i) := by
    refine ⟨hb_pred i, fun T ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    obtain ⟨C, hC⟩ := hb_bdd T
    refine MemLp.of_bound ((hb_pred i).mono ℱ.predictable_le_prod).aestronglyMeasurable
      (max C 0) ?_
    have hmem : ∀ᵐ p ∂((timeMeasure T).prod P), p.1 ∈ Set.Ioc 0 T := by
      rw [timeMeasure_eq_nnvolume_restrict]
      exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hmem] with ⟨s, ω⟩ hs
    exact (PiLp.norm_apply_le (b s (X s ω)) i).trans ((hC s hs.2 (X s ω)).trans (le_max_left C 0))
  have hσ_bi (k : ι) (i : n) :
      BrownianIntegrable ℱ P (fun s ω ↦ ε * (σ k s (X s ω)).ofLp i) := by
    refine ⟨(hσ_loc k i).isStronglyPredictable, fun T ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    obtain ⟨C, hC⟩ := hσ_bdd T
    refine MemLp.of_bound
      ((hσ_loc k i).isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable
      (|ε| * max C 0) ?_
    have hmem : ∀ᵐ p ∂((timeMeasure T).prod P), p.1 ∈ Set.Ioc 0 T := by
      rw [timeMeasure_eq_nnvolume_restrict]
      exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hmem] with ⟨s, ω⟩ hs
    change ‖ε * (σ k s (X s ω)).ofLp i‖ ≤ |ε| * max C 0
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (σ k s (X s ω)) i).trans
      ((hC k s hs.2 (X s ω)).trans (le_max_left C 0))) (abs_nonneg ε)
  rw [isPerturbedSDESolution_iff]
  intro i
  rw [isMultiItoProcess_iff]
  have hx₀_i_lp : MemLp (fun ω ↦ (x₀ ω).ofLp i) 2 P :=
    hx₀_lp.norm.mono' ((hcoord_cont i).comp_aestronglyMeasurable hx₀_lp.aestronglyMeasurable)
      (.of_forall fun ω ↦ PiLp.norm_apply_le (x₀ ω) i)
  have hae_eq (t : ℝ≥0) :
      (fun ω ↦ (X t ω).ofLp i) =ᵐ[P] fun ω ↦
        (x₀ ω).ofLp i + (∫ s in Set.Ioc 0 t, (b s (X s ω)).ofLp i ∂nnvolume) +
          ∑ k : ι, (hW k).itoIntegral (fun s ω' ↦ ε * (σ k s (X s ω')).ofLp i) t ω := by
    filter_upwards [heq i t, ae_all_iff.mpr fun k : ι ↦
      ((hW k).localItoIntegral_eq_itoIntegral_indist (hW_cont k) (hσ_bi k i)).ae_eq_eval t]
      with ω hxt hloc
    rw [hxt]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ hloc k
  have hX_lp (t : ℝ≥0) : MemLp (fun ω ↦ (X t ω).ofLp i) 2 P := by
    have hint_sm :
        StronglyMeasurable (fun ω ↦ ∫ s in Set.Ioc 0 t, (b s (X s ω)).ofLp i ∂nnvolume) :=
      ((isStronglyPredictable_integral_Ioc (hb_pred i)).stronglyAdapted t).mono (ℱ.le t)
    obtain ⟨C, hC⟩ := hb_bdd t
    have hint_lp : MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, (b s (X s ω)).ofLp i ∂nnvolume) 2 P := by
      refine MemLp.of_bound hint_sm.aestronglyMeasurable ((t : ℝ) * max C 0) ?_
      filter_upwards [hb_int i] with ω hω
      calc ‖∫ s in Set.Ioc 0 t, (b s (X s ω)).ofLp i ∂nnvolume‖
          ≤ ∫ s in Set.Ioc 0 t, ‖(b s (X s ω)).ofLp i‖ ∂nnvolume :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _s in Set.Ioc 0 t, max C 0 ∂nnvolume := by
            refine setIntegral_mono_on (hω t).norm ?_ measurableSet_Ioc fun s hs ↦ ?_
            · rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]; exact integrable_const _
            · exact (PiLp.norm_apply_le (b s (X s ω)) i).trans
                ((hC s hs.2 (X s ω)).trans (le_max_left C 0))
        _ = (t : ℝ) * max C 0 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, nnvolume_Ioc, tsub_zero,
              ENNReal.coe_toReal]
    have hsum_lp : MemLp (fun ω ↦
        ∑ k : ι, (hW k).itoIntegral (fun s ω' ↦ ε * (σ k s (X s ω')).ofLp i) t ω) 2 P :=
      memLp_finsetSum Finset.univ fun k _ ↦ (hW k).memLp_itoIntegral (hW_cont k) (hσ_bi k i) t
    exact ((hx₀_i_lp.add hint_lp).add hsum_lp).ae_eq (hae_eq t).symm
  refine ⟨(hcoord_cont i).comp_stronglyMeasurable hx₀_sm, hx₀_i_lp,
    (hcoord_cont i).comp_stronglyMeasurable hX_pred,
    hX_cont.mono fun ω hω ↦ (hcoord_cont i).comp hω, hX_lp, hb_bi i, fun k ↦ hσ_bi k i, hae_eq⟩

/-- Local strong solution of the unperturbed ordinary differential equation (Equation (1)),
where the drift $b(s, x(s))$ is pathwise integrable on every $[0, T]$. -/
def IsLocalODESolution (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (x₀ : Ω → EuclideanSpace ℝ n) (x : ℝ≥0 → Ω → EuclideanSpace ℝ n) : Prop :=
  StronglyMeasurable[ℱ 0] x₀ ∧
  IsStronglyPredictable ℱ x ∧
  (∀ᵐ ω ∂P, Continuous (fun t ↦ x t ω)) ∧
  (∀ i : n, ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
    IntegrableOn (fun s ↦ (b s (x s ω)).ofLp i) (Set.Ioc 0 T) nnvolume) ∧
  ∀ i : n, ∀ t : ℝ≥0,
    (fun ω ↦ (x t ω).ofLp i) =ᵐ[P] fun ω ↦
      (x₀ ω).ofLp i + ∫ s in Set.Ioc 0 t, (b s (x s ω)).ofLp i ∂nnvolume

/-- Definitional unfolding of `IsLocalODESolution`. -/
theorem isLocalODESolution_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (x₀ : Ω → EuclideanSpace ℝ n) (x : ℝ≥0 → Ω → EuclideanSpace ℝ n) :
    IsLocalODESolution ℱ P b x₀ x =
      (StronglyMeasurable[ℱ 0] x₀ ∧
      IsStronglyPredictable ℱ x ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ x t ω)) ∧
      (∀ i : n, ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
        IntegrableOn (fun s ↦ (b s (x s ω)).ofLp i) (Set.Ioc 0 T) nnvolume) ∧
      ∀ i : n, ∀ t : ℝ≥0,
        (fun ω ↦ (x t ω).ofLp i) =ᵐ[P] fun ω ↦
          (x₀ ω).ofLp i + ∫ s in Set.Ioc 0 t, (b s (x s ω)).ofLp i ∂nnvolume) := by rfl

/-- Definitional `↔` characterization of `IsLocalODESolution`. -/
@[simp, grind =]
theorem isLocalODESolution_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {x₀ : Ω → EuclideanSpace ℝ n} {x : ℝ≥0 → Ω → EuclideanSpace ℝ n} :
    IsLocalODESolution ℱ P b x₀ x ↔
      StronglyMeasurable[ℱ 0] x₀ ∧
      IsStronglyPredictable ℱ x ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ x t ω)) ∧
      (∀ i : n, ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
        IntegrableOn (fun s ↦ (b s (x s ω)).ofLp i) (Set.Ioc 0 T) nnvolume) ∧
      ∀ i : n, ∀ t : ℝ≥0,
        (fun ω ↦ (x t ω).ofLp i) =ᵐ[P] fun ω ↦
          (x₀ ω).ofLp i + ∫ s in Set.Ioc 0 t, (b s (x s ω)).ofLp i ∂nnvolume := by rfl

/-- Every global $L^2$ ODE solution is a local ODE solution. -/
theorem IsODESolution.isLocalODESolution [Finite n]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P]
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {x₀ : Ω → EuclideanSpace ℝ n} {x : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hx : IsODESolution ℱ P b x₀ x) :
    IsLocalODESolution ℱ P b x₀ x := by
  rw [isODESolution_iff] at hx
  rw [isLocalODESolution_iff]
  exact ⟨stronglyMeasurable_euclidean_iff.mpr fun i ↦ (hx i).1,
    isStronglyPredictable_euclidean_iff.mpr fun i ↦ (hx i).2.2.1,
    ae_continuous_euclidean_iff.mpr fun i ↦ (hx i).2.2.2.1,
    fun i ↦ (hx i).2.2.2.2.2.1.locallyBrownianIntegrable.ae_integrableOn,
    fun i t ↦ (hx i).2.2.2.2.2.2 t⟩

/-- Every local ODE solution is a local perturbed SDE solution with perturbation parameter
$\varepsilon = 0$. -/
theorem IsLocalODESolution.isLocalPerturbedSDESolution_zero
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    {x₀ : Ω → EuclideanSpace ℝ n} {x : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hx : IsLocalODESolution ℱ P b x₀ x) :
    IsLocalPerturbedSDESolution ℱ W P hW b σ 0 x₀ x := by
  rw [isLocalODESolution_iff] at hx
  obtain ⟨hx₀_sm, hx_pred, hx_cont, hb_int, heq⟩ := hx
  rw [isLocalPerturbedSDESolution_iff]
  have h0_fn : (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) = (0 : ℝ≥0 → Ω → ℝ) := rfl
  have h0_loc : LocallyBrownianIntegrable ℱ P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) :=
    locallyBrownianIntegrable_const_iff.mpr stronglyMeasurable_const
  refine ⟨hx₀_sm, hx_pred, hx_cont, hb_int, fun k i ↦ ?_, fun i t ↦ ?_⟩
  · simpa only [zero_mul] using h0_loc
  · filter_upwards [heq i t,
      ae_all_iff.mpr fun k : ι ↦ ((hW k).localItoIntegral_zero_indist (hW_cont k)).ae_eq_eval t]
      with ω hxt hI0
    have hsum : ∑ k : ι,
        (hW k).localItoIntegral (fun s ω' ↦ (0 : ℝ) * (σ k s (x s ω')).ofLp i) t ω = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp only [zero_mul]; rw [h0_fn]; exact hI0 k
    rw [hsum, add_zero]
    exact hxt

end LocalSolutions

/-! ### 2. Ball Exit Time and Ball-Membership Indicators -/

section BallExit

variable {Ω n : Type*} [Fintype n] {mΩ : MeasurableSpace Ω}

/-- Every `s ≤ t` with `0 < t` lies in the closure of the nonnegative rationals strictly below `t`.
-/
private lemma mem_closure_rat_Iio {t s : ℝ≥0} (ht : 0 < t) (hs : s ≤ t) :
    s ∈ closure {u : ℝ≥0 | ∃ q : ℚ, (q : ℝ).toNNReal = u ∧ (q : ℝ).toNNReal < t} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  rcases eq_or_lt_of_le hs with hst | hst
  · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
      (show max (0 : ℝ) ((t : ℝ) - ε) < (t : ℝ) from max_lt ht (by linarith))
    have hcoe : (((r : ℝ).toNNReal : ℝ≥0) : ℝ) = (r : ℝ) :=
      Real.coe_toNNReal (r : ℝ) ((le_max_left (0 : ℝ) _).trans hr1.le)
    refine ⟨(r : ℝ).toNNReal, ⟨r, rfl, NNReal.coe_lt_coe.mp (by rw [hcoe]; exact hr2)⟩, ?_⟩
    rw [hst, NNReal.dist_eq, hcoe, abs_of_nonneg (sub_nonneg.mpr hr2.le)]
    linarith [le_max_right (0 : ℝ) ((t : ℝ) - ε)]
  · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
      (show (s : ℝ) < min (t : ℝ) ((s : ℝ) + ε) from
        lt_min (NNReal.coe_lt_coe.mpr hst) (by linarith))
    have hcoe : (((r : ℝ).toNNReal : ℝ≥0) : ℝ) = (r : ℝ) :=
      Real.coe_toNNReal (r : ℝ) (s.coe_nonneg.trans hr1.le)
    refine ⟨(r : ℝ).toNNReal,
      ⟨r, rfl, NNReal.coe_lt_coe.mp (by rw [hcoe]; exact hr2.trans_le (min_le_left _ _))⟩, ?_⟩
    rw [NNReal.dist_eq, hcoe, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr1.le)]
    linarith [hr2.trans_le (min_le_right (t : ℝ) ((s : ℝ) + ε))]

/-- Ball exit time $\tau_i$ on $[0, T]$ (Theorem 4.1, `main.tex`, lines 284–285): the largest
$t \in [0, T]$ for which $\sup_{0 \le s \le t} \|X(s, \omega)\| \le N$. -/
def ballExitTime (X : ℝ≥0 → Ω → EuclideanSpace ℝ n) (T : ℝ≥0) (N : ℝ) (ω : Ω) : ℝ≥0 :=
  sSup {t : ℝ≥0 | t ≤ T ∧ ∀ s ≤ t, ‖X s ω‖ ≤ N}

/-- Definitional unfolding of `ballExitTime`. -/
theorem ballExitTime_def (X : ℝ≥0 → Ω → EuclideanSpace ℝ n) (T : ℝ≥0) (N : ℝ) :
    ballExitTime X T N = fun ω ↦ sSup {t : ℝ≥0 | t ≤ T ∧ ∀ s ≤ t, ‖X s ω‖ ≤ N} := by rfl

/-- The ball exit time on $[0, T]$ is bounded above by $T$. -/
theorem ballExitTime_le (X : ℝ≥0 → Ω → EuclideanSpace ℝ n) (T : ℝ≥0) (N : ℝ) (ω : Ω) :
    ballExitTime X T N ω ≤ T := by
  rw [ballExitTime_def]
  exact csSup_le' fun t ht ↦ ht.1

/-- If $\|X(s, \omega)\| \le N$ for all $s \le T$, then `ballExitTime X T N ω = T`. -/
theorem ballExitTime_eq_of_forall_norm_le {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {T : ℝ≥0} {N : ℝ}
    {ω : Ω} (h : ∀ s ≤ T, ‖X s ω‖ ≤ N) :
    ballExitTime X T N ω = T := by
  refine le_antisymm (ballExitTime_le X T N ω) ?_
  rw [ballExitTime_def]
  exact le_csSup ⟨T, fun t ht ↦ ht.1⟩ ⟨le_rfl, h⟩

/-- If $\|X(0, \omega)\| > N$, then `ballExitTime X T N ω = 0`. -/
theorem ballExitTime_eq_zero_of_norm_zero_gt {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {T : ℝ≥0} {N : ℝ}
    {ω : Ω} (h : N < ‖X 0 ω‖) :
    ballExitTime X T N ω = 0 := by
  rw [ballExitTime_def]
  dsimp only
  have hempty : {t : ℝ≥0 | t ≤ T ∧ ∀ s ≤ t, ‖X s ω‖ ≤ N} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_forall]
    exact fun _ ↦ ⟨0, zero_le, not_le.mpr h⟩
  rw [hempty, csSup_empty, bot_eq_zero]

/-- For a continuous sample path starting inside the closed ball of radius $N$, the trajectory
remains inside the closed ball on $[0, \tau]$. -/
theorem norm_le_of_le_ballExitTime {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {T : ℝ≥0} {N : ℝ} {ω : Ω}
    (hcont : Continuous (fun t ↦ X t ω)) (h0 : ‖X 0 ω‖ ≤ N)
    {s : ℝ≥0} (hs : s ≤ ballExitTime X T N ω) :
    ‖X s ω‖ ≤ N := by
  let S : Set ℝ≥0 := {t : ℝ≥0 | t ≤ T ∧ ∀ u ≤ t, ‖X u ω‖ ≤ N}
  have h0S : (0 : ℝ≥0) ∈ S := ⟨zero_le, fun u hu ↦ by rwa [le_zero_iff.mp hu]⟩
  have hS_bdd : BddAbove S := ⟨T, fun t ht ↦ ht.1⟩
  have hlt_norm : ∀ u < ballExitTime X T N ω, ‖X u ω‖ ≤ N := fun u hu ↦ by
    rw [ballExitTime_def] at hu
    obtain ⟨t, htS, hut⟩ := (lt_csSup_iff hS_bdd ⟨0, h0S⟩).mp hu
    exact htS.2 u hut.le
  rcases eq_or_lt_of_le hs with rfl | hlt
  · by_cases hτ0 : ballExitTime X T N ω = 0
    · rwa [hτ0]
    · have hclosed : IsClosed {u : ℝ≥0 | ‖X u ω‖ ≤ N} :=
        isClosed_le hcont.norm continuous_const
      refine hclosed.closure_subset_iff.mpr ?_
        (mem_closure_rat_Iio (pos_iff_ne_zero.mpr hτ0) le_rfl)
      rintro u ⟨_, rfl, hu⟩
      exact hlt_norm _ hu
  · exact hlt_norm s hlt

/-- If two continuous paths agree on $[0, \tau_1]$, then $\tau_1 \le \tau_2$. -/
private lemma ballExitTime_le_of_eq_on {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n} {T : ℝ≥0} {N : ℝ}
    {ω : Ω} (hcont₁ : Continuous (fun t ↦ X₁ t ω))
    (heq : ∀ s ≤ ballExitTime X₁ T N ω, X₁ s ω = X₂ s ω) :
    ballExitTime X₁ T N ω ≤ ballExitTime X₂ T N ω := by
  by_cases h0 : ‖X₁ 0 ω‖ ≤ N
  · rw [ballExitTime_def]
    refine le_csSup ⟨T, fun t ht ↦ ht.1⟩ ⟨ballExitTime_le X₁ T N ω, fun s hs ↦ ?_⟩
    rw [← heq s hs]
    exact norm_le_of_le_ballExitTime hcont₁ h0 hs
  · rw [ballExitTime_eq_zero_of_norm_zero_gt (not_le.mp h0)]
    exact zero_le

/-- Ball-membership indicator $\gamma_1(t)$ from Theorem 4.1 (`main.tex`, line 289): equal to `1`
if $\sup_{0 \le s \le t} \|X(s, \omega)\| \le N$, and `0` otherwise. -/
def ballIndicator (X : ℝ≥0 → Ω → EuclideanSpace ℝ n) (N : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := by
  classical exact if ∀ s ≤ t, ‖X s ω‖ ≤ N then 1 else 0

/-- Definitional unfolding of `ballIndicator`. -/
theorem ballIndicator_def (X : ℝ≥0 → Ω → EuclideanSpace ℝ n) (N : ℝ) :
    ballIndicator X N = fun t ω ↦ by classical exact if ∀ s ≤ t, ‖X s ω‖ ≤ N then 1 else 0 := by
  rfl

/-- Pointwise evaluation of `ballIndicator`. -/
@[simp, grind =]
theorem ballIndicator_apply (X : ℝ≥0 → Ω → EuclideanSpace ℝ n) (N : ℝ) (t : ℝ≥0) (ω : Ω) :
    ballIndicator X N t ω = by classical exact if ∀ s ≤ t, ‖X s ω‖ ≤ N then 1 else 0 := by
  rfl

/-- Open-rational approximation of `ballIndicator`: unconditionally left-continuous in time for
every sample path, strongly adapted whenever `X` is strongly adapted, and equal to `ballIndicator`
on every continuous sample path. -/
private def openRatBallIndicator (X : ℝ≥0 → Ω → EuclideanSpace ℝ n) (N : ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if (∀ q : ℚ, (q : ℝ).toNNReal < t → ‖X (q : ℝ).toNNReal ω‖ ≤ N) ∧ ‖X 0 ω‖ ≤ N then
    1 else 0

private lemma openRatBallIndicator_zero_or_one (X : ℝ≥0 → Ω → EuclideanSpace ℝ n) (N : ℝ)
    (t : ℝ≥0) (ω : Ω) :
    openRatBallIndicator X N t ω = 0 ∨ openRatBallIndicator X N t ω = 1 := by
  classical
  dsimp only [openRatBallIndicator]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma openRatBallIndicator_antitone (X : ℝ≥0 → Ω → EuclideanSpace ℝ n) (N : ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω)
    (ht : openRatBallIndicator X N t ω = 1) :
    openRatBallIndicator X N s ω = 1 := by
  classical
  dsimp only [openRatBallIndicator] at ht ⊢
  split_ifs at ht with h
  · exact ite_eq_left_iff.mpr fun hnot ↦
      False.elim (hnot ⟨fun q hq ↦ h.1 q (hq.trans_le hst), h.2⟩)
  · norm_num at ht

private lemma isLeftContinuous_openRatBallIndicator (X : ℝ≥0 → Ω → EuclideanSpace ℝ n) (N : ℝ)
    (ω : Ω) :
    IsLeftContinuous (fun t ↦ openRatBallIndicator X N t ω) := by
  classical
  intro t
  by_cases ht : (∀ q : ℚ, (q : ℝ).toNNReal < t → ‖X (q : ℝ).toNNReal ω‖ ≤ N) ∧ ‖X 0 ω‖ ≤ N
  · refine (continuousWithinAt_const (b := (1 : ℝ))).congr (fun s hs ↦ ?_) ?_
    · dsimp only [openRatBallIndicator]
      exact ite_eq_left_iff.mpr fun hnot ↦
        False.elim (hnot ⟨fun q hq ↦ ht.1 q (hq.trans hs), ht.2⟩)
    · dsimp only [openRatBallIndicator]
      exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht)
  · by_cases h0 : ‖X 0 ω‖ ≤ N
    · have hnotq : ¬ ∀ q : ℚ, (q : ℝ).toNNReal < t → ‖X (q : ℝ).toNNReal ω‖ ≤ N :=
        fun hq ↦ ht ⟨hq, h0⟩
      push Not at hnotq
      obtain ⟨q, hqt, hqgt⟩ := hnotq
      have hev :
          (fun s ↦ openRatBallIndicator X N s ω) =ᶠ[𝓝[Set.Iio t] t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hqt)] with s hs
        dsimp only [openRatBallIndicator]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim ((not_le.mpr hqgt) (h.1 q hs))
      refine continuousWithinAt_const.congr_of_eventuallyEq hev ?_
      dsimp only [openRatBallIndicator]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim ((not_le.mpr hqgt) (h.1 q hqt))
    · have hconst : ∀ s : ℝ≥0, openRatBallIndicator X N s ω = 0 := fun s ↦ by
        dsimp only [openRatBallIndicator]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (h0 h.2)
      exact continuousWithinAt_const.congr (fun s _ ↦ hconst s) (hconst t)

private lemma stronglyAdapted_openRatBallIndicator {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} (hX : StronglyAdapted ℱ X) (N : ℝ) :
    StronglyAdapted ℱ (openRatBallIndicator X N) := by
  classical
  intro t
  let A : Set Ω :=
    {ω | (∀ q : ℚ, (q : ℝ).toNNReal < t → ‖X (q : ℝ).toNNReal ω‖ ≤ N) ∧ ‖X 0 ω‖ ≤ N}
  have hA_eq : A = (⋂ q : {q : ℚ // (q : ℝ).toNNReal < t}, {ω | ‖X (q.1 : ℝ).toNNReal ω‖ ≤ N}) ∩
      {ω | ‖X 0 ω‖ ≤ N} := by
    ext ω; simp [A]
  have hA_meas : MeasurableSet[ℱ t] A := by
    rw [hA_eq]
    refine MeasurableSet.inter (MeasurableSet.iInter fun q ↦ ?_) ?_
    · exact measurableSet_le
        ((hX (q.1 : ℝ).toNNReal).mono (ℱ.mono q.2.le)).norm.measurable measurable_const
    · exact measurableSet_le ((hX 0).mono (ℱ.mono zero_le)).norm.measurable measurable_const
  have hfun : openRatBallIndicator X N t = A.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h]
      dsimp only [openRatBallIndicator]
      exact ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)
    · rw [Set.indicator_of_notMem h]
      dsimp only [openRatBallIndicator]
      exact ite_eq_right_iff.mpr fun hy ↦ False.elim (h hy)
  rw [hfun]
  exact stronglyMeasurable_const.indicator hA_meas

private lemma isStronglyPredictable_openRatBallIndicator {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} (hX : IsStronglyPredictable ℱ X) (N : ℝ) :
    IsStronglyPredictable ℱ (openRatBallIndicator X N) :=
  (stronglyAdapted_openRatBallIndicator hX.stronglyAdapted N)
    |>.isStronglyPredictable_of_isLeftContinuous (isLeftContinuous_openRatBallIndicator X N)

private lemma openRatBallIndicator_eq_ballIndicator_of_continuous
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {N : ℝ} {ω : Ω}
    (hcont : Continuous (fun t ↦ X t ω)) (t : ℝ≥0) :
    openRatBallIndicator X N t ω = ballIndicator X N t ω := by
  classical
  dsimp only [openRatBallIndicator, ballIndicator]
  have hiff : ((∀ q : ℚ, (q : ℝ).toNNReal < t → ‖X (q : ℝ).toNNReal ω‖ ≤ N) ∧ ‖X 0 ω‖ ≤ N) ↔
      (∀ s ≤ t, ‖X s ω‖ ≤ N) := by
    refine ⟨fun ⟨hq, h0⟩ s hs ↦ ?_, fun hall ↦ ⟨fun q hqt ↦ hall _ hqt.le, hall 0 zero_le⟩⟩
    by_cases ht0 : t = 0
    · rwa [le_zero_iff.mp (hs.trans_eq ht0)]
    · have hclosed : IsClosed {u : ℝ≥0 | ‖X u ω‖ ≤ N} := isClosed_le hcont.norm continuous_const
      refine hclosed.closure_subset_iff.mpr ?_ (mem_closure_rat_Iio (pos_iff_ne_zero.mpr ht0) hs)
      rintro u ⟨q, rfl, hqt⟩
      exact hq q hqt
  by_cases h : ∀ s ≤ t, ‖X s ω‖ ≤ N
  · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (hiff.mpr h)),
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)]
  · rw [ite_eq_right_iff.mpr fun hy ↦ False.elim (h (hiff.mp hy)),
      ite_eq_right_iff.mpr fun hy ↦ False.elim (h hy)]

end BallExit

/-! ### 3. Core Two-Ball Local Agreement, Theorem 4.1, and Theorem 4.2 Uniqueness -/

section LocalAgreement

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}

private lemma measureReal_eq_one_of_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    P.real {ω | p ω} = 1 := by
  have h1 : P {ω | p ω} = 1 := by
    refine le_antisymm prob_le_one ?_
    have hle : P Set.univ ≤ P {ω | p ω} + P {ω | p ω}ᶜ := by
      simpa only [Set.union_compl_self] using measure_union_le {ω | p ω} {ω | p ω}ᶜ
    rw [measure_univ, Set.compl_ofPred, ae_iff.mp h, add_zero] at hle
    exact hle
  simp [Measure.real, h1]

private lemma sSup_norm_sub_eq_zero_of_eq {f g : ℝ≥0 → EuclideanSpace ℝ n} {t : ℝ≥0}
    (h : ∀ s ≤ t, f s = g s) :
    sSup ((fun s ↦ ‖f s - g s‖) '' Set.Icc 0 t) = 0 := by
  have himg : (fun s ↦ ‖f s - g s‖) '' Set.Icc 0 t = {0} := by
    ext r
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, ⟨_, hs⟩, rfl⟩; rw [h s hs, sub_self, norm_zero]
    · rintro rfl; exact ⟨0, ⟨le_rfl, zero_le⟩, by rw [h 0 zero_le, sub_self, norm_zero]⟩
  rw [himg, csSup_singleton]

private lemma eq_on_ballExitTime_of_init_eq {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n} {T : ℝ≥0}
    {N : ℝ} {ω : Ω} (h0_eq : X₁ 0 ω = X₂ 0 ω)
    (heq : ‖X₁ 0 ω‖ ≤ N → ∀ s ≤ ballExitTime X₁ T N ω, X₁ s ω = X₂ s ω) :
    ∀ s ≤ ballExitTime X₁ T N ω, X₁ s ω = X₂ s ω := by
  intro s hs
  by_cases h0 : ‖X₁ 0 ω‖ ≤ N
  · exact heq h0 s hs
  · have hs0 : s = 0 :=
      le_zero_iff.mp (hs.trans_eq (ballExitTime_eq_zero_of_norm_zero_gt (not_le.mp h0)))
    rwa [hs0]

private lemma isStronglyPredictable_ite_le_const (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ if s ≤ T then (1 : ℝ) else 0) := by
  have had : StronglyAdapted ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ if s ≤ T then (1 : ℝ) else 0) :=
    fun _ ↦ stronglyMeasurable_const
  refine had.isStronglyPredictable_of_isLeftContinuous fun _ t ↦ ?_
  by_cases ht : t ≤ T
  · exact continuousWithinAt_const.congr
      (fun s hs ↦ ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (hs.le.trans ht)))
      (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht))
  · have hev :
        (fun s : ℝ≥0 ↦ if s ≤ T then (1 : ℝ) else 0) =ᶠ[𝓝[Set.Iio t] t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (not_le.mp ht))] with s hs
      exact ite_eq_right_iff.mpr fun hsT ↦ False.elim ((not_le.mpr hs) hsT)
    exact continuousWithinAt_const.congr_of_eventuallyEq hev
      (ite_eq_right_iff.mpr fun htT ↦ False.elim (ht htT))

private lemma exists_nat_bound_on_Icc {f : ℝ≥0 → EuclideanSpace ℝ n} (hf : Continuous f) (T : ℝ≥0) :
    ∃ M : ℕ, ∀ s ≤ T, ‖f s‖ ≤ (M : ℝ) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨M, hM⟩ := exists_nat_ge C
  exact ⟨M, fun s hs ↦ (hC s ⟨zero_le, hs⟩).trans hM⟩

private lemma hasSumLipschitz_sq_bound {L : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n} {t : ℝ≥0} {x y : EuclideanSpace ℝ n}
    (h : ‖b t x - b t y‖ + Real.sqrt (diffusionDistSq σ σ t x y) ≤ L * ‖x - y‖) :
    ‖b t x - b t y‖ ^ 2 + diffusionDistSq σ σ t x y ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
  have h1 : 0 ≤ ‖b t x - b t y‖ := norm_nonneg _
  have h2 : 0 ≤ Real.sqrt (diffusionDistSq σ σ t x y) := Real.sqrt_nonneg _
  have hsq : (‖b t x - b t y‖ + Real.sqrt (diffusionDistSq σ σ t x y)) ^ 2 ≤ (L * ‖x - y‖) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg h1 h2) h 2
  have hd : (Real.sqrt (diffusionDistSq σ σ t x y)) ^ 2 = diffusionDistSq σ σ t x y :=
    Real.sq_sqrt (diffusionDistSq_nonneg σ σ t x y)
  nlinarith [mul_nonneg h1 h2]

/-- **Core two-ball local agreement lemma**: given two local perturbed SDE solutions `X₁`, `X₂`
whose initial conditions agree when `‖x₀₁‖ ≤ N₁` and `‖x₀₂‖ ≤ N₂` and whose coefficients satisfy a
quadratic Lipschitz comparison on `{‖x‖ ≤ N₁} × {‖y‖ ≤ N₂}` up to horizon `T`, the two processes
agree almost surely at every time `t ≤ T` before either exits its respective ball. -/
private lemma local_agreement_two_balls
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b₁ b₂ : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ₁ σ₂ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {ε : ℝ} {x₀₁ x₀₂ : Ω → EuclideanSpace ℝ n} {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX₁ : IsLocalPerturbedSDESolution ℱ W P hW b₁ σ₁ ε x₀₁ X₁)
    (hX₂ : IsLocalPerturbedSDESolution ℱ W P hW b₂ σ₂ ε x₀₂ X₂)
    {T : ℝ≥0} {N₁ N₂ L : ℝ} (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂) (hL : 0 ≤ L)
    (hinit : ∀ᵐ ω ∂P, ‖x₀₁ ω‖ ≤ N₁ → ‖x₀₂ ω‖ ≤ N₂ → x₀₁ ω = x₀₂ ω)
    (hbound : ∀ s ≤ T, ∀ x y : EuclideanSpace ℝ n, ‖x‖ ≤ N₁ → ‖y‖ ≤ N₂ →
      ‖b₁ s x - b₂ s y‖ ^ 2 + diffusionDistSq σ₁ σ₂ s x y ≤ L ^ 2 * ‖x - y‖ ^ 2) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, (∀ s ≤ t, ‖X₁ s ω‖ ≤ N₁) → (∀ s ≤ t, ‖X₂ s ω‖ ≤ N₂) →
      X₁ t ω = X₂ t ω := by
  have hX₁_zero := hX₁.zero_ae_eq hW_cont
  have hX₂_zero := hX₂.zero_ae_eq hW_cont
  rw [isLocalPerturbedSDESolution_iff] at hX₁ hX₂
  obtain ⟨_, hX₁_pred, hX₁_cont, hb₁_int, hσ₁_loc, heq₁⟩ := hX₁
  obtain ⟨_, hX₂_pred, hX₂_cont, hb₂_int, hσ₂_loc, heq₂⟩ := hX₂
  let φ₁ := openRatBallIndicator X₁ N₁
  let φ₂ := openRatBallIndicator X₂ N₂
  let φ (s : ℝ≥0) (ω : Ω) : ℝ := φ₁ s ω * φ₂ s ω
  have hφ_pred : IsStronglyPredictable ℱ φ :=
    (isStronglyPredictable_openRatBallIndicator hX₁_pred N₁).mul
      (isStronglyPredictable_openRatBallIndicator hX₂_pred N₂)
  have hφ_01 (s : ℝ≥0) (ω : Ω) : φ s ω = 0 ∨ φ s ω = 1 := by
    dsimp only [φ, φ₁, φ₂]
    rcases openRatBallIndicator_zero_or_one X₁ N₁ s ω with h1 | h1 <;>
      rcases openRatBallIndicator_zero_or_one X₂ N₂ s ω with h2 | h2
    · exact Or.inl (by rw [h1, zero_mul])
    · exact Or.inl (by rw [h1, zero_mul])
    · exact Or.inl (by rw [h2, mul_zero])
    · exact Or.inr (by rw [h1, h2, mul_one])
  have hφ_nn (s : ℝ≥0) (ω : Ω) : 0 ≤ φ s ω := by rcases hφ_01 s ω with h | h <;> linarith
  have hφ_anti {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) (ht : φ t ω = 1) : φ s ω = 1 := by
    dsimp only [φ, φ₁, φ₂] at ht ⊢
    rcases openRatBallIndicator_zero_or_one X₁ N₁ t ω with h1 | h1
    · simp [h1] at ht
    · rcases openRatBallIndicator_zero_or_one X₂ N₂ t ω with h2 | h2
      · simp [h2] at ht
      · rw [openRatBallIndicator_antitone X₁ N₁ hst ω h1,
          openRatBallIndicator_antitone X₂ N₂ hst ω h2, mul_one]
  have hφ_eq_one_iff {ω : Ω} (hc₁ : Continuous (fun t ↦ X₁ t ω))
      (hc₂ : Continuous (fun t ↦ X₂ t ω)) (t : ℝ≥0) :
      φ t ω = 1 ↔ (∀ s ≤ t, ‖X₁ s ω‖ ≤ N₁) ∧ (∀ s ≤ t, ‖X₂ s ω‖ ≤ N₂) := by
    classical
    dsimp only [φ, φ₁, φ₂]
    rw [openRatBallIndicator_eq_ballIndicator_of_continuous hc₁ t,
      openRatBallIndicator_eq_ballIndicator_of_continuous hc₂ t,
      ballIndicator_apply, ballIndicator_apply]
    split_ifs with h1 h2 h2
    · exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ mul_one 1⟩
    · simp [h2]
    · simp [h1]
    · simp [h1]
  let H (k : ι) (i : n) (s : ℝ≥0) (ω : Ω) : ℝ :=
    ε * (σ₁ k s (X₁ s ω)).ofLp i - ε * (σ₂ k s (X₂ s ω)).ofLp i
  let G (k : ι) (i : n) (s : ℝ≥0) (ω : Ω) : ℝ :=
    (if s ≤ T then (1 : ℝ) else 0) * (φ s ω * H k i s ω)
  have hH_loc (k : ι) (i : n) : LocallyBrownianIntegrable ℱ P (H k i) :=
    (hσ₁_loc k i).sub (hσ₂_loc k i)
  have hG_pred (k : ι) (i : n) : IsStronglyPredictable ℱ (G k i) :=
    (isStronglyPredictable_ite_le_const ℱ T).mul (hφ_pred.mul (hH_loc k i).isStronglyPredictable)
  have hG_bi (k : ι) (i : n) : BrownianIntegrable ℱ P (G k i) := by
    refine ⟨hG_pred k i, fun S ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    refine MemLp.of_bound ((hG_pred k i).mono ℱ.predictable_le_prod).aestronglyMeasurable
      (|ε| * L * (N₁ + N₂)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hX₁_cont.and hX₂_cont)]
      with ⟨s, ω⟩ ⟨hc₁, hc₂⟩
    change ‖G k i s ω‖ ≤ |ε| * L * (N₁ + N₂)
    dsimp only [G]
    by_cases hsT : s ≤ T
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hsT), one_mul]
      rcases hφ_01 s ω with h0 | h1
      · rw [h0, zero_mul, norm_zero]; positivity
      · rw [h1, one_mul]
        have ⟨hb₁, hb₂⟩ := (hφ_eq_one_iff hc₁ hc₂ s).mp h1
        have hdiff_le : ‖X₁ s ω - X₂ s ω‖ ≤ N₁ + N₂ :=
          (norm_sub_le _ _).trans (add_le_add (hb₁ s le_rfl) (hb₂ s le_rfl))
        have hσ_sq : ‖σ₁ k s (X₁ s ω) - σ₂ k s (X₂ s ω)‖ ^ 2 ≤ L ^ 2 * ‖X₁ s ω - X₂ s ω‖ ^ 2 := by
          have h1' : ‖σ₁ k s (X₁ s ω) - σ₂ k s (X₂ s ω)‖ ^ 2 ≤
              diffusionDistSq σ₁ σ₂ s (X₁ s ω) (X₂ s ω) := by
            rw [diffusionDistSq_apply]
            exact Finset.single_le_sum
              (f := fun j ↦ ‖σ₁ j s (X₁ s ω) - σ₂ j s (X₂ s ω)‖ ^ 2)
              (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
          exact h1'.trans
            ((le_add_of_nonneg_left (sq_nonneg _)).trans
              (hbound s hsT _ _ (hb₁ s le_rfl) (hb₂ s le_rfl)))
        have hσ_norm : ‖σ₁ k s (X₁ s ω) - σ₂ k s (X₂ s ω)‖ ≤ L * ‖X₁ s ω - X₂ s ω‖ := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hL (norm_nonneg _))]
          exact Real.sqrt_le_sqrt (hσ_sq.trans_eq (by ring))
        have hHi : H k i s ω = ε * (σ₁ k s (X₁ s ω) - σ₂ k s (X₂ s ω)).ofLp i := by
          dsimp only [H]; rw [PiLp.sub_apply]; ring
        rw [hHi, norm_mul, Real.norm_eq_abs]
        calc |ε| * ‖(σ₁ k s (X₁ s ω) - σ₂ k s (X₂ s ω)).ofLp i‖
            ≤ |ε| * ‖σ₁ k s (X₁ s ω) - σ₂ k s (X₂ s ω)‖ :=
              mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ i) (abs_nonneg ε)
          _ ≤ |ε| * (L * ‖X₁ s ω - X₂ s ω‖) :=
              mul_le_mul_of_nonneg_left hσ_norm (abs_nonneg ε)
          _ ≤ |ε| * (L * (N₁ + N₂)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_le hL) (abs_nonneg ε)
          _ = |ε| * L * (N₁ + N₂) := by ring
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hsT h), zero_mul, norm_zero]; positivity
  let F (s : ℝ≥0) (ω : Ω) : ℝ := φ s ω * ‖X₁ s ω - X₂ s ω‖ ^ 2
  have hF_pred : IsStronglyPredictable ℱ F :=
    hφ_pred.mul (((hX₁_pred.sub hX₂_pred).norm).pow 2)
  have hF_nn (s : ℝ≥0) (ω : Ω) : 0 ≤ F s ω := mul_nonneg (hφ_nn s ω) (sq_nonneg _)
  have hF_le {ω : Ω} (hc₁ : Continuous (fun t ↦ X₁ t ω)) (hc₂ : Continuous (fun t ↦ X₂ t ω))
      (s : ℝ≥0) : ‖F s ω‖ ≤ (N₁ + N₂) ^ 2 := by
    rw [Real.norm_of_nonneg (hF_nn s ω)]
    rcases hφ_01 s ω with h0 | h1
    · dsimp only [F]; rw [h0, zero_mul]; positivity
    · have ⟨hb₁, hb₂⟩ := (hφ_eq_one_iff hc₁ hc₂ s).mp h1
      dsimp only [F]; rw [h1, one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (hb₁ s le_rfl) (hb₂ s le_rfl))) 2
  have hF_int_prod (S : ℝ≥0) : Integrable (Function.uncurry F) ((timeMeasure S).prod P) :=
    (MemLp.of_bound (hF_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable ((N₁ + N₂) ^ 2)
      ((Measure.quasiMeasurePreserving_snd.ae (hX₁_cont.and hX₂_cont)).mono fun ⟨s, _⟩ h ↦
        hF_le h.1 h.2 s)).integrable one_le_two
  have hF_int_omega (t : ℝ≥0) : Integrable (fun ω ↦ F t ω) P :=
    (MemLp.of_bound ((hF_pred.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable ((N₁ + N₂) ^ 2)
      ((hX₁_cont.and hX₂_cont).mono fun _ h ↦ hF_le h.1 h.2 t)).integrable one_le_two
  let m (s : ℝ≥0) : ℝ := ∫ ω, F s ω ∂P
  have hm_nn (s : ℝ≥0) : 0 ≤ m s := integral_nonneg fun ω ↦ hF_nn s ω
  have hm_int : IntegrableOn m (Set.Ioc 0 T) nnvolume := by
    rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
    exact (hF_int_prod T).integral_prod_left
  let α : ℝ := 2 * L ^ 2 * ((Fintype.card n : ℝ) * (T : ℝ) + (Fintype.card ι : ℝ) * ε ^ 2)
  have hgronwall_ineq : ∀ t ≤ T, m t ≤ α * ∫ s in Set.Ioc 0 t, m s ∂nnvolume := by
    intro t ht
    have hpt_ae : ∀ᵐ ω ∂P,
        F t ω ≤ 2 * (Fintype.card n : ℝ) * L ^ 2 * (t : ℝ) *
            (∫ s in Set.Ioc 0 t, F s ω ∂nnvolume) +
          2 * (Fintype.card ι : ℝ) *
            ∑ i : n, ∑ k : ι, ((hW k).itoIntegral (G k i) t ω) ^ 2 := by
      filter_upwards [hX₁_cont, hX₂_cont, hX₁_zero, hX₂_zero, hinit,
        ae_all_iff.mpr hb₁_int, ae_all_iff.mpr hb₂_int,
        ae_all_iff.mpr fun i : n ↦ heq₁ i t, ae_all_iff.mpr fun i : n ↦ heq₂ i t,
        ae_all_iff.mpr fun i : n ↦ ae_all_iff.mpr fun k : ι ↦
          ((hW k).localItoIntegral_sub_indist (hW_cont k) (hσ₁_loc k i) (hσ₂_loc k i)).ae_eq_eval t,
        ae_all_iff.mpr fun i : n ↦ ae_all_iff.mpr fun k : ι ↦
          (hW k).localItoIntegral_eq_itoIntegral_on_event_ae (hW_cont k)
            (hH_loc k i) (hG_bi k i) t]
        with ω hc₁ hc₂ h0₁ h0₂ h0eq hb₁ω hb₂ω h1t h2t hsub_ito hloc_ito
      rcases hφ_01 t ω with hφ0 | hφ1
      · dsimp only [F]; rw [hφ0, zero_mul]
        exact add_nonneg (mul_nonneg (by positivity)
          (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hF_nn s ω))
          (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _))
      · have ⟨hb₁, hb₂⟩ := (hφ_eq_one_iff hc₁ hc₂ t).mp hφ1
        have hx0_eq : x₀₁ ω = x₀₂ ω := h0eq (h0₁ ▸ hb₁ 0 zero_le) (h0₂ ▸ hb₂ 0 zero_le)
        have hcoord_sq (i : n) :
            ((X₁ t ω - X₂ t ω).ofLp i) ^ 2 ≤
              2 * L ^ 2 * (t : ℝ) * (∫ s in Set.Ioc 0 t, F s ω ∂nnvolume) +
              2 * (Fintype.card ι : ℝ) * ∑ k : ι, ((hW k).itoIntegral (G k i) t ω) ^ 2 := by
          have hI_eq (k : ι) :
              (hW k).localItoIntegral (fun s ω' ↦ ε * (σ₁ k s (X₁ s ω')).ofLp i) t ω -
                (hW k).localItoIntegral (fun s ω' ↦ ε * (σ₂ k s (X₂ s ω')).ofLp i) t ω =
                (hW k).itoIntegral (G k i) t ω := by
            have hs := hsub_ito i k; dsimp only [Pi.sub_apply] at hs; rw [← hs]
            exact hloc_ito i k fun s hsIoc ↦ by
              dsimp only [G]
              rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (hsIoc.2.trans ht)), one_mul,
                hφ_anti hsIoc.2 ω hφ1, one_mul]
          have hdiff_i : (X₁ t ω - X₂ t ω).ofLp i =
              (∫ s in Set.Ioc 0 t,
                  ((b₁ s (X₁ s ω)).ofLp i - (b₂ s (X₂ s ω)).ofLp i) ∂nnvolume) +
                ∑ k : ι, (hW k).itoIntegral (G k i) t ω := by
            rw [PiLp.sub_apply, h1t i, h2t i, hx0_eq]
            have hint_sub := (integral_sub (hb₁ω i t) (hb₂ω i t)).symm
            have hsum_sub :
                (∑ k : ι,
                    (hW k).localItoIntegral (fun s ω' ↦ ε * (σ₁ k s (X₁ s ω')).ofLp i) t ω) -
                  (∑ k : ι,
                    (hW k).localItoIntegral (fun s ω' ↦ ε * (σ₂ k s (X₂ s ω')).ofLp i) t ω) =
                  ∑ k : ι, (hW k).itoIntegral (G k i) t ω := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ hI_eq k
            linarith
          have hsplit : ((X₁ t ω - X₂ t ω).ofLp i) ^ 2 ≤
              2 * (∫ s in Set.Ioc 0 t,
                    ((b₁ s (X₁ s ω)).ofLp i - (b₂ s (X₂ s ω)).ofLp i) ∂nnvolume) ^ 2 +
              2 * (∑ k : ι, (hW k).itoIntegral (G k i) t ω) ^ 2 := by
            rw [hdiff_i]
            nlinarith [sq_nonneg ((∫ s in Set.Ioc 0 t,
              ((b₁ s (X₁ s ω)).ofLp i - (b₂ s (X₂ s ω)).ofLp i) ∂nnvolume) -
              ∑ k : ι, (hW k).itoIntegral (G k i) t ω)]
          have hdrift_abs :
              |∫ s in Set.Ioc 0 t,
                  ((b₁ s (X₁ s ω)).ofLp i - (b₂ s (X₂ s ω)).ofLp i) ∂nnvolume| ≤
                L * ∫ s in Set.Ioc 0 t, |‖X₁ s ω - X₂ s ω‖| ∂nnvolume := by
            have hint_norm : IntegrableOn (fun s ↦ ‖X₁ s ω - X₂ s ω‖) (Set.Ioc 0 t) nnvolume :=
              (((hc₁.sub hc₂).norm).continuousOn.integrableOn_compact isCompact_Icc).mono_set
                Set.Ioc_subset_Icc_self
            calc |∫ s in Set.Ioc 0 t,
                    ((b₁ s (X₁ s ω)).ofLp i - (b₂ s (X₂ s ω)).ofLp i) ∂nnvolume|
                ≤ ∫ s in Set.Ioc 0 t,
                    |(b₁ s (X₁ s ω)).ofLp i - (b₂ s (X₂ s ω)).ofLp i| ∂nnvolume :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ s in Set.Ioc 0 t, L * |‖X₁ s ω - X₂ s ω‖| ∂nnvolume := by
                  refine setIntegral_mono_on ((hb₁ω i t).sub (hb₂ω i t)).abs
                    (hint_norm.abs.const_mul L) measurableSet_Ioc fun s hs ↦ ?_
                  have hb_sq : ‖b₁ s (X₁ s ω) - b₂ s (X₂ s ω)‖ ^ 2 ≤
                      L ^ 2 * ‖X₁ s ω - X₂ s ω‖ ^ 2 :=
                    (le_add_of_nonneg_right (diffusionDistSq_nonneg _ _ _ _ _)).trans
                      (hbound s (hs.2.trans ht) _ _ (hb₁ s hs.2) (hb₂ s hs.2))
                  have hb_le : ‖b₁ s (X₁ s ω) - b₂ s (X₂ s ω)‖ ≤ L * ‖X₁ s ω - X₂ s ω‖ := by
                    rw [← Real.sqrt_sq (norm_nonneg _),
                      ← Real.sqrt_sq (mul_nonneg hL (norm_nonneg _))]
                    exact Real.sqrt_le_sqrt (hb_sq.trans_eq (by ring))
                  rw [abs_of_nonneg (norm_nonneg _)]
                  change ‖(b₁ s (X₁ s ω) - b₂ s (X₂ s ω)).ofLp i‖ ≤ L * ‖X₁ s ω - X₂ s ω‖
                  exact (PiLp.norm_apply_le _ i).trans hb_le
              _ = L * ∫ s in Set.Ioc 0 t, |‖X₁ s ω - X₂ s ω‖| ∂nnvolume :=
                  integral_const_mul L _
          have hdrift_sq :
              (∫ s in Set.Ioc 0 t,
                  ((b₁ s (X₁ s ω)).ofLp i - (b₂ s (X₂ s ω)).ofLp i) ∂nnvolume) ^ 2 ≤
                L ^ 2 * (t : ℝ) * ∫ s in Set.Ioc 0 t, F s ω ∂nnvolume := by
            have hmem2 : MemLp (fun s ↦ ‖X₁ s ω - X₂ s ω‖) 2 (timeMeasure t) := by
              obtain ⟨C, hC⟩ :=
                (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
                  (hc₁.sub hc₂).norm.continuousOn
              refine MemLp.of_bound ((hc₁.sub hc₂).norm.aestronglyMeasurable) C ?_
              rw [timeMeasure_eq_nnvolume_restrict]
              exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hC s ⟨hs.1.le, hs.2⟩
            have hF_congr : (∫ s in Set.Ioc 0 t, ‖X₁ s ω - X₂ s ω‖ ^ 2 ∂nnvolume) =
                ∫ s in Set.Ioc 0 t, F s ω ∂nnvolume :=
              setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
                dsimp only [F]; rw [hφ_anti hs.2 ω hφ1, one_mul]
            rw [← sq_abs]
            calc |∫ s in Set.Ioc 0 t,
                    ((b₁ s (X₁ s ω)).ofLp i - (b₂ s (X₂ s ω)).ofLp i) ∂nnvolume| ^ 2
                ≤ (L * ∫ s in Set.Ioc 0 t, |‖X₁ s ω - X₂ s ω‖| ∂nnvolume) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) hdrift_abs 2
              _ = L ^ 2 * (∫ s in Set.Ioc 0 t, |‖X₁ s ω - X₂ s ω‖| ∂nnvolume) ^ 2 := by ring
              _ ≤ L ^ 2 * ((t : ℝ) * ∫ s in Set.Ioc 0 t, ‖X₁ s ω - X₂ s ω‖ ^ 2 ∂nnvolume) :=
                  mul_le_mul_of_nonneg_left (sq_setIntegral_Ioc_abs_le hmem2) (sq_nonneg L)
              _ = L ^ 2 * (t : ℝ) * ∫ s in Set.Ioc 0 t, F s ω ∂nnvolume := by rw [hF_congr]; ring
          have hdiff_sq := sq_finset_sum_le_card_mul_sum_sq Finset.univ
            (fun k : ι ↦ (hW k).itoIntegral (G k i) t ω)
          rw [Finset.card_univ] at hdiff_sq
          linarith
        have hsum_n := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord_sq i
        have hlhs : ∑ i : n, ((X₁ t ω - X₂ t ω).ofLp i) ^ 2 = F t ω := by
          dsimp only [F]; rw [hφ1, one_mul, EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
        rw [hlhs, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum] at hsum_n
        linarith
    have hint_t1 : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, F s ω ∂nnvolume) P := by
      simpa only [Function.uncurry_def, timeMeasure_eq_nnvolume_restrict] using
        (hF_int_prod t).integral_prod_right
    have hint_t2 : Integrable
        (fun ω ↦ ∑ i : n, ∑ k : ι, ((hW k).itoIntegral (G k i) t ω) ^ 2) P :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
        ((hW k).memLp_itoIntegral (hW_cont k) (hG_bi k i) t).integrable_sq
    have hint_mono := integral_mono_ae (hF_int_omega t)
      ((hint_t1.const_mul _).add (hint_t2.const_mul _)) hpt_ae
    simp only [Pi.add_apply] at hint_mono
    rw [integral_add (hint_t1.const_mul _) (hint_t2.const_mul _),
      integral_const_mul, integral_const_mul] at hint_mono
    have hfubini : (∫ ω, (∫ s in Set.Ioc 0 t, F s ω ∂nnvolume) ∂P) =
        ∫ s in Set.Ioc 0 t, m s ∂nnvolume := by
      simpa only [Function.uncurry_def, timeMeasure_eq_nnvolume_restrict, m] using
        (integral_prod_symm (Function.uncurry F) (hF_int_prod t)).symm.trans
          (integral_prod (Function.uncurry F) (hF_int_prod t))
    have hito_bound :
        (∫ ω, (∑ i : n, ∑ k : ι, ((hW k).itoIntegral (G k i) t ω) ^ 2) ∂P) ≤
          ε ^ 2 * L ^ 2 * ∫ s in Set.Ioc 0 t, m s ∂nnvolume := by
      rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
        ((hW k).memLp_itoIntegral (hW_cont k) (hG_bi k i) t).integrable_sq]
      have hinner (i : n) :
          (∫ ω, (∑ k : ι, ((hW k).itoIntegral (G k i) t ω) ^ 2) ∂P) =
            ∑ k : ι, ∫ p, (G k i p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
        rw [integral_finsetSum Finset.univ fun k _ ↦
          ((hW k).memLp_itoIntegral (hW_cont k) (hG_bi k i) t).integrable_sq]
        exact Finset.sum_congr rfl fun k _ ↦
          (hW k).integral_sq_itoIntegral (hW_cont k) (hG_bi k i) t
      simp_rw [hinner]
      have hG_sq_int (k : ι) (i : n) :
          Integrable (fun p : ℝ≥0 × Ω ↦ (G k i p.1 p.2) ^ 2) ((timeMeasure t).prod P) := by
        have hlp := (hG_bi k i).memLp t
        rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] at hlp
        exact hlp.integrable_sq
      simp_rw [← integral_finsetSum Finset.univ fun k _ ↦ hG_sq_int k _]
      rw [← integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ hG_sq_int k i]
      have hprod_le :
          (∫ p, (∑ i : n, ∑ k : ι, (G k i p.1 p.2) ^ 2) ∂((timeMeasure t).prod P)) ≤
            ∫ p, (ε ^ 2 * L ^ 2 * F p.1 p.2) ∂((timeMeasure t).prod P) := by
        refine integral_mono_ae
          (integrable_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun k _ ↦ hG_sq_int k i)
          ((hF_int_prod t).const_mul (ε ^ 2 * L ^ 2)) ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hX₁_cont.and hX₂_cont)]
          with ⟨s, ω⟩ ⟨hc₁, hc₂⟩
        by_cases hsT : s ≤ T
        · rcases hφ_01 s ω with hφ0 | hφ1
          · have h0 : ∀ i k, G k i s ω = 0 := fun i k ↦ by dsimp only [G]; simp [hφ0]
            simp only [h0, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
            exact mul_nonneg (by positivity) (hF_nn s ω)
          · have ⟨hb₁, hb₂⟩ := (hφ_eq_one_iff hc₁ hc₂ s).mp hφ1
            have hsum_eq : (∑ i : n, ∑ k : ι, (G k i s ω) ^ 2) =
                ε ^ 2 * diffusionDistSq σ₁ σ₂ s (X₁ s ω) (X₂ s ω) := by
              rw [Finset.sum_comm, diffusionDistSq_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp only [G, H]
              rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hsT), one_mul, hφ1, one_mul,
                PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
              ring
            rw [hsum_eq]; dsimp only [F]; rw [hφ1, one_mul]
            have hσ_le : diffusionDistSq σ₁ σ₂ s (X₁ s ω) (X₂ s ω) ≤
                L ^ 2 * ‖X₁ s ω - X₂ s ω‖ ^ 2 :=
              (le_add_of_nonneg_left (sq_nonneg _)).trans
                (hbound s hsT _ _ (hb₁ s le_rfl) (hb₂ s le_rfl))
            calc ε ^ 2 * diffusionDistSq σ₁ σ₂ s (X₁ s ω) (X₂ s ω)
                ≤ ε ^ 2 * (L ^ 2 * ‖X₁ s ω - X₂ s ω‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left hσ_le (sq_nonneg ε)
              _ = ε ^ 2 * L ^ 2 * ‖X₁ s ω - X₂ s ω‖ ^ 2 := by ring
        · have h0 : ∀ i k, G k i s ω = 0 := fun i k ↦ by dsimp only [G]; simp [hsT]
          simp only [h0, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
          exact mul_nonneg (by positivity) (hF_nn s ω)
      calc (∫ p, (∑ i : n, ∑ k : ι, (G k i p.1 p.2) ^ 2) ∂((timeMeasure t).prod P))
          ≤ ∫ p, (ε ^ 2 * L ^ 2 * F p.1 p.2) ∂((timeMeasure t).prod P) := hprod_le
        _ = ε ^ 2 * L ^ 2 * ∫ p, F p.1 p.2 ∂((timeMeasure t).prod P) := integral_const_mul _ _
        _ = ε ^ 2 * L ^ 2 * ∫ s in Set.Ioc 0 t, m s ∂nnvolume := by
            have hF_prod := integral_prod (Function.uncurry F) (hF_int_prod t)
            simpa only [Function.uncurry_def, timeMeasure_eq_nnvolume_restrict, m] using
              congrArg (ε ^ 2 * L ^ 2 * ·) hF_prod
    have hint_m_nn : 0 ≤ ∫ s in Set.Ioc 0 t, m s ∂nnvolume :=
      setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hm_nn s
    have hdrift_le :
        2 * (Fintype.card n : ℝ) * L ^ 2 * (t : ℝ) * (∫ s in Set.Ioc 0 t, m s ∂nnvolume) ≤
          2 * (Fintype.card n : ℝ) * L ^ 2 * (T : ℝ) * (∫ s in Set.Ioc 0 t, m s ∂nnvolume) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (by positivity)) hint_m_nn
    rw [hfubini] at hint_mono
    have hstep2 := mul_le_mul_of_nonneg_left hito_bound
      (show (0 : ℝ) ≤ 2 * (Fintype.card ι : ℝ) by positivity)
    dsimp only [m, α]; linarith
  have hm_zero : ∀ t ≤ T, m t = 0 :=
    gronwall_lemma_eq_zero_of_le_mul_integral (by positivity) (fun s _ ↦ hm_nn s) hm_int
      hgronwall_ineq
  have hae_at (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂P, F t ω = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω ↦ hF_nn t ω) (hF_int_omega t)).mp (hm_zero t ht)
  let Q : Set ℚ := {q : ℚ | (q : ℝ).toNNReal ≤ T}
  have hae_Q : ∀ᵐ ω ∂P, ∀ q : Q, F (q.1 : ℝ).toNNReal ω = 0 :=
    ae_all_iff.mpr fun q ↦ hae_at (q.1 : ℝ).toNNReal q.2
  filter_upwards [hX₁_cont, hX₂_cont, hae_at 0 zero_le, hae_Q] with ω hc₁ hc₂ hF0 hFQ t ht h1t h2t
  by_cases ht0 : t = 0
  · subst ht0
    have hφ1 : φ 0 ω = 1 := (hφ_eq_one_iff hc₁ hc₂ 0).mpr ⟨h1t, h2t⟩
    dsimp only [F] at hF0
    rw [hφ1, one_mul, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hF0
    exact hF0
  · have hclosed : IsClosed {s : ℝ≥0 | X₁ s ω = X₂ s ω} := isClosed_eq hc₁ hc₂
    refine hclosed.closure_subset_iff.mpr ?_ (mem_closure_rat_Iio (pos_iff_ne_zero.mpr ht0) le_rfl)
    rintro s ⟨q, rfl, hqt⟩
    have hFq := hFQ ⟨q, hqt.le.trans ht⟩
    have hφq : φ (q : ℝ).toNNReal ω = 1 := (hφ_eq_one_iff hc₁ hc₂ (q : ℝ).toNNReal).mpr
      ⟨fun u hu ↦ h1t u (hu.trans hqt.le), fun u hu ↦ h2t u (hu.trans hqt.le)⟩
    dsimp only [F] at hFq
    rw [hφq, one_mul, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hFq
    exact hFq

section SDELocalAgreement

variable {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}

/-- **Local agreement up to ball exit for general local solutions**: if two local perturbed SDE
solutions `X₁`, `X₂` have coefficients agreeing on `‖x‖ ≤ N` for `t ≤ T`, the second coefficient
pair `(b₂, σ₂)` is locally Lipschitz on every ball of radius `M ≥ N`, and `x₀₁ = x₀₂` almost surely
on `{‖x₀₁‖ ≤ N}`, then `X₁` and `X₂` agree almost surely up to `ballExitTime X₁ T N` on
`{‖X₁ 0‖ ≤ N}`. -/
theorem local_agreement_of_ball_agree
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b₁ b₂ : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ₁ σ₂ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {ε : ℝ} {x₀₁ x₀₂ : Ω → EuclideanSpace ℝ n} {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX₁ : IsLocalPerturbedSDESolution ℱ W P hW b₁ σ₁ ε x₀₁ X₁)
    (hX₂ : IsLocalPerturbedSDESolution ℱ W P hW b₂ σ₂ ε x₀₂ X₂)
    {T : ℝ≥0} {N : ℝ} (hN : 0 ≤ N)
    (hinit : ∀ᵐ ω ∂P, ‖x₀₁ ω‖ ≤ N → x₀₁ ω = x₀₂ ω)
    (hagree : ∀ t ≤ T, ∀ x : EuclideanSpace ℝ n, ‖x‖ ≤ N →
      b₁ t x = b₂ t x ∧ ∀ k : ι, σ₁ k t x = σ₂ k t x)
    (hloc₂ : ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b₂ σ₂) :
    ∀ᵐ ω ∂P, ‖X₁ 0 ω‖ ≤ N → ∀ s ≤ ballExitTime X₁ T N ω, X₁ s ω = X₂ s ω := by
  have hM (M : ℕ) :
      ∀ᵐ ω ∂P, ∀ t ≤ T, (∀ s ≤ t, ‖X₁ s ω‖ ≤ N) → (∀ s ≤ t, ‖X₂ s ω‖ ≤ max N (M : ℝ)) →
        X₁ t ω = X₂ t ω := by
    have hmax_nn : 0 ≤ max N (M : ℝ) := hN.trans (le_max_left _ _)
    obtain ⟨L, hL⟩ := hloc₂ (max N (M : ℝ)) hmax_nn
    rw [hasLocalLipschitzCoeff_iff] at hL
    refine local_agreement_two_balls hW_cont hX₁ hX₂ hN hmax_nn hL.1
      (hinit.mono fun ω hω h1 _ ↦ hω h1) fun s hs x y hx hy ↦ ?_
    have ⟨hb_eq, hσ_eq⟩ := hagree s hs x hx
    have hσ_dist : diffusionDistSq σ₁ σ₂ s x y = diffusionDistSq σ₂ σ₂ s x y := by
      simp only [diffusionDistSq_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hσ_eq k]
    rw [hb_eq, hσ_dist]
    exact hasSumLipschitz_sq_bound (hL.2 s hs x y (hx.trans (le_max_left _ _)) hy)
  filter_upwards [(isLocalPerturbedSDESolution_iff.mp hX₁).2.2.1,
    (isLocalPerturbedSDESolution_iff.mp hX₂).2.2.1, ae_all_iff.mpr hM]
    with ω hc₁ hc₂ hall h0 s hs
  obtain ⟨M, hM_bdd⟩ := exists_nat_bound_on_Icc hc₂ T
  exact hall M s (hs.trans (ballExitTime_le X₁ T N ω))
    (fun u hu ↦ norm_le_of_le_ballExitTime hc₁ h0 (hu.trans hs))
    (fun u hu ↦
      (hM_bdd u ((hu.trans hs).trans (ballExitTime_le X₁ T N ω))).trans (le_max_right _ _))

/-- Variant of Theorem 4.1 for two global $L^2$ perturbed SDE solutions
whose initial conditions agree on `{‖x₀₁‖ ≤ N}` (useful when comparing truncated approximations). -/
theorem local_agreement_lipschitz_of_init_ball
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b₁ b₂ : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ₁ σ₂ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {ε : ℝ} {x₀₁ x₀₂ : Ω → EuclideanSpace ℝ n} {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX₁ : IsPerturbedSDESolution ℱ W P hW b₁ σ₁ ε x₀₁ X₁)
    (hX₂ : IsPerturbedSDESolution ℱ W P hW b₂ σ₂ ε x₀₂ X₂)
    {T : ℝ≥0} {N L_T : ℝ} (hN : 0 ≤ N)
    (hinit : ∀ᵐ ω ∂P, ‖x₀₁ ω‖ ≤ N → x₀₁ ω = x₀₂ ω)
    (hagree : ∀ t ≤ T, ∀ x : EuclideanSpace ℝ n, ‖x‖ ≤ N →
      b₁ t x = b₂ t x ∧ ∀ k : ι, σ₁ k t x = σ₂ k t x)
    (hlip₂ : HasSumLipschitzCoeff T L_T b₂ σ₂) :
    ∀ᵐ ω ∂P, ‖X₁ 0 ω‖ ≤ N → ∀ s ≤ ballExitTime X₁ T N ω, X₁ s ω = X₂ s ω :=
  local_agreement_of_ball_agree hW_cont
    (hX₁.isLocalPerturbedSDESolution hW_cont) (hX₂.isLocalPerturbedSDESolution hW_cont)
    hN hinit hagree fun M _ ↦ ⟨L_T, hlip₂.hasLocalLipschitzCoeff M⟩

/-- Almost-sure pathwise form of **Theorem 4.1 (`\label{Theorem 2 GS}`, lines 267–324)**:
if `X₁`, `X₂` are global $L^2$ solutions of `\eqref{(4)}` with the same initial condition `x₀` and
global sum-Lipschitz coefficients agreeing on `{‖x‖ ≤ N}` for `t ≤ T`, then almost surely
`ballExitTime X₁ T N = ballExitTime X₂ T N` and `X₁ = X₂` on `[0, ballExitTime X₁ T N]`.
(The linear growth bound in the paper is used only to ensure existence of $L^2$ solutions, which
are already supplied by `hX₁` and `hX₂`.) -/
theorem theorem_local_agreement_lipschitz_ae
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b₁ b₂ : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ₁ σ₂ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {ε : ℝ} {x₀ : Ω → EuclideanSpace ℝ n} {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX₁ : IsPerturbedSDESolution ℱ W P hW b₁ σ₁ ε x₀ X₁)
    (hX₂ : IsPerturbedSDESolution ℱ W P hW b₂ σ₂ ε x₀ X₂)
    {T : ℝ≥0} {N L_T : ℝ} (hN : 0 ≤ N)
    (hlip₁ : HasSumLipschitzCoeff T L_T b₁ σ₁) (hlip₂ : HasSumLipschitzCoeff T L_T b₂ σ₂)
    (hagree : ∀ t ≤ T, ∀ x : EuclideanSpace ℝ n, ‖x‖ ≤ N →
      b₁ t x = b₂ t x ∧ ∀ k : ι, σ₁ k t x = σ₂ k t x) :
    ∀ᵐ ω ∂P, ballExitTime X₁ T N ω = ballExitTime X₂ T N ω ∧
      ∀ s ≤ ballExitTime X₁ T N ω, X₁ s ω = X₂ s ω := by
  have hloc₁ := hX₁.isLocalPerturbedSDESolution hW_cont
  have hloc₂ := hX₂.isLocalPerturbedSDESolution hW_cont
  have h12 := local_agreement_lipschitz_of_init_ball hW_cont hX₁ hX₂ hN
    (.of_forall fun _ _ ↦ rfl) hagree hlip₂
  have h21 := local_agreement_lipschitz_of_init_ball hW_cont hX₂ hX₁ hN
    (.of_forall fun _ _ ↦ rfl)
    (fun t ht x hx ↦ ⟨(hagree t ht x hx).1.symm, fun k ↦ ((hagree t ht x hx).2 k).symm⟩) hlip₁
  filter_upwards [(isLocalPerturbedSDESolution_iff.mp hloc₁).2.2.1,
    (isLocalPerturbedSDESolution_iff.mp hloc₂).2.2.1,
    hloc₁.zero_ae_eq hW_cont, hloc₂.zero_ae_eq hW_cont, h12, h21]
    with ω hc₁ hc₂ h0₁ h0₂ heq12 heq21
  have hfull12 := eq_on_ballExitTime_of_init_eq (h0₁.trans h0₂.symm) heq12
  have hfull21 := eq_on_ballExitTime_of_init_eq (h0₂.trans h0₁.symm) heq21
  exact ⟨le_antisymm (ballExitTime_le_of_eq_on hc₁ hfull12)
    (ballExitTime_le_of_eq_on hc₂ hfull21), hfull12⟩

/-- **Theorem 4.1 (`\label{Theorem 2 GS}`, `main.tex`, lines 267–324)**:
if `X₁`, `X₂` are strong $L^2$ solutions of `\eqref{(4)}` with the same initial condition `x₀` and
global sum-Lipschitz coefficients agreeing on `{‖x‖ ≤ N}` for `t ≤ T`, then
$P\{\tau_1 = \tau_2\} = 1$ and $P\{\sup_{0 \le s \le \tau_1} \|X_1^\varepsilon(s) -
X_2^\varepsilon(s)\| = 0\} = 1$. (The linear growth bound in the paper is used only to ensure
existence of $L^2$ solutions, which are already supplied by `hX₁` and `hX₂`.) -/
theorem theorem_local_agreement_lipschitz
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b₁ b₂ : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ₁ σ₂ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {ε : ℝ} {x₀ : Ω → EuclideanSpace ℝ n} {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX₁ : IsPerturbedSDESolution ℱ W P hW b₁ σ₁ ε x₀ X₁)
    (hX₂ : IsPerturbedSDESolution ℱ W P hW b₂ σ₂ ε x₀ X₂)
    {T : ℝ≥0} {N L_T : ℝ} (hN : 0 ≤ N)
    (hlip₁ : HasSumLipschitzCoeff T L_T b₁ σ₁) (hlip₂ : HasSumLipschitzCoeff T L_T b₂ σ₂)
    (hagree : ∀ t ≤ T, ∀ x : EuclideanSpace ℝ n, ‖x‖ ≤ N →
      b₁ t x = b₂ t x ∧ ∀ k : ι, σ₁ k t x = σ₂ k t x) :
    P.real {ω | ballExitTime X₁ T N ω = ballExitTime X₂ T N ω} = 1 ∧
      P.real {ω | sSup ((fun s ↦ ‖X₁ s ω - X₂ s ω‖) ''
        Set.Icc 0 (ballExitTime X₁ T N ω)) = 0} = 1 := by
  have hae := theorem_local_agreement_lipschitz_ae hW_cont hX₁ hX₂ hN hlip₁ hlip₂ hagree
  exact ⟨measureReal_eq_one_of_ae (hae.mono fun _ h ↦ h.1),
    measureReal_eq_one_of_ae (hae.mono fun _ h ↦ sSup_norm_sub_eq_zero_of_eq h.2)⟩

/-- **Agreement between any local solution and a radially truncated solution up to ball exit**:
if `X₁` is any local perturbed SDE solution of `(b, σ, ε, x₀)` and `X₂` is a global $L^2$ solution
of the radially truncated SDE `(truncDrift b N, truncDiffusion σ N, ε, x₀)` under local Lipschitz
continuity of `(b, σ)` on every ball up to horizon `T`, then almost surely
`ballExitTime X₁ T N = ballExitTime X₂ T N` and `X₁ = X₂` on `[0, ballExitTime X₂ T N]`. -/
theorem ae_eq_trunc_on_ballExitTime
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {ε : ℝ} {x₀ : Ω → EuclideanSpace ℝ n} {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {T : ℝ≥0} {N : ℝ} (hN : 0 ≤ N)
    (hX₁ : IsLocalPerturbedSDESolution ℱ W P hW b σ ε x₀ X₁)
    (hX₂ : IsPerturbedSDESolution ℱ W P hW (truncDrift b N) (truncDiffusion σ N) ε x₀ X₂)
    (hloc : ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ) :
    ∀ᵐ ω ∂P, ballExitTime X₁ T N ω = ballExitTime X₂ T N ω ∧
      ∀ s ≤ ballExitTime X₂ T N ω, X₁ s ω = X₂ s ω := by
  have hX₂_loc := hX₂.isLocalPerturbedSDESolution hW_cont
  have hagree₂₁ : ∀ t ≤ T, ∀ x : EuclideanSpace ℝ n, ‖x‖ ≤ N →
      truncDrift b N t x = b t x ∧ ∀ k : ι, truncDiffusion σ N k t x = σ k t x :=
    fun t _ x hx ↦ ⟨truncDrift_of_norm_le b t hx, fun k ↦ truncDiffusion_of_norm_le σ k t hx⟩
  have h21 := local_agreement_of_ball_agree hW_cont hX₂_loc hX₁ hN
    (.of_forall fun _ _ ↦ rfl) hagree₂₁ hloc
  obtain ⟨L_N, hL_N⟩ := hloc N hN
  have htrunc_lip := hL_N.trunc_hasSumLipschitzCoeff hN
  have h12 := local_agreement_of_ball_agree hW_cont hX₁ hX₂_loc hN
    (.of_forall fun _ _ ↦ rfl)
    (fun t ht x hx ↦ ⟨(hagree₂₁ t ht x hx).1.symm, fun k ↦ ((hagree₂₁ t ht x hx).2 k).symm⟩)
    fun M _ ↦ ⟨L_N, htrunc_lip.hasLocalLipschitzCoeff M⟩
  filter_upwards [(isLocalPerturbedSDESolution_iff.mp hX₁).2.2.1,
    (isLocalPerturbedSDESolution_iff.mp hX₂_loc).2.2.1,
    hX₁.zero_ae_eq hW_cont, hX₂_loc.zero_ae_eq hW_cont, h12, h21]
    with ω hc₁ hc₂ h0₁ h0₂ heq12 heq21
  have hfull12 := eq_on_ballExitTime_of_init_eq (h0₁.trans h0₂.symm) heq12
  have hfull21 := eq_on_ballExitTime_of_init_eq (h0₂.trans h0₁.symm) heq21
  exact ⟨le_antisymm (ballExitTime_le_of_eq_on hc₁ hfull12)
    (ballExitTime_le_of_eq_on hc₂ hfull21), fun s hs ↦ (hfull21 s hs).symm⟩

/-- **Theorem 4.2 Uniqueness (pathwise a.e. form, `main.tex`, lines 409–428)**:
any two local strong solutions `X₁`, `X₂` of the perturbed SDE `\eqref{perturbed sde}` with the
same initial condition `x₀` and locally Lipschitz coefficients on $[0, T]$ agree almost surely on
$[0, T]$. -/
theorem dissipative_sde_uniqueness_ae
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {ε : ℝ} {x₀ : Ω → EuclideanSpace ℝ n} {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX₁ : IsLocalPerturbedSDESolution ℱ W P hW b σ ε x₀ X₁)
    (hX₂ : IsLocalPerturbedSDESolution ℱ W P hW b σ ε x₀ X₂)
    {T : ℝ≥0}
    (hloc : ∀ N : ℝ, 0 ≤ N → ∃ L_NT : ℝ, HasLocalLipschitzCoeff T N L_NT b σ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X₁ t ω = X₂ t ω := by
  have hN (N : ℕ) :
      ∀ᵐ ω ∂P, ∀ t ≤ T, (∀ s ≤ t, ‖X₁ s ω‖ ≤ (N : ℝ)) → (∀ s ≤ t, ‖X₂ s ω‖ ≤ (N : ℝ)) →
        X₁ t ω = X₂ t ω := by
    obtain ⟨L, hL⟩ := hloc (N : ℝ) (Nat.cast_nonneg N)
    rw [hasLocalLipschitzCoeff_iff] at hL
    exact local_agreement_two_balls hW_cont hX₁ hX₂ (Nat.cast_nonneg N) (Nat.cast_nonneg N) hL.1
      (.of_forall fun _ _ _ ↦ rfl)
      fun s hs x y hx hy ↦ hasSumLipschitz_sq_bound (hL.2 s hs x y hx hy)
  filter_upwards [(isLocalPerturbedSDESolution_iff.mp hX₁).2.2.1,
    (isLocalPerturbedSDESolution_iff.mp hX₂).2.2.1, ae_all_iff.mpr hN]
    with ω hc₁ hc₂ hall t ht
  obtain ⟨M₁, hM₁⟩ := exists_nat_bound_on_Icc hc₁ T
  obtain ⟨M₂, hM₂⟩ := exists_nat_bound_on_Icc hc₂ T
  exact hall (max M₁ M₂) t ht
    (fun s hs ↦ (hM₁ s (hs.trans ht)).trans (Nat.cast_le.mpr (le_max_left M₁ M₂)))
    (fun s hs ↦ (hM₂ s (hs.trans ht)).trans (Nat.cast_le.mpr (le_max_right M₁ M₂)))

/-- **Theorem 4.2 Uniqueness (`\label{Existence, Uniqueness}`, lines 343–344, 409–428)**:
any two local strong solutions `X₁`, `X₂` of the perturbed SDE `\eqref{perturbed sde}` with the
same initial condition `x₀` and locally Lipschitz coefficients on $[0, T]$ satisfy
$P\{\sup_{0 \le t \le T} \|X_1^\varepsilon(t) - X_2^\varepsilon(t)\| = 0\} = 1$. -/
theorem dissipative_sde_uniqueness
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {ε : ℝ} {x₀ : Ω → EuclideanSpace ℝ n} {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX₁ : IsLocalPerturbedSDESolution ℱ W P hW b σ ε x₀ X₁)
    (hX₂ : IsLocalPerturbedSDESolution ℱ W P hW b σ ε x₀ X₂)
    {T : ℝ≥0}
    (hloc : ∀ N : ℝ, 0 ≤ N → ∃ L_NT : ℝ, HasLocalLipschitzCoeff T N L_NT b σ) :
    P.real {ω | sSup ((fun t ↦ ‖X₁ t ω - X₂ t ω‖) '' Set.Icc 0 T) = 0} = 1 :=
  measureReal_eq_one_of_ae
    ((dissipative_sde_uniqueness_ae hW_cont hX₁ hX₂ hloc).mono fun _ h ↦
      sSup_norm_sub_eq_zero_of_eq h)

/-- Global indistinguishability of local perturbed SDE solutions under local Lipschitz continuity
on every horizon $T \ge 0$. -/
theorem dissipative_sde_indist
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {ε : ℝ} {x₀ : Ω → EuclideanSpace ℝ n} {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX₁ : IsLocalPerturbedSDESolution ℱ W P hW b σ ε x₀ X₁)
    (hX₂ : IsLocalPerturbedSDESolution ℱ W P hW b σ ε x₀ X₂)
    (hloc : ∀ T : ℝ≥0, ∀ N : ℝ, 0 ≤ N → ∃ L_NT : ℝ, HasLocalLipschitzCoeff T N L_NT b σ) :
    X₁ ≡ᵐ[P] X₂ := by
  filter_upwards [ae_all_iff.mpr fun k : ℕ ↦
    dissipative_sde_uniqueness_ae hW_cont hX₁ hX₂ (hloc (k : ℝ≥0))] with ω hω t
  obtain ⟨k, hk⟩ := exists_nat_ge (t : ℝ)
  exact hω k t (NNReal.coe_le_coe.mp hk)

end SDELocalAgreement

/-- Pathwise a.e. uniqueness for local ODE solutions ($\varepsilon = 0$ specialization of
`dissipative_sde_uniqueness_ae`). -/
theorem dissipative_ode_uniqueness_ae
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {x₀ : Ω → EuclideanSpace ℝ n} {x₁ x₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hx₁ : IsLocalODESolution ℱ P b x₀ x₁) (hx₂ : IsLocalODESolution ℱ P b x₀ x₂)
    {T : ℝ≥0}
    (hloc : ∀ N : ℝ, 0 ≤ N → ∃ L_NT : ℝ, 0 ≤ L_NT ∧
      ∀ t ≤ T, ∀ x y : EuclideanSpace ℝ n, ‖x‖ ≤ N → ‖y‖ ≤ N →
        ‖b t x - b t y‖ ≤ L_NT * ‖x - y‖) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, x₁ t ω = x₂ t ω := by
  let W0 : Empty → ℝ≥0 → Ω → ℝ := fun k ↦ k.elim
  let hW0 : ∀ k : Empty, IsFilteredPreBrownianReal ℱ (W0 k) P := fun k ↦ k.elim
  let hW0_cont : ∀ k : Empty, ∀ᵐ ω ∂P, Continuous (fun t ↦ W0 k t ω) := fun k ↦ k.elim
  let σ0 : Empty → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n := fun k ↦ k.elim
  have hloc' : ∀ N : ℝ, 0 ≤ N → ∃ L_NT : ℝ, HasLocalLipschitzCoeff T N L_NT b σ0 := by
    intro N hN
    obtain ⟨L, hL0, hLb⟩ := hloc N hN
    refine ⟨L, ?_⟩
    rw [hasLocalLipschitzCoeff_iff]
    refine ⟨hL0, fun t ht x y hx hy ↦ ?_⟩
    have h0 : diffusionDistSq σ0 σ0 t x y = 0 := by simp [diffusionDistSq_apply]
    simpa only [h0, Real.sqrt_zero, add_zero] using hLb t ht x y hx hy
  exact dissipative_sde_uniqueness_ae (W := W0) (hW := hW0) hW0_cont
    (hx₁.isLocalPerturbedSDESolution_zero hW0_cont σ0)
    (hx₂.isLocalPerturbedSDESolution_zero hW0_cont σ0) hloc'

/-- Uniqueness in probability for local ODE solutions ($\varepsilon = 0$ specialization of
Theorem 4.2 uniqueness):
$P\{\sup_{0 \le t \le T} \|x_1(t) - x_2(t)\| = 0\} = 1$. -/
theorem dissipative_ode_uniqueness
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {x₀ : Ω → EuclideanSpace ℝ n} {x₁ x₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hx₁ : IsLocalODESolution ℱ P b x₀ x₁) (hx₂ : IsLocalODESolution ℱ P b x₀ x₂)
    {T : ℝ≥0}
    (hloc : ∀ N : ℝ, 0 ≤ N → ∃ L_NT : ℝ, 0 ≤ L_NT ∧
      ∀ t ≤ T, ∀ x y : EuclideanSpace ℝ n, ‖x‖ ≤ N → ‖y‖ ≤ N →
        ‖b t x - b t y‖ ≤ L_NT * ‖x - y‖) :
    P.real {ω | sSup ((fun t ↦ ‖x₁ t ω - x₂ t ω‖) '' Set.Icc 0 T) = 0} = 1 :=
  measureReal_eq_one_of_ae
    ((dissipative_ode_uniqueness_ae hx₁ hx₂ hloc).mono fun _ h ↦ sSup_norm_sub_eq_zero_of_eq h)

/-- Global indistinguishability of local ODE solutions under local Lipschitz continuity on every
horizon $T \ge 0$. -/
theorem dissipative_ode_indist
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {x₀ : Ω → EuclideanSpace ℝ n} {x₁ x₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hx₁ : IsLocalODESolution ℱ P b x₀ x₁) (hx₂ : IsLocalODESolution ℱ P b x₀ x₂)
    (hloc : ∀ T : ℝ≥0, ∀ N : ℝ, 0 ≤ N → ∃ L_NT : ℝ, 0 ≤ L_NT ∧
      ∀ t ≤ T, ∀ x y : EuclideanSpace ℝ n, ‖x‖ ≤ N → ‖y‖ ≤ N →
        ‖b t x - b t y‖ ≤ L_NT * ‖x - y‖) :
    x₁ ≡ᵐ[P] x₂ := by
  filter_upwards [ae_all_iff.mpr fun k : ℕ ↦
    dissipative_ode_uniqueness_ae hx₁ hx₂ (hloc (k : ℝ≥0))] with ω hω t
  obtain ⟨k, hk⟩ := exists_nat_ge (t : ℝ)
  exact hω k t (NNReal.coe_le_coe.mp hk)

end LocalAgreement

end Papers.arxiv_2211_03839

end
end
