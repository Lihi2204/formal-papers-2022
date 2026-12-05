module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen G Hart, "Generalised
   Synchronisations, Embeddings, and Approximations for Continuous Time Reservoir Computers",
   arXiv:2211.09515, https://arxiv.org/abs/2211.09515. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.LinearQuadraticGaussian.Picard
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Papers.arxiv_2211_09515.LinearGS

import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Order.Interval.Set.Subdivision
import TauCeti.Probability.BrownianMotion.Integral.Elementary

/-!
# Generalised Synchronisations with Noisy Observations

Formalization of Section 7 (*Generalised Synchronisations with Noisy Observations*) of Allen G.
Hart, *"Generalised Synchronisations, Embeddings, and Approximations for Continuous Time Reservoir
Computers"*, `arXiv:2211.09515` (`CC BY 4.0`), under standard Lean axioms.

## Main declarations

- `stochasticReservoirSol`, `IsStochasticReservoirSol`, `brownianIntegrable_of_continuous`,
  `isStochasticReservoirSol_stochasticReservoirSol`, `exists_isStochasticReservoirSol`,
  `indist_stochasticReservoirSol`: global strong `L²` existence and uniqueness of the noisy
  linear reservoir SDE `dX_t = -A X_t dt + C ω(φ^t m) dt + C σ(φ^t m) dW_t`.
- `itoIntegral_det_ae_eq_wienerIntegralL2`, `duhamelKernel`, `duhamelKernelLp`,
  `isStochasticReservoirSol_duhamel_ae_eq`, `stochasticReservoirSol_duhamel_ae_eq`:
  exact stochastic Duhamel representation for continuous bounded `(ω, σ)`.

## Source correspondence (`elsarticle-template-num.tex`)

- `L993-1000` (`\label{stochastic_rs}`, Theorem 7.1): `stochasticReservoirSol`,
  `IsStochasticReservoirSol`, `exists_isStochasticReservoirSol`, `indist_stochasticReservoirSol`.
- `L1008-1035`: `itoIntegral_det_ae_eq_wienerIntegralL2`,
  `isStochasticReservoirSol_duhamel_ae_eq`, `stochasticReservoirSol_duhamel_ae_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2211_09515

/-! ### 1. Strong Existence and Uniqueness for the Noisy Linear Reservoir SDE -/

section NoisySDE

variable {Ω M : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace M] {N : ℕ}

/-- Canonical global strong `L²` solution of the noisy linear reservoir SDE
`dX_t = -A X_t dt + C ω(φ^t m) dt + C σ(φ^t m) dW_t` with initial condition `X₀`. -/
@[expose] def stochasticReservoirSol (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : IsFilteredPreBrownianReal ℱ W P) (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) (ω σ : M → ℝ) (m : M)
    (X₀ : Ω → EuclideanSpace ℝ (Fin N)) : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N) :=
  linearItoSDE ℱ (fun _ : Unit ↦ W) P (fun _ ↦ hW) (fun _ ↦ -A)
    (fun s _ ↦ (ω (φ (s : ℝ) m)) • C) (fun _ _ ↦ 0)
    (fun _ s _ ↦ (σ (φ (s : ℝ) m)) • C) X₀

/-- Definitional unfolding of `stochasticReservoirSol`. -/
theorem stochasticReservoirSol_def (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : IsFilteredPreBrownianReal ℱ W P) (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) (ω σ : M → ℝ) (m : M)
    (X₀ : Ω → EuclideanSpace ℝ (Fin N)) :
    stochasticReservoirSol ℱ W P hW A C φ ω σ m X₀ =
      linearItoSDE ℱ (fun _ : Unit ↦ W) P (fun _ ↦ hW) (fun _ ↦ -A)
        (fun s _ ↦ (ω (φ (s : ℝ) m)) • C) (fun _ _ ↦ 0)
        (fun _ s _ ↦ (σ (φ (s : ℝ) m)) • C) X₀ := rfl

/-- Strong `L²` solution predicate for the noisy linear reservoir SDE. -/
@[expose] def IsStochasticReservoirSol (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : IsFilteredPreBrownianReal ℱ W P) (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) (ω σ : M → ℝ) (m : M)
    (X₀ : Ω → EuclideanSpace ℝ (Fin N)) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) : Prop :=
  IsLinearItoSDESolution ℱ (fun _ : Unit ↦ W) P (fun _ ↦ hW) (fun _ ↦ -A)
    (fun s _ ↦ (ω (φ (s : ℝ) m)) • C) (fun _ _ ↦ 0)
    (fun _ s _ ↦ (σ (φ (s : ℝ) m)) • C) X₀ X

/-- Definitional unfolding of `IsStochasticReservoirSol`. -/
theorem isStochasticReservoirSol_def (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : IsFilteredPreBrownianReal ℱ W P) (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) (ω σ : M → ℝ) (m : M)
    (X₀ : Ω → EuclideanSpace ℝ (Fin N)) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) :
    IsStochasticReservoirSol ℱ W P hW A C φ ω σ m X₀ X =
      IsLinearItoSDESolution ℱ (fun _ : Unit ↦ W) P (fun _ ↦ hW) (fun _ ↦ -A)
        (fun s _ ↦ (ω (φ (s : ℝ) m)) • C) (fun _ _ ↦ 0)
        (fun _ s _ ↦ (σ (φ (s : ℝ) m)) • C) X₀ X := rfl

/-- Characterization of `IsStochasticReservoirSol`. -/
@[simp, grind =]
theorem isStochasticReservoirSol_iff {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredPreBrownianReal ℱ W P} {A : Matrix (Fin N) (Fin N) ℝ}
    {C : EuclideanSpace ℝ (Fin N)} {φ : Flow ℝ M} {ω σ : M → ℝ} {m : M}
    {X₀ : Ω → EuclideanSpace ℝ (Fin N)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)} :
    IsStochasticReservoirSol ℱ W P hW A C φ ω σ m X₀ X ↔
      IsLinearItoSDESolution ℱ (fun _ : Unit ↦ W) P (fun _ ↦ hW) (fun _ ↦ -A)
        (fun s _ ↦ (ω (φ (s : ℝ) m)) • C) (fun _ _ ↦ 0)
        (fun _ s _ ↦ (σ (φ (s : ℝ) m)) • C) X₀ X := Iff.rfl

/-- Every continuous deterministic time function `g : ℝ≥0 → ℝ` is `BrownianIntegrable` for any
filtration `ℱ` and finite measure `P`. -/
theorem brownianIntegrable_of_continuous {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {g : ℝ≥0 → ℝ} (hg : Continuous g) :
    BrownianIntegrable ℱ P (fun s _ ↦ g s) := by
  have hpred : IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ g s) :=
    (hg.measurable.comp ℱ.measurable_fst_predictable).stronglyMeasurable
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).image hg |>.isBounded.exists_norm_le
  have hm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ g p.1) ((timeMeasure T).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine MemLp.of_bound hm (max B 0) ?_
  have hs_ae : ∀ᵐ s ∂(timeMeasure T), s ≤ T := by
    rw [timeMeasure_def]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.2
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs_ae] with p hp
  exact (hB (g p.1) ⟨p.1, ⟨zero_le, hp⟩, rfl⟩).trans (le_max_left B 0)

private lemma brownianIntegrable_flow_coord {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) {f : M → ℝ}
    (hf : Continuous f) (m : M) (i : Fin N) :
    BrownianIntegrable ℱ P (fun s (_ : Ω) ↦ ((f (φ (s : ℝ) m)) • C).ofLp i) := by
  have hcont : Continuous fun s : ℝ≥0 ↦ f (φ (s : ℝ) m) * C.ofLp i :=
    (hf.comp ((φ.continuous continuous_id continuous_const).comp NNReal.continuous_coe)).mul
      continuous_const
  simpa only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using
    brownianIntegrable_of_continuous hcont

/-- `stochasticReservoirSol` is a strong `L²` solution of the noisy linear reservoir SDE. -/
theorem isStochasticReservoirSol_stochasticReservoirSol
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : IsFilteredPreBrownianReal ℱ W P}
    (hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {ω σ : M → ℝ} (hω_cont : Continuous ω) (hσ_cont : Continuous σ)
    (m : M) {X₀ : Ω → EuclideanSpace ℝ (Fin N)}
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P) :
    IsStochasticReservoirSol ℱ W P hW A C φ ω σ m X₀
      (stochasticReservoirSol ℱ W P hW A C φ ω σ m X₀) :=
  isLinearItoSDESolution_linearItoSDE (fun _ ↦ hW) (fun _ ↦ hW_cont)
    measurable_const (fun _ i j ↦ ⟨|-A i j|, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩)
    (brownianIntegrable_flow_coord C φ hω_cont m)
    (fun _ ↦ measurable_const) (fun _ _ i j ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩)
    (fun _ ↦ brownianIntegrable_flow_coord C φ hσ_cont m) hX₀_meas hX₀_lp

/-- **Strong existence and pathwise uniqueness (`L999`)**: for continuous `ω, σ`, any `m ∈ M`,
and any `ℱ 0`-measurable `L²` initial state `X₀`, the noisy linear reservoir SDE admits a unique
strong `L²` solution up to indistinguishability. -/
theorem exists_isStochasticReservoirSol
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : IsFilteredPreBrownianReal ℱ W P}
    (hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {ω σ : M → ℝ} (hω_cont : Continuous ω) (hσ_cont : Continuous σ)
    (m : M) {X₀ : Ω → EuclideanSpace ℝ (Fin N)}
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N),
      IsStochasticReservoirSol ℱ W P hW A C φ ω σ m X₀ X ∧
        ∀ (X₀' : Ω → EuclideanSpace ℝ (Fin N)) (X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)),
          X₀' =ᵐ[P] X₀ → IsStochasticReservoirSol ℱ W P hW A C φ ω σ m X₀' X' →
            X' ≡ᵐ[P] X :=
  exists_isLinearItoSDESolution (fun _ ↦ hW) (fun _ ↦ hW_cont)
    measurable_const (fun _ i j ↦ ⟨|-A i j|, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩)
    (brownianIntegrable_flow_coord C φ hω_cont m)
    (fun _ ↦ measurable_const) (fun _ _ i j ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩)
    (fun _ ↦ brownianIntegrable_flow_coord C φ hσ_cont m) hX₀_meas hX₀_lp

/-- Any strong `L²` solution `X'` with initial state `X₀' =ᵐ[P] X₀` is indistinguishable from
`stochasticReservoirSol`. -/
theorem indist_stochasticReservoirSol
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : IsFilteredPreBrownianReal ℱ W P}
    (hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {ω σ : M → ℝ} (hω_cont : Continuous ω) (hσ_cont : Continuous σ)
    (m : M) {X₀ X₀' : Ω → EuclideanSpace ℝ (Fin N)}
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P)
    (hX₀' : X₀' =ᵐ[P] X₀) {X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)}
    (hX' : IsStochasticReservoirSol ℱ W P hW A C φ ω σ m X₀' X') :
    X' ≡ᵐ[P] stochasticReservoirSol ℱ W P hW A C φ ω σ m X₀ :=
  indist_linearItoSDE_of_isLinearItoSDESolution (fun _ ↦ hW) (fun _ ↦ hW_cont)
    measurable_const (fun _ i j ↦ ⟨|-A i j|, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩)
    (brownianIntegrable_flow_coord C φ hω_cont m)
    (fun _ ↦ measurable_const) (fun _ _ i j ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩)
    (fun _ ↦ brownianIntegrable_flow_coord C φ hσ_cont m) hX₀_meas hX₀_lp hX₀' hX'

end NoisySDE

/-! ### 2. Deterministic Itô–Wiener Bridge and Stochastic Duhamel Formula -/

section StochasticDuhamel

private lemma tau_equidistant_end_nn (T : ℝ≥0) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ≥0) * T / (m + 1) = T := by
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  ext
  simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one,
    Nat.cast_add, Nat.cast_one]
  exact mul_div_cancel_left₀ (T : ℝ) hm

private lemma tendsto_leftStep_Lp_of_continuous {T : ℝ≥0} (hT : 0 < T)
    {g : ℝ≥0 → ℝ} (hg : Continuous g) :
    Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1),
      indicatorConstLp (μ := timeMeasure T) 2
        (s := Ioc ((k : ℝ≥0) * T / (m + 1)) (((k + 1 : ℕ) : ℝ≥0) * T / (m + 1)))
        measurableSet_Ioc (measure_ne_top _ _)
        (g ((k : ℝ≥0) * T / (m + 1))))
      atTop (𝓝 ((IsPreBrownianReal.memLp_continuous_timeMeasure T hg).toLp g)) := by
  let gLp : Lp ℝ 2 (timeMeasure T) :=
    (IsPreBrownianReal.memLp_continuous_timeMeasure T hg).toLp g
  let τ : ℕ → ℕ → ℝ≥0 := fun m k ↦ (k : ℝ≥0) * T / (m + 1)
  let hstep_Lp : ℕ → Lp ℝ 2 (timeMeasure T) := fun m ↦
    ∑ k ∈ Finset.range (m + 1),
      indicatorConstLp 2 (s := Ioc (τ m k) (τ m (k + 1)))
        measurableSet_Ioc (measure_ne_top _ _) (g (τ m k))
  change Tendsto hstep_Lp atTop (𝓝 gLp)
  have hgR_uc : UniformContinuousOn (fun r : ℝ ↦ g r.toNNReal) (Icc 0 (T : ℝ)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (hg.comp continuous_real_toNNReal).continuousOn
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / (2 * Real.sqrt T)
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hη_pos : 0 < η := div_pos hε (by positivity)
  rw [Metric.uniformContinuousOn_iff] at hgR_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := hgR_uc η hη_pos
  obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / δ)
  filter_upwards [eventually_ge_atTop N] with m hm
  let M : ℕ := m + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  have hmesh : (T : ℝ) / M < δ := by
    rw [div_lt_iff₀ hM_pos]
    have h1 : (T : ℝ) < N * δ := (div_lt_iff₀ hδ_pos).mp hN
    have h2 : (N : ℝ) ≤ M := by exact_mod_cast (hm.trans (Nat.le_succ m))
    exact h1.trans_le (by nlinarith)
  have hτ_mono : Monotone (τ m) := fun i j hij ↦ by dsimp only [τ]; gcongr
  have hτ0 : τ m 0 = 0 := by simp [τ]
  have hτM : τ m M = T := tau_equidistant_end_nn T m
  have hcoe_step : ⇑(hstep_Lp m) =ᵐ[timeMeasure T]
      fun s ↦ ∑ k ∈ Finset.range M,
        (Ioc (τ m k) (τ m (k + 1))).indicator (fun _ ↦ g (τ m k)) s := by
    have hcoe := Lp.coeFn_finsetSum (s := Finset.range M) (fun k ↦
      indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc (τ m k) (τ m (k + 1)))
        measurableSet_Ioc (measure_ne_top _ _) (g (τ m k)))
    have ht : ∀ᶠ s in ae (timeMeasure T), ∀ k ∈ Finset.range M,
        indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc (τ m k) (τ m (k + 1)))
          measurableSet_Ioc (measure_ne_top _ _) (g (τ m k)) s =
          (Ioc (τ m k) (τ m (k + 1))).indicator (fun _ ↦ g (τ m k)) s :=
      eventually_all_finset (Finset.range M) |>.mpr fun k _ ↦ indicatorConstLp_coeFn
    filter_upwards [hcoe, ht] with s hs1 hs2
    rw [hs1, Finset.sum_apply, Finset.sum_congr rfl hs2]
  have hae_Ioc : ∀ᵐ s ∂timeMeasure T, s ∈ Ioc 0 T := by
    rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
  have hae_sq : ∀ᵐ s ∂timeMeasure T,
      ⟪(hstep_Lp m - gLp : Lp ℝ 2 (timeMeasure T)) s,
        (hstep_Lp m - gLp : Lp ℝ 2 (timeMeasure T)) s⟫_ℝ ≤ η ^ 2 := by
    filter_upwards [Lp.coeFn_sub (hstep_Lp m) gLp, hcoe_step,
      (IsPreBrownianReal.memLp_continuous_timeMeasure T hg).coeFn_toLp, hae_Ioc]
      with s hsub hs_step hs_g hs_mem
    rw [RCLike.inner_apply, conj_trivial, ← sq, hsub, Pi.sub_apply, hs_step, hs_g]
    have hs_mem' : s ∈ Ioc (τ m 0) (τ m M) := by rwa [hτ0, hτM]
    obtain ⟨k, hkM, hsk⟩ := TauCeti.exists_lt_mem_Ioc_of_mem_Ioc hs_mem'
    have hsh : (∑ j ∈ Finset.range M,
        (Ioc (τ m j) (τ m (j + 1))).indicator (fun _ ↦ g (τ m j)) s) = g (τ m k) := by
      simpa only [simpleHolding_def] using
        simpleHolding_of_mem_Ioc (Ω := Unit) (a := fun j _ ↦ g (τ m j))
          (hτ_mono.monotoneOn _) hkM hsk ()
    rw [hsh]
    have hs_Icc : (s : ℝ) ∈ Icc 0 (T : ℝ) := ⟨s.coe_nonneg, by exact_mod_cast hs_mem.2⟩
    have hτk_Icc : (τ m k : ℝ) ∈ Icc 0 (T : ℝ) :=
      ⟨(τ m k).coe_nonneg, by
        rw [← hτM]; exact_mod_cast hτ_mono (hkM.le.trans (Nat.le_refl M))⟩
    have hdist_ks : dist (τ m k : ℝ) (s : ℝ) < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr (by exact_mod_cast hsk.1))]
      have hstep_len : (τ m (k + 1) : ℝ) - (τ m k : ℝ) = (T : ℝ) / M := by
        simp only [τ, M, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add,
          NNReal.coe_one, Nat.cast_add, Nat.cast_one]
        ring
      have hle_k1 : (s : ℝ) ≤ τ m (k + 1) := by exact_mod_cast hsk.2
      linarith
    have hlt_η : |g (τ m k) - g s| < η := by
      simpa only [Real.dist_eq, Real.toNNReal_coe] using hδ _ hτk_Icc _ hs_Icc hdist_ks
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hlt_η.le 2
  rw [dist_eq_norm]
  have hsq_le : ‖hstep_Lp m - gLp‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc ∫ s, ⟪(hstep_Lp m - gLp) s, (hstep_Lp m - gLp) s⟫_ℝ ∂timeMeasure T
      _ ≤ ∫ _, η ^ 2 ∂timeMeasure T :=
        integral_mono_ae (L2.integrable_inner _ _) (integrable_const _) hae_sq
      _ = (T : ℝ) * η ^ 2 := by
        rw [integral_const, smul_eq_mul, measureReal_def, timeMeasure_univ, ENNReal.coe_toReal]
      _ = (ε / 2) ^ 2 := by
        dsimp only [η]
        rw [div_pow, mul_pow, Real.sq_sqrt T.coe_nonneg]
        field_simp
  have hnorm_le : ‖hstep_Lp m - gLp‖ ≤ ε / 2 := by
    have h1 := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
  linarith

/-- **Deterministic Itô–Wiener bridge**: for every continuous deterministic function
`g : ℝ≥0 → ℝ`, the Brownian Itô integral `hW.itoIntegral (fun s _ ↦ g s) t` agrees `P`-almost
everywhere with the Paley–Wiener–Zygmund integral `hW.toIsPreBrownianReal.wienerIntegralL2 t`. -/
theorem itoIntegral_det_ae_eq_wienerIntegralL2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {g : ℝ≥0 → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    hW.itoIntegral (fun s _ ↦ g s) t =ᵐ[P]
      hW.toIsPreBrownianReal.wienerIntegralL2 t
        ((IsPreBrownianReal.memLp_continuous_timeMeasure t hg).toLp g) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hbi : BrownianIntegrable ℱ P (fun s _ ↦ g s) := brownianIntegrable_of_continuous hg
  let gLp : Lp ℝ 2 (timeMeasure t) :=
    (IsPreBrownianReal.memLp_continuous_timeMeasure t hg).toLp g
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · refine (hW.itoIntegral_zero_ae_eq hc hbi).trans ?_
    rw [hW.toIsPreBrownianReal.wienerIntegralL2_zero]
    exact (Lp.coeFn_zero ℝ 2 P).symm
  let τ : ℕ → ℕ → ℝ≥0 := fun m k ↦ (k : ℝ≥0) * t / (m + 1)
  let a : ℕ → ℕ → Ω → ℝ := fun m k _ ↦ g (τ m k)
  let stepLp : ℕ → Lp ℝ 2 (timeMeasure t) := fun m ↦
    ∑ k ∈ Finset.range (m + 1),
      indicatorConstLp 2 (s := Ioc (τ m k) (τ m (k + 1)))
        measurableSet_Ioc (measure_ne_top _ _) (g (τ m k))
  have hτ (m : ℕ) : MonotoneOn (τ m) (Set.Iic (m + 1)) := fun i _ j _ hij ↦ by
    dsimp only [τ]; gcongr
  have ha (m k : ℕ) (_ : k < m + 1) : StronglyMeasurable[ℱ (τ m k)] (a m k) :=
    stronglyMeasurable_const
  have ha₂ (m k : ℕ) (_ : k < m + 1) : MemLp (a m k) 2 P := memLp_const _
  have hstep_tend : Tendsto stepLp atTop (𝓝 gLp) := tendsto_leftStep_Lp_of_continuous ht hg
  have hwiener_tend :
      Tendsto (fun m ↦ hW.toIsPreBrownianReal.wienerIntegralL2 t (stepLp m))
        atTop (𝓝 (hW.toIsPreBrownianReal.wienerIntegralL2 t gLp)) :=
    (hW.toIsPreBrownianReal.wienerIntegralL2 t).continuous.tendsto gLp |>.comp hstep_tend
  have hgains_ae (m : ℕ) :
      ⇑(hW.toIsPreBrownianReal.wienerIntegralL2 t (stepLp m)) =ᵐ[P]
        simpleGains (τ m) (m + 1) (a m) W t := by
    have hmap : hW.toIsPreBrownianReal.wienerIntegralL2 t (stepLp m) =
        ∑ k ∈ Finset.range (m + 1), g (τ m k) •
          (hW.toIsPreBrownianReal.toL2 (min (τ m (k + 1)) t) -
            hW.toIsPreBrownianReal.toL2 (min (τ m k) t)) := by
      simp only [stepLp, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact hW.toIsPreBrownianReal.wienerIntegralL2_indicatorConstLp_Ioc_of_le t
        (by dsimp only [τ]; gcongr; exact Nat.le_succ k) (g (τ m k))
    rw [hmap]
    have hcoe := Lp.coeFn_finsetSum (s := Finset.range (m + 1)) (fun k ↦
      g (τ m k) • (hW.toIsPreBrownianReal.toL2 (min (τ m (k + 1)) t) -
        hW.toIsPreBrownianReal.toL2 (min (τ m k) t)))
    have ht_all : ∀ᶠ ω in ae P, ∀ k ∈ Finset.range (m + 1),
        (g (τ m k) • (hW.toIsPreBrownianReal.toL2 (min (τ m (k + 1)) t) -
          hW.toIsPreBrownianReal.toL2 (min (τ m k) t)) : Lp ℝ 2 P) ω =
          g (τ m k) * (W (min (τ m (k + 1)) t) ω - W (min (τ m k) t) ω) := by
      refine eventually_all_finset (Finset.range (m + 1)) |>.mpr fun k _ ↦ ?_
      filter_upwards [Lp.coeFn_smul (g (τ m k))
          (hW.toIsPreBrownianReal.toL2 (min (τ m (k + 1)) t) -
            hW.toIsPreBrownianReal.toL2 (min (τ m k) t)),
        Lp.coeFn_sub (hW.toIsPreBrownianReal.toL2 (min (τ m (k + 1)) t))
          (hW.toIsPreBrownianReal.toL2 (min (τ m k) t)),
        hW.toIsPreBrownianReal.coeFn_toL2 (min (τ m (k + 1)) t),
        hW.toIsPreBrownianReal.coeFn_toL2 (min (τ m k) t)] with ω h1 h2 h3 h4
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3, h4]
    filter_upwards [hcoe, ht_all] with ω hs1 hs2
    rw [hs1, Finset.sum_apply, Finset.sum_congr rfl hs2, simpleGains_def]
  have hstep_ae (m : ℕ) :
      (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (m + 1) (a m) p.1 p.2 - g p.1) =ᵐ[
        (timeMeasure t).prod P] (fun p ↦ (⇑(stepLp m - gLp)) p.1) := by
    have hcoe_step : ⇑(stepLp m) =ᵐ[timeMeasure t]
        fun s ↦ ∑ k ∈ Finset.range (m + 1),
          (Ioc (τ m k) (τ m (k + 1))).indicator (fun _ ↦ g (τ m k)) s := by
      have hcoe := Lp.coeFn_finsetSum (s := Finset.range (m + 1)) (fun k ↦
        indicatorConstLp (μ := timeMeasure t) 2 (s := Ioc (τ m k) (τ m (k + 1)))
          measurableSet_Ioc (measure_ne_top _ _) (g (τ m k)))
      have ht_all := eventually_all_finset (Finset.range (m + 1)) |>.mpr fun k _ ↦
        indicatorConstLp_coeFn (μ := timeMeasure t) (p := 2)
          (s := Ioc (τ m k) (τ m (k + 1))) (hs := measurableSet_Ioc)
          (hμs := measure_ne_top _ _) (c := g (τ m k))
      filter_upwards [hcoe, ht_all] with s hs1 hs2
      rw [hs1, Finset.sum_apply, Finset.sum_congr rfl hs2]
    have htime : (fun s : ℝ≥0 ↦ ∑ k ∈ Finset.range (m + 1),
        (Ioc (τ m k) (τ m (k + 1))).indicator (fun _ ↦ g (τ m k)) s - g s) =ᵐ[timeMeasure t]
        ⇑(stepLp m - gLp) := by
      filter_upwards [hcoe_step, (IsPreBrownianReal.memLp_continuous_timeMeasure t hg).coeFn_toLp,
        Lp.coeFn_sub (stepLp m) gLp] with s hs1 hs2 hsub
      rw [hsub, Pi.sub_apply, hs1, hs2]
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually htime] with p hp
    simpa only [simpleHolding_def, a] using hp
  have herr_hold : Tendsto (fun m ↦ eLpNorm
      (fun p ↦ simpleHolding (τ m) (m + 1) (a m) p.1 p.2 - g p.1) 2
        ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    have heq (m : ℕ) : eLpNorm
        (fun p ↦ simpleHolding (τ m) (m + 1) (a m) p.1 p.2 - g p.1) 2
          ((timeMeasure t).prod P) = ENNReal.ofReal ‖stepLp m - gLp‖ := by
      rw [eLpNorm_congr_ae (hstep_ae m)]
      have hcomp := eLpNorm_comp_measurePreserving (p := 2)
        (Lp.stronglyMeasurable (stepLp m - gLp)).aestronglyMeasurable
        (measurePreserving_fst (μ := timeMeasure t) (ν := P))
      change eLpNorm (fun p : ℝ≥0 × Ω ↦ (⇑(stepLp m - gLp)) p.1) 2
        ((timeMeasure t).prod P) = _
      have hfun : (fun p : ℝ≥0 × Ω ↦ (⇑(stepLp m - gLp)) p.1) =
          ⇑(stepLp m - gLp) ∘ Prod.fst := rfl
      rw [hfun, hcomp, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    simp_rw [heq, ← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_iff_norm_sub_tendsto_zero.mp hstep_tend)
  have hito_tend_eLp :
      Tendsto (fun m ↦ eLpNorm
        (simpleGains (τ m) (m + 1) (a m) W t - hW.itoIntegral (fun s _ ↦ g s) t) 2 P)
        atTop (𝓝 0) :=
    (hW.isBrownianItoIntegral_itoIntegral hc hbi).tendsto_simpleGains t
      (fun m ↦ m + 1) τ a hτ ha ha₂ herr_hold
  have hito_lp_tend :
      Tendsto (fun m ↦ hW.toIsPreBrownianReal.wienerIntegralL2 t (stepLp m))
        atTop (𝓝 ((hW.memLp_itoIntegral hc hbi t).toLp (hW.itoIntegral (fun s _ ↦ g s) t))) := by
    let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
    have hseq_eq (m : ℕ) : hW.toIsPreBrownianReal.wienerIntegralL2 t (stepLp m) =
        (hW.memLp_simpleGains (hτ m) (ha m) (ha₂ m) t).toLp
          (simpleGains (τ m) (m + 1) (a m) W t) := by
      apply Lp.ext
      filter_upwards [hgains_ae m,
        (hW.memLp_simpleGains (hτ m) (ha m) (ha₂ m) t).coeFn_toLp] with ω h1 h2
      exact h1.trans h2.symm
    simp_rw [hseq_eq]
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun m ↦ simpleGains (τ m) (m + 1) (a m) W t)
      (fun m ↦ hW.memLp_simpleGains (hτ m) (ha m) (ha₂ m) t)
      (hW.itoIntegral (fun s _ ↦ g s) t) (hW.memLp_itoIntegral hc hbi t)).mpr hito_tend_eLp
  have huniq : (hW.memLp_itoIntegral hc hbi t).toLp (hW.itoIntegral (fun s _ ↦ g s) t) =
      hW.toIsPreBrownianReal.wienerIntegralL2 t gLp :=
    tendsto_nhds_unique hito_lp_tend hwiener_tend
  have heq_fn :
      ⇑((hW.memLp_itoIntegral hc hbi t).toLp (hW.itoIntegral (fun s _ ↦ g s) t)) =
        ⇑(hW.toIsPreBrownianReal.wienerIntegralL2 t gLp) := by
    rw [huniq]
  filter_upwards [(hW.memLp_itoIntegral hc hbi t).coeFn_toLp] with ω h1
  rw [← h1, heq_fn]

/-- Duhamel stochastic convolution kernel
`s ↦ σ(φ^s m) * (e^{(s - t) A} C)_i` on `[0, t]`. -/
@[expose] def duhamelKernel {M : Type*} [TopologicalSpace M] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M)
    (σ : M → ℝ) (m : M) (t : ℝ≥0) (i : Fin N) (s : ℝ≥0) : ℝ :=
  σ (φ (s : ℝ) m) *
    ((NormedSpace.exp (((s : ℝ) - (t : ℝ)) • A)).toEuclideanLin C).ofLp i

/-- Definitional unfolding of `duhamelKernel`. -/
theorem duhamelKernel_def {M : Type*} [TopologicalSpace M] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M)
    (σ : M → ℝ) (m : M) (t : ℝ≥0) (i : Fin N) (s : ℝ≥0) :
    duhamelKernel A C φ σ m t i s =
      σ (φ (s : ℝ) m) *
        ((NormedSpace.exp (((s : ℝ) - (t : ℝ)) • A)).toEuclideanLin C).ofLp i := rfl

private lemma continuous_duhamelKernel {M : Type*} [TopologicalSpace M] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {σ : M → ℝ} (hσ : Continuous σ) (m : M) (t : ℝ≥0) (i : Fin N) :
    Continuous (duhamelKernel A C φ σ m t i) := by
  have h1 : Continuous fun s : ℝ≥0 ↦ σ (φ (s : ℝ) m) :=
    hσ.comp ((φ.continuous continuous_id continuous_const).comp NNReal.continuous_coe)
  have h2 : Continuous fun s : ℝ≥0 ↦
      ((NormedSpace.exp (((s : ℝ) - (t : ℝ)) • A)).toEuclideanLin C).ofLp i := by
    have hexp : Continuous fun s : ℝ ↦
        (NormedSpace.exp ((s - (t : ℝ)) • A)).toEuclideanLin C := by
      have hm : Continuous fun s : ℝ ↦
          Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((s - (t : ℝ)) • A)) := by
        let : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
        exact Matrix.continuous_toEuclideanCLM.comp
          ((differentiable_exp_smul_const ℝ A).continuous.comp
            (continuous_id.sub continuous_const))
      simpa only [Matrix.toEuclideanCLM_apply] using hm.clm_apply continuous_const
    exact ((continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : Fin N ↦ ℝ)).comp
      (hexp.comp NNReal.continuous_coe)
  exact h1.mul h2

/-- `Lp ℝ 2 (timeMeasure t)` class of `duhamelKernel A C φ σ m t i`. -/
def duhamelKernelLp {M : Type*} [TopologicalSpace M] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {σ : M → ℝ} (hσ : Continuous σ) (m : M)
    (t : ℝ≥0) (i : Fin N) : Lp ℝ 2 (timeMeasure t) :=
  (IsPreBrownianReal.memLp_continuous_timeMeasure t
    (continuous_duhamelKernel A C φ hσ m t i)).toLp
    (duhamelKernel A C φ σ m t i)

/-- Almost-everywhere representative of `duhamelKernelLp`. -/
theorem duhamelKernelLp_coeFn {M : Type*} [TopologicalSpace M] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {σ : M → ℝ} (hσ : Continuous σ) (m : M)
    (t : ℝ≥0) (i : Fin N) :
    ⇑(duhamelKernelLp A C φ hσ m t i) =ᵐ[timeMeasure t]
      duhamelKernel A C φ σ m t i :=
  (IsPreBrownianReal.memLp_continuous_timeMeasure t
    (continuous_duhamelKernel A C φ hσ m t i)).coeFn_toLp

private lemma tendsto_leftRiemannSum_normed' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      ((t : ℝ) / ((n : ℝ) + 1)) • f ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 (∫ u in (0 : ℝ)..(t : ℝ), f u)) := by
  rcases eq_or_ne t 0 with rfl | ht_ne
  · simp
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht_ne)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn) (ε / (2 * (t : ℝ)))
    (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)
  have hstep (k : ℕ) : a (k + 1) - a k = (t : ℝ) / ((n : ℝ) + 1) := by
    simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have hstep_lt : (t : ℝ) / ((n : ℝ) + 1) < δ := (div_lt_iff₀ hn1).mpr <| by
    have h1 : (t : ℝ) / δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast hn.trans (Nat.le_succ n))
    linarith [(div_lt_iff₀ hδ_pos).mp h1]
  have hint_split : ∫ u in (0 : ℝ)..(t : ℝ), f u =
      ∑ k ∈ Finset.range (n + 1), ∫ u in a k..a (k + 1), f u := by
    rw [show (0 : ℝ) = a 0 by simp [a],
      show (t : ℝ) = a (n + 1) by simp only [a, Nat.cast_add, Nat.cast_one]; field_simp]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
      hf.intervalIntegrable _ _).symm
  have hsum_int : ∑ k ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) • f (a k) =
      ∑ k ∈ Finset.range (n + 1), ∫ _ in a k..a (k + 1), f (a k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const, hstep k]
  rw [dist_eq_norm, hsum_int, hint_split, ← Finset.sum_sub_distrib]
  have hcell (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      ‖(∫ _ in a k..a (k + 1), f (a k)) - ∫ u in a k..a (k + 1), f u‖ ≤
        ((t : ℝ) / ((n : ℝ) + 1)) * (ε / (2 * (t : ℝ))) := by
    rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
    have hle_ak : a k ≤ a (k + 1) :=
      by linarith [hstep k, show 0 ≤ (t : ℝ) / ((n : ℝ) + 1) by positivity]
    have hk_lt : k < n + 1 := Finset.mem_range.mp hk
    have hbd : ∀ u ∈ uIoc (a k) (a (k + 1)),
        ‖f (a k) - f u‖ ≤ ε / (2 * (t : ℝ)) := fun u hu ↦ by
      rw [uIoc_of_le hle_ak] at hu
      have hak_mem : a k ∈ Icc (0 : ℝ) t := ⟨by dsimp [a]; positivity,
        (div_le_iff₀ hn1).mpr
          (by nlinarith [show (k : ℝ) ≤ n + 1 by exact_mod_cast hk_lt.le])⟩
      have hu_mem : u ∈ Icc (0 : ℝ) t := ⟨hak_mem.1.trans hu.1.le, hu.2.trans <|
        (div_le_iff₀ hn1).mpr
          (by nlinarith [show ((k + 1 : ℕ) : ℝ) ≤ n + 1 by exact_mod_cast hk_lt])⟩
      have hdist : dist (a k) u < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.1.le)]
        linarith [sub_le_sub_right hu.2 (a k), hstep k, hstep_lt]
      rw [← dist_eq_norm]; exact (hδ (a k) hak_mem u hu_mem hdist).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rwa [abs_of_nonneg (sub_nonneg.mpr hle_ak), hstep k, mul_comm] at hnorm
  refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum hcell).trans_lt ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [show ((n : ℝ) + 1) * ((t : ℝ) / ((n : ℝ) + 1) * (ε / (2 * (t : ℝ)))) = ε / 2 by
    field_simp]
  exact half_lt_self hε

private lemma lp_coeFn_finsetSum_smul' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → Lp ℝ 2 μ) :
    ⇑(∑ i ∈ s, c i • f i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, c i * ⇑(f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx; simpa using hx
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (c a • f a) (∑ i ∈ s, c i • f i),
      Lp.coeFn_smul (c a) (f a), ih] with x hadd hsmul hih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hsmul, Pi.smul_apply,
      smul_eq_mul, hih]

private lemma intervalIntegral_lp_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (t : ℝ≥0) {F : ℝ → Lp ℝ 2 P} (hF : Continuous F)
    {M : ℝ≥0 → Ω → ℝ} (hM_cont : ∀ᵐ ω ∂P, Continuous fun s ↦ M s ω)
    (hFM : ∀ u : ℝ≥0, u ≤ t → ⇑(F (u : ℝ)) =ᵐ[P] M u) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    ⇑(∫ u in (0 : ℝ)..(t : ℝ), ψ u • F u) =ᵐ[P]
      fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), ψ u * M u.toNNReal ω := by
  let w (n : ℕ) : ℝ := (t : ℝ) / ((n : ℝ) + 1)
  let pt (n k : ℕ) : ℝ := (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)
  have hlim_L2 : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1),
      (w n * ψ (pt n k)) • F (pt n k)) atTop
      (𝓝 (∫ u in (0 : ℝ)..(t : ℝ), ψ u • F u)) := by
    have hcont_L2 : Continuous fun u : ℝ ↦ ψ u • F u := hψ.smul hF
    simpa only [w, pt, smul_smul] using tendsto_leftRiemannSum_normed' hcont_L2 t
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hlim_L2).exists_seq_tendsto_ae
  have hpt_nn (n k : ℕ) : ((pt n k).toNNReal : ℝ) = pt n k :=
    Real.coe_toNNReal _ (by dsimp only [pt]; positivity)
  have hpt_le (n k : ℕ) (hk : k ∈ Finset.range (n + 1)) : (pt n k).toNNReal ≤ t := by
    rw [Real.toNNReal_le_iff_le_coe]
    dsimp only [pt]
    have hkn : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (Finset.mem_range.mp hk).le
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hn1]
    exact (mul_le_mul_of_nonneg_right hkn t.coe_nonneg).trans_eq (mul_comm _ _)
  have hcoe_n (n : ℕ) : ⇑(∑ k ∈ Finset.range (n + 1), (w n * ψ (pt n k)) • F (pt n k)) =ᵐ[P]
      fun ω ↦ ∑ k ∈ Finset.range (n + 1),
        w n * (ψ (pt n k) * M (pt n k).toNNReal ω) := by
    have h_ae : ∀ᶠ ω in ae P, ∀ k ∈ Finset.range (n + 1),
        ⇑(F (pt n k)) ω = M (pt n k).toNNReal ω := by
      refine (eventually_all_finset (Finset.range (n + 1))).mpr fun k hk ↦ ?_
      have h := hFM (pt n k).toNNReal (hpt_le n k hk)
      rwa [hpt_nn n k] at h
    filter_upwards [lp_coeFn_finsetSum_smul' (Finset.range (n + 1)) (fun k ↦ w n * ψ (pt n k))
      (fun k ↦ F (pt n k)), h_ae] with ω hs hk
    rw [hs]
    refine Finset.sum_congr rfl fun k hmem ↦ ?_
    rw [hk k hmem, mul_assoc]
  filter_upwards [hM_cont, hφ_ae, ae_all_iff.mpr hcoe_n] with ω hcont hω_L2 hω_coe
  have hcont_f : Continuous fun u : ℝ ↦ ψ u * M u.toNNReal ω :=
    hψ.mul (hcont.comp continuous_real_toNNReal)
  have hpath := (tendsto_leftRiemannSum_normed' hcont_f t).comp hφ_mono.tendsto_atTop
  exact tendsto_nhds_unique (by simpa only [w, pt, hω_coe] using hω_L2)
    (by simpa only [Function.comp_def, smul_eq_mul] using hpath)

private lemma memLp_indicator_continuous_timeMeasure (T u : ℝ≥0) {g : ℝ≥0 → ℝ}
    (hg : Continuous g) :
    MemLp ((Ioc 0 u).indicator g) 2 (timeMeasure T) :=
  (IsPreBrownianReal.memLp_continuous_timeMeasure T hg).indicator
    measurableSet_Ioc.nullMeasurableSet

private noncomputable def truncKernelLp (t : ℝ≥0) {g : ℝ≥0 → ℝ} (hg : Continuous g)
    (u : ℝ≥0) : Lp ℝ 2 (timeMeasure t) :=
  (memLp_indicator_continuous_timeMeasure t u hg).toLp ((Ioc 0 u).indicator g)

private lemma truncKernelLp_coeFn (t : ℝ≥0) {g : ℝ≥0 → ℝ} (hg : Continuous g) (u : ℝ≥0) :
    ⇑(truncKernelLp t hg u) =ᵐ[timeMeasure t] (Ioc 0 u).indicator g :=
  (memLp_indicator_continuous_timeMeasure t u hg).coeFn_toLp

private lemma continuous_truncKernelLp (t : ℝ≥0) {g : ℝ≥0 → ℝ} (hg : Continuous g) :
    Continuous (fun u : ℝ ↦ truncKernelLp t hg u.toNNReal) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).image hg |>.isBounded.exists_norm_le
  let B' : ℝ := max B 0
  have hB'_nn : 0 ≤ B' := le_max_right B 0
  have hB_le : ∀ s ∈ Set.Ioc (0 : ℝ≥0) t, |g s| ≤ B' := fun s hs ↦
    (hB (g s) ⟨s, Ioc_subset_Icc_self hs, rfl⟩).trans (le_max_left B 0)
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε ^ 2 / (2 * (B' ^ 2 + 1))
  have hδ_pos : 0 < δ := by positivity
  filter_upwards [Metric.ball_mem_nhds u₀ hδ_pos] with u hu
  rw [Metric.mem_ball, Real.dist_eq] at hu
  have hu_nn : |(u.toNNReal : ℝ) - (u₀.toNNReal : ℝ)| < δ := by
    simpa only [Real.coe_toNNReal'] using
      (abs_max_sub_max_le_abs u u₀ 0).trans_lt hu
  let a : ℝ≥0 := min u.toNNReal u₀.toNNReal
  let b : ℝ≥0 := max u.toNNReal u₀.toNNReal
  have hab : a ≤ b := min_le_max
  have hdiff_sub : ∀ s : ℝ≥0,
      ((Ioc 0 u.toNNReal).indicator g s - (Ioc 0 u₀.toNNReal).indicator g s) ^ 2 ≤
        (Ioc a b).indicator (fun s ↦ (g s) ^ 2) s := fun s ↦ by
    by_cases hs_mem : s ∈ Ioc a b
    · rw [Set.indicator_of_mem hs_mem]
      rcases le_total u.toNNReal u₀.toNNReal with hle | hle
      · have hnot : s ∉ Ioc 0 u.toNNReal := fun h ↦
          hs_mem.1.not_ge (h.2.trans (min_eq_left hle ▸ le_rfl))
        have hmem : s ∈ Ioc 0 u₀.toNNReal :=
          ⟨(zero_le : (0 : ℝ≥0) ≤ a).trans_lt hs_mem.1,
            hs_mem.2.trans (max_eq_right hle ▸ le_rfl)⟩
        simp [hnot, hmem]
      · have hnot : s ∉ Ioc 0 u₀.toNNReal := fun h ↦
          hs_mem.1.not_ge (h.2.trans (min_eq_right hle ▸ le_rfl))
        have hmem : s ∈ Ioc 0 u.toNNReal :=
          ⟨(zero_le : (0 : ℝ≥0) ≤ a).trans_lt hs_mem.1,
            hs_mem.2.trans (max_eq_left hle ▸ le_rfl)⟩
        simp [hnot, hmem]
    · have hzero : (Ioc 0 u.toNNReal).indicator g s =
          (Ioc 0 u₀.toNNReal).indicator g s := by
        by_cases h0 : 0 < s
        · have hs1 : s ≤ u.toNNReal ↔ s ≤ u₀.toNNReal := by
            constructor <;> intro hs
            · by_contra hgt
              exact hs_mem ⟨(min_le_right _ _).trans_lt (lt_of_not_ge hgt),
                hs.trans (le_max_left _ _)⟩
            · by_contra hgt
              exact hs_mem ⟨(min_le_left _ _).trans_lt (lt_of_not_ge hgt),
                hs.trans (le_max_right _ _)⟩
          by_cases h1 : s ≤ u.toNNReal
          · simp [Set.mem_Ioc, h0, h1, hs1.mp h1]
          · simp [Set.mem_Ioc, h0, h1, mt hs1.mpr h1]
        · have hs1 : s ∉ Ioc 0 u.toNNReal := fun h ↦ h0 h.1
          have hs2 : s ∉ Ioc 0 u₀.toNNReal := fun h ↦ h0 h.1
          simp [hs1, hs2]
      rw [hzero, sub_self, sq, mul_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  have hhae : ∀ᵐ s ∂timeMeasure t,
      ⟪(truncKernelLp t hg u.toNNReal - truncKernelLp t hg u₀.toNNReal) s,
        (truncKernelLp t hg u.toNNReal - truncKernelLp t hg u₀.toNNReal) s⟫_ℝ ≤
        (Ioc a b).indicator (fun _ ↦ B' ^ 2) s := by
    have ht_mem : ∀ᵐ s ∂timeMeasure t, s ∈ Ioc 0 t := by
      rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [Lp.coeFn_sub (truncKernelLp t hg u.toNNReal) (truncKernelLp t hg u₀.toNNReal),
      truncKernelLp_coeFn t hg u.toNNReal, truncKernelLp_coeFn t hg u₀.toNNReal, ht_mem]
      with s hsub h1 h2 hs_t
    rw [RCLike.inner_apply, conj_trivial, ← sq, hsub, Pi.sub_apply, h1, h2]
    refine (hdiff_sub s).trans ?_
    by_cases hs_ab : s ∈ Ioc a b
    · rw [Set.indicator_of_mem hs_ab, Set.indicator_of_mem hs_ab, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB_le s hs_t) 2
    · simp [hs_ab]
  have hsq_lt : ‖truncKernelLp t hg u.toNNReal - truncKernelLp t hg u₀.toNNReal‖ ^ 2 < ε ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hreal_le : (timeMeasure t).real (Ioc a b) ≤ |(u.toNNReal : ℝ) - (u₀.toNNReal : ℝ)| := by
      rw [measureReal_def, timeMeasure_Ioc, ENNReal.toReal_ofReal']
      have hdiff : ((min b t : ℝ≥0) : ℝ) - (a : ℝ) ≤ (b : ℝ) - (a : ℝ) :=
        sub_le_sub_right (NNReal.coe_le_coe.mpr (min_le_left b t)) (a : ℝ)
      have hba : (b : ℝ) - (a : ℝ) = |(u.toNNReal : ℝ) - (u₀.toNNReal : ℝ)| := by
        dsimp only [a, b]
        rcases le_total u.toNNReal u₀.toNNReal with h | h
        · have hR : (u.toNNReal : ℝ) ≤ (u₀.toNNReal : ℝ) := h
          rw [max_eq_right h, min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hR)]
        · have hR : (u₀.toNNReal : ℝ) ≤ (u.toNNReal : ℝ) := h
          rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr hR)]
      rw [← hba]
      exact max_le hdiff (hba.symm ▸ abs_nonneg _)
    calc ∫ s, ⟪(truncKernelLp t hg u.toNNReal - truncKernelLp t hg u₀.toNNReal) s,
            (truncKernelLp t hg u.toNNReal - truncKernelLp t hg u₀.toNNReal) s⟫_ℝ ∂timeMeasure t
      _ ≤ ∫ s, (Ioc a b).indicator (fun _ ↦ B' ^ 2) s ∂timeMeasure t :=
          integral_mono_ae (L2.integrable_inner _ _)
            ((integrable_const (B' ^ 2)).indicator measurableSet_Ioc) hhae
      _ = (timeMeasure t).real (Ioc a b) * B' ^ 2 := by
          rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul]
      _ ≤ |(u.toNNReal : ℝ) - (u₀.toNNReal : ℝ)| * B' ^ 2 :=
          mul_le_mul_of_nonneg_right hreal_le (sq_nonneg B')
      _ < δ * (B' ^ 2 + 1) := by
          have h1 : |(u.toNNReal : ℝ) - (u₀.toNNReal : ℝ)| * B' ^ 2 ≤
              |(u.toNNReal : ℝ) - (u₀.toNNReal : ℝ)| * (B' ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
          exact h1.trans_lt (mul_lt_mul_of_pos_right hu_nn (by positivity))
      _ = ε ^ 2 / 2 := by dsimp only [δ]; field_simp
      _ < ε ^ 2 := half_lt_self (sq_pos_of_pos hε)
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (truncKernelLp t hg u.toNNReal - truncKernelLp t hg u₀.toNNReal)]

private noncomputable def matEntryCLM (N : ℕ) (i j : Fin N) :
    Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
  { toFun := fun M ↦ M i j
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := (continuous_apply j).comp (continuous_apply i) }

private lemma continuous_exp_sub_mul {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    Continuous fun u : ℝ ↦ NormedSpace.exp ((u - t) • A) * A := by
  let : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
  exact ((differentiable_exp_smul_const ℝ A).continuous.comp
    (continuous_id.sub continuous_const)).mul continuous_const

private lemma intervalIntegral_exp_sub_mul_entry {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (t s : ℝ) (i j : Fin N) :
    ∫ u in s..t, (NormedSpace.exp ((u - t) • A) * A) i j =
      (1 : Matrix (Fin N) (Fin N) ℝ) i j - (NormedSpace.exp ((s - t) • A)) i j := by
  let : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
  have hderiv : ∀ u ∈ Set.uIcc s t,
      HasDerivAt (fun r : ℝ ↦ (NormedSpace.exp ((r - t) • A)) i j)
        ((NormedSpace.exp ((u - t) • A) * A) i j) u := by
    intro u _
    have h1 : HasDerivAt (fun r : ℝ ↦ r - t) 1 u := by
      simpa only [id_eq] using (hasDerivAt_id u).sub_const t
    have h2 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((r - t) • A))
        (NormedSpace.exp ((u - t) • A) * A) u := by
      simpa only [Function.comp_def, one_smul] using
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) A (u - t)).scomp u h1
    exact (matEntryCLM N i j).hasFDerivAt.comp_hasDerivAt u h2
  have hint : IntervalIntegrable (fun u ↦ (NormedSpace.exp ((u - t) • A) * A) i j) volume s t :=
    ((matEntryCLM N i j).continuous.comp (continuous_exp_sub_mul A t)).intervalIntegrable s t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa only [sub_self, zero_smul, NormedSpace.exp_zero] using hftc

private lemma map_coe_timeMeasure (T : ℝ≥0) :
    (timeMeasure T).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Set.Ioc (0 : ℝ) T) := by
  rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
    Measure.restrict_restrict measurableSet_Ici,
    Set.inter_eq_right.mpr fun u (hu : u ∈ Set.Ioc (0 : ℝ) T) ↦ Set.mem_Ici.mpr hu.1.le]

private lemma intervalIntegral_truncKernel_eq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (t : ℝ≥0) {g : ℝ≥0 → ℝ} (hg : Continuous g) (i j : Fin N) :
    let ψ : ℝ → ℝ := fun u ↦ (NormedSpace.exp ((u - (t : ℝ)) • A) * A) i j
    let d : ℝ≥0 → ℝ := fun s ↦
      ((1 : Matrix (Fin N) (Fin N) ℝ) i j -
        (NormedSpace.exp (((s : ℝ) - (t : ℝ)) • A)) i j) * g s
    have hd : Continuous d := by
      let : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
      have hexp : Continuous fun s : ℝ≥0 ↦
          (NormedSpace.exp (((s : ℝ) - (t : ℝ)) • A)) i j :=
        (matEntryCLM N i j).continuous.comp
          ((differentiable_exp_smul_const ℝ A).continuous.comp
            ((NNReal.continuous_coe.sub continuous_const)))
      exact (continuous_const.sub hexp).mul hg
    ∫ u in (0 : ℝ)..(t : ℝ), ψ u • truncKernelLp t hg u.toNNReal =
      (IsPreBrownianReal.memLp_continuous_timeMeasure t hd).toLp d := by
  intro ψ d hd
  have hψ_cont : Continuous ψ :=
    (matEntryCLM N i j).continuous.comp (continuous_exp_sub_mul A (t : ℝ))
  have hk_cont : Continuous (fun u : ℝ ↦ truncKernelLp t hg u.toNNReal) :=
    continuous_truncKernelLp t hg
  have hint_Lp : IntervalIntegrable (fun u ↦ ψ u • truncKernelLp t hg u.toNNReal)
      volume 0 (t : ℝ) :=
    (hψ_cont.smul hk_cont).intervalIntegrable 0 (t : ℝ)
  apply ext_inner_left ℝ
  intro h
  have hcomm : ⟪h, ∫ u in (0 : ℝ)..(t : ℝ), ψ u • truncKernelLp t hg u.toNNReal⟫_ℝ =
      ∫ u in (0 : ℝ)..(t : ℝ), ψ u * ⟪h, truncKernelLp t hg u.toNNReal⟫_ℝ := by
    have h1 := ((innerSL ℝ h).intervalIntegral_comp_comm hint_Lp).symm
    refine h1.trans (intervalIntegral.integral_congr fun u _ ↦ ?_)
    simp only [innerSL_apply_apply, real_inner_smul_right]
  rw [hcomm]
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))
  let h_R : ℝ → ℝ := fun r ↦ (⇑h) r.toNNReal
  let g_R : ℝ → ℝ := fun r ↦ g r.toNNReal
  have hmap_coe : (timeMeasure t).map ((↑) : ℝ≥0 → ℝ) = μ := map_coe_timeMeasure t
  have hh_int_time : Integrable (⇑h) (timeMeasure t) := (Lp.memLp h).integrable one_le_two
  have hh_R_int : Integrable h_R μ := by
    rw [← hmap_coe]
    exact (NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff).mpr (by
      simpa only [Function.comp_def, h_R, Real.toNNReal_coe] using hh_int_time)
  have hinner_u (u : ℝ) (hu : u ∈ Set.Ioc (0 : ℝ) (t : ℝ)) :
      ⟪h, truncKernelLp t hg u.toNNReal⟫_ℝ =
        ∫ s, (if s ≤ u then h_R s * g_R s else 0) ∂μ := by
    have hu_nn : 0 ≤ u := hu.1.le
    rw [L2.inner_def]
    have hae : (fun s : ℝ≥0 ↦ ⟪(⇑h) s, ⇑(truncKernelLp t hg u.toNNReal) s⟫_ℝ) =ᵐ[timeMeasure t]
        fun s ↦ (if (s : ℝ) ≤ u then h_R (s : ℝ) * g_R (s : ℝ) else 0) := by
      have ht_mem : ∀ᵐ s ∂timeMeasure t, s ∈ Ioc 0 t := by
        rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
      filter_upwards [truncKernelLp_coeFn t hg u.toNNReal, ht_mem] with s hs_k hs_t
      rw [RCLike.inner_apply, conj_trivial, hs_k]
      have hcond : s ∈ Ioc 0 u.toNNReal ↔ (s : ℝ) ≤ u := by
        simp [Set.mem_Ioc, hs_t.1, Real.le_toNNReal_iff_coe_le, hu_nn]
      by_cases hsu : (s : ℝ) ≤ u
      · rw [Set.indicator_of_mem (hcond.mpr hsu), ite_eq_left_iff.mpr fun h ↦ absurd hsu h]
        simp only [h_R, g_R, Real.toNNReal_coe, mul_comm]
      · rw [Set.indicator_of_notMem (mt hcond.mp hsu), zero_mul,
          ite_eq_right_iff.mpr fun h ↦ absurd h hsu]
    have hmeas_int : AEStronglyMeasurable
        (fun s : ℝ ↦ if s ≤ u then h_R s * g_R s else 0)
        ((timeMeasure t).map ((↑) : ℝ≥0 → ℝ)) := by
      rw [hmap_coe]
      have hbase : AEStronglyMeasurable (fun s : ℝ ↦ h_R s * g_R s) μ :=
        hh_R_int.aestronglyMeasurable.mul (hg.comp continuous_real_toNNReal).aestronglyMeasurable
      have hind_eq : (Set.Iic u).indicator (fun s : ℝ ↦ h_R s * g_R s) =
          fun s : ℝ ↦ if s ≤ u then h_R s * g_R s else 0 := by
        ext s
        by_cases hs : s ≤ u
        · simp [hs]
        · simp [hs]
      rw [← hind_eq]
      exact hbase.indicator measurableSet_Iic
    have hmap_int := integral_map (φ := ((↑) : ℝ≥0 → ℝ)) (μ := timeMeasure t)
      NNReal.continuous_coe.measurable.aemeasurable hmeas_int
    rw [integral_congr_ae hae, ← hmap_coe]
    exact hmap_int.symm
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  change ∫ u, ψ u * ⟪h, truncKernelLp t hg u.toNNReal⟫_ℝ ∂μ = _
  rw [setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [hinner_u u hu]]
  let K : ℝ → ℝ → ℝ := fun u s ↦ if s ≤ u then ψ u * (h_R s * g_R s) else 0
  have hK_eq : (fun u ↦ ψ u * ∫ s, (if s ≤ u then h_R s * g_R s else 0) ∂μ) =
      fun u ↦ ∫ s, K u s ∂μ := by
    ext u
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    by_cases hsu : s ≤ u <;> simp [K, hsu]
  rw [hK_eq]
  obtain ⟨Bψ, hBψ⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := (t : ℝ))).image hψ_cont |>.isBounded.exists_norm_le
  obtain ⟨Bg, hBg⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (t : ℝ))).image
    (hg.comp continuous_real_toNNReal) |>.isBounded.exists_norm_le
  let Bψ' : ℝ := max Bψ 0
  let Bg' : ℝ := max Bg 0
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) := by
    have hbase : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ψ p.1 * (h_R p.2 * g_R p.2)) (μ.prod μ) :=
      (hψ_cont.comp continuous_fst).aestronglyMeasurable.mul
        (hh_R_int.aestronglyMeasurable.comp_snd.mul
          (((hg.comp continuous_real_toNNReal).comp continuous_snd).aestronglyMeasurable))
    exact hbase.indicator (isClosed_le continuous_snd continuous_fst |>.measurableSet)
  have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ (Bψ' * Bg') * |h_R p.2|) (μ.prod μ) := by
      simpa only [Real.norm_eq_abs] using
        (integrable_const (Bψ' * Bg')).mul_prod hh_R_int.norm
    refine hdom.mono' hK_meas ?_
    have hp1 : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ Ioc (0 : ℝ) (t : ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have hp2 : ∀ᵐ p ∂(μ.prod μ), p.2 ∈ Ioc (0 : ℝ) (t : ℝ) :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hp1, hp2] with p h1 h2
    by_cases hle : p.2 ≤ p.1
    · simp only [Function.uncurry, K, hle, ↓reduceIte, Real.norm_eq_abs, abs_mul]
      have hψ_le : |ψ p.1| ≤ Bψ' :=
        (hBψ (ψ p.1) ⟨p.1, Ioc_subset_Icc_self h1, rfl⟩).trans (le_max_left _ _)
      have hg_le : |g_R p.2| ≤ Bg' :=
        (hBg (g_R p.2) ⟨p.2, Ioc_subset_Icc_self h2, rfl⟩).trans (le_max_left _ _)
      calc |ψ p.1| * (|h_R p.2| * |g_R p.2|)
        _ ≤ Bψ' * (|h_R p.2| * Bg') :=
            mul_le_mul hψ_le (mul_le_mul_of_nonneg_left hg_le (abs_nonneg _))
              (by positivity) (le_max_right _ _)
        _ = Bψ' * Bg' * |h_R p.2| := by ring
    · simp only [Function.uncurry, K, hle, ↓reduceIte, norm_zero]
      exact mul_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (abs_nonneg _)
  rw [MeasureTheory.integral_integral_swap hK_int]
  have hrhs_s (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (t : ℝ)) :
      (∫ u, K u s ∂μ) =
        ((1 : Matrix (Fin N) (Fin N) ℝ) i j - (NormedSpace.exp ((s - (t : ℝ)) • A)) i j) *
          (h_R s * g_R s) := by
    have hI : Set.Ici s ∩ Set.Ioc (0 : ℝ) (t : ℝ) = Set.Icc s (t : ℝ) := by
      ext u; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hs.1.trans_le h1, h2⟩⟩
    have h1 : (∫ u, K u s ∂μ) = ∫ u in Set.Ioc s (t : ℝ), ψ u * (h_R s * g_R s) := by
      change ∫ u in Set.Ioc (0 : ℝ) (t : ℝ),
          Set.indicator (Set.Ici s) (fun u ↦ ψ u * (h_R s * g_R s)) u = _
      rw [setIntegral_indicator measurableSet_Ici, Set.inter_comm, hI,
        setIntegral_congr_set Ioc_ae_eq_Icc.symm]
    rw [h1, ← intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_mul_const,
      intervalIntegral_exp_sub_mul_entry A (t : ℝ) s i j]
  rw [setIntegral_congr_fun measurableSet_Ioc hrhs_s]
  have hinner_d : ⟪h, (IsPreBrownianReal.memLp_continuous_timeMeasure t hd).toLp d⟫_ℝ =
      ∫ s, ((1 : Matrix (Fin N) (Fin N) ℝ) i j - (NormedSpace.exp ((s - (t : ℝ)) • A)) i j) *
        (h_R s * g_R s) ∂μ := by
    rw [L2.inner_def]
    have hae : (fun s : ℝ≥0 ↦
        ⟪(⇑h) s, ⇑((IsPreBrownianReal.memLp_continuous_timeMeasure t hd).toLp d) s⟫_ℝ) =ᵐ[
          timeMeasure t]
        fun s : ℝ≥0 ↦
          ((1 : Matrix (Fin N) (Fin N) ℝ) i j -
            (NormedSpace.exp (((s : ℝ) - (t : ℝ)) • A)) i j) *
            (h_R (s : ℝ) * g_R (s : ℝ)) := by
      filter_upwards [(IsPreBrownianReal.memLp_continuous_timeMeasure t hd).coeFn_toLp] with s hs
      rw [RCLike.inner_apply, conj_trivial, hs]
      simp only [d, h_R, g_R, Real.toNNReal_coe]
      ring
    have hmeas_d : AEStronglyMeasurable
        (fun s : ℝ ↦
          ((1 : Matrix (Fin N) (Fin N) ℝ) i j - (NormedSpace.exp ((s - (t : ℝ)) • A)) i j) *
            (h_R s * g_R s))
        ((timeMeasure t).map ((↑) : ℝ≥0 → ℝ)) := by
      rw [hmap_coe]
      let : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
      have hexp : Continuous fun s : ℝ ↦
          (1 : Matrix (Fin N) (Fin N) ℝ) i j - (NormedSpace.exp ((s - (t : ℝ)) • A)) i j :=
        continuous_const.sub ((matEntryCLM N i j).continuous.comp
          ((differentiable_exp_smul_const ℝ A).continuous.comp
            (continuous_id.sub continuous_const)))
      exact hexp.aestronglyMeasurable.mul
        (hh_R_int.aestronglyMeasurable.mul
          (hg.comp continuous_real_toNNReal).aestronglyMeasurable)
    have hmap_int := integral_map (φ := ((↑) : ℝ≥0 → ℝ)) (μ := timeMeasure t)
      NNReal.continuous_coe.measurable.aemeasurable hmeas_d
    rw [integral_congr_ae hae, ← hmap_coe]
    exact hmap_int.symm
  exact hinner_d.symm

private lemma stochastic_duhamel_cancellation {Ω M : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace M] {N : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) {σ : M → ℝ} (hσ : Continuous σ)
    (m : M) (t : ℝ≥0) :
    let M_coord : Fin N → ℝ≥0 → Ω → ℝ := fun j u ω ↦
      hW.itoIntegral (fun s _ ↦ σ (φ (s : ℝ) m) * C.ofLp j) u ω
    ∀ i : Fin N,
      (fun ω ↦ M_coord i t ω -
        (∫ u in (0 : ℝ)..(t : ℝ),
          (NormedSpace.exp ((u - (t : ℝ)) • A) * A) *ᵥ (fun j ↦ M_coord j u.toNNReal ω)) i) =ᵐ[
            P]
        ⇑(hW.toIsPreBrownianReal.wienerIntegralL2 t (duhamelKernelLp A C φ hσ m t i)) := by
  intro M_coord i
  let g_fn : Fin N → ℝ≥0 → ℝ := fun j s ↦ σ (φ (s : ℝ) m) * C.ofLp j
  have hg_cont (j : Fin N) : Continuous (g_fn j) :=
    (hσ.comp ((φ.continuous continuous_id continuous_const).comp NNReal.continuous_coe)).mul
      continuous_const
  have hk_diff_cont (j : Fin N) : Continuous fun s : ℝ≥0 ↦
      ((1 : Matrix (Fin N) (Fin N) ℝ) i j -
        (NormedSpace.exp (((s : ℝ) - (t : ℝ)) • A)) i j) * g_fn j s := by
    let : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
    exact (continuous_const.sub ((matEntryCLM N i j).continuous.comp
      ((differentiable_exp_smul_const ℝ A).continuous.comp
        (NNReal.continuous_coe.sub continuous_const)))).mul (hg_cont j)
  let k_diff (j : Fin N) : Lp ℝ 2 (timeMeasure t) :=
    (IsPreBrownianReal.memLp_continuous_timeMeasure t (hk_diff_cont j)).toLp
      (fun s ↦ ((1 : Matrix (Fin N) (Fin N) ℝ) i j -
        (NormedSpace.exp (((s : ℝ) - (t : ℝ)) • A)) i j) * g_fn j s)
  have hk_diff_coe (j : Fin N) :
      ⇑(k_diff j) =ᵐ[timeMeasure t] fun s ↦
        ((1 : Matrix (Fin N) (Fin N) ℝ) i j -
          (NormedSpace.exp (((s : ℝ) - (t : ℝ)) • A)) i j) * g_fn j s :=
    (IsPreBrownianReal.memLp_continuous_timeMeasure t (hk_diff_cont j)).coeFn_toLp
  have hterm_ae (j : Fin N) :
      (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ),
        (NormedSpace.exp ((u - (t : ℝ)) • A) * A) i j * M_coord j u.toNNReal ω) =ᵐ[P]
        ⇑(hW.toIsPreBrownianReal.wienerIntegralL2 t (k_diff j)) := by
    let ψ : ℝ → ℝ := fun u ↦ (NormedSpace.exp ((u - (t : ℝ)) • A) * A) i j
    have hψ_cont : Continuous ψ :=
      (matEntryCLM N i j).continuous.comp (continuous_exp_sub_mul A (t : ℝ))
    let F : ℝ → Lp ℝ 2 P := fun u ↦
      hW.toIsPreBrownianReal.wienerIntegralL2 t (truncKernelLp t (hg_cont j) u.toNNReal)
    have hF_cont : Continuous F :=
      (hW.toIsPreBrownianReal.wienerIntegralL2 t).continuous.comp
        (continuous_truncKernelLp t (hg_cont j))
    have hM_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ M_coord j u ω) :=
      hW.ae_continuous_itoIntegral hc (brownianIntegrable_of_continuous (hg_cont j))
    have hFM (u : ℝ≥0) (hut : u ≤ t) : ⇑(F (u : ℝ)) =ᵐ[P] M_coord j u := by
      let g_u := (IsPreBrownianReal.memLp_continuous_timeMeasure u (hg_cont j)).toLp (g_fn j)
      have hres : ⇑(truncKernelLp t (hg_cont j) (u : ℝ).toNNReal) =ᵐ[timeMeasure t]
          (Ioc 0 u).indicator ⇑g_u := by
        have h1 := truncKernelLp_coeFn t (hg_cont j) (u : ℝ).toNNReal
        rw [Real.toNNReal_coe] at h1 ⊢
        have h2 : ⇑g_u =ᵐ[(timeMeasure t).restrict (Ioc 0 u)] g_fn j := by
          rw [timeMeasure_restrict, min_eq_left hut]
          exact (IsPreBrownianReal.memLp_continuous_timeMeasure u (hg_cont j)).coeFn_toLp
        have hind : (Ioc 0 u).indicator (g_fn j) =ᵐ[timeMeasure t] (Ioc 0 u).indicator ⇑g_u :=
          ((ae_restrict_iff' measurableSet_Ioc).mp h2.symm).mono fun s hs ↦ by
            by_cases hsm : s ∈ Ioc 0 u <;> simp [hsm, hs]
        exact h1.trans hind
      have hwiener := hW.toIsPreBrownianReal.wienerIntegralL2_restriction_eq hut g_u hres
      have hwiener_fn :
          ⇑(hW.toIsPreBrownianReal.wienerIntegralL2 t (truncKernelLp t (hg_cont j) u)) =
            ⇑(hW.toIsPreBrownianReal.wienerIntegralL2 u g_u) := by
        have htr : truncKernelLp t (hg_cont j) (u : ℝ).toNNReal =
            truncKernelLp t (hg_cont j) u := by
          rw [Real.toNNReal_coe]
        rw [← htr, hwiener]
      change ⇑(F (u : ℝ)) =ᵐ[P] M_coord j u
      have hbridge := (itoIntegral_det_ae_eq_wienerIntegralL2 hW hc (hg_cont j) u).symm
      filter_upwards [hbridge] with ω h1
      dsimp only [F]
      rw [Real.toNNReal_coe, hwiener_fn]
      exact h1
    have hL2_ae := intervalIntegral_lp_ae_eq t hF_cont hM_cont hFM hψ_cont
    have hcomm_L2 : ∫ u in (0 : ℝ)..(t : ℝ), ψ u • F u =
        hW.toIsPreBrownianReal.wienerIntegralL2 t (k_diff j) := by
      have hint_lp : IntervalIntegrable
          (fun u : ℝ ↦ ψ u • truncKernelLp t (hg_cont j) u.toNNReal) volume 0 (t : ℝ) :=
        (hψ_cont.smul (continuous_truncKernelLp t (hg_cont j))).intervalIntegrable 0 (t : ℝ)
      have h1 := (hW.toIsPreBrownianReal.wienerIntegralL2
        t).toContinuousLinearMap.intervalIntegral_comp_comm hint_lp
      rw [intervalIntegral_truncKernel_eq A t (hg_cont j) i j] at h1
      simpa only [F, map_smul, LinearIsometry.coe_toContinuousLinearMap] using h1
    rw [hcomm_L2] at hL2_ae
    exact hL2_ae.symm
  let gLp_i : Lp ℝ 2 (timeMeasure t) :=
    (IsPreBrownianReal.memLp_continuous_timeMeasure t (hg_cont i)).toLp (g_fn i)
  have hk_cancel : gLp_i - ∑ j : Fin N, k_diff j = duhamelKernelLp A C φ hσ m t i := by
    apply Lp.ext
    have hcoe_sum := Lp.coeFn_finsetSum (s := Finset.univ) k_diff
    have hcoe_all := eventually_all_finset (Finset.univ : Finset (Fin N)) |>.mpr fun j _ ↦
      hk_diff_coe j
    filter_upwards [Lp.coeFn_sub gLp_i (∑ j : Fin N, k_diff j),
      (IsPreBrownianReal.memLp_continuous_timeMeasure t (hg_cont i)).coeFn_toLp,
      hcoe_sum, hcoe_all, duhamelKernelLp_coeFn A C φ hσ m t i]
      with s hsub hg_i hsum hall hduh
    rw [hsub, Pi.sub_apply, hg_i, hsum, Finset.sum_apply, hduh, duhamelKernel_def]
    rw [Finset.sum_congr rfl fun j _ ↦ hall j (Finset.mem_univ j)]
    have h1 : (∑ j : Fin N, ((1 : Matrix (Fin N) (Fin N) ℝ) i j -
        (NormedSpace.exp (((s : ℝ) - (t : ℝ)) • A)) i j) * g_fn j s) =
        (∑ j : Fin N, (1 : Matrix (Fin N) (Fin N) ℝ) i j * g_fn j s) -
          ∑ j : Fin N, (NormedSpace.exp (((s : ℝ) - (t : ℝ)) • A)) i j * g_fn j s := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ sub_mul _ _ _
    have h2 : (∑ j : Fin N, (1 : Matrix (Fin N) (Fin N) ℝ) i j * g_fn j s) = g_fn i s := by
      simp [Matrix.one_apply]
    have h3 : (∑ j : Fin N, (NormedSpace.exp (((s : ℝ) - (t : ℝ)) • A)) i j * g_fn j s) =
        σ (φ (s : ℝ) m) *
          ((NormedSpace.exp (((s : ℝ) - (t : ℝ)) • A)).toEuclideanLin C).ofLp i := by
      simp only [g_fn, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2, h3]
    dsimp only [g_fn]
    ring
  have hL2_map : hW.toIsPreBrownianReal.wienerIntegralL2 t (duhamelKernelLp A C φ hσ m t i) =
      hW.toIsPreBrownianReal.wienerIntegralL2 t gLp_i -
        ∑ j : Fin N, hW.toIsPreBrownianReal.wienerIntegralL2 t (k_diff j) := by
    rw [← hk_cancel, map_sub, map_sum]
  have hM_cont_all : ∀ᵐ ω ∂P, ∀ j : Fin N, Continuous (fun u ↦ M_coord j u ω) :=
    ae_all_iff.mpr fun j ↦
      hW.ae_continuous_itoIntegral hc (brownianIntegrable_of_continuous (hg_cont j))
  have hcoe_map := Lp.coeFn_sub (hW.toIsPreBrownianReal.wienerIntegralL2 t gLp_i)
    (∑ j : Fin N, hW.toIsPreBrownianReal.wienerIntegralL2 t (k_diff j))
  have hcoe_sum := Lp.coeFn_finsetSum (s := Finset.univ)
    (fun j ↦ hW.toIsPreBrownianReal.wienerIntegralL2 t (k_diff j))
  have hmap_fn :
      ⇑(hW.toIsPreBrownianReal.wienerIntegralL2 t (duhamelKernelLp A C φ hσ m t i)) =
        ⇑(hW.toIsPreBrownianReal.wienerIntegralL2 t gLp_i -
          ∑ j : Fin N, hW.toIsPreBrownianReal.wienerIntegralL2 t (k_diff j)) := by
    rw [hL2_map]
  filter_upwards [itoIntegral_det_ae_eq_wienerIntegralL2 hW hc (hg_cont i) t,
    ae_all_iff.mpr hterm_ae, hM_cont_all, hcoe_map, hcoe_sum]
    with ω hMi hterms hcont hsub_coe hsum_coe
  have hcoord_int :
      (∫ u in (0 : ℝ)..(t : ℝ),
        (NormedSpace.exp ((u - (t : ℝ)) • A) * A) *ᵥ (fun j ↦ M_coord j u.toNNReal ω)) i =
        ∑ j : Fin N, ∫ u in (0 : ℝ)..(t : ℝ),
          (NormedSpace.exp ((u - (t : ℝ)) • A) * A) i j * M_coord j u.toNNReal ω := by
    have hvec_cont : Continuous fun u : ℝ ↦
        (NormedSpace.exp ((u - (t : ℝ)) • A) * A) *ᵥ (fun j ↦ M_coord j u.toNNReal ω) := by
      refine continuous_pi fun a ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      refine continuous_finsetSum _ fun j _ ↦ ?_
      exact ((matEntryCLM N a j).continuous.comp (continuous_exp_sub_mul A (t : ℝ))).mul
        ((hcont j).comp continuous_real_toNNReal)
    have hproj :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).intervalIntegral_comp_comm
        (hvec_cont.intervalIntegrable (μ := volume) 0 (t : ℝ))
    simp_rw [ContinuousLinearMap.proj_apply] at hproj
    rw [← hproj]
    have hsummand_int (j : Fin N) : IntervalIntegrable (fun u : ℝ ↦
        (NormedSpace.exp ((u - (t : ℝ)) • A) * A) i j * M_coord j u.toNNReal ω)
        volume 0 (t : ℝ) :=
      (((matEntryCLM N i j).continuous.comp (continuous_exp_sub_mul A (t : ℝ))).mul
        ((hcont j).comp continuous_real_toNNReal)).intervalIntegrable 0 (t : ℝ)
    rw [← intervalIntegral.integral_finsetSum (fun j _ ↦ hsummand_int j)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp [Matrix.mulVec, dotProduct]
  have hMi' : M_coord i t ω = ⇑(hW.toIsPreBrownianReal.wienerIntegralL2 t gLp_i) ω := hMi
  rw [hmap_fn, hsub_coe, Pi.sub_apply, hsum_coe, Finset.sum_apply, hcoord_int, hMi']
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ hterms j

private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral {f : ℝ≥0 → ℝ}
    (hf : Continuous f) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, f s ∂nnvolume = ∫ u in (0 : ℝ)..(t : ℝ), f u.toNNReal := by
  rw [← timeMeasure_eq_nnvolume_restrict]
  have hmap_int := (integral_map (φ := ((↑) : ℝ≥0 → ℝ)) (μ := timeMeasure t)
    NNReal.continuous_coe.measurable.aemeasurable
    (hf.comp continuous_real_toNNReal).aestronglyMeasurable).symm
  simpa only [Function.comp_def, Real.toNNReal_coe, map_coe_timeMeasure t,
    ← intervalIntegral.integral_of_le t.coe_nonneg] using hmap_int

/-- **Exact stochastic Duhamel representation (`L1028–1035`)**: any strong `L²` solution `X` of
the noisy linear reservoir SDE satisfies `P`-almost everywhere at each `t : ℝ≥0`
`X_t = e^{-t A} X_0 + ∫_0^t e^{(u - t) A} C ω(φ^u m) du + ∫_0^t e^{(s - t) A} C σ(φ^s m) dW_s`,
where the stochastic convolution is realized coordinatewise by `wienerIntegralL2 t`. -/
theorem isStochasticReservoirSol_duhamel_ae_eq
    {Ω M : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace M] {N : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : IsFilteredPreBrownianReal ℱ W P}
    (hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {ω σ : M → ℝ} (hω_cont : Continuous ω) (hσ_cont : Continuous σ)
    (m : M) {X₀ : Ω → EuclideanSpace ℝ (Fin N)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)}
    (hX : IsStochasticReservoirSol ℱ W P hW A C φ ω σ m X₀ X) (t : ℝ≥0) :
    X t =ᵐ[P] fun x ↦
      (NormedSpace.exp (-(t : ℝ) • A)).toEuclideanLin (X₀ x) +
        (∫ u in (0 : ℝ)..(t : ℝ),
          (NormedSpace.exp ((u - (t : ℝ)) • A)).toEuclideanLin ((ω (φ u m)) • C)) +
        WithLp.toLp 2 (fun i : Fin N ↦
          hW.toIsPreBrownianReal.wienerIntegralL2 t
            (duhamelKernelLp A C φ hσ_cont m t i) x) := by
  let M_coord : Fin N → ℝ≥0 → Ω → ℝ := fun j u x ↦
    hW.itoIntegral (fun s _ ↦ σ (φ (s : ℝ) m) * C.ofLp j) u x
  have hg_cont (j : Fin N) : Continuous fun s : ℝ≥0 ↦ σ (φ (s : ℝ) m) * C.ofLp j :=
    (hσ_cont.comp ((φ.continuous continuous_id continuous_const).comp NNReal.continuous_coe)).mul
      continuous_const
  have hM_cont : ∀ᵐ x ∂P, ∀ j : Fin N, Continuous (fun u : ℝ≥0 ↦ M_coord j u x) :=
    ae_all_iff.mpr fun j ↦
      hW.ae_continuous_itoIntegral hW_cont (brownianIntegrable_of_continuous (hg_cont j))
  have hM_zero : ∀ᵐ x ∂P, ∀ j : Fin N, M_coord j 0 x = 0 :=
    ae_all_iff.mpr fun j ↦
      hW.itoIntegral_zero_ae_eq hW_cont (brownianIntegrable_of_continuous (hg_cont j))
  have hX_cont : ∀ᵐ x ∂P, ∀ i : Fin N, Continuous (fun u : ℝ≥0 ↦ (X u x).ofLp i) :=
    ae_all_iff.mpr fun i ↦ (hX.coord i).ae_continuous_X
  have hX_zero : X 0 =ᵐ[P] X₀ :=
    hX.isVectorMultiItoProcess.zero_ae_eq (fun _ ↦ hW_cont)
  have hX_rat : ∀ᵐ x ∂P, ∀ (i : Fin N) (q : ℚ),
      (X (q : ℝ).toNNReal x).ofLp i = (X₀ x).ofLp i +
        (∫ s in Set.Ioc 0 (q : ℝ).toNNReal,
          ((-A *ᵥ (X s x).ofLp) i + ω (φ (s : ℝ) m) * C.ofLp i) ∂nnvolume) +
        M_coord i (q : ℝ).toNNReal x := by
    refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun q ↦ ?_
    filter_upwards [(hX.coord i).ae_eq (q : ℝ).toNNReal] with x hx
    simpa only [M_coord, Fintype.sum_unique, Matrix.zero_mulVec, Pi.zero_apply, zero_add,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using hx
  have hcancel := ae_all_iff.mpr (stochastic_duhamel_cancellation hW hW_cont A C φ hσ_cont m t)
  filter_upwards [hM_cont, hM_zero, hX_cont, hX_zero, hX_rat, hcancel]
    with x hxM_cont hxM0 hxX_cont hxX0 hx_rat hxcanc
  let drift (i : Fin N) (s : ℝ≥0) : ℝ :=
    (-A *ᵥ (X s x).ofLp) i + ω (φ (s : ℝ) m) * C.ofLp i
  have hdrift_cont (i : Fin N) : Continuous (drift i) := by
    dsimp only [drift]
    simp only [Matrix.mulVec, dotProduct]
    refine (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (hxX_cont j)).add ?_
    exact (hω_cont.comp ((φ.continuous continuous_id continuous_const).comp
      NNReal.continuous_coe)).mul continuous_const
  have hx_all (i : Fin N) (u : ℝ≥0) :
      (X u x).ofLp i = (X₀ x).ofLp i +
        (∫ r in (0 : ℝ)..(u : ℝ), drift i r.toNNReal) + M_coord i u x := by
    have hrhs_cont : Continuous (fun v : ℝ≥0 ↦ (X₀ x).ofLp i +
        (∫ r in (0 : ℝ)..(v : ℝ), drift i r.toNNReal) + M_coord i v x) := by
      have hint_cont : Continuous fun y : ℝ ↦ ∫ r in (0 : ℝ)..y, drift i r.toNNReal := by
        have hcontR : Continuous fun r : ℝ ↦ drift i r.toNNReal :=
          (hdrift_cont i).comp continuous_real_toNNReal
        exact continuous_iff_continuousAt.mpr fun y ↦
          (intervalIntegral.integral_hasDerivAt_right (hcontR.intervalIntegrable 0 y)
            (hcontR.stronglyMeasurableAtFilter volume (𝓝 y)) hcontR.continuousAt).continuousAt
      exact (continuous_const.add (hint_cont.comp NNReal.continuous_coe)).add (hxM_cont i)
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ u) with rfl | hu
    · have h0 := hx_rat i 0
      rw [Rat.cast_zero, Real.toNNReal_zero,
        setIntegral_Ioc_nnvolume_eq_intervalIntegral (hdrift_cont i) 0] at h0
      exact h0
    have hex_rat (n : ℕ) : ∃ q : ℚ,
        max 0 ((u : ℝ) - ((n : ℝ) + 1)⁻¹) < (q : ℝ) ∧ (q : ℝ) < (u : ℝ) :=
      exists_rat_btwn (max_lt (NNReal.coe_pos.mpr hu) (sub_lt_self _ (by positivity)))
    choose q hq_lo hq_hi using hex_rat
    let qn : ℕ → ℝ≥0 := fun n ↦ (q n : ℝ).toNNReal
    have hqn_coe (n : ℕ) : (qn n : ℝ) = q n :=
      Real.coe_toNNReal _ ((le_max_left _ _).trans_lt (hq_lo n)).le
    have hqn_tend : Tendsto qn atTop (𝓝 u) := by
      rw [← NNReal.tendsto_coe, Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      refine ⟨K, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (by rw [hqn_coe]; exact hq_hi n)), neg_sub]
      have h1 : (u : ℝ) - (q n : ℝ) < ((n : ℝ) + 1)⁻¹ := by
        have := lt_of_le_of_lt (le_max_right _ _) (hq_lo n)
        linarith
      have h2 : ((n : ℝ) + 1)⁻¹ ≤ 1 / ((K : ℝ) + 1) := by
        rw [one_div]
        gcongr
      rw [← hqn_coe n] at h1
      exact h1.trans (h2.trans_lt hK)
    have hqn_eq (n : ℕ) : (X (qn n) x).ofLp i = (X₀ x).ofLp i +
        (∫ r in (0 : ℝ)..(qn n : ℝ), drift i r.toNNReal) + M_coord i (qn n) x := by
      have h := hx_rat i (q n)
      rwa [setIntegral_Ioc_nnvolume_eq_intervalIntegral (hdrift_cont i) _] at h
    exact tendsto_nhds_unique ((hxX_cont i).tendsto u |>.comp hqn_tend)
      ((hrhs_cont.tendsto u |>.comp hqn_tend).congr fun n ↦ (hqn_eq n).symm)
  let D : ℝ → Fin N → ℝ := fun r i ↦ (X r.toNNReal x).ofLp i - M_coord i r.toNNReal x
  let f : ℝ → Fin N → ℝ := fun r i ↦
    ω (φ r m) * C.ofLp i - (A *ᵥ (fun j ↦ M_coord j r.toNNReal x)) i
  have hD_cont : Continuous D := continuous_pi fun i ↦
    ((hxX_cont i).comp continuous_real_toNNReal).sub ((hxM_cont i).comp continuous_real_toNNReal)
  have hf_cont : Continuous f := by
    dsimp only [f]
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_pi fun i ↦
      ((hω_cont.comp (φ.continuous continuous_id continuous_const)).mul continuous_const).sub
        (continuous_finsetSum _ fun j _ ↦
          continuous_const.mul ((hxM_cont j).comp continuous_real_toNNReal))
  have hD0 : D 0 = (X₀ x).ofLp := by
    ext i
    simp [D, Real.toNNReal_zero, hxX0, hxM0 i]
  have hD_int_eq : ∀ r ∈ Set.Icc (0 : ℝ) (t : ℝ),
      D r = D 0 + ∫ s in (0 : ℝ)..r, ((-A) *ᵥ D s + f s) := by
    intro r hr
    have hintegrand_cont : Continuous fun s : ℝ ↦ (-A) *ᵥ D s + f s := by
      refine (continuous_pi fun i ↦ ?_).add hf_cont
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun j _ ↦
        continuous_const.mul ((continuous_apply j).comp hD_cont)
    ext i
    rw [Pi.add_apply, hD0]
    have hproj :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).intervalIntegral_comp_comm
        (hintegrand_cont.intervalIntegrable (μ := volume) 0 r)
    simp_rw [ContinuousLinearMap.proj_apply] at hproj
    rw [← hproj]
    have hcongr : ∫ s in (0 : ℝ)..r, ((-A) *ᵥ D s + f s) i =
        ∫ s in (0 : ℝ)..r, drift i s.toNNReal := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs_nn : 0 ≤ s := by
        rw [Set.uIcc_of_le hr.1] at hs; exact hs.1
      have hsc : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs_nn
      have hm1 : ((-A) *ᵥ D s) i =
          (-A *ᵥ (X s.toNNReal x).ofLp) i + (A *ᵥ (fun j ↦ M_coord j s.toNNReal x)) i := by
        simp only [Matrix.mulVec, dotProduct, D, Matrix.neg_apply, neg_mul, mul_sub,
          Finset.sum_neg_distrib, Finset.sum_sub_distrib]
        ring
      simp only [Pi.add_apply, hm1, f, hsc, drift]
      ring
    rw [hcongr]
    dsimp only [D]
    have hr_nn : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.1
    have hxr := hx_all i r.toNNReal
    rw [hr_nn] at hxr
    linarith
  have hvoc := Matrix.eq_linearVariationOfConstants_of_integralEq (A := -A) (f := f) (x := D)
    t.coe_nonneg hD_cont.continuousOn (hf_cont.intervalIntegrable 0 (t : ℝ)) hD_int_eq
    (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩
  rw [Matrix.linearVariationOfConstants_def, hD0, sub_zero, smul_neg, ← neg_smul] at hvoc
  have hint_split :
      (∫ s in (0 : ℝ)..(t : ℝ), NormedSpace.exp (((t : ℝ) - s) • (-A)) *ᵥ f s) =
        (∫ s in (0 : ℝ)..(t : ℝ),
          NormedSpace.exp ((s - (t : ℝ)) • A) *ᵥ (ω (φ s m) • C).ofLp) -
        (∫ s in (0 : ℝ)..(t : ℝ),
          (NormedSpace.exp ((s - (t : ℝ)) • A) * A) *ᵥ (fun j ↦ M_coord j s.toNNReal x)) := by
    have h1_cont : Continuous fun s : ℝ ↦
        NormedSpace.exp ((s - (t : ℝ)) • A) *ᵥ (ω (φ s m) • C).ofLp := by
      refine continuous_pi fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      refine continuous_finsetSum _ fun j _ ↦ ?_
      let : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
      have hexp : Continuous fun s : ℝ ↦ NormedSpace.exp ((s - (t : ℝ)) • A) :=
        (differentiable_exp_smul_const ℝ A).continuous.comp
          (continuous_id.sub continuous_const)
      exact ((matEntryCLM N i j).continuous.comp hexp).mul
        ((hω_cont.comp (φ.continuous continuous_id continuous_const)).mul continuous_const)
    have h2_cont : Continuous fun s : ℝ ↦
        (NormedSpace.exp ((s - (t : ℝ)) • A) * A) *ᵥ (fun j ↦ M_coord j s.toNNReal x) := by
      refine continuous_pi fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      refine continuous_finsetSum _ fun j _ ↦ ?_
      exact ((matEntryCLM N i j).continuous.comp (continuous_exp_sub_mul A (t : ℝ))).mul
        ((hxM_cont j).comp continuous_real_toNNReal)
    rw [← intervalIntegral.integral_sub (h1_cont.intervalIntegrable 0 (t : ℝ))
      (h2_cont.intervalIntegrable 0 (t : ℝ))]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hf_eq : f s = (ω (φ s m) • C).ofLp - A *ᵥ (fun j ↦ M_coord j s.toNNReal x) := by
      ext k; simp [f]
    rw [show ((t : ℝ) - s) • (-A) = (s - (t : ℝ)) • A by rw [smul_neg, ← neg_smul, neg_sub],
      hf_eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  have hX_vec : (X t x).ofLp =
      (NormedSpace.exp (-(t : ℝ) • A) *ᵥ (X₀ x).ofLp +
        ∫ s in (0 : ℝ)..(t : ℝ), NormedSpace.exp ((s - (t : ℝ)) • A) *ᵥ (ω (φ s m) • C).ofLp) +
      ((fun i ↦ M_coord i t x) -
        ∫ s in (0 : ℝ)..(t : ℝ),
          (NormedSpace.exp ((s - (t : ℝ)) • A) * A) *ᵥ (fun j ↦ M_coord j s.toNNReal x)) := by
    ext i
    have hD_t := congrFun hvoc i
    simp only [D, Real.toNNReal_coe] at hD_t
    rw [hint_split] at hD_t
    simp only [Pi.add_apply, Pi.sub_apply] at hD_t ⊢
    linarith
  have htoLp_eq : WithLp.toLp 2 (X t x).ofLp = X t x := WithLp.toLp_ofLp 2 (X t x)
  rw [← htoLp_eq, hX_vec, WithLp.toLp_add, WithLp.toLp_add]
  congr 1
  · congr 1
    let eL : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      (EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap
    have hdet_cont : Continuous fun s : ℝ ↦
        NormedSpace.exp ((s - (t : ℝ)) • A) *ᵥ (ω (φ s m) • C).ofLp := by
      refine continuous_pi fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      refine continuous_finsetSum _ fun j _ ↦ ?_
      let : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
      have hexp : Continuous fun s : ℝ ↦ NormedSpace.exp ((s - (t : ℝ)) • A) :=
        (differentiable_exp_smul_const ℝ A).continuous.comp
          (continuous_id.sub continuous_const)
      exact ((matEntryCLM N i j).continuous.comp hexp).mul
        ((hω_cont.comp (φ.continuous continuous_id continuous_const)).mul continuous_const)
    change eL (∫ s in (0 : ℝ)..(t : ℝ),
        NormedSpace.exp ((s - (t : ℝ)) • A) *ᵥ (ω (φ s m) • C).ofLp) = _
    rw [← eL.intervalIntegral_comp_comm (hdet_cont.intervalIntegrable 0 (t : ℝ))]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rfl
  · apply WithLp.ofLp_injective 2
    ext i
    exact hxcanc i

/-- **Exact stochastic Duhamel representation for `stochasticReservoirSol`**. -/
theorem stochasticReservoirSol_duhamel_ae_eq
    {Ω M : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace M] {N : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : IsFilteredPreBrownianReal ℱ W P}
    (hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {ω σ : M → ℝ} (hω_cont : Continuous ω) (hσ_cont : Continuous σ)
    (m : M) {X₀ : Ω → EuclideanSpace ℝ (Fin N)}
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P) (t : ℝ≥0) :
    stochasticReservoirSol ℱ W P hW A C φ ω σ m X₀ t =ᵐ[P] fun x ↦
      (NormedSpace.exp (-(t : ℝ) • A)).toEuclideanLin (X₀ x) +
        (∫ u in (0 : ℝ)..(t : ℝ),
          (NormedSpace.exp ((u - (t : ℝ)) • A)).toEuclideanLin ((ω (φ u m)) • C)) +
        WithLp.toLp 2 (fun i : Fin N ↦
          hW.toIsPreBrownianReal.wienerIntegralL2 t
            (duhamelKernelLp A C φ hσ_cont m t i) x) :=
  isStochasticReservoirSol_duhamel_ae_eq hW_cont A C φ hω_cont hσ_cont m
    (isStochasticReservoirSol_stochasticReservoirSol hW_cont A C φ hω_cont hσ_cont m
      hX₀_meas hX₀_lp) t

end StochasticDuhamel

end Papers.arxiv_2211_09515

