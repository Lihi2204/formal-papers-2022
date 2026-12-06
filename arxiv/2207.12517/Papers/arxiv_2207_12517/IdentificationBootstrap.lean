module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Micheli and John Lygeros,
   "Scenario-based Stochastic MPC for systems with uncertain dynamics",
   arXiv:2207.12517 (v1), https://arxiv.org/abs/2207.12517. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12517.PolicyEquivalence
public import PaperLib.Statistics.Resampling.Bootstrap
public import PaperLib.Statistics.HighDimensional.MatrixRegression
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Sequential Historical Scenario Sampling and Bootstrap Least-Squares Identification

This module formalizes the two data-driven scenario generation algorithms and benchmark plant from
Section IV-B and Section V of Francesco Micheli and John Lygeros, *Scenario-based Stochastic MPC
for systems with uncertain dynamics* (`arXiv:2207.12517v1`):

1. **Sequential sampling from historical trajectories**:
   finite-horizon disturbance reconstruction
   `Papers.arxiv_2207_12517.reconstructHorizonDisturbance` conditioned on
   $\vartheta \in \Theta$, exact residual decomposition into parametric mismatch plus true additive
   disturbance, exact $T$-step rollout reconstruction via
   `Papers.arxiv_2207_12517.horizonRolloutState`, the Markov
   transition kernel `Papers.arxiv_2207_12517.historicalResidualKernel` representing
   $\mathbb{P}_{\boldsymbol{\eta} \mid \vartheta}$, the single-scenario and $N$-scenario sequential
   sampling maps `Papers.arxiv_2207_12517.algo1SingleSample` and
   `Papers.arxiv_2207_12517.algo1SequentialSample` with exact
   semidirect-product pushforward laws, and ground-truth disturbance law recovery along
   `Papers.arxiv_2207_12517.historicalTrajectoryRollout` at $\bar{\vartheta}$.
2. **Empirical bootstrap and least-squares LTI identification**:
   the canonical block-column linear equivalence `Papers.arxiv_2207_12517.ltiCompoundMatrixEquiv`
   identifying
   $(A, B) \in M_n(\mathbb{R}) \times M_{n \times m}(\mathbb{R})$ with
   $[A \;\; B] \in M_{n \times (n \oplus m)}(\mathbb{R})$, Euclidean stacked regressors
   `Papers.arxiv_2207_12517.ltiStackedRegressor` and targets
   `Papers.arxiv_2207_12517.ltiTargetState`, empirical least-squares
   mean-squared residual `Papers.arxiv_2207_12517.ltiEmpiricalLSRisk` bridged to
   `Matrix.empiricalMatrixRisk`,
   the Moore–Penrose least-squares estimator `Papers.arxiv_2207_12517.ltiLeastSquaresEstimator`
   with global
   optimality, minimal Frobenius norm among empirical risk minimizers, measurability, and exact
   noiseless recovery under `Matrix.IsGramCoercive` (witnessed on
   `Papers.arxiv_2207_12517.canonicalExcitationDataset` and the numerical benchmark plant
   `Papers.arxiv_2207_12517.benchmarkSystemA`, `Papers.arxiv_2207_12517.benchmarkSystemB`),
   together with
   `Papers.arxiv_2207_12517.bootstrapLTIParameterLaw` (`ProbabilityTheory.bootstrapLaw`) and
   `Papers.arxiv_2207_12517.algo2BootstrapEstimators` pushing uniform with-replacement resampling
   to the $N$-fold
   i.i.d. product of `Papers.arxiv_2207_12517.bootstrapLTIParameterLaw`.

## Main declarations

- `Papers.arxiv_2207_12517.reconstructHorizonDisturbance`,
  `Papers.arxiv_2207_12517.reconstructHorizonDisturbance_of_true_step`,
  `Papers.arxiv_2207_12517.reconstructHorizonDisturbance_eq_of_true_step`,
  `Papers.arxiv_2207_12517.horizonRolloutState_reconstructHorizonDisturbance`.
- `Papers.arxiv_2207_12517.historicalTrajectoryRollout`,
  `Papers.arxiv_2207_12517.algo1SingleSample`,
  `Papers.arxiv_2207_12517.algo1SequentialSample`,
  `Papers.arxiv_2207_12517.historicalResidualKernel`,
  `Papers.arxiv_2207_12517.instIsMarkovKernelHistoricalResidualKernel`,
  `Papers.arxiv_2207_12517.map_algo1SingleSample_prod`,
  `Papers.arxiv_2207_12517.map_algo1SequentialSample_pi`,
  `Papers.arxiv_2207_12517.historicalResidualKernel_apply_true_param`.
- `Papers.arxiv_2207_12517.ltiCompoundMatrixEquiv`,
  `Papers.arxiv_2207_12517.ltiStackedRegressor`, `Papers.arxiv_2207_12517.ltiTargetState`,
  `Papers.arxiv_2207_12517.ltiEmpiricalGram`, `Papers.arxiv_2207_12517.ltiEmpiricalLSRisk`,
  `Papers.arxiv_2207_12517.ltiEmpiricalLSRisk_eq_empiricalMatrixRisk`,
  `Papers.arxiv_2207_12517.ltiLeastSquaresEstimator`,
  `Papers.arxiv_2207_12517.ltiEmpiricalLSRisk_ltiLeastSquaresEstimator_le`,
  `Papers.arxiv_2207_12517.ltiLeastSquaresEstimator_minimal_frobenius_norm`,
  `Papers.arxiv_2207_12517.ltiLeastSquaresEstimator_eq_of_noiseless_of_isGramCoercive`,
  `Papers.arxiv_2207_12517.measurable_ltiLeastSquaresEstimator`,
  `Papers.arxiv_2207_12517.canonicalExcitationDataset`,
  `Papers.arxiv_2207_12517.benchmarkSystemA`, `Papers.arxiv_2207_12517.benchmarkSystemB`,
  `Papers.arxiv_2207_12517.ltiLeastSquaresEstimator_benchmarkSystem`.
- `Papers.arxiv_2207_12517.bootstrapLTIParameterLaw`,
  `Papers.arxiv_2207_12517.instIsProbabilityMeasureBootstrapLTIParameterLaw`,
  `Papers.arxiv_2207_12517.algo2BootstrapEstimators`,
  `Papers.arxiv_2207_12517.map_algo2BootstrapEstimators_pi_bootstrapSampleLaw`,
  `Papers.arxiv_2207_12517.map_algo2BootstrapEstimators_pi_uniformOn`,
  `Papers.arxiv_2207_12517.map_algo1SequentialSample_bootstrapLTIParameterLaw`.

## Source correspondence

In `arXiv:2207.12517v1`:
- Section IV-B (`Scenarios construction`), `\label{Algo:1}` (*Sequential sampling for Uncertain
  Dynamics Scenario-based MPC*): `Papers.arxiv_2207_12517.reconstructHorizonDisturbance`,
  `Papers.arxiv_2207_12517.reconstructHorizonDisturbance_of_true_step`,
  `Papers.arxiv_2207_12517.reconstructHorizonDisturbance_eq_of_true_step`,
  `Papers.arxiv_2207_12517.horizonRolloutState_reconstructHorizonDisturbance`,
  `Papers.arxiv_2207_12517.historicalTrajectoryRollout`,
  `Papers.arxiv_2207_12517.algo1SingleSample`,
  `Papers.arxiv_2207_12517.algo1SequentialSample`,
  `Papers.arxiv_2207_12517.historicalResidualKernel`,
  `Papers.arxiv_2207_12517.instIsMarkovKernelHistoricalResidualKernel`,
  `Papers.arxiv_2207_12517.map_algo1SingleSample_prod`,
  `Papers.arxiv_2207_12517.map_algo1SequentialSample_pi`,
  `Papers.arxiv_2207_12517.historicalResidualKernel_apply_true_param`.
- Section V, `\label{Algo:Bootstrap}`
  (*Empirical Bootstrap*), and least-squares model comparison (`UD-SMPC`, `LS-SMPC`, `GT-SMPC`):
  `Papers.arxiv_2207_12517.ltiCompoundMatrixEquiv`,
  `Papers.arxiv_2207_12517.ltiStackedRegressor`, `Papers.arxiv_2207_12517.ltiTargetState`,
  `Papers.arxiv_2207_12517.ltiEmpiricalGram`, `Papers.arxiv_2207_12517.ltiEmpiricalLSRisk`,
  `Papers.arxiv_2207_12517.ltiEmpiricalLSRisk_eq_empiricalMatrixRisk`,
  `Papers.arxiv_2207_12517.ltiLeastSquaresEstimator`,
  `Papers.arxiv_2207_12517.ltiEmpiricalLSRisk_ltiLeastSquaresEstimator_le`,
  `Papers.arxiv_2207_12517.ltiLeastSquaresEstimator_minimal_frobenius_norm`,
  `Papers.arxiv_2207_12517.ltiLeastSquaresEstimator_eq_of_noiseless_of_isGramCoercive`,
  `Papers.arxiv_2207_12517.measurable_ltiLeastSquaresEstimator`,
  `Papers.arxiv_2207_12517.canonicalExcitationDataset`,
  `Papers.arxiv_2207_12517.benchmarkSystemA`, `Papers.arxiv_2207_12517.benchmarkSystemB`,
  `Papers.arxiv_2207_12517.ltiLeastSquaresEstimator_benchmarkSystem`,
  `Papers.arxiv_2207_12517.bootstrapLTIParameterLaw`,
  `Papers.arxiv_2207_12517.instIsProbabilityMeasureBootstrapLTIParameterLaw`,
  `Papers.arxiv_2207_12517.algo2BootstrapEstimators`,
  `Papers.arxiv_2207_12517.map_algo2BootstrapEstimators_pi_bootstrapSampleLaw`,
  `Papers.arxiv_2207_12517.map_algo2BootstrapEstimators_pi_uniformOn`,
  `Papers.arxiv_2207_12517.map_algo1SequentialSample_bootstrapLTIParameterLaw`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2207_12517
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace ENNReal

/-! ### 1. Sequential sampling from historical trajectories -/

section HistoricalDisturbanceReconstruction
variable {Θ : Type*} {n m T : ℕ}

/-- Finite-horizon disturbance reconstruction from a length-$T$ historical state-input trajectory
`traj = (x, u)` conditioned on model parameter $\vartheta \in \Theta$:
$\eta_k(\vartheta) = x_{k+1} - (A(\vartheta) x_k + B(\vartheta) u_k)$ for $k \in \mathrm{Fin}\,T$.
-/
def reconstructHorizonDisturbance (A : Θ → Matrix (Fin n) (Fin n) ℝ)
    (B : Θ → Matrix (Fin n) (Fin m) ℝ) (θ : Θ)
    (traj : (Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ)) (k : Fin T) : Fin n → ℝ :=
  reconstructDisturbance (A θ) (B θ) (traj.1 k.castSucc) (traj.1 k.succ) (traj.2 k)

/-- Curried definitional identity for `Papers.arxiv_2207_12517.reconstructHorizonDisturbance`. -/
theorem reconstructHorizonDisturbance_def (A : Θ → Matrix (Fin n) (Fin n) ℝ)
    (B : Θ → Matrix (Fin n) (Fin m) ℝ) (θ : Θ)
    (traj : (Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ)) :
    reconstructHorizonDisturbance A B θ traj = fun k : Fin T ↦
      reconstructDisturbance (A θ) (B θ) (traj.1 k.castSucc) (traj.1 k.succ) (traj.2 k) := rfl
@[simp, grind =] lemma reconstructHorizonDisturbance_apply (A : Θ → Matrix (Fin n) (Fin n) ℝ)
    (B : Θ → Matrix (Fin n) (Fin m) ℝ) (θ : Θ)
    (traj : (Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ)) (k : Fin T) :
    reconstructHorizonDisturbance A B θ traj k =
      reconstructDisturbance (A θ) (B θ) (traj.1 k.castSucc) (traj.1 k.succ) (traj.2 k) := rfl
/-- Explicit difference expansion of `Papers.arxiv_2207_12517.reconstructHorizonDisturbance` at
step $k$. -/
theorem reconstructHorizonDisturbance_eq_sub (A : Θ → Matrix (Fin n) (Fin n) ℝ)
    (B : Θ → Matrix (Fin n) (Fin m) ℝ) (θ : Θ)
    (traj : (Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ)) (k : Fin T) :
    reconstructHorizonDisturbance A B θ traj k =
      traj.1 k.succ - (A θ *ᵥ traj.1 k.castSucc + B θ *ᵥ traj.2 k) := by
  rw [reconstructHorizonDisturbance_apply, reconstructDisturbance_apply]

/-- **True-dynamics residual decomposition**: if `traj` satisfies $x_{k+1} = \bar{A} x_k +
\bar{B} u_k + \bar{\eta}_k$ for every $k \in \mathrm{Fin}\,T$, then reconstructing the disturbance
under $(A(\vartheta), B(\vartheta))$ yields $(\bar{A} - A(\vartheta)) x_k +
(\bar{B} - B(\vartheta)) u_k + \bar{\eta}_k$. -/
theorem reconstructHorizonDisturbance_of_true_step (A : Θ → Matrix (Fin n) (Fin n) ℝ)
    (B : Θ → Matrix (Fin n) (Fin m) ℝ) {Abar : Matrix (Fin n) (Fin n) ℝ}
    {Bbar : Matrix (Fin n) (Fin m) ℝ} (θ : Θ)
    {traj : (Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ)} {ηbar : Fin T → Fin n → ℝ}
    (htraj : ∀ k : Fin T, traj.1 k.succ =
      ltiDisturbanceStep Abar Bbar (traj.1 k.castSucc) (traj.2 k) (ηbar k)) (k : Fin T) :
    reconstructHorizonDisturbance A B θ traj k =
      (Abar - A θ) *ᵥ traj.1 k.castSucc + (Bbar - B θ) *ᵥ traj.2 k + ηbar k := by
  rw [reconstructHorizonDisturbance_eq_sub, htraj k, ltiDisturbanceStep_apply, sub_mulVec,
    sub_mulVec]; abel

/-- **Exact disturbance recovery at the true parameters**: if `traj` satisfies the true plant
dynamics with disturbance sequence `ηbar`, and $A(\vartheta) = \bar{A}$, $B(\vartheta) = \bar{B}$,
then `reconstructHorizonDisturbance A B θ traj = ηbar`. -/
theorem reconstructHorizonDisturbance_eq_of_true_step (A : Θ → Matrix (Fin n) (Fin n) ℝ)
    (B : Θ → Matrix (Fin n) (Fin m) ℝ) {Abar : Matrix (Fin n) (Fin n) ℝ}
    {Bbar : Matrix (Fin n) (Fin m) ℝ} {θ : Θ}
    {traj : (Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ)} {ηbar : Fin T → Fin n → ℝ}
    (htraj : ∀ k : Fin T, traj.1 k.succ =
      ltiDisturbanceStep Abar Bbar (traj.1 k.castSucc) (traj.2 k) (ηbar k))
    (hA : A θ = Abar) (hB : B θ = Bbar) :
    reconstructHorizonDisturbance A B θ traj = ηbar := by
  funext k
  rw [reconstructHorizonDisturbance_of_true_step A B θ htraj k, hA, hB, sub_self, sub_self,
    zero_mulVec, zero_mulVec, zero_add, zero_add]

/-- **Rollout reconstruction identity**: rolling out $(A(\vartheta), B(\vartheta))$ from `traj.1 0`
with inputs `traj.2` and reconstructed disturbances `reconstructHorizonDisturbance A B θ traj`
recovers the historical successor states `fun k : Fin T ↦ traj.1 k.succ`. -/
@[simp, grind =]
theorem horizonRolloutState_reconstructHorizonDisturbance (A : Θ → Matrix (Fin n) (Fin n) ℝ)
    (B : Θ → Matrix (Fin n) (Fin m) ℝ) (θ : Θ)
    (traj : (Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ)) :
    horizonRolloutState (A θ) (B θ) (traj.1 0) traj.2
        (reconstructHorizonDisturbance A B θ traj) = fun k : Fin T ↦ traj.1 k.succ := by
  have hrec : ∀ t : ℕ, (ht : t ≤ T) →
      ltiDisturbanceRollout (A θ) (B θ) (traj.1 0)
        (fun s ↦ if hs : s < T then traj.2 ⟨s, hs⟩ else 0)
        (fun s ↦ if hs : s < T then reconstructHorizonDisturbance A B θ traj ⟨s, hs⟩ else 0) t =
      traj.1 ⟨t, Nat.lt_succ_of_le ht⟩ := fun t ht ↦ by
    induction t with
    | zero => rw [ltiDisturbanceRollout_zero]; rfl
    | succ t ih =>
      have ht_lt : t < T := Nat.lt_of_succ_le ht
      rw [ltiDisturbanceRollout_succ, ih ht_lt.le]
      simp only [ht_lt, ↓reduceDIte, reconstructHorizonDisturbance_apply]
      exact ltiDisturbanceStep_reconstructDisturbance (A θ) (B θ)
        (traj.1 (⟨t, ht_lt⟩ : Fin T).castSucc) (traj.1 (⟨t, ht_lt⟩ : Fin T).succ)
        (traj.2 ⟨t, ht_lt⟩)
  funext k; rw [horizonRolloutState_apply, hrec ((k : ℕ) + 1) k.isLt]; rfl

/-- Length-$T$ historical trajectory rollout from initial state and open-loop input pair
`x₀u = (x₀, u)` under plant matrices $(\bar{A}, \bar{B})$ and disturbance sequence `ηbar`. -/
def historicalTrajectoryRollout (Abar : Matrix (Fin n) (Fin n) ℝ)
    (Bbar : Matrix (Fin n) (Fin m) ℝ)
    (x₀u : (Fin n → ℝ) × (Fin T → Fin m → ℝ)) (ηbar : Fin T → Fin n → ℝ) :
    (Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ) :=
  (Fin.cons x₀u.1 (horizonRolloutState Abar Bbar x₀u.1 x₀u.2 ηbar), x₀u.2)

/-- Definitional formula for `Papers.arxiv_2207_12517.historicalTrajectoryRollout`. -/
theorem historicalTrajectoryRollout_def (Abar : Matrix (Fin n) (Fin n) ℝ)
    (Bbar : Matrix (Fin n) (Fin m) ℝ)
    (x₀u : (Fin n → ℝ) × (Fin T → Fin m → ℝ)) (ηbar : Fin T → Fin n → ℝ) :
    historicalTrajectoryRollout Abar Bbar x₀u ηbar =
      (Fin.cons x₀u.1 (horizonRolloutState Abar Bbar x₀u.1 x₀u.2 ηbar), x₀u.2) := rfl
@[simp, grind =] lemma historicalTrajectoryRollout_fst_zero (Abar : Matrix (Fin n) (Fin n) ℝ)
    (Bbar : Matrix (Fin n) (Fin m) ℝ)
    (x₀u : (Fin n → ℝ) × (Fin T → Fin m → ℝ)) (ηbar : Fin T → Fin n → ℝ) :
    (historicalTrajectoryRollout Abar Bbar x₀u ηbar).1 0 = x₀u.1 := rfl
@[simp, grind =] lemma historicalTrajectoryRollout_fst_succ (Abar : Matrix (Fin n) (Fin n) ℝ)
    (Bbar : Matrix (Fin n) (Fin m) ℝ)
    (x₀u : (Fin n → ℝ) × (Fin T → Fin m → ℝ)) (ηbar : Fin T → Fin n → ℝ) (k : Fin T) :
    (historicalTrajectoryRollout Abar Bbar x₀u ηbar).1 k.succ =
      horizonRolloutState Abar Bbar x₀u.1 x₀u.2 ηbar k := rfl
@[simp, grind =] lemma historicalTrajectoryRollout_snd (Abar : Matrix (Fin n) (Fin n) ℝ)
    (Bbar : Matrix (Fin n) (Fin m) ℝ)
    (x₀u : (Fin n → ℝ) × (Fin T → Fin m → ℝ)) (ηbar : Fin T → Fin n → ℝ) :
    (historicalTrajectoryRollout Abar Bbar x₀u ηbar).2 = x₀u.2 := rfl

/-- Every trajectory generated by `Papers.arxiv_2207_12517.historicalTrajectoryRollout` satisfies
the one-step
plant recursion `ltiDisturbanceStep Abar Bbar` at each horizon index $k \in \mathrm{Fin}\,T$. -/
theorem historicalTrajectoryRollout_step (Abar : Matrix (Fin n) (Fin n) ℝ)
    (Bbar : Matrix (Fin n) (Fin m) ℝ)
    (x₀u : (Fin n → ℝ) × (Fin T → Fin m → ℝ)) (ηbar : Fin T → Fin n → ℝ) (k : Fin T) :
    (historicalTrajectoryRollout Abar Bbar x₀u ηbar).1 k.succ =
      ltiDisturbanceStep Abar Bbar
        ((historicalTrajectoryRollout Abar Bbar x₀u ηbar).1 k.castSucc)
        ((historicalTrajectoryRollout Abar Bbar x₀u ηbar).2 k) (ηbar k) := by
  rcases T with _ | T'
  · exact Fin.elim0 k
  · cases k using Fin.cases with
    | zero =>
      simp only [historicalTrajectoryRollout_fst_succ, Fin.castSucc_zero,
        historicalTrajectoryRollout_fst_zero, historicalTrajectoryRollout_snd,
        horizonRolloutState_zero, ltiDisturbanceStep_apply]
    | succ j =>
      simp only [historicalTrajectoryRollout_fst_succ, Fin.castSucc_succ,
        historicalTrajectoryRollout_snd, horizonRolloutState_succ, ltiDisturbanceStep_apply]

/-- Reconstructing the horizon disturbance along `historicalTrajectoryRollout Abar Bbar x₀u ηbar`
at any parameter $\bar{\vartheta}$ with $(A(\bar{\vartheta}), B(\bar{\vartheta})) =
(\bar{A}, \bar{B})$ recovers `ηbar`. -/
theorem reconstructHorizonDisturbance_historicalTrajectoryRollout
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    {Abar : Matrix (Fin n) (Fin n) ℝ} {Bbar : Matrix (Fin n) (Fin m) ℝ} {θbar : Θ}
    (hA : A θbar = Abar) (hB : B θbar = Bbar)
    (x₀u : (Fin n → ℝ) × (Fin T → Fin m → ℝ)) (ηbar : Fin T → Fin n → ℝ) :
    reconstructHorizonDisturbance A B θbar (historicalTrajectoryRollout Abar Bbar x₀u ηbar) =
      ηbar :=
  reconstructHorizonDisturbance_eq_of_true_step A B
    (historicalTrajectoryRollout_step Abar Bbar x₀u ηbar) hA hB

/-- Single-scenario map transforming $(\vartheta, (\boldsymbol{x}, \boldsymbol{u}))$ into
$(\vartheta, \mathrm{reconstructHorizonDisturbance}\,A\,B\,\vartheta\,(\boldsymbol{x},
\boldsymbol{u}))$. -/
def algo1SingleSample (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (p : Θ × ((Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ))) : Θ × (Fin T → Fin n → ℝ) :=
  (p.1, reconstructHorizonDisturbance A B p.1 p.2)
/-- Curried definitional identity for `Papers.arxiv_2207_12517.algo1SingleSample`. -/
theorem algo1SingleSample_def (A : Θ → Matrix (Fin n) (Fin n) ℝ)
    (B : Θ → Matrix (Fin n) (Fin m) ℝ) :
    algo1SingleSample (T := T) A B = fun p ↦ (p.1, reconstructHorizonDisturbance A B p.1 p.2) :=
  rfl
@[simp, grind =] lemma algo1SingleSample_apply (A : Θ → Matrix (Fin n) (Fin n) ℝ)
    (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (p : Θ × ((Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ))) :
    algo1SingleSample A B p = (p.1, reconstructHorizonDisturbance A B p.1 p.2) := rfl

/-- Sequential $N$-scenario map applying `Papers.arxiv_2207_12517.algo1SingleSample`
coordinatewise across $N$
parameter-trajectory pairs. -/
def algo1SequentialSample {N : ℕ} (A : Θ → Matrix (Fin n) (Fin n) ℝ)
    (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (samples : Fin N → Θ × ((Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ))) :
    Fin N → Θ × (Fin T → Fin n → ℝ) := fun i ↦ algo1SingleSample A B (samples i)
/-- Curried definitional identity for `Papers.arxiv_2207_12517.algo1SequentialSample`. -/
theorem algo1SequentialSample_def {N : ℕ} (A : Θ → Matrix (Fin n) (Fin n) ℝ)
    (B : Θ → Matrix (Fin n) (Fin m) ℝ) :
    algo1SequentialSample (N := N) (T := T) A B = fun samples i ↦
      algo1SingleSample A B (samples i) := rfl
@[simp, grind =] lemma algo1SequentialSample_apply {N : ℕ} (A : Θ → Matrix (Fin n) (Fin n) ℝ)
    (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (samples : Fin N → Θ × ((Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ))) (i : Fin N) :
    algo1SequentialSample A B samples i = algo1SingleSample A B (samples i) := rfl

/-- Continuity of `reconstructHorizonDisturbance A B θ` for any fixed $\vartheta \in \Theta$. -/
theorem continuous_reconstructHorizonDisturbance (A : Θ → Matrix (Fin n) (Fin n) ℝ)
    (B : Θ → Matrix (Fin n) (Fin m) ℝ) (θ : Θ) :
    Continuous (reconstructHorizonDisturbance (T := T) A B θ) := by
  refine continuous_pi fun k ↦ continuous_pi fun i ↦ ?_
  have heq : (fun traj : (Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ) ↦
      reconstructHorizonDisturbance A B θ traj k i) =
      fun traj ↦ traj.1 k.succ i - ((∑ j : Fin n, A θ i j * traj.1 k.castSucc j) +
        ∑ l : Fin m, B θ i l * traj.2 k l) := by
    ext traj; rw [reconstructHorizonDisturbance_eq_sub]; simp [mulVec, dotProduct]
  rw [heq]
  have hx_succ : Continuous (fun traj : (Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ) ↦
      traj.1 k.succ i) :=
    (continuous_apply i).comp ((continuous_apply k.succ).comp continuous_fst)
  have hAx : Continuous (fun traj : (Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ) ↦
      ∑ j : Fin n, A θ i j * traj.1 k.castSucc j) :=
    continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul
      ((continuous_apply j).comp ((continuous_apply k.castSucc).comp continuous_fst))
  have hBu : Continuous (fun traj : (Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ) ↦
      ∑ l : Fin m, B θ i l * traj.2 k l) :=
    continuous_finsetSum Finset.univ fun l _ ↦ continuous_const.mul
      ((continuous_apply l).comp ((continuous_apply k).comp continuous_snd))
  exact hx_succ.sub (hAx.add hBu)

/-- For fixed $\vartheta \in \Theta$, `reconstructHorizonDisturbance A B θ` is Borel measurable. -/
theorem measurable_reconstructHorizonDisturbance (A : Θ → Matrix (Fin n) (Fin n) ℝ)
    (B : Θ → Matrix (Fin n) (Fin m) ℝ) (θ : Θ) :
    Measurable (reconstructHorizonDisturbance (T := T) A B θ) :=
  (continuous_reconstructHorizonDisturbance A B θ).measurable

/-- Continuity of `Function.uncurry (historicalTrajectoryRollout Abar Bbar)`. -/
theorem continuous_uncurry_historicalTrajectoryRollout (Abar : Matrix (Fin n) (Fin n) ℝ)
    (Bbar : Matrix (Fin n) (Fin m) ℝ) :
    Continuous (Function.uncurry (historicalTrajectoryRollout (T := T) Abar Bbar)) := by
  have hroll : Continuous (fun q : ((Fin n → ℝ) × (Fin T → Fin m → ℝ)) × (Fin T → Fin n → ℝ) ↦
      horizonRolloutState Abar Bbar q.1.1 q.1.2 q.2) := by
    simp_rw [horizonRolloutState_eq_predF_add_predG_add_predH]
    exact (((LinearMap.continuous_of_finiteDimensional (predF Abar T)).comp
      (continuous_fst.comp continuous_fst)).add
      ((LinearMap.continuous_of_finiteDimensional (predG Abar Bbar T)).comp
        (continuous_snd.comp continuous_fst))).add
      ((LinearMap.continuous_of_finiteDimensional (predH Abar T)).comp continuous_snd)
  refine Continuous.prodMk (continuous_pi fun j ↦ ?_) (continuous_snd.comp continuous_fst)
  cases j using Fin.cases with
  | zero => exact continuous_fst.comp continuous_fst
  | succ k => exact (continuous_apply k).comp hroll

/-- Borel measurability of `Function.uncurry (historicalTrajectoryRollout Abar Bbar)`. -/
theorem measurable_uncurry_historicalTrajectoryRollout (Abar : Matrix (Fin n) (Fin n) ℝ)
    (Bbar : Matrix (Fin n) (Fin m) ℝ) :
    Measurable (Function.uncurry (historicalTrajectoryRollout (T := T) Abar Bbar)) :=
  (continuous_uncurry_historicalTrajectoryRollout Abar Bbar).measurable

end HistoricalDisturbanceReconstruction

section SequentialSamplingKernel
variable {Θ : Type*} [MeasurableSpace Θ] {n m T : ℕ}

/-- Joint measurability of `Function.uncurry (reconstructHorizonDisturbance A B)` when $A$ and $B$
are measurable matrix-valued maps on $\Theta$. -/
theorem measurable_uncurry_reconstructHorizonDisturbance
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    (hA : Measurable A) (hB : Measurable B) :
    Measurable (Function.uncurry (reconstructHorizonDisturbance (T := T) A B)) := by
  refine Measurable.of_eval fun k ↦ Measurable.of_eval fun i ↦ ?_
  have heq : (fun p : Θ × ((Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ)) ↦
      Function.uncurry (reconstructHorizonDisturbance A B) p k i) =
      fun p ↦ p.2.1 k.succ i - ((∑ j : Fin n, A p.1 i j * p.2.1 k.castSucc j) +
        ∑ l : Fin m, B p.1 i l * p.2.2 k l) := by
    ext p; rw [Function.uncurry_apply_pair, reconstructHorizonDisturbance_eq_sub]
    simp [mulVec, dotProduct]
  rw [heq]
  have hx_succ : Measurable (fun p : Θ × ((Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ)) ↦
      p.2.1 k.succ i) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply k.succ).comp
      (measurable_fst.comp measurable_snd))
  have hAx : Measurable (fun p : Θ × ((Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ)) ↦
      ∑ j : Fin n, A p.1 i j * p.2.1 k.castSucc j) :=
    Finset.measurable_fun_sum Finset.univ fun j _ ↦
      ((hA.comp measurable_fst).eval_matrix).mul
        ((measurable_pi_apply j).comp ((measurable_pi_apply k.castSucc).comp
          (measurable_fst.comp measurable_snd)))
  have hBu : Measurable (fun p : Θ × ((Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ)) ↦
      ∑ l : Fin m, B p.1 i l * p.2.2 k l) :=
    Finset.measurable_fun_sum Finset.univ fun l _ ↦
      ((hB.comp measurable_fst).eval_matrix).mul
        ((measurable_pi_apply l).comp ((measurable_pi_apply k).comp
          (measurable_snd.comp measurable_snd)))
  exact hx_succ.sub (hAx.add hBu)

/-- Measurability of `Papers.arxiv_2207_12517.algo1SingleSample` when $A$ and $B$ are measurable
on $\Theta$. -/
theorem measurable_algo1SingleSample {A : Θ → Matrix (Fin n) (Fin n) ℝ}
    {B : Θ → Matrix (Fin n) (Fin m) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (algo1SingleSample (T := T) A B) :=
  measurable_fst.prodMk (measurable_uncurry_reconstructHorizonDisturbance hA hB)

/-- Conditional residual Markov kernel $\mathbb{P}_{\boldsymbol{\eta} \mid \vartheta}$ induced by
pushing a historical trajectory law `P_hist` forward along `reconstructHorizonDisturbance A B θ` for
each sampled parameter $\vartheta \in \Theta$. -/
noncomputable def historicalResidualKernel {A : Θ → Matrix (Fin n) (Fin n) ℝ}
    {B : Θ → Matrix (Fin n) (Fin m) ℝ} (hA : Measurable A) (hB : Measurable B)
    (P_hist : Measure ((Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ)))
    [IsProbabilityMeasure P_hist] : Kernel Θ (Fin T → Fin n → ℝ) where
  toFun θ := P_hist.map (reconstructHorizonDisturbance A B θ)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hcoe : (fun θ : Θ ↦ P_hist.map (reconstructHorizonDisturbance A B θ) s) =
        fun θ : Θ ↦ P_hist (Prod.mk θ ⁻¹'
          (Function.uncurry (reconstructHorizonDisturbance A B) ⁻¹' s)) := by
      ext θ; rw [Measure.map_apply (measurable_reconstructHorizonDisturbance A B θ) hs]; rfl
    rw [hcoe]
    exact measurable_measure_prodMk_left
      ((measurable_uncurry_reconstructHorizonDisturbance hA hB) hs)

/-- Definitional underlying function characterization for
`Papers.arxiv_2207_12517.historicalResidualKernel`. -/
theorem historicalResidualKernel_def {A : Θ → Matrix (Fin n) (Fin n) ℝ}
    {B : Θ → Matrix (Fin n) (Fin m) ℝ} (hA : Measurable A) (hB : Measurable B)
    (P_hist : Measure ((Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ)))
    [IsProbabilityMeasure P_hist] :
    (historicalResidualKernel hA hB P_hist : Θ → Measure (Fin T → Fin n → ℝ)) =
      fun θ ↦ P_hist.map (reconstructHorizonDisturbance A B θ) := rfl
@[simp, grind =] lemma historicalResidualKernel_apply {A : Θ → Matrix (Fin n) (Fin n) ℝ}
    {B : Θ → Matrix (Fin n) (Fin m) ℝ} (hA : Measurable A) (hB : Measurable B)
    (P_hist : Measure ((Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ)))
    [IsProbabilityMeasure P_hist] (θ : Θ) :
    historicalResidualKernel hA hB P_hist θ =
      P_hist.map (reconstructHorizonDisturbance A B θ) := rfl

/-- `Papers.arxiv_2207_12517.historicalResidualKernel` is a Markov probability kernel whenever
`P_hist` is a
probability measure. -/
instance instIsMarkovKernelHistoricalResidualKernel {A : Θ → Matrix (Fin n) (Fin n) ℝ}
    {B : Θ → Matrix (Fin n) (Fin m) ℝ} (hA : Measurable A) (hB : Measurable B)
    (P_hist : Measure ((Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ)))
    [IsProbabilityMeasure P_hist] :
    IsMarkovKernel (historicalResidualKernel hA hB P_hist) where
  isProbabilityMeasure θ := by
    rw [historicalResidualKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_reconstructHorizonDisturbance A B θ).aemeasurable).mpr inferInstance

/-- **Single-scenario exact semidirect-product law**: pushing the independent product measure
`P_θ.prod P_hist` forward along `algo1SingleSample A B` yields the semidirect product measure
`P_θ ⊗ₘ historicalResidualKernel hA hB P_hist`. -/
theorem map_algo1SingleSample_prod {A : Θ → Matrix (Fin n) (Fin n) ℝ}
    {B : Θ → Matrix (Fin n) (Fin m) ℝ} (hA : Measurable A) (hB : Measurable B)
    (P_θ : Measure Θ) [SFinite P_θ]
    (P_hist : Measure ((Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ)))
    [IsProbabilityMeasure P_hist] :
    (P_θ.prod P_hist).map (algo1SingleSample A B) =
      P_θ ⊗ₘ historicalResidualKernel hA hB P_hist := by
  ext s hs
  have hmeas := measurable_algo1SingleSample (T := T) hA hB
  rw [Measure.map_apply hmeas hs, Measure.prod_apply (hmeas hs), Measure.compProd_apply hs]
  refine lintegral_congr fun θ ↦ ?_
  rw [historicalResidualKernel_apply,
    Measure.map_apply (measurable_reconstructHorizonDisturbance A B θ) (measurable_prodMk_left hs)]
  rfl

/-- **$N$-scenario i.i.d. semidirect-product law**: pushing the $N$-fold product law
`Measure.pi fun _ : Fin N ↦ P_θ.prod P_hist` forward along `algo1SequentialSample A B` yields the
exact $N$-fold i.i.d. product law of `P_θ ⊗ₘ historicalResidualKernel hA hB P_hist`. -/
theorem map_algo1SequentialSample_pi {N : ℕ} {A : Θ → Matrix (Fin n) (Fin n) ℝ}
    {B : Θ → Matrix (Fin n) (Fin m) ℝ} (hA : Measurable A) (hB : Measurable B)
    (P_θ : Measure Θ) [IsFiniteMeasure P_θ]
    (P_hist : Measure ((Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ)))
    [IsProbabilityMeasure P_hist] :
    (Measure.pi fun _ : Fin N ↦ P_θ.prod P_hist).map (algo1SequentialSample A B) =
      Measure.pi fun _ : Fin N ↦ (P_θ ⊗ₘ historicalResidualKernel hA hB P_hist) := by
  rw [algo1SequentialSample_def,
    Measure.pi_map_pi (fun _ ↦ (measurable_algo1SingleSample hA hB).aemeasurable)]
  simp_rw [map_algo1SingleSample_prod hA hB P_θ P_hist]

/-- **Ground-truth kernel recovery at $\bar{\vartheta}$**: if `P_hist` is generated by rolling out
the true plant $(\bar{A}, \bar{B})$ from an independent initial-state/input law `P_init` and true
disturbance-sequence law `P_η_seq`, then evaluating `historicalResidualKernel` at any parameter
$\bar{\vartheta}$ with $A(\bar{\vartheta}) = \bar{A}$ and $B(\bar{\vartheta}) = \bar{B}$ recovers
the exact disturbance law `P_η_seq`. -/
theorem historicalResidualKernel_apply_true_param {A : Θ → Matrix (Fin n) (Fin n) ℝ}
    {B : Θ → Matrix (Fin n) (Fin m) ℝ} (hA : Measurable A) (hB : Measurable B)
    {Abar : Matrix (Fin n) (Fin n) ℝ} {Bbar : Matrix (Fin n) (Fin m) ℝ} {θbar : Θ}
    (hAbar : A θbar = Abar) (hBbar : B θbar = Bbar)
    (P_init : Measure ((Fin n → ℝ) × (Fin T → Fin m → ℝ))) [IsProbabilityMeasure P_init]
    (P_η_seq : Measure (Fin T → Fin n → ℝ)) [IsProbabilityMeasure P_η_seq]
    {P_hist : Measure ((Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ))}
    [IsProbabilityMeasure P_hist]
    (hP_hist : P_hist =
      (P_init.prod P_η_seq).map (Function.uncurry (historicalTrajectoryRollout Abar Bbar))) :
    historicalResidualKernel hA hB P_hist θbar = P_η_seq := by
  rw [historicalResidualKernel_apply, hP_hist,
    Measure.map_map (measurable_reconstructHorizonDisturbance A B θbar)
      (measurable_uncurry_historicalTrajectoryRollout Abar Bbar)]
  have hcomp : reconstructHorizonDisturbance (T := T) A B θbar ∘
      Function.uncurry (historicalTrajectoryRollout (T := T) Abar Bbar) = Prod.snd := by
    funext ⟨x₀u, ηbar⟩
    exact reconstructHorizonDisturbance_historicalTrajectoryRollout A B hAbar hBbar x₀u ηbar
  rw [hcomp, Measure.map_snd_prod, measure_univ, one_smul]

end SequentialSamplingKernel

/-! ### 2. Empirical bootstrap and least-squares LTI identification -/

section LTILeastSquaresIdentification

/-- Canonical $\mathbb{R}$-linear equivalence between pairs of LTI state/input matrices
`(A, B) : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ` and horizontal block matrices
`[A  B] : Matrix (Fin n) (Fin n ⊕ Fin m) ℝ`. -/
def ltiCompoundMatrixEquiv (n m : ℕ) :
    (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) ≃ₗ[ℝ]
      Matrix (Fin n) (Fin n ⊕ Fin m) ℝ where
  toFun AB := Matrix.of fun i ↦ Sum.elim (AB.1 i) (AB.2 i)
  invFun K := (Matrix.of fun i j ↦ K i (Sum.inl j), Matrix.of fun i j ↦ K i (Sum.inr j))
  left_inv _ := by ext <;> rfl
  right_inv K := by ext i (j | j) <;> rfl
  map_add' _ _ := by ext i (j | j) <;> rfl
  map_smul' _ _ := by ext i (j | j) <;> rfl

/-- Underlying forward map formula for `Papers.arxiv_2207_12517.ltiCompoundMatrixEquiv`. -/
theorem ltiCompoundMatrixEquiv_def (n m : ℕ)
    (AB : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :
    ltiCompoundMatrixEquiv n m AB = Matrix.of fun i ↦ Sum.elim (AB.1 i) (AB.2 i) := rfl
@[simp, grind =] lemma ltiCompoundMatrixEquiv_apply_inl {n m : ℕ}
    (AB : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) (i j : Fin n) :
    ltiCompoundMatrixEquiv n m AB i (Sum.inl j) = AB.1 i j := rfl
@[simp, grind =] lemma ltiCompoundMatrixEquiv_apply_inr {n m : ℕ}
    (AB : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    ltiCompoundMatrixEquiv n m AB i (Sum.inr j) = AB.2 i j := rfl
@[simp, grind =] lemma ltiCompoundMatrixEquiv_symm_fst_apply {n m : ℕ}
    (K : Matrix (Fin n) (Fin n ⊕ Fin m) ℝ) (i j : Fin n) :
    ((ltiCompoundMatrixEquiv n m).symm K).1 i j = K i (Sum.inl j) := rfl
@[simp, grind =] lemma ltiCompoundMatrixEquiv_symm_snd_apply {n m : ℕ}
    (K : Matrix (Fin n) (Fin n ⊕ Fin m) ℝ) (i : Fin n) (j : Fin m) :
    ((ltiCompoundMatrixEquiv n m).symm K).2 i j = K i (Sum.inr j) := rfl

/-- Multiplying the compound matrix `ltiCompoundMatrixEquiv n m (A, B)` by the stacked state-input
vector `Sum.elim x u` yields `A *ᵥ x + B *ᵥ u`. -/
@[simp, grind =]
theorem ltiCompoundMatrixEquiv_mulVec_sumElim {n m : ℕ}
    (AB : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    ltiCompoundMatrixEquiv n m AB *ᵥ Sum.elim x u = AB.1 *ᵥ x + AB.2 *ᵥ u := by
  ext i; simp [mulVec, dotProduct, Fintype.sum_sum_type]

/-- Squared Frobenius norm of `ltiCompoundMatrixEquiv n m (A, B)` decomposes into the sum of squared
Frobenius norms `‖A‖ ^ 2 + ‖B‖ ^ 2`. -/
theorem frobenius_norm_sq_ltiCompoundMatrixEquiv {n m : ℕ}
    (AB : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :
    ‖ltiCompoundMatrixEquiv n m AB‖ ^ 2 = ‖AB.1‖ ^ 2 + ‖AB.2‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_sq, Matrix.frobenius_norm_sq_eq_sum_sq,
    Matrix.frobenius_norm_sq_eq_sum_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Fintype.sum_sum_type]; rfl

/-- Measurability of `ltiCompoundMatrixEquiv n m`. -/
theorem measurable_ltiCompoundMatrixEquiv (n m : ℕ) : Measurable (ltiCompoundMatrixEquiv n m) :=
  Measurable.of_eval_matrix _ fun _ s ↦ by
    rcases s with _ | _
    · exact measurable_fst.eval_matrix
    · exact measurable_snd.eval_matrix
/-- Measurability of `(ltiCompoundMatrixEquiv n m).symm`. -/
theorem measurable_ltiCompoundMatrixEquiv_symm (n m : ℕ) :
    Measurable (ltiCompoundMatrixEquiv n m).symm :=
  (Measurable.of_eval_matrix _ fun _ _ ↦ measurable_id.eval_matrix).prodMk
    (Measurable.of_eval_matrix _ fun _ _ ↦ measurable_id.eval_matrix)

/-- Euclidean stacked state-input regressor $(x_j, u_j) \in \mathbb{R}^{n \oplus m}$ of sample $j$
in an identification dataset `D`. -/
noncomputable def ltiStackedRegressor {n m L : ℕ}
    (D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) (j : Fin L) :
    EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
  (EuclideanSpace.equiv (Fin n ⊕ Fin m) ℝ).symm (Sum.elim (D j).1 (D j).2.1)
/-- Definitional formula for `Papers.arxiv_2207_12517.ltiStackedRegressor`. -/
theorem ltiStackedRegressor_def {n m L : ℕ}
    (D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) (j : Fin L) :
    ltiStackedRegressor D j =
      (EuclideanSpace.equiv (Fin n ⊕ Fin m) ℝ).symm (Sum.elim (D j).1 (D j).2.1) := rfl
@[simp, grind =] lemma ltiStackedRegressor_apply_inl {n m L : ℕ}
    (D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) (j : Fin L) (i : Fin n) :
    ltiStackedRegressor D j (Sum.inl i) = (D j).1 i := rfl
@[simp, grind =] lemma ltiStackedRegressor_apply_inr {n m L : ℕ}
    (D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) (j : Fin L) (i : Fin m) :
    ltiStackedRegressor D j (Sum.inr i) = (D j).2.1 i := rfl

/-- Euclidean successor-state target $x_{+, j} \in \mathbb{R}^n$ of sample $j$ in `D`. -/
noncomputable def ltiTargetState {n m L : ℕ}
    (D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) (j : Fin L) :
    EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (D j).2.2
/-- Definitional formula for `Papers.arxiv_2207_12517.ltiTargetState`. -/
theorem ltiTargetState_def {n m L : ℕ}
    (D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) (j : Fin L) :
    ltiTargetState D j = (EuclideanSpace.equiv (Fin n) ℝ).symm (D j).2.2 := rfl
@[simp, grind =] lemma ltiTargetState_apply {n m L : ℕ}
    (D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) (j : Fin L) (i : Fin n) :
    ltiTargetState D j i = (D j).2.2 i := rfl

/-- Empirical second-moment (Gram) matrix $L^{-1} \sum_{j=1}^L z_j z_j^\top \in
M_{n \oplus m}(\mathbb{R})$ of the stacked state-input regressors $z_j = (x_j, u_j)$ in `D`. -/
noncomputable def ltiEmpiricalGram {n m L : ℕ}
    (D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := Matrix.empGram (ltiStackedRegressor D)
/-- Definitional bridge from `Papers.arxiv_2207_12517.ltiEmpiricalGram` to `Matrix.empGram`. -/
theorem ltiEmpiricalGram_def {n m L : ℕ} (D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) :
    ltiEmpiricalGram D = Matrix.empGram (ltiStackedRegressor D) := rfl
/-- `Papers.arxiv_2207_12517.ltiEmpiricalGram D` is Hermitian (symmetric). -/
theorem isHermitian_ltiEmpiricalGram {n m L : ℕ}
    (D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) : (ltiEmpiricalGram D).IsHermitian :=
  Matrix.isHermitian_empGram (ltiStackedRegressor D)
/-- `Papers.arxiv_2207_12517.ltiEmpiricalGram D` is positive semidefinite. -/
theorem posSemidef_ltiEmpiricalGram {n m L : ℕ}
    (D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) : (ltiEmpiricalGram D).PosSemidef :=
  Matrix.posSemidef_empGram (ltiStackedRegressor D)

/-- Empirical mean-squared Euclidean prediction residual
$L^{-1} \sum_{j=1}^L \|x_{+, j} - (A x_j + B u_j)\|_2^2$ of candidate LTI matrices `AB = (A, B)` on
an identification dataset `D` (`0` when `L = 0`). -/
noncomputable def ltiEmpiricalLSRisk {n m L : ℕ}
    (D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ))
    (AB : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  (L : ℝ)⁻¹ * ∑ j : Fin L, ∑ i : Fin n, ((D j).2.2 i - (AB.1 *ᵥ (D j).1 + AB.2 *ᵥ (D j).2.1) i) ^ 2
/-- Definitional formula for `Papers.arxiv_2207_12517.ltiEmpiricalLSRisk`. -/
theorem ltiEmpiricalLSRisk_def {n m L : ℕ} (D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ))
    (AB : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :
    ltiEmpiricalLSRisk D AB = (L : ℝ)⁻¹ * ∑ j : Fin L, ∑ i : Fin n,
      ((D j).2.2 i - (AB.1 *ᵥ (D j).1 + AB.2 *ᵥ (D j).2.1) i) ^ 2 := rfl
/-- Nonnegativity of `Papers.arxiv_2207_12517.ltiEmpiricalLSRisk`. -/
theorem ltiEmpiricalLSRisk_nonneg {n m L : ℕ} (D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ))
    (AB : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) : 0 ≤ ltiEmpiricalLSRisk D AB :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Exact bridge to `Matrix.empiricalMatrixRisk`**: the LTI empirical least-squares risk of
`AB = (A, B)` on `D` equals `Matrix.empiricalMatrixRisk` evaluated on `ltiStackedRegressor D`,
`ltiTargetState D`, and `ltiCompoundMatrixEquiv n m AB`. -/
theorem ltiEmpiricalLSRisk_eq_empiricalMatrixRisk {n m L : ℕ}
    (D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ))
    (AB : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :
    ltiEmpiricalLSRisk D AB =
      Matrix.empiricalMatrixRisk (ltiStackedRegressor D) (ltiTargetState D)
        (ltiCompoundMatrixEquiv n m AB) := by
  rw [ltiEmpiricalLSRisk_def, Matrix.empiricalMatrixRisk_def]
  refine congrArg ((L : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlin : (ltiCompoundMatrixEquiv n m AB).toEuclideanLin (ltiStackedRegressor D j) i =
      (AB.1 *ᵥ (D j).1 + AB.2 *ᵥ (D j).2.1) i := by simp [ltiStackedRegressor_def, toLpLin_apply]
  rw [PiLp.sub_apply, ltiTargetState_apply, hlin, Real.norm_eq_abs, sq_abs]

/-- Canonical Moore–Penrose least-squares estimator $(\hat{A}, \hat{B})$ on an identification
dataset `D`, defined by pulling `Matrix.moorePenroseLeastSquares` back across
`Papers.arxiv_2207_12517.ltiCompoundMatrixEquiv`. -/
noncomputable def ltiLeastSquaresEstimator {n m L : ℕ}
    (D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) :
    Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ :=
  (ltiCompoundMatrixEquiv n m).symm
    (Matrix.moorePenroseLeastSquares (ltiStackedRegressor D) (ltiTargetState D))

/-- Definitional formula for `Papers.arxiv_2207_12517.ltiLeastSquaresEstimator`. -/
theorem ltiLeastSquaresEstimator_def {n m L : ℕ}
    (D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) :
    ltiLeastSquaresEstimator D =
      (ltiCompoundMatrixEquiv n m).symm
        (Matrix.moorePenroseLeastSquares (ltiStackedRegressor D) (ltiTargetState D)) := rfl
@[simp, grind =] theorem ltiCompoundMatrixEquiv_ltiLeastSquaresEstimator {n m L : ℕ}
    (D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) :
    ltiCompoundMatrixEquiv n m (ltiLeastSquaresEstimator D) =
      Matrix.moorePenroseLeastSquares (ltiStackedRegressor D) (ltiTargetState D) :=
  (ltiCompoundMatrixEquiv n m).apply_symm_apply _

/-- **Global empirical least-squares optimality**: for any dataset `D` and any candidate pair
`AB = (A, B)`, `ltiLeastSquaresEstimator D` achieves empirical least-squares risk at most
`ltiEmpiricalLSRisk D AB`. -/
theorem ltiEmpiricalLSRisk_ltiLeastSquaresEstimator_le {n m L : ℕ}
    (D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ))
    (AB : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :
    ltiEmpiricalLSRisk D (ltiLeastSquaresEstimator D) ≤ ltiEmpiricalLSRisk D AB := by
  rw [ltiEmpiricalLSRisk_eq_empiricalMatrixRisk, ltiEmpiricalLSRisk_eq_empiricalMatrixRisk,
    ltiCompoundMatrixEquiv_ltiLeastSquaresEstimator]
  exact Matrix.isMinOn_empiricalMatrixRisk_moorePenroseLeastSquares
    (ltiStackedRegressor D) (ltiTargetState D) (Set.mem_univ (ltiCompoundMatrixEquiv n m AB))

/-- **Minimal Frobenius norm and uniqueness of `ltiLeastSquaresEstimator`**: among all candidate
pairs `AB = (A, B)` minimizing `ltiEmpiricalLSRisk D`, the compound matrix of
`ltiLeastSquaresEstimator D` satisfies the Pythagorean identity, has minimal Frobenius norm, and is
the unique minimizer attaining that minimal Frobenius norm. -/
theorem ltiLeastSquaresEstimator_minimal_frobenius_norm {n m L : ℕ}
    (D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ))
    {AB : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ}
    (hmin : ∀ AB' : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ,
      ltiEmpiricalLSRisk D AB ≤ ltiEmpiricalLSRisk D AB') :
    let K₀ := ltiCompoundMatrixEquiv n m (ltiLeastSquaresEstimator D)
    let K := ltiCompoundMatrixEquiv n m AB
    ‖K‖ ^ 2 = ‖K₀‖ ^ 2 + ‖K - K₀‖ ^ 2 ∧ ‖K₀‖ ≤ ‖K‖ ∧
      (‖K‖ = ‖K₀‖ → AB = ltiLeastSquaresEstimator D) := by
  have hKmin : IsMinOn (Matrix.empiricalMatrixRisk (ltiStackedRegressor D) (ltiTargetState D))
      Set.univ (ltiCompoundMatrixEquiv n m AB) := fun K' _ ↦ by
    have hle := hmin ((ltiCompoundMatrixEquiv n m).symm K')
    rwa [ltiEmpiricalLSRisk_eq_empiricalMatrixRisk, ltiEmpiricalLSRisk_eq_empiricalMatrixRisk,
      (ltiCompoundMatrixEquiv n m).apply_symm_apply] at hle
  obtain ⟨hpyth, hle, heq⟩ := Matrix.moorePenroseLeastSquares_minimal_norm
    (ltiStackedRegressor D) (ltiTargetState D) hKmin
  dsimp only; rw [ltiCompoundMatrixEquiv_ltiLeastSquaresEstimator]
  exact ⟨hpyth, hle, fun hn ↦ (ltiCompoundMatrixEquiv n m).injective
    ((heq hn).trans (ltiCompoundMatrixEquiv_ltiLeastSquaresEstimator D).symm)⟩

/-- **Exact noiseless LTI identification under persistent excitation (`Matrix.IsGramCoercive`)**:
if every transition in `D` satisfies $x_{+, j} = \bar{A} x_j + \bar{B} u_j$, and the empirical
regressor Gram matrix `ltiEmpiricalGram D` is `γ`-coercive (`Matrix.IsGramCoercive`), then
`ltiLeastSquaresEstimator D = (Abar, Bbar)`. -/
theorem ltiLeastSquaresEstimator_eq_of_noiseless_of_isGramCoercive {n m L : ℕ}
    {D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)}
    {Abar : Matrix (Fin n) (Fin n) ℝ} {Bbar : Matrix (Fin n) (Fin m) ℝ} {γ : ℝ}
    (hD : ∀ j : Fin L, (D j).2.2 = Abar *ᵥ (D j).1 + Bbar *ᵥ (D j).2.1)
    (hcoerc : Matrix.IsGramCoercive (ltiEmpiricalGram D) γ) :
    ltiLeastSquaresEstimator D = (Abar, Bbar) := by
  let Kbar := ltiCompoundMatrixEquiv n m (Abar, Bbar)
  let Khat := Matrix.moorePenroseLeastSquares (ltiStackedRegressor D) (ltiTargetState D)
  have hbar_zero :
      Matrix.empiricalMatrixRisk (ltiStackedRegressor D) (ltiTargetState D) Kbar = 0 := by
    rw [← ltiEmpiricalLSRisk_eq_empiricalMatrixRisk, ltiEmpiricalLSRisk_def]; simp [hD]
  have hbar_min :
      IsMinOn (Matrix.empiricalMatrixRisk (ltiStackedRegressor D) (ltiTargetState D))
        Set.univ Kbar := fun K _ ↦ by
    change Matrix.empiricalMatrixRisk (ltiStackedRegressor D) (ltiTargetState D) Kbar ≤
      Matrix.empiricalMatrixRisk (ltiStackedRegressor D) (ltiTargetState D) K
    rw [hbar_zero]; exact Matrix.empiricalMatrixRisk_nonneg (ltiStackedRegressor D) _ K
  have hhat_eq : Khat * ltiEmpiricalGram D =
      Matrix.empCross (ltiStackedRegressor D) (ltiTargetState D) :=
    (Matrix.isMinOn_empiricalMatrixRisk_univ_iff (ltiStackedRegressor D) (ltiTargetState D) Khat).mp
      (Matrix.isMinOn_empiricalMatrixRisk_moorePenroseLeastSquares
        (ltiStackedRegressor D) (ltiTargetState D))
  have hbar_eq : Kbar * ltiEmpiricalGram D =
      Matrix.empCross (ltiStackedRegressor D) (ltiTargetState D) :=
    (Matrix.isMinOn_empiricalMatrixRisk_univ_iff (ltiStackedRegressor D) (ltiTargetState D) Kbar).mp
      hbar_min
  have hbound : ‖Khat - Kbar‖ ≤ (γ + 0)⁻¹ *
      (‖(Matrix.empCross (ltiStackedRegressor D) (ltiTargetState D) -
          Matrix.empCross (ltiStackedRegressor D) (ltiTargetState D)) -
        Kbar * (ltiEmpiricalGram D - ltiEmpiricalGram D)‖ + 0 * ‖Kbar‖) := by
    refine Matrix.norm_sub_le_of_variational_of_isGramCoercive
      (isHermitian_ltiEmpiricalGram D) hcoerc le_rfl ?_ ?_
    · rw [zero_smul, add_zero, hhat_eq, sub_self, inner_zero_left]
    · rw [hbar_eq, sub_self, inner_zero_left]
  simp only [sub_self, Matrix.mul_zero, norm_zero, zero_mul, add_zero, mul_zero] at hbound
  have hKeq : Khat = Kbar := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hbound (norm_nonneg _)))
  change (ltiCompoundMatrixEquiv n m).symm Khat = (Abar, Bbar)
  rw [hKeq, LinearEquiv.symm_apply_apply]

/-- Borel measurability of `Papers.arxiv_2207_12517.ltiLeastSquaresEstimator` on the dataset space
`Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)`. -/
theorem measurable_ltiLeastSquaresEstimator {n m L : ℕ} :
    Measurable (ltiLeastSquaresEstimator (n := n) (m := m) (L := L)) := by
  have hZ : ∀ j : Fin L, ∀ s : Fin n ⊕ Fin m,
      Measurable (fun D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) ↦
        ltiStackedRegressor D j s) := fun j s ↦ by
    rcases s with i | i
    · exact (measurable_pi_apply i).comp (measurable_fst.comp (measurable_pi_apply j))
    · exact (measurable_pi_apply i).comp
        (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply j)))
  have hY : ∀ j : Fin L, ∀ i : Fin n,
      Measurable (fun D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) ↦
        ltiTargetState D j i) := fun j i ↦
    (measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply j)))
  have hGram : Measurable (fun D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) ↦
      Matrix.empGram (ltiStackedRegressor D)) :=
    Measurable.of_eval_matrix _ fun r c ↦ by
      simp_rw [Matrix.empGram_apply]
      exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun j _ ↦
        (hZ j r).mul (hZ j c))
  have hCross : Measurable (fun D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) ↦
      Matrix.empCross (ltiStackedRegressor D) (ltiTargetState D)) :=
    Measurable.of_eval_matrix _ fun r c ↦ by
      simp_rw [Matrix.empCross_apply]
      exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun j _ ↦
        (hY j r).mul (hZ j c))
  have hPinv : Measurable (fun D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) ↦
      (Matrix.empGram (ltiStackedRegressor D)).covariancePseudoInverse) :=
    Matrix.measurable_covariancePseudoInverse.comp hGram
  have hProd : Measurable (fun D : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) ↦
      Matrix.moorePenroseLeastSquares (ltiStackedRegressor D) (ltiTargetState D)) :=
    Measurable.of_eval_matrix _ fun _ _ ↦ by
      simp_rw [Matrix.moorePenroseLeastSquares_def, Matrix.mul_apply]
      exact Finset.measurable_fun_sum Finset.univ fun _ _ ↦
        (hCross.eval_matrix).mul (hPinv.eval_matrix)
  exact (measurable_ltiCompoundMatrixEquiv_symm n m).comp hProd

/-- Canonical $(n + m)$-sample noiseless excitation dataset probing each coordinate basis vector of
$\mathbb{R}^n \oplus \mathbb{R}^m$ for any plant matrices $(\bar{A}, \bar{B})$. -/
def canonicalExcitationDataset {n m : ℕ} (Abar : Matrix (Fin n) (Fin n) ℝ)
    (Bbar : Matrix (Fin n) (Fin m) ℝ) (j : Fin (n + m)) :
    (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) :=
  let z : Fin n ⊕ Fin m → ℝ := Pi.single (finSumFinEquiv.symm j) 1
  (fun i ↦ z (Sum.inl i), fun l ↦ z (Sum.inr l),
    Abar *ᵥ (fun i ↦ z (Sum.inl i)) + Bbar *ᵥ (fun l ↦ z (Sum.inr l)))

/-- Definitional formula for `Papers.arxiv_2207_12517.canonicalExcitationDataset`. -/
theorem canonicalExcitationDataset_def {n m : ℕ} (Abar : Matrix (Fin n) (Fin n) ℝ)
    (Bbar : Matrix (Fin n) (Fin m) ℝ) (j : Fin (n + m)) :
    canonicalExcitationDataset Abar Bbar j =
      let z : Fin n ⊕ Fin m → ℝ := Pi.single (finSumFinEquiv.symm j) 1
      (fun i ↦ z (Sum.inl i), fun l ↦ z (Sum.inr l),
        Abar *ᵥ (fun i ↦ z (Sum.inl i)) + Bbar *ᵥ (fun l ↦ z (Sum.inr l))) := rfl

/-- The empirical Gram matrix of `canonicalExcitationDataset Abar Bbar` equals
$((n + m) : \mathbb{R})^{-1} I_{n \oplus m}$, hence is $((n + m) : \mathbb{R})^{-1}$-coercive
whenever $n + m \ne 0$. -/
theorem isGramCoercive_canonicalExcitationDataset {n m : ℕ} [NeZero (n + m)]
    (Abar : Matrix (Fin n) (Fin n) ℝ) (Bbar : Matrix (Fin n) (Fin m) ℝ) :
    Matrix.IsGramCoercive (ltiEmpiricalGram (canonicalExcitationDataset Abar Bbar))
      ((n + m : ℕ) : ℝ)⁻¹ := by
  have hgram : ltiEmpiricalGram (canonicalExcitationDataset Abar Bbar) =
      ((n + m : ℕ) : ℝ)⁻¹ • (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) := by
    ext r c
    have hreg : ∀ j : Fin (n + m), ∀ s : Fin n ⊕ Fin m,
        ltiStackedRegressor (canonicalExcitationDataset Abar Bbar) j s =
          (Pi.single (finSumFinEquiv.symm j) (1 : ℝ) : Fin n ⊕ Fin m → ℝ) s := by
      intro j s; rcases s with _ | _ <;> rfl
    rw [ltiEmpiricalGram_def, Matrix.empGram_apply]; simp_rw [hreg]
    rw [Equiv.sum_comp finSumFinEquiv.symm (fun s ↦
      (Pi.single s (1 : ℝ) : Fin n ⊕ Fin m → ℝ) r *
        (Pi.single s (1 : ℝ) : Fin n ⊕ Fin m → ℝ) c)]
    by_cases hrc : r = c
    · subst hrc
      rw [Finset.sum_eq_single r (fun s _ hsr ↦ by simp [Pi.single_eq_of_ne' hsr])
        (fun h ↦ (h (Finset.mem_univ r)).elim)]; simp
    · rw [Finset.sum_eq_zero fun s _ ↦ ?_]
      · simp [Matrix.one_apply_ne hrc]
      · by_cases hsr : s = r
        · subst hsr; simp [Pi.single_eq_of_ne (Ne.symm hrc)]
        · simp [Pi.single_eq_of_ne' hsr]
  have hpos : (0 : ℝ) < ((n + m : ℕ) : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (n + m))))
  rw [hgram]; refine ⟨hpos, fun v ↦ ?_⟩
  have hsmul : (((n + m : ℕ) : ℝ)⁻¹ • (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)).toEuclideanLin
      v = ((n + m : ℕ) : ℝ)⁻¹ • v := by ext s; simp
  rw [hsmul, inner_smul_right, real_inner_self_eq_norm_sq]

/-- Non-vacuity and exact recovery: on `canonicalExcitationDataset Abar Bbar` with
`[NeZero (n + m)]`, `ltiLeastSquaresEstimator` recovers `(Abar, Bbar)`. -/
@[simp, grind =]
theorem ltiLeastSquaresEstimator_canonicalExcitationDataset {n m : ℕ} [NeZero (n + m)]
    (Abar : Matrix (Fin n) (Fin n) ℝ) (Bbar : Matrix (Fin n) (Fin m) ℝ) :
    ltiLeastSquaresEstimator (canonicalExcitationDataset Abar Bbar) = (Abar, Bbar) :=
  ltiLeastSquaresEstimator_eq_of_noiseless_of_isGramCoercive (fun _ ↦ rfl)
    (isGramCoercive_canonicalExcitationDataset Abar Bbar)

/-- Two-state benchmark system matrix $\bar{A} = \begin{bmatrix} 0.9 & 0.15 \\ 0.05 & 0.9
\end{bmatrix}$ from the numerical example. -/
noncomputable def benchmarkSystemA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 then (if (j : ℕ) = 0 then 9 / 10 else 3 / 20)
    else (if (j : ℕ) = 0 then 1 / 20 else 9 / 10)
/-- Entrywise definitional formula for `Papers.arxiv_2207_12517.benchmarkSystemA`. -/
theorem benchmarkSystemA_def (i j : Fin 2) :
    benchmarkSystemA i j =
      if (i : ℕ) = 0 then (if (j : ℕ) = 0 then 9 / 10 else 3 / 20)
      else (if (j : ℕ) = 0 then 1 / 20 else 9 / 10) := rfl
/-- Single-input benchmark input matrix $\bar{B} = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$ from the
numerical example. -/
def benchmarkSystemB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if (i : ℕ) = 0 then 0 else 1
/-- Entrywise definitional formula for `Papers.arxiv_2207_12517.benchmarkSystemB`. -/
theorem benchmarkSystemB_def (i : Fin 2) (j : Fin 1) :
    benchmarkSystemB i j = if (i : ℕ) = 0 then 0 else 1 := rfl

/-- Exact Moore–Penrose least-squares recovery of `(benchmarkSystemA, benchmarkSystemB)` on its
$3$-sample canonical excitation dataset. -/
theorem ltiLeastSquaresEstimator_benchmarkSystem :
    ltiLeastSquaresEstimator (canonicalExcitationDataset benchmarkSystemA benchmarkSystemB) =
      (benchmarkSystemA, benchmarkSystemB) :=
  ltiLeastSquaresEstimator_canonicalExcitationDataset benchmarkSystemA benchmarkSystemB

end LTILeastSquaresIdentification

section BootstrapParameterDistribution
variable {n m : ℕ}

/-- Nonparametric empirical bootstrap parameter distribution $\mathbb{P}_{\vartheta}^{\mathrm{BS}}$
on $(A, B) \in M_n(\mathbb{R}) \times M_{n \times m}(\mathbb{R})$ induced by uniform
with-replacement resampling of size $L$ from `D_Id` and applying
`Papers.arxiv_2207_12517.ltiLeastSquaresEstimator`
(`ProbabilityTheory.bootstrapLaw`). -/
noncomputable def bootstrapLTIParameterLaw {L : ℕ} [NeZero L]
    (D_Id : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) :
    Measure (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
  ProbabilityTheory.bootstrapLaw (Fin L) ltiLeastSquaresEstimator D_Id

/-- Definitional bridge from `Papers.arxiv_2207_12517.bootstrapLTIParameterLaw` to
`ProbabilityTheory.bootstrapLaw`. -/
theorem bootstrapLTIParameterLaw_def {L : ℕ} [NeZero L]
    (D_Id : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) :
    bootstrapLTIParameterLaw D_Id =
      ProbabilityTheory.bootstrapLaw (Fin L) ltiLeastSquaresEstimator D_Id := rfl
/-- Almost-everywhere measurability of `Papers.arxiv_2207_12517.ltiLeastSquaresEstimator` under
`ProbabilityTheory.bootstrapSampleLaw (Fin L) D_Id`. -/
theorem aemeasurable_ltiLeastSquaresEstimator_bootstrapSampleLaw {L : ℕ} [NeZero L]
    (D_Id : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) :
    AEMeasurable ltiLeastSquaresEstimator (ProbabilityTheory.bootstrapSampleLaw (Fin L) D_Id) :=
  measurable_ltiLeastSquaresEstimator.aemeasurable
/-- `Papers.arxiv_2207_12517.bootstrapLTIParameterLaw D_Id` is a probability measure for every
nonempty
identification dataset `D_Id` (`[NeZero L]`). -/
instance instIsProbabilityMeasureBootstrapLTIParameterLaw {L : ℕ} [NeZero L]
    (D_Id : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) :
    IsProbabilityMeasure (bootstrapLTIParameterLaw D_Id) := by
  rw [bootstrapLTIParameterLaw_def]
  exact ProbabilityTheory.isProbabilityMeasure_bootstrapLaw_of_measurable
    measurable_ltiLeastSquaresEstimator D_Id

/-- Explicit pushforward representation of `Papers.arxiv_2207_12517.bootstrapLTIParameterLaw D_Id`
under uniform
selection of resampling index maps `k : Fin L → Fin L`. -/
theorem bootstrapLTIParameterLaw_eq_map_uniformOn {L : ℕ} [NeZero L]
    (D_Id : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) :
    bootstrapLTIParameterLaw D_Id =
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin L → Fin L))).map
        (fun k : Fin L → Fin L ↦ ltiLeastSquaresEstimator (fun j ↦ D_Id (k j))) := by
  have hsel : Measurable (fun k : Fin L → Fin L ↦ fun j : Fin L ↦ D_Id (k j)) :=
    measurable_of_finite _
  rw [bootstrapLTIParameterLaw_def, ProbabilityTheory.bootstrapLaw_def,
    ProbabilityTheory.bootstrapSampleLaw_eq_map_uniformOn (Fin L) D_Id,
    Measure.map_map measurable_ltiLeastSquaresEstimator hsel]; rfl

/-- Expectation of any strongly measurable Banach-space observable $F(A, B)$ under
`Papers.arxiv_2207_12517.bootstrapLTIParameterLaw D_Id` as the exact finite average over all $L^L$
resampling
index maps `k : Fin L → Fin L`. -/
theorem integral_bootstrapLTIParameterLaw {L : ℕ} [NeZero L] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (D_Id : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ))
    {F : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ → E}
    (hF : StronglyMeasurable F) :
    ∫ AB, F AB ∂bootstrapLTIParameterLaw D_Id =
      ((L : ℝ) ^ L)⁻¹ • ∑ k : Fin L → Fin L,
        F (ltiLeastSquaresEstimator (fun j ↦ D_Id (k j))) := by
  rw [bootstrapLTIParameterLaw_def,
    ProbabilityTheory.integral_bootstrapLaw measurable_ltiLeastSquaresEstimator hF D_Id,
    Fintype.card_fin]

/-- Empirical bootstrap $N$-sample estimator map generating $N$ point estimates
$\hat{\vartheta}_{\mathrm{BS}}^i = (\hat{A}_{\mathrm{BS}}^i, \hat{B}_{\mathrm{BS}}^i)$ by applying
`Papers.arxiv_2207_12517.ltiLeastSquaresEstimator` to each bootstrapped dataset `j ↦ D_Id (idx i
j)`. -/
noncomputable def algo2BootstrapEstimators {L N : ℕ}
    (D_Id : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) (idx : Fin N → Fin L → Fin L) :
    Fin N → Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ :=
  fun i ↦ ltiLeastSquaresEstimator (fun j ↦ D_Id (idx i j))
/-- Curried definitional formula for `Papers.arxiv_2207_12517.algo2BootstrapEstimators`. -/
theorem algo2BootstrapEstimators_def {L N : ℕ}
    (D_Id : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) :
    algo2BootstrapEstimators (N := N) D_Id =
      fun idx i ↦ ltiLeastSquaresEstimator (fun j ↦ D_Id (idx i j)) := rfl
@[simp, grind =] lemma algo2BootstrapEstimators_apply {L N : ℕ}
    (D_Id : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ))
    (idx : Fin N → Fin L → Fin L) (i : Fin N) :
    algo2BootstrapEstimators D_Id idx i =
      ltiLeastSquaresEstimator (fun j ↦ D_Id (idx i j)) := rfl

/-- Pushing the $N$-fold product of `ProbabilityTheory.bootstrapSampleLaw (Fin L) D_Id` forward
coordinatewise along `Papers.arxiv_2207_12517.ltiLeastSquaresEstimator` yields the $N$-fold i.i.d.
product of
`Papers.arxiv_2207_12517.bootstrapLTIParameterLaw D_Id`. -/
theorem map_algo2BootstrapEstimators_pi_bootstrapSampleLaw {L N : ℕ} [NeZero L]
    (D_Id : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) :
    (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.bootstrapSampleLaw (Fin L) D_Id).map
        (fun D_BS i ↦ ltiLeastSquaresEstimator (D_BS i)) =
      Measure.pi fun _ : Fin N ↦ bootstrapLTIParameterLaw D_Id := by
  have hprob : ∀ _ : Fin N,
      IsProbabilityMeasure
        ((ProbabilityTheory.bootstrapSampleLaw (Fin L) D_Id).map ltiLeastSquaresEstimator) :=
    fun _ ↦ ProbabilityTheory.isProbabilityMeasure_bootstrapLaw_of_measurable
      measurable_ltiLeastSquaresEstimator D_Id
  rw [Measure.pi_map_pi (fun _ ↦ measurable_ltiLeastSquaresEstimator.aemeasurable)]; rfl

/-- **Exact $N$-sample i.i.d. law of empirical bootstrap LTI identification**: pushing the $N$-fold
uniform resampling index law `Measure.pi fun _ : Fin N ↦ uniformOn Set.univ` forward along
`algo2BootstrapEstimators D_Id` yields the exact $N$-fold i.i.d. product measure
`Measure.pi fun _ : Fin N ↦ bootstrapLTIParameterLaw D_Id`. -/
theorem map_algo2BootstrapEstimators_pi_uniformOn {L N : ℕ} [NeZero L]
    (D_Id : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) :
    (Measure.pi fun _ : Fin N ↦
        ProbabilityTheory.uniformOn (Set.univ : Set (Fin L → Fin L))).map
        (algo2BootstrapEstimators D_Id) =
      Measure.pi fun _ : Fin N ↦ bootstrapLTIParameterLaw D_Id := by
  let f : (Fin L → Fin L) → Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ :=
    fun k ↦ ltiLeastSquaresEstimator (fun j ↦ D_Id (k j))
  have hf : Measurable f := measurable_of_finite f
  have hf_map : (ProbabilityTheory.uniformOn (Set.univ : Set (Fin L → Fin L))).map f =
      bootstrapLTIParameterLaw D_Id :=
    (bootstrapLTIParameterLaw_eq_map_uniformOn D_Id).symm
  have hsigma : ∀ _ : Fin N,
      SigmaFinite ((ProbabilityTheory.uniformOn (Set.univ : Set (Fin L → Fin L))).map f) := by
    intro _; rw [hf_map]; infer_instance
  rw [algo2BootstrapEstimators_def, Measure.pi_map_pi (fun _ ↦ hf.aemeasurable)]
  simp_rw [hf_map]

/-- Combined end-to-end sequential scenario law: pairing `bootstrapLTIParameterLaw D_Id` with
`historicalResidualKernel` via `algo1SequentialSample` over $N$ independent draws produces the
$N$-fold i.i.d. semidirect-product scenario measure
`Measure.pi fun _ : Fin N ↦ (bootstrapLTIParameterLaw D_Id ⊗ₘ historicalResidualKernel ...)`. -/
theorem map_algo1SequentialSample_bootstrapLTIParameterLaw {T L N : ℕ} [NeZero L]
    (D_Id : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ))
    (P_hist : Measure ((Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ)))
    [IsProbabilityMeasure P_hist] :
    (Measure.pi fun _ : Fin N ↦ (bootstrapLTIParameterLaw D_Id).prod P_hist).map
        (algo1SequentialSample Prod.fst Prod.snd) =
      Measure.pi fun _ : Fin N ↦
        (bootstrapLTIParameterLaw D_Id ⊗ₘ
          historicalResidualKernel measurable_fst measurable_snd P_hist) :=
  map_algo1SequentialSample_pi measurable_fst measurable_snd (bootstrapLTIParameterLaw D_Id) P_hist

end BootstrapParameterDistribution

end Papers.arxiv_2207_12517
