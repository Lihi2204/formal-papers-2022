module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Julia Kalosha, "A Dynamic
   Observer for a Class of Infinite-Dimensional Vibrating Flexible Structures",
   arXiv:2211.01918, https://arxiv.org/abs/2211.01918, DOI:
   https://doi.org/10.23919/ECC57647.2023.10178223. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2211_01918.HamiltonianSystem

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2211_01918.ExponentialIndependence
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Finite-Dimensional Modal Truncations and Exponential Error Convergence

This module formalizes the $N$-mode Galerkin truncations of the infinite-dimensional Hamiltonian
control system and Luenberger observer, their projection compatibility with `StateSpace`, finite-
horizon trigonometric observability, uniform exponential decay of every $N$-mode observation error
projection, and the concrete simulation initial data and sensor configuration in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2211_01918.TruncatedStateSpace`, `Papers.arxiv_2211_01918.mkTruncatedState`,
  `Papers.arxiv_2211_01918.truncatedXi`, `Papers.arxiv_2211_01918.truncatedEta`,
  `Papers.arxiv_2211_01918.norm_truncatedStateSpace_sq`,
  `Papers.arxiv_2211_01918.norm_truncatedStateSpace_eq_sqrt`: $N$-mode Euclidean state space and
  modal energy norm.
* `Papers.arxiv_2211_01918.truncateState`, `Papers.arxiv_2211_01918.embedTruncatedState`,
  `Papers.arxiv_2211_01918.truncateState_embedTruncatedState`,
  `Papers.arxiv_2211_01918.norm_embedTruncatedState_apply`,
  `Papers.arxiv_2211_01918.norm_truncateState_le_one`,
  `Papers.arxiv_2211_01918.tendsto_norm_truncateState`: orthogonal $N$-mode truncation, isometric
  inclusion into `StateSpace`, and norm convergence as $N \to \infty$.
* `Papers.arxiv_2211_01918.truncatedA`, `Papers.arxiv_2211_01918.truncatedB`,
  `Papers.arxiv_2211_01918.truncatedC`, `Papers.arxiv_2211_01918.truncatedF`,
  `Papers.arxiv_2211_01918.truncatedErrorOp`,
  `Papers.arxiv_2211_01918.truncateState_hamiltonianOperator`,
  `Papers.arxiv_2211_01918.truncateState_inputOperator`,
  `Papers.arxiv_2211_01918.outputOperator_embedTruncatedState`,
  `Papers.arxiv_2211_01918.truncateState_observerGainOperator`,
  `Papers.arxiv_2211_01918.truncateState_errorOperator_embedTruncatedState`: truncated system and
  observer operators together with exact Galerkin projection identities.
* `Papers.arxiv_2211_01918.truncatedErrorTraj`,
  `Papers.arxiv_2211_01918.IsTruncatedPlantSolution`,
  `Papers.arxiv_2211_01918.IsTruncatedObserverSolution`,
  `Papers.arxiv_2211_01918.truncated_plant_sub_observer_eq_truncatedErrorTraj`,
  `Papers.arxiv_2211_01918.hasDerivAt_norm_truncatedErrorTraj_sq`,
  `Papers.arxiv_2211_01918.norm_truncatedErrorTraj_sq_sub_eq_integral`,
  `Papers.arxiv_2211_01918.norm_truncatedErrorTraj_anti`: truncated trajectories, control-
  independent error decoupling, and differential/integral Lyapunov dissipation identities.
* `Papers.arxiv_2211_01918.eq_zero_of_truncatedC_exp_truncatedA_eq_zero`,
  `Papers.arxiv_2211_01918.exists_exponential_decay_truncatedErrorTraj`,
  `Papers.arxiv_2211_01918.exists_exponential_decay_truncatedErrorTraj_of_forall_nat`: finite-
  horizon observability and uniform exponential convergence of $N$-mode error trajectories.
* `Papers.arxiv_2211_01918.simulationInitialSeq`,
  `Papers.arxiv_2211_01918.simulationInitialState`,
  `Papers.arxiv_2211_01918.simulationInitialState_ne_zero`,
  `Papers.arxiv_2211_01918.simulationSensorLocations`,
  `Papers.arxiv_2211_01918.simulationSensorLocations_mem_Ioo`: square-summable simulation initial
  error state $\Delta_j(0) = \delta_j(0) = 1 / ((j + 1)\,\omega_j)$ and piezoelectric sensor array.

## Source correspondence

* `root.tex`, Section VII (`\label{sec_simulations}`, lines
  530–572): $N$-mode truncated plant, observer, and error systems, Euclidean norm of $e_N(t)$,
  simulation initial data $\Delta_j(0) = \delta_j(0) = 1 / (j\,\omega_j)$ (`0`-based index
  `j + 1`), sensor locations $l_1, l_2, l_3, l_4 \in (0, 1.875)$, and exponential convergence of
  finite-dimensional error dynamics.
* `root.tex`, Section VIII (Conclusions, lines 583–586): exponential
  decay of any finite-dimensional projection of the proposed observation scheme.

## Formalization Notes

None for Sections VII and VIII.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2211_01918

/-! ### 1. $N$-Mode Truncated Hilbert Space and Orthogonal Projection from `StateSpace` -/

/-- Finite-dimensional $N$-mode state Hilbert space $\mathbb{R}^N \times \mathbb{R}^N$ equipped
with the $L^2$ product inner product. -/
abbrev TruncatedStateSpace (N : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))

/-- Constructs a truncated state vector `(ξ, η)` in `TruncatedStateSpace N`. -/
def mkTruncatedState {N : ℕ} (ξ η : EuclideanSpace ℝ (Fin N)) : TruncatedStateSpace N :=
  WithLp.toLp 2 (ξ, η)

/-- Extracts the first $N$-mode coordinate vector `ξ` from `e : TruncatedStateSpace N`. -/
def truncatedXi {N : ℕ} (e : TruncatedStateSpace N) : EuclideanSpace ℝ (Fin N) :=
  (WithLp.ofLp e).1

/-- Extracts the second $N$-mode coordinate vector `η` from `e : TruncatedStateSpace N`. -/
def truncatedEta {N : ℕ} (e : TruncatedStateSpace N) : EuclideanSpace ℝ (Fin N) :=
  (WithLp.ofLp e).2

theorem mkTruncatedState_def {N : ℕ} (ξ η : EuclideanSpace ℝ (Fin N)) :
    mkTruncatedState ξ η = WithLp.toLp 2 (ξ, η) := rfl

theorem truncatedXi_def {N : ℕ} (e : TruncatedStateSpace N) :
    truncatedXi e = (WithLp.ofLp e).1 := rfl

theorem truncatedEta_def {N : ℕ} (e : TruncatedStateSpace N) :
    truncatedEta e = (WithLp.ofLp e).2 := rfl

@[simp, grind =]
theorem truncatedXi_mkTruncatedState {N : ℕ} (ξ η : EuclideanSpace ℝ (Fin N)) :
    truncatedXi (mkTruncatedState ξ η) = ξ := rfl

@[simp, grind =]
theorem truncatedEta_mkTruncatedState {N : ℕ} (ξ η : EuclideanSpace ℝ (Fin N)) :
    truncatedEta (mkTruncatedState ξ η) = η := rfl

@[simp, grind =]
theorem mkTruncatedState_truncatedXi_truncatedEta {N : ℕ} (e : TruncatedStateSpace N) :
    mkTruncatedState (truncatedXi e) (truncatedEta e) = e := rfl

@[ext]
theorem truncatedStateSpace_ext {N : ℕ} {e f : TruncatedStateSpace N}
    (hξ : truncatedXi e = truncatedXi f) (hη : truncatedEta e = truncatedEta f) : e = f :=
  WithLp.ofLp_injective 2 (Prod.ext hξ hη)

/-- Coordinatewise extensionality on `TruncatedStateSpace N`. -/
theorem truncatedStateSpace_coord_ext {N : ℕ} {e f : TruncatedStateSpace N}
    (hξ : ∀ j : Fin N, truncatedXi e j = truncatedXi f j)
    (hη : ∀ j : Fin N, truncatedEta e j = truncatedEta f j) : e = f :=
  truncatedStateSpace_ext (PiLp.ext hξ) (PiLp.ext hη)

@[simp, grind =]
theorem truncatedXi_zero {N : ℕ} : truncatedXi (0 : TruncatedStateSpace N) = 0 := rfl

@[simp, grind =]
theorem truncatedEta_zero {N : ℕ} : truncatedEta (0 : TruncatedStateSpace N) = 0 := rfl

@[simp, grind =]
theorem mkTruncatedState_zero_zero {N : ℕ} :
    mkTruncatedState (0 : EuclideanSpace ℝ (Fin N)) 0 = 0 := rfl

@[simp, grind =]
theorem truncatedXi_add {N : ℕ} (e f : TruncatedStateSpace N) :
    truncatedXi (e + f) = truncatedXi e + truncatedXi f := rfl

@[simp, grind =]
theorem truncatedEta_add {N : ℕ} (e f : TruncatedStateSpace N) :
    truncatedEta (e + f) = truncatedEta e + truncatedEta f := rfl

@[simp, grind =]
theorem truncatedXi_sub {N : ℕ} (e f : TruncatedStateSpace N) :
    truncatedXi (e - f) = truncatedXi e - truncatedXi f := rfl

@[simp, grind =]
theorem truncatedEta_sub {N : ℕ} (e f : TruncatedStateSpace N) :
    truncatedEta (e - f) = truncatedEta e - truncatedEta f := rfl

@[simp, grind =]
theorem truncatedXi_neg {N : ℕ} (e : TruncatedStateSpace N) :
    truncatedXi (-e) = -truncatedXi e := rfl

@[simp, grind =]
theorem truncatedEta_neg {N : ℕ} (e : TruncatedStateSpace N) :
    truncatedEta (-e) = -truncatedEta e := rfl

@[simp, grind =]
theorem truncatedXi_smul {N : ℕ} (c : ℝ) (e : TruncatedStateSpace N) :
    truncatedXi (c • e) = c • truncatedXi e := rfl

@[simp, grind =]
theorem truncatedEta_smul {N : ℕ} (c : ℝ) (e : TruncatedStateSpace N) :
    truncatedEta (c • e) = c • truncatedEta e := rfl

/-- Inner product expansion on `TruncatedStateSpace N`. -/
theorem inner_truncatedStateSpace_eq {N : ℕ} (e f : TruncatedStateSpace N) :
    ⟪e, f⟫_ℝ =
      ∑ j : Fin N, (truncatedXi e j * truncatedXi f j + truncatedEta e j * truncatedEta f j) := by
  rw [WithLp.prod_inner_apply, ← truncatedXi_def, ← truncatedEta_def, ← truncatedXi_def,
    ← truncatedEta_def, PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- Squared Euclidean norm of `e : TruncatedStateSpace N` as the finite modal energy sum. -/
theorem norm_truncatedStateSpace_sq {N : ℕ} (e : TruncatedStateSpace N) :
    ‖e‖ ^ 2 = ∑ j : Fin N, ((truncatedXi e j) ^ 2 + (truncatedEta e j) ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_truncatedStateSpace_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Euclidean norm formula `‖e‖ = √(∑_{j=0}^{N-1} (Δ_j² + δ_j²))` on `TruncatedStateSpace N`. -/
theorem norm_truncatedStateSpace_eq_sqrt {N : ℕ} (e : TruncatedStateSpace N) :
    ‖e‖ = Real.sqrt (∑ j : Fin N, ((truncatedXi e j) ^ 2 + (truncatedEta e j) ^ 2)) := by
  rw [← Real.sqrt_sq (norm_nonneg e), norm_truncatedStateSpace_sq]

/-- Continuous projection `TruncatedStateSpace N →L[ℝ] EuclideanSpace ℝ (Fin N)` onto `ξ`. -/
def truncatedXiCLM (N : ℕ) : TruncatedStateSpace N →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))

/-- Continuous projection `TruncatedStateSpace N →L[ℝ] EuclideanSpace ℝ (Fin N)` onto `η`. -/
def truncatedEtaCLM (N : ℕ) : TruncatedStateSpace N →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))

@[simp]
theorem truncatedXiCLM_apply (N : ℕ) (e : TruncatedStateSpace N) :
    truncatedXiCLM N e = truncatedXi e := rfl

@[simp]
theorem truncatedEtaCLM_apply (N : ℕ) (e : TruncatedStateSpace N) :
    truncatedEtaCLM N e = truncatedEta e := rfl

/-- Continuous inclusion `EuclideanSpace ℝ (Fin N) →L[ℝ] TruncatedStateSpace N` into `ξ`. -/
def mkTruncatedStateFstCLM (N : ℕ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] TruncatedStateSpace N :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))

/-- Continuous inclusion `EuclideanSpace ℝ (Fin N) →L[ℝ] TruncatedStateSpace N` into `η`. -/
def mkTruncatedStateSndCLM (N : ℕ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] TruncatedStateSpace N :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))

/-- Coordinate truncation `SeqL2 →L[ℝ] EuclideanSpace ℝ (Fin N)` onto the first $N$ modes. -/
def truncateSeq (N : ℕ) : SeqL2 →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin N ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 (j : ℕ))

private theorem truncateSeq_apply (N : ℕ) (ξ : SeqL2) (j : Fin N) :
    truncateSeq N ξ j = ξ j := rfl

/-- Zero-padding coordinate inclusion `EuclideanSpace ℝ (Fin N) →L[ℝ] SeqL2`. -/
def embedTruncatedSeq (N : ℕ) : EuclideanSpace ℝ (Fin N) →L[ℝ] SeqL2 :=
  ∑ j : Fin N, (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 (j : ℕ)).comp
    (EuclideanSpace.proj j)

private theorem embedTruncatedSeq_eq_sum (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    embedTruncatedSeq N x = ∑ j : Fin N, lp.single 2 (j : ℕ) (x j) := by
  rw [embedTruncatedSeq, sum_apply]
  rfl

private theorem embedTruncatedSeq_apply (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) (m : ℕ) :
    embedTruncatedSeq N x m = if hm : m < N then x ⟨m, hm⟩ else 0 := by
  rw [embedTruncatedSeq_eq_sum]
  have heval := map_sum (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 m)
    (fun j : Fin N ↦ lp.single 2 (j : ℕ) (x j)) Finset.univ
  change (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 m) _ = _ at heval
  rw [show (∑ j : Fin N, lp.single 2 (j : ℕ) (x j) : SeqL2) m =
      ∑ j : Fin N, (lp.single 2 (j : ℕ) (x j) : SeqL2) m from heval]
  split_ifs with hm
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp [lp.single_apply]
    · intro j _ hne
      have hval : (j : ℕ) ≠ m := fun h ↦ hne (Fin.ext h)
      simp [lp.single_apply, hval.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hval : (j : ℕ) ≠ m := fun h ↦ hm (h ▸ j.isLt)
    simp [lp.single_apply, hval.symm]

/-- Orthogonal modal truncation operator `P_N : StateSpace →L[ℝ] TruncatedStateSpace N` extracting
the first $N$ coordinates of `(ξ, η)`. -/
def truncateState (N : ℕ) : StateSpace →L[ℝ] TruncatedStateSpace N :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearMap.comp
    (((truncateSeq N).comp stateXiCLM).prod ((truncateSeq N).comp stateEtaCLM))

theorem truncateState_def (N : ℕ) (z : StateSpace) :
    truncateState N z =
      mkTruncatedState ( (EuclideanSpace.equiv (Fin N) ℝ).symm fun j ↦ stateXi z j )
        ( (EuclideanSpace.equiv (Fin N) ℝ).symm fun j ↦ stateEta z j ) := rfl

@[simp, grind =]
theorem truncatedXi_truncateState_apply (N : ℕ) (z : StateSpace) (j : Fin N) :
    truncatedXi (truncateState N z) j = stateXi z j := rfl

@[simp, grind =]
theorem truncatedEta_truncateState_apply (N : ℕ) (z : StateSpace) (j : Fin N) :
    truncatedEta (truncateState N z) j = stateEta z j := rfl

/-- Isometric modal inclusion `J_N : TruncatedStateSpace N →L[ℝ] StateSpace` padding the first $N$
modal coordinates by zeros. -/
def embedTruncatedState (N : ℕ) : TruncatedStateSpace N →L[ℝ] StateSpace :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ SeqL2 SeqL2).symm.toContinuousLinearMap.comp
    (((embedTruncatedSeq N).comp (truncatedXiCLM N)).prod
      ((embedTruncatedSeq N).comp (truncatedEtaCLM N)))

theorem embedTruncatedState_def (N : ℕ) (e : TruncatedStateSpace N) :
    stateXi (embedTruncatedState N e) =
        (∑ j : Fin N, lp.single 2 (j : ℕ) (truncatedXi e j)) ∧
      stateEta (embedTruncatedState N e) =
        (∑ j : Fin N, lp.single 2 (j : ℕ) (truncatedEta e j)) :=
  ⟨embedTruncatedSeq_eq_sum N (truncatedXi e), embedTruncatedSeq_eq_sum N (truncatedEta e)⟩

@[simp, grind =]
theorem stateXi_embedTruncatedState_apply (N : ℕ) (e : TruncatedStateSpace N) (m : ℕ) :
    stateXi (embedTruncatedState N e) m = if hm : m < N then truncatedXi e ⟨m, hm⟩ else 0 :=
  embedTruncatedSeq_apply N (truncatedXi e) m

@[simp, grind =]
theorem stateEta_embedTruncatedState_apply (N : ℕ) (e : TruncatedStateSpace N) (m : ℕ) :
    stateEta (embedTruncatedState N e) m = if hm : m < N then truncatedEta e ⟨m, hm⟩ else 0 :=
  embedTruncatedSeq_apply N (truncatedEta e) m

theorem stateXi_embedTruncatedState_coe (N : ℕ) (e : TruncatedStateSpace N) (j : Fin N) :
    stateXi (embedTruncatedState N e) j = truncatedXi e j := by
  simp [j.isLt]

theorem stateEta_embedTruncatedState_coe (N : ℕ) (e : TruncatedStateSpace N) (j : Fin N) :
    stateEta (embedTruncatedState N e) j = truncatedEta e j := by
  simp [j.isLt]

/-- Left-inverse identity `P_N (J_N e) = e` for modal truncation and inclusion. -/
@[simp, grind =]
theorem truncateState_embedTruncatedState (N : ℕ) (e : TruncatedStateSpace N) :
    truncateState N (embedTruncatedState N e) = e :=
  truncatedStateSpace_coord_ext (fun j ↦ by simp) (fun j ↦ by simp)

/-- Hilbert-adjoint relation `⟪P_N z, e⟫ = ⟪z, J_N e⟫` between truncation and inclusion. -/
theorem inner_truncateState_eq_inner_embedTruncatedState (N : ℕ) (z : StateSpace)
    (e : TruncatedStateSpace N) :
    ⟪truncateState N z, e⟫_ℝ = ⟪z, embedTruncatedState N e⟫_ℝ := by
  rw [inner_truncatedStateSpace_eq, inner_stateSpace_eq_tsum]
  let g : ℕ → ℝ := fun m ↦
    stateXi z m * stateXi (embedTruncatedState N e) m +
      stateEta z m * stateEta (embedTruncatedState N e) m
  have hg_zero : ∀ m ∉ Finset.range N, g m = 0 := fun m hm ↦ by
    have hge : ¬ m < N := by simpa [Finset.mem_range] using hm
    simp [g, hge]
  change (∑ j : Fin N, _) = ∑' m : ℕ, g m
  rw [tsum_eq_sum hg_zero, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [g]

/-- `embedTruncatedState N` preserves the Hilbert norm: `‖J_N e‖ = ‖e‖`. -/
@[simp, grind =]
theorem norm_embedTruncatedState_apply (N : ℕ) (e : TruncatedStateSpace N) :
    ‖embedTruncatedState N e‖ = ‖e‖ := by
  have hsq : ‖embedTruncatedState N e‖ ^ 2 = ‖e‖ ^ 2 := by
    rw [norm_stateSpace_sq_eq_tsum, norm_truncatedStateSpace_sq]
    let g : ℕ → ℝ := fun m ↦
      (stateXi (embedTruncatedState N e) m) ^ 2 + (stateEta (embedTruncatedState N e) m) ^ 2
    have hg_zero : ∀ m ∉ Finset.range N, g m = 0 := fun m hm ↦ by
      have hge : ¬ m < N := by simpa [Finset.mem_range] using hm
      simp [g, hge]
    change ∑' m : ℕ, g m = _
    rw [tsum_eq_sum hg_zero, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [g]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Pointwise non-expansiveness `‖P_N e‖ ≤ ‖e‖` of modal truncation. -/
theorem norm_truncateState_apply_le (N : ℕ) (e : StateSpace) :
    ‖truncateState N e‖ ≤ ‖e‖ := by
  have hsum : Summable (fun m : ℕ ↦ (stateXi e m) ^ 2 + (stateEta e m) ^ 2) :=
    (summable_sq_seqL2 (stateXi e)).add (summable_sq_seqL2 (stateEta e))
  have hsq : ‖truncateState N e‖ ^ 2 ≤ ‖e‖ ^ 2 := by
    rw [norm_truncatedStateSpace_sq, norm_stateSpace_sq_eq_tsum]
    simp only [truncatedXi_truncateState_apply, truncatedEta_truncateState_apply]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ (stateXi e m) ^ 2 + (stateEta e m) ^ 2) N]
    exact hsum.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg e) hsq

/-- Operator-norm contractivity `‖truncateState N‖ ≤ 1`. -/
theorem norm_truncateState_le_one (N : ℕ) : ‖truncateState N‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun e ↦ by
    simpa only [one_mul] using norm_truncateState_apply_le N e

/-- Modal truncation norms converge to the full state norm as $N \to \infty$:
`‖truncateState N e‖ → ‖e‖`. -/
theorem tendsto_norm_truncateState (e : StateSpace) :
    Tendsto (fun N : ℕ ↦ ‖truncateState N e‖) atTop (𝓝 ‖e‖) := by
  let f : ℕ → ℝ := fun m ↦ (stateXi e m) ^ 2 + (stateEta e m) ^ 2
  have hf_sum : Summable f :=
    (summable_sq_seqL2 (stateXi e)).add (summable_sq_seqL2 (stateEta e))
  have hsq_tendsto : Tendsto (fun N : ℕ ↦ ‖truncateState N e‖ ^ 2) atTop (𝓝 (‖e‖ ^ 2)) := by
    have hnat : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, f m) atTop (𝓝 (∑' m : ℕ, f m)) :=
      hf_sum.hasSum.tendsto_sum_nat
    rw [← norm_stateSpace_sq_eq_tsum e] at hnat
    refine hnat.congr fun N ↦ ?_
    rw [norm_truncatedStateSpace_sq, ← Fin.sum_univ_eq_sum_range f N]
    rfl
  have hsqrt := (Real.continuous_sqrt.continuousAt (x := ‖e‖ ^ 2)).tendsto.comp hsq_tendsto
  rw [Real.sqrt_sq (norm_nonneg e)] at hsqrt
  exact hsqrt.congr fun N ↦ Real.sqrt_sq (norm_nonneg (truncateState N e))

/-! ### 2. Truncated Plant, Observer, and Error Operators and Trajectories -/

/-- Diagonal multiplication operator on `EuclideanSpace ℝ (Fin N)`. -/
def diagTruncatedOp (N : ℕ) (m : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin N ↦ m j • EuclideanSpace.proj j)

@[simp]
theorem diagTruncatedOp_apply (N : ℕ) (m : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) (j : Fin N) :
    diagTruncatedOp N m x j = m j * x j := rfl

/-- Block `2 × 2` continuous linear operator on `TruncatedStateSpace N`. -/
def blockTruncatedOp {N : ℕ}
    (P Q R S : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    TruncatedStateSpace N →L[ℝ] TruncatedStateSpace N :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearMap.comp
    ((P.comp (truncatedXiCLM N) + Q.comp (truncatedEtaCLM N)).prod
      (R.comp (truncatedXiCLM N) + S.comp (truncatedEtaCLM N)))

@[simp]
theorem truncatedXi_blockTruncatedOp {N : ℕ}
    (P Q R S : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (e : TruncatedStateSpace N) :
    truncatedXi (blockTruncatedOp P Q R S e) = P (truncatedXi e) + Q (truncatedEta e) := rfl

@[simp]
theorem truncatedEta_blockTruncatedOp {N : ℕ}
    (P Q R S : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (e : TruncatedStateSpace N) :
    truncatedEta (blockTruncatedOp P Q R S e) = R (truncatedXi e) + S (truncatedEta e) := rfl

/-- Truncated $N$-mode Hamiltonian operator `A_N` on `TruncatedStateSpace N` mapping `(ξ, η)` to
`(Ω_N η, -Ω_N ξ)`. -/
def truncatedA (N : ℕ) (ω : ℕ → ℝ) : TruncatedStateSpace N →L[ℝ] TruncatedStateSpace N :=
  blockTruncatedOp 0 (diagTruncatedOp N fun j ↦ ω j) (-diagTruncatedOp N fun j ↦ ω j) 0

theorem truncatedA_def (N : ℕ) (ω : ℕ → ℝ) (e : TruncatedStateSpace N) :
    truncatedA N ω e =
      mkTruncatedState ((EuclideanSpace.equiv (Fin N) ℝ).symm fun j ↦ ω j * truncatedEta e j)
        ((EuclideanSpace.equiv (Fin N) ℝ).symm fun j ↦ -(ω j * truncatedXi e j)) := by
  refine truncatedStateSpace_coord_ext (fun j ↦ ?_) (fun j ↦ ?_) <;>
    · rw [truncatedA]
      simp

@[simp, grind =]
theorem truncatedXi_truncatedA_apply (N : ℕ) (ω : ℕ → ℝ) (e : TruncatedStateSpace N) (j : Fin N) :
    truncatedXi (truncatedA N ω e) j = ω j * truncatedEta e j := by
  rw [truncatedA_def]; rfl

@[simp, grind =]
theorem truncatedEta_truncatedA_apply (N : ℕ) (ω : ℕ → ℝ) (e : TruncatedStateSpace N) (j : Fin N) :
    truncatedEta (truncatedA N ω e) j = -ω j * truncatedXi e j := by
  rw [truncatedA_def]
  change -(ω j * truncatedXi e j) = -ω j * truncatedXi e j
  ring

/-- Skew-symmetry `⟪A_N e, e⟫_ℝ = 0` of the truncated Hamiltonian operator. -/
theorem inner_truncatedA_self (N : ℕ) (ω : ℕ → ℝ) (e : TruncatedStateSpace N) :
    ⟪truncatedA N ω e, e⟫_ℝ = 0 := by
  rw [inner_truncatedStateSpace_eq]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [truncatedXi_truncatedA_apply, truncatedEta_truncatedA_apply]
  ring

/-- Truncated $N$-mode control input operator `B_N : ℝ^{k+1} →L[ℝ] TruncatedStateSpace N`. -/
def truncatedB (N : ℕ) {k : ℕ} (b : ℕ → Fin (k + 1) → ℝ) :
    EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] TruncatedStateSpace N :=
  (mkTruncatedStateSndCLM N).comp
    ((EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j : Fin N ↦
        ∑ i : Fin (k + 1), b j i • EuclideanSpace.proj i))

theorem truncatedB_def (N : ℕ) {k : ℕ} (b : ℕ → Fin (k + 1) → ℝ)
    (u : EuclideanSpace ℝ (Fin (k + 1))) :
    truncatedB N b u =
      mkTruncatedState 0
        ((EuclideanSpace.equiv (Fin N) ℝ).symm fun j ↦ ∑ i : Fin (k + 1), b j i * u i) := by
  refine truncatedStateSpace_coord_ext (fun _ ↦ rfl) fun j ↦ ?_
  change (∑ i : Fin (k + 1), b j i • EuclideanSpace.proj i) u = _
  simp

@[simp, grind =]
theorem truncatedXi_truncatedB (N : ℕ) {k : ℕ} (b : ℕ → Fin (k + 1) → ℝ)
    (u : EuclideanSpace ℝ (Fin (k + 1))) :
    truncatedXi (truncatedB N b u) = 0 := rfl

@[simp, grind =]
theorem truncatedEta_truncatedB_apply (N : ℕ) {k : ℕ} (b : ℕ → Fin (k + 1) → ℝ)
    (u : EuclideanSpace ℝ (Fin (k + 1))) (j : Fin N) :
    truncatedEta (truncatedB N b u) j = ∑ i : Fin (k + 1), b j i * u i := by
  rw [truncatedB_def]; rfl

/-- Truncated $N$-mode output operator `C_N : TruncatedStateSpace N →L[ℝ] ℝ^r`. -/
def truncatedC (N : ℕ) {r : ℕ} (c : Fin r → ℕ → ℝ) :
    TruncatedStateSpace N →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  ((EuclideanSpace.equiv (Fin r) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun s : Fin r ↦
      ∑ j : Fin N, c s j • EuclideanSpace.proj j)).comp (truncatedXiCLM N)

theorem truncatedC_def (N : ℕ) {r : ℕ} (c : Fin r → ℕ → ℝ) (e : TruncatedStateSpace N) :
    truncatedC N c e =
      (EuclideanSpace.equiv (Fin r) ℝ).symm fun s ↦ ∑ j : Fin N, c s j * truncatedXi e j := by
  ext s
  change (∑ j : Fin N, c s j • EuclideanSpace.proj j) (truncatedXi e) = _
  simp

@[simp, grind =]
theorem truncatedC_apply (N : ℕ) {r : ℕ} (c : Fin r → ℕ → ℝ) (e : TruncatedStateSpace N)
    (s : Fin r) :
    truncatedC N c e s = ∑ j : Fin N, c s j * truncatedXi e j := by
  rw [truncatedC_def]; rfl

/-- Truncated $N$-mode Luenberger observer gain operator `F_N : ℝ^r →L[ℝ] TruncatedStateSpace N`
with entries `f_{js} = γ_s c_{sj}` and `g_{js} = 0`. -/
def truncatedF (N : ℕ) {r : ℕ} (c : Fin r → ℕ → ℝ) (γ : Fin r → ℝ) :
    EuclideanSpace ℝ (Fin r) →L[ℝ] TruncatedStateSpace N :=
  (mkTruncatedStateFstCLM N).comp
    ((EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j : Fin N ↦
        ∑ s : Fin r, (γ s * c s j) • EuclideanSpace.proj s))

theorem truncatedF_def (N : ℕ) {r : ℕ} (c : Fin r → ℕ → ℝ) (γ : Fin r → ℝ)
    (y : EuclideanSpace ℝ (Fin r)) :
    truncatedF N c γ y =
      mkTruncatedState
        ((EuclideanSpace.equiv (Fin N) ℝ).symm fun j ↦ ∑ s : Fin r, γ s * c s j * y s) 0 := by
  refine truncatedStateSpace_coord_ext (fun j ↦ ?_) fun _ ↦ rfl
  change (∑ s : Fin r, (γ s * c s j) • EuclideanSpace.proj s) y = _
  simp

@[simp, grind =]
theorem truncatedXi_truncatedF_apply (N : ℕ) {r : ℕ} (c : Fin r → ℕ → ℝ) (γ : Fin r → ℝ)
    (y : EuclideanSpace ℝ (Fin r)) (j : Fin N) :
    truncatedXi (truncatedF N c γ y) j = ∑ s : Fin r, γ s * c s j * y s := by
  rw [truncatedF_def]; rfl

@[simp, grind =]
theorem truncatedEta_truncatedF (N : ℕ) {r : ℕ} (c : Fin r → ℕ → ℝ) (γ : Fin r → ℝ)
    (y : EuclideanSpace ℝ (Fin r)) :
    truncatedEta (truncatedF N c γ y) = 0 := rfl

/-- Truncated $N$-mode error generator `A_N - F_N C_N`. -/
def truncatedErrorOp (N : ℕ) {r : ℕ} (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ) (γ : Fin r → ℝ) :
    TruncatedStateSpace N →L[ℝ] TruncatedStateSpace N :=
  truncatedA N ω - (truncatedF N c γ).comp (truncatedC N c)

theorem truncatedErrorOp_def (N : ℕ) {r : ℕ} (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ) (γ : Fin r → ℝ) :
    truncatedErrorOp N ω c γ = truncatedA N ω - (truncatedF N c γ).comp (truncatedC N c) := rfl

@[simp, grind =]
theorem truncatedErrorOp_apply (N : ℕ) {r : ℕ} (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ) (γ : Fin r → ℝ)
    (e : TruncatedStateSpace N) :
    truncatedErrorOp N ω c γ e = truncatedA N ω e - truncatedF N c γ (truncatedC N c e) := rfl

/-- Quadratic form identity `⟪(A_N - F_N C_N) e, e⟫_ℝ = -∑ s, γ_s (C_N e)_s²`. -/
theorem inner_truncatedErrorOp_self (N : ℕ) {r : ℕ} (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ)
    (γ : Fin r → ℝ) (e : TruncatedStateSpace N) :
    ⟪truncatedErrorOp N ω c γ e, e⟫_ℝ = -∑ s : Fin r, γ s * (truncatedC N c e s) ^ 2 := by
  rw [truncatedErrorOp_apply, inner_sub_left, inner_truncatedA_self, zero_sub]
  congr 1
  rw [inner_truncatedStateSpace_eq]
  simp only [truncatedXi_truncatedF_apply, truncatedEta_truncatedF, PiLp.zero_apply, zero_mul,
    add_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hsum : ∑ j : Fin N, γ s * c s j * truncatedC N c e s * truncatedXi e j =
      γ s * truncatedC N c e s * ∑ j : Fin N, c s j * truncatedXi e j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, ← truncatedC_apply]
  ring

/-! ### Galerkin Projection Compatibility with `HamiltonianSystem` -/

/-- Every embedded $N$-mode state belongs to `hamiltonianDomain ω`. -/
theorem embedTruncatedState_mem_hamiltonianDomain (N : ℕ) (ω : ℕ → ℝ)
    (eN : TruncatedStateSpace N) :
    embedTruncatedState N eN ∈ hamiltonianDomain ω := by
  rw [mem_hamiltonianDomain_iff]
  refine summable_of_ne_finset_zero (s := Finset.range N) fun m hm ↦ ?_
  have hge : ¬ m < N := by simpa [Finset.mem_range] using hm
  simp [hge]

/-- Galerkin compatibility for the Hamiltonian operator:
`P_N (A z) = A_N (P_N z)` for every `z ∈ D(A)`. -/
theorem truncateState_hamiltonianOperator (N : ℕ) (ω : ℕ → ℝ)
    (z : (hamiltonianOperator ω).domain) :
    truncateState N (hamiltonianOperator ω z) = truncatedA N ω (truncateState N (z : StateSpace)) :=
  truncatedStateSpace_coord_ext
    (fun j ↦ by simp)
    (fun j ↦ by simp)

/-- Galerkin compatibility for the control input operator: `P_N (B u) = B_N u`. -/
theorem truncateState_inputOperator (N : ℕ) {k : ℕ} (b : ℕ → Fin (k + 1) → ℝ)
    (hb : ∀ i : Fin (k + 1), Summable (fun j : ℕ ↦ (b j i) ^ 2))
    (u : EuclideanSpace ℝ (Fin (k + 1))) :
    truncateState N (inputOperator b hb u) = truncatedB N b u :=
  truncatedStateSpace_coord_ext
    (fun j ↦ by simp)
    (fun j ↦ by simp)

/-- Galerkin compatibility for the state output operator: `C (J_N z_N) = C_N z_N`. -/
theorem outputOperator_embedTruncatedState (N : ℕ) {r : ℕ} (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) (zN : TruncatedStateSpace N) :
    outputOperator c hc (embedTruncatedState N zN) = truncatedC N c zN := by
  ext s
  rw [outputOperator_apply, truncatedC_apply]
  let g : ℕ → ℝ := fun m ↦ c s m * stateXi (embedTruncatedState N zN) m
  have hg_zero : ∀ m ∉ Finset.range N, g m = 0 := fun m hm ↦ by
    have hge : ¬ m < N := by simpa [Finset.mem_range] using hm
    simp [g, hge]
  change ∑' m : ℕ, g m = _
  rw [tsum_eq_sum hg_zero, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [g]

/-- Galerkin compatibility for the Luenberger observer gain operator: `P_N (F y) = F_N y`. -/
theorem truncateState_observerGainOperator (N : ℕ) {r : ℕ} (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) (γ : Fin r → ℝ)
    (y : EuclideanSpace ℝ (Fin r)) :
    truncateState N (observerGainOperator c hc γ y) = truncatedF N c γ y := by
  have hdef := congr_fun (observerGainOperator_def c hc γ) y
  refine truncatedStateSpace_coord_ext (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [hdef, truncatedXi_truncateState_apply, stateXi_mkState,
      observerGainSuboperator_apply_coord, truncatedXi_truncatedF_apply]
  · simp

/-- Galerkin projection of the full error operator `A - F C` onto `TruncatedStateSpace N` equals
`truncatedErrorOp N ω c γ`. -/
theorem truncateState_errorOperator_embedTruncatedState (N : ℕ) {r : ℕ} (ω : ℕ → ℝ)
    (c : Fin r → ℕ → ℝ) (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (γ : Fin r → ℝ) (eN : TruncatedStateSpace N) :
    truncateState N
        (errorOperator ω c hc γ
          ⟨embedTruncatedState N eN, embedTruncatedState_mem_hamiltonianDomain N ω eN⟩) =
      truncatedErrorOp N ω c γ eN := by
  rw [errorOperator_apply, map_sub, truncateState_hamiltonianOperator,
    truncateState_embedTruncatedState, outputOperator_embedTruncatedState,
    truncateState_observerGainOperator, truncatedErrorOp_apply]

/-! ### Truncated Error Trajectory, Plant/Observer Decoupling, and Lyapunov Identities -/

/-- Truncated $N$-mode error trajectory `e_N(t) = exp(t (A_N - F_N C_N)) e₀`. -/
def truncatedErrorTraj (N : ℕ) {r : ℕ} (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ) (γ : Fin r → ℝ)
    (e₀ : TruncatedStateSpace N) (t : ℝ) : TruncatedStateSpace N :=
  NormedSpace.exp (t • truncatedErrorOp N ω c γ) e₀

theorem truncatedErrorTraj_def (N : ℕ) {r : ℕ} (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ) (γ : Fin r → ℝ)
    (e₀ : TruncatedStateSpace N) (t : ℝ) :
    truncatedErrorTraj N ω c γ e₀ t = NormedSpace.exp (t • truncatedErrorOp N ω c γ) e₀ := rfl

@[simp, grind =]
theorem truncatedErrorTraj_zero (N : ℕ) {r : ℕ} (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ) (γ : Fin r → ℝ)
    (e₀ : TruncatedStateSpace N) :
    truncatedErrorTraj N ω c γ e₀ 0 = e₀ := by
  rw [truncatedErrorTraj_def, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_apply]

theorem truncatedErrorTraj_add (N : ℕ) {r : ℕ} (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ) (γ : Fin r → ℝ)
    (e₀ : TruncatedStateSpace N) (s t : ℝ) :
    truncatedErrorTraj N ω c γ e₀ (s + t) =
      truncatedErrorTraj N ω c γ (truncatedErrorTraj N ω c γ e₀ t) s := by
  simp only [truncatedErrorTraj_def, ContinuousLinearMap.exp_add_smul_apply]

@[simp]
theorem truncatedErrorTraj_zero_state (N : ℕ) {r : ℕ} (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ)
    (γ : Fin r → ℝ) (t : ℝ) :
    truncatedErrorTraj N ω c γ 0 t = 0 :=
  map_zero _

/-- Exact time derivative `ė_N(t) = (A_N - F_N C_N) e_N(t)` of `truncatedErrorTraj`. -/
theorem hasDerivAt_truncatedErrorTraj (N : ℕ) {r : ℕ} (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ)
    (γ : Fin r → ℝ) (e₀ : TruncatedStateSpace N) (t : ℝ) :
    HasDerivAt (truncatedErrorTraj N ω c γ e₀)
      (truncatedErrorOp N ω c γ (truncatedErrorTraj N ω c γ e₀ t)) t := by
  have hd := (hasDerivAt_exp_smul_const' (truncatedErrorOp N ω c γ) t).clm_apply
    (hasDerivAt_const t e₀)
  exact hd.congr_deriv (by simp [truncatedErrorTraj_def])

/-- Classical ODE solution predicate on `[0, ∞)` for the truncated $N$-mode plant
`ż_N(t) = A_N z_N(t) + B_N u(t)`. -/
def IsTruncatedPlantSolution (N : ℕ) {k : ℕ} (ω : ℕ → ℝ) (b : ℕ → Fin (k + 1) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin (k + 1))) (zN : ℝ → TruncatedStateSpace N) : Prop :=
  ContinuousOn zN (Set.Ici 0) ∧
    ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt zN (truncatedA N ω (zN t) + truncatedB N b (u t)) (Set.Ici 0) t

theorem isTruncatedPlantSolution_def (N : ℕ) {k : ℕ} (ω : ℕ → ℝ) (b : ℕ → Fin (k + 1) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin (k + 1))) (zN : ℝ → TruncatedStateSpace N) :
    IsTruncatedPlantSolution N ω b u zN =
      (ContinuousOn zN (Set.Ici 0) ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt zN (truncatedA N ω (zN t) + truncatedB N b (u t)) (Set.Ici 0) t) := rfl

@[simp, grind =]
theorem isTruncatedPlantSolution_iff {N k : ℕ} {ω : ℕ → ℝ} {b : ℕ → Fin (k + 1) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin (k + 1))} {zN : ℝ → TruncatedStateSpace N} :
    IsTruncatedPlantSolution N ω b u zN ↔
      ContinuousOn zN (Set.Ici 0) ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt zN (truncatedA N ω (zN t) + truncatedB N b (u t)) (Set.Ici 0) t :=
  Iff.rfl

/-- Classical ODE solution predicate on `[0, ∞)` for the truncated $N$-mode Luenberger observer
`ż̄_N(t) = (A_N - F_N C_N) z̄_N(t) + B_N u(t) + F_N y(t)`. -/
def IsTruncatedObserverSolution (N : ℕ) {k r : ℕ} (ω : ℕ → ℝ) (b : ℕ → Fin (k + 1) → ℝ)
    (c : Fin r → ℕ → ℝ) (γ : Fin r → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin (k + 1)))
    (y : ℝ → EuclideanSpace ℝ (Fin r)) (zBarN : ℝ → TruncatedStateSpace N) : Prop :=
  ContinuousOn zBarN (Set.Ici 0) ∧
    ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt zBarN
        (truncatedErrorOp N ω c γ (zBarN t) + truncatedB N b (u t) + truncatedF N c γ (y t))
        (Set.Ici 0) t

theorem isTruncatedObserverSolution_def (N : ℕ) {k r : ℕ} (ω : ℕ → ℝ) (b : ℕ → Fin (k + 1) → ℝ)
    (c : Fin r → ℕ → ℝ) (γ : Fin r → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin (k + 1)))
    (y : ℝ → EuclideanSpace ℝ (Fin r)) (zBarN : ℝ → TruncatedStateSpace N) :
    IsTruncatedObserverSolution N ω b c γ u y zBarN =
      (ContinuousOn zBarN (Set.Ici 0) ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt zBarN
            (truncatedErrorOp N ω c γ (zBarN t) + truncatedB N b (u t) + truncatedF N c γ (y t))
            (Set.Ici 0) t) := rfl

@[simp, grind =]
theorem isTruncatedObserverSolution_iff {N k r : ℕ} {ω : ℕ → ℝ} {b : ℕ → Fin (k + 1) → ℝ}
    {c : Fin r → ℕ → ℝ} {γ : Fin r → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin (k + 1))}
    {y : ℝ → EuclideanSpace ℝ (Fin r)} {zBarN : ℝ → TruncatedStateSpace N} :
    IsTruncatedObserverSolution N ω b c γ u y zBarN ↔
      ContinuousOn zBarN (Set.Ici 0) ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt zBarN
            (truncatedErrorOp N ω c γ (zBarN t) + truncatedB N b (u t) + truncatedF N c γ (y t))
            (Set.Ici 0) t := Iff.rfl

/-- Unforced truncated plant flow `t ↦ exp(t A_N) z₀` satisfies `IsTruncatedPlantSolution`. -/
theorem isTruncatedPlantSolution_exp_zero_control (N : ℕ) {k : ℕ} (ω : ℕ → ℝ)
    (b : ℕ → Fin (k + 1) → ℝ) (z₀ : TruncatedStateSpace N) :
    IsTruncatedPlantSolution N ω b (fun _ ↦ 0)
      (fun t ↦ NormedSpace.exp (t • truncatedA N ω) z₀) := by
  refine ⟨((differentiable_exp_smul_const ℝ (truncatedA N ω)).continuous.clm_apply
      continuous_const).continuousOn, fun t _ ↦ ?_⟩
  have hd := (hasDerivAt_exp_smul_const' (truncatedA N ω) t).clm_apply (hasDerivAt_const t z₀)
  exact hd.hasDerivWithinAt.congr_deriv (by simp)

/-- Control-independent decoupling of the truncated observation error: for any plant solution `zN`
and observer solution `zBarN` driven by the plant output `t ↦ C_N (zN t)` and identical control `u`,
`zN t - zBarN t = truncatedErrorTraj N ω c γ (zN 0 - zBarN 0) t` for all `t ≥ 0`. -/
theorem truncated_plant_sub_observer_eq_truncatedErrorTraj {N k r : ℕ} {ω : ℕ → ℝ}
    {b : ℕ → Fin (k + 1) → ℝ} {c : Fin r → ℕ → ℝ} {γ : Fin r → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin (k + 1))} {zN zBarN : ℝ → TruncatedStateSpace N}
    (hzN : IsTruncatedPlantSolution N ω b u zN)
    (hzBarN : IsTruncatedObserverSolution N ω b c γ u (fun t ↦ truncatedC N c (zN t)) zBarN)
    {t : ℝ} (ht : 0 ≤ t) :
    zN t - zBarN t = truncatedErrorTraj N ω c γ (zN 0 - zBarN 0) t := by
  let eN : ℝ → TruncatedStateSpace N := fun s ↦ zN s - zBarN s
  have he_cont : ContinuousOn eN (Set.Ici 0) := hzN.1.sub hzBarN.1
  have he_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt eN (truncatedErrorOp N ω c γ (eN s)) (Set.Ici s) s := fun s hs ↦ by
    have hd := (hzN.2 s hs).sub (hzBarN.2 s hs)
    have hsub : Set.Ici s ⊆ Set.Ici (0 : ℝ) := Set.Ici_subset_Ici.mpr hs
    refine (hd.mono hsub).congr_deriv ?_
    simp only [eN, map_sub, truncatedErrorOp_apply]
    abel
  exact ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt he_cont he_deriv ht

/-- Differential Lyapunov energy dissipation identity for `truncatedErrorTraj`:
`d/dt ‖e_N(t)‖² = -2 ∑ s, γ_s (C_N e_N(t))_s²`. -/
theorem hasDerivAt_norm_truncatedErrorTraj_sq (N : ℕ) {r : ℕ} (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ)
    (γ : Fin r → ℝ) (e₀ : TruncatedStateSpace N) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ‖truncatedErrorTraj N ω c γ e₀ τ‖ ^ 2)
      (-2 * ∑ s : Fin r, γ s * (truncatedC N c (truncatedErrorTraj N ω c γ e₀ t) s) ^ 2) t := by
  have hd := hasDerivAt_truncatedErrorTraj N ω c γ e₀ t
  have hinner := hd.inner ℝ hd
  have hfn : (fun τ : ℝ ↦ ⟪truncatedErrorTraj N ω c γ e₀ τ, truncatedErrorTraj N ω c γ e₀ τ⟫_ℝ) =
      fun τ : ℝ ↦ ‖truncatedErrorTraj N ω c γ e₀ τ‖ ^ 2 :=
    funext fun _ ↦ real_inner_self_eq_norm_sq _
  rw [hfn] at hinner
  refine hinner.congr_deriv ?_
  rw [real_inner_comm (truncatedErrorOp N ω c γ (truncatedErrorTraj N ω c γ e₀ t))
      (truncatedErrorTraj N ω c γ e₀ t),
    inner_truncatedErrorOp_self]
  ring

private theorem continuous_truncatedOutput_energy (N : ℕ) {r : ℕ} (ω : ℕ → ℝ)
    (c : Fin r → ℕ → ℝ) (γ : Fin r → ℝ) (e₀ : TruncatedStateSpace N) :
    Continuous fun τ : ℝ ↦
      ∑ s : Fin r, γ s * (truncatedC N c (truncatedErrorTraj N ω c γ e₀ τ) s) ^ 2 := by
  have horb : Continuous (truncatedErrorTraj N ω c γ e₀) :=
    (differentiable_exp_smul_const ℝ (truncatedErrorOp N ω c γ)).continuous.clm_apply
      continuous_const
  change Continuous fun τ : ℝ ↦ ∑ s : Fin r,
    γ s * ((EuclideanSpace.proj s ∘ truncatedC N c) (truncatedErrorTraj N ω c γ e₀ τ)) ^ 2
  fun_prop

/-- Integral Lyapunov energy identity for `truncatedErrorTraj` over `[s, t]`. -/
theorem norm_truncatedErrorTraj_sq_sub_eq_integral (N : ℕ) {r : ℕ} (ω : ℕ → ℝ)
    (c : Fin r → ℕ → ℝ) (γ : Fin r → ℝ) (e₀ : TruncatedStateSpace N) (s t : ℝ) :
    ‖truncatedErrorTraj N ω c γ e₀ t‖ ^ 2 - ‖truncatedErrorTraj N ω c γ e₀ s‖ ^ 2 =
      -2 * ∫ τ in s..t,
        ∑ p : Fin r, γ p * (truncatedC N c (truncatedErrorTraj N ω c γ e₀ τ) p) ^ 2 := by
  have hcont := continuous_truncatedOutput_energy N ω c γ e₀
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_norm_truncatedErrorTraj_sq N ω c γ e₀ τ)
    ((continuous_const.mul hcont).intervalIntegrable s t)
  rw [← hint, intervalIntegral.integral_const_mul]

/-- Monotonicity (`Antitone`) of `t ↦ ‖truncatedErrorTraj N ω c γ e₀ t‖` under nonnegative
observer gains `∀ s, 0 ≤ γ s`. -/
theorem norm_truncatedErrorTraj_anti (N : ℕ) {r : ℕ} (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ)
    {γ : Fin r → ℝ} (hγ : ∀ s : Fin r, 0 ≤ γ s) (e₀ : TruncatedStateSpace N) :
    Antitone (fun t : ℝ ↦ ‖truncatedErrorTraj N ω c γ e₀ t‖) := by
  intro s t hst
  have hdiff := norm_truncatedErrorTraj_sq_sub_eq_integral N ω c γ e₀ s t
  have hint_nonneg : 0 ≤ ∫ τ in s..t,
      ∑ p : Fin r, γ p * (truncatedC N c (truncatedErrorTraj N ω c γ e₀ τ) p) ^ 2 :=
    intervalIntegral.integral_nonneg hst fun τ _ ↦
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (hγ p) (sq_nonneg _)
  have hsq : ‖truncatedErrorTraj N ω c γ e₀ t‖ ^ 2 ≤ ‖truncatedErrorTraj N ω c γ e₀ s‖ ^ 2 := by
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-! ### 3. Finite-Dimensional Observability and Uniform Exponential Convergence -/

private lemma eq_exp_smul_on_Icc_of_hasDerivAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (B : X →L[ℝ] X) {f : ℝ → X} {τ : ℝ} (hτ : 0 ≤ τ)
    (hf : ∀ t ∈ Set.Icc 0 τ, HasDerivAt f (B (f t)) t) :
    ∀ t ∈ Set.Icc 0 τ, f t = NormedSpace.exp (t • B) (f 0) := by
  let g : ℝ → X := fun s ↦ NormedSpace.exp ((-s) • B) (f s)
  have hg_deriv : ∀ s ∈ Set.Icc 0 τ, HasDerivWithinAt g 0 (Set.Icc 0 τ) s := fun s hs ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • B))
        (NormedSpace.exp ((-s) • B) * (-B)) s := by
      have h1 := hasDerivAt_exp_smul_const (-B) s
      simpa only [smul_neg, neg_smul] using h1
    have hclm := hexp.clm_apply (hf s hs)
    refine hclm.hasDerivWithinAt.congr_deriv ?_
    simp
  intro t ht
  have hnorm : ‖g t - g 0‖ ≤ 0 * ‖t - 0‖ :=
    (convex_Icc 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv
      (fun _ _ ↦ by simp) ⟨le_rfl, hτ⟩ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  have hg0 : g 0 = f 0 := by
    change NormedSpace.exp ((-0 : ℝ) • B) (f 0) = f 0
    rw [neg_zero, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply]
  have hinv := congrArg (fun x : X ↦ (NormedSpace.exp (t • B) : X →L[ℝ] X) x) (hnorm.trans hg0)
  dsimp only [g] at hinv
  rw [← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul, NormedSpace.exp_zero,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at hinv
  exact hinv

private def basisTruncatedXi (N : ℕ) (j : Fin N) : TruncatedStateSpace N :=
  mkTruncatedState (WithLp.toLp 2 fun i : Fin N ↦ if i = j then (1 : ℝ) else 0) 0

private def basisTruncatedEta (N : ℕ) (j : Fin N) : TruncatedStateSpace N :=
  mkTruncatedState 0 (WithLp.toLp 2 fun i : Fin N ↦ if i = j then (1 : ℝ) else 0)

private lemma truncatedXi_sum_basis {N : ℕ} (a b : Fin N → ℝ) (i : Fin N) :
    truncatedXi (∑ j : Fin N, (a j • basisTruncatedXi N j + b j • basisTruncatedEta N j)) i =
      a i := by
  have hsum : truncatedXi
      (∑ j : Fin N, (a j • basisTruncatedXi N j + b j • basisTruncatedEta N j)) i =
      ∑ j : Fin N, truncatedXi (a j • basisTruncatedXi N j + b j • basisTruncatedEta N j) i :=
    map_sum ((EuclideanSpace.proj i).comp (truncatedXiCLM N))
      (fun j : Fin N ↦ a j • basisTruncatedXi N j + b j • basisTruncatedEta N j) Finset.univ
  rw [hsum, Finset.sum_eq_single i]
  · simp [basisTruncatedXi, basisTruncatedEta]
  · intro j _ hne
    have hij : i ≠ j := hne.symm
    simp [basisTruncatedXi, basisTruncatedEta, hij]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma truncatedEta_sum_basis {N : ℕ} (a b : Fin N → ℝ) (i : Fin N) :
    truncatedEta (∑ j : Fin N, (a j • basisTruncatedXi N j + b j • basisTruncatedEta N j)) i =
      b i := by
  have hsum : truncatedEta
      (∑ j : Fin N, (a j • basisTruncatedXi N j + b j • basisTruncatedEta N j)) i =
      ∑ j : Fin N, truncatedEta (a j • basisTruncatedXi N j + b j • basisTruncatedEta N j) i :=
    map_sum ((EuclideanSpace.proj i).comp (truncatedEtaCLM N))
      (fun j : Fin N ↦ a j • basisTruncatedXi N j + b j • basisTruncatedEta N j) Finset.univ
  rw [hsum, Finset.sum_eq_single i]
  · simp [basisTruncatedXi, basisTruncatedEta]
  · intro j _ hne
    have hij : i ≠ j := hne.symm
    simp [basisTruncatedXi, basisTruncatedEta, hij]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private def truncatedRotationTraj (N : ℕ) (ω : ℕ → ℝ) (e₀ : TruncatedStateSpace N) (t : ℝ) :
    TruncatedStateSpace N :=
  ∑ j : Fin N,
    ((truncatedXi e₀ j * Real.cos (ω j * t) + truncatedEta e₀ j * Real.sin (ω j * t)) •
        basisTruncatedXi N j +
      (-truncatedXi e₀ j * Real.sin (ω j * t) + truncatedEta e₀ j * Real.cos (ω j * t)) •
        basisTruncatedEta N j)

private lemma hasDerivAt_truncatedRotationTraj (N : ℕ) (ω : ℕ → ℝ) (e₀ : TruncatedStateSpace N)
    (t : ℝ) :
    HasDerivAt (truncatedRotationTraj N ω e₀)
      (truncatedA N ω (truncatedRotationTraj N ω e₀ t)) t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j : Fin N ↦ fun _ ↦ by
    have hlin := ((hasDerivAt_id t).const_mul (ω j)).congr_deriv (mul_one (ω j))
    have h1 := (((hlin.cos).const_mul (truncatedXi e₀ j)).add
      ((hlin.sin).const_mul (truncatedEta e₀ j))).congr_deriv
      (show truncatedXi e₀ j * (-Real.sin (ω j * id t) * ω j) +
          truncatedEta e₀ j * (Real.cos (ω j * id t) * ω j) =
        ω j * (-truncatedXi e₀ j * Real.sin (ω j * t) +
          truncatedEta e₀ j * Real.cos (ω j * t)) by
        dsimp only [id]; ring)
    have h2 := (((hlin.sin).const_mul (-truncatedXi e₀ j)).add
      ((hlin.cos).const_mul (truncatedEta e₀ j))).congr_deriv
      (show -truncatedXi e₀ j * (Real.cos (ω j * id t) * ω j) +
          truncatedEta e₀ j * (-Real.sin (ω j * id t) * ω j) =
        -ω j * (truncatedXi e₀ j * Real.cos (ω j * t) +
          truncatedEta e₀ j * Real.sin (ω j * t)) by
        dsimp only [id]; ring)
    exact (h1.smul_const (basisTruncatedXi N j)).add (h2.smul_const (basisTruncatedEta N j))
  refine hsum.congr_deriv (truncatedStateSpace_coord_ext (fun i ↦ ?_) (fun i ↦ ?_))
  · rw [truncatedXi_sum_basis, truncatedXi_truncatedA_apply]
    unfold truncatedRotationTraj
    rw [truncatedEta_sum_basis]
  · rw [truncatedEta_sum_basis, truncatedEta_truncatedA_apply]
    unfold truncatedRotationTraj
    rw [truncatedXi_sum_basis]

private lemma exp_smul_truncatedA_eq_rotation {N : ℕ} (ω : ℕ → ℝ) (e₀ : TruncatedStateSpace N)
    {t : ℝ} (ht : 0 ≤ t) :
    NormedSpace.exp (t • truncatedA N ω) e₀ = truncatedRotationTraj N ω e₀ t := by
  have heq := eq_exp_smul_on_Icc_of_hasDerivAt (truncatedA N ω) ht
    (fun s _ ↦ hasDerivAt_truncatedRotationTraj N ω e₀ s) t ⟨ht, le_rfl⟩
  have h0 : truncatedRotationTraj N ω e₀ 0 = e₀ := by
    refine truncatedStateSpace_coord_ext (fun i ↦ ?_) (fun i ↦ ?_)
    · unfold truncatedRotationTraj
      rw [truncatedXi_sum_basis]
      simp
    · unfold truncatedRotationTraj
      rw [truncatedEta_sum_basis]
      simp
  rw [h0] at heq
  exact heq.symm

/-- First modal coordinate formula for `NormedSpace.exp (t • truncatedA N ω) e₀` (`t ≥ 0`). -/
theorem truncatedXi_exp_smul_truncatedA {N : ℕ} (ω : ℕ → ℝ) (e₀ : TruncatedStateSpace N)
    {t : ℝ} (ht : 0 ≤ t) (j : Fin N) :
    truncatedXi (NormedSpace.exp (t • truncatedA N ω) e₀) j =
      truncatedXi e₀ j * Real.cos (ω j * t) + truncatedEta e₀ j * Real.sin (ω j * t) := by
  rw [exp_smul_truncatedA_eq_rotation ω e₀ ht]
  unfold truncatedRotationTraj
  rw [truncatedXi_sum_basis]

/-- Second modal coordinate formula for `NormedSpace.exp (t • truncatedA N ω) e₀` (`t ≥ 0`). -/
theorem truncatedEta_exp_smul_truncatedA {N : ℕ} (ω : ℕ → ℝ) (e₀ : TruncatedStateSpace N)
    {t : ℝ} (ht : 0 ≤ t) (j : Fin N) :
    truncatedEta (NormedSpace.exp (t • truncatedA N ω) e₀) j =
      -truncatedXi e₀ j * Real.sin (ω j * t) + truncatedEta e₀ j * Real.cos (ω j * t) := by
  rw [exp_smul_truncatedA_eq_rotation ω e₀ ht]
  unfold truncatedRotationTraj
  rw [truncatedEta_sum_basis]

private lemma exists_positive_injective_extension {N : ℕ} {ω : ℕ → ℝ}
    (hpos : ∀ j : Fin N, 0 < ω j) (hinj : Set.InjOn ω (Finset.range N)) :
    ∃ ω' : ℕ → ℝ, (∀ m : ℕ, 0 < ω' m) ∧ Function.Injective ω' ∧
      ∀ j : Fin N, ω' j = ω j := by
  let M : ℝ := 1 + ∑ i : Fin N, |ω i|
  let ω' : ℕ → ℝ := fun m ↦ if m < N then ω m else M + (m : ℝ)
  have hbound : ∀ j : Fin N, ω j < M := fun j ↦ by
    have hle : |ω j| ≤ ∑ i : Fin N, |ω i| :=
      Finset.single_le_sum (f := fun i : Fin N ↦ |ω i|) (fun i _ ↦ abs_nonneg (ω i))
        (Finset.mem_univ j)
    linarith [le_abs_self (ω j)]
  refine ⟨ω', fun m ↦ ?_, fun m₁ m₂ heq ↦ ?_, fun j ↦ by simp [ω', j.isLt]⟩
  · dsimp only [ω']
    split_ifs with hm
    · exact hpos ⟨m, hm⟩
    · have hM_pos : 0 < M := by
        have hsum_nn : 0 ≤ ∑ i : Fin N, |ω i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
        linarith
      positivity
  · dsimp only [ω'] at heq
    split_ifs at heq with hm₁ hm₂ hm₂
    · exact hinj (Finset.mem_range.mpr hm₁) (Finset.mem_range.mpr hm₂) heq
    · exfalso
      have hlt : ω m₁ < M := hbound ⟨m₁, hm₁⟩
      have hnn : (0 : ℝ) ≤ (m₂ : ℝ) := Nat.cast_nonneg m₂
      linarith
    · exfalso
      have hlt : ω m₂ < M := hbound ⟨m₂, hm₂⟩
      have hnn : (0 : ℝ) ≤ (m₁ : ℝ) := Nat.cast_nonneg m₁
      linarith
    · have hcast : (m₁ : ℝ) = (m₂ : ℝ) := by linarith
      exact Nat.cast_injective hcast

/-- Finite-horizon observability of `(truncatedC N c, truncatedA N ω)`: if the $N$ frequencies are
positive and pairwise distinct, each mode has at least one nonzero output coefficient, and
`C_N (exp(t A_N) e₀) = 0` on `[0, τ]` (`τ > 0`), then `e₀ = 0`. -/
theorem eq_zero_of_truncatedC_exp_truncatedA_eq_zero {N r : ℕ} {ω : ℕ → ℝ}
    {c : Fin r → ℕ → ℝ} (hpos : ∀ j : Fin N, 0 < ω j)
    (hinj : Set.InjOn ω (Finset.range N)) (hc_nz : ∀ j : Fin N, ∃ s : Fin r, c s j ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) {e₀ : TruncatedStateSpace N}
    (hout : ∀ t ∈ Set.Icc 0 τ,
      truncatedC N c (NormedSpace.exp (t • truncatedA N ω) e₀) = 0) :
    e₀ = 0 := by
  obtain ⟨ω', hω'_pos, hω'_inj, hω'_eq⟩ := exists_positive_injective_extension hpos hinj
  have hrow : ∀ (s : Fin r) (j : Fin N),
      c s j * truncatedXi e₀ j = 0 ∧ c s j * truncatedEta e₀ j = 0 := fun s j ↦ by
    let a : ℕ → ℝ := fun m ↦ if hm : m < N then c s m * truncatedXi e₀ ⟨m, hm⟩ else 0
    let b : ℕ → ℝ := fun m ↦ if hm : m < N then c s m * truncatedEta e₀ ⟨m, hm⟩ else 0
    have hzero : ∀ t ∈ Set.Ioo 0 τ,
        ∑ m ∈ Finset.range N, (a m * Real.cos (ω' m * t) + b m * Real.sin (ω' m * t)) = 0 := by
      intro t ht
      have ht_Icc : t ∈ Set.Icc 0 τ := Set.Ioo_subset_Icc_self ht
      have hval : truncatedC N c (NormedSpace.exp (t • truncatedA N ω) e₀) s = 0 := by
        rw [hout t ht_Icc, PiLp.zero_apply]
      rw [truncatedC_apply] at hval
      rw [← Fin.sum_univ_eq_sum_range]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hval
      have hi : (i : ℕ) < N := i.isLt
      rw [truncatedXi_exp_smul_truncatedA ω e₀ ht.1.le i]
      simp only [a, b, hi, ↓reduceDIte, hω'_eq i]
      ring
    have hab := eq_zero_of_finset_sum_cos_sin_eqOn_Ioo hω'_pos hω'_inj hτ (Finset.range N) a b
      hzero j (Finset.mem_range.mpr j.isLt)
    simpa only [a, b, j.isLt, ↓reduceDIte] using hab
  refine truncatedStateSpace_coord_ext (fun j ↦ ?_) (fun j ↦ ?_)
  · obtain ⟨s, hs⟩ := hc_nz j
    exact ((mul_eq_zero.mp (hrow s j).1).resolve_left hs)
  · obtain ⟨s, hs⟩ := hc_nz j
    exact ((mul_eq_zero.mp (hrow s j).2).resolve_left hs)

/-- Under strictly positive gains `γ_s > 0`, if `‖e_N(τ)‖ = ‖e₀‖` for some `τ > 0`, then the
truncated output `C_N (e_N(t))` vanishes identically on `[0, τ]`. -/
theorem truncatedC_truncatedErrorTraj_eq_zero_of_norm_eq {N r : ℕ} {ω : ℕ → ℝ}
    {c : Fin r → ℕ → ℝ} {γ : Fin r → ℝ} (hγ : ∀ s : Fin r, 0 < γ s) {τ : ℝ} (hτ : 0 < τ)
    {e₀ : TruncatedStateSpace N}
    (hnorm : ‖truncatedErrorTraj N ω c γ e₀ τ‖ = ‖e₀‖) :
    ∀ t ∈ Set.Icc 0 τ, truncatedC N c (truncatedErrorTraj N ω c γ e₀ t) = 0 := by
  have hγ_nn : ∀ s : Fin r, 0 ≤ γ s := fun s ↦ (hγ s).le
  have hanti := norm_truncatedErrorTraj_anti N ω c hγ_nn e₀
  let g : ℝ → ℝ := fun u ↦
    ∑ s : Fin r, γ s * (truncatedC N c (truncatedErrorTraj N ω c γ e₀ u) s) ^ 2
  have hg_Ioo : ∀ t ∈ Set.Ioo 0 τ, g t = 0 := fun t ht ↦ by
    have hev : (fun u : ℝ ↦ ‖truncatedErrorTraj N ω c γ e₀ u‖ ^ 2) =ᶠ[𝓝 t]
        fun _ : ℝ ↦ ‖e₀‖ ^ 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      have hle1 : ‖e₀‖ ≤ ‖truncatedErrorTraj N ω c γ e₀ u‖ := by
        rw [← hnorm]; exact hanti hu.2.le
      have hle2 : ‖truncatedErrorTraj N ω c γ e₀ u‖ ≤ ‖e₀‖ := by
        simpa only [truncatedErrorTraj_zero] using hanti hu.1.le
      rw [le_antisymm hle2 hle1]
    have hd0 : HasDerivAt (fun u : ℝ ↦ ‖truncatedErrorTraj N ω c γ e₀ u‖ ^ 2) 0 t :=
      (hasDerivAt_const t (‖e₀‖ ^ 2)).congr_of_eventuallyEq hev
    have hd1 := hasDerivAt_norm_truncatedErrorTraj_sq N ω c γ e₀ t
    have heq := hd1.unique hd0
    dsimp only [g]
    linarith
  have hg_cont : Continuous g := continuous_truncatedOutput_energy N ω c γ e₀
  have hg_Icc : ∀ t ∈ Set.Icc 0 τ, g t = 0 := by
    have hclos : Set.Icc 0 τ = closure (Set.Ioo 0 τ) := (closure_Ioo hτ.ne).symm
    rw [hclos]
    exact (isClosed_eq hg_cont continuous_const).closure_subset_iff.mpr hg_Ioo
  intro t ht
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg
    (fun s _ ↦ mul_nonneg (hγ_nn s) (sq_nonneg _))).mp (hg_Icc t ht)
  ext s
  rw [PiLp.zero_apply]
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hsum s (Finset.mem_univ s))).resolve_left (hγ s).ne')

/-- Specialization of `truncatedC_truncatedErrorTraj_eq_zero_of_norm_eq` to `[0, 1]`. -/
theorem truncatedC_truncatedErrorTraj_eq_zero_of_norm_one_eq {N r : ℕ} {ω : ℕ → ℝ}
    {c : Fin r → ℕ → ℝ} {γ : Fin r → ℝ} (hγ : ∀ s : Fin r, 0 < γ s)
    {e₀ : TruncatedStateSpace N}
    (hnorm : ‖truncatedErrorTraj N ω c γ e₀ 1‖ = ‖e₀‖) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, truncatedC N c (truncatedErrorTraj N ω c γ e₀ t) = 0 :=
  truncatedC_truncatedErrorTraj_eq_zero_of_norm_eq hγ zero_lt_one hnorm

/-- Whenever `C_N (e_N(t)) = 0` on `[0, τ]` (`τ ≥ 0`), the truncated error trajectory coincides
with the unperturbed Hamiltonian flow `exp(t A_N) e₀` on `[0, τ]`. -/
theorem truncatedErrorTraj_eq_exp_truncatedA_of_truncatedC_eq_zero {N r : ℕ} {ω : ℕ → ℝ}
    {c : Fin r → ℕ → ℝ} {γ : Fin r → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    {e₀ : TruncatedStateSpace N}
    (hout : ∀ t ∈ Set.Icc 0 τ, truncatedC N c (truncatedErrorTraj N ω c γ e₀ t) = 0) :
    ∀ t ∈ Set.Icc 0 τ,
      truncatedErrorTraj N ω c γ e₀ t = NormedSpace.exp (t • truncatedA N ω) e₀ := by
  have hderiv : ∀ t ∈ Set.Icc 0 τ,
      HasDerivAt (truncatedErrorTraj N ω c γ e₀)
        (truncatedA N ω (truncatedErrorTraj N ω c γ e₀ t)) t := fun t ht ↦ by
    refine (hasDerivAt_truncatedErrorTraj N ω c γ e₀ t).congr_deriv ?_
    rw [truncatedErrorOp_apply, hout t ht, map_zero, sub_zero]
  intro t ht
  simpa only [truncatedErrorTraj_zero] using
    eq_exp_smul_on_Icc_of_hasDerivAt (truncatedA N ω) hτ hderiv t ht

/-- Constant-norm collapse at `t = 1`: under positive distinct $N$-mode frequencies, modal
observability `∀ j : Fin N, ∃ s, c s j ≠ 0`, and positive gains `∀ s, 0 < γ s`,
`‖truncatedErrorTraj N ω c γ e₀ 1‖ = ‖e₀‖` implies `e₀ = 0`. -/
theorem eq_zero_of_norm_truncatedErrorTraj_one_eq {N r : ℕ} {ω : ℕ → ℝ}
    {c : Fin r → ℕ → ℝ} {γ : Fin r → ℝ} (hpos : ∀ j : Fin N, 0 < ω j)
    (hinj : Set.InjOn ω (Finset.range N)) (hc_nz : ∀ j : Fin N, ∃ s : Fin r, c s j ≠ 0)
    (hγ : ∀ s : Fin r, 0 < γ s) {e₀ : TruncatedStateSpace N}
    (hnorm : ‖truncatedErrorTraj N ω c γ e₀ 1‖ = ‖e₀‖) :
    e₀ = 0 := by
  have hout := truncatedC_truncatedErrorTraj_eq_zero_of_norm_one_eq hγ hnorm
  have heq := truncatedErrorTraj_eq_exp_truncatedA_of_truncatedC_eq_zero zero_le_one hout
  refine eq_zero_of_truncatedC_exp_truncatedA_eq_zero hpos hinj hc_nz zero_lt_one fun t ht ↦ ?_
  rw [← heq t ht]
  exact hout t ht

private lemma exists_exponential_decay_truncatedErrorTraj_of_injOn (N : ℕ) {r : ℕ} {ω : ℕ → ℝ}
    {c : Fin r → ℕ → ℝ} {γ : Fin r → ℝ} (hpos : ∀ j : Fin N, 0 < ω j)
    (hinj : Set.InjOn ω (Finset.range N)) (hc_nz : ∀ j : Fin N, ∃ s : Fin r, c s j ≠ 0)
    (hγ : ∀ s : Fin r, 0 < γ s) :
    ∃ M : ℝ, 0 < M ∧ ∃ α : ℝ, 0 < α ∧
      ∀ (e₀ : TruncatedStateSpace N) (t : ℝ), 0 ≤ t →
        ‖truncatedErrorTraj N ω c γ e₀ t‖ ≤ M * Real.exp (-α * t) * ‖e₀‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun e₀ t _ ↦ ?_⟩
    have he₀ : e₀ = 0 :=
      truncatedStateSpace_coord_ext (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)
    subst he₀
    simp
  · have hγ_nn : ∀ s : Fin r, 0 ≤ γ s := fun s ↦ (hγ s).le
    let S₁ : TruncatedStateSpace N →L[ℝ] TruncatedStateSpace N :=
      NormedSpace.exp ((1 : ℝ) • truncatedErrorOp N ω c γ)
    have hS₁_apply : ∀ x : TruncatedStateSpace N, S₁ x = truncatedErrorTraj N ω c γ x 1 :=
      fun _ ↦ rfl
    have hS₁_strict : ∀ x : TruncatedStateSpace N, x ≠ 0 → ‖S₁ x‖ < ‖x‖ := fun x hx ↦ by
      rw [hS₁_apply]
      have hle : ‖truncatedErrorTraj N ω c γ x 1‖ ≤ ‖x‖ := by
        simpa only [truncatedErrorTraj_zero] using
          norm_truncatedErrorTraj_anti N ω c hγ_nn x zero_le_one
      exact lt_of_le_of_ne hle fun heq ↦
        hx (eq_zero_of_norm_truncatedErrorTraj_one_eq hpos hinj hc_nz hγ heq)
    let v₀ : TruncatedStateSpace N :=
      mkTruncatedState
        ((EuclideanSpace.equiv (Fin N) ℝ).symm fun j ↦ if (j : ℕ) = 0 then 1 else 0) 0
    have hv₀_sphere : v₀ ∈ Metric.sphere (0 : TruncatedStateSpace N) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_truncatedStateSpace_eq_sqrt]
      have hsum : (∑ j : Fin N, ((truncatedXi v₀ j) ^ 2 + (truncatedEta v₀ j) ^ 2)) = 1 := by
        rw [Finset.sum_eq_single ⟨0, hN⟩]
        · simp [v₀]
        · intro j _ hne
          have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hne (Fin.ext h)
          simp [v₀, hj0]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum, Real.sqrt_one]
    have hcomp : IsCompact (Metric.sphere (0 : TruncatedStateSpace N) 1) :=
      isCompact_sphere 0 1
    have hcont : ContinuousOn (fun x : TruncatedStateSpace N ↦ ‖S₁ x‖)
        (Metric.sphere (0 : TruncatedStateSpace N) 1) :=
      (S₁.continuous.norm).continuousOn
    obtain ⟨x_max, hx_sphere, hx_max⟩ := hcomp.exists_isMaxOn ⟨v₀, hv₀_sphere⟩ hcont
    have hx_norm : ‖x_max‖ = 1 := by simpa [Metric.mem_sphere] using hx_sphere
    have hx_ne : x_max ≠ 0 := fun h0 ↦ by simp [h0] at hx_norm
    have hq₀_lt : ‖S₁ x_max‖ < 1 := by
      simpa only [hx_norm] using hS₁_strict x_max hx_ne
    let q : ℝ := max ‖S₁ x_max‖ (1 / 2)
    have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)
    have hq_lt_one : q < 1 := max_lt hq₀_lt (by norm_num)
    have hS₁_bound : ∀ x : TruncatedStateSpace N, ‖S₁ x‖ ≤ q * ‖x‖ := fun x ↦ by
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hxn_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let u : TruncatedStateSpace N := (‖x‖⁻¹) • x
        have hu_sphere : u ∈ Metric.sphere (0 : TruncatedStateSpace N) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos hxn_pos, inv_mul_cancel₀ hxn_pos.ne']
        have hu_le : ‖S₁ u‖ ≤ q := (hx_max hu_sphere).trans (le_max_left _ _)
        have hscale : S₁ x = ‖x‖ • S₁ u := by
          simp [u, map_smul, smul_smul, mul_inv_cancel₀ hxn_pos.ne']
        rw [hscale, norm_smul, Real.norm_of_nonneg hxn_pos.le, mul_comm]
        exact mul_le_mul_of_nonneg_right hu_le hxn_pos.le
    have hnat_bound : ∀ (n : ℕ) (e₀ : TruncatedStateSpace N),
        ‖truncatedErrorTraj N ω c γ e₀ (n : ℝ)‖ ≤ q ^ n * ‖e₀‖ := by
      intro n
      induction n with
      | zero =>
        intro e₀
        simp
      | succ n ih =>
        intro e₀
        have hstep : ((n + 1 : ℕ) : ℝ) = 1 + (n : ℝ) := by push_cast; ring
        rw [hstep, truncatedErrorTraj_add, ← hS₁_apply]
        calc ‖S₁ (truncatedErrorTraj N ω c γ e₀ (n : ℝ))‖
            ≤ q * ‖truncatedErrorTraj N ω c γ e₀ (n : ℝ)‖ := hS₁_bound _
          _ ≤ q * (q ^ n * ‖e₀‖) := mul_le_mul_of_nonneg_left (ih e₀) hq_pos.le
          _ = q ^ (n + 1) * ‖e₀‖ := by ring
    let α : ℝ := -Real.log q
    let M : ℝ := 1 / q
    have hα_pos : 0 < α := neg_pos.mpr (Real.log_neg hq_pos hq_lt_one)
    have hM_pos : 0 < M := one_div_pos.mpr hq_pos
    have hexp_α : Real.exp (-α) = q := by
      simp [α, Real.exp_log hq_pos]
    refine ⟨M, hM_pos, α, hα_pos, fun e₀ t ht ↦ ?_⟩
    let n : ℕ := ⌊t⌋₊
    have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht
    have ht_lt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
    have h1 : ‖truncatedErrorTraj N ω c γ e₀ t‖ ≤ q ^ n * ‖e₀‖ :=
      (norm_truncatedErrorTraj_anti N ω c hγ_nn e₀ hn_le).trans (hnat_bound n e₀)
    have hqn_le : q ^ n ≤ M * Real.exp (-α * t) := by
      have hpow : q ^ n = M * (Real.exp (-α)) ^ (n + 1) := by
        rw [hexp_α]
        dsimp only [M]
        rw [pow_succ]
        field_simp [hq_pos.ne']
      rw [hpow, ← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM_pos.le
      push_cast
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right hqn_le (norm_nonneg e₀))

/-- Uniform exponential decay of the $N$-mode truncated observation error trajectory: for every
`N : ℕ`, strictly increasing positive modal frequencies `ω`, nonvanishing $N$-mode sensor coupling
`∀ j : Fin N, ∃ s, c s j ≠ 0`, and positive observer gains `∀ s, 0 < γ s`, there exist constants
`M > 0` and `α > 0` such that `‖e_N(t)‖ ≤ M e^{-α t} ‖e₀‖` for all `e₀` and `t ≥ 0`. -/
theorem exists_exponential_decay_truncatedErrorTraj (N : ℕ) {r : ℕ} {ω : ℕ → ℝ}
    {c : Fin r → ℕ → ℝ} {γ : Fin r → ℝ}
    (hω : IsStrictlyIncreasingPositive ω)
    (hc_nz : ∀ j : Fin N, ∃ s : Fin r, c s j ≠ 0)
    (hγ : ∀ s : Fin r, 0 < γ s) :
    ∃ M : ℝ, 0 < M ∧ ∃ α : ℝ, 0 < α ∧
      ∀ (e₀ : TruncatedStateSpace N) (t : ℝ), 0 ≤ t →
        ‖truncatedErrorTraj N ω c γ e₀ t‖ ≤ M * Real.exp (-α * t) * ‖e₀‖ :=
  exists_exponential_decay_truncatedErrorTraj_of_injOn N (fun j ↦ hω.pos j)
    hω.injective.injOn hc_nz hγ

/-- Specialization of `exists_exponential_decay_truncatedErrorTraj` under the full infinite-mode
sensor condition `∀ j : ℕ, ∃ s : Fin r, c s j ≠ 0`. -/
theorem exists_exponential_decay_truncatedErrorTraj_of_forall_nat (N : ℕ) {r : ℕ} {ω : ℕ → ℝ}
    {c : Fin r → ℕ → ℝ} {γ : Fin r → ℝ}
    (hω : IsStrictlyIncreasingPositive ω)
    (hc_nz : ∀ j : ℕ, ∃ s : Fin r, c s j ≠ 0)
    (hγ : ∀ s : Fin r, 0 < γ s) :
    ∃ M : ℝ, 0 < M ∧ ∃ α : ℝ, 0 < α ∧
      ∀ (e₀ : TruncatedStateSpace N) (t : ℝ), 0 ≤ t →
        ‖truncatedErrorTraj N ω c γ e₀ t‖ ≤ M * Real.exp (-α * t) * ‖e₀‖ :=
  exists_exponential_decay_truncatedErrorTraj N hω (fun j ↦ hc_nz j) hγ

/-- Asymptotic convergence `‖truncatedErrorTraj N ω c γ e₀ t‖ → 0` as `t → +∞` deduced from
exponential decay. -/
theorem tendsto_norm_truncatedErrorTraj_zero (N : ℕ) {r : ℕ} {ω : ℕ → ℝ}
    {c : Fin r → ℕ → ℝ} {γ : Fin r → ℝ}
    (hω : IsStrictlyIncreasingPositive ω)
    (hc_nz : ∀ j : Fin N, ∃ s : Fin r, c s j ≠ 0)
    (hγ : ∀ s : Fin r, 0 < γ s) (e₀ : TruncatedStateSpace N) :
    Tendsto (fun t : ℝ ↦ ‖truncatedErrorTraj N ω c γ e₀ t‖) atTop (𝓝 0) := by
  obtain ⟨M, _, α, hα, hbd⟩ := exists_exponential_decay_truncatedErrorTraj N hω hc_nz hγ
  have hexp : Tendsto (fun t : ℝ ↦ M * Real.exp (-α * t) * ‖e₀‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot := by
      have hpos_mul : Tendsto (fun t : ℝ ↦ α * t) atTop atTop :=
        Tendsto.const_mul_atTop hα tendsto_id
      exact (tendsto_neg_atTop_atBot.comp hpos_mul).congr fun t ↦ (neg_mul α t).symm
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using (h2.const_mul M).mul_const ‖e₀‖
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact hbd e₀ t ht

/-! ### 4. Simulation Initial State and Sensor Configuration -/

private theorem summable_inv_succ_sq :
    Summable (fun j : ℕ ↦ 1 / ((j : ℝ) + 1) ^ 2) := by
  have hp : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hp

/-- Square-summability of the simulation initial modal sequence `j ↦ 1 / ((j + 1) * ω j)` under
`IsStrictlyIncreasingPositive ω`. -/
theorem memℓp_simulationInitialSeq (ω : ℕ → ℝ) (hω : IsStrictlyIncreasingPositive ω) :
    Memℓp (fun j : ℕ ↦ 1 / (((j : ℝ) + 1) * ω j)) 2 := by
  rw [memℓp_two_iff_summable_sq]
  have hdom : Summable (fun j : ℕ ↦ (1 / (ω 0) ^ 2) * (1 / ((j : ℝ) + 1) ^ 2)) :=
    summable_inv_succ_sq.mul_left (1 / (ω 0) ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_) hdom
  have hω0_pos : 0 < ω 0 := hω.pos 0
  have hωj_pos : 0 < ω j := hω.pos j
  have hj_pos : 0 < (j : ℝ) + 1 := by positivity
  have hprod_le : ((j : ℝ) + 1) * ω 0 ≤ ((j : ℝ) + 1) * ω j :=
    mul_le_mul_of_nonneg_left (hω.apply_zero_le j) hj_pos.le
  have hdiv_le : 1 / (((j : ℝ) + 1) * ω j) ≤ 1 / (((j : ℝ) + 1) * ω 0) :=
    one_div_le_one_div_of_le (mul_pos hj_pos hω0_pos) hprod_le
  have hsq_le : (1 / (((j : ℝ) + 1) * ω j)) ^ 2 ≤ (1 / (((j : ℝ) + 1) * ω 0)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdiv_le 2
  exact hsq_le.trans_eq (by field_simp [hω0_pos.ne', hj_pos.ne'])

/-- Square-summable simulation initial modal coordinate sequence with `0`-based entries
`1 / (((j : ℝ) + 1) * ω j)` corresponding to `1 / (j ω_j)` in `1`-based modal indexing. -/
def simulationInitialSeq (ω : ℕ → ℝ) (hω : IsStrictlyIncreasingPositive ω) : SeqL2 :=
  ⟨fun j ↦ 1 / (((j : ℝ) + 1) * ω j), memℓp_simulationInitialSeq ω hω⟩

theorem simulationInitialSeq_def (ω : ℕ → ℝ) (hω : IsStrictlyIncreasingPositive ω) :
    simulationInitialSeq ω hω =
      ⟨fun j ↦ 1 / (((j : ℝ) + 1) * ω j), memℓp_simulationInitialSeq ω hω⟩ := rfl

@[simp, grind =]
theorem simulationInitialSeq_apply (ω : ℕ → ℝ) (hω : IsStrictlyIncreasingPositive ω) (j : ℕ) :
    simulationInitialSeq ω hω j = 1 / (((j : ℝ) + 1) * ω j) := rfl

/-- Full simulation initial observation error state `e(0) = (Δ(0), δ(0))` in `StateSpace` with
`Δ_j(0) = δ_j(0) = 1 / (((j : ℝ) + 1) * ω j)`. -/
def simulationInitialState (ω : ℕ → ℝ) (hω : IsStrictlyIncreasingPositive ω) : StateSpace :=
  mkState (simulationInitialSeq ω hω) (simulationInitialSeq ω hω)

theorem simulationInitialState_def (ω : ℕ → ℝ) (hω : IsStrictlyIncreasingPositive ω) :
    simulationInitialState ω hω =
      mkState (simulationInitialSeq ω hω) (simulationInitialSeq ω hω) := rfl

@[simp, grind =]
theorem stateXi_simulationInitialState (ω : ℕ → ℝ) (hω : IsStrictlyIncreasingPositive ω) :
    stateXi (simulationInitialState ω hω) = simulationInitialSeq ω hω := rfl

@[simp, grind =]
theorem stateEta_simulationInitialState (ω : ℕ → ℝ) (hω : IsStrictlyIncreasingPositive ω) :
    stateEta (simulationInitialState ω hω) = simulationInitialSeq ω hω := rfl

/-- `simulationInitialState ω hω` lies in `hamiltonianDomain ω` (`D(A)`). -/
theorem simulationInitialState_mem_hamiltonianDomain (ω : ℕ → ℝ)
    (hω : IsStrictlyIncreasingPositive ω) :
    simulationInitialState ω hω ∈ hamiltonianDomain ω := by
  rw [mem_hamiltonianDomain_iff]
  refine (summable_inv_succ_sq.mul_left 2).congr fun j ↦ ?_
  have hωj : ω j ≠ 0 := (hω.pos j).ne'
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  simp only [stateXi_simulationInitialState, stateEta_simulationInitialState,
    simulationInitialSeq_apply]
  field_simp [hωj, hj1]
  ring

/-- Non-degeneracy of the simulation initial error state: `simulationInitialState ω hω ≠ 0`. -/
theorem simulationInitialState_ne_zero (ω : ℕ → ℝ) (hω : IsStrictlyIncreasingPositive ω) :
    simulationInitialState ω hω ≠ 0 := by
  intro h0
  have hcoord : stateXi (simulationInitialState ω hω) 0 = stateXi (0 : StateSpace) 0 :=
    congrArg (fun z : StateSpace ↦ stateXi z 0) h0
  simp only [stateXi_simulationInitialState, simulationInitialSeq_apply, Nat.cast_zero, zero_add,
    one_mul, stateXi_zero, lp.coeFn_zero, Pi.zero_apply] at hcoord
  exact (one_div_ne_zero (hω.pos 0).ne') hcoord

/-- Every positive-mode truncation `truncateState N (simulationInitialState ω hω)` (`N > 0`) is
nonzero. -/
theorem truncateState_simulationInitialState_ne_zero {N : ℕ} (hN : 0 < N) (ω : ℕ → ℝ)
    (hω : IsStrictlyIncreasingPositive ω) :
    truncateState N (simulationInitialState ω hω) ≠ 0 := by
  intro h0
  have hcoord : truncatedXi (truncateState N (simulationInitialState ω hω)) ⟨0, hN⟩ =
      truncatedXi (0 : TruncatedStateSpace N) ⟨0, hN⟩ :=
    congrArg (fun z : TruncatedStateSpace N ↦ truncatedXi z ⟨0, hN⟩) h0
  simp only [truncatedXi_truncateState_apply, stateXi_simulationInitialState,
    simulationInitialSeq_apply, Nat.cast_zero, zero_add, one_mul, truncatedXi_zero,
    PiLp.zero_apply] at hcoord
  exact (one_div_ne_zero (hω.pos 0).ne') hcoord

/-- Piezoelectric sensor locations `(0.075, 0.716, 1.128, 1.555)` (in meters) along the beam of
length `1.875`. -/
def simulationSensorLocations : Fin 4 → ℝ :=
  ![0.075, 0.716, 1.128, 1.555]

theorem simulationSensorLocations_def :
    simulationSensorLocations = ![0.075, 0.716, 1.128, 1.555] := rfl

/-- All four simulation sensor locations lie strictly inside the open beam interval `(0, 1.875)`. -/
theorem simulationSensorLocations_mem_Ioo (i : Fin 4) :
    simulationSensorLocations i ∈ Set.Ioo (0 : ℝ) 1.875 := by
  revert i
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, simulationSensorLocations_def,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Set.mem_Ioo]
  norm_num

/-- The four simulation sensor locations are strictly ordered along the beam. -/
theorem strictMono_simulationSensorLocations : StrictMono simulationSensorLocations := by
  intro i j hij
  revert i j
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, simulationSensorLocations_def,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

end Papers.arxiv_2211_01918
