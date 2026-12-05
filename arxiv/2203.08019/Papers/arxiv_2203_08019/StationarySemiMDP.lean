module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Rigter, Danial Dervovic, Parisa
   Hassanzadeh, Jason Long, Parisa Zehtabi, Daniele Magazzeni, "Optimal Admission Control for
   Multiclass Queues with Time-Varying Arrival Rates via State Abstraction", arXiv:2203.08019
   (v1), https://arxiv.org/abs/2203.08019. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08019.Model
public import PaperLib.Probability.ConvexOrder.CallOption
public import PaperLib.Probability.Decision.MarkovDecisionProcess.AverageCost
public import PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainAverageCost
public import PaperLib.Probability.Control.AverageOptimality

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Stationary Semi-MDP, Schweitzer Transformation, Unichain MDP, and MPI (`arXiv:2203.08019v1`)

Formalizes the stationary infinite-horizon Semi-MDP approximation for state aggregation
(`tex/methods_aggregation.tex:63-67`, `tex/supplementary.tex:236-316`):

1. **General Semi-MDP and Schweitzer transformation (–
   )**: `schweitzerReward`, `schweitzerKernel`,
   `isMDPTransitionKernel_schweitzerKernel`, `schweitzer_satisfiesACOE_iff`,
   `schweitzer_isAvgBellmanSol_iff`, and `schweitzer_gain_unique`.
2. **Stationary queueing Semi-MDP and unichain threshold MDP**: `avgArrivalRate`,
   `totalEventRate`, `maxTotalEventRate`, `semiMDPHoldingTime`, `removeOneClass`,
   `stationaryQueueGenerator`, `schweitzerKernel_uniformized_eq`, `stationaryThresholdKernel`,
   `stationaryThresholdCost`, `isUnichainMDP_stationaryThresholdKernel`, and
   `stationaryThreshold_unichain_optimality`.
3. **Continuous-price Bellman operator, MPI, and feature vectors**: `stationaryBellmanOp`
   (monotone, shift-equivariant, `supNormDist`-nonexpansive), `stationaryCritPrice`,
   `stationaryPolicyEvalOp`, `stationaryModPolicyIter` via `pinnedValueIter`,
   `stationaryFeatureVec`, and non-vacuity witness `stationaryThreshold_nonvacuous`.

## Formalization Notes

* `tex/supplementary.tex:284-290`: the second case omits the
  `acceptAllocation` (`\mathbf{x}^{\mathtt{acc}}`) update in the `acc` branch, and the first
  case omits the `0 < \mathbf{x}[n_k]` guard on departures; both are included here.
* `tex/supplementary.tex:267`: writes strict `η < y(x, a)`, while
  `0 < η ∧ η ≤ y(x, a)` suffices for row-stochasticity.
* `tex/supplementary.tex:313`: writes `k_2` at the end of `v_n^{ss}` where `k_{|K|}` is meant.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2203_08019

/-! ### General Semi-MDP and Schweitzer transformation -/

section SchweitzerTransformation

/-- Schweitzer transformed reward `R_tilde(s, a) = R(s, a) / y(s, a)`. -/
def schweitzerReward {S A : Type*} (R y : S → A → ℝ) (s : S) (a : A) : ℝ := R s a / y s a

/-- Definitional equality for `schweitzerReward`. -/
theorem schweitzerReward_def {S A : Type*} (R y : S → A → ℝ) :
    schweitzerReward R y = fun s a ↦ R s a / y s a := by rfl

/-- Pointwise evaluation of `schweitzerReward`. -/
@[simp, grind =] theorem schweitzerReward_apply {S A : Type*} (R y : S → A → ℝ) (s : S)
    (a : A) : schweitzerReward R y s a = R s a / y s a := by rfl

/-- Schweitzer transformed transition kernel (`tex/supplementary.tex:258-263`). -/
def schweitzerKernel {S A : Type*} [DecidableEq S] (P : S → A → S → ℝ) (y : S → A → ℝ)
    (η : ℝ) (s : S) (a : A) (s' : S) : ℝ :=
  if s' = s then 1 + η * (P s a s - 1) / y s a else η * P s a s' / y s a

/-- Definitional equality for `schweitzerKernel`. -/
theorem schweitzerKernel_def {S A : Type*} [DecidableEq S] (P : S → A → S → ℝ) (y : S → A → ℝ)
    (η : ℝ) : schweitzerKernel P y η = fun s a s' ↦
      if s' = s then 1 + η * (P s a s - 1) / y s a else η * P s a s' / y s a := by rfl

/-- Pointwise evaluation of `schweitzerKernel`. -/
@[simp, grind =] theorem schweitzerKernel_apply {S A : Type*} [DecidableEq S]
    (P : S → A → S → ℝ) (y : S → A → ℝ) (η : ℝ) (s : S) (a : A) (s' : S) :
    schweitzerKernel P y η s a s' =
      if s' = s then 1 + η * (P s a s - 1) / y s a else η * P s a s' / y s a := by rfl

/-- Diagonal entry of `schweitzerKernel`. -/
@[grind =] theorem schweitzerKernel_diag {S A : Type*} [DecidableEq S] (P : S → A → S → ℝ)
    (y : S → A → ℝ) (η : ℝ) (s : S) (a : A) :
    schweitzerKernel P y η s a s = 1 + η * (P s a s - 1) / y s a := by simp

/-- Off-diagonal entry of `schweitzerKernel`. -/
@[grind =] theorem schweitzerKernel_of_ne {S A : Type*} [DecidableEq S]
    (P : S → A → S → ℝ) (y : S → A → ℝ) (η : ℝ) {s s' : S} (h : s' ≠ s) (a : A) :
    schweitzerKernel P y η s a s' = η * P s a s' / y s a := by simp [h]

/-- Under `0 < η ≤ y(s, a)`, `schweitzerKernel P y η` is an `IsMDPTransitionKernel`. -/
theorem isMDPTransitionKernel_schweitzerKernel {S A : Type*} [Fintype S] [DecidableEq S]
    {P : S → A → S → ℝ} {y : S → A → ℝ} {η : ℝ}
    (hP : IsMDPTransitionKernel P) (hη : ∀ s a, 0 < η ∧ η ≤ y s a) :
    IsMDPTransitionKernel (schweitzerKernel P y η) := by
  rw [isMDPTransitionKernel_iff]; intro a; refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · have hη0 := (hη s a).1; have hy0 := hη0.trans_le (hη s a).2
    by_cases hss' : s' = s
    · subst hss'; rw [schweitzerKernel_diag]
      have hP_le : P s' a s' ≤ 1 := by
        simpa [hP.sum_eq_one s' a] using
          Finset.single_le_sum (fun u _ ↦ hP.nonneg s' a u) (Finset.mem_univ s')
      have hfrac : η * (1 - P s' a s') / y s' a ≤ 1 :=
        (div_le_one hy0).mpr (by nlinarith [(hη s' a).2, hP.nonneg s' a s'])
      linarith [show 1 + η * (P s' a s' - 1) / y s' a =
        1 - η * (1 - P s' a s') / y s' a by ring]
    · rw [schweitzerKernel_of_ne P y η hss' a]
      exact div_nonneg (mul_nonneg hη0.le (hP.nonneg s a s')) hy0.le
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s), schweitzerKernel_diag]
    have hsum : ∑ s' ∈ Finset.univ.erase s, schweitzerKernel P y η s a s' =
        η * (1 - P s a s) / y s a := by
      rw [Finset.sum_congr rfl fun s' hs' ↦
          schweitzerKernel_of_ne P y η (Finset.ne_of_mem_erase hs') a,
        ← Finset.sum_div, ← Finset.mul_sum,
        show ∑ s' ∈ Finset.univ.erase s, P s a s' = 1 - P s a s by
          linarith [Finset.add_sum_erase Finset.univ (fun s' ↦ P s a s') (Finset.mem_univ s),
            hP.sum_eq_one s a]]
    rw [hsum]; ring

/-- Expansion of the one-step Schweitzer kernel expectation of `h` in terms of `P`. -/
theorem schweitzerKernel_mulVec {S A : Type*} [Fintype S] [DecidableEq S]
    (P : S → A → S → ℝ) (y : S → A → ℝ) (η : ℝ) (h : S → ℝ) (s : S) (a : A) :
    ∑ s' : S, schweitzerKernel P y η s a s' * h s' =
      h s + (η / y s a) * (∑ s' : S, P s a s' * h s' - h s) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s), schweitzerKernel_diag,
    Finset.sum_congr rfl fun s' hs' ↦ by
      rw [schweitzerKernel_of_ne P y η (Finset.ne_of_mem_erase hs') a],
    show ∑ s' ∈ Finset.univ.erase s, η * P s a s' / y s a * h s' =
      (η / y s a) * ∑ s' ∈ Finset.univ.erase s, P s a s' * h s' by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    ← Finset.add_sum_erase Finset.univ (fun s' ↦ P s a s' * h s') (Finset.mem_univ s)]
  ring

private lemma sSup_range_const_add {A : Type*} [Finite A] [Nonempty A] (c : ℝ) (f : A → ℝ) :
    sSup (Set.range fun a : A ↦ c + f a) = c + sSup (Set.range f) := by
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨a, rfl⟩
    exact add_le_add_right (le_csSup (Set.finite_range _).bddAbove ⟨a, rfl⟩) c
  · rw [add_comm c, ← le_sub_iff_add_le]; refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨a, rfl⟩; rw [le_sub_iff_add_le, add_comm _ c]
    exact le_csSup (Set.finite_range _).bddAbove ⟨a, rfl⟩

private lemma eq_sSup_div_iff_sSup_sub_mul_eq_zero {A : Type*} [Finite A] [Nonempty A]
    (f y : A → ℝ) (hy : ∀ a, 0 < y a) (g : ℝ) :
    g = sSup (Set.range fun a : A ↦ f a / y a) ↔
      sSup (Set.range fun a : A ↦ f a - g * y a) = 0 := by
  have hb1 : BddAbove (Set.range fun a : A ↦ f a / y a) := (Set.finite_range _).bddAbove
  have hb2 : BddAbove (Set.range fun a : A ↦ f a - g * y a) := (Set.finite_range _).bddAbove
  constructor <;> intro h
  · obtain ⟨a₀, ha₀⟩ := (Set.finite_range fun a : A ↦ f a / y a).isCompact.sSup_mem
      (Set.range_nonempty _)
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
    · rintro _ ⟨a, rfl⟩; linarith [(div_le_iff₀ (hy a)).mp (h ▸ le_csSup hb1 ⟨a, rfl⟩)]
    · have hz : f a₀ - g * y a₀ = 0 := by
        rw [← ha₀.trans h.symm, div_mul_cancel₀ _ (hy a₀).ne', sub_self]
      exact hz ▸ le_csSup hb2 ⟨a₀, rfl⟩
  · obtain ⟨a₀, ha₀⟩ := (Set.finite_range fun a : A ↦ f a - g * y a).isCompact.sSup_mem
      (Set.range_nonempty _)
    refine le_antisymm ?_ (csSup_le (Set.range_nonempty _) ?_)
    · have hdiv : g = f a₀ / y a₀ := by rw [eq_div_iff (hy a₀).ne']; linarith [ha₀.trans h]
      exact hdiv ▸ le_csSup hb1 ⟨a₀, rfl⟩
    · rintro _ ⟨a, rfl⟩; exact (div_le_iff₀ (hy a)).mpr (by linarith [h ▸ le_csSup hb2 ⟨a, rfl⟩])

/-- **Schweitzer ACOE invariance**: `(g, h)` satisfies `SatisfiesACOE` for the Schweitzer MDP iff
`(g, η • h)` solves the Semi-MDP average-reward optimality equation with holding times `y s a`. -/
theorem schweitzer_satisfiesACOE_iff {S A : Type*} [Fintype S] [DecidableEq S]
    [Finite A] [Nonempty A] (R : S → A → ℝ) (P : S → A → S → ℝ) (y : S → A → ℝ)
    (η g : ℝ) (h : S → ℝ) (hP : ∀ s a, ∑ s' : S, P s a s' = 1) (hy : ∀ s a, 0 < y s a) :
    SatisfiesACOE (schweitzerReward R y) (fun _ _ ↦ 0)
        (fun a ↦ Matrix.mulVecLin (Matrix.of fun u v ↦ schweitzerKernel P y η u a v)) 0 g h ↔
      ∀ s : S, sSup (Set.range fun a : A ↦
        R s a - g * y s a + ∑ s' : S, P s a s' * (η * h s' - η * h s)) = 0 := by
  rw [satisfiesACOE_iff]; refine forall_congr' fun s ↦ ?_
  have hQ (a : A) : averageQValue (schweitzerReward R y) (fun _ _ ↦ 0)
      (fun b ↦ Matrix.mulVecLin (Matrix.of fun u v ↦ schweitzerKernel P y η u b v)) 0 h s a =
      h s + (R s a + ∑ s' : S, P s a s' * (η * h s' - η * h s)) / y s a := by
    rw [averageQValue_apply, zero_mul, sub_zero, schweitzerReward_apply, Matrix.mulVecLin_apply,
      show (Matrix.of (fun u v ↦ schweitzerKernel P y η u a v) *ᵥ h) s =
        ∑ s' : S, schweitzerKernel P y η s a s' * h s' by
          simp [Matrix.mulVec, dotProduct, Matrix.of_apply],
      schweitzerKernel_mulVec]
    have hsum_diff : ∑ s' : S, P s a s' * (η * h s' - η * h s) =
        η * (∑ s' : S, P s a s' * h s' - h s) := by
      rw [show (fun s' ↦ P s a s' * (η * h s' - η * h s)) =
          fun s' ↦ η * (P s a s' * h s') - P s a s' * (η * h s) from funext fun _ ↦ by ring,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hP s a, one_mul]; ring
    rw [hsum_diff]; ring
  rw [averageBellmanOp_apply, funext_iff.mpr hQ |> fun _ ↦ congrArg (fun f ↦ sSup (Set.range f))
    (funext hQ), sSup_range_const_add,
    show (g + h s = h s + sSup (Set.range fun a : A ↦
        (R s a + ∑ s' : S, P s a s' * (η * h s' - η * h s)) / y s a)) ↔
      g = sSup (Set.range fun a : A ↦
        (R s a + ∑ s' : S, P s a s' * (η * h s' - η * h s)) / y s a) from
      ⟨fun e ↦ by linarith, fun e ↦ by linarith⟩,
    eq_sSup_div_iff_sSup_sub_mul_eq_zero _ _ (hy s)]
  simp_rw [add_sub_right_comm]

/-- Cost-minimization `IsAvgBellmanSol` bridge for the Schweitzer transformation, derived via
`isAvgBellmanSol_iff_satisfiesACOE`. -/
theorem schweitzer_isAvgBellmanSol_iff {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [Nonempty A] (R : S → A → ℝ) (P : S → A → S → ℝ) (y : S → A → ℝ)
    (η g : ℝ) (h : S → ℝ) (hP : ∀ s a, ∑ s' : S, P s a s' = 1) (hy : ∀ s a, 0 < y s a) :
    IsAvgBellmanSol (schweitzerKernel P y η) (fun s a ↦ -schweitzerReward R y s a) (-g) (-h) ↔
      ∀ s : S, sSup (Set.range fun a : A ↦
        R s a - g * y s a + ∑ s' : S, P s a s' * (η * h s' - η * h s)) = 0 := by
  rw [isAvgBellmanSol_iff_satisfiesACOE]
  simpa only [neg_neg] using schweitzer_satisfiesACOE_iff R P y η g h hP hy

/-- **Uniqueness of scalar Semi-MDP gain**: any two Semi-MDP ACOE solutions have `g₁ = g₂`,
proved via Schweitzer transformation and `acoe_gain_unique_finite`. -/
theorem schweitzer_gain_unique {S A : Type*} [Fintype S] [Nonempty S]
    [Finite A] [Nonempty A] {R : S → A → ℝ} {P : S → A → S → ℝ} {y : S → A → ℝ}
    (hP : IsMDPTransitionKernel P) (hy : ∀ s a, 0 < y s a) {g₁ g₂ : ℝ} {V₁ V₂ : S → ℝ}
    (hsol₁ : ∀ s : S, sSup (Set.range fun a : A ↦
      R s a - g₁ * y s a + ∑ s' : S, P s a s' * (V₁ s' - V₁ s)) = 0)
    (hsol₂ : ∀ s : S, sSup (Set.range fun a : A ↦
      R s a - g₂ * y s a + ∑ s' : S, P s a s' * (V₂ s' - V₂ s)) = 0) : g₁ = g₂ := by
  classical
  have := Fintype.ofFinite A
  let η : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun p : S × A ↦ y p.1 p.2)
  have hη : ∀ s a, 0 < η ∧ η ≤ y s a := fun s a ↦
    ⟨(Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hy p.1 p.2,
      Finset.inf'_le (fun p : S × A ↦ y p.1 p.2) (Finset.mem_univ (s, a))⟩
  have hη0 : 0 < η := (hη (Classical.arbitrary S) (Classical.arbitrary A)).1
  let h₁ : S → ℝ := fun s ↦ η⁻¹ * V₁ s; let h₂ : S → ℝ := fun s ↦ η⁻¹ * V₂ s
  have hACOE₁ : SatisfiesACOE (schweitzerReward R y) (fun _ _ ↦ 0)
      (fun a ↦ Matrix.mulVecLin (Matrix.of fun u v ↦ schweitzerKernel P y η u a v)) 0 g₁ h₁ :=
    (schweitzer_satisfiesACOE_iff R P y η g₁ h₁ hP.sum_eq_one hy).mpr fun s ↦ by
      simpa only [h₁, mul_inv_cancel_left₀ hη0.ne'] using hsol₁ s
  have hACOE₂ : SatisfiesACOE (schweitzerReward R y) (fun _ _ ↦ 0)
      (fun a ↦ Matrix.mulVecLin (Matrix.of fun u v ↦ schweitzerKernel P y η u a v)) 0 g₂ h₂ :=
    (schweitzer_satisfiesACOE_iff R P y η g₂ h₂ hP.sum_eq_one hy).mpr fun s ↦ by
      simpa only [h₂, mul_inv_cancel_left₀ hη0.ne'] using hsol₂ s
  exact acoe_gain_unique_finite
    (isMarkovExpectationOp_mdpKernelOp (isMDPTransitionKernel_schweitzerKernel hP hη))
    hACOE₁ (B₁ := Finset.univ.sup' Finset.univ_nonempty fun s ↦ |h₁ s|)
      (fun s ↦ Finset.le_sup' (fun u ↦ |h₁ u|) (Finset.mem_univ s))
    hACOE₂ (B₂ := Finset.univ.sup' Finset.univ_nonempty fun s ↦ |h₂ s|)
      (fun s ↦ Finset.le_sup' (fun u ↦ |h₂ u|) (Finset.mem_univ s))

end SchweitzerTransformation

/-! ### Stationary queueing Semi-MDP rates and generator -/

section StationaryQueueSemiMDP

/-- Time-averaged arrival rate `E_t[Λ_k(t)] = (∫ t in 0..tH, lam k t) / tH`
(`tex/methods_aggregation.tex:66`, `tex/supplementary.tex:237`). -/
def avgArrivalRate {κ : Type*} (lam : κ → ℝ → ℝ) (tH : ℝ) (k : κ) : ℝ :=
  (∫ t in (0 : ℝ)..tH, lam k t) / tH

/-- Definitional equality for `avgArrivalRate`. -/
theorem avgArrivalRate_def {κ : Type*} (lam : κ → ℝ → ℝ) (tH : ℝ) :
    avgArrivalRate lam tH = fun k ↦ (∫ t in (0 : ℝ)..tH, lam k t) / tH := by rfl

/-- Pointwise evaluation of `avgArrivalRate`. -/
@[simp, grind =] theorem avgArrivalRate_apply {κ : Type*} (lam : κ → ℝ → ℝ) (tH : ℝ) (k : κ) :
    avgArrivalRate lam tH k = (∫ t in (0 : ℝ)..tH, lam k t) / tH := by rfl

/-- Nonnegativity of `avgArrivalRate` for nonnegative arrival rates over `[0, tH]`. -/
theorem avgArrivalRate_nonneg {κ : Type*} {lam : κ → ℝ → ℝ} {tH : ℝ} (htH : 0 ≤ tH) (k : κ)
    (hlam : ∀ t ∈ Set.Icc (0 : ℝ) tH, 0 ≤ lam k t) : 0 ≤ avgArrivalRate lam tH k :=
  div_nonneg (intervalIntegral.integral_nonneg htH hlam) htH

/-- For a constant arrival rate `c` and `tH ≠ 0`, `avgArrivalRate` equals `c`. -/
theorem avgArrivalRate_const {κ : Type*} (c tH : ℝ) (htH : tH ≠ 0) (k : κ) :
    avgArrivalRate (fun _ _ ↦ c) tH k = c := by
  rw [avgArrivalRate_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_div_cancel_left₀ _ htH]

/-- Upper bound `avgArrivalRate lam tH k ≤ M` when `lam k ≤ M` on `[0, tH]`. -/
theorem avgArrivalRate_le {κ : Type*} {lam : κ → ℝ → ℝ} {tH M : ℝ} (htH : 0 < tH) (k : κ)
    (hint : IntervalIntegrable (lam k) volume 0 tH)
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) tH, lam k t ≤ M) : avgArrivalRate lam tH k ≤ M := by
  rw [avgArrivalRate_apply, div_le_iff₀ htH]
  simpa [smul_eq_mul, mul_comm] using
    intervalIntegral.integral_mono_on htH.le hint intervalIntegrable_const hle

section QueueRates

variable {κ : Type*} [Fintype κ] {Nserv : ℕ}

/-- Total stationary event rate `Λ_total(n) = ∑ k, avgLam k + ∑ k, n_k * μ_k`
(`tex/supplementary.tex:277`). -/
def totalEventRate (avgLam mu : κ → ℝ) (n : ServerAllocation κ Nserv) : ℝ :=
  ∑ k : κ, avgLam k + ∑ k : κ, (n.counts k : ℝ) * mu k

/-- Definitional equality for `totalEventRate`. -/
theorem totalEventRate_def (avgLam mu : κ → ℝ) :
    totalEventRate (Nserv := Nserv) avgLam mu =
      fun n ↦ ∑ k : κ, avgLam k + ∑ k : κ, (n.counts k : ℝ) * mu k := by rfl

/-- Pointwise evaluation of `totalEventRate`. -/
@[simp, grind =] theorem totalEventRate_apply (avgLam mu : κ → ℝ) (n : ServerAllocation κ Nserv) :
    totalEventRate avgLam mu n = ∑ k : κ, avgLam k + ∑ k : κ, (n.counts k : ℝ) * mu k := by rfl

/-- Nonnegativity of `totalEventRate`. -/
theorem totalEventRate_nonneg {avgLam mu : κ → ℝ} (hlam : ∀ k, 0 ≤ avgLam k)
    (hmu : ∀ k, 0 ≤ mu k) (n : ServerAllocation κ Nserv) : 0 ≤ totalEventRate avgLam mu n :=
  add_nonneg (Finset.sum_nonneg fun k _ ↦ hlam k)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hmu k))

/-- Coordinatewise monotonicity of `totalEventRate` in server occupancy `n`. -/
theorem totalEventRate_mono (avgLam : κ → ℝ) {mu : κ → ℝ} (hmu : ∀ k, 0 ≤ mu k)
    {n₁ n₂ : ServerAllocation κ Nserv} (h12 : n₁ ≤ n₂) :
    totalEventRate avgLam mu n₁ ≤ totalEventRate avgLam mu n₂ :=
  add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h12 k)) (hmu k))

/-- Expected Semi-MDP holding time `y(n) = 1 / Λ_total(n)` (`tex/supplementary.tex:275`). -/
def semiMDPHoldingTime (avgLam mu : κ → ℝ) (n : ServerAllocation κ Nserv) : ℝ :=
  1 / totalEventRate avgLam mu n

/-- Definitional equality for `semiMDPHoldingTime`. -/
theorem semiMDPHoldingTime_def (avgLam mu : κ → ℝ) :
    semiMDPHoldingTime (Nserv := Nserv) avgLam mu =
      fun n ↦ 1 / totalEventRate avgLam mu n := by rfl

/-- Pointwise evaluation of `semiMDPHoldingTime`. -/
@[simp, grind =] theorem semiMDPHoldingTime_apply (avgLam mu : κ → ℝ)
    (n : ServerAllocation κ Nserv) :
    semiMDPHoldingTime avgLam mu n = 1 / totalEventRate avgLam mu n := by rfl

/-- Positivity of `semiMDPHoldingTime` whenever `totalEventRate > 0`. -/
theorem semiMDPHoldingTime_pos {avgLam mu : κ → ℝ} {n : ServerAllocation κ Nserv}
    (hpos : 0 < totalEventRate avgLam mu n) : 0 < semiMDPHoldingTime avgLam mu n :=
  one_div_pos.mpr hpos

end QueueRates

section QueueGenerator

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}

/-- Maximum stationary total event rate `max_n Λ_total(n)` (`tex/supplementary.tex:280`). -/
def maxTotalEventRate (avgLam mu : κ → ℝ) (Nserv : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun n : ServerAllocation κ Nserv ↦ totalEventRate avgLam mu n)

/-- Definitional equality for `maxTotalEventRate`. -/
theorem maxTotalEventRate_def (avgLam mu : κ → ℝ) (Nserv : ℕ) :
    maxTotalEventRate avgLam mu Nserv = Finset.univ.sup' Finset.univ_nonempty
      (fun n : ServerAllocation κ Nserv ↦ totalEventRate avgLam mu n) := by rfl

/-- Upper bound `totalEventRate avgLam mu n ≤ maxTotalEventRate avgLam mu Nserv`. -/
theorem totalEventRate_le_maxTotalEventRate (avgLam mu : κ → ℝ) (n : ServerAllocation κ Nserv) :
    totalEventRate avgLam mu n ≤ maxTotalEventRate avgLam mu Nserv :=
  Finset.le_sup' (fun m : ServerAllocation κ Nserv ↦ totalEventRate avgLam mu m)
    (Finset.mem_univ n)

/-- Nonnegativity of `maxTotalEventRate`. -/
theorem maxTotalEventRate_nonneg {avgLam mu : κ → ℝ} (hlam : ∀ k, 0 ≤ avgLam k)
    (hmu : ∀ k, 0 ≤ mu k) (Nserv : ℕ) : 0 ≤ maxTotalEventRate avgLam mu Nserv :=
  (totalEventRate_nonneg hlam hmu (0 : ServerAllocation κ Nserv)).trans
    (totalEventRate_le_maxTotalEventRate avgLam mu 0)

/-- Closed-form identity `maxTotalEventRate = ∑ k, avgLam k + Nserv * max_k μ_k`. -/
theorem maxTotalEventRate_eq_add_mul_sup' [Nonempty κ] (avgLam : κ → ℝ) {mu : κ → ℝ}
    (hmu : ∀ k, 0 ≤ mu k) (Nserv : ℕ) : maxTotalEventRate avgLam mu Nserv =
      ∑ k : κ, avgLam k + (Nserv : ℝ) * Finset.univ.sup' Finset.univ_nonempty mu := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty mu
  have hM0 : 0 ≤ M := (hmu (Classical.arbitrary κ)).trans (Finset.le_sup' mu (Finset.mem_univ _))
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun n _ ↦ add_le_add le_rfl ?_) ?_
  · calc ∑ k : κ, (n.counts k : ℝ) * mu k
        ≤ ∑ k : κ, (n.counts k : ℝ) * M := Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' mu (Finset.mem_univ k)) (Nat.cast_nonneg _)
      _ = (ServerAllocation.totalBusy n : ℝ) * M := by
            rw [← Finset.sum_mul, ServerAllocation.totalBusy_def, Nat.cast_sum]
      _ ≤ (Nserv : ℝ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n.totalBusy_le) hM0
  · obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty mu
    let n₀ : ServerAllocation κ Nserv := ⟨fun j ↦ if j = k₀ then Nserv else 0, by simp⟩
    have hn₀ : totalEventRate avgLam mu n₀ = ∑ k : κ, avgLam k + (Nserv : ℝ) * M := by
      simp [totalEventRate_apply, n₀, ← hk₀, M]
    exact hn₀ ▸ totalEventRate_le_maxTotalEventRate avgLam mu n₀

/-- Uniform lower bound `(maxTotalEventRate avgLam mu Nserv)⁻¹ ≤ semiMDPHoldingTime`. -/
theorem inv_maxTotalEventRate_le_semiMDPHoldingTime {avgLam mu : κ → ℝ}
    {n : ServerAllocation κ Nserv} (hpos : 0 < totalEventRate avgLam mu n) :
    (maxTotalEventRate avgLam mu Nserv)⁻¹ ≤ semiMDPHoldingTime avgLam mu n := by
  rw [semiMDPHoldingTime_apply, one_div]
  exact inv_anti₀ hpos (totalEventRate_le_maxTotalEventRate avgLam mu n)

/-- Departure state update `removeOneClass n k` decrementing `n.counts k` by `1`. -/
def removeOneClass (n : ServerAllocation κ Nserv) (k : κ) : ServerAllocation κ Nserv :=
  ⟨fun j ↦ if j = k then n.counts j - 1 else n.counts j,
    le_trans (Finset.sum_le_sum fun j _ ↦ by split_ifs <;> omega) n.sum_le⟩

/-- Coordinatewise counts of `removeOneClass n k`. -/
@[simp, grind =] theorem removeOneClass_counts (n : ServerAllocation κ Nserv) (k j : κ) :
    (removeOneClass n k).counts j = if j = k then n.counts j - 1 else n.counts j := by rfl

/-- When `n.counts k = 0`, `removeOneClass n k = n`. -/
theorem removeOneClass_of_eq_zero {n : ServerAllocation κ Nserv} {k : κ} (hk : n.counts k = 0) :
    removeOneClass n k = n := by
  ext j; rw [removeOneClass_counts]; split_ifs with hjk <;> [subst hjk; rfl]; omega

/-- When `0 < n.counts k`, `removeOneClass n k ≠ n`. -/
theorem removeOneClass_ne_of_pos {n : ServerAllocation κ Nserv} {k : κ} (hk : 0 < n.counts k) :
    removeOneClass n k ≠ n := by
  intro heq
  have h := congrArg (fun m : ServerAllocation κ Nserv ↦ m.counts k) heq
  rw [removeOneClass_counts, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)] at h; omega

/-- When `0 < n.counts k`, `totalBusy (removeOneClass n k) = totalBusy n - 1`. -/
theorem totalBusy_removeOneClass_of_pos {n : ServerAllocation κ Nserv} {k : κ}
    (hk : 0 < n.counts k) :
    ServerAllocation.totalBusy (removeOneClass n k) = ServerAllocation.totalBusy n - 1 := by
  simp only [ServerAllocation.totalBusy_def, removeOneClass_counts]
  rw [← Finset.add_sum_erase Finset.univ
      (fun j ↦ if j = k then n.counts j - 1 else n.counts j) (Finset.mem_univ k),
    ← Finset.add_sum_erase Finset.univ n.counts (Finset.mem_univ k)]
  simp only [↓reduceIte]
  have hrest : ∑ j ∈ Finset.univ.erase k, (if j = k then n.counts j - 1 else n.counts j) =
      ∑ j ∈ Finset.univ.erase k, n.counts j :=
    Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
  rw [hrest]; omega

/-- When `0 < n.counts k`, `totalBusy (removeOneClass n k) < totalBusy n`. -/
theorem totalBusy_removeOneClass_lt_of_pos {n : ServerAllocation κ Nserv} {k : κ}
    (hk : 0 < n.counts k) :
    ServerAllocation.totalBusy (removeOneClass n k) < ServerAllocation.totalBusy n := by
  have hle : n.counts k ≤ ServerAllocation.totalBusy n :=
    ServerAllocation.totalBusy_def n ▸
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
  rw [totalBusy_removeOneClass_of_pos hk]; omega

/-- CTMC generator matrix `Q(n, n')` under acceptance probabilities `accProb n k ∈ [0, 1]`. -/
def stationaryQueueGenerator (avgLam mu : κ → ℝ) (accProb : ServerAllocation κ Nserv → κ → ℝ)
    (n n' : ServerAllocation κ Nserv) : ℝ :=
  (∑ k : κ, if 0 < n.counts k ∧ n' = removeOneClass n k then (n.counts k : ℝ) * mu k else 0) +
    if ServerAllocation.totalBusy n < Nserv then
      ∑ k : κ, if n' = ServerAllocation.acceptAllocation n k then avgLam k * accProb n k else 0
    else 0

/-- Definitional equality for `stationaryQueueGenerator`. -/
theorem stationaryQueueGenerator_def (avgLam mu : κ → ℝ)
    (accProb : ServerAllocation κ Nserv → κ → ℝ) :
    stationaryQueueGenerator avgLam mu accProb = fun n n' ↦
      (∑ k : κ, if 0 < n.counts k ∧ n' = removeOneClass n k then (n.counts k : ℝ) * mu k else 0) +
        if ServerAllocation.totalBusy n < Nserv then
          ∑ k : κ,
            if n' = ServerAllocation.acceptAllocation n k then avgLam k * accProb n k else 0
        else 0 := by rfl

/-- Pointwise evaluation of `stationaryQueueGenerator`. -/
@[simp, grind =] theorem stationaryQueueGenerator_apply (avgLam mu : κ → ℝ)
    (accProb : ServerAllocation κ Nserv → κ → ℝ) (n n' : ServerAllocation κ Nserv) :
    stationaryQueueGenerator avgLam mu accProb n n' =
      (∑ k : κ, if 0 < n.counts k ∧ n' = removeOneClass n k then (n.counts k : ℝ) * mu k else 0) +
        if ServerAllocation.totalBusy n < Nserv then
          ∑ k : κ,
            if n' = ServerAllocation.acceptAllocation n k then avgLam k * accProb n k else 0
        else 0 := by rfl

/-- Diagonal entries of `stationaryQueueGenerator` vanish identically. -/
@[grind =] theorem stationaryQueueGenerator_self (avgLam mu : κ → ℝ)
    (accProb : ServerAllocation κ Nserv → κ → ℝ) (n : ServerAllocation κ Nserv) :
    stationaryQueueGenerator avgLam mu accProb n n = 0 := by
  rw [stationaryQueueGenerator_apply]
  have h1 : ∑ k : κ, (if 0 < n.counts k ∧ n = removeOneClass n k then
      (n.counts k : ℝ) * mu k else 0) = 0 := Finset.sum_eq_zero fun k _ ↦ by
    split_ifs with h <;> [exact absurd h.2.symm (removeOneClass_ne_of_pos h.1); rfl]
  have h2 : (if ServerAllocation.totalBusy n < Nserv then
      ∑ k : κ, if n = ServerAllocation.acceptAllocation n k then avgLam k * accProb n k else 0
      else 0) = 0 := by
    split_ifs with hn
    · refine Finset.sum_eq_zero fun k _ ↦ ?_; split_ifs with heq
      · have hb := ServerAllocation.totalBusy_acceptAllocation_of_lt hn k; rw [← heq] at hb; omega
      · rfl
    · rfl
  rw [h1, h2, add_zero]

/-- Off-diagonal nonnegativity of `stationaryQueueGenerator`. -/
theorem isNonnegOffDiag_stationaryQueueGenerator {avgLam mu : κ → ℝ}
    {accProb : ServerAllocation κ Nserv → κ → ℝ} (hlam : ∀ k, 0 ≤ avgLam k)
    (hmu : ∀ k, 0 ≤ mu k) (hacc : ∀ n k, 0 ≤ accProb n k) :
    IsNonnegOffDiag (stationaryQueueGenerator avgLam mu accProb) := fun n n' _ ↦ by
  rw [stationaryQueueGenerator_apply]
  refine add_nonneg (Finset.sum_nonneg fun k _ ↦ by
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (hmu k)
    · exact le_rfl) ?_
  split_ifs
  · exact Finset.sum_nonneg fun k _ ↦ by
      split_ifs
      · exact mul_nonneg (hlam k) (hacc n k)
      · exact le_rfl
  · exact le_rfl

/-- Exact outgoing rate of `stationaryQueueGenerator`. -/
theorem outgoingRate_stationaryQueueGenerator (avgLam mu : κ → ℝ)
    (accProb : ServerAllocation κ Nserv → κ → ℝ) (n : ServerAllocation κ Nserv) :
    outgoingRate (stationaryQueueGenerator avgLam mu accProb) n =
      ∑ k : κ, (n.counts k : ℝ) * mu k +
        if ServerAllocation.totalBusy n < Nserv then ∑ k : κ, avgLam k * accProb n k else 0 := by
  rw [outgoingRate_def,
    show ∑ n' ∈ Finset.univ.erase n, stationaryQueueGenerator avgLam mu accProb n n' =
        ∑ n', stationaryQueueGenerator avgLam mu accProb n n' by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n),
        stationaryQueueGenerator_self, zero_add]]
  simp_rw [stationaryQueueGenerator_apply, Finset.sum_add_distrib]; congr 1
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : 0 < n.counts k
    · simp [hk, Finset.sum_ite_eq']
    · simp [Nat.eq_zero_of_not_pos hk]
  · split_ifs with hn
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by simp [Finset.sum_ite_eq']
    · simp

/-- Outgoing rate of `stationaryQueueGenerator` is bounded by `totalEventRate` when
`accProb ≤ 1`. -/
theorem outgoingRate_stationaryQueueGenerator_le_totalEventRate {avgLam mu : κ → ℝ}
    {accProb : ServerAllocation κ Nserv → κ → ℝ} (hlam : ∀ k, 0 ≤ avgLam k)
    (hacc1 : ∀ n k, accProb n k ≤ 1) (n : ServerAllocation κ Nserv) :
    outgoingRate (stationaryQueueGenerator avgLam mu accProb) n ≤ totalEventRate avgLam mu n := by
  rw [outgoingRate_stationaryQueueGenerator, totalEventRate_apply, add_comm]
  refine add_le_add ?_ le_rfl
  split_ifs
  · exact Finset.sum_le_sum fun k _ ↦ by
      simpa using mul_le_mul_of_nonneg_left (hacc1 n k) (hlam k)
  · exact Finset.sum_nonneg fun k _ ↦ hlam k

/-- Uniformization bound `IsUniformizationBound` under `0 < ν` and `maxTotalEventRate ≤ ν`. -/
theorem isUniformizationBound_stationaryQueueGenerator {avgLam mu : κ → ℝ}
    {accProb : ServerAllocation κ Nserv → κ → ℝ} (hlam : ∀ k, 0 ≤ avgLam k)
    (hacc1 : ∀ n k, accProb n k ≤ 1) {ν : ℝ} (hν_pos : 0 < ν)
    (hν_le : maxTotalEventRate avgLam mu Nserv ≤ ν) :
    IsUniformizationBound (stationaryQueueGenerator avgLam mu accProb) ν :=
  ⟨hν_pos, fun n ↦ (outgoingRate_stationaryQueueGenerator_le_totalEventRate hlam hacc1 n).trans
    ((totalEventRate_le_maxTotalEventRate avgLam mu n).trans hν_le)⟩

/-- Row-stochasticity of the uniformized transition matrix of `stationaryQueueGenerator`. -/
theorem isRowStochasticKernel_uniformized_stationaryQueueGenerator {avgLam mu : κ → ℝ}
    {accProb : ServerAllocation κ Nserv → κ → ℝ} (hlam : ∀ k, 0 ≤ avgLam k)
    (hmu : ∀ k, 0 ≤ mu k) (hacc0 : ∀ n k, 0 ≤ accProb n k) (hacc1 : ∀ n k, accProb n k ≤ 1)
    {ν : ℝ} (hν_pos : 0 < ν) (hν_le : maxTotalEventRate avgLam mu Nserv ≤ ν) :
    IsRowStochasticKernel (uniformizedMatrix (stationaryQueueGenerator avgLam mu accProb) ν) :=
  isRowStochasticKernel_uniformizedMatrix
    (isNonnegOffDiag_stationaryQueueGenerator hlam hmu hacc0)
    (isUniformizationBound_stationaryQueueGenerator hlam hacc1 hν_pos hν_le)

/-- Exact evaluation of `rateDiffSum` for `stationaryQueueGenerator`. -/
theorem rateDiffSum_stationaryQueueGenerator (avgLam mu : κ → ℝ)
    (accProb : ServerAllocation κ Nserv → κ → ℝ) (V : ServerAllocation κ Nserv → ℝ)
    (n : ServerAllocation κ Nserv) :
    rateDiffSum (stationaryQueueGenerator avgLam mu accProb) V n =
      ∑ k : κ, (n.counts k : ℝ) * mu k * (V (removeOneClass n k) - V n) +
        if ServerAllocation.totalBusy n < Nserv then
          ∑ k : κ, avgLam k * accProb n k * (V (ServerAllocation.acceptAllocation n k) - V n)
        else 0 := by
  rw [rateDiffSum_def,
    show ∑ n' ∈ Finset.univ.erase n,
          stationaryQueueGenerator avgLam mu accProb n n' * (V n' - V n) =
        ∑ n', stationaryQueueGenerator avgLam mu accProb n n' * (V n' - V n) by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n), sub_self, mul_zero, zero_add]]
  simp_rw [stationaryQueueGenerator_apply, add_mul, Finset.sum_add_distrib]; congr 1
  · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : 0 < n.counts k
    · simp [hk, ite_mul, Finset.sum_ite_eq']
    · simp [Nat.eq_zero_of_not_pos hk]
  · split_ifs with hn
    · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [ite_mul, Finset.sum_ite_eq']
    · simp

/-- With holding times `semiMDPHoldingTime` and step `η = ν⁻¹`, the Schweitzer transformation of
the embedded jump chain at rate `totalEventRate` equals `uniformizedMatrix Q ν`. -/
theorem schweitzerKernel_uniformized_eq {A : Type*} (avgLam mu : κ → ℝ)
    (Q : A → ServerAllocation κ Nserv → ServerAllocation κ Nserv → ℝ) {ν : ℝ} (hν : ν ≠ 0)
    (n : ServerAllocation κ Nserv) (a : A) (n' : ServerAllocation κ Nserv)
    (hΛ : totalEventRate avgLam mu n ≠ 0) :
    schweitzerKernel (fun u b v ↦ uniformizedMatrix (Q b) (totalEventRate avgLam mu u) u v)
        (fun u _ ↦ semiMDPHoldingTime avgLam mu u) ν⁻¹ n a n' =
      uniformizedMatrix (Q a) ν n n' := by
  by_cases h : n' = n
  · subst h; rw [schweitzerKernel_diag, uniformizedMatrix_diag, uniformizedMatrix_diag,
      semiMDPHoldingTime_apply]; field_simp [hΛ, hν]; ring
  · rw [schweitzerKernel_of_ne _ _ _ h, uniformizedMatrix_of_ne _ _ (Ne.symm h),
      uniformizedMatrix_of_ne _ _ (Ne.symm h), semiMDPHoldingTime_apply]; field_simp [hΛ, hν]

end QueueGenerator

end StationaryQueueSemiMDP

/-! ### Finite-threshold unichain MDP and average-cost optimality -/

section StationaryThresholdUnichainMDP

/-- Classwise acceptance probability under threshold rule `a : Option (∀ k, ι k)`. -/
def thresholdAcceptProb {κ : Type*} (priceLaw : κ → Measure ℝ) {ι : κ → Type*}
    (thresh : ∀ k, ι k → ℝ) (a : Option (∀ k, ι k)) (k : κ) : ℝ :=
  match a with | none => 0 | some α => (priceLaw k (Set.Ioi (thresh k (α k)))).toReal

/-- Definitional equality for `thresholdAcceptProb`. -/
theorem thresholdAcceptProb_def {κ : Type*} (priceLaw : κ → Measure ℝ) {ι : κ → Type*}
    (thresh : ∀ k, ι k → ℝ) : thresholdAcceptProb priceLaw thresh = fun a k ↦
      match a with
      | none => 0 | some α => (priceLaw k (Set.Ioi (thresh k (α k)))).toReal := by rfl

/-- Under `none` (reject all), `thresholdAcceptProb` is `0`. -/
@[simp, grind =] theorem thresholdAcceptProb_none {κ : Type*} (priceLaw : κ → Measure ℝ)
    {ι : κ → Type*} (thresh : ∀ k, ι k → ℝ) (k : κ) :
    thresholdAcceptProb priceLaw thresh none k = 0 := by rfl

/-- Under `some α`, `thresholdAcceptProb` equals `(priceLaw k (Set.Ioi (thresh k (α k)))).toReal`.
-/
@[simp, grind =] theorem thresholdAcceptProb_some {κ : Type*} (priceLaw : κ → Measure ℝ)
    {ι : κ → Type*} (thresh : ∀ k, ι k → ℝ) (α : ∀ k, ι k) (k : κ) :
    thresholdAcceptProb priceLaw thresh (some α) k =
      (priceLaw k (Set.Ioi (thresh k (α k)))).toReal := by rfl

/-- Nonnegativity of `thresholdAcceptProb`. -/
theorem thresholdAcceptProb_nonneg {κ : Type*} (priceLaw : κ → Measure ℝ) {ι : κ → Type*}
    (thresh : ∀ k, ι k → ℝ) (a : Option (∀ k, ι k)) (k : κ) :
    0 ≤ thresholdAcceptProb priceLaw thresh a k := by
  cases a <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- Upper bound `thresholdAcceptProb ≤ 1` for probability price laws. -/
theorem thresholdAcceptProb_le_one {κ : Type*} (priceLaw : κ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (priceLaw k)] {ι : κ → Type*}
    (thresh : ∀ k, ι k → ℝ) (a : Option (∀ k, ι k)) (k : κ) :
    thresholdAcceptProb priceLaw thresh a k ≤ 1 := by
  cases a with
  | none => simp
  | some α =>
    rw [thresholdAcceptProb_some]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      ((measure_mono (Set.subset_univ _)).trans (by simp))

/-- Negated expected reward per uniformized step for finite-threshold actions. -/
def stationaryThresholdCost {κ : Type*} [Fintype κ] {Nserv : ℕ}
    (avgLam : κ → ℝ) (priceLaw : κ → Measure ℝ) {ι : κ → Type*}
    (thresh : ∀ k, ι k → ℝ) (ν : ℝ)
    (n : ServerAllocation κ Nserv) (a : Option (∀ k, ι k)) : ℝ :=
  if ServerAllocation.totalBusy n < Nserv then
    match a with
    | none => 0
    | some α => -(∑ k : κ, avgLam k * ∫ p in Set.Ioi (thresh k (α k)), p ∂(priceLaw k)) / ν
  else 0

/-- Definitional equality for `stationaryThresholdCost`. -/
theorem stationaryThresholdCost_def {κ : Type*} [Fintype κ] {Nserv : ℕ}
    (avgLam : κ → ℝ) (priceLaw : κ → Measure ℝ) {ι : κ → Type*}
    (thresh : ∀ k, ι k → ℝ) (ν : ℝ) :
    stationaryThresholdCost (Nserv := Nserv) avgLam priceLaw thresh ν = fun n a ↦
      if ServerAllocation.totalBusy n < Nserv then
        match a with
        | none => 0
        | some α => -(∑ k : κ, avgLam k * ∫ p in Set.Ioi (thresh k (α k)), p ∂(priceLaw k)) / ν
      else 0 := by rfl

/-- Reject-all threshold action has cost `0`. -/
@[simp, grind =] theorem stationaryThresholdCost_none {κ : Type*} [Fintype κ] {Nserv : ℕ}
    (avgLam : κ → ℝ) (priceLaw : κ → Measure ℝ) {ι : κ → Type*}
    (thresh : ∀ k, ι k → ℝ) (ν : ℝ) (n : ServerAllocation κ Nserv) :
    stationaryThresholdCost avgLam priceLaw thresh ν n none = 0 := by
  simp [stationaryThresholdCost_def]

/-- Evaluation of `stationaryThresholdCost` for `some α` when a server is free. -/
@[simp, grind =] theorem stationaryThresholdCost_some {κ : Type*} [Fintype κ] {Nserv : ℕ}
    (avgLam : κ → ℝ) (priceLaw : κ → Measure ℝ) {ι : κ → Type*}
    (thresh : ∀ k, ι k → ℝ) (ν : ℝ) {n : ServerAllocation κ Nserv}
    (hn : ServerAllocation.totalBusy n < Nserv) (α : ∀ k, ι k) :
    stationaryThresholdCost avgLam priceLaw thresh ν n (some α) =
      -(∑ k : κ, avgLam k * ∫ p in Set.Ioi (thresh k (α k)), p ∂(priceLaw k)) / ν := by
  simp [stationaryThresholdCost_def, hn]

/-- At full server capacity, `stationaryThresholdCost` vanishes. -/
theorem stationaryThresholdCost_of_not_lt {κ : Type*} [Fintype κ] {Nserv : ℕ}
    (avgLam : κ → ℝ) (priceLaw : κ → Measure ℝ) {ι : κ → Type*}
    (thresh : ∀ k, ι k → ℝ) (ν : ℝ) {n : ServerAllocation κ Nserv}
    (hn : ¬ ServerAllocation.totalBusy n < Nserv) (a : Option (∀ k, ι k)) :
    stationaryThresholdCost avgLam priceLaw thresh ν n a = 0 := by
  simp [stationaryThresholdCost_def, hn]

/-- For nonnegative price distributions, `stationaryThresholdCost ≤ 0`. -/
theorem stationaryThresholdCost_nonpos {κ : Type*} [Fintype κ] {Nserv : ℕ}
    {avgLam : κ → ℝ} {priceLaw : κ → Measure ℝ} {ι : κ → Type*} (thresh : ∀ k, ι k → ℝ)
    {ν : ℝ} (hlam : ∀ k, 0 ≤ avgLam k) (hnonneg : ∀ k, priceLaw k (Set.Iio 0) = 0) (hν : 0 ≤ ν)
    (n : ServerAllocation κ Nserv) (a : Option (∀ k, ι k)) :
    stationaryThresholdCost avgLam priceLaw thresh ν n a ≤ 0 := by
  by_cases hn : ServerAllocation.totalBusy n < Nserv
  · cases a with
    | none => simp
    | some α =>
      rw [stationaryThresholdCost_some _ _ _ _ hn]
      refine div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (hlam k) ?_)) hν
      exact integral_nonneg_of_ae (ae_restrict_of_ae (ae_iff.mpr (by
        convert hnonneg k using 2; ext p; simp [Set.mem_Iio])))
  · rw [stationaryThresholdCost_of_not_lt _ _ _ _ hn]

section ThresholdKernel

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}

/-- Uniformized discrete-time MDP transition kernel for finite threshold rules
`Option (∀ k, ι k)`. -/
def stationaryThresholdKernel (avgLam mu : κ → ℝ) (priceLaw : κ → Measure ℝ) {ι : κ → Type*}
    (thresh : ∀ k, ι k → ℝ) (ν : ℝ) (n : ServerAllocation κ Nserv) (a : Option (∀ k, ι k))
    (n' : ServerAllocation κ Nserv) : ℝ :=
  uniformizedMatrix
    (stationaryQueueGenerator avgLam mu (fun _ k ↦ thresholdAcceptProb priceLaw thresh a k))
    ν n n'

/-- Definitional equality for `stationaryThresholdKernel`. -/
theorem stationaryThresholdKernel_def (avgLam mu : κ → ℝ) (priceLaw : κ → Measure ℝ)
    {ι : κ → Type*} (thresh : ∀ k, ι k → ℝ) (ν : ℝ) :
    stationaryThresholdKernel (Nserv := Nserv) avgLam mu priceLaw thresh ν = fun n a n' ↦
      uniformizedMatrix
        (stationaryQueueGenerator avgLam mu (fun _ k ↦ thresholdAcceptProb priceLaw thresh a k))
        ν n n' := by rfl

/-- Pointwise evaluation of `stationaryThresholdKernel`. -/
@[simp, grind =] theorem stationaryThresholdKernel_apply (avgLam mu : κ → ℝ)
    (priceLaw : κ → Measure ℝ) {ι : κ → Type*} (thresh : ∀ k, ι k → ℝ) (ν : ℝ)
    (n : ServerAllocation κ Nserv) (a : Option (∀ k, ι k)) (n' : ServerAllocation κ Nserv) :
    stationaryThresholdKernel avgLam mu priceLaw thresh ν n a n' =
      uniformizedMatrix
        (stationaryQueueGenerator avgLam mu (fun _ k ↦ thresholdAcceptProb priceLaw thresh a k))
        ν n n' := by rfl

/-- `stationaryThresholdKernel` is an `IsMDPTransitionKernel` when `0 < ν` and
`maxTotalEventRate ≤ ν`. -/
theorem isMDPTransitionKernel_stationaryThresholdKernel {avgLam mu : κ → ℝ}
    (priceLaw : κ → Measure ℝ) [∀ k, IsProbabilityMeasure (priceLaw k)] {ι : κ → Type*}
    (thresh : ∀ k, ι k → ℝ) {ν : ℝ} (hlam : ∀ k, 0 ≤ avgLam k) (hmu : ∀ k, 0 ≤ mu k)
    (hν_pos : 0 < ν) (hν_le : maxTotalEventRate avgLam mu Nserv ≤ ν) :
    IsMDPTransitionKernel
      (stationaryThresholdKernel (Nserv := Nserv) avgLam mu priceLaw thresh ν) := by
  rw [isMDPTransitionKernel_iff]; intro a
  exact (isRowStochasticKernel_iff _).mp
    (isRowStochasticKernel_uniformized_stationaryQueueGenerator hlam hmu
      (fun _ k ↦ thresholdAcceptProb_nonneg priceLaw thresh a k)
      (fun _ k ↦ thresholdAcceptProb_le_one priceLaw thresh a k) hν_pos hν_le)

/-- Positive one-step departure probability
`stationaryThresholdKernel ... n a (removeOneClass n k) > 0` when `0 < n.counts k` and `0 < mu k`.
-/
theorem stationaryThresholdKernel_removeOneClass_pos {avgLam mu : κ → ℝ}
    (priceLaw : κ → Measure ℝ) {ι : κ → Type*} (thresh : ∀ k, ι k → ℝ) {ν : ℝ}
    (hlam : ∀ k, 0 ≤ avgLam k) (hmu : ∀ k, 0 ≤ mu k) (hν : 0 < ν)
    {n : ServerAllocation κ Nserv} {k : κ} (hk_pos : 0 < n.counts k) (hμk : 0 < mu k)
    (a : Option (∀ k, ι k)) :
    0 < stationaryThresholdKernel avgLam mu priceLaw thresh ν n a (removeOneClass n k) := by
  rw [stationaryThresholdKernel_apply,
    uniformizedMatrix_of_ne _ ν (removeOneClass_ne_of_pos hk_pos).symm,
    stationaryQueueGenerator_apply]
  refine div_pos (add_pos_of_pos_of_nonneg ?_ ?_) hν
  · have hterm : (0 : ℝ) < if 0 < n.counts k ∧ removeOneClass n k = removeOneClass n k then
        (n.counts k : ℝ) * mu k else 0 := by
      simp only [hk_pos, true_and, ↓reduceIte]; exact mul_pos (Nat.cast_pos.mpr hk_pos) hμk
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (f := fun j ↦ if 0 < n.counts j ∧ removeOneClass n k = removeOneClass n j then
        (n.counts j : ℝ) * mu j else 0)
      (fun j _ ↦ by
        split_ifs
        · exact mul_nonneg (Nat.cast_nonneg _) (hmu j)
        · exact le_rfl)
      (Finset.mem_univ k))
  · split_ifs
    · refine Finset.sum_nonneg fun j _ ↦ ?_
      split_ifs
      · exact mul_nonneg (hlam j) (thresholdAcceptProb_nonneg priceLaw thresh a j)
      · exact le_rfl
    · exact le_rfl

/-- Strict positivity of the self-transition probability at `0` when `maxTotalEventRate < ν`. -/
theorem stationaryThresholdKernel_zero_self_pos {avgLam mu : κ → ℝ} (priceLaw : κ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (priceLaw k)] {ι : κ → Type*} (thresh : ∀ k, ι k → ℝ) {ν : ℝ}
    (hlam : ∀ k, 0 ≤ avgLam k) (hmu : ∀ k, 0 ≤ mu k)
    (hν : maxTotalEventRate avgLam mu Nserv < ν) (a : Option (∀ k, ι k)) :
    0 < stationaryThresholdKernel (Nserv := Nserv) avgLam mu priceLaw thresh ν 0 a 0 := by
  have hν_pos : 0 < ν := (maxTotalEventRate_nonneg hlam hmu Nserv).trans_lt hν
  rw [stationaryThresholdKernel_apply, uniformizedMatrix_diag, sub_pos, div_lt_one hν_pos]
  exact (outgoingRate_stationaryQueueGenerator_le_totalEventRate hlam
    (fun _ k ↦ thresholdAcceptProb_le_one priceLaw thresh a k) 0).trans_lt
    ((totalEventRate_le_maxTotalEventRate avgLam mu 0).trans_lt hν)

/-- Every state reaches `0` in at most `totalBusy x ≤ Nserv` steps under every deterministic
policy `d` on `stationaryThresholdKernel`. -/
theorem exists_pow_stationaryThresholdKernel_pos_zero {avgLam mu : κ → ℝ}
    (priceLaw : κ → Measure ℝ) [∀ k, IsProbabilityMeasure (priceLaw k)]
    {ι : κ → Type*} [∀ k, Fintype (ι k)] (thresh : ∀ k, ι k → ℝ) {ν : ℝ}
    (hlam : ∀ k, 0 ≤ avgLam k) (hmu : ∀ k, 0 < mu k) (hν_pos : 0 < ν)
    (hν_le : maxTotalEventRate avgLam mu Nserv ≤ ν)
    (d : ServerAllocation κ Nserv → Option (∀ k, ι k)) (x : ServerAllocation κ Nserv) :
    ∃ m : ℕ, m ≤ ServerAllocation.totalBusy x ∧
      0 < ((mdpPolicyTransitionMatrix
        (stationaryThresholdKernel (Nserv := Nserv) avgLam mu priceLaw thresh ν)
        (deterministicPolicyMatrix d)) ^ m) x 0 := by
  have hmu_nn : ∀ k, 0 ≤ mu k := fun k ↦ (hmu k).le
  have hP := isMDPTransitionKernel_stationaryThresholdKernel (Nserv := Nserv) priceLaw thresh hlam
    hmu_nn hν_pos hν_le
  let M := mdpPolicyTransitionMatrix
    (stationaryThresholdKernel (Nserv := Nserv) avgLam mu priceLaw thresh ν)
    (deterministicPolicyMatrix d)
  have hStoch : IsStochasticMatrix M :=
    isStochasticMatrix_mdpPolicyTransitionMatrix hP
      (isStochasticMatrix_deterministicPolicyMatrix d)
  have hstep : ∀ (b : ℕ) (z : ServerAllocation κ Nserv),
      ServerAllocation.totalBusy z = b → ∃ m : ℕ, m ≤ b ∧ 0 < (M ^ m) z 0 := by
    intro b; induction b with
    | zero =>
      intro z hz
      have hz0 : z = 0 := by
        ext k; rw [ServerAllocation.zero_counts]
        exact (Finset.sum_eq_zero_iff.mp (ServerAllocation.totalBusy_def z ▸ hz)) k
          (Finset.mem_univ k)
      subst hz0; exact ⟨0, le_rfl, by simp⟩
    | succ b ih =>
      intro z hz
      have hex : ∃ k : κ, 0 < z.counts k := by
        by_contra hnone; push Not at hnone
        have h0 : ∑ k : κ, z.counts k = 0 :=
          Finset.sum_eq_zero fun k _ ↦ Nat.eq_zero_of_not_pos (not_lt.mpr (hnone k))
        rw [← ServerAllocation.totalBusy_def] at h0; omega
      obtain ⟨k, hk⟩ := hex
      obtain ⟨m, hm_le, hm_pos⟩ :=
        ih (removeOneClass z k) (by rw [totalBusy_removeOneClass_of_pos hk, hz]; omega)
      have hM_pos : 0 < M z (removeOneClass z k) := by
        dsimp only [M]; rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
        exact stationaryThresholdKernel_removeOneClass_pos priceLaw thresh hlam hmu_nn hν_pos
          hk (hmu k) (d z)
      refine ⟨m + 1, Nat.succ_le_succ hm_le, ?_⟩
      rw [pow_succ', Matrix.mul_apply]
      exact lt_of_lt_of_le (mul_pos hM_pos hm_pos)
        (Finset.single_le_sum (fun u _ ↦ mul_nonneg (hStoch.nonneg z u)
          ((IsStochasticMatrix.pow hStoch m).nonneg u 0)) (Finset.mem_univ (removeOneClass z k)))
  exact hstep (ServerAllocation.totalBusy x) x rfl

/-- **Unichain MDP theorem**: whenever `0 ≤ avgLam`, `0 < μ`, and `maxTotalEventRate < ν`,
`stationaryThresholdKernel` is a unichain MDP on `ServerAllocation κ Nserv`. -/
theorem isUnichainMDP_stationaryThresholdKernel {avgLam mu : κ → ℝ} (priceLaw : κ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (priceLaw k)] {ι : κ → Type*} [∀ k, Fintype (ι k)]
    (thresh : ∀ k, ι k → ℝ) {ν : ℝ} (hlam : ∀ k, 0 ≤ avgLam k) (hmu : ∀ k, 0 < mu k)
    (hν : maxTotalEventRate avgLam mu Nserv < ν) :
    IsUnichainMDP (stationaryThresholdKernel (Nserv := Nserv) avgLam mu priceLaw thresh ν) := by
  have hmu_nn : ∀ k, 0 ≤ mu k := fun k ↦ (hmu k).le
  have hν_pos : 0 < ν := (maxTotalEventRate_nonneg hlam hmu_nn Nserv).trans_lt hν
  have hP := isMDPTransitionKernel_stationaryThresholdKernel (Nserv := Nserv) priceLaw thresh hlam
    hmu_nn hν_pos hν.le
  rw [isUnichainMDP_iff]; refine ⟨hP, fun d ↦ ?_⟩
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos
    (isStochasticMatrix_mdpPolicyTransitionMatrix hP
      (isStochasticMatrix_deterministicPolicyMatrix d))]
  refine ⟨0, fun x ↦ by
    obtain ⟨m, _, hm⟩ := exists_pow_stationaryThresholdKernel_pos_zero priceLaw thresh
      hlam hmu hν_pos hν.le d x
    exact ⟨m, hm⟩⟩

/-- Existence of an ACOE solution for the finite-threshold unichain MDP. -/
theorem exists_isAvgBellmanSol_stationaryThreshold {avgLam mu : κ → ℝ} (priceLaw : κ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (priceLaw k)] {ι : κ → Type*} [∀ k, Fintype (ι k)]
    (thresh : ∀ k, ι k → ℝ) {ν : ℝ} (hlam : ∀ k, 0 ≤ avgLam k) (hmu : ∀ k, 0 < mu k)
    (hν : maxTotalEventRate avgLam mu Nserv < ν) :
    ∃ (g : ℝ) (h : ServerAllocation κ Nserv → ℝ),
      IsAvgBellmanSol (stationaryThresholdKernel (Nserv := Nserv) avgLam mu priceLaw thresh ν)
        (stationaryThresholdCost avgLam priceLaw thresh ν) g h :=
  exists_isAvgBellmanSol
    (isUnichainMDP_stationaryThresholdKernel priceLaw thresh hlam hmu hν)
    (stationaryThresholdCost avgLam priceLaw thresh ν)

/-- Canonical `optimalAverageCost` / `optimalAverageBias`, greedy `IsPolicyPoisson`, and Howard
policy-improvement `policyAverageCost_avgGreedyRule_le` for `stationaryThresholdKernel`. -/
theorem stationaryThreshold_unichain_optimality {avgLam mu : κ → ℝ} (priceLaw : κ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (priceLaw k)] {ι : κ → Type*} [∀ k, Fintype (ι k)]
    (thresh : ∀ k, ι k → ℝ) {ν : ℝ} (hlam : ∀ k, 0 ≤ avgLam k) (hmu : ∀ k, 0 < mu k)
    (hν : maxTotalEventRate avgLam mu Nserv < ν) :
    let P := stationaryThresholdKernel (Nserv := Nserv) avgLam mu priceLaw thresh ν
    let hU := isUnichainMDP_stationaryThresholdKernel (Nserv := Nserv) priceLaw thresh hlam hmu hν
    let c := stationaryThresholdCost (Nserv := Nserv) avgLam priceLaw thresh ν
    let d := avgGreedyRule P c (optimalAverageBias hU c)
    IsAvgBellmanSol P c (optimalAverageCost hU c) (optimalAverageBias hU c) ∧
      IsPolicyPoisson P c (deterministicPolicyMatrix d)
        (optimalAverageCost hU c) (optimalAverageBias hU c) ∧
      ∀ (π₁ : Matrix (ServerAllocation κ Nserv) (Option (∀ k, ι k)) ℝ)
        (hπ₁ : IsStochasticMatrix π₁),
        policyAverageCost c (hU.isUnichain_deterministic
          (avgGreedyRule P c (policyBias c (hU.isUnichain_stochastic hπ₁)))) ≤
          policyAverageCost c (hU.isUnichain_stochastic hπ₁) := by
  dsimp only
  let hU := isUnichainMDP_stationaryThresholdKernel (Nserv := Nserv) priceLaw thresh hlam hmu hν
  let c := stationaryThresholdCost (Nserv := Nserv) avgLam priceLaw thresh ν
  have hsol := isAvgBellmanSol_optimalAverageCost hU c
  exact ⟨hsol, isPolicyPoisson_avgGreedyRule_of_isAvgBellmanSol hsol,
    fun _ hπ₁ ↦ policyAverageCost_avgGreedyRule_le hU c hπ₁⟩

end ThresholdKernel

end StationaryThresholdUnichainMDP

/-! ### Continuous-price Bellman operator, MPI, critical price, and feature vector -/

/-- Identity `a + callPriceMeasure μ (a - b) = ∫ p, max a (p + b) ∂μ`. -/
theorem add_callPriceMeasure_eq_integral_max {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (a b : ℝ) :
    a + callPriceMeasure μ (a - b) = ∫ p, max a (p + b) ∂μ := by
  rw [callPriceMeasure_apply]
  have hid : (fun p : ℝ ↦ max a (p + b)) = fun p ↦ a + callPayoff (a - b) p := by
    ext p; rw [callPayoff_apply, max_comm a (p + b), add_max, add_zero,
      show a + (p - (a - b)) = p + b by ring]
  rw [hid, integral_add (integrable_const a) (integrable_callPayoff_of_integrable_id hμ (a - b)),
    integral_const, probReal_univ, one_smul]

private lemma integral_Ioi_sub_le_callPriceMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (θ Δ : ℝ) :
    ∫ p in Set.Ioi θ, (p - Δ) ∂μ ≤ callPriceMeasure μ Δ := by
  rw [callPriceMeasure_apply, ← integral_indicator measurableSet_Ioi]
  have hsub_int : Integrable (fun p : ℝ ↦ p - Δ) μ :=
    (hμ.sub (integrable_const Δ)).congr (ae_of_all _ fun p ↦ by simp)
  exact integral_mono (hsub_int.indicator measurableSet_Ioi)
    (integrable_callPayoff_of_integrable_id hμ Δ) fun p ↦ by
      rw [Set.indicator_apply, callPayoff_apply]; split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _

section StationaryBellmanAndMPI

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Nserv : ℕ}

/-- Exact uniformized continuous-price stationary Bellman operator
(`puterman2014markov` Ch. 8.7.1, `tex/supplementary.tex:296-311`). -/
def stationaryBellmanOp (avgLam mu : κ → ℝ) (priceLaw : κ → Measure ℝ) (ν : ℝ)
    (V : ServerAllocation κ Nserv → ℝ) (n : ServerAllocation κ Nserv) : ℝ :=
  V n + ν⁻¹ * (∑ k : κ, (n.counts k : ℝ) * mu k * (V (removeOneClass n k) - V n) +
    if ServerAllocation.totalBusy n < Nserv then
      ∑ k : κ, avgLam k *
        callPriceMeasure (priceLaw k) (V n - V (ServerAllocation.acceptAllocation n k))
    else 0)

/-- Definitional equality for `stationaryBellmanOp`. -/
theorem stationaryBellmanOp_def (avgLam mu : κ → ℝ) (priceLaw : κ → Measure ℝ) (ν : ℝ)
    (V : ServerAllocation κ Nserv → ℝ) : stationaryBellmanOp avgLam mu priceLaw ν V = fun n ↦
      V n + ν⁻¹ * (∑ k : κ, (n.counts k : ℝ) * mu k * (V (removeOneClass n k) - V n) +
        if ServerAllocation.totalBusy n < Nserv then
          ∑ k : κ, avgLam k *
            callPriceMeasure (priceLaw k) (V n - V (ServerAllocation.acceptAllocation n k))
        else 0) := by rfl

/-- Pointwise evaluation of `stationaryBellmanOp`. -/
@[simp, grind =] theorem stationaryBellmanOp_apply (avgLam mu : κ → ℝ) (priceLaw : κ → Measure ℝ)
    (ν : ℝ) (V : ServerAllocation κ Nserv → ℝ) (n : ServerAllocation κ Nserv) :
    stationaryBellmanOp avgLam mu priceLaw ν V n =
      V n + ν⁻¹ * (∑ k : κ, (n.counts k : ℝ) * mu k * (V (removeOneClass n k) - V n) +
        if ServerAllocation.totalBusy n < Nserv then
          ∑ k : κ, avgLam k *
            callPriceMeasure (priceLaw k) (V n - V (ServerAllocation.acceptAllocation n k))
        else 0) := by rfl

/-- Monotonicity of `stationaryBellmanOp` when `maxTotalEventRate ≤ ν` and `0 < ν`. -/
theorem stationaryBellmanOp_mono {avgLam mu : κ → ℝ} (priceLaw : κ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (priceLaw k)] (hint : ∀ k, Integrable id (priceLaw k))
    (hlam : ∀ k, 0 ≤ avgLam k) (hmu : ∀ k, 0 ≤ mu k) {ν : ℝ} (hν_pos : 0 < ν)
    (hν_le : maxTotalEventRate avgLam mu Nserv ≤ ν)
    {V₁ V₂ : ServerAllocation κ Nserv → ℝ} (h12 : V₁ ≤ V₂) (n : ServerAllocation κ Nserv) :
    stationaryBellmanOp avgLam mu priceLaw ν V₁ n ≤
      stationaryBellmanOp avgLam mu priceLaw ν V₂ n := by
  have hmax_le : ∀ k (a₁ a₂ b₁ b₂ : ℝ), a₁ ≤ a₂ → b₁ ≤ b₂ →
      a₁ + callPriceMeasure (priceLaw k) (a₁ - b₁) ≤
        a₂ + callPriceMeasure (priceLaw k) (a₂ - b₂) := fun k a₁ a₂ b₁ b₂ ha hb ↦ by
    rw [add_callPriceMeasure_eq_integral_max (hint k) a₁ b₁,
      add_callPriceMeasure_eq_integral_max (hint k) a₂ b₂]
    have hi : ∀ a b : ℝ, Integrable (fun p : ℝ ↦ max a (p + b)) (priceLaw k) := fun a b ↦
      Integrable.sup (integrable_const a) ((hint k).add (integrable_const b))
    exact integral_mono (hi a₁ b₁) (hi a₂ b₂) fun p ↦ max_le_max ha (add_le_add_right hb p)
  have hrewr (V : ServerAllocation κ Nserv → ℝ) :
      stationaryBellmanOp avgLam mu priceLaw ν V n =
        (1 - ν⁻¹ * totalEventRate avgLam mu n) * V n +
          ν⁻¹ * ∑ k : κ, (n.counts k : ℝ) * mu k * V (removeOneClass n k) +
          (if ServerAllocation.totalBusy n < Nserv then
            ν⁻¹ * ∑ k : κ, avgLam k * (V n +
              callPriceMeasure (priceLaw k) (V n - V (ServerAllocation.acceptAllocation n k)))
          else ν⁻¹ * (∑ k : κ, avgLam k) * V n) := by
    rw [stationaryBellmanOp_apply, totalEventRate_apply]; split_ifs
    · simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
      ring
    · simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  rw [hrewr V₁, hrewr V₂]
  have hdiag : 0 ≤ 1 - ν⁻¹ * totalEventRate avgLam mu n := by
    rw [sub_nonneg, inv_mul_le_one₀ hν_pos]
    exact (totalEventRate_le_maxTotalEventRate avgLam mu n).trans hν_le
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h12 n) hdiag)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (h12 (removeOneClass n k)) (mul_nonneg (Nat.cast_nonneg _) (hmu k)))
      (inv_nonneg.mpr hν_pos.le))) ?_
  split_ifs
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (hmax_le k _ _ _ _ (h12 n) (h12 (ServerAllocation.acceptAllocation n k))) (hlam k))
      (inv_nonneg.mpr hν_pos.le)
  · exact mul_le_mul_of_nonneg_left (h12 n)
      (mul_nonneg (inv_nonneg.mpr hν_pos.le) (Finset.sum_nonneg fun k _ ↦ hlam k))

/-- Shift equivariance `T (V + c) = T V + c` of `stationaryBellmanOp`. -/
theorem stationaryBellmanOp_add_const (avgLam mu : κ → ℝ) (priceLaw : κ → Measure ℝ) (ν : ℝ)
    (V : ServerAllocation κ Nserv → ℝ) (c : ℝ) (n : ServerAllocation κ Nserv) :
    stationaryBellmanOp avgLam mu priceLaw ν (fun m ↦ V m + c) n =
      stationaryBellmanOp avgLam mu priceLaw ν V n + c := by
  simp only [stationaryBellmanOp_apply, add_sub_add_right_eq_sub]; ring

/-- Nonexpansiveness of `stationaryBellmanOp` in `supNormDist`. -/
theorem stationaryBellmanOp_supNormDist_le {avgLam mu : κ → ℝ} (priceLaw : κ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (priceLaw k)] (hint : ∀ k, Integrable id (priceLaw k))
    (hlam : ∀ k, 0 ≤ avgLam k) (hmu : ∀ k, 0 ≤ mu k) {ν : ℝ} (hν_pos : 0 < ν)
    (hν_le : maxTotalEventRate avgLam mu Nserv ≤ ν) (V₁ V₂ : ServerAllocation κ Nserv → ℝ) :
    supNormDist (stationaryBellmanOp avgLam mu priceLaw ν V₁)
        (stationaryBellmanOp avgLam mu priceLaw ν V₂) ≤ supNormDist V₁ V₂ := by
  let d := supNormDist V₁ V₂; rw [supNormDist_le_iff]; intro n
  have h12 : V₁ ≤ fun m ↦ V₂ m + d := fun m ↦ by
    linarith [(abs_le.mp (abs_sub_le_supNormDist V₁ V₂ m)).2]
  have h21 : V₂ ≤ fun m ↦ V₁ m + d := fun m ↦ by
    linarith [(abs_le.mp (abs_sub_le_supNormDist V₁ V₂ m)).1]
  have hm1 := stationaryBellmanOp_mono priceLaw hint hlam hmu hν_pos hν_le h12 n
  have hm2 := stationaryBellmanOp_mono priceLaw hint hlam hmu hν_pos hν_le h21 n
  rw [stationaryBellmanOp_add_const] at hm1 hm2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Stationary critical price `p̃*_{cr}(n, k)` (`tex/supplementary.tex:304`). -/
def stationaryCritPrice (V : ServerAllocation κ Nserv → ℝ) (n : ServerAllocation κ Nserv)
    (k : κ) : ℝ :=
  if ServerAllocation.totalBusy n < Nserv then V n - V (ServerAllocation.acceptAllocation n k)
  else 0

/-- Definitional equality for `stationaryCritPrice`. -/
theorem stationaryCritPrice_def (V : ServerAllocation κ Nserv → ℝ) :
    stationaryCritPrice V = fun n k ↦
      if ServerAllocation.totalBusy n < Nserv then V n - V (ServerAllocation.acceptAllocation n k)
      else 0 := by rfl

/-- Pointwise evaluation of `stationaryCritPrice`. -/
@[simp, grind =] theorem stationaryCritPrice_apply (V : ServerAllocation κ Nserv → ℝ)
    (n : ServerAllocation κ Nserv) (k : κ) :
    stationaryCritPrice V n k =
      if ServerAllocation.totalBusy n < Nserv then V n - V (ServerAllocation.acceptAllocation n k)
      else 0 := by rfl

/-- Nonnegativity of `stationaryCritPrice` when `V` is antitone. -/
theorem stationaryCritPrice_nonneg_of_antitone {V : ServerAllocation κ Nserv → ℝ}
    (hV : Antitone V) (n : ServerAllocation κ Nserv) (k : κ) :
    0 ≤ stationaryCritPrice V n k := by
  rw [stationaryCritPrice_apply]
  split_ifs
  · exact sub_nonneg.mpr (hV (ServerAllocation.le_acceptAllocation n k))
  · exact le_rfl

/-- Fixed-threshold policy evaluation operator `T_θ W` (`puterman2014markov` Ch. 8.7.1). -/
def stationaryPolicyEvalOp (avgLam mu : κ → ℝ) (priceLaw : κ → Measure ℝ) (ν : ℝ)
    (θ : ServerAllocation κ Nserv → κ → ℝ) (W : ServerAllocation κ Nserv → ℝ)
    (n : ServerAllocation κ Nserv) : ℝ :=
  W n + ν⁻¹ * (∑ k : κ, (n.counts k : ℝ) * mu k * (W (removeOneClass n k) - W n) +
    if ServerAllocation.totalBusy n < Nserv then
      ∑ k : κ, avgLam k *
        ∫ p in Set.Ioi (θ n k), (p + W (ServerAllocation.acceptAllocation n k) - W n)
          ∂(priceLaw k)
    else 0)

/-- Definitional equality for `stationaryPolicyEvalOp`. -/
theorem stationaryPolicyEvalOp_def (avgLam mu : κ → ℝ) (priceLaw : κ → Measure ℝ) (ν : ℝ)
    (θ : ServerAllocation κ Nserv → κ → ℝ) (W : ServerAllocation κ Nserv → ℝ) :
    stationaryPolicyEvalOp avgLam mu priceLaw ν θ W = fun n ↦
      W n + ν⁻¹ * (∑ k : κ, (n.counts k : ℝ) * mu k * (W (removeOneClass n k) - W n) +
        if ServerAllocation.totalBusy n < Nserv then
          ∑ k : κ, avgLam k *
            ∫ p in Set.Ioi (θ n k), (p + W (ServerAllocation.acceptAllocation n k) - W n)
              ∂(priceLaw k)
        else 0) := by rfl

/-- Pointwise evaluation of `stationaryPolicyEvalOp`. -/
@[simp, grind =] theorem stationaryPolicyEvalOp_apply (avgLam mu : κ → ℝ)
    (priceLaw : κ → Measure ℝ) (ν : ℝ) (θ : ServerAllocation κ Nserv → κ → ℝ)
    (W : ServerAllocation κ Nserv → ℝ) (n : ServerAllocation κ Nserv) :
    stationaryPolicyEvalOp avgLam mu priceLaw ν θ W n =
      W n + ν⁻¹ * (∑ k : κ, (n.counts k : ℝ) * mu k * (W (removeOneClass n k) - W n) +
        if ServerAllocation.totalBusy n < Nserv then
          ∑ k : κ, avgLam k *
            ∫ p in Set.Ioi (θ n k), (p + W (ServerAllocation.acceptAllocation n k) - W n)
              ∂(priceLaw k)
        else 0) := by rfl

/-- Dominance `stationaryPolicyEvalOp ... θ W ≤ stationaryBellmanOp ... W`. -/
theorem stationaryPolicyEvalOp_le_stationaryBellmanOp {avgLam mu : κ → ℝ}
    (priceLaw : κ → Measure ℝ) [∀ k, IsProbabilityMeasure (priceLaw k)]
    (hint : ∀ k, Integrable id (priceLaw k)) (hlam : ∀ k, 0 ≤ avgLam k) {ν : ℝ}
    (hν_pos : 0 < ν) (θ : ServerAllocation κ Nserv → κ → ℝ) (W : ServerAllocation κ Nserv → ℝ)
    (n : ServerAllocation κ Nserv) :
    stationaryPolicyEvalOp avgLam mu priceLaw ν θ W n ≤
      stationaryBellmanOp avgLam mu priceLaw ν W n := by
  rw [stationaryPolicyEvalOp_apply, stationaryBellmanOp_apply]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
    (inv_nonneg.mpr hν_pos.le))
  split_ifs with hn
  · refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hlam k)
    have hfun : (fun p : ℝ ↦ p + W (ServerAllocation.acceptAllocation n k) - W n) =
        fun p ↦ p - (W n - W (ServerAllocation.acceptAllocation n k)) := by ext p; ring
    simpa only [hfun] using integral_Ioi_sub_le_callPriceMeasure (hint k) (θ n k)
      (W n - W (ServerAllocation.acceptAllocation n k))
  · exact le_rfl

/-- At `θ = stationaryCritPrice V` and `W = V`, `stationaryPolicyEvalOp` equals
`stationaryBellmanOp`. -/
theorem stationaryPolicyEvalOp_critPrice_eq_stationaryBellmanOp (avgLam mu : κ → ℝ)
    (priceLaw : κ → Measure ℝ) (ν : ℝ) (V : ServerAllocation κ Nserv → ℝ)
    (n : ServerAllocation κ Nserv) :
    stationaryPolicyEvalOp avgLam mu priceLaw ν (stationaryCritPrice V) V n =
      stationaryBellmanOp avgLam mu priceLaw ν V n := by
  rw [stationaryPolicyEvalOp_apply, stationaryBellmanOp_apply]
  congr 1; congr 1; congr 1
  split_ifs with hn
  · refine Finset.sum_congr rfl fun k _ ↦ congrArg (avgLam k * ·) ?_
    rw [stationaryCritPrice_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hn h),
      callPriceMeasure_apply, ← integral_indicator measurableSet_Ioi]
    congr 1; ext p; rw [Set.indicator_apply, callPayoff_apply]
    by_cases hp : V n - V (ServerAllocation.acceptAllocation n k) < p
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Set.mem_Ioi.mpr hp) h),
        max_eq_left (by linarith)]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Set.mem_Ioi.mp h) hp), max_eq_right (by linarith)]
  · rfl

/-- Multi-iteration Modified Policy Iteration (`stationaryModPolicyIter`) using `pinnedValueIter`
(`puterman2014markov` Ch. 8.7.1, `tex/supplementary.tex:301-304`). -/
def stationaryModPolicyIter (avgLam mu : κ → ℝ) (priceLaw : κ → Measure ℝ) (ν : ℝ)
    (n₀ : ServerAllocation κ Nserv) (evalSteps : ℕ) :
    ℕ → (ServerAllocation κ Nserv → ℝ) → (ServerAllocation κ Nserv → ℝ)
  | 0, V => V
  | iter + 1, V =>
      let W := stationaryModPolicyIter avgLam mu priceLaw ν n₀ evalSteps iter V
      pinnedValueIter (stationaryPolicyEvalOp avgLam mu priceLaw ν (stationaryCritPrice W))
        n₀ (evalSteps + 1) W

/-- Base case of `stationaryModPolicyIter`. -/
@[simp, grind =] theorem stationaryModPolicyIter_zero (avgLam mu : κ → ℝ)
    (priceLaw : κ → Measure ℝ) (ν : ℝ) (n₀ : ServerAllocation κ Nserv) (evalSteps : ℕ)
    (V : ServerAllocation κ Nserv → ℝ) :
    stationaryModPolicyIter avgLam mu priceLaw ν n₀ evalSteps 0 V = V := by rfl

/-- Inductive step of `stationaryModPolicyIter`. -/
@[simp, grind =] theorem stationaryModPolicyIter_succ (avgLam mu : κ → ℝ)
    (priceLaw : κ → Measure ℝ) (ν : ℝ) (n₀ : ServerAllocation κ Nserv) (evalSteps iter : ℕ)
    (V : ServerAllocation κ Nserv → ℝ) :
    stationaryModPolicyIter avgLam mu priceLaw ν n₀ evalSteps (iter + 1) V =
      let W := stationaryModPolicyIter avgLam mu priceLaw ν n₀ evalSteps iter V
      pinnedValueIter (stationaryPolicyEvalOp avgLam mu priceLaw ν (stationaryCritPrice W))
        n₀ (evalSteps + 1) W := by rfl

/-- For `iter ≥ 1`, `stationaryModPolicyIter` vanishes at the reference state `n₀`. -/
theorem stationaryModPolicyIter_ref_eq_zero (avgLam mu : κ → ℝ) (priceLaw : κ → Measure ℝ) (ν : ℝ)
    (n₀ : ServerAllocation κ Nserv) (evalSteps : ℕ) {iter : ℕ} (hi : 1 ≤ iter)
    (V : ServerAllocation κ Nserv → ℝ) :
    stationaryModPolicyIter avgLam mu priceLaw ν n₀ evalSteps iter V n₀ = 0 := by
  cases iter with
  | zero => omega
  | succ m => exact pinnedValueIter_ref_eq_zero _ n₀ (Nat.succ_pos evalSteps) _

/-- When `evalSteps = 0`, `stationaryModPolicyIter` equals `pinnedValueIter` of
`stationaryBellmanOp`. -/
theorem stationaryModPolicyIter_zero_evalSteps_eq_pinnedValueIter (avgLam mu : κ → ℝ)
    (priceLaw : κ → Measure ℝ) (ν : ℝ) (n₀ : ServerAllocation κ Nserv) (iter : ℕ)
    (V : ServerAllocation κ Nserv → ℝ) :
    stationaryModPolicyIter avgLam mu priceLaw ν n₀ 0 iter V =
      pinnedValueIter (stationaryBellmanOp avgLam mu priceLaw ν) n₀ iter V := by
  induction iter with
  | zero => rfl
  | succ m ih =>
    rw [stationaryModPolicyIter_succ, ih]; dsimp only; ext n
    rw [pinnedValueIter_succ, pinnedValueIter_zero, pinnedValueIter_succ,
      stationaryPolicyEvalOp_critPrice_eq_stationaryBellmanOp,
      stationaryPolicyEvalOp_critPrice_eq_stationaryBellmanOp]

/-- Gain recovery for any fixed point of pinned relative value iteration on `stationaryBellmanOp`.
-/
theorem stationaryBellman_gain_of_pinned_fixed {avgLam mu : κ → ℝ} {priceLaw : κ → Measure ℝ}
    {ν : ℝ} {n₀ : ServerAllocation κ Nserv} {V : ServerAllocation κ Nserv → ℝ}
    (hfix : pinnedValueIter (stationaryBellmanOp avgLam mu priceLaw ν) n₀ 1 V = V) :
    V n₀ = 0 ∧ ∀ n, stationaryBellmanOp avgLam mu priceLaw ν V n₀ + V n =
      stationaryBellmanOp avgLam mu priceLaw ν V n :=
  gain_add_eq_of_pinnedValueIter_one_eq hfix

/-- Stationary state-abstraction feature vector `v_n^{ss}` indexed by `Option κ`
(`none ↦ V n`, `some k ↦ stationaryCritPrice V n k`) (`tex/methods_aggregation.tex:66`). -/
def stationaryFeatureVec (V : ServerAllocation κ Nserv → ℝ) (n : ServerAllocation κ Nserv) :
    Option κ → ℝ
  | none => V n
  | some k => stationaryCritPrice V n k

/-- Definitional equality for `stationaryFeatureVec`. -/
theorem stationaryFeatureVec_def (V : ServerAllocation κ Nserv → ℝ)
    (n : ServerAllocation κ Nserv) :
    stationaryFeatureVec V n = fun o ↦ match o with
      | none => V n | some k => stationaryCritPrice V n k := by ext o; cases o <;> rfl

/-- The `none` entry of `stationaryFeatureVec V n` is `V n`. -/
@[simp, grind =] theorem stationaryFeatureVec_none (V : ServerAllocation κ Nserv → ℝ)
    (n : ServerAllocation κ Nserv) : stationaryFeatureVec V n none = V n := by rfl

/-- The `some k` entry of `stationaryFeatureVec V n` is `stationaryCritPrice V n k`. -/
@[simp, grind =] theorem stationaryFeatureVec_some (V : ServerAllocation κ Nserv → ℝ)
    (n : ServerAllocation κ Nserv) (k : κ) :
    stationaryFeatureVec V n (some k) = stationaryCritPrice V n k := by rfl

/-- Stationary Proposition-5 proximity bound from `stationaryFeatureVec`. -/
theorem abs_sub_stationaryQ_le_of_featureVec {V : ServerAllocation κ Nserv → ℝ}
    {n₁ n₂ : ServerAllocation κ Nserv} {ε : ℝ}
    (hn₁ : ServerAllocation.totalBusy n₁ < Nserv) (hn₂ : ServerAllocation.totalBusy n₂ < Nserv)
    (hfeat : ∀ o : Option κ, |stationaryFeatureVec V n₁ o - stationaryFeatureVec V n₂ o| ≤ ε / 2)
    (k : κ) (p : ℝ) : |V n₁ - V n₂| ≤ ε ∧
      |(p + V (ServerAllocation.acceptAllocation n₁ k)) -
        (p + V (ServerAllocation.acceptAllocation n₂ k))| ≤ ε := by
  have hrej : |V n₁ - V n₂| ≤ ε / 2 := hfeat none
  have hcrit : |stationaryCritPrice V n₁ k - stationaryCritPrice V n₂ k| ≤ ε / 2 := hfeat (some k)
  rw [stationaryCritPrice_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hn₁ h),
    stationaryCritPrice_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hn₂ h)] at hcrit
  have h0 : 0 ≤ ε / 2 := (abs_nonneg _).trans hrej
  refine ⟨by linarith, ?_⟩
  have hid : (p + V (ServerAllocation.acceptAllocation n₁ k)) -
      (p + V (ServerAllocation.acceptAllocation n₂ k)) = (V n₁ - V n₂) -
        ((V n₁ - V (ServerAllocation.acceptAllocation n₁ k)) -
          (V n₂ - V (ServerAllocation.acceptAllocation n₂ k))) := by ring
  rw [hid]; exact (abs_sub _ _).trans (by linarith)

/-- Bridge between finite-threshold MDP Bellman backups and `stationaryBellmanOp`. -/
theorem stationaryThreshold_bellman_le_stationaryBellmanOp {avgLam mu : κ → ℝ}
    (priceLaw : κ → Measure ℝ) [∀ k, IsProbabilityMeasure (priceLaw k)]
    (hint : ∀ k, Integrable id (priceLaw k)) {ι : κ → Type*} (thresh : ∀ k, ι k → ℝ) {ν : ℝ}
    (hlam : ∀ k, 0 ≤ avgLam k) (hν_pos : 0 < ν) (V : ServerAllocation κ Nserv → ℝ)
    (n : ServerAllocation κ Nserv) (a : Option (∀ k, ι k)) :
    -(stationaryThresholdCost avgLam priceLaw thresh ν n a) +
        ∑ n' : ServerAllocation κ Nserv,
          stationaryThresholdKernel avgLam mu priceLaw thresh ν n a n' * V n' ≤
      stationaryBellmanOp avgLam mu priceLaw ν V n := by
  simp_rw [stationaryThresholdKernel_apply, sum_uniformizedMatrix_mul _ hν_pos.ne',
    rateDiffSum_stationaryQueueGenerator]
  by_cases hn : ServerAllocation.totalBusy n < Nserv
  · cases a with
    | none =>
      simp only [stationaryThresholdCost_none, neg_zero, zero_add, thresholdAcceptProb_none,
        mul_zero, zero_mul, Finset.sum_const_zero, hn, ↓reduceIte, stationaryBellmanOp_apply]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hlam k) (callPriceMeasure_nonneg _ _)))
        (inv_nonneg.mpr hν_pos.le))
    | some α =>
      rw [stationaryThresholdCost_some _ _ _ _ hn, neg_div, neg_neg, stationaryBellmanOp_apply]
      have hcomb : (∑ k : κ, avgLam k * ∫ p in Set.Ioi (thresh k (α k)), p ∂(priceLaw k)) / ν +
          ν⁻¹ * ∑ k : κ, avgLam k * thresholdAcceptProb priceLaw thresh (some α) k *
            (V (ServerAllocation.acceptAllocation n k) - V n) =
          ν⁻¹ * ∑ k : κ, avgLam k * ((∫ p in Set.Ioi (thresh k (α k)), p ∂(priceLaw k)) +
            (priceLaw k (Set.Ioi (thresh k (α k)))).toReal *
              (V (ServerAllocation.acceptAllocation n k) - V n)) := by
        simp_rw [thresholdAcceptProb_some]
        rw [div_eq_inv_mul, ← mul_add, ← Finset.sum_add_distrib]
        exact congrArg (ν⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
      simp only [hn, ↓reduceIte]
      rw [show (∑ k : κ, avgLam k * ∫ p in Set.Ioi (thresh k (α k)), p ∂(priceLaw k)) / ν +
          (V n + ν⁻¹ * (∑ k : κ, (n.counts k : ℝ) * mu k * (V (removeOneClass n k) - V n) +
            ∑ k : κ, avgLam k * thresholdAcceptProb priceLaw thresh (some α) k *
              (V (ServerAllocation.acceptAllocation n k) - V n))) =
          V n + ν⁻¹ * (∑ k : κ, (n.counts k : ℝ) * mu k * (V (removeOneClass n k) - V n) +
            ∑ k : κ, avgLam k * ((∫ p in Set.Ioi (thresh k (α k)), p ∂(priceLaw k)) +
              (priceLaw k (Set.Ioi (thresh k (α k)))).toReal *
                (V (ServerAllocation.acceptAllocation n k) - V n))) by
          rw [mul_add, ← add_assoc, add_comm _ (V n), add_assoc, mul_add]; linarith]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hlam k)))
        (inv_nonneg.mpr hν_pos.le))
      let Δ := V n - V (ServerAllocation.acceptAllocation n k)
      have hc_eq : (priceLaw k (Set.Ioi (thresh k (α k)))).toReal * (-Δ) =
          ∫ _ in Set.Ioi (thresh k (α k)), (-Δ) ∂(priceLaw k) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      have hid_on : IntegrableOn (fun p : ℝ ↦ p) (Set.Ioi (thresh k (α k))) (priceLaw k) :=
        (hint k).integrableOn
      have hsum_int : (∫ p in Set.Ioi (thresh k (α k)), p ∂(priceLaw k)) +
            (priceLaw k (Set.Ioi (thresh k (α k)))).toReal *
              (V (ServerAllocation.acceptAllocation n k) - V n) =
          ∫ p in Set.Ioi (thresh k (α k)), (p - Δ) ∂(priceLaw k) := by
        rw [show V (ServerAllocation.acceptAllocation n k) - V n = -Δ by simp [Δ], hc_eq,
          ← integral_add hid_on (integrable_const (-Δ))]
        exact integral_congr_ae (ae_of_all _ fun p ↦ by ring)
      rw [hsum_int]; exact integral_Ioi_sub_le_callPriceMeasure (hint k) (thresh k (α k)) Δ
  · simp [stationaryThresholdCost_of_not_lt _ _ _ _ hn, hn, stationaryBellmanOp_apply]

end StationaryBellmanAndMPI

/-! ### Concrete joint non-vacuity witness -/

section Witness

/-- Joint non-vacuity check on a 2-class, 2-server queue (`ν = 5 > 4`): verifies `IsUnichainMDP`
and strictly negative optimal average cost (strictly positive optimal average reward). -/
theorem stationaryThreshold_nonvacuous :
    let avgLam : Bool → ℝ := fun _ ↦ 1
    let mu : Bool → ℝ := fun _ ↦ 1
    let priceLaw : Bool → Measure ℝ := fun _ ↦ Measure.dirac 1
    let thresh : Bool → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 0 else 2
    maxTotalEventRate avgLam mu 2 < (5 : ℝ) ∧
      IsUnichainMDP (stationaryThresholdKernel (Nserv := 2) avgLam mu priceLaw thresh 5) ∧
      optimalAverageCost (isUnichainMDP_stationaryThresholdKernel (Nserv := 2) (ν := (5 : ℝ))
        priceLaw thresh (fun _ ↦ zero_le_one) (fun _ ↦ zero_lt_one) (by
          have hmax : maxTotalEventRate avgLam mu 2 = 4 := by
            rw [maxTotalEventRate_eq_add_mul_sup' avgLam (fun _ ↦ zero_le_one) 2,
              le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
                (Finset.le_sup' mu (Finset.mem_univ true))]
            norm_num [avgLam]
          linarith))
        (stationaryThresholdCost (Nserv := 2) avgLam priceLaw thresh 5) < 0 := by
  dsimp only
  let avgLam : Bool → ℝ := fun _ ↦ 1; let mu : Bool → ℝ := fun _ ↦ 1
  let priceLaw : Bool → Measure ℝ := fun _ ↦ Measure.dirac 1
  let thresh : Bool → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 0 else 2
  have hmax : maxTotalEventRate avgLam mu 2 = 4 := by
    rw [maxTotalEventRate_eq_add_mul_sup' avgLam (fun _ ↦ zero_le_one) 2,
      le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' mu (Finset.mem_univ true))]
    norm_num [avgLam]
  have hlt : maxTotalEventRate avgLam mu 2 < (5 : ℝ) := by linarith
  have hU := isUnichainMDP_stationaryThresholdKernel (Nserv := 2) (ν := (5 : ℝ))
    priceLaw thresh (fun _ ↦ zero_le_one) (fun _ ↦ zero_lt_one) hlt
  refine ⟨hlt, hU, ?_⟩
  let d : ServerAllocation Bool 2 → Option (∀ _ : Bool, Fin 2) := fun _ ↦ some (fun _ ↦ 0)
  let c := stationaryThresholdCost (Nserv := 2) avgLam priceLaw thresh 5
  have hPd := hU.isUnichain_deterministic d
  have hcost_le : ∀ n, c n (d n) ≤ 0 := fun n ↦ stationaryThresholdCost_nonpos thresh
    (fun _ ↦ zero_le_one) (fun _ ↦ by rw [Measure.dirac_apply' _ measurableSet_Iio]; simp)
    (by norm_num) n (d n)
  have hcost_zero : c 0 (d 0) < 0 := by
    dsimp only [c, d]; rw [stationaryThresholdCost_some _ _ _ _ (by simp)]
    have hint0 : ∀ k : Bool, ∫ p in Set.Ioi (thresh k 0), p ∂(priceLaw k) = 1 := fun _ ↦ by
      rw [← integral_indicator measurableSet_Ioi, integral_dirac]; simp [thresh]
    simp [avgLam, hint0]; norm_num
  let M := mdpPolicyTransitionMatrix
    (stationaryThresholdKernel (Nserv := 2) avgLam mu priceLaw thresh 5)
    (deterministicPolicyMatrix d)
  have hStoch := isStochasticMatrix_mdpPolicyTransitionMatrix hU.isMDPTransitionKernel
    (isStochasticMatrix_deterministicPolicyMatrix d)
  have h0_pos : 0 < policyStationary hPd 0 := by
    have hstat := isStationaryMeasure_policyStationary hPd
    have hsum1 := (isProbDist_policyStationary hPd).sum_eq_one
    have hex : ∃ n : ServerAllocation Bool 2, 0 < policyStationary hPd n := by
      by_contra hno; push Not at hno
      have h0 : ∑ n : ServerAllocation Bool 2, policyStationary hPd n = 0 :=
        Finset.sum_eq_zero fun n _ ↦
          le_antisymm (hno n) ((isProbDist_policyStationary hPd).nonneg n)
      linarith
    obtain ⟨n, hn⟩ := hex
    obtain ⟨m, _, hm⟩ := exists_pow_stationaryThresholdKernel_pos_zero priceLaw thresh
      (fun _ ↦ zero_le_one) (fun _ ↦ zero_lt_one) (by norm_num) hlt.le d n
    have hpow_stat : ∀ k : ℕ, policyStationary hPd ᵥ* (M ^ k) = policyStationary hPd := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hstat]
    have hdot := congr_fun (hpow_stat m) 0
    rw [Matrix.vecMul, dotProduct] at hdot; rw [← hdot]
    exact lt_of_lt_of_le (mul_pos hn hm)
      (Finset.single_le_sum (fun u _ ↦ mul_nonneg ((isProbDist_policyStationary hPd).nonneg u)
        ((IsStochasticMatrix.pow hStoch m).nonneg u 0)) (Finset.mem_univ n))
  have hpol_lt : policyAverageCost c hPd < 0 := by
    rw [policyAverageCost_deterministic]
    have hterm_le : ∀ n, policyStationary hPd n * c n (d n) ≤ 0 := fun n ↦
      mul_nonpos_of_nonneg_of_nonpos ((isProbDist_policyStationary hPd).nonneg n) (hcost_le n)
    calc ∑ n : ServerAllocation Bool 2, policyStationary hPd n * c n (d n)
        = policyStationary hPd 0 * c 0 (d 0) +
            ∑ n ∈ Finset.univ.erase 0, policyStationary hPd n * c n (d n) :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)).symm
      _ ≤ policyStationary hPd 0 * c 0 (d 0) + 0 :=
          add_le_add le_rfl (Finset.sum_nonpos fun n _ ↦ hterm_le n)
      _ < 0 := by linarith [mul_neg_of_pos_of_neg h0_pos hcost_zero]
  exact (optimalAverageCost_le_policyAverageCost hU c
    (isStochasticMatrix_deterministicPolicyMatrix d)).trans_lt hpol_lt

end Witness

end Papers.arxiv_2203_08019

end
