module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Basar Akbay, Cihan
   Tepedelenlioglu, "Distributed Stochastic Gradient Descent with Cost-Sensitive and Strategic
   Agents", arXiv:2212.02049 (v1), https://arxiv.org/abs/2212.02049. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02049.OutputAgreementMechanism
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Probability.Moments.SampleMean

/-!
# Cooperative Equilibrium, Budget Balance, and Empirical Variance Estimator

This module proves strict concavity of the auxiliary single-agent utility function on `(0, ∞)`,
establishes the main theorem that the output-agreement reward mechanism admits a cooperative
Nash equilibrium and satisfies budget balance, and proves unbiasedness of the empirical
single-sample gradient variance estimator.

## Main declarations

* `Papers.arxiv_2212_02049.auxUtilityFn`, `Papers.arxiv_2212_02049.deriv2_auxUtilityFn_neg`,
  `Papers.arxiv_2212_02049.auxUtilityFn_lt_zero_of_ne`: auxiliary single-agent utility
  function `J(s) = h(ν) + ν h'(ν)(1 - ν / s) - h(s)` and strict concavity `J''(s) < 0` on
  `(0, ∞)`.
* `Papers.arxiv_2212_02049.oaMechanism_strictBestResponse_of_pos`,
  `Papers.arxiv_2212_02049.oaMechanism_unique_pos_isBestResponse`,
  `Papers.arxiv_2212_02049.oaMechanism_hasCooperativeEquilibrium`,
  `Papers.arxiv_2212_02049.oaMechanism_isBudgetBalanced`,
  `Papers.arxiv_2212_02049.oaMechanism_cooperativeEquilibrium_and_budgetBalanced`:
  existence and uniqueness among positive actions of the cooperative best response, cooperative
  Nash equilibrium, and budget balance for `2 ≤ K` and `ν ≠ 0`.
* `Papers.arxiv_2212_02049.empVarianceEst`,
  `Papers.arxiv_2212_02049.expected_empVarianceEst_eq`: empirical single-sample gradient
  variance estimator and its unbiasedness when `3 ≤ K`.

## Source correspondence

Formalized from `04_Reward_Mech.tex` and `App02.tex` (`arXiv:2212.02049v1`).

## Formalization Notes

In Appendix B (`App02.tex`, line 22), the convexity assumption on the cost function `h` is stated
as yielding a strictly positive second derivative `h''(s) > 0` for `s > 0`, whereas convexity
only implies `h''(s) ≥ 0` (for example, linear cost functions satisfy `h''(s) = 0`). The
conclusion `J''(s) < 0` on `(0, ∞)` nevertheless holds because `h'(ν) > 0` and `h''(s) ≥ 0`
(see `ExperimentsAndCounterexamples` for the explicit witness).
-/

@[expose] public section

open MeasureTheory Finset
open scoped RealInnerProductSpace

namespace Papers.arxiv_2212_02049

section AuxiliaryUtilityAndTheorem1

/-- Auxiliary single-agent utility function `J(s) = h(ν) + ν h'(ν)(1 - ν / s) - h(s)` for
positive minibatch size `s` when all other agents choose `ν`. -/
noncomputable def auxUtilityFn (h : ℝ → ℝ) (ν s : ℝ) : ℝ :=
  h ν + ν * deriv h ν * (1 - ν / s) - h s

/-- Definitional unfolding of `auxUtilityFn`. -/
theorem auxUtilityFn_def (h : ℝ → ℝ) (ν s : ℝ) :
    auxUtilityFn h ν s = h ν + ν * deriv h ν * (1 - ν / s) - h s :=
  rfl

/-- At `s = ν`, the auxiliary utility function vanishes. -/
theorem auxUtilityFn_self (h : ℝ → ℝ) (ν : ℝ) : auxUtilityFn h ν ν = 0 := by
  by_cases hν : ν = 0
  · simp [auxUtilityFn_def, hν]
  · simp [auxUtilityFn_def, div_self hν]

/-- When `2 ≤ K`, `ν ≠ 0`, and `s ≠ 0`, the expected utility of agent `k` under the
output-agreement mechanism when agent `k` selects minibatch size `s` and all other agents select
`ν` equals `auxUtilityFn h ν s`. -/
theorem expectedUtility_oaReward_coop_profile_eq {K n d : ℕ} {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    [MeasurableSpace 𝒵] (𝒟 : Measure 𝒵) [IsProbabilityMeasure 𝒟]
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hloss : IsDifferentiableLoss loss 𝒟)
    (hg : MemLp (sampleGrad loss θ) 2 𝒟)
    (hσ : 0 < singleSampleGradVar loss 𝒟 θ)
    (Z : Fin K → Fin n → Ω → 𝒵)
    (hZ_indep : ProbabilityTheory.iIndepFun (Function.uncurry Z) ℙ)
    (hZ_law : ∀ k i, ProbabilityTheory.HasLaw (Z k i) 𝒟 ℙ)
    (h : ℝ → ℝ) (hK : 2 ≤ K) (k : Fin K)
    (ν : Fin (n + 1)) (hν : ν ≠ 0) (s : Fin (n + 1)) (hs : s ≠ 0) :
    expectedUtility ℙ loss θ Z
        (oaReward K h ν (singleSampleGradVar loss 𝒟 θ)) h k
        (Function.update (fun _ ↦ ν) k s) =
      auxUtilityFn h (ν : ℝ) (s : ℝ) := by
  set S := Function.update (fun _ : Fin K ↦ ν) k s
  have hSk : S k ≠ 0 := by simpa [S] using hs
  have hother : ∃ i : Fin K, i ≠ k ∧ S i ≠ 0 := by
    by_cases hk0 : (k : ℕ) = 0
    · refine ⟨⟨1, by omega⟩, ?_, ?_⟩
      · intro h1
        have : (1 : ℕ) = 0 := by simpa [hk0] using congrArg Fin.val h1
        omega
      · simp [S, Function.update_of_ne, Fin.ext_iff, hk0, hν]
    · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
      · intro h0
        exact hk0 (congrArg Fin.val h0).symm
      · simp [S, Function.update_of_ne, Fin.ext_iff, Ne.symm hk0, hν]
  rw [expectedUtility_def, expectedReward_oaReward_of_pos ℙ 𝒟 loss θ hloss hg Z hZ_indep hZ_law
    h ν (singleSampleGradVar loss 𝒟 θ) k S hSk hother]
  have hSk_val : (S k : ℝ) = (s : ℝ) := by simp [S]
  have hfilt : (Finset.univ.filter fun i : Fin K ↦ i ≠ k ∧ S i ≠ 0) = Finset.univ.erase k := by
    ext i
    by_cases hik : i = k
    · simp [hik]
    · simp [S, hik, hν]
  have hcard : ((Finset.univ.erase k : Finset (Fin K)).card : ℝ) = (K : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    have h1K : 1 ≤ K := by omega
    rw [Nat.cast_sub h1K, Nat.cast_one]
  have hsum : ∑ i ∈ Finset.univ.erase k, singleSampleGradVar loss 𝒟 θ / (S i : ℝ) =
      ((K : ℝ) - 1) * (singleSampleGradVar loss 𝒟 θ / (ν : ℝ)) := by
    have hcongr : ∑ i ∈ Finset.univ.erase k, singleSampleGradVar loss 𝒟 θ / (S i : ℝ) =
        ∑ _i ∈ Finset.univ.erase k, singleSampleGradVar loss 𝒟 θ / (ν : ℝ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := (Finset.mem_erase.1 hi).1
      simp [S, hik]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hSk_val, hfilt, hcard, hsum, auxUtilityFn_def]
  have hσ0 : singleSampleGradVar loss 𝒟 θ ≠ 0 := hσ.ne'
  have hK1 : (K : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hν0 : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mt Fin.val_eq_zero_iff.1 hν)
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mt Fin.val_eq_zero_iff.1 hs)
  field_simp
  ring

/-- First derivative of `auxUtilityFn h ν` at `s > 0`. -/
theorem hasDerivAt_auxUtilityFn {h : ℝ → ℝ} (hh : IsCostFunction h) (ν : ℝ)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (auxUtilityFn h ν) (ν ^ 2 * deriv h ν / s ^ 2 - deriv h s) s := by
  have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-1 / s ^ 2) s :=
    ((hasDerivAt_id s).inv hs.ne').congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hfrac : HasDerivAt (fun x : ℝ ↦ 1 - ν * x⁻¹) (0 - ν * (-1 / s ^ 2)) s :=
    (hasDerivAt_const s 1).sub (hinv.const_mul ν)
  have hmain : HasDerivAt
      ((fun _ : ℝ ↦ h ν) + (fun x : ℝ ↦ ν * deriv h ν * (1 - ν * x⁻¹)) - h)
      (0 + ν * deriv h ν * (0 - ν * (-1 / s ^ 2)) - deriv h s) s :=
    ((hasDerivAt_const s (h ν)).add (hfrac.const_mul (ν * deriv h ν))).sub
      (hh.differentiableAt hs).hasDerivAt
  refine (hmain.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp [auxUtilityFn_def, div_eq_mul_inv]
  · ring

/-- Second derivative of `auxUtilityFn h ν` at `s > 0`. -/
theorem hasDerivAt_deriv_auxUtilityFn {h : ℝ → ℝ} (hh : IsCostFunction h) (ν : ℝ)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (deriv (auxUtilityFn h ν))
      (-2 * ν ^ 2 * deriv h ν / s ^ 3 - deriv (deriv h) s) s := by
  have hev : deriv (auxUtilityFn h ν) =ᶠ[nhds s]
      fun x : ℝ ↦ ν ^ 2 * deriv h ν * (x ^ 2)⁻¹ - deriv h x := by
    refine Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun x hx ↦ ?_
    rw [(hasDerivAt_auxUtilityFn hh ν hx).deriv, div_eq_mul_inv]
  have hpow : HasDerivAt (fun x : ℝ ↦ (x ^ 2)⁻¹)
      (-(2 * s ^ (2 - 1)) / (s ^ 2) ^ 2) s :=
    (hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs.ne')
  have hraw : HasDerivAt (fun x : ℝ ↦ ν ^ 2 * deriv h ν * (x ^ 2)⁻¹ - deriv h x)
      ((ν ^ 2 * deriv h ν) * (-(2 * s ^ (2 - 1)) / (s ^ 2) ^ 2) - deriv (deriv h) s) s :=
    (hpow.const_mul (ν ^ 2 * deriv h ν)).sub (hh.differentiableAt_deriv hs).hasDerivAt
  have hs0 : s ≠ 0 := hs.ne'
  have hderiv_eq : (ν ^ 2 * deriv h ν) * (-(2 * s ^ (2 - 1)) / (s ^ 2) ^ 2) - deriv (deriv h) s =
      -2 * ν ^ 2 * deriv h ν / s ^ 3 - deriv (deriv h) s := by
    field_simp
    ring
  rw [hderiv_eq] at hraw
  exact hraw.congr_of_eventuallyEq hev

/-- For any cost function `h` and `ν, s > 0`, the second derivative of `auxUtilityFn h ν` at `s`
is strictly negative. -/
theorem deriv2_auxUtilityFn_neg {h : ℝ → ℝ} (hh : IsCostFunction h) {ν s : ℝ}
    (hν : 0 < ν) (hs : 0 < s) :
    deriv (deriv (auxUtilityFn h ν)) s < 0 := by
  rw [(hasDerivAt_deriv_auxUtilityFn hh ν hs).deriv]
  have hderiv_pos : 0 < deriv h ν := hh.deriv_pos hν
  have hderiv2_nonneg : 0 ≤ deriv (deriv h) s := hh.deriv2_nonneg hs
  have hterm_pos : 0 < 2 * ν ^ 2 * deriv h ν / s ^ 3 := by positivity
  have hneg : -2 * ν ^ 2 * deriv h ν / s ^ 3 = -(2 * ν ^ 2 * deriv h ν / s ^ 3) := by ring
  linarith

/-- For any positive `ν` and `s` with `s ≠ ν`, the auxiliary utility function is strictly
negative: `auxUtilityFn h ν s < 0`. -/
theorem auxUtilityFn_lt_zero_of_ne {h : ℝ → ℝ} (hh : IsCostFunction h) {ν s : ℝ}
    (hν : 0 < ν) (hs : 0 < s) (hsν : s ≠ ν) :
    auxUtilityFn h ν s < 0 := by
  have htan : h ν + deriv h ν * (s - ν) ≤ h s := hh.tangent_le hν hs
  have hs0 : s ≠ 0 := hs.ne'
  have hid : h ν + ν * deriv h ν * (1 - ν / s) - (h ν + deriv h ν * (s - ν)) =
      -(deriv h ν * (s - ν) ^ 2 / s) := by
    field_simp
    ring
  have hle : auxUtilityFn h ν s ≤ -(deriv h ν * (s - ν) ^ 2 / s) := by
    rw [auxUtilityFn_def, ← hid]
    linarith
  have hderiv_pos : 0 < deriv h ν := hh.deriv_pos hν
  have hsq_pos : 0 < (s - ν) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hsν)
  have hpos : 0 < deriv h ν * (s - ν) ^ 2 / s := by positivity
  linarith

/-- For any positive `ν` and `s`, the auxiliary utility function satisfies
`auxUtilityFn h ν s ≤ 0`. -/
theorem auxUtilityFn_le_zero {h : ℝ → ℝ} (hh : IsCostFunction h) {ν s : ℝ}
    (hν : 0 < ν) (hs : 0 < s) :
    auxUtilityFn h ν s ≤ 0 := by
  by_cases hsν : s = ν
  · subst hsν
    rw [auxUtilityFn_self]
  · exact le_of_lt (auxUtilityFn_lt_zero_of_ne hh hν hs hsν)

/-- In the cooperative profile `fun _ ↦ ν` with `2 ≤ K` and `ν ≠ 0`, every agent's expected
utility under the output-agreement reward mechanism is `0`. -/
theorem expectedUtility_oaReward_coop_eq_zero {K n d : ℕ} {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    [MeasurableSpace 𝒵] (𝒟 : Measure 𝒵) [IsProbabilityMeasure 𝒟]
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hloss : IsDifferentiableLoss loss 𝒟)
    (hg : MemLp (sampleGrad loss θ) 2 𝒟)
    (hσ : 0 < singleSampleGradVar loss 𝒟 θ)
    (Z : Fin K → Fin n → Ω → 𝒵)
    (hZ_indep : ProbabilityTheory.iIndepFun (Function.uncurry Z) ℙ)
    (hZ_law : ∀ k i, ProbabilityTheory.HasLaw (Z k i) 𝒟 ℙ)
    (h : ℝ → ℝ) (hK : 2 ≤ K) (k : Fin K) (ν : Fin (n + 1)) (hν : ν ≠ 0) :
    expectedUtility ℙ loss θ Z
        (oaReward K h ν (singleSampleGradVar loss 𝒟 θ)) h k (fun _ ↦ ν) = 0 := by
  have hupd : (fun _ : Fin K ↦ ν) = Function.update (fun _ : Fin K ↦ ν) k ν :=
    (Function.update_eq_self k (fun _ : Fin K ↦ ν)).symm
  rw [hupd, expectedUtility_oaReward_coop_profile_eq ℙ 𝒟 loss θ hloss hg hσ Z hZ_indep hZ_law
    h hK k ν hν ν hν, auxUtilityFn_self]

/-- When agent `k` unilaterally deviates to nonparticipation (`0`) while all other agents choose
`ν`, agent `k`'s expected utility under the output-agreement reward mechanism is `0`. -/
theorem expectedUtility_oaReward_update_zero_eq_zero {K n d : ℕ} {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω)
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Z : Fin K → Fin n → Ω → 𝒵)
    (h : ℝ → ℝ) (hh : IsCostFunction h) (σSq : ℝ) (k : Fin K) (ν : Fin (n + 1)) :
    expectedUtility ℙ loss θ Z (oaReward K h ν σSq) h k
        (Function.update (fun _ ↦ ν) k 0) = 0 := by
  rw [expectedUtility_def, expectedReward_oaReward_zero ℙ loss θ Z h ν σSq k
    (Function.update (fun _ ↦ ν) k 0) (Function.update_self k 0 (fun _ ↦ ν))]
  simp [hh.map_zero]

/-- When all other agents choose `ν ≠ 0` and `2 ≤ K`, any nonzero unilateral deviation `s ≠ ν`
yields strictly lower expected utility for agent `k` than cooperating with `ν`. -/
theorem oaMechanism_strictBestResponse_of_pos {K n d : ℕ} {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    [MeasurableSpace 𝒵] (𝒟 : Measure 𝒵) [IsProbabilityMeasure 𝒟]
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hloss : IsDifferentiableLoss loss 𝒟)
    (hg : MemLp (sampleGrad loss θ) 2 𝒟)
    (hσ : 0 < singleSampleGradVar loss 𝒟 θ)
    (Z : Fin K → Fin n → Ω → 𝒵)
    (hZ_indep : ProbabilityTheory.iIndepFun (Function.uncurry Z) ℙ)
    (hZ_law : ∀ k i, ProbabilityTheory.HasLaw (Z k i) 𝒟 ℙ)
    (h : ℝ → ℝ) (hh : IsCostFunction h)
    (hK : 2 ≤ K) (k : Fin K) (ν : Fin (n + 1)) (hν : ν ≠ 0)
    (s : Fin (n + 1)) (hs : s ≠ 0) (hsν : s ≠ ν) :
    expectedUtility ℙ loss θ Z
        (oaReward K h ν (singleSampleGradVar loss 𝒟 θ)) h k
        (Function.update (fun _ ↦ ν) k s) <
      expectedUtility ℙ loss θ Z
        (oaReward K h ν (singleSampleGradVar loss 𝒟 θ)) h k (fun _ ↦ ν) := by
  rw [expectedUtility_oaReward_coop_profile_eq ℙ 𝒟 loss θ hloss hg hσ Z hZ_indep hZ_law
      h hK k ν hν s hs,
    expectedUtility_oaReward_coop_eq_zero ℙ 𝒟 loss θ hloss hg hσ Z hZ_indep hZ_law h hK k ν hν]
  have hν_pos : (0 : ℝ) < (ν : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Fin.val_eq_zero_iff.1 hν))
  have hs_pos : (0 : ℝ) < (s : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Fin.val_eq_zero_iff.1 hs))
  have hsν_real : (s : ℝ) ≠ (ν : ℝ) := by
    intro h_eq
    exact hsν (Fin.ext (Nat.cast_injective h_eq))
  exact auxUtilityFn_lt_zero_of_ne hh hν_pos hs_pos hsν_real

/-- Under the output-agreement reward mechanism with known single-sample gradient variance, the
cooperative profile `fun _ ↦ ν` is a Nash equilibrium whenever `2 ≤ K` and `ν ≠ 0`. -/
theorem oaMechanism_hasCooperativeEquilibrium {K n d : ℕ} {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    [MeasurableSpace 𝒵] (𝒟 : Measure 𝒵) [IsProbabilityMeasure 𝒟]
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hloss : IsDifferentiableLoss loss 𝒟)
    (hg : MemLp (sampleGrad loss θ) 2 𝒟)
    (hσ : 0 < singleSampleGradVar loss 𝒟 θ)
    (Z : Fin K → Fin n → Ω → 𝒵)
    (hZ_indep : ProbabilityTheory.iIndepFun (Function.uncurry Z) ℙ)
    (hZ_law : ∀ k i, ProbabilityTheory.HasLaw (Z k i) 𝒟 ℙ)
    (h : ℝ → ℝ) (hh : IsCostFunction h)
    (hK : 2 ≤ K) (ν : Fin (n + 1)) (hν : ν ≠ 0) :
    HasCooperativeEquilibrium
      (expectedUtility ℙ loss θ Z
        (oaReward K h ν (singleSampleGradVar loss 𝒟 θ)) h) ν := by
  rw [hasCooperativeEquilibrium_iff, GameTheory.isNashEquilibrium_iff]
  intro k s
  by_cases hs0 : s = 0
  · subst hs0
    rw [expectedUtility_oaReward_update_zero_eq_zero ℙ loss θ Z h hh
        (singleSampleGradVar loss 𝒟 θ) k ν,
      expectedUtility_oaReward_coop_eq_zero ℙ 𝒟 loss θ hloss hg hσ Z hZ_indep hZ_law h hK k ν hν]
  · by_cases hsν : s = ν
    · subst hsν
      rw [Function.update_eq_self]
    · exact le_of_lt (oaMechanism_strictBestResponse_of_pos ℙ 𝒟 loss θ hloss hg hσ
        Z hZ_indep hZ_law h hh hK k ν hν s hs0 hsν)

/-- Among nonzero minibatch choices `{1, ..., n}`, `ν` is the unique best response to the
cooperative profile `fun _ ↦ ν`. -/
theorem oaMechanism_unique_pos_isBestResponse {K n d : ℕ} {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    [MeasurableSpace 𝒵] (𝒟 : Measure 𝒵) [IsProbabilityMeasure 𝒟]
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hloss : IsDifferentiableLoss loss 𝒟)
    (hg : MemLp (sampleGrad loss θ) 2 𝒟)
    (hσ : 0 < singleSampleGradVar loss 𝒟 θ)
    (Z : Fin K → Fin n → Ω → 𝒵)
    (hZ_indep : ProbabilityTheory.iIndepFun (Function.uncurry Z) ℙ)
    (hZ_law : ∀ k i, ProbabilityTheory.HasLaw (Z k i) 𝒟 ℙ)
    (h : ℝ → ℝ) (hh : IsCostFunction h)
    (hK : 2 ≤ K) (k : Fin K) (ν : Fin (n + 1)) (hν : ν ≠ 0)
    (s : Fin (n + 1)) (hs : s ≠ 0)
    (hbr : GameTheory.IsBestResponse
      (expectedUtility ℙ loss θ Z (oaReward K h ν (singleSampleGradVar loss 𝒟 θ)) h)
      k (fun _ ↦ ν) s) :
    s = ν := by
  by_contra hsν
  have hlt := oaMechanism_strictBestResponse_of_pos ℙ 𝒟 loss θ hloss hg hσ Z hZ_indep hZ_law
    h hh hK k ν hν s hs hsν
  have hle := (GameTheory.isBestResponse_iff.1 hbr) ν
  rw [Function.update_eq_self] at hle
  exact (not_le_of_gt hlt) hle

/-- Under the output-agreement reward mechanism with known single-sample gradient variance, the
mechanism is budget balanced at the cooperative profile `fun _ ↦ ν` whenever `2 ≤ K` and
`ν ≠ 0`. -/
theorem oaMechanism_isBudgetBalanced {K n d : ℕ} {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    [MeasurableSpace 𝒵] (𝒟 : Measure 𝒵) [IsProbabilityMeasure 𝒟]
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hloss : IsDifferentiableLoss loss 𝒟)
    (hg : MemLp (sampleGrad loss θ) 2 𝒟)
    (hσ : 0 < singleSampleGradVar loss 𝒟 θ)
    (Z : Fin K → Fin n → Ω → 𝒵)
    (hZ_indep : ProbabilityTheory.iIndepFun (Function.uncurry Z) ℙ)
    (hZ_law : ∀ k i, ProbabilityTheory.HasLaw (Z k i) 𝒟 ℙ)
    (h : ℝ → ℝ) (hh : IsCostFunction h)
    (hK : 2 ≤ K) (ν : Fin (n + 1)) (hν : ν ≠ 0) :
    IsBudgetBalanced
      (expectedReward ℙ loss θ Z
        (oaReward K h ν (singleSampleGradVar loss 𝒟 θ))) h ν := by
  have hcoop := oaMechanism_hasCooperativeEquilibrium ℙ 𝒟 loss θ hloss hg hσ
    Z hZ_indep hZ_law h hh hK ν hν
  rw [hasCooperativeEquilibrium_iff, GameTheory.isNashEquilibrium_iff] at hcoop
  rw [isBudgetBalanced_iff]
  intro k
  have hir := hcoop k 0
  rw [expectedUtility_oaReward_update_zero_eq_zero ℙ loss θ Z h hh
    (singleSampleGradVar loss 𝒟 θ) k ν, expectedUtility_def] at hir
  have hzero := expectedUtility_oaReward_coop_eq_zero ℙ 𝒟 loss θ hloss hg hσ
    Z hZ_indep hZ_law h hK k ν hν
  rw [expectedUtility_def] at hzero
  exact sub_eq_zero.1 (le_antisymm (le_of_eq hzero) hir)

/-- Under the output-agreement reward mechanism with known single-sample gradient variance, the
cooperative profile `fun _ ↦ ν` is a Nash equilibrium and the mechanism is budget balanced. -/
theorem oaMechanism_cooperativeEquilibrium_and_budgetBalanced {K n d : ℕ} {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    [MeasurableSpace 𝒵] (𝒟 : Measure 𝒵) [IsProbabilityMeasure 𝒟]
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hloss : IsDifferentiableLoss loss 𝒟)
    (hg : MemLp (sampleGrad loss θ) 2 𝒟)
    (hσ : 0 < singleSampleGradVar loss 𝒟 θ)
    (Z : Fin K → Fin n → Ω → 𝒵)
    (hZ_indep : ProbabilityTheory.iIndepFun (Function.uncurry Z) ℙ)
    (hZ_law : ∀ k i, ProbabilityTheory.HasLaw (Z k i) 𝒟 ℙ)
    (h : ℝ → ℝ) (hh : IsCostFunction h)
    (hK : 2 ≤ K) (ν : Fin (n + 1)) (hν : ν ≠ 0) :
    HasCooperativeEquilibrium
        (expectedUtility ℙ loss θ Z
          (oaReward K h ν (singleSampleGradVar loss 𝒟 θ)) h) ν ∧
      IsBudgetBalanced
        (expectedReward ℙ loss θ Z
          (oaReward K h ν (singleSampleGradVar loss 𝒟 θ))) h ν :=
  ⟨oaMechanism_hasCooperativeEquilibrium ℙ 𝒟 loss θ hloss hg hσ Z hZ_indep hZ_law h hh hK ν hν,
    oaMechanism_isBudgetBalanced ℙ 𝒟 loss θ hloss hg hσ Z hZ_indep hZ_law h hh hK ν hν⟩

end AuxiliaryUtilityAndTheorem1

section VarianceEstimator

/-- Empirical single-sample gradient variance estimator constructed from the stochastic gradients
submitted by participating agents other than agent `k`. -/
noncomputable def empVarianceEst (ν : ℕ) {K d : ℕ} (k : Fin K)
    (X : Fin K → Option (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ((ν : ℝ) / ((otherParticipatingAgents X k).card - 1 : ℝ)) *
    ∑ i ∈ otherParticipatingAgents X k, ‖(X i).getD 0 - referenceGrad X k‖ ^ 2

/-- Definitional unfolding of `empVarianceEst`. -/
theorem empVarianceEst_def (ν : ℕ) {K d : ℕ} (k : Fin K)
    (X : Fin K → Option (EuclideanSpace ℝ (Fin d))) :
    empVarianceEst ν k X =
      ((ν : ℝ) / ((otherParticipatingAgents X k).card - 1 : ℝ)) *
        ∑ i ∈ otherParticipatingAgents X k, ‖(X i).getD 0 - referenceGrad X k‖ ^ 2 :=
  rfl

private lemma sum_norm_sub_mean_sq {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Finset ι) (hQ : (Q.card : ℝ) ≠ 0) (Y : ι → E) :
    ∑ i ∈ Q, ‖Y i - ((Q.card : ℝ)⁻¹ • ∑ j ∈ Q, Y j)‖ ^ 2 =
      (∑ i ∈ Q, ‖Y i‖ ^ 2) - (Q.card : ℝ) * ‖(Q.card : ℝ)⁻¹ • ∑ j ∈ Q, Y j‖ ^ 2 := by
  set Ybar : E := (Q.card : ℝ)⁻¹ • ∑ j ∈ Q, Y j
  have hterm : ∀ i ∈ Q, ‖Y i - Ybar‖ ^ 2 = ‖Y i‖ ^ 2 - 2 * ⟪Y i, Ybar⟫ + ‖Ybar‖ ^ 2 := by
    intro i _
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm Ybar (Y i)]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← sum_inner, Finset.sum_const, nsmul_eq_mul]
  have hsumY : ∑ i ∈ Q, Y i = (Q.card : ℝ) • Ybar := by
    simp [Ybar, smul_inv_smul₀ hQ]
  rw [hsumY, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

/-- When at least three agents participate (`3 ≤ K`) and all agents `i ≠ k` select the
cooperative minibatch size `ν ≠ 0`, the empirical variance estimator `empVarianceEst` is an
unbiased estimator of the single-sample gradient variance `singleSampleGradVar loss 𝒟 θ`. -/
theorem expected_empVarianceEst_eq {K n d : ℕ} {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    [MeasurableSpace 𝒵] (𝒟 : Measure 𝒵) [IsProbabilityMeasure 𝒟]
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hloss : IsDifferentiableLoss loss 𝒟)
    (hg : MemLp (sampleGrad loss θ) 2 𝒟)
    (Z : Fin K → Fin n → Ω → 𝒵)
    (hZ_indep : ProbabilityTheory.iIndepFun (Function.uncurry Z) ℙ)
    (hZ_law : ∀ k i, ProbabilityTheory.HasLaw (Z k i) 𝒟 ℙ)
    (hK : 3 ≤ K) (k : Fin K) (ν : Fin (n + 1)) (hν : ν ≠ 0)
    (S : Fin K → Fin (n + 1)) (hS : ∀ i ≠ k, S i = ν) :
    ∫ ω, empVarianceEst (ν : ℕ) k
        (fun j ↦ agentGradReport loss θ Z j (S j) (Nat.lt_succ_iff.mp (S j).isLt) ω) ∂ℙ =
      singleSampleGradVar loss 𝒟 θ := by
  set m := populationGrad loss 𝒟 θ
  set Q : Finset (Fin K) := Finset.univ.erase k
  have hQ_card_nat : Q.card = K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  have hQ_card : (Q.card : ℝ) = (K : ℝ) - 1 := by
    rw [hQ_card_nat, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
  have hQ_ne0 : (Q.card : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (Q.card : ℝ) := by
      have : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    linarith
  have hfilt : ∀ ω, otherParticipatingAgents
      (fun j ↦ agentGradReport loss θ Z j (S j) (Nat.lt_succ_iff.mp (S j).isLt) ω) k = Q := by
    intro ω
    rw [otherParticipatingAgents_agentGradReport]
    ext i
    by_cases hik : i = k
    · simp [Q, hik]
    · simp [Q, hik, hS i hik, hν]
  have hrep_getD : ∀ ω, ∀ i ∈ Q, (agentGradReport loss θ Z i (S i)
      (Nat.lt_succ_iff.mp (S i).isLt) ω).getD 0 =
      agentStochGradVec loss θ Z i ν (Nat.lt_succ_iff.mp ν.isLt) ω := by
    intro ω i hi
    have hik : i ≠ k := (Finset.mem_erase.1 hi).1
    have hSi : S i = ν := hS i hik
    have hν0 : (ν : ℕ) ≠ 0 := mt Fin.val_eq_zero_iff.1 hν
    simp only [hSi]
    rw [agentGradReport_of_ne_zero loss θ Z i ν hν0 (Nat.lt_succ_iff.mp ν.isLt) ω]
    rfl
  let Y : Fin K → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦
    agentStochGradVec loss θ Z i ν (Nat.lt_succ_iff.mp ν.isLt) ω - m
  have hpoint : ∀ ω, empVarianceEst (ν : ℕ) k
      (fun j ↦ agentGradReport loss θ Z j (S j) (Nat.lt_succ_iff.mp (S j).isLt) ω) =
      ((ν : ℝ) / ((Q.card : ℝ) - 1)) *
        ((∑ i ∈ Q, ‖Y i ω‖ ^ 2) - (Q.card : ℝ) * ‖(Q.card : ℝ)⁻¹ • ∑ j ∈ Q, Y j ω‖ ^ 2) := by
    intro ω
    rw [empVarianceEst_def, hfilt ω]
    congr 1
    have href : referenceGrad
        (fun j ↦ agentGradReport loss θ Z j (S j)
          (Nat.lt_succ_iff.mp (S j).isLt) ω) k =
        ((Q.card : ℝ)⁻¹ • ∑ j ∈ Q, Y j ω) + m := by
      rw [referenceGrad_def, hfilt ω]
      have hcongr : ∑ j ∈ Q, (agentGradReport loss θ Z j (S j)
          (Nat.lt_succ_iff.mp (S j).isLt) ω).getD 0 =
          ∑ j ∈ Q, (Y j ω + m) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hrep_getD ω j hj]
        simp [Y]
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, smul_add,
        ← Nat.cast_smul_eq_nsmul ℝ Q.card, inv_smul_smul₀ hQ_ne0]
    have hsum_eq : ∑ i ∈ Q, ‖(agentGradReport loss θ Z i (S i)
        (Nat.lt_succ_iff.mp (S i).isLt) ω).getD 0 -
        referenceGrad
          (fun j ↦ agentGradReport loss θ Z j (S j)
            (Nat.lt_succ_iff.mp (S j).isLt) ω) k‖ ^ 2 =
        ∑ i ∈ Q, ‖Y i ω - ((Q.card : ℝ)⁻¹ • ∑ j ∈ Q, Y j ω)‖ ^ 2 := by
      rw [href]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hrep_getD ω i hi]
      congr 1
      rw [sub_add_eq_sub_sub, sub_right_comm]
    rw [hsum_eq, sum_norm_sub_mean_sq Q hQ_ne0 (fun i ↦ Y i ω)]
  simp_rw [hpoint]
  have hY_mem : ∀ i ∈ Q, MemLp (Y i) 2 ℙ := fun i _ ↦
    (memLp_agentStochGradVec ℙ 𝒟 loss θ hg Z hZ_law i ν
      (Nat.lt_succ_iff.mp ν.isLt)).sub (memLp_const m)
  have hν_pos : 0 < (ν : ℕ) := Nat.pos_of_ne_zero (mt Fin.val_eq_zero_iff.1 hν)
  have hY_mean : ∀ i ∈ Q, ∫ ω, Y i ω ∂ℙ = 0 := by
    intro i _
    simp only [Y]
    rw [integral_sub
      ((memLp_agentStochGradVec ℙ 𝒟 loss θ hg Z hZ_law i ν
        (Nat.lt_succ_iff.mp ν.isLt)).integrable one_le_two)
      (integrable_const m),
      integral_agentStochGradVec_eq ℙ 𝒟 loss θ hloss hg Z hZ_law i hν_pos
        (Nat.lt_succ_iff.mp ν.isLt)]
    simp [m]
  have hY_indep : Set.Pairwise ↑Q fun i j ↦ ProbabilityTheory.IndepFun (Y i) (Y j) ℙ :=
    fun i _ j _ hij ↦
      (indepFun_agentStochGradVec ℙ 𝒟 loss θ hg Z hZ_indep hZ_law hij ν ν
        (Nat.lt_succ_iff.mp ν.isLt) (Nat.lt_succ_iff.mp ν.isLt)).comp
        (measurable_sub_const m) (measurable_sub_const m)
  have hint_Y : ∀ i ∈ Q, Integrable (fun ω ↦ ‖Y i ω‖ ^ 2) ℙ := fun i hi ↦
    (memLp_two_iff_integrable_sq_norm (hY_mem i hi).aestronglyMeasurable).1 (hY_mem i hi)
  have hsum_mem : MemLp (fun ω ↦ (Q.card : ℝ)⁻¹ • ∑ j ∈ Q, Y j ω) 2 ℙ :=
    (memLp_finsetSum Q hY_mem).const_smul (Q.card : ℝ)⁻¹
  have hint_bar : Integrable (fun ω ↦ ‖(Q.card : ℝ)⁻¹ • ∑ j ∈ Q, Y j ω‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm hsum_mem.aestronglyMeasurable).1 hsum_mem
  rw [integral_const_mul, integral_sub (integrable_finsetSum Q hint_Y) (hint_bar.const_mul _),
    integral_finsetSum Q hint_Y, integral_const_mul]
  have hbar_int : ∫ ω, ‖(Q.card : ℝ)⁻¹ • ∑ j ∈ Q, Y j ω‖ ^ 2 ∂ℙ =
      ((Q.card : ℝ) ^ 2)⁻¹ * ∑ i ∈ Q, ∫ ω, ‖Y i ω‖ ^ 2 ∂ℙ := by
    have hnorm_bar : ∀ ω, ‖(Q.card : ℝ)⁻¹ • ∑ j ∈ Q, Y j ω‖ ^ 2 =
        ((Q.card : ℝ) ^ 2)⁻¹ * ‖∑ j ∈ Q, Y j ω‖ ^ 2 := by
      intro ω
      simp [norm_smul, mul_pow]
    simp_rw [hnorm_bar]
    rw [integral_const_mul,
      TauCeti.integral_norm_sum_sq_of_pairwise_indepFun hY_mem hY_mean hY_indep]
  have hY_sq : ∑ i ∈ Q, ∫ ω, ‖Y i ω‖ ^ 2 ∂ℙ =
      (Q.card : ℝ) * (singleSampleGradVar loss 𝒟 θ / (ν : ℝ)) := by
    have hcongr : ∑ i ∈ Q, ∫ ω, ‖Y i ω‖ ^ 2 ∂ℙ =
        ∑ _i ∈ Q, singleSampleGradVar loss 𝒟 θ / (ν : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact integral_norm_agentStochGradVec_sub_sq_eq ℙ 𝒟 loss θ hloss hg Z hZ_indep hZ_law
        i hν_pos (Nat.lt_succ_iff.mp ν.isLt)
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hbar_int, hY_sq]
  have hQ_sub1 : (Q.card : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Q.card : ℝ) := by
      have : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    linarith
  have hν_real0 : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mt Fin.val_eq_zero_iff.1 hν)
  field_simp

end VarianceEstimator

end Papers.arxiv_2212_02049
