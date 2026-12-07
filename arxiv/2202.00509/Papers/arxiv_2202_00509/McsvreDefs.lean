module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luo Luo, Haishan Ye, "Decentralized
   Stochastic Variance Reduced Extragradient Method", arXiv:2202.00509v2,
   https://arxiv.org/abs/2202.00509v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00509.McegDefs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Multi-Consensus Stochastic Variance Reduced Extragradient (`MC-SVRE`) Foundations

Discrete product probability space, Algorithm 2 (`MC-SVRE`, `\label{alg:dsvre}`), SFO and
communication complexity counters, mean-tracking invariants, foundational single-step lemmas, and
the mini-batch variance-reduced computation-communication trade-off (Remark 5.1,
`\label{remark:trade-off}`) for Luo and Ye, "Decentralized Stochastic Variance Reduced
Extragradient Method" (`arXiv:2202.00509`).

## Main declarations

* **Discrete product probability space and expectation API**: `StepSample`, `mcsvreStepPMF`,
  `mcsvreStepMeasure`, `isProbabilityMeasure_mcsvreStepMeasure`, `integrable_mcsvreStepMeasure`,
  `mcsvreRunMeasure`, `isProbabilityMeasure_mcsvreRunMeasure`, `integrable_mcsvreRunMeasure`,
  `integral_mcsvreStepMeasure`, `integral_mcsvreStepMeasure_const`,
  `integral_mcsvreStepMeasure_of_fst`, `integral_mcsvreStepMeasure_of_snd`,
  `integral_mcsvreStepMeasure_coord`, `integral_mcsvreRunMeasure_const`,
  `integral_mcsvreRunMeasure_zero`, `integral_mcsvreRunMeasure_succ`,
  `integral_mcsvreRunMeasure_prefix`, `integral_mcsvreStepMeasure_mono`,
  `integral_mcsvreRunMeasure_mono`.
* **Algorithm 2 (`MC-SVRE`) iterates and complexity quantities**: `McsvreState`, `mcsvreInit`,
  `mcsvreZPrime`, `mcsvreZHalf`, `mcsvreVHalf`, `mcsvreSHalf`, `mcsvreZNext`, `mcsvreStep`,
  `mcsvreRun`, `mcsvreErrVecSq`, `mcsvreDeltaStep`, `mcsvreSfoCallsPerAgent`,
  `integral_mcsvreSfoCallsPerAgent`, `integral_mcsvreSfoCallsPerAgent_half_inv`,
  `mcsvreCommRounds`.
* **Invariants and foundational MC-SVRE lemmas**: `mcsvreRun_vv_eq`, `lem_stst12_s`,
  `mcsvreMeanSHalf_eq_agentMean_vHalf`, `lem_stst12_sHalf`, `lem_stst12_sHalf_run`,
  `lem_grad_avg_s`, `lem_grad_avg_sHalf`, `lem_zpzw`, `integral_mcsvreStep_vw`, `lem_errw1_norm`,
  `lem_errw1_sq`, `mcsvre_step_w_dist_sq`, `mcsvre_step_sHalf_sub_s_sq_le`,
  `agentMean_mcsvreZPrime`, `mcsvreMeanZHalf_id`, `mcsvreMeanZNext_id`,
  `mcsvreZHalf_projZ_eq`, `mcsvreZNext_projZ_eq`, `mcsvreMeanZHalf_mem_projZ`,
  `mcsvreMeanZNext_mem_projZ`, `mcsvreMeanZPrime_mem_of_mem`, `mcsvreRun_mean_mem_projZ`.
* **Mini-batch computation-communication trade-off (`\label{remark:trade-off}`)**:
  `mcsvreMinibatchVHalf`, `mcsvreMinibatchVHalf_one_eq`, `mcsvreMinibatchVHalf_unbiased`,
  `mcsvreMinibatchVHalf_variance_le`, `mcsvreMinibatchRefreshProb_sfo`.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2202_00509

/-! ### 1. Discrete Product Probability Space for MC-SVRE -/

section ProbabilitySpace

/-- Single-step stochastic sample `(j, b)` for MC-SVRE: each agent `i : Fin m` draws an
independent uniform component index `j i : Fin n`, and an independent Bernoulli(`p`) coin
`b : Bool` decides whether the reference point `vw` refreshes. -/
abbrev StepSample (m n : ℕ) := (Fin m → Fin n) × Bool

private lemma stepWeight_nonneg (m n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ξ : StepSample m n) :
    0 ≤ (if ξ.2 then p else 1 - p) / ((n : ℝ) ^ m) := by
  refine div_nonneg ?_ (pow_nonneg (Nat.cast_nonneg n) m)
  split_ifs
  · exact hp0
  · linarith

private lemma sum_stepWeight_eq_one (m n : ℕ) (hn : 0 < n) {p : ℝ} :
    ∑ ξ : StepSample m n, (if ξ.2 then p else 1 - p) / ((n : ℝ) ^ m) = 1 := by
  have hnm : (n : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hn.ne')
  calc ∑ ξ : StepSample m n, (if ξ.2 then p else 1 - p) / ((n : ℝ) ^ m)
      = ∑ _j : Fin m → Fin n, ((n : ℝ) ^ m)⁻¹ := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Fintype.sum_bool]
        simp only [ite_true, Bool.false_eq_true, ite_false]
        rw [← add_div, add_sub_cancel, one_div]
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
        exact mul_inv_cancel₀ hnm

/-- Single-step probability mass function on `StepSample m n`: uniform over `j : Fin m → Fin n`
and independent Bernoulli(`p`) over `b : Bool`. -/
noncomputable def mcsvreStepPMF (m n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (StepSample m n) :=
  PMF.ofFintype
    (fun ξ ↦ ENNReal.ofReal ((if ξ.2 then p else 1 - p) / ((n : ℝ) ^ m)))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ξ _ ↦ stepWeight_nonneg m n hp0 hp1 ξ),
        sum_stepWeight_eq_one m n hn, ENNReal.ofReal_one])

/-- Pointwise evaluation of `mcsvreStepPMF`. -/
@[simp]
theorem mcsvreStepPMF_apply (m n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ξ : StepSample m n) :
    mcsvreStepPMF m n hn p hp0 hp1 ξ =
      ENNReal.ofReal ((if ξ.2 then p else 1 - p) / ((n : ℝ) ^ m)) := by rfl

/-- Single-step probability measure on `StepSample m n` induced by `mcsvreStepPMF`. -/
noncomputable def mcsvreStepMeasure (m n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure (StepSample m n) :=
  (mcsvreStepPMF m n hn p hp0 hp1).toMeasure

/-- Definitional unfolding of `mcsvreStepMeasure`. -/
theorem mcsvreStepMeasure_def (m n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    mcsvreStepMeasure m n hn p hp0 hp1 = (mcsvreStepPMF m n hn p hp0 hp1).toMeasure := by rfl

/-- `mcsvreStepMeasure` is a probability measure. -/
theorem isProbabilityMeasure_mcsvreStepMeasure (m n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    IsProbabilityMeasure (mcsvreStepMeasure m n hn p hp0 hp1) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Singleton measure of a sample `ξ` under `mcsvreStepMeasure`. -/
theorem mcsvreStepMeasure_singleton (m n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ξ : StepSample m n) :
    mcsvreStepMeasure m n hn p hp0 hp1 {ξ} =
      ENNReal.ofReal ((if ξ.2 then p else 1 - p) / ((n : ℝ) ^ m)) := by
  rw [mcsvreStepMeasure_def, PMF.toMeasure_apply_singleton _ ξ (measurableSet_singleton ξ),
    mcsvreStepPMF_apply]

/-- Real-valued singleton measure of a sample `ξ` under `mcsvreStepMeasure`. -/
theorem mcsvreStepMeasure_real_singleton (m n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (ξ : StepSample m n) :
    (mcsvreStepMeasure m n hn p hp0 hp1).real {ξ} =
      (if ξ.2 then p else 1 - p) / ((n : ℝ) ^ m) := by
  rw [measureReal_def, mcsvreStepMeasure_singleton,
    ENNReal.toReal_ofReal (stepWeight_nonneg m n hp0 hp1 ξ)]

/-- Every function on `StepSample m n` is integrable with respect to `mcsvreStepMeasure`. -/
theorem integrable_mcsvreStepMeasure {E : Type*} [NormedAddCommGroup E] (m n : ℕ) (hn : 0 < n)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : StepSample m n → E) :
    Integrable F (mcsvreStepMeasure m n hn p hp0 hp1) := by
  let _ : IsProbabilityMeasure (mcsvreStepMeasure m n hn p hp0 hp1) :=
    isProbabilityMeasure_mcsvreStepMeasure m n hn p hp0 hp1
  exact .of_finite

/-- `T`-step product probability measure on MC-SVRE trajectories `Fin T → StepSample m n`. -/
noncomputable def mcsvreRunMeasure (m n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (T : ℕ) : Measure (Fin T → StepSample m n) :=
  Measure.pi fun _ : Fin T ↦ mcsvreStepMeasure m n hn p hp0 hp1

/-- Definitional unfolding of `mcsvreRunMeasure`. -/
theorem mcsvreRunMeasure_def (m n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (T : ℕ) :
    mcsvreRunMeasure m n hn p hp0 hp1 T =
      Measure.pi fun _ : Fin T ↦ mcsvreStepMeasure m n hn p hp0 hp1 := by rfl

/-- `mcsvreRunMeasure` is a probability measure. -/
theorem isProbabilityMeasure_mcsvreRunMeasure (m n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (T : ℕ) :
    IsProbabilityMeasure (mcsvreRunMeasure m n hn p hp0 hp1 T) := by
  let _ : IsProbabilityMeasure (mcsvreStepMeasure m n hn p hp0 hp1) :=
    isProbabilityMeasure_mcsvreStepMeasure m n hn p hp0 hp1
  exact Measure.pi.instIsProbabilityMeasure _

/-- Real-valued singleton measure of a trajectory `ω` under `mcsvreRunMeasure`. -/
theorem mcsvreRunMeasure_real_singleton (m n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (T : ℕ) (ω : Fin T → StepSample m n) :
    (mcsvreRunMeasure m n hn p hp0 hp1 T).real {ω} =
      ∏ t : Fin T, (mcsvreStepMeasure m n hn p hp0 hp1).real {ω t} := by
  let _ : IsProbabilityMeasure (mcsvreStepMeasure m n hn p hp0 hp1) :=
    isProbabilityMeasure_mcsvreStepMeasure m n hn p hp0 hp1
  simp only [mcsvreRunMeasure_def, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]

/-- Every function on `Fin T → StepSample m n` is integrable with respect to `mcsvreRunMeasure`. -/
theorem integrable_mcsvreRunMeasure {E : Type*} [NormedAddCommGroup E] (m n : ℕ) (hn : 0 < n)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : ℕ) (F : (Fin T → StepSample m n) → E) :
    Integrable F (mcsvreRunMeasure m n hn p hp0 hp1 T) := by
  let _ : IsProbabilityMeasure (mcsvreRunMeasure m n hn p hp0 hp1 T) :=
    isProbabilityMeasure_mcsvreRunMeasure m n hn p hp0 hp1 T
  exact .of_finite

section IntegrationAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Explicit finite-sum formula for the Bochner integral with respect to `mcsvreStepMeasure`. -/
theorem integral_mcsvreStepMeasure (m n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : StepSample m n → E) :
    ∫ ξ, F ξ ∂(mcsvreStepMeasure m n hn p hp0 hp1) =
      ((n : ℝ) ^ m)⁻¹ • ∑ j : Fin m → Fin n, (p • F (j, true) + (1 - p) • F (j, false)) := by
  rw [integral_fintype (integrable_mcsvreStepMeasure m n hn p hp0 hp1 F)]
  simp_rw [mcsvreStepMeasure_real_singleton]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ j : Fin m → Fin n,
      (∑ b : Bool, ((if b then p else 1 - p) / ((n : ℝ) ^ m)) • F (j, b)) =
        ((n : ℝ) ^ m)⁻¹ • (p • F (j, true) + (1 - p) • F (j, false)) := by
    intro j
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, div_eq_inv_mul, mul_smul, smul_add]
  simp_rw [hinner, ← Finset.smul_sum]

/-- Integral of a constant function under `mcsvreStepMeasure`. -/
theorem integral_mcsvreStepMeasure_const (m n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (c : E) :
    ∫ _ξ, c ∂(mcsvreStepMeasure m n hn p hp0 hp1) = c := by
  let _ : IsProbabilityMeasure (mcsvreStepMeasure m n hn p hp0 hp1) :=
    isProbabilityMeasure_mcsvreStepMeasure m n hn p hp0 hp1
  simp

/-- Marginal integral of a function depending only on the component index tuple `ξ.1`. -/
theorem integral_mcsvreStepMeasure_of_fst (m n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (F : (Fin m → Fin n) → E) :
    ∫ ξ, F ξ.1 ∂(mcsvreStepMeasure m n hn p hp0 hp1) =
      ((n : ℝ) ^ m)⁻¹ • ∑ j : Fin m → Fin n, F j := by
  rw [integral_mcsvreStepMeasure]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← add_smul, add_sub_cancel, one_smul]

/-- Marginal integral of a function depending only on the Bernoulli coin `ξ.2`. -/
theorem integral_mcsvreStepMeasure_of_snd (m n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (F : Bool → E) :
    ∫ ξ, F ξ.2 ∂(mcsvreStepMeasure m n hn p hp0 hp1) =
      p • F true + (1 - p) • F false := by
  have hnm : (n : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hn.ne')
  rw [integral_mcsvreStepMeasure]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, smul_smul, inv_mul_cancel₀ hnm, one_smul]

/-- Marginal integral of a function depending only on a single agent's index `ξ.1 i`. -/
theorem integral_mcsvreStepMeasure_coord (m n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (i : Fin m) (F : Fin n → E) :
    ∫ ξ, F (ξ.1 i) ∂(mcsvreStepMeasure m n hn p hp0 hp1) =
      (n : ℝ)⁻¹ • ∑ k : Fin n, F k := by
  rw [integral_mcsvreStepMeasure_of_fst m n hn p hp0 hp1 (fun j ↦ F (j i))]
  have hsum : ∑ j : Fin m → Fin n, F (j i) =
      ((n : ℝ) ^ (m - 1)) • ∑ k : Fin n, F k := by
    let e := Equiv.piSplitAt i (fun _ : Fin m ↦ Fin n)
    have he : ∑ j : Fin m → Fin n, F (j i) =
        ∑ q : Fin n × ({k : Fin m // k ≠ i} → Fin n), F q.1 :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [he, Fintype.sum_prod_type]
    have hcard : Fintype.card {k : Fin m // k ≠ i} = m - 1 := by
      simp [Fintype.card_subtype_compl]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, hcard, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, ← Finset.smul_sum]
  have hm : 1 ≤ m := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hnm : (n : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) (Nat.cast_ne_zero.mpr hn.ne')
  have hpow : (n : ℝ) ^ m = (n : ℝ) * (n : ℝ) ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_comm]
  rw [hsum, smul_smul, hpow, mul_inv, mul_assoc, inv_mul_cancel₀ hnm, mul_one]

/-- Integral of a constant function under `mcsvreRunMeasure`. -/
theorem integral_mcsvreRunMeasure_const (m n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (T : ℕ) (c : E) :
    ∫ _ω, c ∂(mcsvreRunMeasure m n hn p hp0 hp1 T) = c := by
  let _ : IsProbabilityMeasure (mcsvreRunMeasure m n hn p hp0 hp1 T) :=
    isProbabilityMeasure_mcsvreRunMeasure m n hn p hp0 hp1 T
  simp

/-- Integral over a `0`-step trajectory evaluates at the unique empty tuple `Fin.elim0`. -/
theorem integral_mcsvreRunMeasure_zero (m n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (F : (Fin 0 → StepSample m n) → E) :
    ∫ ω, F ω ∂(mcsvreRunMeasure m n hn p hp0 hp1 0) = F Fin.elim0 := by
  have hconst : F = fun _ ↦ F Fin.elim0 := by
    funext ω
    exact congrArg F (Subsingleton.elim ω Fin.elim0)
  rw [hconst, integral_mcsvreRunMeasure_const]

/-- One-step tower property for `mcsvreRunMeasure`: integrating over `Fin (t + 1)` splits into
outer integration over history `Fin t` and inner integration over the last step `ξ`. -/
theorem integral_mcsvreRunMeasure_succ (m n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (t : ℕ) (F : (Fin (t + 1) → StepSample m n) → E) :
    ∫ ω, F ω ∂(mcsvreRunMeasure m n hn p hp0 hp1 (t + 1)) =
      ∫ hist : Fin t → StepSample m n,
        (∫ ξ : StepSample m n, F (Fin.snoc hist ξ) ∂(mcsvreStepMeasure m n hn p hp0 hp1))
        ∂(mcsvreRunMeasure m n hn p hp0 hp1 t) := by
  rw [integral_fintype (integrable_mcsvreRunMeasure m n hn p hp0 hp1 (t + 1) F),
    integral_fintype (integrable_mcsvreRunMeasure m n hn p hp0 hp1 t _)]
  simp_rw [integral_fintype (integrable_mcsvreStepMeasure m n hn p hp0 hp1 _),
    Finset.smul_sum, smul_smul]
  let e : (Fin t → StepSample m n) × StepSample m n ≃ (Fin (t + 1) → StepSample m n) :=
    { toFun := fun q ↦ Fin.snoc q.1 q.2
      invFun := fun ω ↦ (Fin.init ω, ω (Fin.last t))
      left_inv := fun ⟨hist, ξ⟩ ↦ Prod.ext (by simp) (by simp)
      right_inv := fun ω ↦ Fin.snoc_init_self ω }
  symm
  trans (∑ q : (Fin t → StepSample m n) × StepSample m n,
    ((mcsvreRunMeasure m n hn p hp0 hp1 t).real {q.1} *
      (mcsvreStepMeasure m n hn p hp0 hp1).real {q.2}) • F (Fin.snoc q.1 q.2))
  · rw [Fintype.sum_prod_type]
  · refine Fintype.sum_equiv e _ _ fun ⟨hist, ξ⟩ ↦ ?_
    change ((mcsvreRunMeasure m n hn p hp0 hp1 t).real {hist} *
        (mcsvreStepMeasure m n hn p hp0 hp1).real {ξ}) • F (Fin.snoc hist ξ) =
      (mcsvreRunMeasure m n hn p hp0 hp1 (t + 1)).real {Fin.snoc hist ξ} • F (Fin.snoc hist ξ)
    congr 1
    rw [mcsvreRunMeasure_real_singleton, mcsvreRunMeasure_real_singleton, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Prefix marginalization for `mcsvreRunMeasure`: functions depending only on the first `t ≤ T`
steps have the same expectation under the `T`-step and `t`-step product measures. -/
theorem integral_mcsvreRunMeasure_prefix (m n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {t T : ℕ} (ht : t ≤ T) (F : (Fin t → StepSample m n) → E) :
    ∫ ω : Fin T → StepSample m n, F (fun k ↦ ω (Fin.castLE ht k))
        ∂(mcsvreRunMeasure m n hn p hp0 hp1 T) =
      ∫ hist : Fin t → StepSample m n, F hist ∂(mcsvreRunMeasure m n hn p hp0 hp1 t) := by
  induction T, ht using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [integral_mcsvreRunMeasure_succ]
    have hinner : ∀ hist : Fin k → StepSample m n,
        (∫ ξ : StepSample m n,
            F (fun j ↦
              (Fin.snoc hist ξ : Fin (k + 1) → StepSample m n)
                (Fin.castLE (Nat.le_succ_of_le hk) j))
            ∂(mcsvreStepMeasure m n hn p hp0 hp1)) =
          F (fun j ↦ hist (Fin.castLE hk j)) := by
      intro hist
      have harg : (fun ξ : StepSample m n ↦
            F (fun j ↦
              (Fin.snoc hist ξ : Fin (k + 1) → StepSample m n)
                (Fin.castLE (Nat.le_succ_of_le hk) j))) =
          fun _ ↦ F (fun j ↦ hist (Fin.castLE hk j)) := by
        funext ξ
        congr 1
        funext j
        have hcast : Fin.castLE (Nat.le_succ_of_le hk) j = (Fin.castLE hk j).castSucc := rfl
        rw [hcast]
        simp only [Fin.snoc_castSucc]
      rw [harg, integral_mcsvreStepMeasure_const]
    simp_rw [hinner]
    exact ih

omit [CompleteSpace E] in
/-- Finite-sum linearity for `mcsvreStepMeasure` Bochner integrals. -/
theorem integral_mcsvreStepMeasure_sum {ι : Type*} (m n : ℕ) (hn : 0 < n) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Finset ι) (F : ι → StepSample m n → E) :
    ∫ ξ, (∑ i ∈ s, F i ξ) ∂(mcsvreStepMeasure m n hn p hp0 hp1) =
      ∑ i ∈ s, ∫ ξ, F i ξ ∂(mcsvreStepMeasure m n hn p hp0 hp1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]
    rw [integral_add (integrable_mcsvreStepMeasure _ _ _ _ _ _ _)
      (integrable_mcsvreStepMeasure _ _ _ _ _ _ _), ih]

omit [CompleteSpace E] in
/-- Finite-sum linearity for `mcsvreRunMeasure` Bochner integrals. -/
theorem integral_mcsvreRunMeasure_sum {ι : Type*} (m n : ℕ) (hn : 0 < n) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : ℕ) (s : Finset ι)
    (F : ι → (Fin T → StepSample m n) → E) :
    ∫ ω, (∑ i ∈ s, F i ω) ∂(mcsvreRunMeasure m n hn p hp0 hp1 T) =
      ∑ i ∈ s, ∫ ω, F i ω ∂(mcsvreRunMeasure m n hn p hp0 hp1 T) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]
    rw [integral_add (integrable_mcsvreRunMeasure _ _ _ _ _ _ _ _)
      (integrable_mcsvreRunMeasure _ _ _ _ _ _ _ _), ih]

end IntegrationAPI

/-- Monotonicity of the single-step MC-SVRE expectation for real-valued functions. -/
theorem integral_mcsvreStepMeasure_mono (m n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {F G : StepSample m n → ℝ} (hFG : ∀ ξ, F ξ ≤ G ξ) :
    ∫ ξ, F ξ ∂(mcsvreStepMeasure m n hn p hp0 hp1) ≤
      ∫ ξ, G ξ ∂(mcsvreStepMeasure m n hn p hp0 hp1) :=
  integral_mono (integrable_mcsvreStepMeasure m n hn p hp0 hp1 F)
    (integrable_mcsvreStepMeasure m n hn p hp0 hp1 G) hFG

/-- Monotonicity of the `T`-step MC-SVRE expectation for real-valued functions. -/
theorem integral_mcsvreRunMeasure_mono (m n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (T : ℕ) {F G : (Fin T → StepSample m n) → ℝ} (hFG : ∀ ω, F ω ≤ G ω) :
    ∫ ω, F ω ∂(mcsvreRunMeasure m n hn p hp0 hp1 T) ≤
      ∫ ω, G ω ∂(mcsvreRunMeasure m n hn p hp0 hp1 T) :=
  integral_mono (integrable_mcsvreRunMeasure m n hn p hp0 hp1 T F)
    (integrable_mcsvreRunMeasure m n hn p hp0 hp1 T G) hFG

end ProbabilitySpace

/-! ### 2. Algorithm 2 (`MC-SVRE`, `\label{alg:dsvre}`) State and Step Definitions -/

section Algorithm2

/-- Joint decentralized state `(vz_t, vw_t, vv_t, vs_t)` of Algorithm 2 (`MC-SVRE`). -/
@[ext]
structure McsvreState (E₁ E₂ : Type*) (m : ℕ) where
  /-- Current aggregate primal-dual iterate `vz_t`. -/
  vz : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂
  /-- Snapshot reference iterate `vw_t`. -/
  vw : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂
  /-- Aggregate exact local gradient `vv_t = vg(vw_t)` at the reference point. -/
  vv : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂
  /-- Aggregate gradient tracker `vs_t`. -/
  vs : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂

section Algorithm2Defs

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ}

/-- Initial state of Algorithm 2 (`MC-SVRE`): consensus point `vz_0 = vw_0 = 1 z_0`,
`vv_0 = vg(vz_0)`, and `vs_0 = FastMix(vg(vz_0), K_0)`. -/
noncomputable def mcsvreInit (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (W : Matrix (Fin m) (Fin m) ℝ) (K₀ : ℕ)
    (z₀ : ZPoint E₁ E₂) : McsvreState E₁ E₂ m :=
  let vz₀ : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂ := replicateLp z₀
  let vv₀ := aggSaddleGrad gx gy vz₀
  ⟨vz₀, vz₀, vv₀, fastMix W K₀ vv₀⟩

/-- Definitional unfolding of `mcsvreInit`. -/
theorem mcsvreInit_def (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (W : Matrix (Fin m) (Fin m) ℝ) (K₀ : ℕ)
    (z₀ : ZPoint E₁ E₂) :
    mcsvreInit gx gy W K₀ z₀ =
      ⟨replicateLp z₀, replicateLp z₀,
        aggSaddleGrad gx gy (replicateLp z₀),
        fastMix W K₀ (aggSaddleGrad gx gy (replicateLp z₀))⟩ := by rfl

@[simp]
theorem mcsvreInit_vz (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (W : Matrix (Fin m) (Fin m) ℝ) (K₀ : ℕ)
    (z₀ : ZPoint E₁ E₂) :
    (mcsvreInit gx gy W K₀ z₀).vz = replicateLp z₀ := by rfl

@[simp]
theorem mcsvreInit_vw (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (W : Matrix (Fin m) (Fin m) ℝ) (K₀ : ℕ)
    (z₀ : ZPoint E₁ E₂) :
    (mcsvreInit gx gy W K₀ z₀).vw = replicateLp z₀ := by rfl

@[simp]
theorem mcsvreInit_vv (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (W : Matrix (Fin m) (Fin m) ℝ) (K₀ : ℕ)
    (z₀ : ZPoint E₁ E₂) :
    (mcsvreInit gx gy W K₀ z₀).vv = aggSaddleGrad gx gy (replicateLp z₀) := by rfl

@[simp]
theorem mcsvreInit_vs (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (W : Matrix (Fin m) (Fin m) ℝ) (K₀ : ℕ)
    (z₀ : ZPoint E₁ E₂) :
    (mcsvreInit gx gy W K₀ z₀).vs =
      fastMix W K₀ (aggSaddleGrad gx gy (replicateLp z₀)) := by rfl

/-- Convex combination `vz'_t = (1 - p) • vz_t + p • vw_t` (with `α = 1 - p`). -/
noncomputable def mcsvreZPrime (p : ℝ) (st : McsvreState E₁ E₂ m) :
    PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂ :=
  (1 - p) • st.vz + p • st.vw

/-- Definitional unfolding of `mcsvreZPrime`. -/
theorem mcsvreZPrime_def (p : ℝ) (st : McsvreState E₁ E₂ m) :
    mcsvreZPrime p st = (1 - p) • st.vz + p • st.vw := by rfl

@[simp]
theorem mcsvreZPrime_apply (p : ℝ) (st : McsvreState E₁ E₂ m) (i : Fin m) :
    mcsvreZPrime p st i = (1 - p) • st.vz i + p • st.vw i := by rfl

/-- Extragradient midpoint iterate `vz_{t+1/2} = FastMix(P(vz'_t - η • vs_t), K)`.
Deterministic given `st`. -/
noncomputable def mcsvreZHalf (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m) :
    PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂ :=
  fastMix W K (WithLp.toLp 2 fun i ↦ P (mcsvreZPrime p st i - η • st.vs i))

/-- Definitional unfolding of `mcsvreZHalf`. -/
theorem mcsvreZHalf_def (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m) :
    mcsvreZHalf P W p η K st =
      fastMix W K (WithLp.toLp 2 fun i ↦ P (mcsvreZPrime p st i - η • st.vs i)) := by rfl

/-- Local variance-reduced gradient estimator
`vv_{t+1/2}(i) = g_i(vw_t(i)) + g_{i, j_i}(vz_{t+1/2}(i)) - g_{i, j_i}(vw_t(i))`. -/
noncomputable def mcsvreVHalf (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m)
    (j : Fin m → Fin n) : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂ :=
  WithLp.toLp 2 fun i ↦
    localSaddleGrad gx gy i (st.vw i) +
      compSaddleGrad gx gy i (j i) (mcsvreZHalf P W p η K st i) -
      compSaddleGrad gx gy i (j i) (st.vw i)

/-- Definitional unfolding of `mcsvreVHalf`. -/
theorem mcsvreVHalf_def (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m)
    (j : Fin m → Fin n) :
    mcsvreVHalf P gx gy W p η K st j =
      WithLp.toLp 2 fun i ↦
        localSaddleGrad gx gy i (st.vw i) +
          compSaddleGrad gx gy i (j i) (mcsvreZHalf P W p η K st i) -
          compSaddleGrad gx gy i (j i) (st.vw i) := by rfl

@[simp]
theorem mcsvreVHalf_apply (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m)
    (j : Fin m → Fin n) (i : Fin m) :
    mcsvreVHalf P gx gy W p η K st j i =
      localSaddleGrad gx gy i (st.vw i) +
        compSaddleGrad gx gy i (j i) (mcsvreZHalf P W p η K st i) -
        compSaddleGrad gx gy i (j i) (st.vw i) := by rfl

/-- Midpoint gradient tracker `vs_{t+1/2} = FastMix(vs_t + vv_{t+1/2} - vv_t, K)`. -/
noncomputable def mcsvreSHalf (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m)
    (j : Fin m → Fin n) : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂ :=
  fastMix W K (st.vs + mcsvreVHalf P gx gy W p η K st j - st.vv)

/-- Definitional unfolding of `mcsvreSHalf`. -/
theorem mcsvreSHalf_def (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m)
    (j : Fin m → Fin n) :
    mcsvreSHalf P gx gy W p η K st j =
      fastMix W K (st.vs + mcsvreVHalf P gx gy W p η K st j - st.vv) := by rfl

/-- Next primal-dual iterate `vz_{t+1} = FastMix(P(vz'_t - η • vs_{t+1/2}), K)`. -/
noncomputable def mcsvreZNext (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m)
    (j : Fin m → Fin n) : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂ :=
  fastMix W K
    (WithLp.toLp 2 fun i ↦ P (mcsvreZPrime p st i - η • mcsvreSHalf P gx gy W p η K st j i))

/-- Definitional unfolding of `mcsvreZNext`. -/
theorem mcsvreZNext_def (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m)
    (j : Fin m → Fin n) :
    mcsvreZNext P gx gy W p η K st j =
      fastMix W K (WithLp.toLp 2 fun i ↦
        P (mcsvreZPrime p st i - η • mcsvreSHalf P gx gy W p η K st j i)) := by rfl

/-- Single stochastic transition of Algorithm 2 (`MC-SVRE`) driven by sample `ξ = (j, b)`. -/
noncomputable def mcsvreStep (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m)
    (ξ : StepSample m n) : McsvreState E₁ E₂ m :=
  let vz_next := mcsvreZNext P gx gy W p η K st ξ.1
  let vw_next := if ξ.2 then vz_next else st.vw
  let vv_next := aggSaddleGrad gx gy vw_next
  let vs_next := fastMix W K (st.vs + vv_next - st.vv)
  ⟨vz_next, vw_next, vv_next, vs_next⟩

/-- Definitional unfolding of `mcsvreStep`. -/
theorem mcsvreStep_def (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m)
    (ξ : StepSample m n) :
    mcsvreStep P gx gy W p η K st ξ =
      (let vz_next := mcsvreZNext P gx gy W p η K st ξ.1
       let vw_next := if ξ.2 then vz_next else st.vw
       let vv_next := aggSaddleGrad gx gy vw_next
       let vs_next := fastMix W K (st.vs + vv_next - st.vv)
       ⟨vz_next, vw_next, vv_next, vs_next⟩) := by rfl

@[simp]
theorem mcsvreStep_vz (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m)
    (ξ : StepSample m n) :
    (mcsvreStep P gx gy W p η K st ξ).vz = mcsvreZNext P gx gy W p η K st ξ.1 := by rfl

@[simp]
theorem mcsvreStep_vw (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m)
    (ξ : StepSample m n) :
    (mcsvreStep P gx gy W p η K st ξ).vw =
      if ξ.2 then mcsvreZNext P gx gy W p η K st ξ.1 else st.vw := by rfl

/-- Exact gradient component of `mcsvreStep` equals `aggSaddleGrad` at the updated `vw`. -/
theorem mcsvreStep_vv (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m)
    (ξ : StepSample m n) :
    (mcsvreStep P gx gy W p η K st ξ).vv =
      aggSaddleGrad gx gy (mcsvreStep P gx gy W p η K st ξ).vw := by rfl

/-- Gradient-tracker update equation of `mcsvreStep`. -/
theorem mcsvreStep_vs (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m)
    (ξ : StepSample m n) :
    (mcsvreStep P gx gy W p η K st ξ).vs =
      fastMix W K (st.vs + aggSaddleGrad gx gy (mcsvreStep P gx gy W p η K st ξ).vw - st.vv) := by
  rfl

/-- `t`-step trajectory rollout of Algorithm 2 (`MC-SVRE`) from initial point `z₀`. -/
noncomputable def mcsvreRun (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) :
    ∀ t : ℕ, (Fin t → StepSample m n) → McsvreState E₁ E₂ m
  | 0, _ => mcsvreInit gx gy W K₀ z₀
  | t + 1, ω =>
      mcsvreStep P gx gy W p η K
        (mcsvreRun P gx gy W p η K₀ K z₀ t (Fin.init ω)) (ω (Fin.last t))

@[simp]
theorem mcsvreRun_zero (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂)
    (ω : Fin 0 → StepSample m n) :
    mcsvreRun P gx gy W p η K₀ K z₀ 0 ω = mcsvreInit gx gy W K₀ z₀ := by rfl

/-- Step recurrence unfolding of `mcsvreRun` at `t + 1`. -/
theorem mcsvreRun_succ (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂)
    (t : ℕ) (ω : Fin (t + 1) → StepSample m n) :
    mcsvreRun P gx gy W p η K₀ K z₀ (t + 1) ω =
      mcsvreStep P gx gy W p η K
        (mcsvreRun P gx gy W p η K₀ K z₀ t (Fin.init ω)) (ω (Fin.last t)) := by rfl

/-- Rollout evaluation on an appended trajectory `Fin.snoc hist ξ`. -/
@[simp]
theorem mcsvreRun_snoc (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂)
    (t : ℕ) (hist : Fin t → StepSample m n) (ξ : StepSample m n) :
    mcsvreRun P gx gy W p η K₀ K z₀ (t + 1) (Fin.snoc hist ξ) =
      mcsvreStep P gx gy W p η K (mcsvreRun P gx gy W p η K₀ K z₀ t hist) ξ := by
  rw [mcsvreRun_succ, Fin.init_snoc, Fin.snoc_last]

/-- Total squared consensus error
`vone^T r_t^2 = ‖vz - 1 bz‖^2 + ‖vw - 1 bw‖^2 + η^2 * ‖vs - 1 bs‖^2`. -/
noncomputable def mcsvreErrVecSq (η : ℝ) (st : McsvreState E₁ E₂ m) : ℝ :=
  ‖st.vz - replicateLp (Matrix.agentMean st.vz)‖ ^ 2 +
    ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ ^ 2 +
    η ^ 2 * ‖st.vs - replicateLp (Matrix.agentMean st.vs)‖ ^ 2

/-- Definitional unfolding of `mcsvreErrVecSq`. -/
theorem mcsvreErrVecSq_def (η : ℝ) (st : McsvreState E₁ E₂ m) :
    mcsvreErrVecSq η st =
      ‖st.vz - replicateLp (Matrix.agentMean st.vz)‖ ^ 2 +
        ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ ^ 2 +
        η ^ 2 * ‖st.vs - replicateLp (Matrix.agentMean st.vs)‖ ^ 2 := by rfl

/-- Nonnegativity of `mcsvreErrVecSq`. -/
theorem mcsvreErrVecSq_nonneg (η : ℝ) (st : McsvreState E₁ E₂ m) :
    0 ≤ mcsvreErrVecSq η st := by
  rw [mcsvreErrVecSq_def]
  positivity

/-- Squared mean-step increment `‖bz_{t+1/2} - bz_{t+1}‖^2 + ‖bz_{t+1/2} - bw_t‖^2` for a state
`st` and component index tuple `j`. -/
noncomputable def mcsvreDeltaStep (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m)
    (j : Fin m → Fin n) : ℝ :=
  ‖Matrix.agentMean (mcsvreZHalf P W p η K st) -
      Matrix.agentMean (mcsvreZNext P gx gy W p η K st j)‖ ^ 2 +
    ‖Matrix.agentMean (mcsvreZHalf P W p η K st) - Matrix.agentMean st.vw‖ ^ 2

/-- Definitional unfolding of `mcsvreDeltaStep`. -/
theorem mcsvreDeltaStep_def (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m)
    (j : Fin m → Fin n) :
    mcsvreDeltaStep P gx gy W p η K st j =
      ‖Matrix.agentMean (mcsvreZHalf P W p η K st) -
          Matrix.agentMean (mcsvreZNext P gx gy W p η K st j)‖ ^ 2 +
        ‖Matrix.agentMean (mcsvreZHalf P W p η K st) - Matrix.agentMean st.vw‖ ^ 2 := by rfl

/-- Nonnegativity of `mcsvreDeltaStep`. -/
theorem mcsvreDeltaStep_nonneg (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m)
    (j : Fin m → Fin n) :
    0 ≤ mcsvreDeltaStep P gx gy W p η K st j := by
  rw [mcsvreDeltaStep_def]
  positivity

end Algorithm2Defs

section ComplexityQuantities

/-- Number of stochastic first-order oracle calls per agent along a `T`-step MC-SVRE trajectory:
`n` initial evaluations plus `1` per step (plus `n` whenever the reference point refreshes). -/
def mcsvreSfoCallsPerAgent {m : ℕ} (n T : ℕ) (ω : Fin T → StepSample m n) : ℕ :=
  n + ∑ t : Fin T, (1 + if (ω t).2 then n else 0)

/-- Definitional unfolding of `mcsvreSfoCallsPerAgent`. -/
theorem mcsvreSfoCallsPerAgent_def {m : ℕ} (n T : ℕ) (ω : Fin T → StepSample m n) :
    mcsvreSfoCallsPerAgent n T ω = n + ∑ t : Fin T, (1 + if (ω t).2 then n else 0) := by rfl

/-- Expected number of SFO calls per agent after `T` iterations of MC-SVRE is
`n + T * (1 + n * p)`. -/
theorem integral_mcsvreSfoCallsPerAgent (m n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (T : ℕ) :
    ∫ ω, (mcsvreSfoCallsPerAgent n T ω : ℝ) ∂(mcsvreRunMeasure m n hn p hp0 hp1 T) =
      (n : ℝ) + (T : ℝ) * (1 + (n : ℝ) * p) := by
  induction T with
  | zero =>
    rw [integral_mcsvreRunMeasure_zero, mcsvreSfoCallsPerAgent_def]
    simp
  | succ T ih =>
    rw [integral_mcsvreRunMeasure_succ]
    have hstep : ∀ (hist : Fin T → StepSample m n) (ξ : StepSample m n),
        (mcsvreSfoCallsPerAgent n (T + 1) (Fin.snoc hist ξ) : ℝ) =
          (mcsvreSfoCallsPerAgent n T hist : ℝ) +
            ((1 : ℝ) + if ξ.2 then (n : ℝ) else 0) := by
      intro hist ξ
      simp only [mcsvreSfoCallsPerAgent_def, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last]
      split_ifs <;> push_cast <;> ring
    have hinner : ∀ hist : Fin T → StepSample m n,
        (∫ ξ : StepSample m n,
            (mcsvreSfoCallsPerAgent n (T + 1) (Fin.snoc hist ξ) : ℝ)
            ∂(mcsvreStepMeasure m n hn p hp0 hp1)) =
          (mcsvreSfoCallsPerAgent n T hist : ℝ) + (1 + (n : ℝ) * p) := by
      intro hist
      simp_rw [hstep hist]
      rw [integral_add (integrable_mcsvreStepMeasure m n hn p hp0 hp1 _)
          (integrable_mcsvreStepMeasure m n hn p hp0 hp1 _),
        integral_mcsvreStepMeasure_const,
        integral_mcsvreStepMeasure_of_snd m n hn p hp0 hp1
          (fun b ↦ (1 : ℝ) + if b then (n : ℝ) else 0)]
      simp only [ite_true, Bool.false_eq_true, ite_false, smul_eq_mul]
      ring
    simp_rw [hinner]
    rw [integral_add (integrable_mcsvreRunMeasure m n hn p hp0 hp1 T _)
        (integrable_mcsvreRunMeasure m n hn p hp0 hp1 T _),
      ih, integral_mcsvreRunMeasure_const]
    push_cast
    ring

/-- At the paper's default refresh probability `p = (2 * n)⁻¹`, the expected SFO calls per agent
after `T` iterations equals `n + (3 / 2) * T`. -/
theorem integral_mcsvreSfoCallsPerAgent_half_inv (m n : ℕ) (hn : 0 < n) (T : ℕ) :
    let p : ℝ := (2 * (n : ℝ))⁻¹
    have hp0 : 0 ≤ p := inv_nonneg.mpr (by positivity)
    have hp1 : p ≤ 1 := by
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      exact inv_le_one_of_one_le₀ (by linarith)
    ∫ ω, (mcsvreSfoCallsPerAgent n T ω : ℝ) ∂(mcsvreRunMeasure m n hn p hp0 hp1 T) =
      (n : ℝ) + (3 / 2 : ℝ) * (T : ℝ) := by
  intro p hp0 hp1
  rw [integral_mcsvreSfoCallsPerAgent]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [p]
  field_simp [hn0]
  ring

/-- Total number of gossip communication rounds after `T` iterations of MC-SVRE:
`K₀` initial `FastMix` rounds plus `4 * K` rounds per iteration. -/
def mcsvreCommRounds (K₀ K T : ℕ) : ℕ := K₀ + 4 * K * T

/-- Definitional unfolding of `mcsvreCommRounds`. -/
theorem mcsvreCommRounds_def (K₀ K T : ℕ) :
    mcsvreCommRounds K₀ K T = K₀ + 4 * K * T := by rfl

end ComplexityQuantities

end Algorithm2

/-! ### 3. Invariants and Foundational MC-SVRE Lemmas -/

section InvariantsAndLemmas

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ}

/-- Exact gradient invariant along `mcsvreRun`: `vv_t = aggSaddleGrad gx gy vw_t`. -/
theorem mcsvreRun_vv_eq (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂)
    (t : ℕ) (ω : Fin t → StepSample m n) :
    (mcsvreRun P gx gy W p η K₀ K z₀ t ω).vv =
      aggSaddleGrad gx gy (mcsvreRun P gx gy W p η K₀ K z₀ t ω).vw := by
  cases t <;> rfl

/-- First part of `lem:stst12`: exact mean conservation `bs_t = agentMean (aggSaddleGrad vw_t)`
along `mcsvreRun` for any gossip matrix `W`. -/
theorem lem_stst12_s (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W] (p η : ℝ) (K₀ K : ℕ)
    (z₀ : ZPoint E₁ E₂) (t : ℕ) (ω : Fin t → StepSample m n) :
    Matrix.agentMean (mcsvreRun P gx gy W p η K₀ K z₀ t ω).vs =
      Matrix.agentMean (aggSaddleGrad gx gy (mcsvreRun P gx gy W p η K₀ K z₀ t ω).vw) := by
  induction t with
  | zero =>
    rw [mcsvreRun_zero, mcsvreInit_vs, mcsvreInit_vw, agentMean_fastMix]
  | succ t ih =>
    rw [mcsvreRun_succ, mcsvreStep_vs, agentMean_fastMix, agentMean_sub, agentMean_add,
      mcsvreRun_vv_eq, ih (Fin.init ω)]
    abel

/-- Pointwise midpoint mean conservation: when `agentMean st.vs = agentMean st.vv`, the midpoint
tracker mean `bs_{t+1/2}` equals `agentMean (mcsvreVHalf ... st j)`. -/
theorem mcsvreMeanSHalf_eq_agentMean_vHalf (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W] (p η : ℝ) (K : ℕ)
    {st : McsvreState E₁ E₂ m}
    (hvs : Matrix.agentMean st.vs = Matrix.agentMean st.vv) (j : Fin m → Fin n) :
    Matrix.agentMean (mcsvreSHalf P gx gy W p η K st j) =
      Matrix.agentMean (mcsvreVHalf P gx gy W p η K st j) := by
  rw [mcsvreSHalf_def, agentMean_fastMix, agentMean_sub, agentMean_add, hvs]
  abel

/-- Second part of `lem:stst12`: conditional unbiasedness of the midpoint tracker mean
`E_t[bs_{t+1/2}] = agentMean (aggSaddleGrad vz_{t+1/2})` for any state satisfying
`agentMean st.vs = agentMean st.vv`. -/
theorem lem_stst12_sHalf [CompleteSpace E₁] [CompleteSpace E₂]
    (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W]
    (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (η : ℝ) (K : ℕ)
    {st : McsvreState E₁ E₂ m}
    (hvs : Matrix.agentMean st.vs = Matrix.agentMean st.vv) :
    ∫ ξ, Matrix.agentMean (mcsvreSHalf P gx gy W p η K st ξ.1)
        ∂(mcsvreStepMeasure m n hn p hp0 hp1) =
      Matrix.agentMean (aggSaddleGrad gx gy (mcsvreZHalf P W p η K st)) := by
  simp_rw [mcsvreMeanSHalf_eq_agentMean_vHalf P gx gy W p η K hvs]
  simp_rw [Matrix.agentMean_def, Fintype.card_fin]
  rw [integral_smul, integral_mcsvreStepMeasure_sum m n hn p hp0 hp1 Finset.univ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [mcsvreVHalf_apply, aggSaddleGrad_apply]
  rw [integral_sub (integrable_mcsvreStepMeasure m n hn p hp0 hp1 _)
      (integrable_mcsvreStepMeasure m n hn p hp0 hp1 _),
    integral_add (integrable_mcsvreStepMeasure m n hn p hp0 hp1 _)
      (integrable_mcsvreStepMeasure m n hn p hp0 hp1 _),
    integral_mcsvreStepMeasure_const,
    integral_mcsvreStepMeasure_coord m n hn p hp0 hp1 i
      (fun k ↦ compSaddleGrad gx gy i k (mcsvreZHalf P W p η K st i)),
    integral_mcsvreStepMeasure_coord m n hn p hp0 hp1 i
      (fun k ↦ compSaddleGrad gx gy i k (st.vw i)),
    ← localSaddleGrad_eq_avg_compSaddleGrad, ← localSaddleGrad_eq_avg_compSaddleGrad]
  abel

/-- Specialization of `lem_stst12_sHalf` to any trajectory state `mcsvreRun ... t ω`. -/
theorem lem_stst12_sHalf_run [CompleteSpace E₁] [CompleteSpace E₂]
    (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W]
    (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (η : ℝ) (K₀ K : ℕ)
    (z₀ : ZPoint E₁ E₂) (t : ℕ) (ω : Fin t → StepSample m n) :
    let st := mcsvreRun P gx gy W p η K₀ K z₀ t ω
    ∫ ξ, Matrix.agentMean (mcsvreSHalf P gx gy W p η K st ξ.1)
        ∂(mcsvreStepMeasure m n hn p hp0 hp1) =
      Matrix.agentMean (aggSaddleGrad gx gy (mcsvreZHalf P W p η K st)) := by
  intro st
  have hvs : Matrix.agentMean st.vs = Matrix.agentMean st.vv := by
    rw [mcsvreRun_vv_eq]
    exact lem_stst12_s P gx gy W p η K₀ K z₀ t ω
  exact lem_stst12_sHalf P gx gy W hn hp0 hp1 η K hvs

private lemma norm_agentMean_aggSaddleGrad_sub_globalSaddleGrad_le (hm : 0 < m) {L : ℝ}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ} {gx : Fin m → Fin n → E₁ → E₂ → E₁}
    {gy : Fin m → Fin n → E₁ → E₂ → E₂} (hsmooth : IsComponentSmooth L f gx gy)
    (vz : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂) :
    ‖Matrix.agentMean (aggSaddleGrad gx gy vz) -
        globalSaddleGrad gx gy (Matrix.agentMean vz)‖ ≤
      (L / Real.sqrt m) * ‖vz - replicateLp (Matrix.agentMean vz)‖ := by
  have hrhs : 0 ≤ (L / Real.sqrt m) * ‖vz - replicateLp (Matrix.agentMean vz)‖ :=
    mul_nonneg (div_nonneg hsmooth.nonneg (Real.sqrt_nonneg _)) (norm_nonneg _)
  refine le_of_sq_le_sq ?_ hrhs
  have hsq := norm_agentMean_aggSaddleGrad_sub_globalSaddleGrad_sq_le hm hsmooth vz
  refine hsq.trans_eq ?_
  rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg m)]

/-- First inequality of `lem:grad-avg` (`main.tex:306-312`):
`‖bs_t - globalSaddleGrad bw_t‖ ≤ (L / √m) * ‖vw_t - 1 bw_t‖`. -/
theorem lem_grad_avg_s (hm : 0 < m) {L : ℝ}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ} {gx : Fin m → Fin n → E₁ → E₂ → E₁}
    {gy : Fin m → Fin n → E₁ → E₂ → E₂} (hsmooth : IsComponentSmooth L f gx gy)
    {st : McsvreState E₁ E₂ m}
    (hvs : Matrix.agentMean st.vs = Matrix.agentMean (aggSaddleGrad gx gy st.vw)) :
    ‖Matrix.agentMean st.vs - globalSaddleGrad gx gy (Matrix.agentMean st.vw)‖ ≤
      (L / Real.sqrt m) * ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ := by
  rw [hvs]
  exact norm_agentMean_aggSaddleGrad_sub_globalSaddleGrad_le hm hsmooth st.vw

/-- Second inequality of `lem:grad-avg` (`main.tex:306-312`):
`‖E_t[bs_{t+1/2}] - globalSaddleGrad bz_{t+1/2}‖ ≤ (L / √m) * ‖vz_{t+1/2} - 1 bz_{t+1/2}‖`. -/
theorem lem_grad_avg_sHalf [CompleteSpace E₁] [CompleteSpace E₂]
    (P : ZPoint E₁ E₂ → ZPoint E₁ E₂) (hm : 0 < m) (hn : 0 < n) {L : ℝ}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ} {gx : Fin m → Fin n → E₁ → E₂ → E₁}
    {gy : Fin m → Fin n → E₁ → E₂ → E₂} (hsmooth : IsComponentSmooth L f gx gy)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (η : ℝ) (K : ℕ)
    {st : McsvreState E₁ E₂ m}
    (hvs : Matrix.agentMean st.vs = Matrix.agentMean st.vv) :
    ‖(∫ ξ, Matrix.agentMean (mcsvreSHalf P gx gy W p η K st ξ.1)
          ∂(mcsvreStepMeasure m n hn p hp0 hp1)) -
        globalSaddleGrad gx gy (Matrix.agentMean (mcsvreZHalf P W p η K st))‖ ≤
      (L / Real.sqrt m) *
        ‖mcsvreZHalf P W p η K st -
          replicateLp (Matrix.agentMean (mcsvreZHalf P W p η K st))‖ := by
  rw [lem_stst12_sHalf P gx gy W hn hp0 hp1 η K hvs]
  exact norm_agentMean_aggSaddleGrad_sub_globalSaddleGrad_le hm hsmooth _

/-- Consensus error bound for `vz'_t = (1 - p) • vz_t + p • vw_t` (`lem:zpzw`,
`appendix.tex:115-128`). -/
theorem lem_zpzw {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (st : McsvreState E₁ E₂ m) :
    ‖mcsvreZPrime p st - replicateLp (Matrix.agentMean (mcsvreZPrime p st))‖ ≤
      (1 - p) * ‖st.vz - replicateLp (Matrix.agentMean st.vz)‖ +
        p * ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ := by
  simpa only [mcsvreZPrime_def, sub_sub_cancel] using
    norm_convexCombo_sub_replicateLp_agentMean_le (sub_nonneg.mpr hp1) (sub_le_self 1 hp0)
      st.vz st.vw

/-- General single-step expectation identity for any observable `φ` of the updated reference
iterate `vw_{t+1}`: `E_t[φ(vw_{t+1})] = p • E_t[φ(vz_{t+1})] + (1 - p) • φ(vw_t)`. -/
theorem integral_mcsvreStep_vw {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m)
    (φ : (PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂) → F) :
    ∫ ξ, φ (mcsvreStep P gx gy W p η K st ξ).vw ∂(mcsvreStepMeasure m n hn p hp0 hp1) =
      p • (∫ ξ, φ (mcsvreZNext P gx gy W p η K st ξ.1)
            ∂(mcsvreStepMeasure m n hn p hp0 hp1)) +
        (1 - p) • φ st.vw := by
  have hnm : (n : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hn.ne')
  rw [integral_mcsvreStepMeasure,
    integral_mcsvreStepMeasure_of_fst m n hn p hp0 hp1
      (fun j ↦ φ (mcsvreZNext P gx gy W p η K st j))]
  simp only [mcsvreStep_vw, ite_true, Bool.false_eq_true, ite_false]
  rw [Finset.sum_add_distrib, smul_add, ← Finset.smul_sum, smul_comm, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, smul_smul, smul_smul, inv_mul_cancel₀ hnm, one_smul]

/-- First identity of `lem:errw1` (`appendix.tex:390-413`):
`E_t[‖vw_{t+1} - 1 bw_{t+1}‖] = p * E_t[‖vz_{t+1} - 1 bz_{t+1}‖] + (1 - p) * ‖vw_t - 1 bw_t‖`. -/
theorem lem_errw1_norm (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m) :
    ∫ ξ, ‖(mcsvreStep P gx gy W p η K st ξ).vw -
          replicateLp (Matrix.agentMean (mcsvreStep P gx gy W p η K st ξ).vw)‖
        ∂(mcsvreStepMeasure m n hn p hp0 hp1) =
      p * (∫ ξ, ‖mcsvreZNext P gx gy W p η K st ξ.1 -
            replicateLp (Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1))‖
          ∂(mcsvreStepMeasure m n hn p hp0 hp1)) +
        (1 - p) * ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ :=
  integral_mcsvreStep_vw P gx gy W hn hp0 hp1 η K st
    (fun u ↦ ‖u - replicateLp (Matrix.agentMean u)‖)

/-- Second identity of `lem:errw1` (`appendix.tex:390-413`):
`E_t[‖vw_{t+1} - 1 bw_{t+1}‖^2] = p * E_t[‖vz_{t+1} - 1 bz_{t+1}‖^2] + (1 - p) * ‖vw_t - 1 bw_t‖^2`.
-/
theorem lem_errw1_sq (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m) :
    ∫ ξ, ‖(mcsvreStep P gx gy W p η K st ξ).vw -
          replicateLp (Matrix.agentMean (mcsvreStep P gx gy W p η K st ξ).vw)‖ ^ 2
        ∂(mcsvreStepMeasure m n hn p hp0 hp1) =
      p * (∫ ξ, ‖mcsvreZNext P gx gy W p η K st ξ.1 -
            replicateLp (Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1))‖ ^ 2
          ∂(mcsvreStepMeasure m n hn p hp0 hp1)) +
        (1 - p) * ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ ^ 2 :=
  integral_mcsvreStep_vw P gx gy W hn hp0 hp1 η K st
    (fun u ↦ ‖u - replicateLp (Matrix.agentMean u)‖ ^ 2)

/-- Reference-point mean distance recursion (`eq:2-2`, `appendix.tex:251-258`):
`E_t[‖bw_{t+1} - zStar‖^2] = p * E_t[‖bz_{t+1} - zStar‖^2] + (1 - p) * ‖bw_t - zStar‖^2`. -/
theorem mcsvre_step_w_dist_sq (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m) (zStar : ZPoint E₁ E₂) :
    ∫ ξ, ‖Matrix.agentMean (mcsvreStep P gx gy W p η K st ξ).vw - zStar‖ ^ 2
        ∂(mcsvreStepMeasure m n hn p hp0 hp1) =
      p * (∫ ξ, ‖Matrix.agentMean (mcsvreZNext P gx gy W p η K st ξ.1) - zStar‖ ^ 2
          ∂(mcsvreStepMeasure m n hn p hp0 hp1)) +
        (1 - p) * ‖Matrix.agentMean st.vw - zStar‖ ^ 2 :=
  integral_mcsvreStep_vw P gx gy W hn hp0 hp1 η K st
    (fun u ↦ ‖Matrix.agentMean u - zStar‖ ^ 2)

/-- Pointwise midpoint-tracker difference bound (`appendix.tex:203-218`): for every component
sample tuple `j : Fin m → Fin n` and every state `st` with `st.vv = aggSaddleGrad gx gy st.vw`,
`‖bs_{t+1/2} - bs_t‖^2 ≤ 3 * L^2 * ‖bz_{t+1/2} - bw_t‖^2 +
(3 * L^2 / m) * (‖vz_{t+1/2} - 1 bz_{t+1/2}‖^2 + ‖vw_t - 1 bw_t‖^2)`. -/
theorem mcsvre_step_sHalf_sub_s_sq_le (P : ZPoint E₁ E₂ → ZPoint E₁ E₂) {L : ℝ}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ} {gx : Fin m → Fin n → E₁ → E₂ → E₁}
    {gy : Fin m → Fin n → E₁ → E₂ → E₂} (hsmooth : IsComponentSmooth L f gx gy)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W]
    (p η : ℝ) (K : ℕ) {st : McsvreState E₁ E₂ m}
    (hvv : st.vv = aggSaddleGrad gx gy st.vw) (j : Fin m → Fin n) :
    ‖Matrix.agentMean (mcsvreSHalf P gx gy W p η K st j) - Matrix.agentMean st.vs‖ ^ 2 ≤
      3 * L ^ 2 *
          ‖Matrix.agentMean (mcsvreZHalf P W p η K st) - Matrix.agentMean st.vw‖ ^ 2 +
        3 * L ^ 2 / (m : ℝ) *
          (‖mcsvreZHalf P W p η K st -
              replicateLp (Matrix.agentMean (mcsvreZHalf P W p η K st))‖ ^ 2 +
            ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ ^ 2) := by
  let vz_half := mcsvreZHalf P W p η K st
  have hdiff : Matrix.agentMean (mcsvreSHalf P gx gy W p η K st j) - Matrix.agentMean st.vs =
      (m : ℝ)⁻¹ • ∑ i : Fin m,
        (compSaddleGrad gx gy i (j i) (vz_half i) - compSaddleGrad gx gy i (j i) (st.vw i)) := by
    rw [mcsvreSHalf_def, agentMean_fastMix, agentMean_sub, agentMean_add,
      add_sub_assoc, add_sub_cancel_left, Matrix.agentMean_def, Matrix.agentMean_def,
      Fintype.card_fin, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mcsvreVHalf_apply, hvv, aggSaddleGrad_apply, vz_half]
    abel
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [hdiff]
    simp only [Nat.cast_zero, inv_zero, div_zero, zero_smul, norm_zero, zero_pow two_ne_zero]
    positivity
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hsplit : vz_half - st.vw =
        (vz_half - replicateLp (Matrix.agentMean vz_half)) +
          replicateLp (Matrix.agentMean vz_half - Matrix.agentMean st.vw) +
          (replicateLp (Matrix.agentMean st.vw) - st.vw) := by
      rw [replicateLp_sub]
      abel
    have hnorm_split : ‖vz_half - st.vw‖ ^ 2 ≤
        3 * (‖vz_half - replicateLp (Matrix.agentMean vz_half)‖ ^ 2 +
          (m : ℝ) * ‖Matrix.agentMean vz_half - Matrix.agentMean st.vw‖ ^ 2 +
          ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ ^ 2) := by
      rw [hsplit]
      refine (norm_add_three_sq_le _ _ _).trans_eq ?_
      rw [norm_replicateLp, Fintype.card_fin, mul_pow, Real.sq_sqrt hm_pos.le,
        norm_sub_rev (replicateLp (Matrix.agentMean st.vw)) st.vw]
    rw [hdiff]
    calc ‖(m : ℝ)⁻¹ • ∑ i : Fin m,
            (compSaddleGrad gx gy i (j i) (vz_half i) -
              compSaddleGrad gx gy i (j i) (st.vw i))‖ ^ 2
        ≤ (m : ℝ)⁻¹ * ∑ i : Fin m,
            ‖compSaddleGrad gx gy i (j i) (vz_half i) -
              compSaddleGrad gx gy i (j i) (st.vw i)‖ ^ 2 := lem_norm _
      _ ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, (L * ‖vz_half i - st.vw i‖) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
            (inv_nonneg.mpr hm_pos.le)
          exact pow_le_pow_left₀ (norm_nonneg _)
            (hsmooth.compSaddleGrad_lipschitz i (j i) (vz_half i) (st.vw i)) 2
      _ = L ^ 2 / (m : ℝ) * ‖vz_half - st.vw‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          simp_rw [mul_pow, ← Finset.mul_sum, PiLp.sub_apply]
          ring
      _ ≤ L ^ 2 / (m : ℝ) * (3 * (‖vz_half - replicateLp (Matrix.agentMean vz_half)‖ ^ 2 +
            (m : ℝ) * ‖Matrix.agentMean vz_half - Matrix.agentMean st.vw‖ ^ 2 +
            ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hnorm_split (div_nonneg (sq_nonneg L) hm_pos.le)
      _ = 3 * L ^ 2 * ‖Matrix.agentMean vz_half - Matrix.agentMean st.vw‖ ^ 2 +
            3 * L ^ 2 / (m : ℝ) *
              (‖vz_half - replicateLp (Matrix.agentMean vz_half)‖ ^ 2 +
                ‖st.vw - replicateLp (Matrix.agentMean st.vw)‖ ^ 2) := by
          field_simp [hm_pos.ne']
          ring

/-- Agent mean of `mcsvreZPrime`: `bz'_t = (1 - p) • bz_t + p • bw_t`. -/
theorem agentMean_mcsvreZPrime (p : ℝ) (st : McsvreState E₁ E₂ m) :
    Matrix.agentMean (mcsvreZPrime p st) =
      (1 - p) • Matrix.agentMean st.vz + p • Matrix.agentMean st.vw := by
  rw [mcsvreZPrime_def, agentMean_add, agentMean_smul, agentMean_smul]

/-- Unconstrained (`P = id`) midpoint mean update (`eq:mean-update`):
`bz_{t+1/2} = bz'_t - η • bs_t`. -/
theorem mcsvreMeanZHalf_id (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W]
    (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m) :
    Matrix.agentMean (mcsvreZHalf id W p η K st) =
      Matrix.agentMean (mcsvreZPrime p st) - η • Matrix.agentMean st.vs := by
  have hid : (WithLp.toLp 2 fun i ↦ id (mcsvreZPrime p st i - η • st.vs i)) =
      mcsvreZPrime p st - η • st.vs := by rfl
  rw [mcsvreZHalf_def, hid, agentMean_fastMix, agentMean_sub, agentMean_smul]

/-- Unconstrained (`P = id`) full-step mean update (`eq:mean-update`):
`bz_{t+1} = bz'_t - η • bs_{t+1/2}`. -/
theorem mcsvreMeanZNext_id (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m)
    (j : Fin m → Fin n) :
    Matrix.agentMean (mcsvreZNext id gx gy W p η K st j) =
      Matrix.agentMean (mcsvreZPrime p st) -
        η • Matrix.agentMean (mcsvreSHalf id gx gy W p η K st j) := by
  have hid : (WithLp.toLp 2 fun i ↦
        id (mcsvreZPrime p st i - η • mcsvreSHalf id gx gy W p η K st j i)) =
      mcsvreZPrime p st - η • mcsvreSHalf id gx gy W p η K st j := by rfl
  rw [mcsvreZNext_def, hid, agentMean_fastMix, agentMean_sub, agentMean_smul]

/-- Express `mcsvreZHalf` under `P = projZ Z ...` via `projAgg`. -/
theorem mcsvreZHalf_projZ_eq {Z : Set (ZPoint E₁ E₂)} (hZne : Z.Nonempty)
    (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m) :
    mcsvreZHalf (projZ Z hZne hZcomp hZconv) W p η K st =
      fastMix W K (projAgg Z hZne hZcomp hZconv (mcsvreZPrime p st - η • st.vs)) := by
  rw [mcsvreZHalf_def, projAgg_def]; rfl

/-- Express `mcsvreZNext` under `P = projZ Z ...` via `projAgg`. -/
theorem mcsvreZNext_projZ_eq {Z : Set (ZPoint E₁ E₂)} (hZne : Z.Nonempty)
    (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m)
    (j : Fin m → Fin n) :
    mcsvreZNext (projZ Z hZne hZcomp hZconv) gx gy W p η K st j =
      fastMix W K (projAgg Z hZne hZcomp hZconv
        (mcsvreZPrime p st -
          η • mcsvreSHalf (projZ Z hZne hZcomp hZconv) gx gy W p η K st j)) := by
  rw [mcsvreZNext_def, projAgg_def]; rfl

/-- Constrained midpoint mean feasibility: for `P = projZ Z ...`, `bz_{t+1/2} ∈ Z`. -/
theorem mcsvreMeanZHalf_mem_projZ (hm : 0 < m) (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] {Z : Set (ZPoint E₁ E₂)} (hZne : Z.Nonempty)
    (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z) (p η : ℝ) (K : ℕ)
    (st : McsvreState E₁ E₂ m) :
    Matrix.agentMean (mcsvreZHalf (projZ Z hZne hZcomp hZconv) W p η K st) ∈ Z := by
  rw [mcsvreZHalf_projZ_eq, agentMean_fastMix]
  exact agentMean_projAgg_mem hm Z hZne hZcomp hZconv (mcsvreZPrime p st - η • st.vs)

/-- Constrained full-step mean feasibility: for `P = projZ Z ...`, `bz_{t+1} ∈ Z`. -/
theorem mcsvreMeanZNext_mem_projZ (hm : 0 < m)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W]
    {Z : Set (ZPoint E₁ E₂)} (hZne : Z.Nonempty) (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m) (j : Fin m → Fin n) :
    Matrix.agentMean (mcsvreZNext (projZ Z hZne hZcomp hZconv) gx gy W p η K st j) ∈ Z := by
  rw [mcsvreZNext_projZ_eq, agentMean_fastMix]
  exact agentMean_projAgg_mem hm Z hZne hZcomp hZconv
    (mcsvreZPrime p st - η • mcsvreSHalf (projZ Z hZne hZcomp hZconv) gx gy W p η K st j)

/-- Convexity of `Z` preserves membership of `bz'_t = (1 - p) • bz_t + p • bw_t` for `0 ≤ p ≤ 1`.
-/
theorem mcsvreMeanZPrime_mem_of_mem {Z : Set (ZPoint E₁ E₂)} (hZconv : Convex ℝ Z)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {st : McsvreState E₁ E₂ m}
    (hz : Matrix.agentMean st.vz ∈ Z) (hw : Matrix.agentMean st.vw ∈ Z) :
    Matrix.agentMean (mcsvreZPrime p st) ∈ Z := by
  rw [agentMean_mcsvreZPrime]
  exact hZconv hz hw (sub_nonneg.mpr hp1) hp0 (sub_add_cancel 1 p)

/-- Constrained feasibility of all trajectory mean iterates (`bz_t`, `bw_t`, `bz'_t`,
`bz_{t+1/2}`, `bz_{t+1}`) along `mcsvreRun (projZ Z ...)`. -/
theorem mcsvreRun_mean_mem_projZ (hm : 0 < m)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W]
    {Z : Set (ZPoint E₁ E₂)} (hZne : Z.Nonempty) (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (η : ℝ) (K₀ K : ℕ)
    {z₀ : ZPoint E₁ E₂} (hz₀ : z₀ ∈ Z) (t : ℕ) (ω : Fin t → StepSample m n) :
    let P := projZ Z hZne hZcomp hZconv
    let st := mcsvreRun P gx gy W p η K₀ K z₀ t ω
    Matrix.agentMean st.vz ∈ Z ∧
      Matrix.agentMean st.vw ∈ Z ∧
      Matrix.agentMean (mcsvreZPrime p st) ∈ Z ∧
      Matrix.agentMean (mcsvreZHalf P W p η K st) ∈ Z ∧
      ∀ j, Matrix.agentMean (mcsvreZNext P gx gy W p η K st j) ∈ Z := by
  intro P st
  have hzw : Matrix.agentMean st.vz ∈ Z ∧ Matrix.agentMean st.vw ∈ Z := by
    induction t with
    | zero =>
      let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      simp only [st, mcsvreRun_zero, mcsvreInit_vz, mcsvreInit_vw, agentMean_replicateLp]
      exact ⟨hz₀, hz₀⟩
    | succ t ih =>
      obtain ⟨_, hprev_w⟩ := ih (Fin.init ω)
      have hz_next : Matrix.agentMean
          (mcsvreZNext P gx gy W p η K (mcsvreRun P gx gy W p η K₀ K z₀ t (Fin.init ω))
            (ω (Fin.last t)).1) ∈ Z :=
        mcsvreMeanZNext_mem_projZ hm gx gy W hZne hZcomp hZconv p η K _ _
      refine ⟨?_, ?_⟩
      · simpa only [st, mcsvreRun_succ, mcsvreStep_vz] using hz_next
      · simp only [st, mcsvreRun_succ, mcsvreStep_vw]
        split_ifs
        · exact hz_next
        · exact hprev_w
  exact ⟨hzw.1, hzw.2, mcsvreMeanZPrime_mem_of_mem hZconv hp0 hp1 hzw.1 hzw.2,
    mcsvreMeanZHalf_mem_projZ hm W hZne hZcomp hZconv p η K st,
    fun j ↦ mcsvreMeanZNext_mem_projZ hm gx gy W hZne hZcomp hZconv p η K st j⟩

end InvariantsAndLemmas

/-! ### 4. Mini-Batch Trade-off (Remark 5.1, `\label{remark:trade-off}`) -/

section MinibatchTradeoff

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ}

/-- Mini-batch variance-reduced gradient estimator of Remark 5.1 (`\label{remark:trade-off}`,
`main.tex:672-674`): with mini-batch size `ℓ : ℕ` and uniform index draws
`batch : Fin m → Fin ℓ → Fin n`, agent `i` evaluates
`g_i(vw_t(i)) + ℓ⁻¹ • ∑ k, (g_{i, batch i k}(vz_{t+1/2}(i)) - g_{i, batch i k}(vw_t(i)))`. -/
noncomputable def mcsvreMinibatchVHalf (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K ℓ : ℕ) (st : McsvreState E₁ E₂ m)
    (batch : Fin m → Fin ℓ → Fin n) : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂ :=
  WithLp.toLp 2 fun i ↦
    localSaddleGrad gx gy i (st.vw i) +
      (ℓ : ℝ)⁻¹ • ∑ k : Fin ℓ,
        (compSaddleGrad gx gy i (batch i k) (mcsvreZHalf P W p η K st i) -
          compSaddleGrad gx gy i (batch i k) (st.vw i))

theorem mcsvreMinibatchVHalf_def (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K ℓ : ℕ) (st : McsvreState E₁ E₂ m)
    (batch : Fin m → Fin ℓ → Fin n) :
    mcsvreMinibatchVHalf P gx gy W p η K ℓ st batch =
      WithLp.toLp 2 fun i ↦
        localSaddleGrad gx gy i (st.vw i) +
          (ℓ : ℝ)⁻¹ • ∑ k : Fin ℓ,
            (compSaddleGrad gx gy i (batch i k) (mcsvreZHalf P W p η K st i) -
              compSaddleGrad gx gy i (batch i k) (st.vw i)) := by rfl

@[simp]
theorem mcsvreMinibatchVHalf_apply (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K ℓ : ℕ) (st : McsvreState E₁ E₂ m)
    (batch : Fin m → Fin ℓ → Fin n) (i : Fin m) :
    mcsvreMinibatchVHalf P gx gy W p η K ℓ st batch i =
      localSaddleGrad gx gy i (st.vw i) +
        (ℓ : ℝ)⁻¹ • ∑ k : Fin ℓ,
          (compSaddleGrad gx gy i (batch i k) (mcsvreZHalf P W p η K st i) -
            compSaddleGrad gx gy i (batch i k) (st.vw i)) := by rfl

/-- At unit batch size `ℓ = 1`, `mcsvreMinibatchVHalf` recovers `mcsvreVHalf`. -/
theorem mcsvreMinibatchVHalf_one_eq (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) (st : McsvreState E₁ E₂ m)
    (j : Fin m → Fin n) :
    mcsvreMinibatchVHalf P gx gy W p η K 1 st (fun i _ ↦ j i) =
      mcsvreVHalf P gx gy W p η K st j := by
  ext i
  simp [mcsvreMinibatchVHalf_apply, mcsvreVHalf_apply, add_sub_assoc]

/-- Conditional unbiasedness of the mini-batch VR estimator (`remark:trade-off`): for `0 < n` and
`0 < ℓ`, the uniform average of `mcsvreMinibatchVHalf ... i` over `b : Fin ℓ → Fin n` equals
`localSaddleGrad gx gy i (mcsvreZHalf P W p η K st i)`. -/
theorem mcsvreMinibatchVHalf_unbiased (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) {ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ)
    (st : McsvreState E₁ E₂ m) (i : Fin m) :
    ((n : ℝ) ^ ℓ)⁻¹ • ∑ b : Fin ℓ → Fin n,
        (localSaddleGrad gx gy i (st.vw i) +
          (ℓ : ℝ)⁻¹ • ∑ k : Fin ℓ,
            (compSaddleGrad gx gy i (b k) (mcsvreZHalf P W p η K st i) -
              compSaddleGrad gx gy i (b k) (st.vw i))) =
      localSaddleGrad gx gy i (mcsvreZHalf P W p η K st i) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  have hpow0 : (n : ℝ) ^ ℓ ≠ 0 := pow_ne_zero ℓ hn0
  have hcoord : ∀ (k : Fin ℓ) (G : Fin n → ZPoint E₁ E₂),
      ∑ b : Fin ℓ → Fin n, G (b k) = ((n : ℝ) ^ (ℓ - 1)) • ∑ j : Fin n, G j := fun k G ↦ by
    let e := Equiv.piSplitAt k (fun _ : Fin ℓ ↦ Fin n)
    have he : ∑ b : Fin ℓ → Fin n, G (b k) =
        ∑ q : Fin n × ({r : Fin ℓ // r ≠ k} → Fin n), G q.1 :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [he, Fintype.sum_prod_type]
    have hc : Fintype.card {r : Fin ℓ // r ≠ k} = ℓ - 1 := by simp [Fintype.card_subtype_compl]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, hc, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, ← Finset.smul_sum]
  have hpow_split : (n : ℝ) ^ ℓ = (n : ℝ) * (n : ℝ) ^ (ℓ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt hℓ), pow_succ, mul_comm]
  have hpow_m1 : (n : ℝ) ^ (ℓ - 1) ≠ 0 := pow_ne_zero (ℓ - 1) hn0
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, smul_add,
    smul_smul, inv_mul_cancel₀ hpow0, one_smul, ← Finset.smul_sum, smul_comm ((n : ℝ) ^ ℓ)⁻¹,
    Finset.sum_comm]
  have hk_avg : ∀ k : Fin ℓ,
      ((n : ℝ) ^ ℓ)⁻¹ • ∑ b : Fin ℓ → Fin n,
        (compSaddleGrad gx gy i (b k) (mcsvreZHalf P W p η K st i) -
          compSaddleGrad gx gy i (b k) (st.vw i)) =
      localSaddleGrad gx gy i (mcsvreZHalf P W p η K st i) -
        localSaddleGrad gx gy i (st.vw i) := fun k ↦ by
    rw [hcoord k (fun j ↦ compSaddleGrad gx gy i j (mcsvreZHalf P W p η K st i) -
        compSaddleGrad gx gy i j (st.vw i)),
      smul_smul, hpow_split, mul_inv, mul_assoc, inv_mul_cancel₀ hpow_m1, mul_one,
      Finset.sum_sub_distrib, smul_sub, ← localSaddleGrad_eq_avg_compSaddleGrad,
      ← localSaddleGrad_eq_avg_compSaddleGrad]
  rw [Finset.smul_sum (r := ((n : ℝ) ^ ℓ)⁻¹)]
  simp_rw [hk_avg]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hℓ0, one_smul, add_sub_cancel]

/-- Mini-batch `(ℓ : ℝ)⁻¹` variance reduction (`remark:trade-off`): under `IsComponentSmooth L`,
averaging `ℓ` independent component gradient differences reduces the conditional mean-squared error
of agent `i`'s estimator by `(ℓ : ℝ)⁻¹`:
`E_b[‖mcsvreMinibatchVHalf_i - g_i(vz_{t+1/2}(i))‖^2] ≤ ℓ⁻¹ * L^2 * ‖vz_{t+1/2}(i) - vw_t(i)‖^2`.
-/
theorem mcsvreMinibatchVHalf_variance_le (P : ZPoint E₁ E₂ → ZPoint E₁ E₂) {L : ℝ}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ} {gx : Fin m → Fin n → E₁ → E₂ → E₁}
    {gy : Fin m → Fin n → E₁ → E₂ → E₂} (hsmooth : IsComponentSmooth L f gx gy)
    (W : Matrix (Fin m) (Fin m) ℝ) (p η : ℝ) (K : ℕ) {ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ)
    (st : McsvreState E₁ E₂ m) (i : Fin m) :
    let z := mcsvreZHalf P W p η K st i
    let w := st.vw i
    ((n : ℝ) ^ ℓ)⁻¹ * ∑ b : Fin ℓ → Fin n,
        ‖(localSaddleGrad gx gy i w +
            (ℓ : ℝ)⁻¹ • ∑ k : Fin ℓ,
              (compSaddleGrad gx gy i (b k) z - compSaddleGrad gx gy i (b k) w)) -
          localSaddleGrad gx gy i z‖ ^ 2 ≤
      (ℓ : ℝ)⁻¹ * L ^ 2 * ‖z - w‖ ^ 2 := by
  intro z w
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  let δ : Fin n → ZPoint E₁ E₂ := fun j ↦ compSaddleGrad gx gy i j z - compSaddleGrad gx gy i j w
  let μ : ZPoint E₁ E₂ := localSaddleGrad gx gy i z - localSaddleGrad gx gy i w
  have hμ_avg : (n : ℝ)⁻¹ • ∑ j : Fin n, δ j = μ := by
    simp only [δ, μ, Finset.sum_sub_distrib, smul_sub, ← localSaddleGrad_eq_avg_compSaddleGrad]
  have hsum_zero : ∑ j : Fin n, (δ j - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, ← hμ_avg, smul_smul,
      mul_inv_cancel₀ hn_pos.ne', one_smul, sub_self]
  let X : Fin ℓ → (Fin ℓ → Fin n) → ZPoint E₁ E₂ := fun k b ↦ δ (b k) - μ
  have herr_eq : ∀ b : Fin ℓ → Fin n,
      (localSaddleGrad gx gy i w + (ℓ : ℝ)⁻¹ • ∑ k : Fin ℓ, δ (b k)) -
        localSaddleGrad gx gy i z =
      (ℓ : ℝ)⁻¹ • ∑ k : Fin ℓ, X k b := fun b ↦ by
    simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hℓ_pos.ne', one_smul, μ]
    abel
  -- Pairwise orthogonality over `b : Fin ℓ → Fin n` by Finset induction on `s ⊆ Finset.univ`
  have horth : ∀ s : Finset (Fin ℓ),
      ∑ b : Fin ℓ → Fin n, ‖∑ k ∈ s, X k b‖ ^ 2 =
        ∑ k ∈ s, ∑ b : Fin ℓ → Fin n, ‖X k b‖ ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k₀ s hk₀ ih =>
      simp_rw [Finset.sum_insert hk₀, norm_add_sq_real]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ih]
      have hcross : ∑ b : Fin ℓ → Fin n, 2 * ⟪X k₀ b, ∑ k ∈ s, X k b⟫_ℝ = 0 := by
        rw [← Finset.mul_sum, mul_eq_zero]; right
        let e := Equiv.piSplitAt k₀ (fun _ : Fin ℓ ↦ Fin n)
        have he : (∑ b : Fin ℓ → Fin n, ⟪X k₀ b, ∑ k ∈ s, X k b⟫_ℝ) =
            ∑ q : Fin n × ({r : Fin ℓ // r ≠ k₀} → Fin n),
              ⟪δ q.1 - μ, ∑ k ∈ s, X k (e.symm q)⟫_ℝ := by
          refine Fintype.sum_equiv e _ _ fun b ↦ ?_
          have h1 : (e.symm (e b)) k₀ = (e b).1 := by simp [e]
          rw [e.symm_apply_apply]
          rfl
        rw [he, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_eq_zero fun q_rest _ ↦ ?_
        have hindep' : ∀ j : Fin n,
            (∑ k ∈ s, X k (e.symm (j, q_rest))) =
              ∑ k ∈ s, X k (e.symm (⟨0, hn⟩, q_rest)) := fun j ↦ by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hne : k ≠ k₀ := fun h ↦ hk₀ (h ▸ hk)
          simp [X, e, hne]
        simp_rw [hindep', ← sum_inner, hsum_zero, inner_zero_left]
      linarith
  -- Single-draw variance bound `((n : ℝ)^ℓ)⁻¹ * ∑ b, ‖X k b‖^2 ≤ L^2 * ‖z - w‖^2`
  have hsingle : ∀ k : Fin ℓ,
      ((n : ℝ) ^ ℓ)⁻¹ * ∑ b : Fin ℓ → Fin n, ‖X k b‖ ^ 2 ≤ L ^ 2 * ‖z - w‖ ^ 2 := fun k ↦ by
    let e := Equiv.piSplitAt k (fun _ : Fin ℓ ↦ Fin n)
    have he : ∑ b : Fin ℓ → Fin n, ‖X k b‖ ^ 2 =
        ((n : ℝ) ^ (ℓ - 1)) * ∑ j : Fin n, ‖δ j - μ‖ ^ 2 := by
      have h1 : ∑ b : Fin ℓ → Fin n, ‖X k b‖ ^ 2 =
          ∑ q : Fin n × ({r : Fin ℓ // r ≠ k} → Fin n), ‖δ q.1 - μ‖ ^ 2 :=
        Fintype.sum_equiv e _ _ fun _ ↦ rfl
      have hc : Fintype.card {r : Fin ℓ // r ≠ k} = ℓ - 1 := by simp [Fintype.card_subtype_compl]
      rw [h1, Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, hc, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      rw [← Finset.mul_sum]
    have hpow_split : (n : ℝ) ^ ℓ = (n : ℝ) * (n : ℝ) ^ (ℓ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt hℓ), pow_succ, mul_comm]
    have hpow_m1 : (n : ℝ) ^ (ℓ - 1) ≠ 0 := pow_ne_zero (ℓ - 1) hn_pos.ne'
    have havg_eq : ((n : ℝ) ^ ℓ)⁻¹ * ∑ b : Fin ℓ → Fin n, ‖X k b‖ ^ 2 =
        (n : ℝ)⁻¹ * ∑ j : Fin n, ‖δ j - μ‖ ^ 2 := by
      rw [he, hpow_split]; field_simp [hn_pos.ne', hpow_m1]
    rw [havg_eq]
    have hvar_le : ∑ j : Fin n, ‖δ j - μ‖ ^ 2 ≤ ∑ j : Fin n, ‖δ j‖ ^ 2 := by
      have hid : ∀ j : Fin n, ‖δ j‖ ^ 2 =
          ‖δ j - μ‖ ^ 2 + ‖μ‖ ^ 2 + 2 * ⟪δ j - μ, μ⟫_ℝ := fun j ↦ by
        have hsp : δ j = (δ j - μ) + μ := by abel
        conv_lhs => rw [hsp]
        rw [norm_add_sq_real]; ring
      have hsum_id := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ ↦ hid j
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner,
        hsum_zero, inner_zero_left, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum_id
      have hμ_nn : 0 ≤ (n : ℝ) * ‖μ‖ ^ 2 := by positivity
      linarith
    have hlip_sum : ∑ j : Fin n, ‖δ j‖ ^ 2 ≤ (n : ℝ) * (L ^ 2 * ‖z - w‖ ^ 2) := by
      calc ∑ j : Fin n, ‖δ j‖ ^ 2
          ≤ ∑ _j : Fin n, (L * ‖z - w‖) ^ 2 := Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hsmooth.compSaddleGrad_lipschitz i j z w) 2
        _ = (n : ℝ) * (L ^ 2 * ‖z - w‖ ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc (n : ℝ)⁻¹ * ∑ j : Fin n, ‖δ j - μ‖ ^ 2
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (L ^ 2 * ‖z - w‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hvar_le.trans hlip_sum) (inv_nonneg.mpr hn_pos.le)
      _ = L ^ 2 * ‖z - w‖ ^ 2 := inv_mul_cancel_left₀ hn_pos.ne' _
  change ((n : ℝ) ^ ℓ)⁻¹ * ∑ b : Fin ℓ → Fin n,
      ‖(localSaddleGrad gx gy i w + (ℓ : ℝ)⁻¹ • ∑ k : Fin ℓ, δ (b k)) -
        localSaddleGrad gx gy i z‖ ^ 2 ≤
    (ℓ : ℝ)⁻¹ * L ^ 2 * ‖z - w‖ ^ 2
  simp_rw [herr_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hℓ_pos.le), mul_pow]
  rw [← Finset.mul_sum, horth Finset.univ]
  calc ((n : ℝ) ^ ℓ)⁻¹ * ((ℓ : ℝ)⁻¹ ^ 2 * ∑ k : Fin ℓ, ∑ b : Fin ℓ → Fin n, ‖X k b‖ ^ 2)
      = (ℓ : ℝ)⁻¹ ^ 2 * ∑ k : Fin ℓ, (((n : ℝ) ^ ℓ)⁻¹ * ∑ b : Fin ℓ → Fin n, ‖X k b‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (ℓ : ℝ)⁻¹ ^ 2 * ∑ _k : Fin ℓ, (L ^ 2 * ‖z - w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hsingle k) (sq_nonneg _)
    _ = (ℓ : ℝ)⁻¹ * L ^ 2 * ‖z - w‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hℓ_pos.ne']

/-- Expected SFO cost per agent per step under Remark 5.1's scaled refresh probability
`p = ℓ / (2 * n)` (`main.tex:675`): `ℓ + n * p = (3 / 2) * ℓ`. -/
theorem mcsvreMinibatchRefreshProb_sfo (hn : 0 < n) (ℓ : ℕ) :
    let p : ℝ := (ℓ : ℝ) / (2 * (n : ℝ))
    (ℓ : ℝ) + (n : ℝ) * p = (3 / 2 : ℝ) * (ℓ : ℝ) := by
  intro p
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [p]
  field_simp [hn0]
  ring

end MinibatchTradeoff

end Papers.arxiv_2202_00509
