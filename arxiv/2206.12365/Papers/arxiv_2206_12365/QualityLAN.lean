module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Pearce, Elena A. Erosheva, "On the
   validity of bootstrap uncertainty estimates in the Mallows-Binomial model", arXiv:2206.12365,
   https://arxiv.org/abs/2206.12365. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2206_12365.Consistency

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Independence.InfinitePi

/-!
# Coordinate-Wise Local Asymptotic Normality of the Mallows--Binomial Quality MLE

Formalizes Section 3.1 of Pearce and Erosheva (2022), *On the validity of bootstrap uncertainty
estimates in the Mallows-Binomial model*, `arXiv:2206.12365`, under standard Lean axioms.

## Main declarations

- `hasDerivAt_fixedOrderLogLikCriterion_update`, `hasDerivAt_logLikCriterion_update`,
  `logLikCriterion_deriv_eq_zero_iff`: local differentiability of $f_{(X,\Pi)_I}(p, \theta)$ along
  each quality coordinate $p_j$ on the constant-consensus open ball and score equation.
- `logLikCriterion_update_le_avgRating_div`, `logLikCriterion_update_lt_avgRating_div`,
  `eq_avgRating_div_of_isEmpiricalMaximizerOn_logLikCriterion`,
  `ae_eventually_canonicalMLE_fst_eq_avgRating_div`: exact reduction $\hat{p}_j = \bar{x}_j / M$
  on constant-order regions and almost-sure eventual equality for `canonicalMLE`.
- `integral_rating_mallowsBinomialMeasure`, `variance_rating_mallowsBinomialMeasure`,
  `tendstoInDistribution_avgRating_div`, `tendstoInDistribution_canonicalMLE_fst`: Binomial moments
  and coordinate-wise local asymptotic normality $\sqrt{I}(\hat{p}_j - p_{0j}) \xrightarrow{d}
  \mathcal{N}(0, p_{0j}(1 - p_{0j}) / M)$.
- `qualityLAN_fin3_witness`: intended-domain non-vacuity witness on `Fin 3`.

## Source correspondence

- `ms.tex`, §3.1: partial derivative of `logLikCriterion` along
  $p_j$, local constancy of $\pi_p$, exact Binomial MLE $\hat{p}_j = \bar{x}_j / M$, and central
  limit theorem for $\sqrt{I}(\hat{p}_j - p_{0j})$.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_12365

/-! ### 1. Local Derivative of the Log-Likelihood Criterion Along Quality Coordinates -/

section QualityDerivative

private lemma hasDerivAt_binomialLogTerm {M : ℕ} (xbar : ℝ) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ xbar * Real.log t + ((M : ℝ) - xbar) * Real.log (1 - t))
      (xbar / u - ((M : ℝ) - xbar) / (1 - u)) u := by
  have hlog1 : HasDerivAt (fun t : ℝ ↦ Real.log t) u⁻¹ u := Real.hasDerivAt_log hu.1.ne'
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
  have hlog2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - u)) u :=
    HasDerivAt.log hsub (sub_pos.mpr hu.2).ne'
  refine ((hlog1.const_mul xbar).add (hlog2.const_mul ((M : ℝ) - xbar))).congr_deriv ?_
  ring

/-- Partial derivative of the fixed-order log-likelihood criterion along coordinate `j`. -/
theorem hasDerivAt_fixedOrderLogLikCriterion_update {J : ℕ} (M : ℕ)
    (s : ℕ → MallowsBinomialSample J) (I : ℕ) (σ : Equiv.Perm (Fin J))
    {p : Fin J → ℝ} {j : Fin J} (hpj : p j ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ fixedOrderLogLikCriterion M s I σ (Function.update p j t) θ)
      (avgRating s I j / p j - ((M : ℝ) - avgRating s I j) / (1 - p j)) (p j) := by
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ k : Fin J,
      (avgRating s I k * Real.log (Function.update p j t k) +
        ((M : ℝ) - avgRating s I k) * Real.log (1 - Function.update p j t k)))
      (avgRating s I j / p j - ((M : ℝ) - avgRating s I j) / (1 - p j)) (p j) := by
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin J)),
        HasDerivAt (fun t : ℝ ↦ avgRating s I k * Real.log (Function.update p j t k) +
          ((M : ℝ) - avgRating s I k) * Real.log (1 - Function.update p j t k))
          (if k = j then avgRating s I j / p j - ((M : ℝ) - avgRating s I j) / (1 - p j) else 0)
          (p j) := by
      intro k _
      by_cases hkj : k = j
      · subst hkj
        simpa only [Function.update_self, ↓reduceIte] using
          hasDerivAt_binomialLogTerm (M := M) (avgRating s I k) hpj
      · simp only [Function.update_of_ne hkj, hkj, ↓reduceIte]
        exact hasDerivAt_const (p j) _
    refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
    rw [Finset.sum_ite_eq' Finset.univ j]
    simp
  have hconst : HasDerivAt (fun _ : ℝ ↦ -θ * avgKendallDist s I σ - Real.log (mallowsPsi J θ))
      0 (p j) := hasDerivAt_const (p j) _
  simpa only [fixedOrderLogLikCriterion_def, zero_add] using HasDerivAt.fun_add hconst hsum

/-- Partial derivative of `logLikCriterion` along coordinate `j` whenever `consensusRanking` is
locally constant around `p` along perturbations in coordinate `j`. -/
theorem hasDerivAt_logLikCriterion_update_of_eventuallyEq {J : ℕ} (M : ℕ)
    (s : ℕ → MallowsBinomialSample J) (I : ℕ) {p : Fin J → ℝ} {j : Fin J}
    (hpj : p j ∈ Set.Ioo (0 : ℝ) 1)
    (hcons : ∀ᶠ t in 𝓝 (p j), consensusRanking (Function.update p j t) = consensusRanking p)
    (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ logLikCriterion M s I (Function.update p j t) θ)
      (avgRating s I j / p j - ((M : ℝ) - avgRating s I j) / (1 - p j)) (p j) := by
  refine (hasDerivAt_fixedOrderLogLikCriterion_update M s I (consensusRanking p) hpj
    θ).congr_of_eventuallyEq ?_
  filter_upwards [hcons] with t ht
  rw [logLikCriterion_def, ht]

/-- Partial derivative of `logLikCriterion` along coordinate `j` at any tie-free interior quality
vector `p ∈ (0, 1)^J`. -/
theorem hasDerivAt_logLikCriterion_update {J : ℕ} (M : ℕ)
    (s : ℕ → MallowsBinomialSample J) (I : ℕ) {p : Fin J → ℝ}
    (hp : ∀ k, p k ∈ Set.Ioo (0 : ℝ) 1) (hp_pw : Pairwise fun k l ↦ p k ≠ p l)
    (j : Fin J) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ logLikCriterion M s I (Function.update p j t) θ)
      (avgRating s I j / p j - ((M : ℝ) - avgRating s I j) / (1 - p j)) (p j) := by
  obtain ⟨ε, hε_pos, hball⟩ := exists_ball_consensusRanking_eq hp_pw
  refine hasDerivAt_logLikCriterion_update_of_eventuallyEq M s I (hp j) ?_ θ
  filter_upwards [Metric.ball_mem_nhds (p j) hε_pos] with t ht
  have hupd_ball : Function.update p j t ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
    intro k
    by_cases hkj : k = j
    · subst hkj; simpa using ht
    · simpa [Function.update_of_ne hkj] using hε_pos
  exact (hball _ hupd_ball).1

/-- Score equation characterization: the partial derivative along $p_j$ vanishes if and only if
$p_j = \bar{x}_j / M$. -/
theorem logLikCriterion_deriv_eq_zero_iff {M : ℕ} (hM : 1 ≤ M) (xbar : ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    xbar / u - ((M : ℝ) - xbar) / (1 - u) = 0 ↔ u = xbar / (M : ℝ) := by
  have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  have hu0 : u ≠ 0 := hu.1.ne'
  have hu1 : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
  constructor
  · intro h
    have hmul : xbar * (1 - u) - ((M : ℝ) - xbar) * u = 0 := by
      have h' := congrArg (· * (u * (1 - u))) h
      rw [sub_mul, ← mul_assoc, div_mul_cancel₀ _ hu0, mul_comm u (1 - u), ← mul_assoc,
        div_mul_cancel₀ _ hu1, zero_mul] at h'
      linarith
    have huM : u * (M : ℝ) = xbar := by linarith
    exact eq_div_of_mul_eq hM_ne huM
  · intro h
    subst h
    have hxbar : xbar ≠ 0 := fun h0 ↦ hu0 (by simp [h0])
    have hMxbar : (M : ℝ) - xbar ≠ 0 := fun h0 ↦ hu1 (by
      have heq : xbar = (M : ℝ) := by linarith
      rw [heq, div_self hM_ne, sub_self])
    field_simp [hM_ne, hxbar, hMxbar]
    ring

end QualityDerivative

/-! ### 2. Binomial MLE Characterization on Constant-Order Regions -/

section QualityMLECharacterization

private lemma binomialLogTerm_le_of_div {M : ℕ} (hM : 1 ≤ M) {xbar t : ℝ}
    (hq : xbar / (M : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    xbar * Real.log t + ((M : ℝ) - xbar) * Real.log (1 - t) ≤
      xbar * Real.log (xbar / (M : ℝ)) +
        ((M : ℝ) - xbar) * Real.log (1 - xbar / (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let q₀ : ℝ := xbar / (M : ℝ)
  have h1 := Real.log_le_sub_one_of_pos (div_pos ht.1 hq.1)
  have h2 := Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr ht.2) (sub_pos.mpr hq.2))
  rw [Real.log_div ht.1.ne' hq.1.ne'] at h1
  rw [Real.log_div (sub_pos.mpr ht.2).ne' (sub_pos.mpr hq.2).ne'] at h2
  have hm1 : q₀ * (Real.log t - Real.log q₀) ≤ t - q₀ :=
    (mul_le_mul_of_nonneg_left h1 hq.1.le).trans_eq
      (by rw [mul_sub, mul_div_cancel₀ _ hq.1.ne', mul_one])
  have hm2 : (1 - q₀) * (Real.log (1 - t) - Real.log (1 - q₀)) ≤ (1 - t) - (1 - q₀) :=
    (mul_le_mul_of_nonneg_left h2 (sub_pos.mpr hq.2).le).trans_eq
      (by rw [mul_sub, mul_div_cancel₀ _ (sub_pos.mpr hq.2).ne', mul_one])
  have hscaled := mul_le_mul_of_nonneg_left (show q₀ * (Real.log t - Real.log q₀) +
    (1 - q₀) * (Real.log (1 - t) - Real.log (1 - q₀)) ≤ 0 by linarith) hM_pos.le
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hid : (M : ℝ) * (q₀ * (Real.log t - Real.log q₀) +
      (1 - q₀) * (Real.log (1 - t) - Real.log (1 - q₀))) =
    (xbar * Real.log t + ((M : ℝ) - xbar) * Real.log (1 - t)) -
      (xbar * Real.log q₀ + ((M : ℝ) - xbar) * Real.log (1 - q₀)) := by
    simp only [q₀]; field_simp [hM_ne]; ring
  linarith

private lemma binomialLogTerm_lt_of_div {M : ℕ} (hM : 1 ≤ M) {xbar t : ℝ}
    (hq : xbar / (M : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hne : t ≠ xbar / (M : ℝ)) :
    xbar * Real.log t + ((M : ℝ) - xbar) * Real.log (1 - t) <
      xbar * Real.log (xbar / (M : ℝ)) +
        ((M : ℝ) - xbar) * Real.log (1 - xbar / (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let q₀ : ℝ := xbar / (M : ℝ)
  have h1 := Real.log_lt_sub_one_of_pos (div_pos ht.1 hq.1)
    fun h ↦ hne ((div_eq_one_iff_eq hq.1.ne').mp h)
  have h2 := Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr ht.2) (sub_pos.mpr hq.2))
  rw [Real.log_div ht.1.ne' hq.1.ne'] at h1
  rw [Real.log_div (sub_pos.mpr ht.2).ne' (sub_pos.mpr hq.2).ne'] at h2
  have hm1 : q₀ * (Real.log t - Real.log q₀) < t - q₀ :=
    (mul_lt_mul_of_pos_left h1 hq.1).trans_eq
      (by rw [mul_sub, mul_div_cancel₀ _ hq.1.ne', mul_one])
  have hm2 : (1 - q₀) * (Real.log (1 - t) - Real.log (1 - q₀)) ≤ (1 - t) - (1 - q₀) :=
    (mul_le_mul_of_nonneg_left h2 (sub_pos.mpr hq.2).le).trans_eq
      (by rw [mul_sub, mul_div_cancel₀ _ (sub_pos.mpr hq.2).ne', mul_one])
  have hscaled := mul_lt_mul_of_pos_left (show q₀ * (Real.log t - Real.log q₀) +
    (1 - q₀) * (Real.log (1 - t) - Real.log (1 - q₀)) < 0 by linarith) hM_pos
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hid : (M : ℝ) * (q₀ * (Real.log t - Real.log q₀) +
      (1 - q₀) * (Real.log (1 - t) - Real.log (1 - q₀))) =
    (xbar * Real.log t + ((M : ℝ) - xbar) * Real.log (1 - t)) -
      (xbar * Real.log q₀ + ((M : ℝ) - xbar) * Real.log (1 - q₀)) := by
    simp only [q₀]; field_simp [hM_ne]; ring
  linarith

/-- On any open interval `(a, b) ⊆ (0, 1)` where `consensusRanking (Function.update p j t)` is
constant, `t = avgRating s I j / M` maximizes the coordinate slice of `logLikCriterion`. -/
theorem logLikCriterion_update_le_avgRating_div {J M : ℕ} (hM : 1 ≤ M)
    (s : ℕ → MallowsBinomialSample J) (I : ℕ) (p : Fin J → ℝ) (j : Fin J) (θ : ℝ)
    {a b t : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hconst : ∀ u ∈ Set.Ioo a b, consensusRanking (Function.update p j u) = consensusRanking p)
    (havg_mem : avgRating s I j / (M : ℝ) ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b) :
    logLikCriterion M s I (Function.update p j t) θ ≤
      logLikCriterion M s I (Function.update p j (avgRating s I j / (M : ℝ))) θ := by
  let q₀ : ℝ := avgRating s I j / (M : ℝ)
  have hq₀_01 : q₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans_lt havg_mem.1, havg_mem.2.trans_le hb⟩
  have ht_01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
  rw [logLikCriterion_def, logLikCriterion_def, hconst t ht, hconst q₀ havg_mem,
    fixedOrderLogLikCriterion_def, fixedOrderLogLikCriterion_def]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
  by_cases hkj : k = j
  · subst hkj
    simpa only [Function.update_self] using binomialLogTerm_le_of_div hM hq₀_01 ht_01
  · simp only [Function.update_of_ne hkj, le_rfl]

/-- Strict unique maximization of `t ↦ logLikCriterion M s I (Function.update p j t) θ` at
`t = avgRating s I j / M` on any constant-consensus open interval `(a, b) ⊆ (0, 1)`. -/
theorem logLikCriterion_update_lt_avgRating_div {J M : ℕ} (hM : 1 ≤ M)
    (s : ℕ → MallowsBinomialSample J) (I : ℕ) (p : Fin J → ℝ) (j : Fin J) (θ : ℝ)
    {a b t : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hconst : ∀ u ∈ Set.Ioo a b, consensusRanking (Function.update p j u) = consensusRanking p)
    (havg_mem : avgRating s I j / (M : ℝ) ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b)
    (ht_ne : t ≠ avgRating s I j / (M : ℝ)) :
    logLikCriterion M s I (Function.update p j t) θ <
      logLikCriterion M s I (Function.update p j (avgRating s I j / (M : ℝ))) θ := by
  let q₀ : ℝ := avgRating s I j / (M : ℝ)
  have hq₀_01 : q₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans_lt havg_mem.1, havg_mem.2.trans_le hb⟩
  have ht_01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
  rw [logLikCriterion_def, logLikCriterion_def, hconst t ht, hconst q₀ havg_mem,
    fixedOrderLogLikCriterion_def, fixedOrderLogLikCriterion_def]
  refine add_lt_add_of_le_of_lt le_rfl (Finset.sum_lt_sum (fun k _ ↦ ?_)
    ⟨j, Finset.mem_univ j, ?_⟩)
  · by_cases hkj : k = j
    · subst hkj
      simpa only [Function.update_self] using binomialLogTerm_le_of_div hM hq₀_01 ht_01
    · simp only [Function.update_of_ne hkj, le_rfl]
  · simpa only [Function.update_self] using binomialLogTerm_lt_of_div hM hq₀_01 ht_01 ht_ne

/-- Any interior empirical maximizer `xStar` of `logLikCriterion` with pairwise distinct quality
coordinates satisfies `xStar.1 j = avgRating s I j / M`. -/
theorem eq_avgRating_div_of_isEmpiricalMaximizerOn_logLikCriterion {J M : ℕ} (hM : 1 ≤ M)
    (s : ℕ → MallowsBinomialSample J) (I : ℕ) {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    {xStar : (Fin J → ℝ) × ℝ}
    (hmax : IsEmpiricalMaximizerOn {x ∈ paramBox J a b c d | ∀ k, x.1 k ∈ Set.Ioo (0 : ℝ) 1}
      (fun x ↦ logLikCriterion M s I x.1 x.2) xStar)
    {j : Fin J} (hxStar_j : xStar.1 j ∈ Set.Ioo a b)
    (hpw : Pairwise fun k l ↦ xStar.1 k ≠ xStar.1 l) :
    xStar.1 j = avgRating s I j / (M : ℝ) := by
  have hloc : IsLocalMax (fun t : ℝ ↦ logLikCriterion M s I (Function.update xStar.1 j t) xStar.2)
      (xStar.1 j) := by
    rw [IsLocalMax, IsMaxFilter]
    filter_upwards [Ioo_mem_nhds hxStar_j.1 hxStar_j.2] with t ht
    have hmem : (Function.update xStar.1 j t, xStar.2) ∈
        {x ∈ paramBox J a b c d | ∀ k, x.1 k ∈ Set.Ioo (0 : ℝ) 1} := by
      refine ⟨mem_paramBox_iff.mpr ⟨fun k ↦ ?_, (mem_paramBox_iff.mp hmax.1.1).2⟩, fun k ↦ ?_⟩
      · by_cases hkj : k = j
        · subst hkj; simpa using ⟨ht.1.le, ht.2.le⟩
        · simpa [Function.update_of_ne hkj] using (mem_paramBox_iff.mp hmax.1.1).1 k
      · by_cases hkj : k = j
        · subst hkj; simpa using ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
        · simpa [Function.update_of_ne hkj] using hmax.1.2 k
    simpa only [Function.update_eq_self] using hmax.2 _ hmem
  have hderiv := hasDerivAt_logLikCriterion_update M s I hmax.1.2 hpw j xStar.2
  have hzero : avgRating s I j / xStar.1 j - ((M : ℝ) - avgRating s I j) / (1 - xStar.1 j) = 0 :=
    hloc.hasDerivAt_eq_zero hderiv
  exact (logLikCriterion_deriv_eq_zero_iff hM (avgRating s I j) (hmax.1.2 j)).mp hzero

/-- Almost surely for all sufficiently large `I`, every quality coordinate of `canonicalMLE`
equals the sample-average rating divided by `M`. -/
theorem ae_eventually_canonicalMLE_fst_eq_avgRating_div {J M : ℕ}
    (hJ : 2 ≤ J) (hM : 1 ≤ M)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c)
    {p₀ : Fin J → ℝ} {θ₀ : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    (hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k) :
    ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀, ∀ᶠ I in atTop, ∀ j : Fin J,
      (canonicalMLE J M a b c d I ω).1 j = avgRating ω I j / (M : ℝ) := by
  filter_upwards [ae_tendsto_canonicalMLE hJ hM ha hb hc hp₀ hθ₀,
    ae_eventually_distinct_and_isEmpiricalMaximizerOn_canonicalMLE hJ hM ha hb hc hp₀ hθ₀ hp₀_pw]
    with ω htend hdist
  have htend_p : Tendsto (fun I ↦ (canonicalMLE J M a b c d I ω).1) atTop (𝓝 p₀) :=
    continuous_fst.continuousAt.tendsto.comp htend
  have hint_all : ∀ᶠ I in atTop, ∀ j : Fin J,
      (canonicalMLE J M a b c d I ω).1 j ∈ Set.Ioo a b :=
    Filter.eventually_all.mpr fun j ↦
      ((continuous_apply j).continuousAt.tendsto.comp htend_p).eventually
        (isOpen_Ioo.mem_nhds (hp₀ j))
  filter_upwards [hint_all, hdist] with I hint ⟨hpw, _, _, _, hmax_log⟩ j
  exact eq_avgRating_div_of_isEmpiricalMaximizerOn_logLikCriterion hM ω I ha hb hmax_log
    (hint j) hpw

end QualityMLECharacterization

/-! ### 3. Binomial Moments and Coordinate-Wise Local Asymptotic Normality of $\hat{p}_j$ -/

section CoordinateWiseLAN

private lemma integral_sq_binomial (M : ℕ) (q : unitInterval) :
    ∫ k : ℕ, (k : ℝ) ^ 2 ∂binomial M q =
      (M : ℝ) * (q : ℝ) * (((M : ℝ) - 1) * (q : ℝ) + 1) := by
  induction M with
  | zero =>
    rw [binomial_zero, integral_dirac]
    simp
  | succ n _ =>
    rw [integral_binomial, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ']
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      smul_eq_mul, mul_zero, add_zero]
    have hterm : ∀ x ∈ Finset.range (n + 1),
        (((n + 1).choose (x + 1) : ℝ) * (q : ℝ) ^ (x + 1) * (1 - (q : ℝ)) ^ (n + 1 - (x + 1))) *
          ((x + 1 : ℕ) : ℝ) ^ 2 =
        ((n : ℝ) + 1) * (q : ℝ) *
          ((n.choose x : ℝ) * (q : ℝ) ^ x * (1 - (q : ℝ)) ^ (n - x) * ((x : ℝ) + 1)) := by
      intro x _
      have hch : (((n + 1).choose (x + 1) : ℕ) : ℝ) * ((x + 1 : ℕ) : ℝ) =
          ((n : ℝ) + 1) * (n.choose x : ℝ) := by
        exact_mod_cast (by
          rw [mul_comm, Nat.add_one_mul_choose_eq n x, mul_comm])
      rw [Nat.succ_sub_succ, pow_succ', Nat.cast_add, Nat.cast_one, sq]
      calc (((n + 1).choose (x + 1) : ℝ) * ((q : ℝ) * (q : ℝ) ^ x) * (1 - (q : ℝ)) ^ (n - x)) *
            (((x : ℝ) + 1) * ((x : ℝ) + 1))
          = ((((n + 1).choose (x + 1) : ℝ) * ((x : ℝ) + 1)) * (q : ℝ) * (q : ℝ) ^ x *
              (1 - (q : ℝ)) ^ (n - x) * ((x : ℝ) + 1)) := by ring
        _ = ((n : ℝ) + 1) * (q : ℝ) *
              ((n.choose x : ℝ) * (q : ℝ) ^ x * (1 - (q : ℝ)) ^ (n - x) * ((x : ℝ) + 1)) := by
            rw [show ((x : ℝ) + 1) = ((x + 1 : ℕ) : ℝ) by push_cast; ring, hch]
            push_cast
            ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsplit : ∑ x ∈ Finset.range (n + 1),
        (n.choose x : ℝ) * (q : ℝ) ^ x * (1 - (q : ℝ)) ^ (n - x) * ((x : ℝ) + 1) =
        (∑ x ∈ Finset.Iic n, (n.choose x : ℝ) * (q : ℝ) ^ x * (1 - (q : ℝ)) ^ (n - x) * (x : ℝ)) +
        (∑ x ∈ Finset.Iic n, (n.choose x : ℝ) * (q : ℝ) ^ x * (1 - (q : ℝ)) ^ (n - x) * 1) := by
      rw [Nat.range_succ_eq_Iic, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    have hmean : ∑ x ∈ Finset.Iic n,
        (n.choose x : ℝ) * (q : ℝ) ^ x * (1 - (q : ℝ)) ^ (n - x) * (x : ℝ) =
        (q : ℝ) * (n : ℝ) := by
      have heq : (∑ x ∈ Finset.Iic n,
          (n.choose x : ℝ) * (q : ℝ) ^ x * (1 - (q : ℝ)) ^ (n - x) * (x : ℝ)) =
          ∫ x : ℕ, (x : ℝ) ∂binomial n q := by
        rw [integral_binomial]; simp [smul_eq_mul]
      rw [heq]
      exact integral_of_hasLaw_binomial (n := n) (p := q) (P := binomial n q)
        (X := fun k : ℕ ↦ (k : ℝ)) ⟨Measurable.of_discrete.aemeasurable, rfl⟩
    have hone : ∑ x ∈ Finset.Iic n,
        (n.choose x : ℝ) * (q : ℝ) ^ x * (1 - (q : ℝ)) ^ (n - x) * (1 : ℝ) = 1 := by
      have heq : (∑ x ∈ Finset.Iic n,
          (n.choose x : ℝ) * (q : ℝ) ^ x * (1 - (q : ℝ)) ^ (n - x) * (1 : ℝ)) =
          ∫ _ : ℕ, (1 : ℝ) ∂binomial n q := by
        rw [integral_binomial]; simp [smul_eq_mul]
      rw [heq, integral_const, probReal_univ, one_smul]
    rw [hsplit, hmean, hone]
    push_cast
    ring

private lemma variance_binomial (M : ℕ) (q : unitInterval) :
    Var[fun k : ℕ ↦ (k : ℝ); binomial M q] = (M : ℝ) * (q : ℝ) * (1 - (q : ℝ)) := by
  have hmem : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (binomial M q) := by
    refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (M : ℝ) ?_
    filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := binomial M q))] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr hk
  have hmean : (binomial M q)[fun k : ℕ ↦ (k : ℝ)] = (q : ℝ) * (M : ℝ) :=
    integral_of_hasLaw_binomial (n := M) (p := q) (P := binomial M q)
      (X := fun k : ℕ ↦ (k : ℝ)) ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  rw [variance_eq_sub hmem]
  change (∫ k : ℕ, (k : ℝ) ^ 2 ∂binomial M q) - ((binomial M q)[fun k : ℕ ↦ (k : ℝ)]) ^ 2 = _
  rw [integral_sq_binomial, hmean]
  ring

private lemma measurePreserving_rating_mallowsBinomialMeasure {J M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] (p₀ : Fin J → ℝ) (θ₀ : ℝ) (j : Fin J) :
    MeasurePreserving (fun z : MallowsBinomialSample J ↦ z.1 j)
      (mallowsBinomialMeasure J M p₀ θ₀) (binomial M (clampUnitInterval (p₀ j))) := by
  rw [mallowsBinomialMeasure_def]
  exact (measurePreserving_eval (fun k : Fin J ↦ binomial M (clampUnitInterval (p₀ k))) j).comp
    MeasureTheory.measurePreserving_fst

/-- Expected single-judge rating under `mallowsBinomialMeasure J M p₀ θ₀`. -/
theorem integral_rating_mallowsBinomialMeasure {J M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))]
    {p₀ : Fin J → ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Icc (0 : ℝ) 1) (θ₀ : ℝ) (j : Fin J) :
    ∫ z : MallowsBinomialSample J, (z.1 j : ℝ) ∂mallowsBinomialMeasure J M p₀ θ₀ =
      (M : ℝ) * p₀ j := by
  have hmp := measurePreserving_rating_mallowsBinomialMeasure (M := M) p₀ θ₀ j
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  rw [← integral_map hmp.measurable.aemeasurable hcast.aestronglyMeasurable
      (f := fun k : ℕ ↦ (k : ℝ)), hmp.map_eq,
    integral_of_hasLaw_binomial ⟨hcast.aemeasurable, rfl⟩,
    clampUnitInterval_coe_eq_of_mem (hp₀ j), mul_comm]

/-- Variance of a single-judge rating under `mallowsBinomialMeasure J M p₀ θ₀`. -/
theorem variance_rating_mallowsBinomialMeasure {J M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))]
    {p₀ : Fin J → ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Icc (0 : ℝ) 1) (θ₀ : ℝ) (j : Fin J) :
    Var[fun z : MallowsBinomialSample J ↦ (z.1 j : ℝ); mallowsBinomialMeasure J M p₀ θ₀] =
      (M : ℝ) * p₀ j * (1 - p₀ j) := by
  have hmp := measurePreserving_rating_mallowsBinomialMeasure (M := M) p₀ θ₀ j
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  rw [hmp.variance_fun_comp hcast.aemeasurable, variance_binomial,
    clampUnitInterval_coe_eq_of_mem (hp₀ j)]

/-- Coordinate-wise Central Limit Theorem for the sample-average rating estimator
$\bar{x}_{I,j} / M$ under `mallowsBinomialInfiniteMeasure J M p₀ θ₀`. -/
theorem tendstoInDistribution_avgRating_div {J M : ℕ} (hM : 1 ≤ M)
    [MeasurableSpace (Equiv.Perm (Fin J))]
    {p₀ : Fin J → ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Icc (0 : ℝ) 1) (θ₀ : ℝ) (j : Fin J)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 (p₀ j * (1 - p₀ j) / (M : ℝ)).toNNReal) P') :
    TendstoInDistribution
      (fun (I : ℕ) (ω : ℕ → MallowsBinomialSample J) ↦
        Real.sqrt (I : ℝ) * (avgRating ω I j / (M : ℝ) - p₀ j))
      atTop Y (fun _ ↦ mallowsBinomialInfiniteMeasure J M p₀ θ₀) P' := by
  let P := mallowsBinomialInfiniteMeasure J M p₀ θ₀
  let X : ℕ → (ℕ → MallowsBinomialSample J) → ℝ := fun k ω ↦ ((ω k).1 j : ℝ)
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have hcoord_meas : Measurable (fun z : MallowsBinomialSample J ↦ (z.1 j : ℝ)) :=
    hcast.comp ((measurable_pi_apply j).comp measurable_fst)
  have hindep : iIndepFun X P := by
    dsimp only [P]
    rw [mallowsBinomialInfiniteMeasure_def]
    exact (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ mallowsBinomialMeasure J M p₀ θ₀)).comp
      (fun _ z ↦ (z.1 j : ℝ)) (fun _ ↦ hcoord_meas)
  have hident : ∀ k : ℕ, IdentDistrib (X k) (X 0) P P := fun k ↦ by
    dsimp only [P]
    rw [mallowsBinomialInfiniteMeasure_def]
    exact (Measure.identDistrib_eval_infinitePi
      (mallowsBinomialMeasure J M p₀ θ₀) k 0).comp hcoord_meas
  have hmp0 : MeasurePreserving (fun ω : ℕ → MallowsBinomialSample J ↦ ω 0)
      P (mallowsBinomialMeasure J M p₀ θ₀) := by
    dsimp only [P]
    rw [mallowsBinomialInfiniteMeasure_def]
    exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ mallowsBinomialMeasure J M p₀ θ₀) 0
  have hX0_mem : MemLp (X 0) 2 P := by
    refine MemLp.of_bound (hcoord_meas.comp (measurable_pi_apply 0)).aestronglyMeasurable
      (M : ℝ) ?_
    filter_upwards [ae_mallowsBinomialInfiniteMeasure_le J M p₀ θ₀] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (hω 0 j)
  have hX0_mean : P[X 0] = (M : ℝ) * p₀ j := by
    change ∫ ω, (fun z : MallowsBinomialSample J ↦ (z.1 j : ℝ)) (ω 0) ∂P = _
    rw [← integral_map hmp0.measurable.aemeasurable hcoord_meas.aestronglyMeasurable,
      hmp0.map_eq, integral_rating_mallowsBinomialMeasure hp₀ θ₀ j]
  have hX0_var : Var[X 0; P] = (M : ℝ) * p₀ j * (1 - p₀ j) := by
    rw [hmp0.variance_fun_comp hcoord_meas.aemeasurable,
      variance_rating_mallowsBinomialMeasure hp₀ θ₀ j]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hY_scaled : HasLaw (fun ω' ↦ (M : ℝ) * Y ω')
      (gaussianReal 0 Var[X 0; P].toNNReal) P' := by
    have hlaw := gaussianReal_const_mul hY (M : ℝ)
    have hvar_eq : (NNReal.mk ((M : ℝ) ^ 2) (sq_nonneg _) *
        (p₀ j * (1 - p₀ j) / (M : ℝ)).toNNReal) = Var[X 0; P].toNNReal := by
      ext
      have hnonneg : 0 ≤ p₀ j * (1 - p₀ j) / (M : ℝ) :=
        div_nonneg (mul_nonneg (hp₀ j).1 (sub_nonneg.mpr (hp₀ j).2)) hM_pos.le
      rw [hX0_var, NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hnonneg,
        Real.coe_toNNReal _
          (mul_nonneg (mul_nonneg hM_pos.le (hp₀ j).1) (sub_nonneg.mpr (hp₀ j).2))]
      field_simp [hM_ne]
    simpa only [mul_zero, hvar_eq] using hlaw
  have hclt := (tendstoInDistribution_inv_sqrt_mul_sum_sub hY_scaled hX0_mem hindep
    hident).continuous_comp (g := fun x : ℝ ↦ (M : ℝ)⁻¹ * x) (continuous_const.mul continuous_id)
  have hfun_eq : (fun (I : ℕ) (ω : ℕ → MallowsBinomialSample J) ↦
      Real.sqrt (I : ℝ) * (avgRating ω I j / (M : ℝ) - p₀ j)) =
      fun (I : ℕ) ↦ (fun x : ℝ ↦ (M : ℝ)⁻¹ * x) ∘
        (fun ω ↦ (Real.sqrt (I : ℝ))⁻¹ * (∑ k ∈ Finset.range I, X k ω - (I : ℝ) * P[X 0])) := by
    ext I ω
    simp only [Function.comp_apply, avgRating_def, hX0_mean, X]
    rcases eq_or_ne I 0 with rfl | hI
    · simp
    · have hI_pos : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hI)
      have hsq : Real.sqrt (I : ℝ) * Real.sqrt (I : ℝ) = (I : ℝ) := Real.mul_self_sqrt hI_pos.le
      have hsq_ne : Real.sqrt (I : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hI_pos).ne'
      calc Real.sqrt (I : ℝ) *
              (((I : ℝ)⁻¹ * ∑ k ∈ Finset.range I, ((ω k).1 j : ℝ)) / (M : ℝ) - p₀ j)
          = (M : ℝ)⁻¹ * ((Real.sqrt (I : ℝ))⁻¹ *
              ((Real.sqrt (I : ℝ) * Real.sqrt (I : ℝ)) *
                (((I : ℝ)⁻¹ * ∑ k ∈ Finset.range I, ((ω k).1 j : ℝ)) - (M : ℝ) * p₀ j))) := by
            field_simp [hM_ne, hI_pos.ne', hsq_ne]
        _ = (M : ℝ)⁻¹ * ((Real.sqrt (I : ℝ))⁻¹ *
              (∑ k ∈ Finset.range I, ((ω k).1 j : ℝ) - (I : ℝ) * ((M : ℝ) * p₀ j))) := by
            rw [hsq]
            congr 2
            field_simp [hI_pos.ne']
  have hlim_eq : (fun x : ℝ ↦ (M : ℝ)⁻¹ * x) ∘ (fun ω' ↦ (M : ℝ) * Y ω') = Y := by
    ext ω'
    simp [inv_mul_cancel_left₀ hM_ne]
  dsimp only [P] at hclt hfun_eq
  rw [← hfun_eq, hlim_eq] at hclt
  exact hclt

/-- **Coordinate-wise Local Asymptotic Normality of $\hat{p}_j$** (Section 3.1 of Pearce and
Erosheva, 2022): for any interior parameter $(p_0, \theta_0) \in (a, b)^J \times (c, d)$ with
pairwise distinct $p_{0j}$,
$\sqrt{I}(\hat{p}_{I,j} - p_{0j}) \xrightarrow{d} \mathcal{N}(0, p_{0j}(1 - p_{0j}) / M)$. -/
theorem tendstoInDistribution_canonicalMLE_fst {J M : ℕ} (hJ : 2 ≤ J) (hM : 1 ≤ M)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c)
    {p₀ : Fin J → ℝ} {θ₀ : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    (hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k) (j : Fin J)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 (p₀ j * (1 - p₀ j) / (M : ℝ)).toNNReal) P') :
    TendstoInDistribution
      (fun (I : ℕ) (ω : ℕ → MallowsBinomialSample J) ↦
        Real.sqrt (I : ℝ) * ((canonicalMLE J M a b c d I ω).1 j - p₀ j))
      atTop Y (fun _ ↦ mallowsBinomialInfiniteMeasure J M p₀ θ₀) P' := by
  let P := mallowsBinomialInfiniteMeasure J M p₀ θ₀
  have hp₀_Icc : ∀ k, p₀ k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨ha.trans (hp₀ k).1.le, (hp₀ k).2.le.trans hb⟩
  let X : ℕ → (ℕ → MallowsBinomialSample J) → ℝ := fun I ω ↦
    Real.sqrt (I : ℝ) * (avgRating ω I j / (M : ℝ) - p₀ j)
  let W : ℕ → (ℕ → MallowsBinomialSample J) → ℝ := fun I ω ↦
    Real.sqrt (I : ℝ) * ((canonicalMLE J M a b c d I ω).1 j - p₀ j)
  have hW_meas : ∀ I : ℕ, AEMeasurable (W I) P := fun I ↦
    ((continuous_const.mul
      (((continuous_apply j).comp continuous_fst).sub continuous_const)).measurable.comp
      (measurable_canonicalMLE J M a b c d I)).aemeasurable
  have hdiff_ae : ∀ᵐ ω ∂P, Tendsto (fun I ↦ W I ω - X I ω) atTop (𝓝 0) := by
    filter_upwards [ae_eventually_canonicalMLE_fst_eq_avgRating_div hJ hM ha hb hc hp₀ hθ₀ hp₀_pw]
      with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with I hI
    simp [W, X, hI j]
  have hWX : TendstoInMeasure P (W - X) atTop 0 :=
    tendstoInMeasure_of_tendsto_ae
      (fun I ↦ ((hW_meas I).sub ((tendstoInDistribution_avgRating_div hM hp₀_Icc θ₀ j
        hY).forall_aemeasurable I)).aestronglyMeasurable) hdiff_ae
  exact tendstoInDistribution_of_tendstoInMeasure_sub W Y
    (tendstoInDistribution_avgRating_div hM hp₀_Icc θ₀ j hY) hWX hW_meas

end CoordinateWiseLAN

/-! ### 4. Intended-Domain Witness (`J = 3`, `M = 2`, `p₀ = ![0.1, 0.4, 0.8]`, `θ₀ = 1`) -/

section Witness

/-- Concrete intended-domain non-vacuity witness verifying eventual reduction
$\hat{p}_{I,j} = \bar{x}_{I,j} / M$ and coordinate-wise asymptotic normality with positive
asymptotic variance for every item `j : Fin 3`. -/
theorem qualityLAN_fin3_witness :
    let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
    let p₀ : Fin 3 → ℝ := ![0.1, 0.4, 0.8]
    let θ₀ : ℝ := 1
    (∀ᵐ ω ∂mallowsBinomialInfiniteMeasure 3 2 p₀ θ₀, ∀ᶠ I in atTop, ∀ j : Fin 3,
      (canonicalMLE 3 2 0 1 0 5 I ω).1 j = avgRating ω I j / 2) ∧
    (∀ j : Fin 3,
      0 < (p₀ j * (1 - p₀ j) / 2).toNNReal ∧
      TendstoInDistribution
        (fun (I : ℕ) (ω : ℕ → MallowsBinomialSample 3) ↦
          Real.sqrt (I : ℝ) * ((canonicalMLE 3 2 0 1 0 5 I ω).1 j - p₀ j))
        atTop id (fun _ ↦ mallowsBinomialInfiniteMeasure 3 2 p₀ θ₀)
        (gaussianReal 0 (p₀ j * (1 - p₀ j) / 2).toNNReal)) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  let p₀ : Fin 3 → ℝ := ![0.1, 0.4, 0.8]
  let θ₀ : ℝ := 1
  have hp₀ : ∀ j : Fin 3, p₀ j ∈ Set.Ioo (0 : ℝ) 1 := by
    intro j; fin_cases j <;> norm_num [p₀]
  have hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 5 := by norm_num [θ₀]
  have hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k := by
    intro j k hjk; fin_cases j <;> fin_cases k <;> simp at hjk ⊢ <;> norm_num [p₀]
  refine ⟨?_, fun j ↦ ⟨?_, ?_⟩⟩
  · simpa using ae_eventually_canonicalMLE_fst_eq_avgRating_div (J := 3) (M := 2)
      (by decide) (by decide) le_rfl le_rfl le_rfl hp₀ hθ₀ hp₀_pw
  · fin_cases j <;> norm_num [p₀]
  · simpa using tendstoInDistribution_canonicalMLE_fst (J := 3) (M := 2)
      (by decide) (by decide) le_rfl le_rfl le_rfl hp₀ hθ₀ hp₀_pw j HasLaw.id

end Witness

end Papers.arxiv_2206_12365
