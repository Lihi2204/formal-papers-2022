/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyun Li, Ping Li, "Analysis of Error
   Feedback in Federated Non-Convex Optimization with Biased Compression", arXiv:2211.14292
   (v1), https://arxiv.org/abs/2211.14292. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14292.AdaptiveBounds
public import Papers.arxiv_2211_14292.ErrorBounds
public import Papers.arxiv_2211_14292.MomentumBounds

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Shared Convergence Helpers and Direct Biased-Compression Rate (Theorem 1)

Shared $L^2$ integrability, smoothness descent, and update-splitting helpers together with the
convergence theorem for Fed-SGD with direct biased communication compression (`\label{theo:no-EF
rate}`, Section `\ref{sec:theory}`) from Xiaoyun Li and Ping Li (*Analysis of Error Feedback in
Federated Non-Convex Optimization with Biased Compression*, `arXiv:2211.14292v1`):

- **Shared convergence infrastructure**: pointwise $L$-smoothness expected descent inequality
  (`smooth_descent_step_le`), global minimum comparison (`sub_integral_le_sub_isMin`), and
  orthogonal deterministic/noise decomposition of the client-averaged local update
  (`avgDelta_split_det_noise`).
- **Theorem 1 (`\label{theo:no-EF rate}`, Eq. `\eqref{eqn:asym-rate-no-EF}`)**:
  `fedSgdBiased_convergence` and tuned step-size specialization `fedSgdBiased_coro_rate`
  (establishing the $O(q^2 \sigma^2 / (K n))$ non-vanishing compression-bias floor under
  $q \le 1/32$ as used in Appendix `\ref{app sec: no EF}`), together with
  `exists_fedSgdBiased_large_q_counterexample` showing why $q$ must be bounded away from $1$.

## Main declarations

- **Theorem 1 & counterexample**: `fedSgdBiased_convergence`, `fedSgdBiased_coro_rate`,
  `exists_fedSgdBiased_large_q_counterexample`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2211.14292v1`):
- `\label{theo:no-EF rate}`, `\eqref{eqn:asym-rate-no-EF}`, & `\label{app sec: no EF}`:
  `fedSgdBiased_convergence`, `fedSgdBiased_coro_rate`,
  `exists_fedSgdBiased_large_q_counterexample`.

## Formalization Notes

- **Theorem 1 upper bound on $q$**: Theorem 1 omits $q \le 1/32$ in the main display while using
  $q \le 1/32$ in Appendix `\ref{app sec: no EF}`; without $q < 1 - \delta$, no universal
  constant validates the bound as $q \to 1^-$ (`exists_fedSgdBiased_large_q_counterexample`).
-/

@[expose] public section

open Filter Finset MeasureTheory Optimization ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2211_14292

/-! ### Shared $L^2$, smoothness descent, and local-drift helpers -/

section Helpers

/-- Integrability of `‖f ω‖ ^ 2` from `MemLp f 2 P`. -/
lemma integrable_norm_sq_of_memLp_conv {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := by
  have h1 : Integrable (fun ω ↦ ‖f ω‖ ^ (2 : ℝ≥0∞).toReal) P :=
    memLp_one_iff_integrable.mp (hf.norm_rpow two_ne_zero (by norm_num))
  simpa using h1

private lemma integrable_norm_mul_of_memLp_conv {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {f : Ω → E₁} {g : Ω → E₂} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ * ‖g ω‖) P :=
  memLp_one_iff_integrable.mp (hf.norm.mul (r := 1) hg.norm)

/-- Integrability of the real inner product of two `MemLp _ 2 P` maps. -/
lemma integrable_inner_of_memLp {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : Ω → E}
    (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫) P := by
  refine Integrable.mono' (integrable_norm_mul_of_memLp_conv hu hv)
    (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable) (ae_of_all P fun ω ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (u ω) (v ω)

/-- Elementary two-term squared norm bound `‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2`. -/
lemma norm_add_sq_le_two_conv {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Closure of `MemLp _ p P` under finite sums. -/
lemma memLp_finsetSum_conv {ι Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E} {p : ℝ≥0∞}
    (hf : ∀ i ∈ s, MemLp (f i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      rw [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sq_sum_finset_le_card_conv {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one]
    have hcs : 2 * f a * (∑ i ∈ s, f i) ≤ (s.card : ℝ) * f a ^ 2 + ∑ i ∈ s, f i ^ 2 := by
      have hsum_nonneg : 0 ≤ ∑ i ∈ s, (f a - f i) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hexp : ∑ i ∈ s, (f a - f i) ^ 2 =
          (s.card : ℝ) * f a ^ 2 - 2 * f a * (∑ i ∈ s, f i) + ∑ i ∈ s, f i ^ 2 := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum]
      linarith
    linarith

/-- Finite-sum Cauchy–Schwarz norm bound `‖∑ i ∈ s, f i‖ ^ 2 ≤ s.card * ∑ i ∈ s, ‖f i‖ ^ 2`. -/
lemma norm_sum_finset_sq_le_conv {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → E) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2
  exact h1.trans (sq_sum_finset_le_card_conv s fun i ↦ ‖f i‖)

/-- Expected one-step smoothness descent inequality for `clientAvgObj f`. -/
lemma smooth_descent_step_le {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothClients L f gradF)
    {x₀ x₁ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀ : MemLp x₀ 2 P) (hx₁ : MemLp x₁ 2 P) :
    ∫ ω, clientAvgObj f (x₁ ω) ∂P - ∫ ω, clientAvgObj f (x₀ ω) ∂P ≤
      ∫ ω, ⟪clientAvgGrad gradF (x₀ ω), x₁ ω - x₀ ω⟫ ∂P +
        (L / 2) * ∫ ω, ‖x₁ ω - x₀ ω‖ ^ 2 ∂P := by
  have hx₀_int : Integrable (fun ω ↦ clientAvgObj f (x₀ ω)) P :=
    integrable_clientAvgObj_of_memLp hsmooth hx₀.aestronglyMeasurable hx₀
  have hx₁_int : Integrable (fun ω ↦ clientAvgObj f (x₁ ω)) P :=
    integrable_clientAvgObj_of_memLp hsmooth hx₁.aestronglyMeasurable hx₁
  have hg_lp : MemLp (fun ω ↦ clientAvgGrad gradF (x₀ ω)) 2 P :=
    memLp_clientAvgGrad_of_memLp hsmooth hx₀.aestronglyMeasurable hx₀
  have hd_lp : MemLp (fun ω ↦ x₁ ω - x₀ ω) 2 P := hx₁.sub hx₀
  have hinner_int : Integrable (fun ω ↦ ⟪clientAvgGrad gradF (x₀ ω), x₁ ω - x₀ ω⟫) P :=
    integrable_inner_of_memLp hg_lp hd_lp
  have hnorm_int : Integrable (fun ω ↦ (L / 2) * ‖x₁ ω - x₀ ω‖ ^ 2) P :=
    (integrable_norm_sq_of_memLp_conv hd_lp).const_mul (L / 2)
  have h01_int : Integrable
      (fun ω ↦ clientAvgObj f (x₀ ω) + ⟪clientAvgGrad gradF (x₀ ω), x₁ ω - x₀ ω⟫) P :=
    hx₀_int.add hinner_int
  have hmono : ∫ ω, clientAvgObj f (x₁ ω) ∂P ≤
      ∫ ω, (clientAvgObj f (x₀ ω) + ⟪clientAvgGrad gradF (x₀ ω), x₁ ω - x₀ ω⟫) +
        (L / 2) * ‖x₁ ω - x₀ ω‖ ^ 2 ∂P :=
    integral_mono hx₁_int (h01_int.add hnorm_int) fun ω ↦
      (hasLipschitzGrad_clientAvg hsmooth).apply_le_add_inner_add_div_norm_sq (x₀ ω) (x₁ ω)
  rw [integral_add h01_int hnorm_int, integral_add hx₀_int hinner_int,
    integral_const_mul] at hmono
  linarith

/-- Expected suboptimality comparison against a global minimizer `θStar`. -/
lemma sub_integral_le_sub_isMin {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothClients L f gradF)
    {x₀ xT : Ω → EuclideanSpace ℝ (Fin d)} (_hx₀ : MemLp x₀ 2 P) (hxT : MemLp xT 2 P)
    {θStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (clientAvgObj f) Set.univ θStar) :
    ∫ ω, clientAvgObj f (x₀ ω) ∂P - ∫ ω, clientAvgObj f (xT ω) ∂P ≤
      ∫ ω, clientAvgObj f (x₀ ω) ∂P - clientAvgObj f θStar := by
  have hxT_int : Integrable (fun ω ↦ clientAvgObj f (xT ω)) P :=
    integrable_clientAvgObj_of_memLp hsmooth hxT.aestronglyMeasurable hxT
  have hmin_int : clientAvgObj f θStar ≤ ∫ ω, clientAvgObj f (xT ω) ∂P := by
    have hconst : (∫ _ : Ω, clientAvgObj f θStar ∂P) = clientAvgObj f θStar := by simp
    rw [← hconst]
    exact integral_mono (integrable_const _) hxT_int fun ω ↦ hmin (Set.mem_univ _)
  linarith

/-- Decomposition of `avgDelta` into true gradient, local-drift deviation, and zero-mean
stochastic gradient noise with sharp `11/6` and `11` consensus constants valid for
`6 * K * L * η_l ≤ 1`. -/
lemma avgDelta_split_det_noise_sharp {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g : ℝ}
    (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hsmooth : IsSmoothClients L f gradF)
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    (hη_l_nonneg : 0 ≤ η_l) (hη_l : 6 * (K : ℝ) * L * η_l ≤ 1)
    {t : ℕ} (ht : t < T) :
    let detDiff : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      (η_l / (n : ℝ)) • ∑ i : Fin n, ∑ k ∈ Finset.range K,
        (gradF i (localTheta (θ t) g t η_l i k ω) - gradF i (θ t ω))
    let noiseDiff : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      (η_l / (n : ℝ)) • ∑ i : Fin n, ∑ k ∈ Finset.range K,
        (localGrad (θ t) g t η_l i k ω - gradF i (localTheta (θ t) g t η_l i k ω))
    (∀ ω, avgDelta (θ t) g t η_l K ω =
        (η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω) + detDiff ω + noiseDiff ω) ∧
      MemLp detDiff 2 P ∧
      MemLp noiseDiff 2 P ∧
      (∫ ω, ⟪clientAvgGrad gradF (θ t ω), noiseDiff ω⟫ ∂P = 0) ∧
      (∫ ω, ‖noiseDiff ω‖ ^ 2 ∂P ≤ (η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2) ∧
      (∫ ω, ‖detDiff ω‖ ^ 2 ∂P ≤
        η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 *
          ((11 / 6 : ℝ) * η_l ^ 2 * (K : ℝ) * σ ^ 2 +
            11 * η_l ^ 2 * (K : ℝ) ^ 2 * σ_g ^ 2 +
            11 * η_l ^ 2 * (K : ℝ) ^ 2 *
              ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P)) := by
  intro detDiff noiseDiff
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hL := hsmooth.1
  obtain ⟨hth_sm, hth_lp⟩ := hvar.2.2.1 t ht
  have havg_lp : MemLp (fun ω ↦ clientAvgGrad gradF (θ t ω)) 2 P :=
    memLp_clientAvgGrad_of_memLp hsmooth (hth_sm.mono (ℱ.le _)).aestronglyMeasurable hth_lp
  have hgf_lp : ∀ i : Fin n, MemLp (fun ω ↦ gradF i (θ t ω)) 2 P := fun i ↦
    memLp_gradF_of_memLp hsmooth (hth_sm.mono (ℱ.le _)).aestronglyMeasurable hth_lp i
  have hdet_lp : MemLp detDiff 2 P := by
    refine (memLp_finsetSum_conv Finset.univ fun i _ ↦
      memLp_finsetSum_conv (Finset.range K) fun k hk ↦ ?_).const_smul (η_l / (n : ℝ))
    exact (stronglyMeasurable_and_memLp_gradF_localTheta hsmooth hvar ht i
      (Finset.mem_range.mp hk).le).2.sub (hgf_lp i)
  have hnoise_lp : MemLp noiseDiff 2 P := by
    refine (memLp_finsetSum_conv Finset.univ fun i _ ↦
      memLp_finsetSum_conv (Finset.range K) fun k hk ↦ ?_).const_smul (η_l / (n : ℝ))
    exact (hvar.2.2.2.1 t ht i k (Finset.mem_range.mp hk)).2.1.sub
      (stronglyMeasurable_and_memLp_gradF_localTheta hsmooth hvar ht i
        (Finset.mem_range.mp hk).le).2
  have hsplit : ∀ ω, avgDelta (θ t) g t η_l K ω =
      (η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω) + detDiff ω + noiseDiff ω := by
    intro ω
    simp only [avgDelta_def, localDelta_def, clientAvgGrad_def, detDiff, noiseDiff,
      ← Finset.smul_sum, smul_smul]
    have hgrad_k : ∑ i : Fin n, gradF i (θ t ω) =
        (K : ℝ)⁻¹ • ∑ i : Fin n, ∑ _k ∈ Finset.range K, gradF i (θ t ω) := by
      have hinner : ∀ i : Fin n, (∑ _k ∈ Finset.range K, gradF i (θ t ω)) =
          (K : ℝ) • gradF i (θ t ω) := by
        intro i
        ext j
        rw [Finset.sum_const, Finset.card_range]
        simp [nsmul_eq_mul]
      simp_rw [hinner, ← Finset.smul_sum, smul_smul, inv_mul_cancel₀ hK_pos.ne', one_smul]
    rw [hgrad_k, smul_smul]
    have hc1 : (η_l * (K : ℝ)) * (n : ℝ)⁻¹ * (K : ℝ)⁻¹ = η_l / (n : ℝ) := by
      field_simp [hn_pos.ne', hK_pos.ne']
    have hc2 : (n : ℝ)⁻¹ * η_l = η_l / (n : ℝ) := by ring
    rw [hc1, hc2, ← smul_add, ← smul_add]
    congr 1
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    abel
  have horth : ∫ ω, ⟪clientAvgGrad gradF (θ t ω), noiseDiff ω⟫ ∂P = 0 := by
    let u : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ clientAvgGrad gradF (θ t ω)
    have hu_sm : StronglyMeasurable[ℱ (t * K)] u := by
      have hu_eq : u = (n : ℝ)⁻¹ • ∑ i : Fin n, fun ω ↦ gradF i (θ t ω) := by
        ext ω
        simp [u, clientAvgGrad_def]
      rw [hu_eq]
      exact (Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
        (hsmooth.2 i).continuous_grad.comp_stronglyMeasurable hth_sm).const_smul _
    let ξ : Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun i k ω ↦
      localGrad (θ t) g t η_l i k ω - gradF i (localTheta (θ t) g t η_l i k ω)
    have hξ_lp : ∀ i : Fin n, ∀ k ∈ Finset.range K, MemLp (ξ i k) 2 P := fun i k hk ↦
      (hvar.2.2.2.1 t ht i k (Finset.mem_range.mp hk)).2.1.sub
        (stronglyMeasurable_and_memLp_gradF_localTheta hsmooth hvar ht i
          (Finset.mem_range.mp hk).le).2
    have hterm_zero : ∀ i : Fin n, ∀ k ∈ Finset.range K,
        ∫ ω, ⟪u ω, ξ i k ω⟫ ∂P = 0 := by
      intro i k hk
      have hk' := Finset.mem_range.mp hk
      have hgf_sm := (stronglyMeasurable_and_memLp_gradF_localTheta hsmooth hvar ht i hk'.le).1
      have hgf_lp := (stronglyMeasurable_and_memLp_gradF_localTheta hsmooth hvar ht i hk'.le).2
      have hg_lp := (hvar.2.2.2.1 t ht i k hk').2.1
      have hce : P[ξ i k | ℱ (t * K + k)] =ᵐ[P] 0 := by
        refine (condExp_sub (hg_lp.integrable one_le_two) (hgf_lp.integrable one_le_two)
          (ℱ (t * K + k))).trans ?_
        filter_upwards [(hvar.2.2.2.1 t ht i k hk').2.2.1,
          ae_of_all P (congrFun (condExp_of_stronglyMeasurable (ℱ.le _) hgf_sm
            (hgf_lp.integrable one_le_two)))] with ω h1 h2
        simp [h1, h2]
      exact integral_inner_condExp_zero (ℱ.le _)
        (hu_sm.mono (ℱ.mono (Nat.le_add_right (t * K) k))) havg_lp (hξ_lp i k hk) hce
    have hint_ik : ∀ i : Fin n, ∀ k ∈ Finset.range K,
        Integrable (fun ω ↦ ⟪u ω, ξ i k ω⟫) P := fun i k hk ↦
      integrable_inner_of_memLp havg_lp (hξ_lp i k hk)
    have hexp : (fun ω ↦ ⟪clientAvgGrad gradF (θ t ω), noiseDiff ω⟫) =
        fun ω ↦ (η_l / (n : ℝ)) * ∑ i : Fin n, ∑ k ∈ Finset.range K, ⟪u ω, ξ i k ω⟫ := by
      ext ω
      dsimp only [u, noiseDiff, ξ]
      rw [inner_smul_right, inner_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ inner_sum (Finset.range K) _ _
    rw [hexp, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum (Finset.range K) fun k hk ↦ hint_ik i k hk]
    have hzero_sum : (∑ i : Fin n, ∫ ω, ∑ k ∈ Finset.range K, ⟪u ω, ξ i k ω⟫ ∂P) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [integral_finsetSum (Finset.range K) fun k hk ↦ hint_ik i k hk]
      exact Finset.sum_eq_zero fun k hk ↦ hterm_zero i k hk
    rw [hzero_sum, mul_zero]
  have hnoise_bd : ∫ ω, ‖noiseDiff ω‖ ^ 2 ∂P ≤ (η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2 := by
    have hpt : (fun ω ↦ ‖noiseDiff ω‖ ^ 2) = fun ω ↦
        (η_l / (n : ℝ)) ^ 2 * ‖∑ i : Fin n, ∑ k ∈ Finset.range K,
          (localGrad (θ t) g t η_l i k ω - gradF i (localTheta (θ t) g t η_l i k ω))‖ ^ 2 := by
      ext ω
      dsimp only [noiseDiff]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    rw [hpt, integral_const_mul]
    have hc := integral_norm_sum_sq_clients_le hsmooth hvar ht
    have hmul := mul_le_mul_of_nonneg_left hc (sq_nonneg (η_l / (n : ℝ)))
    refine hmul.trans_eq ?_
    field_simp [hn_pos.ne']
  have hdet_bd : ∫ ω, ‖detDiff ω‖ ^ 2 ∂P ≤
      η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 *
        ((11 / 6 : ℝ) * η_l ^ 2 * (K : ℝ) * σ ^ 2 +
          11 * η_l ^ 2 * (K : ℝ) ^ 2 * σ_g ^ 2 +
          11 * η_l ^ 2 * (K : ℝ) ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P) := by
    have hdet_pt : ∀ ω, ‖detDiff ω‖ ^ 2 ≤
        (η_l ^ 2 * (K : ℝ) * L ^ 2 / (n : ℝ)) * ∑ i : Fin n, ∑ k ∈ Finset.range K,
          ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 := by
      intro ω
      dsimp only [detDiff]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      have h1 := norm_sum_finset_sq_le_conv Finset.univ fun i : Fin n ↦
        ∑ k ∈ Finset.range K, (gradF i (localTheta (θ t) g t η_l i k ω) - gradF i (θ t ω))
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have h2 : ∀ i : Fin n,
          ‖∑ k ∈ Finset.range K,
            (gradF i (localTheta (θ t) g t η_l i k ω) - gradF i (θ t ω))‖ ^ 2 ≤
          (K : ℝ) * L ^ 2 * ∑ k ∈ Finset.range K,
            ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 := by
        intro i
        have hk1 := norm_sum_finset_sq_le_conv (Finset.range K) fun k ↦
          gradF i (localTheta (θ t) g t η_l i k ω) - gradF i (θ t ω)
        rw [Finset.card_range] at hk1
        have hk2 : ∑ k ∈ Finset.range K,
            ‖gradF i (localTheta (θ t) g t η_l i k ω) - gradF i (θ t ω)‖ ^ 2 ≤
            L ^ 2 * ∑ k ∈ Finset.range K,
              ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          simpa [mul_pow] using
            pow_le_pow_left₀ (norm_nonneg _)
              ((hsmooth.2 i).lipschitz (localTheta (θ t) g t η_l i k ω) (θ t ω)) 2
        nlinarith
      have hsum2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ h2 i
      rw [← Finset.mul_sum] at hsum2
      calc (η_l / (n : ℝ)) ^ 2 *
            ‖∑ i : Fin n, ∑ k ∈ Finset.range K,
              (gradF i (localTheta (θ t) g t η_l i k ω) - gradF i (θ t ω))‖ ^ 2
          ≤ (η_l / (n : ℝ)) ^ 2 *
              ((n : ℝ) * ∑ i : Fin n,
                ‖∑ k ∈ Finset.range K,
                  (gradF i (localTheta (θ t) g t η_l i k ω) - gradF i (θ t ω))‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ ≤ (η_l / (n : ℝ)) ^ 2 *
              ((n : ℝ) * ((K : ℝ) * L ^ 2 * ∑ i : Fin n, ∑ k ∈ Finset.range K,
                ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsum2 hn_pos.le) (sq_nonneg _)
        _ = (η_l ^ 2 * (K : ℝ) * L ^ 2 / (n : ℝ)) *
              ∑ i : Fin n, ∑ k ∈ Finset.range K,
                ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 := by
              field_simp [hn_pos.ne']
    have hdiff_int : ∀ i : Fin n, ∀ k ∈ Finset.range K,
        Integrable (fun ω ↦ ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2) P := fun i k hk ↦
      integrable_norm_sq_of_memLp_conv
        ((stronglyMeasurable_and_memLp_localTheta hvar ht i
          (Finset.mem_range.mp hk).le).2.sub hth_lp)
    have hint_det_sq : Integrable (fun ω ↦ ‖detDiff ω‖ ^ 2) P :=
      integrable_norm_sq_of_memLp_conv hdet_lp
    have hint_rhs : Integrable (fun ω ↦
        (η_l ^ 2 * (K : ℝ) * L ^ 2 / (n : ℝ)) * ∑ i : Fin n, ∑ k ∈ Finset.range K,
          ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2) P :=
      (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum (Finset.range K) fun k hk ↦ hdiff_int i k hk).const_mul _
    have hint_mono : ∫ ω, ‖detDiff ω‖ ^ 2 ∂P ≤
        (η_l ^ 2 * (K : ℝ) * L ^ 2 / (n : ℝ)) * ∑ i : Fin n, ∑ k ∈ Finset.range K,
          ∫ ω, ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 ∂P := by
      refine (integral_mono hint_det_sq hint_rhs hdet_pt).trans_eq ?_
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum (Finset.range K) fun k hk ↦ hdiff_int i k hk]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦
        integral_finsetSum (Finset.range K) fun k hk ↦ hdiff_int i k hk
    have hcons_sum : ∑ i : Fin n, ∑ k ∈ Finset.range K,
        ∫ ω, ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 ∂P ≤
        (n : ℝ) * (K : ℝ) *
          ((11 / 6 : ℝ) * η_l ^ 2 * (K : ℝ) * σ ^ 2 +
            11 * η_l ^ 2 * (K : ℝ) ^ 2 * σ_g ^ 2 +
            11 * η_l ^ 2 * (K : ℝ) ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P) := by
      rw [Finset.sum_comm]
      have hk_bd : ∀ k ∈ Finset.range K,
          ∑ i : Fin n, ∫ ω, ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 ∂P ≤
          (n : ℝ) * ((11 / 6 : ℝ) * η_l ^ 2 * (K : ℝ) * σ ^ 2 +
            11 * η_l ^ 2 * (K : ℝ) ^ 2 * σ_g ^ 2 +
            11 * η_l ^ 2 * (K : ℝ) ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P) := by
        intro k hk
        have h1 := consensus_error_bound_sharp hsmooth hvar hη_l_nonneg hη_l ht
          (Finset.mem_range.mp hk).le
        have hmul := mul_le_mul_of_nonneg_left h1 hn_pos.le
        have heq : (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
            ∫ ω, ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 ∂P) =
            ∑ i : Fin n, ∫ ω, ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 ∂P := by
          field_simp [hn_pos.ne']
        linarith
      calc ∑ k ∈ Finset.range K, ∑ i : Fin n,
            ∫ ω, ‖localTheta (θ t) g t η_l i k ω - θ t ω‖ ^ 2 ∂P
          ≤ ∑ _k ∈ Finset.range K, (n : ℝ) *
              ((11 / 6 : ℝ) * η_l ^ 2 * (K : ℝ) * σ ^ 2 +
                11 * η_l ^ 2 * (K : ℝ) ^ 2 * σ_g ^ 2 +
                11 * η_l ^ 2 * (K : ℝ) ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P) :=
              Finset.sum_le_sum hk_bd
        _ = (n : ℝ) * (K : ℝ) *
              ((11 / 6 : ℝ) * η_l ^ 2 * (K : ℝ) * σ ^ 2 +
                11 * η_l ^ 2 * (K : ℝ) ^ 2 * σ_g ^ 2 +
                11 * η_l ^ 2 * (K : ℝ) ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              ring
    have hmul := mul_le_mul_of_nonneg_left hcons_sum
      (by positivity : 0 ≤ η_l ^ 2 * (K : ℝ) * L ^ 2 / (n : ℝ))
    refine (hint_mono.trans hmul).trans_eq ?_
    field_simp [hn_pos.ne']
  exact ⟨hsplit, hdet_lp, hnoise_lp, horth, hnoise_bd, hdet_bd⟩

/-- Decomposition of `avgDelta` into true gradient, local-drift deviation, and zero-mean
stochastic gradient noise. -/
lemma avgDelta_split_det_noise {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T K : ℕ} {η_l σ σ_g : ℝ}
    (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hsmooth : IsSmoothClients L f gradF)
    (hvar : HasBoundedVariance P ℱ gradF g θ T K η_l σ σ_g)
    (hη_l_nonneg : 0 ≤ η_l) (hη_l : 8 * (K : ℝ) * L * η_l ≤ 1)
    {t : ℕ} (ht : t < T) :
    let detDiff : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      (η_l / (n : ℝ)) • ∑ i : Fin n, ∑ k ∈ Finset.range K,
        (gradF i (localTheta (θ t) g t η_l i k ω) - gradF i (θ t ω))
    let noiseDiff : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      (η_l / (n : ℝ)) • ∑ i : Fin n, ∑ k ∈ Finset.range K,
        (localGrad (θ t) g t η_l i k ω - gradF i (localTheta (θ t) g t η_l i k ω))
    (∀ ω, avgDelta (θ t) g t η_l K ω =
        (η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω) + detDiff ω + noiseDiff ω) ∧
      MemLp detDiff 2 P ∧
      MemLp noiseDiff 2 P ∧
      (∫ ω, ⟪clientAvgGrad gradF (θ t ω), noiseDiff ω⟫ ∂P = 0) ∧
      (∫ ω, ‖noiseDiff ω‖ ^ 2 ∂P ≤ (η_l ^ 2 * (K : ℝ) / (n : ℝ)) * σ ^ 2) ∧
      (∫ ω, ‖detDiff ω‖ ^ 2 ∂P ≤
        η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 *
          (5 * η_l ^ 2 * (K : ℝ) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
            30 * η_l ^ 2 * (K : ℝ) ^ 2 *
              ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P)) := by
  have h6 : 6 * (K : ℝ) * L * η_l ≤ 1 := by
    have hnn : 0 ≤ (K : ℝ) * L * η_l := mul_nonneg (mul_nonneg (Nat.cast_nonneg K) hsmooth.1)
      hη_l_nonneg
    linarith
  obtain ⟨h1, h2, h3, h4, h5, h6bd⟩ :=
    avgDelta_split_det_noise_sharp hn hK hsmooth hvar hη_l_nonneg h6 ht
  refine ⟨h1, h2, h3, h4, h5, h6bd.trans ?_⟩
  have hL := hsmooth.1
  have hg_nn : 0 ≤ ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hinner_le :
      (11 / 6 : ℝ) * η_l ^ 2 * (K : ℝ) * σ ^ 2 +
        11 * η_l ^ 2 * (K : ℝ) ^ 2 * σ_g ^ 2 +
        11 * η_l ^ 2 * (K : ℝ) ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P ≤
      5 * η_l ^ 2 * (K : ℝ) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        30 * η_l ^ 2 * (K : ℝ) ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
    have p1 : 0 ≤ η_l ^ 2 * (K : ℝ) * σ ^ 2 := by positivity
    have p2 : 0 ≤ η_l ^ 2 * (K : ℝ) ^ 2 * σ_g ^ 2 := by positivity
    have p3 : 0 ≤ η_l ^ 2 * (K : ℝ) ^ 2 * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
      positivity
    linarith
  exact mul_le_mul_of_nonneg_left hinner_le (by positivity)

end Helpers

/-! ### Theorem 1: Fed-SGD with direct biased compression -/

section Theorem1FedSgdBiased

/-- **Theorem 1**: Convergence rate of Fed-SGD with biased communication
compression (`fedSgdBiasedTheta`, without error feedback) under smoothness, bounded variance,
compression discrepancy, step size
$\eta_l \le \frac{1}{8 K L \max\{1, 8(1 + q^2)\eta\}}$, and $q \le 1/32$ (as used in Appendix
`\ref{app sec: no EF}`). -/
theorem fedSgdBiased_convergence {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q_A q : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (hsmooth : IsSmoothClients L f gradF)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K) (hn : 1 ≤ n) {η η_l σ σ_g : ℝ}
    (hvar : HasBoundedVariance P ℱ gradF g (fedSgdBiasedTheta θ₀ C g K η η_l) T K η_l σ σ_g)
    (hη_pos : 0 < η) (hη_l_pos : 0 < η_l)
    (hdisc : HasCompressionDiscrepancy P C
      (fun t i ω ↦
        localDelta (fun ω' ↦ fedSgdBiasedTheta θ₀ C g K η η_l t ω') g t η_l K i ω)
      (fun _ _ _ ↦ 0) T q_A)
    (hqC : q_C ≤ q) (hqA : q_A ≤ q) (hq : q ≤ 1 / 32)
    (hstep : 8 * (K : ℝ) * L * max 1 (8 * (1 + q ^ 2) * η) * η_l ≤ 1)
    {θStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (clientAvgObj f) Set.univ θStar) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖clientAvgGrad gradF (fedSgdBiasedTheta θ₀ C g K η η_l t ω)‖ ^ 2 ∂P ≤
      8 * ((∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
          (η * η_l * (T : ℝ) * (K : ℝ)) +
        (4 * η * η_l * (1 + q ^ 2) * L / (n : ℝ)) * σ ^ 2 +
        (64 * q ^ 2 / ((K : ℝ) * (n : ℝ))) * σ ^ 2 +
        20 * η * η_l ^ 3 * (1 + q ^ 2) * (K : ℝ) ^ 2 * L ^ 3 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        (320 * q ^ 2 + 3) * η_l ^ 2 * (K : ℝ) * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) := by
  let θ := fedSgdBiasedTheta θ₀ C g K η η_l
  have hL := hsmooth.1
  have hσ := hvar.1
  have hσg := hvar.2.1
  have hq0 : 0 ≤ q := hC.nonneg.trans hqC
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hη_l_8 : 8 * (K : ℝ) * L * η_l ≤ 1 := by
    have h1 : 8 * (K : ℝ) * L * η_l ≤ 8 * (K : ℝ) * L * max 1 (8 * (1 + q ^ 2) * η) * η_l := by
      have hmax : (1 : ℝ) ≤ max 1 (8 * (1 + q ^ 2) * η) := le_max_left _ _
      have hnonneg : 0 ≤ 8 * (K : ℝ) * L * η_l := by positivity
      calc 8 * (K : ℝ) * L * η_l
          = 8 * (K : ℝ) * L * 1 * η_l := by ring
        _ ≤ 8 * (K : ℝ) * L * max 1 (8 * (1 + q ^ 2) * η) * η_l := by
            gcongr
    exact h1.trans hstep
  have hstep_η : 64 * (1 + q ^ 2) * η * (K : ℝ) * L * η_l ≤ 1 := by
    have hmax : 8 * (1 + q ^ 2) * η ≤ max 1 (8 * (1 + q ^ 2) * η) := le_max_right _ _
    have h1 : 64 * (1 + q ^ 2) * η * (K : ℝ) * L * η_l =
        8 * (K : ℝ) * L * (8 * (1 + q ^ 2) * η) * η_l := by ring
    have h2 : 8 * (K : ℝ) * L * (8 * (1 + q ^ 2) * η) * η_l ≤
        8 * (K : ℝ) * L * max 1 (8 * (1 + q ^ 2) * η) * η_l := by
      gcongr
    linarith
  have hmem_θ : ∀ t ≤ T, MemLp (θ t) 2 P := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht_lt
    · obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      have hT'_lt : T' < T' + 1 := Nat.lt_succ_self T'
      have hθ_prev : MemLp (θ T') 2 P := (hvar.2.2.1 T' hT'_lt).2
      have hstep_eq : θ (T' + 1) = fun ω ↦ θ T' ω -
          η • ((n : ℝ)⁻¹ • ∑ i : Fin n, C (localDelta (θ T') g T' η_l K i ω)) := rfl
      rw [hstep_eq]
      refine hθ_prev.sub ((memLp_finsetSum_conv Finset.univ fun i _ ↦
        memLp_comp_deviate_of_memLp hC_meas hC
          (memLp_localDelta hvar hT'_lt i)).const_smul (n : ℝ)⁻¹ |>.const_smul η)
    · exact (hvar.2.2.1 t ht_lt).2
  have hround : ∀ t < T,
      ∫ ω, clientAvgObj f (θ (t + 1) ω) ∂P - ∫ ω, clientAvgObj f (θ t ω) ∂P ≤
        -(η * η_l * (K : ℝ) / 8) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
          (4 * η ^ 2 * η_l ^ 2 * (1 + q ^ 2) * (K : ℝ) * L / (n : ℝ)) * σ ^ 2 +
          (64 * η * η_l * q ^ 2 / (n : ℝ)) * σ ^ 2 +
          20 * η ^ 2 * η_l ^ 4 * (1 + q ^ 2) * (K : ℝ) ^ 3 * L ^ 3 *
            (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
          (320 * q ^ 2 + 3) * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 *
            (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
    intro t ht
    have hdesc := smooth_descent_step_le hsmooth (hmem_θ t ht.le) (hmem_θ (t + 1) ht)
    let bBar : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      (n : ℝ)⁻¹ • ∑ i : Fin n, C (localDelta (θ t) g t η_l K i ω) -
        avgDelta (θ t) g t η_l K ω
    have hb_lp : MemLp bBar 2 P :=
      (memLp_finsetSum_conv Finset.univ fun i _ ↦
        memLp_comp_deviate_of_memLp hC_meas hC (memLp_localDelta hvar ht i)).const_smul
        (n : ℝ)⁻¹ |>.sub (memLp_avgDelta hvar ht)
    have hd_lp : MemLp (avgDelta (θ t) g t η_l K) 2 P := memLp_avgDelta hvar ht
    have hg_lp : MemLp (fun ω ↦ clientAvgGrad gradF (θ t ω)) 2 P :=
      memLp_clientAvgGrad_of_memLp hsmooth
        ((hvar.2.2.1 t ht).1.mono (ℱ.le _)).aestronglyMeasurable (hvar.2.2.1 t ht).2
    have hdiff_eq : ∀ ω, θ (t + 1) ω - θ t ω =
        -(η • avgDelta (θ t) g t η_l K ω + η • bBar ω) := by
      intro ω
      change θ t ω - η • ((n : ℝ)⁻¹ • ∑ i : Fin n, C (localDelta (θ t) g t η_l K i ω)) -
          θ t ω =
        -(η • avgDelta (θ t) g t η_l K ω +
          η • ((n : ℝ)⁻¹ • ∑ i : Fin n, C (localDelta (θ t) g t η_l K i ω) -
            avgDelta (θ t) g t η_l K ω))
      simp only [smul_sub]
      abel
    have hb_norm_sq : ∫ ω, ‖bBar ω‖ ^ 2 ∂P ≤
        q ^ 2 * ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
      have hdisc_t := hdisc.2.2 t ht
      simp only [add_zero] at hdisc_t
      have hq_sq : q_A ^ 2 ≤ q ^ 2 := sq_le_sq' (by linarith [hdisc.1]) hqA
      have hrhs_nn : 0 ≤ ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hb_eq : (fun ω ↦ ‖bBar ω‖ ^ 2) = fun ω ↦
          ‖(n : ℝ)⁻¹ • ∑ i : Fin n, C (localDelta (θ t) g t η_l K i ω) -
            (n : ℝ)⁻¹ • ∑ i : Fin n, localDelta (θ t) g t η_l K i ω‖ ^ 2 := rfl
      rw [hb_eq]
      exact hdisc_t.trans (mul_le_mul_of_nonneg_right hq_sq hrhs_nn)
    have hstep_sq : ∫ ω, ‖θ (t + 1) ω - θ t ω‖ ^ 2 ∂P ≤
        2 * η ^ 2 * (1 + q ^ 2) * ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
      have hpt : ∀ ω, ‖θ (t + 1) ω - θ t ω‖ ^ 2 ≤
          2 * η ^ 2 * ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 + 2 * η ^ 2 * ‖bBar ω‖ ^ 2 := by
        intro ω
        rw [hdiff_eq ω, norm_neg]
        have h2 := norm_add_sq_le_two_conv (η • avgDelta (θ t) g t η_l K ω) (η • bBar ω)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow, mul_pow] at h2
        linarith
      have hint1 : Integrable (fun ω ↦ ‖θ (t + 1) ω - θ t ω‖ ^ 2) P :=
        integrable_norm_sq_of_memLp_conv ((hmem_θ (t + 1) ht).sub (hmem_θ t ht.le))
      have hint2 : Integrable (fun ω ↦ ‖avgDelta (θ t) g t η_l K ω‖ ^ 2) P :=
        integrable_norm_sq_of_memLp_conv hd_lp
      have hint3 : Integrable (fun ω ↦ ‖bBar ω‖ ^ 2) P :=
        integrable_norm_sq_of_memLp_conv hb_lp
      have hint_rhs : Integrable (fun ω ↦
          2 * η ^ 2 * ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 + 2 * η ^ 2 * ‖bBar ω‖ ^ 2) P :=
        (hint2.const_mul _).add (hint3.const_mul _)
      have hint_mono : ∫ ω, ‖θ (t + 1) ω - θ t ω‖ ^ 2 ∂P ≤
          2 * η ^ 2 * ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P +
            2 * η ^ 2 * ∫ ω, ‖bBar ω‖ ^ 2 ∂P := by
        refine (integral_mono hint1 hint_rhs hpt).trans_eq ?_
        rw [integral_add (hint2.const_mul _) (hint3.const_mul _),
          integral_const_mul, integral_const_mul]
      have hη2 : 0 ≤ 2 * η ^ 2 := by positivity
      linarith [mul_le_mul_of_nonneg_left hb_norm_sq hη2]
    have hinner_decomp :
        ∫ ω, ⟪clientAvgGrad gradF (θ t ω), θ (t + 1) ω - θ t ω⟫ ∂P =
          -(η * η_l * (K : ℝ)) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
            η * ∫ ω, ⟪clientAvgGrad gradF (θ t ω),
              -avgDelta (θ t) g t η_l K ω + (η_l * (K : ℝ)) • clientAvgGrad gradF (θ t ω)⟫ ∂P +
            η * ∫ ω, ⟪clientAvgGrad gradF (θ t ω), -bBar ω⟫ ∂P := by
      let gAvg : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ clientAvgGrad gradF (θ t ω)
      let t1 : Ω → ℝ := fun ω ↦ -(η * η_l * (K : ℝ)) * ‖gAvg ω‖ ^ 2
      let t2 : Ω → ℝ := fun ω ↦
        η * ⟪gAvg ω, -avgDelta (θ t) g t η_l K ω + (η_l * (K : ℝ)) • gAvg ω⟫
      let t3 : Ω → ℝ := fun ω ↦ η * ⟪gAvg ω, -bBar ω⟫
      have ht1_int : Integrable t1 P := (integrable_norm_sq_of_memLp_conv hg_lp).const_mul _
      have ht2_int : Integrable t2 P :=
        (integrable_inner_of_memLp hg_lp
          (hd_lp.neg.add (hg_lp.const_smul (η_l * (K : ℝ))))).const_mul _
      have ht3_int : Integrable t3 P := (integrable_inner_of_memLp hg_lp hb_lp.neg).const_mul _
      have ht12_int : Integrable (fun ω ↦ t1 ω + t2 ω) P := ht1_int.add ht2_int
      have hpt_eq : (fun ω ↦ ⟪gAvg ω, θ (t + 1) ω - θ t ω⟫) = fun ω ↦ (t1 ω + t2 ω) + t3 ω := by
        ext ω
        dsimp only [t1, t2, t3, gAvg]
        rw [hdiff_eq ω]
        simp only [inner_neg_right, inner_add_right, inner_smul_right,
          real_inner_self_eq_norm_sq]
        ring
      rw [hpt_eq, integral_add ht12_int ht3_int, integral_add ht1_int ht2_int,
        integral_const_mul, integral_const_mul, integral_const_mul]
    have hinner1 := inner_grad_avgDelta_sharp hsmooth hvar hη_l_pos.le hη_l_8 ht
    have hinner2 : ∫ ω, ⟪clientAvgGrad gradF (θ t ω), -bBar ω⟫ ∂P ≤
        (η_l * (K : ℝ) / 16) * ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P +
          (4 / (η_l * (K : ℝ))) * ∫ ω, ‖bBar ω‖ ^ 2 ∂P := by
      have hpt_y : ∀ ω, ⟪clientAvgGrad gradF (θ t ω), -bBar ω⟫ ≤
          (η_l * (K : ℝ) / 16) * ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 +
            (4 / (η_l * (K : ℝ))) * ‖bBar ω‖ ^ 2 := by
        intro ω
        have hcs := real_inner_le_norm (clientAvgGrad gradF (θ t ω)) (-bBar ω)
        rw [norm_neg] at hcs
        have hsq : 0 ≤ ((η_l * (K : ℝ) / 4) * ‖clientAvgGrad gradF (θ t ω)‖ -
            (2 / Real.sqrt (η_l * (K : ℝ))) * ‖bBar ω‖) ^ 2 := sq_nonneg _
        have hηK_pos : 0 < η_l * (K : ℝ) := mul_pos hη_l_pos hK_pos
        have hsqrt : Real.sqrt (η_l * (K : ℝ)) ^ 2 = η_l * (K : ℝ) :=
          Real.sq_sqrt hηK_pos.le
        have hmul_eq : (η_l * (K : ℝ) / 4) * (2 / Real.sqrt (η_l * (K : ℝ))) =
            Real.sqrt (η_l * (K : ℝ)) / 2 := by
          field_simp [Real.sqrt_ne_zero'.mpr hηK_pos]
          rw [hsqrt]
          ring
        have hsq2 : 0 ≤ (Real.sqrt (η_l * (K : ℝ)) / 4 * ‖clientAvgGrad gradF (θ t ω)‖ -
            2 / Real.sqrt (η_l * (K : ℝ)) * ‖bBar ω‖) ^ 2 := sq_nonneg _
        have hid : (Real.sqrt (η_l * (K : ℝ)) / 4 * ‖clientAvgGrad gradF (θ t ω)‖ -
            2 / Real.sqrt (η_l * (K : ℝ)) * ‖bBar ω‖) ^ 2 =
            (η_l * (K : ℝ) / 16) * ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 -
              ‖clientAvgGrad gradF (θ t ω)‖ * ‖bBar ω‖ +
              (4 / (η_l * (K : ℝ))) * ‖bBar ω‖ ^ 2 := by
          field_simp [Real.sqrt_ne_zero'.mpr hηK_pos]
          rw [hsqrt]
          ring
        linarith
      have hint_l : Integrable (fun ω ↦ ⟪clientAvgGrad gradF (θ t ω), -bBar ω⟫) P :=
        integrable_inner_of_memLp hg_lp hb_lp.neg
      have hint_r : Integrable (fun ω ↦
          (η_l * (K : ℝ) / 16) * ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 +
            (4 / (η_l * (K : ℝ))) * ‖bBar ω‖ ^ 2) P :=
        ((integrable_norm_sq_of_memLp_conv hg_lp).const_mul _).add
          ((integrable_norm_sq_of_memLp_conv hb_lp).const_mul _)
      refine (integral_mono hint_l hint_r hpt_y).trans_eq ?_
      rw [integral_add ((integrable_norm_sq_of_memLp_conv hg_lp).const_mul _)
        ((integrable_norm_sq_of_memLp_conv hb_lp).const_mul _),
        integral_const_mul, integral_const_mul]
    have hdelta_bd := avgDelta_norm_sq_bound hsmooth hvar hη_l_pos.le hη_l_8 ht
    have hcomb_delta :
        (4 * η / (η_l * (K : ℝ))) * ∫ ω, ‖bBar ω‖ ^ 2 ∂P +
          (L / 2) * ∫ ω, ‖θ (t + 1) ω - θ t ω‖ ^ 2 ∂P ≤
        (4 * η * q ^ 2 / (η_l * (K : ℝ)) + η ^ 2 * L * (1 + q ^ 2)) *
          ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
      have hc1 : 0 ≤ 4 * η / (η_l * (K : ℝ)) := by positivity
      have hc2 : 0 ≤ L / 2 := by positivity
      have h1 := mul_le_mul_of_nonneg_left hb_norm_sq hc1
      have h2 := mul_le_mul_of_nonneg_left hstep_sq hc2
      have heq1 : (4 * η / (η_l * (K : ℝ))) * (q ^ 2 * ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P) +
          (L / 2) * (2 * η ^ 2 * (1 + q ^ 2) * ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P) =
          (4 * η * q ^ 2 / (η_l * (K : ℝ)) + η ^ 2 * L * (1 + q ^ 2)) *
            ∫ ω, ‖avgDelta (θ t) g t η_l K ω‖ ^ 2 ∂P := by
        ring
      linarith
    have hcoeff_nn : 0 ≤ 4 * η * q ^ 2 / (η_l * (K : ℝ)) + η ^ 2 * L * (1 + q ^ 2) := by
      positivity
    have hdelta_mul := mul_le_mul_of_nonneg_left hdelta_bd hcoeff_nn
    have h2_120 : 2 * η_l ^ 2 * (K : ℝ) ^ 2 + 120 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2 ≤
        4 * η_l ^ 2 * (K : ℝ) ^ 2 := by
      have hsq : (K : ℝ) ^ 2 * L ^ 2 * η_l ^ 2 ≤ 1 / 64 := by
        have h8 : (8 * (K : ℝ) * L * η_l) ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (by positivity) hη_l_8 2
        linarith
      have hηK2 : 0 ≤ η_l ^ 2 * (K : ℝ) ^ 2 := by positivity
      calc 2 * η_l ^ 2 * (K : ℝ) ^ 2 + 120 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2
          = η_l ^ 2 * (K : ℝ) ^ 2 * (2 + 120 * ((K : ℝ) ^ 2 * L ^ 2 * η_l ^ 2)) := by ring
        _ ≤ η_l ^ 2 * (K : ℝ) ^ 2 * (2 + 120 * (1 / 64)) := by gcongr
        _ ≤ η_l ^ 2 * (K : ℝ) ^ 2 * 4 := by gcongr; norm_num
        _ = 4 * η_l ^ 2 * (K : ℝ) ^ 2 := by ring
    have hg_int_nn : 0 ≤ ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hnoise_nn : 0 ≤ σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2 := by positivity
    have hgrad_coeff :
        -(η * η_l * (K : ℝ)) + η * (47 * η_l * (K : ℝ) / 64) + η * (η_l * (K : ℝ) / 16) +
          (4 * η * q ^ 2 / (η_l * (K : ℝ)) + η ^ 2 * L * (1 + q ^ 2)) *
            (2 * η_l ^ 2 * (K : ℝ) ^ 2 + 120 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) ≤
        -(η * η_l * (K : ℝ) / 8) := by
      have hmul1 : (4 * η * q ^ 2 / (η_l * (K : ℝ)) + η ^ 2 * L * (1 + q ^ 2)) *
          (2 * η_l ^ 2 * (K : ℝ) ^ 2 + 120 * η_l ^ 4 * (K : ℝ) ^ 4 * L ^ 2) ≤
          (4 * η * q ^ 2 / (η_l * (K : ℝ)) + η ^ 2 * L * (1 + q ^ 2)) *
            (4 * η_l ^ 2 * (K : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h2_120 hcoeff_nn
      have hid_m : (4 * η * q ^ 2 / (η_l * (K : ℝ)) + η ^ 2 * L * (1 + q ^ 2)) *
          (4 * η_l ^ 2 * (K : ℝ) ^ 2) =
          16 * η * η_l * (K : ℝ) * q ^ 2 + 4 * η ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * L * (1 + q ^ 2) := by
        field_simp [hη_l_pos.ne', hK_pos.ne']
        ring
      have hq_bd : 16 * q ^ 2 ≤ 1 / 64 := by
        have hqsq : q ^ 2 ≤ (1 / 32) ^ 2 := pow_le_pow_left₀ hq0 hq 2
        linarith
      have h1 : 16 * η * η_l * (K : ℝ) * q ^ 2 ≤ η * η_l * (K : ℝ) / 64 := by
        have hηK : 0 ≤ η * η_l * (K : ℝ) := by positivity
        calc 16 * η * η_l * (K : ℝ) * q ^ 2
            = (η * η_l * (K : ℝ)) * (16 * q ^ 2) := by ring
          _ ≤ (η * η_l * (K : ℝ)) * (1 / 64) := mul_le_mul_of_nonneg_left hq_bd hηK
          _ = η * η_l * (K : ℝ) / 64 := by ring
      have h2 : 4 * η ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * L * (1 + q ^ 2) ≤
          η * η_l * (K : ℝ) / 16 := by
        have hηK : 0 ≤ η * η_l * (K : ℝ) := by positivity
        calc 4 * η ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * L * (1 + q ^ 2)
            = (η * η_l * (K : ℝ)) * ((1 + q ^ 2) * η * (K : ℝ) * L * η_l * 4) := by ring
          _ ≤ (η * η_l * (K : ℝ)) * ((1 / 64) * 4) := by
              refine mul_le_mul_of_nonneg_left ?_ hηK
              linarith
          _ = η * η_l * (K : ℝ) / 16 := by ring
      linarith
    have hsig_coeff :
        (4 * η * q ^ 2 / (η_l * (K : ℝ)) + η ^ 2 * L * (1 + q ^ 2)) *
          (4 * η_l ^ 2 * (K : ℝ) / (n : ℝ)) ≤
        4 * η ^ 2 * η_l ^ 2 * (1 + q ^ 2) * (K : ℝ) * L / (n : ℝ) +
          64 * η * η_l * q ^ 2 / (n : ℝ) := by
      have hid_s : (4 * η * q ^ 2 / (η_l * (K : ℝ)) + η ^ 2 * L * (1 + q ^ 2)) *
          (4 * η_l ^ 2 * (K : ℝ) / (n : ℝ)) =
          4 * η ^ 2 * η_l ^ 2 * (1 + q ^ 2) * (K : ℝ) * L / (n : ℝ) +
            16 * η * η_l * q ^ 2 / (n : ℝ) := by
        field_simp [hη_l_pos.ne', hK_pos.ne', hn_pos.ne']
        ring
      have h16 : 16 * η * η_l * q ^ 2 / (n : ℝ) ≤ 64 * η * η_l * q ^ 2 / (n : ℝ) := by
        have hpos : 0 ≤ η * η_l * q ^ 2 := by positivity
        exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
      linarith
    have hhet_coeff :
        η * (5 * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 / 2) +
          (4 * η * q ^ 2 / (η_l * (K : ℝ)) + η ^ 2 * L * (1 + q ^ 2)) *
            (20 * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2) ≤
        20 * η ^ 2 * η_l ^ 4 * (1 + q ^ 2) * (K : ℝ) ^ 3 * L ^ 3 +
          (320 * q ^ 2 + 3) * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 := by
      have hid_h : (4 * η * q ^ 2 / (η_l * (K : ℝ)) + η ^ 2 * L * (1 + q ^ 2)) *
          (20 * η_l ^ 4 * (K : ℝ) ^ 3 * L ^ 2) =
          20 * η ^ 2 * η_l ^ 4 * (1 + q ^ 2) * (K : ℝ) ^ 3 * L ^ 3 +
            80 * q ^ 2 * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 := by
        field_simp [hη_l_pos.ne', hK_pos.ne']
        ring
      have hpos : 0 ≤ η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 := by positivity
      have hqpos : 0 ≤ q ^ 2 * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 := by positivity
      linarith
    have hmul_inner1 := mul_le_mul_of_nonneg_left hinner1 hη_pos.le
    have hmul_inner2 := mul_le_mul_of_nonneg_left hinner2 hη_pos.le
    have hgrad_term := mul_le_mul_of_nonneg_right hgrad_coeff hg_int_nn
    have hsig_term := mul_le_mul_of_nonneg_right hsig_coeff (sq_nonneg σ)
    have hhet_term := mul_le_mul_of_nonneg_right hhet_coeff hnoise_nn
    rw [mul_add, ← mul_assoc, ← mul_assoc] at hmul_inner1
    rw [mul_add, ← mul_assoc, ← mul_assoc] at hmul_inner2
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc] at hdelta_mul
    simp only [add_mul] at hgrad_term
    rw [add_mul] at hsig_term
    rw [add_mul, add_mul] at hhet_term
    have hinner2_b : η * (4 / (η_l * (K : ℝ))) * ∫ ω, ‖bBar ω‖ ^ 2 ∂P =
        (4 * η / (η_l * (K : ℝ))) * ∫ ω, ‖bBar ω‖ ^ 2 ∂P := by ring
    dsimp only [θ] at *
    linarith
  have hsum_rounds := Finset.sum_le_sum fun t ht ↦ hround t (Finset.mem_range.mp ht)
  have htel : (∑ t ∈ Finset.range T,
      (∫ ω, clientAvgObj f (θ (t + 1) ω) ∂P - ∫ ω, clientAvgObj f (θ t ω) ∂P)) =
      ∫ ω, clientAvgObj f (θ T ω) ∂P - ∫ ω, clientAvgObj f (θ₀ ω) ∂P := by
    simpa [θ, fedSgdBiasedTheta_zero] using
      Finset.sum_range_sub (fun t ↦ ∫ ω, clientAvgObj f (θ t ω) ∂P) T
  rw [htel] at hsum_rounds
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum_rounds
  have hsub_min := sub_integral_le_sub_isMin hsmooth (hmem_θ 0 (Nat.zero_le T))
    (hmem_θ T le_rfl) hmin
  have hden_pos : 0 < η * η_l * (T : ℝ) * (K : ℝ) := by positivity
  have h8 : (η * η_l * (K : ℝ) / 8) *
      ∑ t ∈ Finset.range T, ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P ≤
      (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) +
        (T : ℝ) * ((4 * η ^ 2 * η_l ^ 2 * (1 + q ^ 2) * (K : ℝ) * L / (n : ℝ)) * σ ^ 2) +
        (T : ℝ) * ((64 * η * η_l * q ^ 2 / (n : ℝ)) * σ ^ 2) +
        (T : ℝ) * (20 * η ^ 2 * η_l ^ 4 * (1 + q ^ 2) * (K : ℝ) ^ 3 * L ^ 3 *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) +
        (T : ℝ) * ((320 * q ^ 2 + 3) * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 *
          (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) := by
    linarith
  have hmul8 := mul_le_mul_of_nonneg_left h8
    (by positivity : 0 ≤ 8 / (η * η_l * (T : ℝ) * (K : ℝ)))
  calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖clientAvgGrad gradF (fedSgdBiasedTheta θ₀ C g K η η_l t ω)‖ ^ 2 ∂P
      = (8 / (η * η_l * (T : ℝ) * (K : ℝ))) * ((η * η_l * (K : ℝ) / 8) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P) := by
          dsimp only [θ]
          field_simp [hη_pos.ne', hη_l_pos.ne', hT_pos.ne', hK_pos.ne']
    _ ≤ (8 / (η * η_l * (T : ℝ) * (K : ℝ))) *
          ((∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) +
            (T : ℝ) * ((4 * η ^ 2 * η_l ^ 2 * (1 + q ^ 2) * (K : ℝ) * L / (n : ℝ)) * σ ^ 2) +
            (T : ℝ) * ((64 * η * η_l * q ^ 2 / (n : ℝ)) * σ ^ 2) +
            (T : ℝ) * (20 * η ^ 2 * η_l ^ 4 * (1 + q ^ 2) * (K : ℝ) ^ 3 * L ^ 3 *
              (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) +
            (T : ℝ) * ((320 * q ^ 2 + 3) * η * η_l ^ 3 * (K : ℝ) ^ 2 * L ^ 2 *
              (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2))) := hmul8
    _ = 8 * ((∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
            (η * η_l * (T : ℝ) * (K : ℝ)) +
          (4 * η * η_l * (1 + q ^ 2) * L / (n : ℝ)) * σ ^ 2 +
          (64 * q ^ 2 / ((K : ℝ) * (n : ℝ))) * σ ^ 2 +
          20 * η * η_l ^ 3 * (1 + q ^ 2) * (K : ℝ) ^ 2 * L ^ 3 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
          (320 * q ^ 2 + 3) * η_l ^ 2 * (K : ℝ) * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)) := by
          field_simp [hη_pos.ne', hη_l_pos.ne', hT_pos.ne', hK_pos.ne', hn_pos.ne']

/-- **Theorem 1 tuned rate (Eq. `\eqref{eqn:asym-rate-no-EF}`)**: Specializing
`fedSgdBiased_convergence` to $\eta = \sqrt{K n}$ and
$\eta_l = \frac{1}{64 (1 + q^2) K L \sqrt{T}}$ under $K n \le T$ yields the
$O\bigl(\frac{1 + q^2}{\sqrt{T K n}} + \frac{1 + q^2}{T K}(\sigma^2 + 6 K \sigma_g^2) +
\frac{q^2 \sigma^2}{K n}\bigr)$ rate with non-vanishing compression-bias floor. -/
theorem fedSgdBiased_coro_rate {n d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q_C q_A q : ℝ}
    (hC_meas : Measurable C) (hC : IsDeviateCompressor C q_C)
    (hsmooth : IsSmoothClients L f gradF) (hL_pos : 0 < L)
    (g : ℕ → Fin n → ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T K : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K) (hn : 1 ≤ n) (hKn_T : K * n ≤ T)
    {σ σ_g : ℝ}
    (hqC : q_C ≤ q) (hqA : q_A ≤ q) (hq : q ≤ 1 / 32)
    {θStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (clientAvgObj f) Set.univ θStar)
    (hvar : let η : ℝ := Real.sqrt ((K : ℝ) * (n : ℝ))
      let η_l : ℝ := 1 / (64 * (1 + q ^ 2) * (K : ℝ) * L * Real.sqrt T)
      HasBoundedVariance P ℱ gradF g (fedSgdBiasedTheta θ₀ C g K η η_l) T K η_l σ σ_g)
    (hdisc : let η : ℝ := Real.sqrt ((K : ℝ) * (n : ℝ))
      let η_l : ℝ := 1 / (64 * (1 + q ^ 2) * (K : ℝ) * L * Real.sqrt T)
      HasCompressionDiscrepancy P C
        (fun t i ω ↦
          localDelta (fun ω' ↦ fedSgdBiasedTheta θ₀ C g K η η_l t ω') g t η_l K i ω)
        (fun _ _ _ ↦ 0) T q_A) :
    let η : ℝ := Real.sqrt ((K : ℝ) * (n : ℝ))
    let η_l : ℝ := 1 / (64 * (1 + q ^ 2) * (K : ℝ) * L * Real.sqrt T)
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖clientAvgGrad gradF (fedSgdBiasedTheta θ₀ C g K η η_l t ω)‖ ^ 2 ∂P ≤
      8 * ((64 * L * (1 + q ^ 2) *
            (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar)) /
              Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ)) +
          ((1 + q ^ 2) / Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ))) * σ ^ 2 +
          ((1 + q ^ 2) / ((T : ℝ) * (K : ℝ))) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
          (64 * q ^ 2 / ((K : ℝ) * (n : ℝ))) * σ ^ 2) := by
  intro η η_l
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hq0 : 0 ≤ q := hC.nonneg.trans hqC
  have h1q2_pos : 0 < 1 + q ^ 2 := by positivity
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (mul_pos hK_pos hn_pos)
  have hη_l_pos : 0 < η_l := by positivity
  have hη_ge1 : 1 ≤ η := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.mul_pos hK hn)
  have hη_le_T : η ≤ Real.sqrt T := Real.sqrt_le_sqrt (by exact_mod_cast hKn_T)
  have hstep : 8 * (K : ℝ) * L * max 1 (8 * (1 + q ^ 2) * η) * η_l ≤ 1 := by
    have hmax : max 1 (8 * (1 + q ^ 2) * η) = 8 * (1 + q ^ 2) * η :=
      max_eq_right (by nlinarith [sq_nonneg q])
    rw [hmax]
    have heq : 8 * (K : ℝ) * L * (8 * (1 + q ^ 2) * η) * η_l = η / Real.sqrt T := by
      dsimp only [η_l]
      field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne', h1q2_pos.ne']
      ring
    rw [heq]
    exact (div_le_one (Real.sqrt_pos.mpr hT_pos)).mpr hη_le_T
  have hthm := fedSgdBiased_convergence θ₀ hC_meas hC hsmooth g hT hK hn hvar
    hη_pos hη_l_pos hdisc hqC hqA hq hstep hmin
  have hσ := hvar.1
  have hσg := hvar.2.1
  have hinit : (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
      (η * η_l * (T : ℝ) * (K : ℝ)) =
      (64 * L * (1 + q ^ 2) * (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar)) /
        Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ)) := by
    have hsqrt_T : (T : ℝ) = Real.sqrt T * Real.sqrt T := (Real.mul_self_sqrt hT_pos.le).symm
    have hsqrt_TKn : Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ)) = Real.sqrt T * η := by
      dsimp only [η]; rw [mul_assoc, Real.sqrt_mul hT_pos.le]
    dsimp only [η_l]
    rw [hsqrt_TKn]
    nth_rw 2 [hsqrt_T]
    field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne', h1q2_pos.ne', hη_pos.ne']
  have hvar_term : (4 * η * η_l * (1 + q ^ 2) * L / (n : ℝ)) * σ ^ 2 ≤
      ((1 + q ^ 2) / Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ))) * σ ^ 2 := by
    have hsqrt_Kn : η = Real.sqrt K * Real.sqrt n := Real.sqrt_mul hK_pos.le (n : ℝ)
    have hsqrt_TKn : Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ)) =
        Real.sqrt T * Real.sqrt K * Real.sqrt n := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hT_pos.le]
    have hn_eq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn_pos.le).symm
    have hK_eq : (K : ℝ) = Real.sqrt K * Real.sqrt K := (Real.mul_self_sqrt hK_pos.le).symm
    have heq : 4 * η * η_l * (1 + q ^ 2) * L / (n : ℝ) =
        (1 / 16 : ℝ) / Real.sqrt ((T : ℝ) * (K : ℝ) * (n : ℝ)) := by
      dsimp only [η_l]
      rw [hsqrt_TKn, hsqrt_Kn]
      nth_rw 2 [hK_eq]
      nth_rw 2 [hn_eq]
      field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne',
        (Real.sqrt_pos.mpr hK_pos).ne', (Real.sqrt_pos.mpr hn_pos).ne', h1q2_pos.ne']
      ring
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg σ)
    rw [heq]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg q]) (Real.sqrt_nonneg _)
  have hdrift :
      20 * η * η_l ^ 3 * (1 + q ^ 2) * (K : ℝ) ^ 2 * L ^ 3 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) +
        (320 * q ^ 2 + 3) * η_l ^ 2 * (K : ℝ) * L ^ 2 * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) ≤
      ((1 + q ^ 2) / ((T : ℝ) * (K : ℝ))) * (σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2) := by
    have hsqT : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT_pos.le
    have hd1 : 20 * η * η_l ^ 3 * (1 + q ^ 2) * (K : ℝ) ^ 2 * L ^ 3 ≤
        (1 / 2 : ℝ) * ((1 + q ^ 2) / ((T : ℝ) * (K : ℝ))) := by
      have heq : 20 * η * η_l ^ 3 * (1 + q ^ 2) * (K : ℝ) ^ 2 * L ^ 3 =
          (η / Real.sqrt T) * (20 / (262144 * (1 + q ^ 2) ^ 2)) *
            (1 / ((T : ℝ) * (K : ℝ))) := by
        dsimp only [η_l]
        field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne', h1q2_pos.ne']
        rw [hsqT]
        ring
      have h1 : η / Real.sqrt T ≤ 1 := (div_le_one (Real.sqrt_pos.mpr hT_pos)).mpr hη_le_T
      have h2 : 20 / (262144 * (1 + q ^ 2) ^ 2) ≤ (1 / 2 : ℝ) * (1 + q ^ 2) := by
        rw [div_le_iff₀ (by positivity)]
        have : 1 ≤ (1 + q ^ 2) ^ 3 := one_le_pow₀ (by linarith [sq_nonneg q])
        linarith
      rw [heq]
      calc (η / Real.sqrt T) * (20 / (262144 * (1 + q ^ 2) ^ 2)) * (1 / ((T : ℝ) * (K : ℝ)))
          ≤ 1 * ((1 / 2 : ℝ) * (1 + q ^ 2)) * (1 / ((T : ℝ) * (K : ℝ))) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul h1 h2 (by positivity) zero_le_one) (by positivity)
        _ = (1 / 2 : ℝ) * ((1 + q ^ 2) / ((T : ℝ) * (K : ℝ))) := by ring
    have hd2 : (320 * q ^ 2 + 3) * η_l ^ 2 * (K : ℝ) * L ^ 2 ≤
        (1 / 2 : ℝ) * ((1 + q ^ 2) / ((T : ℝ) * (K : ℝ))) := by
      have heq : (320 * q ^ 2 + 3) * η_l ^ 2 * (K : ℝ) * L ^ 2 =
          ((320 * q ^ 2 + 3) / (4096 * (1 + q ^ 2) ^ 2)) * (1 / ((T : ℝ) * (K : ℝ))) := by
        dsimp only [η_l]
        field_simp [hK_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne', h1q2_pos.ne']
        rw [hsqT]
        ring
      have h2 : (320 * q ^ 2 + 3) / (4096 * (1 + q ^ 2) ^ 2) ≤ (1 / 2 : ℝ) * (1 + q ^ 2) := by
        rw [div_le_iff₀ (by positivity)]
        have hq2_le : q ^ 2 ≤ 1 := by nlinarith
        have hcube : 1 ≤ (1 + q ^ 2) ^ 3 := one_le_pow₀ (by linarith [sq_nonneg q])
        linarith
      rw [heq]
      calc ((320 * q ^ 2 + 3) / (4096 * (1 + q ^ 2) ^ 2)) * (1 / ((T : ℝ) * (K : ℝ)))
          ≤ ((1 / 2 : ℝ) * (1 + q ^ 2)) * (1 / ((T : ℝ) * (K : ℝ))) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (1 / 2 : ℝ) * ((1 + q ^ 2) / ((T : ℝ) * (K : ℝ))) := by ring
    have hsum := mul_le_mul_of_nonneg_right (add_le_add hd1 hd2)
      (by positivity : 0 ≤ σ ^ 2 + 6 * (K : ℝ) * σ_g ^ 2)
    linarith
  refine hthm.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [hinit]
  linarith [hvar_term, hdrift]

/-- Counterexample witnessing why Theorem 1 requires $q$ to be bounded
away from $1$: for any candidate universal constant $M \in \mathbb{R}$, choosing $T > 128 M$,
$q = 1 - \frac{1}{4T} \in [3/4, 1)$, linear contraction compressor $\mathcal{C}(x) = (1 - q) x$,
and $\eta_l = \frac{1}{64(1 + q^2)}$ on the $1$-smooth convex objective
$f(\theta) = \frac{1}{2}\|\theta\|^2$ over $\mathbb{R}^1$ ($n = 1, K = 1, \eta = 1,
\sigma = \sigma_g = 0$, $\theta_0 = e_0$, $\theta^* = 0$) satisfies every assumption of
Theorem 1—including the exact step-size bound
$8 K L \max\{1, 8(1 + q^2)\eta\} \eta_l = 1$—while the average expected squared gradient norm is
at least $9/16$ whereas $M$ times the right-hand side is strictly less than $1/2$. -/
theorem exists_fedSgdBiased_large_q_counterexample (M : ℝ) :
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ θ ↦ ‖θ‖ ^ 2 / 2
    let gradF : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ θ ↦ θ
    let g : ℕ → Fin 1 → ℕ → Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ _ _ θ ↦ θ
    let θ₀ : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
    let θStar : EuclideanSpace ℝ (Fin 1) := 0
    let P : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℕ (⊤ : MeasurableSpace Unit) :=
      { seq := fun _ ↦ ⊤
        mono' := fun _ _ _ ↦ le_rfl
        le' := fun _ ↦ le_rfl }
    ∃ (C : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (q η η_l : ℝ) (T K : ℕ),
      1 ≤ T ∧ 1 ≤ K ∧ Measurable C ∧ IsDeviateCompressor C q ∧
      IsSmoothClients 1 f gradF ∧
      HasBoundedVariance P ℱ gradF g (fedSgdBiasedTheta θ₀ C g K η η_l) T K η_l 0 0 ∧
      0 < η ∧ 0 < η_l ∧
      HasCompressionDiscrepancy P C
        (fun t i ω ↦
          localDelta (fun ω' ↦ fedSgdBiasedTheta θ₀ C g K η η_l t ω') g t η_l K i ω)
        (fun _ _ _ ↦ 0) T q ∧
      8 * (K : ℝ) * 1 * max 1 (8 * (1 + q ^ 2) * η) * η_l ≤ 1 ∧
      IsMinOn (clientAvgObj f) Set.univ θStar ∧
      M * ((∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
          (η * η_l * (T : ℝ) * (K : ℝ))) <
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ∫ ω, ‖clientAvgGrad gradF (fedSgdBiasedTheta θ₀ C g K η η_l t ω)‖ ^ 2 ∂P := by
  intro f gradF g θ₀ θStar P ℱ
  let M' : ℝ := max M 0
  let T : ℕ := Nat.floor (128 * M') + 1
  have hT : 1 ≤ T := Nat.le_add_left 1 _
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT_gt : 128 * M' < (T : ℝ) := by
    have hlt := Nat.lt_floor_add_one (128 * M')
    simpa [T, Nat.cast_add, Nat.cast_one] using hlt
  let q : ℝ := 1 - 1 / (4 * (T : ℝ))
  have hT_ge1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
  have hq_ge : (3 : ℝ) / 4 ≤ q := by
    have h4T : (4 : ℝ) ≤ 4 * (T : ℝ) := by linarith
    have hinv : 1 / (4 * (T : ℝ)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) h4T
    dsimp only [q]
    linarith
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q < 1 := by
    dsimp only [q]
    linarith [show (0 : ℝ) < 1 / (4 * (T : ℝ)) by positivity]
  let C : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (1 - q) • x
  have hC_meas : Measurable C := measurable_const_smul (1 - q)
  have hC_comp : ∀ x : EuclideanSpace ℝ (Fin 1), ‖C x - x‖ ^ 2 = q ^ 2 * ‖x‖ ^ 2 := by
    intro x
    have hsub : C x - x = (-q) • x := by
      dsimp only [C]
      rw [sub_smul, one_smul, neg_smul]
      abel_nf
    rw [hsub, norm_smul, norm_neg, Real.norm_of_nonneg hq0, mul_pow]
  have hC : IsDeviateCompressor C q :=
    isDeviateCompressor_iff.mpr ⟨hq0, hq1, fun x ↦ (hC_comp x).le⟩
  have hsmooth : IsSmoothClients 1 f gradF :=
    ⟨zero_le_one, fun _ ↦ TauCeti.hasLipschitzGrad_half_norm_sq⟩
  let η : ℝ := 1
  let η_l : ℝ := 1 / (64 * (1 + q ^ 2))
  let K : ℕ := 1
  have hq2_nonneg : 0 ≤ q ^ 2 := sq_nonneg q
  have hq2_le : q ^ 2 ≤ 1 := by nlinarith
  have hη_pos : 0 < η := one_pos
  have hη_l_pos : 0 < η_l := by positivity
  have hη_l_lb : (1 : ℝ) / 128 < η_l := by
    dsimp only [η_l]
    have hq2_lt : q ^ 2 < 1 := by nlinarith
    have hden : 64 * (1 + q ^ 2) < 128 := by linarith
    exact one_div_lt_one_div_of_lt (by positivity) hden
  have hstep : 8 * (K : ℝ) * 1 * max 1 (8 * (1 + q ^ 2) * η) * η_l ≤ 1 := by
    have hmax : max 1 (8 * (1 + q ^ 2) * η) = 8 * (1 + q ^ 2) := by
      rw [max_eq_right]
      · simp [η]
      · simp only [η, mul_one]
        linarith
    rw [hmax]
    dsimp only [K, η_l]
    push_cast
    have hne : (1 + q ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hne]
    norm_num
  let θ := fedSgdBiasedTheta θ₀ C g K η η_l
  have hvar : HasBoundedVariance P ℱ gradF g θ T K η_l 0 0 := by
    refine ⟨le_rfl, le_rfl, fun t _ ↦ ⟨?_, ?_⟩, fun t _ i k hk ↦ ⟨?_, ?_, ?_, ?_⟩,
      fun t _ k _ i j hij ↦ ?_, fun t _ ↦ ?_⟩
    · exact StronglyMeasurable.of_discrete
    · have hconst : θ t = fun _ ↦ θ t () := funext fun _ ↦ rfl
      rw [hconst]
      exact memLp_const (θ t ())
    · exact StronglyMeasurable.of_discrete
    · have hconst : localGrad (θ t) g t η_l i k = fun _ ↦ localGrad (θ t) g t η_l i k () :=
        funext fun _ ↦ rfl
      rw [hconst]
      exact memLp_const _
    · have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      have hfun : localGrad (θ t) g t η_l i 0 = fun _ ↦ θ t () := rfl
      rw [hfun]
      exact Filter.EventuallyEq.of_eq (condExp_const le_rfl (θ t ()))
    · have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      simp [localTheta_zero, g, gradF]
    · exact False.elim (hij (Subsingleton.elim i j))
    · have havg : clientAvgGrad gradF (θ t ()) = gradF 0 (θ t ()) := by
        simp [clientAvgGrad_def, gradF]
      simp [P, havg]
  have hdisc : HasCompressionDiscrepancy P C
      (fun t i ω ↦ localDelta (fun ω' ↦ θ t ω') g t η_l K i ω) (fun _ _ _ ↦ 0) T q := by
    refine ⟨hq0, hq1, fun t _ ↦ ?_⟩
    simp only [add_zero, Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul]
    simp only [P, integral_dirac, hC_comp, le_refl]
  have hmin : IsMinOn (clientAvgObj f) Set.univ θStar := by
    intro x _
    change clientAvgObj f θStar ≤ clientAvgObj f x
    have h0 : clientAvgObj f θStar = 0 := by
      simp [clientAvgObj_def, f, θStar]
    have hx : clientAvgObj f x = ‖x‖ ^ 2 / 2 := by
      simp [clientAvgObj_def, f]
    rw [h0, hx]
    positivity
  refine ⟨C, q, η, η_l, T, K, hT, le_rfl, hC_meas, hC, hsmooth, hvar, hη_pos, hη_l_pos,
    hdisc, hstep, hmin, ?_⟩
  let r : ℝ := η_l * (1 - q)
  have hformula : ∀ t : ℕ, θ t () = (1 - r) ^ t • θ₀ () := by
    intro t
    induction t with
    | zero => simp [θ, fedSgdBiasedTheta_zero]
    | succ t ih =>
      have hstep_t : θ (t + 1) () = (1 - r) • θ t () := by
        have hloc : localDelta (fun ω' ↦ θ t ω') g t η_l K 0 () = η_l • θ t () := by
          simp [localDelta_def, K, localTheta_zero, g]
        dsimp only [θ]
        rw [fedSgdBiasedTheta_succ]
        simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul, C, η]
        rw [hloc, smul_smul, sub_smul, one_smul]
        have hr_eq : (1 - q) * η_l = r := mul_comm _ _
        rw [hr_eq]
      rw [hstep_t, ih, smul_smul, pow_succ']
  have hr_nn : 0 ≤ r := mul_nonneg hη_l_pos.le (sub_nonneg.mpr hq1.le)
  have hr_le : r ≤ 1 / (256 * (T : ℝ)) := by
    have hη_l_ub : η_l ≤ 1 / 64 := by
      dsimp only [η_l]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h1q_eq : 1 - q = 1 / (4 * (T : ℝ)) := by
      dsimp only [q]
      ring
    dsimp only [r]
    rw [h1q_eq]
    calc η_l * (1 / (4 * (T : ℝ)))
        ≤ (1 / 64) * (1 / (4 * (T : ℝ))) :=
            mul_le_mul_of_nonneg_right hη_l_ub (by positivity)
      _ = 1 / (256 * (T : ℝ)) := by ring
  have hr_le1 : r ≤ 1 := by
    have h256 : (1 : ℝ) ≤ 256 * (T : ℝ) := by linarith
    exact hr_le.trans (one_div_le_one_div_of_le (by norm_num) h256 |>.trans_eq one_div_one)
  have hterm : ∀ t < T, (9 : ℝ) / 16 ≤ ‖clientAvgGrad gradF (θ t ())‖ ^ 2 := by
    intro t ht
    have hpow : (3 : ℝ) / 4 ≤ (1 - r) ^ t := by
      have hbern : 1 + (t : ℝ) * (-r) ≤ (1 + (-r)) ^ t :=
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -r) t
      have h1r : 1 + (-r) = 1 - r := by ring
      rw [h1r] at hbern
      have htr : (t : ℝ) * r ≤ 1 / 4 := by
        have ht_le : (t : ℝ) ≤ T := Nat.cast_le.mpr ht.le
        calc (t : ℝ) * r
            ≤ (T : ℝ) * (1 / (256 * (T : ℝ))) := mul_le_mul ht_le hr_le hr_nn (by positivity)
          _ = 1 / 256 := by field_simp [hT_pos.ne']
          _ ≤ 1 / 4 := by norm_num
      have h34 : (3 : ℝ) / 4 ≤ 1 + (t : ℝ) * (-r) := by linarith
      exact h34.trans hbern
    have hgrad : clientAvgGrad gradF (θ t ()) = θ t () := by
      simp [clientAvgGrad_def, gradF]
    have hθ0 : ‖θ₀ ()‖ = 1 := by simp [θ₀]
    rw [hgrad, hformula t, norm_smul, hθ0, mul_one,
      Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hr_le1) t)]
    calc (9 : ℝ) / 16
        = ((3 : ℝ) / 4) ^ 2 := by norm_num
      _ ≤ ((1 - r) ^ t) ^ 2 := pow_le_pow_left₀ (by norm_num) hpow 2
  have hlhs : (9 : ℝ) / 16 ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖clientAvgGrad gradF (θ t ω)‖ ^ 2 ∂P := by
    simp only [P, integral_dirac]
    have hsum : (T : ℝ) * (9 / 16) ≤ ∑ t ∈ Finset.range T, ‖clientAvgGrad gradF (θ t ())‖ ^ 2 := by
      calc (T : ℝ) * (9 / 16)
          = ∑ _t ∈ Finset.range T, (9 : ℝ) / 16 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ t ∈ Finset.range T, ‖clientAvgGrad gradF (θ t ())‖ ^ 2 :=
              Finset.sum_le_sum fun t ht ↦ hterm t (Finset.mem_range.mp ht)
    rw [← div_eq_inv_mul, le_div_iff₀ hT_pos]
    linarith
  have hrhs_num : ∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar = 1 / 2 := by
    have hθ0 : ‖θ₀ ()‖ = 1 := by simp [θ₀]
    simp [P, clientAvgObj_def, f, θStar, hθ0]
  have hrhs_le : (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
      (η * η_l * (T : ℝ) * (K : ℝ)) < 64 / (T : ℝ) := by
    rw [hrhs_num]
    dsimp only [η, K]
    push_cast
    rw [one_mul, mul_one]
    have hinv : (η_l * (T : ℝ))⁻¹ < 128 * (T : ℝ)⁻¹ := by
      have hmul : 128⁻¹ * (T : ℝ) < η_l * (T : ℝ) := by
        simpa [one_div] using mul_lt_mul_of_pos_right hη_l_lb hT_pos
      have hpos_l : 0 < 128⁻¹ * (T : ℝ) := by positivity
      refine (inv_strictAnti₀ hpos_l hmul).trans_eq ?_
      rw [mul_inv, inv_inv, mul_comm]
    calc (1 / 2 : ℝ) / (η_l * (T : ℝ))
        = (1 / 2 : ℝ) * (η_l * (T : ℝ))⁻¹ := div_eq_mul_inv _ _
      _ < (1 / 2 : ℝ) * (128 * (T : ℝ)⁻¹) := mul_lt_mul_of_pos_left hinv (by norm_num)
      _ = 64 / (T : ℝ) := by rw [div_eq_mul_inv]; ring
  have hrhs_nonneg : 0 ≤ (∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
      (η * η_l * (T : ℝ) * (K : ℝ)) := by
    rw [hrhs_num]
    positivity
  have hM_lt : M * ((∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
      (η * η_l * (T : ℝ) * (K : ℝ))) < 1 / 2 := by
    have hM1 : M * ((∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
        (η * η_l * (T : ℝ) * (K : ℝ))) ≤
        M' * (64 / (T : ℝ)) := by
      have hMM' : M ≤ M' := le_max_left M 0
      calc M * ((∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
            (η * η_l * (T : ℝ) * (K : ℝ)))
          ≤ M' * ((∫ ω, clientAvgObj f (θ₀ ω) ∂P - clientAvgObj f θStar) /
              (η * η_l * (T : ℝ) * (K : ℝ))) :=
              mul_le_mul_of_nonneg_right hMM' hrhs_nonneg
        _ ≤ M' * (64 / (T : ℝ)) :=
              mul_le_mul_of_nonneg_left hrhs_le.le (le_max_right M 0)
    have hM2 : M' * (64 / (T : ℝ)) < 1 / 2 := by
      have h1 : M' * (64 / (T : ℝ)) = (64 * M') / (T : ℝ) := by ring
      rw [h1, div_lt_div_iff₀ hT_pos (by norm_num)]
      linarith
    exact hM1.trans_lt hM2
  exact hM_lt.trans_le (by linarith)

end Theorem1FedSgdBiased

end Papers.arxiv_2211_14292
